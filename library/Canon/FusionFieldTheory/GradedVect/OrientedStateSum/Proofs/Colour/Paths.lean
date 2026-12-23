/-
Homotopic colours lift a given path of structured bordisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Simplices
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# Coloured paths over a given path

A path of closed structured bordisms that is a compact space moved in time lifts to a path of
coloured bordisms between any colours of its ends that are homotopic through the motion, and the
lift lies exactly over the given path.

## Main results

* `FusionFieldTheory.exists_continuousOn_range`: colours of an embedded compact space.
* `FusionFieldTheory.exists_colouredEdge`: the lift.
-/

open CategoryTheory Opposite Bundle HigherBord Set Topology Filter

noncomputable section

namespace FusionFieldTheory

variable {B S : Type} [TopologicalSpace B] [TopologicalSpace S] [CompactSpace S]

/-- A map on an embedded space is the restriction of a map continuous on the image. -/
theorem exists_continuousOn_range {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [Nonempty B] {j : T → Y} (hj : IsEmbedding j) (c : C(T, B)) :
    ∃ C : Y → B, ContinuousOn C (range j) ∧ ∀ x, C (j x) = c x := by
  have key : ∀ x, Function.extend j c (fun _ => Classical.arbitrary B) (j x) = c x :=
    hj.injective.extend_apply _ _
  refine ⟨_, continuousOn_iff_continuous_domRestrict.2
    (c.continuous.comp hj.toHomeomorph.symm.continuous |>.congr fun y => ?_), key⟩
  obtain ⟨x, rfl⟩ := hj.toHomeomorph.surjective y
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  exact (key x).symm

variable {X : Type} [TopologicalSpace X] {F : Type} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n d : ℕ} {k : Fin d → ℕ}

/-- A continuous injective motion of a compact space in time is an embedding. -/
theorem isEmbedding_of_time {l : ℕ} {i : Fin (l + 1)} (Φ : C(ℝ × S, TotalInf d l))
    (hinj : Function.Injective Φ) (htime : ∀ t x, (Φ (t, x)).2.2.1 i = t) : IsEmbedding Φ := by
  have hp : IsProperMap Φ := by
    refine isProperMap_iff_ultrafilter.2 ⟨Φ.continuous, fun U y hy => ?_⟩
    have hx : Tendsto Prod.snd (U : Filter (ℝ × S)) (𝓝 (U.map Prod.snd).lim) :=
      (U.map Prod.snd).le_nhds_lim
    have ht : Tendsto Prod.fst (U : Filter (ℝ × S)) (𝓝 (y.2.2.1 i)) :=
      ((((continuous_apply i).comp continuous_subtype_val).comp
        (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hy).congr
          fun z => htime z.1 z.2
    exact ⟨_, tendsto_nhds_unique (Φ.continuous.continuousAt.tendsto.comp
      (ht.prodMk_nhds hx)) hy, ht.prodMk_nhds hx⟩
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap Φ.continuous hinj
    hp.isClosedMap).isEmbedding

/-- The point of the source level under a point over a vertex. -/
def atVertex (y : TotalInf d 1) : TotalInf d 0 :=
  (y.1, y.2.1, ExtSimplex.vertex 0)

/-- **Homotopic colours lift a path.** Let the points of a path of structured bordisms be a
compact space moved in time and let colours of its two ends be homotopic through the motion.  A
path of coloured bordisms joins the coloured ends and lies over the given path. -/
theorem exists_colouredEdge (σ : StableStrTuple F E n d 1 k 1) (Φ : C(ℝ × S, TotalInf d 1))
    (hinj : Function.Injective Φ) (hrange : GraphInf.support F E (σ.1.2 0) = range Φ)
    (htime : ∀ t x, (Φ (t, x)).2.2.1 1 = t) {C₀ C₁ : TotalInf d 0 → B}
    (hC₀ : ∀ β, ContinuousOn C₀ (GraphInf.support F E ((σ.spatial fun _ => 0).1.2 β)))
    (hC₁ : ∀ β, ContinuousOn C₁ (GraphInf.support F E ((σ.spatial fun _ => 1).1.2 β)))
    (c₀ c₁ : C(S, B)) (h₀ : ∀ x, C₀ (atVertex (Φ (0, x))) = c₀ x)
    (h₁ : ∀ x, C₁ (atVertex (Φ (1, x))) = c₁ x) (h : c₀.Homotopic c₁) :
    ∃ τ : StableStrTuple F (colourBundle B E) n d 1 k 1, τ.forgetColour = σ ∧
      τ.spatial (fun _ : Fin 1 => 0) = (σ.spatial fun _ => 0).colour C₀ hC₀ ∧
      τ.spatial (fun _ : Fin 1 => 1) = (σ.spatial fun _ => 1).colour C₁ hC₁ := by
  obtain ⟨K⟩ := h
  have : Nonempty B := ⟨C₀ (fun _ => 0, 0, ExtSimplex.vertex 0)⟩
  let L : C(ℝ × S, B) := ⟨fun z => K (projIcc 0 1 zero_le_one z.1, z.2),
    K.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨C, hC, hCΦ⟩ := exists_continuousOn_range (isEmbedding_of_time Φ hinj htime) L
  have hCσ : ∀ β, ContinuousOn C (GraphInf.support F E (σ.1.2 β)) := fun β => by
    rw [Subsingleton.elim (α := Fin 1) β 0, hrange]
    exact hC
  have hmap : Continuous fun f : TotalInf d 0 => f.2.2 := continuous_snd.comp continuous_snd
  refine ⟨σ.colour C hCσ, σ.forgetColour_colour C hCσ, ?_⟩
  have hend : ∀ (b : Fin 2) (c : C(S, B)) (C' : TotalInf d 0 → B)
      (hC' : ∀ β, ContinuousOn C' (GraphInf.support F E ((σ.spatial fun _ => b).1.2 β))),
      (∀ x, C' (atVertex (Φ (((ExtSimplex.vertex b).1 1 : ℝ), x))) = c x) →
      (∀ x, L (((ExtSimplex.vertex b).1 1 : ℝ), x) = c x) →
        (σ.colour C hCσ).spatial (fun _ : Fin 1 => b) = (σ.spatial fun _ => b).colour C' hC' := by
    intro b c C' hC' hc hL
    have hsub : ∀ β, MapsTo (TotalInf.map fun _ : Fin 1 => b)
        (GraphInf.support F E ((σ.spatial fun _ => b).1.2 β)) (GraphInf.support F E (σ.1.2 β)) := by
      rintro β _ ⟨z, hz, rfl⟩
      exact ⟨_, hz, rfl⟩
    have hcont : Continuous (TotalInf.map (d := d) fun _ : Fin 1 => b) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((ExtSimplex.continuous_map _).comp hmap))
    rw [StableStrTuple.spatial_colour _ σ C hCσ fun β =>
      (hCσ β).comp hcont.continuousOn (hsub β)]
    refine StableStrTuple.colour_congr _ _ _ fun β y hy => ?_
    have hy' := hsub β hy
    rw [Subsingleton.elim (α := Fin 1) β 0, hrange] at hy'
    obtain ⟨⟨t, x⟩, hx⟩ := hy'
    have hv : ExtSimplex.map (fun _ : Fin 1 => b) y.2.2 = ExtSimplex.vertex b := by
      rw [ExtSimplex.eq_vertex_zero y.2.2, ExtSimplex.map_vertex]
    have ht : t = (ExtSimplex.vertex b).1 1 := by
      rw [← htime t x, hx]
      exact congrArg (fun s : ExtSimplex 1 => s.1 1) hv
    subst ht
    have hyv : atVertex (Φ ((ExtSimplex.vertex b).1 1, x)) = y :=
      Prod.ext (congrArg (fun z => z.1) hx)
        (Prod.ext (congrArg (fun z => z.2.1) hx) (ExtSimplex.eq_vertex_zero y.2.2).symm)
    change C (TotalInf.map (fun _ : Fin 1 => b) y) = C' y
    rw [← hx, hCΦ, hL, ← hc, hyv]
  refine ⟨hend 0 c₀ C₀ hC₀ ?_ ?_, hend 1 c₁ C₁ hC₁ ?_ ?_⟩
  all_goals intro x
  all_goals simp [ExtSimplex.vertex, h₀, h₁, L]

end FusionFieldTheory

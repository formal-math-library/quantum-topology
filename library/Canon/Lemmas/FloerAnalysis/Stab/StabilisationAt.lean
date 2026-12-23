/-
Stabilisations at a named point.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian

/-!
# Stabilisations at a point

A stabilisation of a pointed diagram is a stabilisation at some point of its surface.  The point
may be moved by any orientation preserving diffeomorphism of the surface that fixes the circles,
the basepoints and the further points.

## Main definitions

* `FloerAnalysis.PointedDiagram.IsStabilisationAt`: a stabilisation at a given point.
* `FloerAnalysis.PointedDiagram.IsStabilisationMap`: a map forming the connected sum at a point,
  with no condition on marked points.

## Main results

* `FloerAnalysis.PointedDiagram.isStabilisation_iff`: some point is one of a stabilisation.
* `FloerAnalysis.PointedDiagram.IsStabilisationAt.of_diffeomorph`: moving the point.
* `FloerAnalysis.PointedDiagram.isStabilisationAt_iff`: a stabilisation at a point has such a map.
-/

open Set
open scoped Manifold ContDiff

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram) (z : Set D.Surface) (D' : PointedDiagram) (z' : Set D'.Surface)

/-- The diagram `D'` is a stabilisation of `D` at the point `p`: the connected sum with the torus
is formed there. -/
def IsStabilisationAt (p : D.Surface) : Prop :=
  ∃ (a b : Fin D'.d) (c : D'.Surface) (f : OpenPartialHomeomorph D.Surface D'.Surface),
    p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z ∧
    range (D'.lower a) ∩ range (D'.upper b) = {c} ∧
    f.source = {p}ᶜ ∧ f.target = (range (D'.lower a) ∪ range (D'.upper b))ᶜ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
    IsOrientationPreservingOn f f.source ∧
    range (range ∘ D'.lower) =
      insert (range (D'.lower a)) (range fun i => range (f ∘ D.lower i)) ∧
    range (range ∘ D'.upper) =
      insert (range (D'.upper b)) (range fun i => range (f ∘ D.upper i)) ∧
    f '' range D.w = range D'.w ∧ f '' z = z'

/-- A stabilisation is a stabilisation at some point. -/
theorem isStabilisation_iff : IsStabilisation D z D' z' ↔ ∃ p, IsStabilisationAt D z D' z' p :=
  Iff.rfl

/-- The map `f` forms the connected sum of `D` with a torus at `p` and carries the circles of `D`
to all but one lower and one upper circle of `D'`. -/
def IsStabilisationMap (p : D.Surface) (f : OpenPartialHomeomorph D.Surface D'.Surface) : Prop :=
  ∃ (a b : Fin D'.d) (c : D'.Surface),
    p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∧
    range (D'.lower a) ∩ range (D'.upper b) = {c} ∧
    f.source = {p}ᶜ ∧ f.target = (range (D'.lower a) ∪ range (D'.upper b))ᶜ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
    IsOrientationPreservingOn f f.source ∧
    range (range ∘ D'.lower) =
      insert (range (D'.lower a)) (range fun i => range (f ∘ D.lower i)) ∧
    range (range ∘ D'.upper) =
      insert (range (D'.upper b)) (range fun i => range (f ∘ D.upper i))

/-- A stabilisation at a point is given by such a map that carries the marked points. -/
theorem isStabilisationAt_iff {p : D.Surface} :
    IsStabilisationAt D z D' z' p ↔ ∃ f, IsStabilisationMap D D' p f ∧ p ∉ z ∧
      f '' range D.w = range D'.w ∧ f '' z = z' := by
  constructor
  · rintro ⟨a, b, c, f, hp, hc, hs, ht, hf, hf', ho, hl, hu, hw, hz⟩
    exact ⟨f, ⟨a, b, c, fun h => hp (Or.inl h), hc, hs, ht, hf, hf', ho, hl, hu⟩,
      fun h => hp (Or.inr h), hw, hz⟩
  · rintro ⟨f, ⟨a, b, c, hp, hc, hs, ht, hf, hf', ho, hl, hu⟩, hpz, hw, hz⟩
    exact ⟨a, b, c, f, fun h => h.elim hp hpz, hc, hs, ht, hf, hf', ho, hl, hu, hw, hz⟩

variable {D z D' z'}

/-- Such a map moves to every point that some orientation preserving diffeomorphism of the
surface, fixing the circles and the basepoints, carries to `p`. -/
theorem IsStabilisationMap.of_diffeomorph {p q : D.Surface}
    {f : OpenPartialHomeomorph D.Surface D'.Surface} (h : IsStabilisationMap D D' p f)
    (m : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hm : IsOrientationPreservingOn m univ)
    (hfix : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w, m x = x)
    (hq : m q = p) :
    ∃ g, IsStabilisationMap D D' q g ∧ ∀ x, g x = f (m x) := by
  obtain ⟨a, b, c, hp, hc, hsrc, htgt, hf, hf', hor, hl, hu⟩ := h
  refine ⟨m.toHomeomorph.toOpenPartialHomeomorph ≫ₕ f, ⟨a, b, c,
    fun hmem => hp ((hq.symm.trans (hfix q hmem)) ▸ hmem), hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun x => rfl⟩
  · ext x
    simp only [OpenPartialHomeomorph.trans_source, hsrc, mem_inter_iff, mem_preimage,
      mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h e => h.2 (e ▸ hq), fun h => ⟨mem_univ _,
      fun e => h (m.injective (e.trans hq.symm))⟩⟩
  · simp [htgt]
  · exact hf.comp m.contMDiff.contMDiffOn fun x hx => hx.2
  · exact m.symm.contMDiff.comp_contMDiffOn (hf'.mono inter_subset_left)
  · intro x hx
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ m) x : ℂ →L[ℝ] ℂ).det
    rw [det_mfderiv_comp (g := f) (f := m) (x := x)
      ((hf.contMDiffAt (f.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      (m.contMDiff.mdifferentiable (by simp) x)]
    exact mul_pos (hor _ hx.2) (hm x (mem_univ x))
  · rw [hl]
    refine congrArg (insert _) (congrArg range (funext fun i =>
      congrArg range (funext fun t => ?_)))
    exact congrArg f (hfix _ (Or.inl (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))).symm
  · rw [hu]
    refine congrArg (insert _) (congrArg range (funext fun i =>
      congrArg range (funext fun t => ?_)))
    exact congrArg f (hfix _ (Or.inl (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩)))).symm

/-- A stabilisation at `p` is one at every point that some orientation preserving diffeomorphism
of the surface, fixing the circles, the basepoints and the further points, carries to `p`. -/
theorem IsStabilisationAt.of_diffeomorph {p q : D.Surface} (h : IsStabilisationAt D z D' z' p)
    (m : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hm : IsOrientationPreservingOn m univ)
    (hfix : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z, m x = x)
    (hq : m q = p) : IsStabilisationAt D z D' z' q := by
  obtain ⟨f, hf, hpz, hw, hz⟩ := (isStabilisationAt_iff _ _ _ _).1 h
  obtain ⟨g, hg, hgf⟩ := hf.of_diffeomorph m hm (fun x hx => hfix x (Or.inl hx)) hq
  refine (isStabilisationAt_iff _ _ _ _).2
    ⟨g, hg, fun hqz => hpz ((hq.symm.trans (hfix q (Or.inr hqz))) ▸ hqz), ?_, ?_⟩
  · exact (Set.image_congr fun x hx =>
      (hgf x).trans (congrArg f (hfix x (Or.inl (Or.inr hx))))).trans hw
  · exact (Set.image_congr fun x hx => (hgf x).trans (congrArg f (hfix x (Or.inr hx)))).trans hz

end FloerAnalysis.PointedDiagram

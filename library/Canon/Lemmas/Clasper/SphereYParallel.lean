/-
The framed link of the Y-clasper of the 3-sphere: the inner parallels of its components are
meridians of the components clasped with them.
-/
import Canon.Lemmas.Clasper.ClaspSweep
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Knot.LinkFilling

/-!
# Parallels and meridians of the framed link of the Y-clasper of the 3-sphere

The framed link of the Y-clasper `Clasper.sphereY` of the 3-sphere has six components: at each
of the three slots of the node a component `B k`, the three forming Borromean rings, and at each
leaf a component `A k`, clasped with `B k`.  With the solid tori `T` of the model atlas (the
charts `Clasper.modelToSphere ∘ Clasper.flatYChart a`), indexed through `e` by the ends of the
edges, `(k, true)` at the leaf and `(k, false)` at the node:

* `Clasper.exists_homotopic_parallel_leaf`: the inner parallel `z ↦ T (arg z, -1)` of `A k` is
  freely homotopic in the complement of the link to the meridian `z ↦ T (0, z)` of `B k`, run
  backwards;
* `Clasper.exists_homotopic_parallel_node`: the inner parallel of `B k` is freely homotopic in
  the complement of the components `A 0`, `A 1`, `A 2` to the meridian of `A k`, run backwards.

Both homotopies are images of the sweep of the clasp `Clasper.claspSweep`.  So a homomorphism
from the fundamental group of the complement of the link that kills the six parallels kills the
meridians of the `B k`, and then, on the complement of the `A k`, their meridians as well: this
is how surgery along the link is seen to give a simply connected manifold.
-/

open scoped Manifold ContDiff unitInterval
open Metric

noncomputable section

namespace Clasper

/-- A continuous family of closed curves in an open subset gives a free homotopy there between
its two ends: if `F` is continuous on `ℝ × ℂ` and carries `[0, 1]` times the unit circle into
the open set `U`, then the closed curves `z ↦ F (0, z)` and `z ↦ F (1, z)` are homotopic as
maps into `U`. -/
theorem homotopic_of_forall_mem {X : Type*} [TopologicalSpace X] {U : TopologicalSpace.Opens X}
    {γ μ : C(Circle, U)} {F : ℝ × ℂ → X} (hF : Continuous F)
    (hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : Circle, F (τ, z) ∈ U)
    (h0 : ∀ z : Circle, F (0, z) = γ z) (h1 : ∀ z : Circle, F (1, z) = μ z) :
    γ.Homotopic μ := by
  have hc : Continuous fun p : I × Circle => (⟨F ((p.1 : ℝ), (p.2 : ℂ)), hmem _ p.1.2 p.2⟩ : U) :=
    Continuous.subtype_mk (hF.comp (by fun_prop)) _
  exact ⟨{ toContinuousMap := ⟨_, hc⟩
           map_zero_left := fun z => Subtype.ext (by simpa using h0 z)
           map_one_left := fun z => Subtype.ext (by simpa using h1 z) }⟩

section Sphere

variable {c : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c}
  (T : Knot.Tube L) (e : Fin c ≃ Fin 3 × Bool) {ρ : ℂ → ℂ}

/-- The solid torus at the `k`-th leaf of the Y-clasper of the 3-sphere, in the model. -/
theorem apply_symm_true_of_placeTube (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube (fun a => modelToSphere ∘ flatYChart a) ρ (flatYEnds.symm (e j)))
    (k : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    T (e.symm (k, true)) (t, w) = modelToSphere (slotRot k (stdFlip false (stdTube (t, w)))) := by
  rw [hT, Equiv.apply_symm_apply, placeTube_of_norm_le_one _ hρ _ t hw]
  show modelToSphere (slotRot k (stdFlip false (slotRot 0 (stdTube (t, w))))) = _
  rw [slotRot_zero_apply]

/-- The solid torus at the `k`-th slot of the node of the Y-clasper of the 3-sphere, in the
model. -/
theorem apply_symm_false_of_placeTube (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube (fun a => modelToSphere ∘ flatYChart a) ρ (flatYEnds.symm (e j)))
    (k : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    T (e.symm (k, false)) (t, w) = modelToSphere (slotRot k (stdTube (t, w))) := by
  rw [hT, Equiv.apply_symm_apply, placeTube_of_norm_le_one _ hρ _ t hw]
  rfl

/-- **The inner parallel of a leaf of the Y-clasper is a reversed meridian of the node.**  For
the solid tori of the model atlas of the Y-clasper of the 3-sphere, the inner parallel
`z ↦ T (arg z, -1)` of the solid torus at the `k`-th leaf is freely homotopic, in the complement
of any set of components of the framed link, to the meridian of the solid torus at the `k`-th
slot of the node, run backwards. -/
theorem exists_homotopic_parallel_leaf (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube (fun a => modelToSphere ∘ flatYChart a) ρ (flatYEnds.symm (e j)))
    (k : Fin 3) (S : Finset (Fin c)) :
    ∃ γ μ : C(Circle, L.complementOf S),
      (∀ z : Circle, (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T (e.symm (k, true)) ((z : ℂ).arg, -1)) ∧
      (∀ z : Circle, (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T (e.symm (k, false)) (0, ((z⁻¹ : Circle) : ℂ))) ∧ γ.Homotopic μ := by
  have hcont : Continuous fun q : ℝ × ℂ => modelToSphere (slotRot k (claspSweep q)) :=
    contMDiff_modelToSphere.continuous.comp
      ((contDiff_slotRot k).continuous.comp continuous_claspSweep)
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : Circle,
      modelToSphere (slotRot k (claspSweep (τ, z))) ∈ L.complementOf S := by
    intro τ hτ z
    have hch := claspSweep_mem_claspChamber hτ (Circle.norm_coe z)
    rw [Knot.Link.mem_complementOf]
    intro j _ t h
    rw [← T.core j t] at h
    obtain ⟨⟨m, b⟩, rfl⟩ := e.symm.surjective j
    cases b
    · rw [apply_symm_false_of_placeTube T e hρ hT m t (by simp)] at h
      exact slotRot_ne_slotRot_stdTube hch k m t (injective_modelToSphere h).symm
    · rw [apply_symm_true_of_placeTube T e hρ hT m t (by simp)] at h
      exact slotRot_ne_slotRot_stdFlip_stdTube hch k m t (injective_modelToSphere h).symm
  refine ⟨⟨fun z => ⟨_, hmem 0 ⟨le_rfl, zero_le_one⟩ z⟩,
      Continuous.subtype_mk (hcont.comp (by fun_prop)) _⟩,
    ⟨fun z => ⟨_, hmem 1 ⟨zero_le_one, le_rfl⟩ z⟩,
      Continuous.subtype_mk (hcont.comp (by fun_prop)) _⟩, fun z => ?_, fun z => ?_,
    homotopic_of_forall_mem hcont hmem (fun _ => rfl) (fun _ => rfl)⟩
  · show modelToSphere (slotRot k (claspSweep (0, z))) = _
    rw [claspSweep_zero (Circle.norm_coe z), apply_symm_true_of_placeTube T e hρ hT k _ (by simp)]
  · show modelToSphere (slotRot k (claspSweep (1, z))) = _
    rw [claspSweep_one (Circle.norm_coe z),
      apply_symm_false_of_placeTube T e hρ hT k 0 (Circle.norm_coe z⁻¹).le, Circle.coe_inv]

/-- **The inner parallel of the node of the Y-clasper is a reversed meridian of a leaf, once the
node is filled in.**  For the solid tori of the model atlas of the Y-clasper of the 3-sphere,
the inner parallel `z ↦ T (arg z, -1)` of the solid torus at the `k`-th slot of the node is
freely homotopic, in the complement of any set of components at the leaves, to the meridian of
the solid torus at the `k`-th leaf, run backwards. -/
theorem exists_homotopic_parallel_node (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube (fun a => modelToSphere ∘ flatYChart a) ρ (flatYEnds.symm (e j)))
    (k : Fin 3) (S : Finset (Fin c)) (hS : ∀ j ∈ S, (e j).2 = true) :
    ∃ γ μ : C(Circle, L.complementOf S),
      (∀ z : Circle, (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T (e.symm (k, false)) ((z : ℂ).arg, -1)) ∧
      (∀ z : Circle, (μ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T (e.symm (k, true)) (0, ((z⁻¹ : Circle) : ℂ))) ∧ γ.Homotopic μ := by
  have hflip : Continuous fun q : ℝ × ℂ => stdFlip false (claspSweep q) := by
    have h : (fun q : ℝ × ℂ => stdFlip false (claspSweep q)) =
        fun q => ((claspSweep q).1, 26 / 5 - (claspSweep q).2) :=
      funext fun q => stdFlip_false_apply _
    rw [h]
    exact (continuous_fst.comp continuous_claspSweep).prodMk
      (continuous_const.sub (continuous_snd.comp continuous_claspSweep))
  have hcont : Continuous fun q : ℝ × ℂ =>
      modelToSphere (slotRot k (stdFlip false (claspSweep q))) :=
    contMDiff_modelToSphere.continuous.comp ((contDiff_slotRot k).continuous.comp hflip)
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : Circle,
      modelToSphere (slotRot k (stdFlip false (claspSweep (τ, z)))) ∈ L.complementOf S := by
    intro τ hτ z
    have hch := claspSweep_mem_claspChamber hτ (Circle.norm_coe z)
    rw [Knot.Link.mem_complementOf]
    intro j hj t h
    rw [← T.core j t] at h
    have hb := hS j hj
    obtain ⟨⟨m, b⟩, rfl⟩ := e.symm.surjective j
    rw [Equiv.apply_symm_apply] at hb
    change b = true at hb
    subst hb
    rw [apply_symm_true_of_placeTube T e hρ hT m t (by simp)] at h
    exact slotRot_stdFlip_ne_slotRot_stdFlip_stdTube hch k m t (injective_modelToSphere h).symm
  refine ⟨⟨fun z => ⟨_, hmem 0 ⟨le_rfl, zero_le_one⟩ z⟩,
      Continuous.subtype_mk (hcont.comp (by fun_prop)) _⟩,
    ⟨fun z => ⟨_, hmem 1 ⟨zero_le_one, le_rfl⟩ z⟩,
      Continuous.subtype_mk (hcont.comp (by fun_prop)) _⟩, fun z => ?_, fun z => ?_,
    homotopic_of_forall_mem hcont hmem (fun _ => rfl) (fun _ => rfl)⟩
  · show modelToSphere (slotRot k (stdFlip false (claspSweep (0, z)))) = _
    rw [claspSweep_zero (Circle.norm_coe z), stdFlip_false_involutive,
      apply_symm_false_of_placeTube T e hρ hT k _ (by simp)]
  · show modelToSphere (slotRot k (stdFlip false (claspSweep (1, z)))) = _
    rw [claspSweep_one (Circle.norm_coe z),
      apply_symm_true_of_placeTube T e hρ hT k 0 (Circle.norm_coe z⁻¹).le, Circle.coe_inv]

end Sphere

end Clasper

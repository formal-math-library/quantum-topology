/-
A map that is a diffeomorphism on each member of an open cover, and injective on their union.
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Maps covered by diffeomorphisms

Diffeomorphisms of a vector space that agree on the overlaps of open sets, and send a point of
one set and a point of another to one place only if the first lies in both sets, give a map of
the union that is inverse to a smooth map of the union of the images.  Maps of slices made of a
few explicit moves, each on its own region, arise in this way: only the overlaps and the
disjointness of the images are to be checked.

## Main results

* `FarFloer.HaydenSundberg.exists_inverse_of_cover`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- **Diffeomorphisms matched on a cover** give a map of the union of the cover with a smooth
inverse on the union of the images, which is open. -/
theorem exists_inverse_of_cover (W : ι → Set E) (hW : ∀ i, IsOpen (W i))
    (Φ : ι → (E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)) (hagree : ∀ i j, EqOn (Φ i) (Φ j) (W i ∩ W j))
    (hinj : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, Φ i x = Φ j y → x ∈ W j) :
    IsOpen (⋃ i, Φ i '' W i) ∧ ∃ ψ ψ' : E → E, (∀ i, EqOn ψ (Φ i) (W i)) ∧
      (∀ x ∈ ⋃ i, W i, ψ x ∈ ⋃ i, Φ i '' W i ∧ ψ' (ψ x) = x ∧ ContDiffAt ℝ ∞ ψ x) ∧
      ∀ y ∈ ⋃ i, Φ i '' W i, ψ' y ∈ ⋃ i, W i ∧ ψ (ψ' y) = y ∧ ContDiffAt ℝ ∞ ψ' y := by
  classical
  have hopen : ∀ i, IsOpen (Φ i '' W i) := fun i =>
    (Φ i).toHomeomorph.isOpenMap _ (hW i)
  let ψ : E → E := fun x => if h : ∃ i, x ∈ W i then Φ h.choose x else x
  let ψ' : E → E := fun y => if h : ∃ i, y ∈ Φ i '' W i then (Φ h.choose).symm y else y
  have hψ : ∀ i, EqOn ψ (Φ i) (W i) := fun i x hx => by
    have h : ∃ i, x ∈ W i := ⟨i, hx⟩
    simp only [ψ, dif_pos h]
    exact hagree _ i ⟨h.choose_spec, hx⟩
  have hψ' : ∀ i, EqOn ψ' (Φ i).symm (Φ i '' W i) := fun i y hy => by
    have h : ∃ i, y ∈ Φ i '' W i := ⟨i, hy⟩
    simp only [ψ', dif_pos h]
    have hj := h.choose_spec
    generalize h.choose = j at hj ⊢
    obtain ⟨z, hz, hzy⟩ := hj
    obtain ⟨x, hx, rfl⟩ := hy
    have hzi : z ∈ W i := hinj _ i z hz x hx hzy
    have hzx : z = x := (Φ i).injective ((hagree i j ⟨hzi, hz⟩).trans hzy)
    subst hzx
    rw [(Φ i).symm_apply_apply, ← hzy, (Φ j).symm_apply_apply]
  refine ⟨isOpen_iUnion hopen, ψ, ψ', hψ, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hψ i hi]
    refine ⟨mem_iUnion.2 ⟨i, x, hi, rfl⟩, ?_, ?_⟩
    · rw [hψ' i ⟨x, hi, rfl⟩]
      exact (Φ i).symm_apply_apply x
    · exact (Φ i).contMDiff.contDiff.contDiffAt.congr_of_eventuallyEq
        ((hψ i).eventuallyEq_of_mem ((hW i).mem_nhds hi))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    have hsm : ContDiffAt ℝ ∞ ψ' y :=
      (Φ i).symm.contMDiff.contDiff.contDiffAt.congr_of_eventuallyEq
      ((hψ' i).eventuallyEq_of_mem ((hopen i).mem_nhds hi))
    refine ⟨?_, ?_, hsm⟩
    all_goals
      obtain ⟨x, hx, rfl⟩ := hi
      rw [hψ' i ⟨x, hx, rfl⟩, (Φ i).symm_apply_apply]
    · exact mem_iUnion.2 ⟨i, hx⟩
    · exact hψ i hx

end FarFloer.HaydenSundberg

end

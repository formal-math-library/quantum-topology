import Canon.Lemmas.Algebra.Homology.HomologyMultiples
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Cohomology modulo a regular scalar

Let additive maps from a complex of modules over a ring onto a complex of modules over another ring
have the multiples of a scalar as kernels. If the scalar is regular on the first complex and on its
cohomology, then the cohomology of the second complex is that of the first one modulo the scalar.

## Main results

* `CochainComplex.exists_homology_quotient`
-/

noncomputable section

universe u u' v v'

open CategoryTheory HomologicalComplex

namespace CochainComplex

variable {R : Type u} {R' : Type u'} [Ring R] [Ring R'] {K : CochainComplex (ModuleCat.{v} R) ℤ}
  {K' : CochainComplex (ModuleCat.{v'} R') ℤ} {u : ∀ i, K.X i →+ K'.X i}

/-- The differential of a cycle vanishes. -/
theorem d_iCycles_apply (i j : ℤ) (z : K.cycles i) : K.d i j (K.iCycles i z) = 0 :=
  congrArg (fun g : K.cycles i ⟶ K.X j => g z) (K.iCycles_d i j)

/-- A class vanishes exactly when its cycle is a boundary. -/
theorem homologyπ_add_one_apply_eq_zero_iff (i : ℤ) (z : K.cycles (i + 1)) :
    K.homologyπ (i + 1) z = 0 ↔ ∃ w, K.d i (i + 1) w = K.iCycles (i + 1) z := by
  have h := homologyπ_apply_eq_zero_iff (i + 1) z
  rwa [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)] at h

/-- Additive maps of complexes act on the cohomology. -/
theorem exists_homology_addMonoidHom (hu : ∀ i j x, u j (K.d i j x) = K'.d i j (u i x)) (i : ℤ) :
    ∃ g : K.homology i →+ K'.homology i, ∀ (z : K.cycles i) (z' : K'.cycles i),
      u i (K.iCycles i z) = K'.iCycles i z' → g (K.homologyπ i z) = K'.homologyπ i z' := by
  have h1 (z : K.cycles i) : ∃ z', K'.iCycles i z' = u i (K.iCycles i z) :=
    exists_iCycles_apply i _ (by rw [← hu, d_iCycles_apply, map_zero])
  choose γ hγ using h1
  let γ' : K.cycles i →+ K'.cycles i := AddMonoidHom.mk' γ fun z w => iCycles_injective i <| by
    rw [hγ, map_add, map_add, map_add, hγ, hγ]
  let π : K.cycles i →+ K.homology i := (K.homologyπ i).hom.toAddMonoidHom
  have hπ : Function.Surjective π := exists_homologyπ_apply i
  let ρ : K.cycles i →+ K'.homology i := (K'.homologyπ i).hom.toAddMonoidHom.comp γ'
  have hρ : π.ker ≤ ρ.ker := fun z hz => by
    obtain ⟨w, hw⟩ := (homologyπ_apply_eq_zero_iff i z).1 hz
    exact (homologyπ_apply_eq_zero_iff i (γ z)).2 ⟨u _ w, by rw [hγ, ← hu, hw]⟩
  refine ⟨π.liftOfSurjective hπ ⟨ρ, hρ⟩, fun z z' hz => ?_⟩
  have h2 := π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨ρ, hρ⟩ z
  exact h2.trans (congrArg (K'.homologyπ i) (iCycles_injective i ((hγ z).trans hz)))

/-- **Cohomology modulo a regular scalar** `r`, which may generate the kernels only after
multiplication by a scalar `s` that acts as the identity on the second complex. -/
theorem exists_homology_quotient (hu : ∀ i j x, u j (K.d i j x) = K'.d i j (u i x))
    (hu' : ∀ i, Function.Surjective (u i)) {r s : R} (hr : ∀ i x, u i (r • x) = 0)
    (hs : ∀ i x, u i (s • x) = u i x) (hrs : ∀ i x, u i x = 0 → ∃ y, r • y = s • x)
    (hrK : ∀ i (x : K.X i), r • x = 0 → x = 0)
    (hrH : ∀ i (x : K.homology i), r • x = 0 → x = 0) (i : ℤ) :
    ∃ g : K.homology i →+ K'.homology i, Function.Surjective g ∧
      (∀ x, g x = 0 ↔ ∃ y, r • y = s • x) ∧ (∀ (a : R) (a' : R'),
        (∀ x, u i (a • x) = a' • u i x) → ∀ x, g (a • x) = a' • g x) ∧
      ∀ (φ : K ⟶ K) (φ' : K' ⟶ K'), (∀ x, u i (φ.f i x) = φ'.f i (u i x)) →
        ∀ x, g (homologyMap φ i x) = homologyMap φ' i (g x) := by
  obtain ⟨g, hg⟩ := exists_homology_addMonoidHom hu i
  have hdd (i : ℤ) (x : K.X i) : K.d (i + 1) (i + 1 + 1) (K.d i (i + 1) x) = 0 :=
    congrArg (fun g : K.X i ⟶ K.X _ => g x) (K.d_comp_d i (i + 1) _)
  have hcycle (i : ℤ) (x : K.X i) (hx : K.d i (i + 1) x = 0) : ∃ z, K.iCycles i z = x :=
    exists_iCycles_apply i x (by rwa [CochainComplex.next])
  have hlift (i : ℤ) (z : K.cycles i) : ∃ z', u i (K.iCycles i z) = K'.iCycles i z' :=
    (exists_iCycles_apply i (u i (K.iCycles i z))
      (by rw [← hu, d_iCycles_apply, map_zero])).imp fun _ h => h.symm
  refine ⟨g, fun y => ?_, fun x => ⟨fun hx => ?_, ?_⟩, fun a a' ha x => ?_, fun φ φ' hφ x => ?_⟩
  · obtain ⟨z', rfl⟩ := exists_homologyπ_apply i y
    obtain ⟨x, hx⟩ := hu' i (K'.iCycles i z')
    obtain ⟨w, hw⟩ := hrs (i + 1) (K.d i (i + 1) x) (by rw [hu, hx, d_iCycles_apply])
    obtain ⟨z, rfl⟩ := hcycle (i + 1) w
      (hrK _ _ (by rw [← map_smul, hw, map_smul, hdd, smul_zero]))
    obtain ⟨v, hv⟩ := (homologyπ_add_one_apply_eq_zero_iff i z).1 <| hrH _ _ <| by
      rw [← map_smul, homologyπ_add_one_apply_eq_zero_iff]
      exact ⟨s • x, by rw [map_smul, map_smul, hw]⟩
    obtain ⟨z₁, hz₁⟩ := hcycle i (s • x - r • v)
      (by rw [map_sub, map_smul, map_smul, hv, hw, sub_self])
    exact ⟨K.homologyπ i z₁, hg z₁ z' (by rw [hz₁, map_sub, hs, hx, hr, sub_zero])⟩
  · obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, sub_add_cancel i 1⟩
    obtain ⟨z, rfl⟩ := exists_homologyπ_apply (i + 1) x
    obtain ⟨z', hz'⟩ := hlift _ z
    rw [hg z z' hz', homologyπ_add_one_apply_eq_zero_iff, ← hz'] at hx
    obtain ⟨y', hy'⟩ := hx
    obtain ⟨y, rfl⟩ := hu' i y'
    obtain ⟨w, hw⟩ := hrs (i + 1) (K.iCycles _ z - K.d i (i + 1) y)
      (by rw [map_sub, hu, hy', sub_self])
    obtain ⟨z₁, rfl⟩ := hcycle (i + 1) w (hrK _ _ (by
      rw [← map_smul, hw, map_smul, map_sub, d_iCycles_apply, hdd, sub_self, smul_zero]))
    refine ⟨K.homologyπ _ z₁, ?_⟩
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, homologyπ_add_one_apply_eq_zero_iff]
    exact ⟨-(s • y), by
      rw [map_sub, map_smul, map_smul, hw, map_neg, map_smul, smul_sub, sub_sub_cancel_left]⟩
  · rintro ⟨y, hy⟩
    have h (x) : g (s • x) = g x := by
      obtain ⟨z, rfl⟩ := exists_homologyπ_apply i x
      obtain ⟨z', hz'⟩ := hlift _ z
      rw [← map_smul, hg z z' hz']
      exact hg _ _ (by rw [map_smul, hs, hz'])
    obtain ⟨z, rfl⟩ := exists_homologyπ_apply i y
    rw [← h, ← hy, ← map_smul, hg (r • z) 0, map_zero]
    rw [map_zero, map_smul, hr]
  · obtain ⟨z, rfl⟩ := exists_homologyπ_apply i x
    obtain ⟨z', hz'⟩ := hlift _ z
    rw [← map_smul, hg z z' hz', ← map_smul]
    exact hg _ _ (by rw [map_smul, ha, map_smul, hz'])
  · obtain ⟨z, rfl⟩ := exists_homologyπ_apply i x
    obtain ⟨z', hz'⟩ := hlift _ z
    rw [homologyMap_π_apply, hg z z' hz', homologyMap_π_apply]
    exact hg _ _ (by rw [iCycles_cyclesMap_apply, hφ, hz', iCycles_cyclesMap_apply])

end CochainComplex

end

/-
Unipotent linear maps between the free modules on one set of generators.
-/
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.WellFounded

/-!
# Unipotent maps of free modules

A linear map of the free module on a finite set `G` of generators that has the coefficient one on
the diagonal, and otherwise strictly lowers a function on the generators, is invertible.  The
inverse has the same shape, and it respects every reflexive transitive relation on the generators
that the map respects.  The continuation maps of Floer complexes are of this kind for the area
of domains: the constant disks give the diagonal, and every other disk has positive area.

## Main results

* `FloerAnalysis.exists_inverse_of_unipotent`: the inverse, with the shape of its coefficients.
* `FloerAnalysis.exists_inverse_chainMap_of_unipotent`: the inverse of a unipotent chain map is a
  chain map.
-/

namespace FloerAnalysis

variable {R : Type*} [CommRing R] {G Γ : Type*} [Finite G] [Preorder Γ]

/-- A linear map with unit diagonal that strictly lowers `A` off the diagonal has a right
inverse of the same shape, respecting the same relations. -/
theorem exists_rightInverse_of_unipotent (f : (G →₀ R) →ₗ[R] (G →₀ R)) (A : G → Γ)
    (P : G → G → Prop) (hrefl : ∀ x, P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    (hdiag : ∀ x, f (Finsupp.single x 1) x = 1)
    (hlow : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → y ≠ x → A y < A x)
    (hP : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → P x y) :
    ∃ g : (G →₀ R) →ₗ[R] (G →₀ R), f.comp g = LinearMap.id ∧
      (∀ x, g (Finsupp.single x 1) x = 1) ∧
      (∀ x y, g (Finsupp.single x 1) y ≠ 0 → y ≠ x → A y < A x) ∧
      ∀ x y, g (Finsupp.single x 1) y ≠ 0 → P x y := by
  classical
  have hwf : WellFounded fun y x : G => A y < A x := by
    have : IsTrans G fun y x : G => A y < A x := ⟨fun a b c h h' => lt_trans h h'⟩
    have : Std.Irrefl fun y x : G => A y < A x := ⟨fun a => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ x, ∃ v : G →₀ R, f v = Finsupp.single x 1 ∧ v x = 1 ∧
      (∀ y, v y ≠ 0 → y ≠ x → A y < A x) ∧ ∀ y, v y ≠ 0 → P x y := by
    intro x
    induction x using hwf.induction with
    | _ x ih =>
    set u : G →₀ R := f (Finsupp.single x 1) - Finsupp.single x 1 with hu
    have hux : ∀ y, u y ≠ 0 → A y < A x ∧ P x y := by
      intro y hy
      by_cases hxy : y = x
      · subst hxy
        simp [hu, hdiag] at hy
      · simp [hu, hxy] at hy
        exact ⟨hlow x y hy hxy, hP x y hy⟩
    choose! v hv hvd hvl hvP using ih
    refine ⟨Finsupp.single x 1 - u.sum fun y c => c • v y, ?_, ?_⟩
    · rw [map_sub, map_finsuppSum]
      have : (u.sum fun y c => f (c • v y)) = u.sum fun y c => Finsupp.single y c := by
        refine Finsupp.sum_congr fun y hy => ?_
        rw [map_smul, hv y (hux y (Finsupp.mem_support_iff.mp hy)).1, Finsupp.smul_single_one]
      rw [this, Finsupp.sum_single, hu, sub_sub_cancel]
    · have hw : ∀ z, (u.sum fun y c => c • v y) z ≠ 0 → A z < A x ∧ P x z := by
        intro z hz
        rw [Finsupp.sum_apply] at hz
        obtain ⟨y, hy, hyz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
        obtain ⟨hyA, hyP⟩ := hux y (Finsupp.mem_support_iff.mp hy)
        have hvz : v y z ≠ 0 := fun h => hyz (by simp [h])
        refine ⟨?_, htrans x y z hyP (hvP y hyA z hvz)⟩
        by_cases hzy : z = y
        · exact hzy ▸ hyA
        · exact lt_trans (hvl y hyA z hvz hzy) hyA
      have hwx : (u.sum fun y c => c • v y) x = 0 := by
        by_contra h
        exact lt_irrefl _ (hw x h).1
      set w := u.sum fun y c => c • v y
      refine ⟨by rw [Finsupp.sub_apply, hwx]; simp, fun y hy hxy => ?_, fun y hy => ?_⟩
      · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hxy, zero_sub, neg_ne_zero] at hy
        exact (hw y hy).1
      · by_cases hxy : y = x
        · exact hxy ▸ hrefl x
        · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hxy, zero_sub, neg_ne_zero] at hy
          exact (hw y hy).2
  choose v hv hvd hvl hvP using key
  refine ⟨Finsupp.linearCombination R v, ?_, ?_, ?_, ?_⟩
  · ext x : 2
    simp [hv]
  · simpa using hvd
  · simpa using hvl
  · simpa using hvP

/-- A linear map with unit diagonal that strictly lowers `A` off the diagonal is invertible; the
inverse has the same shape and respects the same reflexive transitive relations. -/
theorem exists_inverse_of_unipotent (f : (G →₀ R) →ₗ[R] (G →₀ R)) (A : G → Γ)
    (P : G → G → Prop) (hrefl : ∀ x, P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    (hdiag : ∀ x, f (Finsupp.single x 1) x = 1)
    (hlow : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → y ≠ x → A y < A x)
    (hP : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → P x y) :
    ∃ g : (G →₀ R) →ₗ[R] (G →₀ R), f.comp g = LinearMap.id ∧ g.comp f = LinearMap.id ∧
      ∀ x y, g (Finsupp.single x 1) y ≠ 0 → P x y := by
  by_contra hG
  obtain ⟨g, hfg, hgd, hgl, hgP⟩ :=
    exists_rightInverse_of_unipotent f A P hrefl htrans hdiag hlow hP
  obtain ⟨g', hgg', -, -, -⟩ :=
    exists_rightInverse_of_unipotent g A P hrefl htrans hgd hgl hgP
  have hg' : g' = f := by
    calc g' = (f.comp g).comp g' := by rw [hfg, LinearMap.id_comp]
      _ = f.comp (g.comp g') := by rw [LinearMap.comp_assoc]
      _ = f := by rw [hgg', LinearMap.comp_id]
  exact hG ⟨g, hfg, hg' ▸ hgg', hgP⟩

/-- A unipotent chain map from `(δ)` to `(δ')` is an isomorphism of complexes: its inverse is a
chain map from `(δ')` to `(δ)` that respects the same relations. -/
theorem exists_inverse_chainMap_of_unipotent (f δ δ' : (G →₀ R) →ₗ[R] (G →₀ R)) (A : G → Γ)
    (P : G → G → Prop) (hrefl : ∀ x, P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    (hdiag : ∀ x, f (Finsupp.single x 1) x = 1)
    (hlow : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → y ≠ x → A y < A x)
    (hP : ∀ x y, f (Finsupp.single x 1) y ≠ 0 → P x y)
    (hchain : δ'.comp f = f.comp δ) :
    ∃ g : (G →₀ R) →ₗ[R] (G →₀ R), f.comp g = LinearMap.id ∧ g.comp f = LinearMap.id ∧
      δ.comp g = g.comp δ' ∧ ∀ x y, g (Finsupp.single x 1) y ≠ 0 → P x y := by
  by_contra hG
  obtain ⟨g, hfg, hgf, hgP⟩ := exists_inverse_of_unipotent f A P hrefl htrans hdiag hlow hP
  refine hG ⟨g, hfg, hgf, ?_, hgP⟩
  calc δ.comp g = ((g.comp f).comp δ).comp g := by rw [hgf, LinearMap.id_comp]
    _ = g.comp ((f.comp δ).comp g) := by simp only [LinearMap.comp_assoc]
    _ = g.comp ((δ'.comp f).comp g) := by rw [hchain]
    _ = g.comp δ' := by rw [LinearMap.comp_assoc, hfg, LinearMap.comp_id]

end FloerAnalysis

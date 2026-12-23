import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoProjection
import Canon.Lemmas.ComplementaryLemmas.ModularBlock.Lift

/-!
# The block of `GL₂` over the field with two elements in characteristic three

The group of the fixed points of Frobenius in `GL₂` over a field `k` of characteristic two is the
group of the six invertible matrices over the field with two elements.  In characteristic three it
has a single block, with the subgroup `D` of order three as its defect group.  If `k` has a
primitive third root of unity, then the centraliser of `D` in `GL₂` is the centraliser of a
cocharacter, the non-split torus, and the Borel subgroup of this cocharacter is not stable under
Frobenius.

## Main definitions

* `ComplementaryLemmas.GLTwoBlock.fixedEquiv`: the isomorphism from the matrices over the field with two
  elements to the fixed points.
* `ComplementaryLemmas.GLTwoBlock.defectGroup`: the subgroup `D` of order three.
* `ComplementaryLemmas.GLTwoBlock.nonsplit`: the cocharacter.

## Main results

* `ComplementaryLemmas.GLTwoBlock.isBlockIdempotent_one_of_isLocalHom`, `isDefectGroup_iff`: the block and
  its defect group over a local ring with residue characteristic three
* `ComplementaryLemmas.GLTwoBlock.dynamicLevi_nonsplit`
* `ComplementaryLemmas.GLTwoBlock.map_dynamicParabolic_nonsplit_ne`
-/

noncomputable section

open HopfAlgebra HopfPoint Matrix ComplementaryLemmas.GLTwoFrobenius ComplementaryLemmas.GLTwoProjection
open scoped MatrixGroups

namespace ComplementaryLemmas.GLTwoBlock

section SL

/-- An element of order three of `SL₂` over the field with two elements. -/
abbrev companion : SL(2, ZMod 2) := ⟨!![0, 1; 1, 1], by decide⟩

theorem orderOf_companion : orderOf companion = 3 :=
  orderOf_eq_prime (by decide) (by decide)

theorem mem_zpowers_companion_iff (g : SL(2, ZMod 2)) :
    g ∈ Subgroup.zpowers companion ↔ g * companion = companion * g := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ((Commute.refl companion).zpow_left n).eq
  · intro h
    have h' : ∀ g : SL(2, ZMod 2), g * companion = companion * g →
        g = companion ^ 0 ∨ g = companion ^ 1 ∨ g = companion ^ 2 := by
      decide
    rcases h' g h with rfl | rfl | rfl <;> exact Subgroup.npow_mem_zpowers _ _

theorem index_zpowers_companion : (Subgroup.zpowers companion).index = 2 := by
  have h1 := (Subgroup.zpowers companion).card_mul_index
  rw [Nat.card_zpowers, orderOf_companion, Nat.card_eq_fintype_card,
    show Fintype.card SL(2, ZMod 2) = 3 * 2 by decide] at h1
  exact mul_left_cancel₀ three_ne_zero h1

end SL

variable (k : Type) [Field k] [CharP k 2]

/-- The point of a matrix with entries in the field with two elements. -/
def point : SL(2, ZMod 2) →* Points k (GLTwo k) k :=
  (pointsEquiv k k).toMonoidHom.comp
    ((GeneralLinearGroup.map (ZMod.castHom (dvd_refl 2) k)).comp SpecialLinearGroup.toGL)

theorem toMatrix_point (g : SL(2, ZMod 2)) :
    toMatrix (point k g) = g.1.map (ZMod.castHom (dvd_refl 2) k) :=
  congrArg Units.val ((pointsEquiv k k).symm_apply_apply _)

omit [CharP k 2] in
theorem toMatrix_pointsEnd (p f : ℕ) [Fact p.Prime] [CharP k p] (g : Points k (GLTwo k) k) :
    toMatrix (pointsEnd (frobenius k p f) k g) = (toMatrix g).map (iterateFrobenius k p f) := by
  obtain ⟨g, rfl⟩ := (pointsEquiv k k).surjective g
  rw [pointsEnd_pointsEquiv]
  refine (congrArg Units.val ((pointsEquiv k k).symm_apply_apply _)).trans ?_
  have h := congrArg Units.val ((pointsEquiv k k).symm_apply_apply g)
  have h' : toMatrix (pointsEquiv k k g) = g.val := h
  rw [h']
  rfl

theorem pointsEnd_eq_iff (g : Points k (GLTwo k) k) :
    pointsEnd (frobenius k 2 1) k g = g ↔ ∀ i j, toMatrix g i j ^ 2 = toMatrix g i j := by
  rw [← toMatrix_injective.eq_iff, toMatrix_pointsEnd, ← Matrix.ext_iff]
  simp only [Matrix.map_apply, iterateFrobenius_def, pow_one]

/-- The matrices with entries in the field with two elements are the fixed points of Frobenius. -/
def fixedEquiv : SL(2, ZMod 2) ≃* (pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _) :=
  have hinj : Function.Injective (ZMod.castHom (dvd_refl 2) k) := RingHom.injective _
  MulEquiv.ofBijective ((point k).codRestrict _ fun g => (pointsEnd_eq_iff k _).2 fun i j => by
    rw [toMatrix_point, Matrix.map_apply, ← map_pow]
    congr 1
    generalize g.1 i j = a
    revert a
    decide) (by
    constructor
    · intro g h e
      have e' := congrArg (fun x => toMatrix x.1) e
      exact Subtype.ext (Matrix.map_injective hinj
        ((toMatrix_point k g).symm.trans (e'.trans (toMatrix_point k h))))
    · rintro ⟨x, hx⟩
      have h : ∀ i j, ∃ a : ZMod 2, ZMod.castHom (dvd_refl 2) k a = toMatrix x i j := fun i j => by
        have h2 := (pointsEnd_eq_iff k x).1 hx i j
        obtain h0 | h1 := mul_eq_zero.1
          (show toMatrix x i j * (toMatrix x i j - 1) = 0 by linear_combination h2)
        · exact ⟨0, by rw [h0, map_zero]⟩
        · exact ⟨1, by rw [map_one, sub_eq_zero.1 h1]⟩
      choose a ha using h
      have h1 : (Matrix.of a).map (ZMod.castHom (dvd_refl 2) k) = toMatrix x := Matrix.ext ha
      have h2 : (Matrix.of a).det ≠ 0 := fun h0 => by
        have h3 := ((isUnit_iff_isUnit_det _).1 (isUnit_toMatrix x)).ne_zero
        rw [← h1] at h3
        exact h3 ((RingHom.map_det (ZMod.castHom (dvd_refl 2) k) _).symm.trans (by
          rw [h0, map_zero]))
      have h3 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact ⟨⟨Matrix.of a, h3 _ h2⟩,
        Subtype.ext (toMatrix_injective ((toMatrix_point k _).trans h1))⟩)

instance : Finite ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) :=
  .of_equiv _ (fixedEquiv k).toEquiv

/-- The subgroup of order three. -/
def defectGroup : Subgroup ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _)) :=
  (Subgroup.zpowers companion).map (fixedEquiv k).toMonoidHom

theorem isPGroup_defectGroup : IsPGroup 3 (defectGroup k) :=
  (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, orderOf_companion, pow_one])).map _

theorem index_defectGroup : (defectGroup k).index = 2 :=
  (Subgroup.index_map_of_bijective (f := (fixedEquiv k).toMonoidHom) (fixedEquiv k).bijective
    (Subgroup.zpowers companion)).trans index_zpowers_companion

instance : (defectGroup k).Normal :=
  Subgroup.normal_of_index_eq_two (index_defectGroup k)

theorem mem_defectGroup_iff (g : SL(2, ZMod 2)) :
    fixedEquiv k g ∈ defectGroup k ↔ g * companion = companion * g := by
  rw [defectGroup, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, mem_zpowers_companion_iff]

theorem centralizer_defectGroup : Subgroup.centralizer (defectGroup k : Set _) = defectGroup k := by
  ext x
  obtain ⟨g, rfl⟩ := (fixedEquiv k).surjective x
  rw [mem_defectGroup_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    have h1 := h _ ((mem_defectGroup_iff k companion).2 rfl)
    rw [← map_mul, ← map_mul] at h1
    exact ((fixedEquiv k).injective h1).symm
  · rintro h _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have h1 : Commute (companion ^ n) g := (show Commute companion g from h.symm).zpow_left n
    show fixedEquiv k _ * fixedEquiv k g = fixedEquiv k g * fixedEquiv k _
    rw [← map_mul, ← map_mul]
    exact congrArg _ h1.eq

section Block

variable (K : Type*) [Field K] [CharP K 3]

/-- In characteristic three the group has a single block. -/
theorem isBlockIdempotent_one : IsBlockIdempotent
    (1 : MonoidAlgebra K ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))) :=
  ModularBlock.isBlockIdempotent_one (isPGroup_defectGroup k) (centralizer_defectGroup k).le

variable {K} {O : Type*} [CommRing O] (π : O →+* K) [IsLocalHom π]

include π in
/-- The group has a single block over a local ring with residue characteristic three. -/
theorem isBlockIdempotent_one_of_isLocalHom : IsBlockIdempotent
    (1 : MonoidAlgebra O ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))) :=
  ModularBlock.isBlockIdempotent_of_mapRingHom π .one Set.one_mem_center (by
    rw [map_one]
    exact isBlockIdempotent_one k K)

variable {k} (he : IsBlockIdempotent
  (1 : MonoidAlgebra O ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))))

include π in
/-- Its defect group is the subgroup of order three. -/
theorem isDefectGroup_iff
    {D : Subgroup ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))} :
    MonoidAlgebra.IsDefectGroup he D ↔ D = defectGroup k := by
  have h : ¬ 3 ∣ (defectGroup k).index := by
    rw [index_defectGroup]
    decide
  constructor
  · intro hD
    obtain ⟨a, rfl⟩ := ModularBlock.exists_eq_conj_smul he π (isPGroup_defectGroup k) h hD
    exact Subgroup.Normal.conj_smul_eq_self a _
  · rintro rfl
    exact ModularBlock.isDefectGroup_one he π (isPGroup_defectGroup k) h

variable (k K) in
/-- The defect group in characteristic three. -/
theorem isDefectGroup_defectGroup :
    MonoidAlgebra.IsDefectGroup (isBlockIdempotent_one k K) (defectGroup k) :=
  (isDefectGroup_iff (RingHom.id K) _).2 rfl

/-- It is the only one. -/
theorem eq_defectGroup {D : Subgroup ((pointsEnd (frobenius k 2 1) k).eqLocus (MonoidHom.id _))}
    (h : MonoidAlgebra.IsDefectGroup (isBlockIdempotent_one k K) D) : D = defectGroup k :=
  (isDefectGroup_iff (RingHom.id K) _).1 h

end Block

section Cocharacter

omit [CharP k 2] in
/-- An algebraically closed field has a root of `X ^ 2 + X + 1`. -/
theorem exists_root [IsAlgClosed k] : ∃ a : k, a ^ 2 + a + 1 = 0 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial k)
    (by
      have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial k).degree = 2 := by compute_degree!
      rw [this]
      decide)
  exact ⟨a, by simpa using ha⟩

variable {k} {a : k} (ha : a ^ 2 + a + 1 = 0)

omit [CharP k 2] in
include ha in
theorem det_projection : (!![a ^ 2, 1; 1, a] : Matrix (Fin 2) (Fin 2) k).det = 0 := by
  rw [det_fin_two_of]
  linear_combination (a - 1) * ha

include ha in
theorem sum_projection : (!![a ^ 2, 1; 1, a] : Matrix (Fin 2) (Fin 2) k) 0 0 +
    (!![a ^ 2, 1; 1, a] : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by
  have := CharTwo.two_eq_zero (R := k)
  simp
  linear_combination ha - this

/-- The cocharacter of the non-split torus, for a primitive third root of unity `a`. -/
def nonsplit : GLTwo k →ₐc[k] LaurentPolynomial k :=
  GLTwoProjection.cocharacter (sum_projection ha) (det_projection ha)

theorem mem_dynamicLevi_nonsplit_iff (g : Points k (GLTwo k) k) :
    g ∈ dynamicLevi (nonsplit ha) k ↔ g * point k companion = point k companion * g := by
  have h : (!![a ^ 2, 1; 1, a] : Matrix (Fin 2) (Fin 2) k) =
      toMatrix (point k companion) + a ^ 2 • (1 : Matrix (Fin 2) (Fin 2) k) := by
    have := CharTwo.two_eq_zero (R := k)
    rw [toMatrix_point]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination -ha + a * this
  rw [nonsplit, GLTwoProjection.mem_dynamicLevi_iff, ← toMatrix_injective.eq_iff, map_mul, map_mul,
    h, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, add_left_inj]

/-- The centraliser of the defect group is the non-split torus. -/
theorem dynamicLevi_nonsplit : dynamicLevi (nonsplit ha) k = Subgroup.centralizer
    ((defectGroup k).map (Subgroup.subtype _) : Set (Points k (GLTwo k) k)) := by
  ext g
  rw [mem_dynamicLevi_nonsplit_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    have h1 : Commute (point k companion ^ n) g :=
      (show Commute (point k companion) g from h.symm).zpow_left n
    rw [← map_zpow] at h1
    exact h1.eq
  · intro h
    exact (h _ ⟨_, ⟨_, ⟨1, rfl⟩, rfl⟩, congrArg (point k) (zpow_one companion)⟩).symm

/-- The non-split torus is commutative. -/
theorem mul_comm_of_mem_dynamicLevi_nonsplit {x y : Points k (GLTwo k) k}
    (hx : x ∈ dynamicLevi (nonsplit ha) k) (hy : y ∈ dynamicLevi (nonsplit ha) k) :
    x * y = y * x := by
  have h (g : Points k (GLTwo k) k) (hg : g ∈ dynamicLevi (nonsplit ha) k) :
      toMatrix g 0 1 = toMatrix g 1 0 ∧ toMatrix g 1 1 = toMatrix g 0 0 + toMatrix g 1 0 := by
    have h := congrArg toMatrix ((mem_dynamicLevi_nonsplit_iff ha g).1 hg)
    rw [map_mul, map_mul, toMatrix_point] at h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 0) 1
    simp [mul_apply, Fin.sum_univ_two] at h1 h2
    exact ⟨h1, by rw [← h2, h1]⟩
  obtain ⟨h1, h2⟩ := h x hx
  obtain ⟨h3, h4⟩ := h y hy
  apply toMatrix_injective
  rw [map_mul, map_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, h1, h2, h3, h4] <;> ring

/-- The Borel subgroup of the cocharacter is not stable under Frobenius. -/
theorem map_dynamicParabolic_nonsplit_ne : (dynamicParabolic (nonsplit ha) k).map
    (pointsEnd (frobenius k 2 1) k) ≠ dynamicParabolic (nonsplit ha) k := by
  have h2 := CharTwo.two_eq_zero (R := k)
  have h3 : a ^ 3 = 1 := by linear_combination (a - 1) * ha
  obtain ⟨g, hg⟩ := exists_toMatrix_eq (k := k) (M := !![0, a ^ 2; a, 0])
    ((isUnit_iff_isUnit_det _).2 (by
      rw [det_fin_two_of, zero_mul, zero_sub]
      exact (IsUnit.of_mul_eq_one (1 : k) (by linear_combination h3)).neg))
  intro h
  have h4 : g ∈ dynamicParabolic (nonsplit ha) k := by
    rw [nonsplit, mem_dynamicParabolic_iff, hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination ha - (1 + a) * h2 - (1 + a) * h3
    · linear_combination -ha + h2 + (1 - a ^ 2) * h3
    · linear_combination -ha + h2 + (1 - a) * h3
    · linear_combination -ha + a * h2 - h3
  have h5 := h.le ⟨g, h4, rfl⟩
  have h6 : (!![0, a ^ 2; a, 0] : Matrix (Fin 2) (Fin 2) k).map (iterateFrobenius k 2 1) =
      !![0, a; a ^ 2, 0] := by
    ext i j
    rw [Matrix.map_apply, iterateFrobenius_def, pow_one]
    fin_cases i <;> fin_cases j <;> simp
    linear_combination a * h3
  rw [nonsplit, mem_dynamicParabolic_iff, toMatrix_pointsEnd, hg, h6] at h5
  have h7 := congrFun (congrFun h5 0) 0
  simp at h7
  exact one_ne_zero (α := k) (by linear_combination -h7 - (1 + a) * h3)

end Cocharacter

end ComplementaryLemmas.GLTwoBlock

/-
Diagrams cut by a line in a unitary ribbon category: positivity.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnitaryColours

/-!
# Positivity of diagrams cut by a line

A closed diagram cut by a horizontal line which meets it in the ends of pairs of opposite
directions is a composite `x` followed by the upside down of some `y`.  In a unitary ribbon
category with positive dimensions its scalar is a positive hermitian form of the morphisms of `x`
and `y`.  The adjoint is only asked to have no isotropic vectors, so a form of this kind has one
sign on every space of morphisms from the unit object; the sign is computed on the row of cups.

## Main results

* `Canon.UnitaryStructure.exists_real_mul_normSq`: the form has one sign.
* `Canon.SlicedTangle.eval_comp_upsideDown`: the scalar of a cut diagram as a form.
* `Canon.SlicedTangle.re_sum_endScalar_comp_upsideDown_nonneg`: positivity.
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing ComplexConjugate

namespace Canon

universe v u w i

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

namespace UnitaryStructure

variable (U : UnitaryStructure C) [HasScalarEnd_o ℂ (𝟙_ C)] {X : C}

/-- The scalar of `u` followed by the adjoint of `v`, for morphisms from the unit object. -/
def pairing (u v : 𝟙_ C ⟶ X) : ℂ :=
  endScalar ℂ (u ≫ U.dagger v)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem conj_pairing (u v : 𝟙_ C ⟶ X) : conj (U.pairing u v) = U.pairing v u := by
  refine (endScalar_eq_iff.2 ?_).symm
  have h := congrArg U.dagger (endScalar_smul_id (k := ℂ) (u ≫ U.dagger v))
  rw [U.dagger_smul, U.dagger_comp, U.dagger_dagger,
    show U.dagger (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) from U.toMonoidalUnitaryStructure.dagger_id' _] at h
  exact h.symm

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem pairing_add_smul (f v : 𝟙_ C ⟶ X) (s : ℂ) :
    U.pairing (f + s • v) (f + s • v) = U.pairing f f + conj s * U.pairing f v +
      s * U.pairing v f + s * conj s * U.pairing v v := by
  simp only [pairing, U.dagger_add, U.dagger_smul, Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_smul, Linear.smul_comp, endScalar_add, endScalar_smul]
  ring

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The square norm of a linear combination. -/
theorem pairing_sum_smul {ι : Type i} (S : Finset ι) (z : ι → ℂ) (u : ι → (𝟙_ C ⟶ X)) :
    U.pairing (∑ p ∈ S, z p • u p) (∑ p ∈ S, z p • u p) =
      ∑ p ∈ S, ∑ q ∈ S, z p * conj (z q) * U.pairing (u p) (u q) := by
  have hdag : U.dagger (∑ p ∈ S, z p • u p) = ∑ q ∈ S, conj (z q) • U.dagger (u q) :=
    (map_sum (AddMonoidHom.mk' (fun f : 𝟙_ C ⟶ X => U.dagger f) U.dagger_add) _ S).trans
      (Finset.sum_congr rfl fun q _ => U.dagger_smul _ _)
  rw [pairing, hdag, Preadditive.sum_comp, endScalar_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Linear.smul_comp, Preadditive.comp_sum, endScalar_smul, endScalar_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Linear.comp_smul, endScalar_smul, pairing]
  ring

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem eq_zero_of_pairing_self {v : 𝟙_ C ⟶ X} (h : U.pairing v v = 0) : v = 0 := by
  have h' : v ≫ U.dagger v = 0 := by
    rw [← endScalar_smul_id (k := ℂ) (v ≫ U.dagger v), show endScalar ℂ (v ≫ U.dagger v) = 0 from h,
      zero_smul]
  have hv : U.dagger v = 0 := U.eq_zero_of_dagger_comp_self _ (by rw [U.dagger_dagger]; exact h')
  rw [← U.dagger_dagger v, hv]
  simpa using U.dagger_smul (0 : ℂ) (0 : X ⟶ 𝟙_ C)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An anisotropic hermitian form has one sign: every square norm is a nonnegative multiple of
that of a given non-zero vector. -/
theorem exists_real_mul_normSq {v₀ : 𝟙_ C ⟶ X} (hv₀ : U.pairing v₀ v₀ ≠ 0) (f : 𝟙_ C ⟶ X) :
    ∃ t : ℝ, 0 ≤ t ∧ U.pairing f f = t * U.pairing v₀ v₀ := by
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.1 (U.conj_pairing f f)
  obtain ⟨b, hb⟩ := Complex.conj_eq_iff_real.1 (U.conj_pairing v₀ v₀)
  have hb0 : b ≠ 0 := fun h => hv₀ (by rw [hb, h, Complex.ofReal_zero])
  refine ⟨a / b, ?_, by rw [ha, hb, ← Complex.ofReal_mul, div_mul_cancel₀ _ hb0]⟩
  by_contra hneg
  push Not at hneg
  set c := U.pairing f v₀
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℂ, w ≠ 0 ∧ conj w * c + w * conj c = 0 := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hc]⟩
    · refine ⟨Complex.I * c, mul_ne_zero Complex.I_ne_zero hc, ?_⟩
      rw [map_mul, Complex.conj_I]
      ring
  have hn : (0 : ℝ) < Complex.normSq w := Complex.normSq_pos.2 hw0
  set r : ℝ := √(-(a / b) / Complex.normSq w)
  have hr : r * r = -(a / b) / Complex.normSq w :=
    Real.mul_self_sqrt (div_nonneg (by linarith) hn.le)
  set s : ℂ := r * w
  have hab : s * conj s * b = -(a : ℂ) := by
    have hns : s * conj s = (-(a / b) : ℝ) := by
      rw [Complex.mul_conj, Complex.normSq_mul, Complex.normSq_ofReal, hr,
        div_mul_cancel₀ _ hn.ne']
    rw [hns, ← Complex.ofReal_mul, ← Complex.ofReal_neg, neg_mul, div_mul_cancel₀ _ hb0]
  have hz : f + s • v₀ = 0 := U.eq_zero_of_pairing_self <| by
    have hcross : conj s * c + s * conj c = 0 := by
      have : (r : ℂ) * (conj w * c + w * conj c) = 0 := by rw [hw, mul_zero]
      rw [← this]
      simp only [s, map_mul, Complex.conj_ofReal]
      ring
    rw [U.pairing_add_smul, ← U.conj_pairing f v₀, ha, hb]
    linear_combination hcross + hab
  have hf : f = -s • v₀ := by rw [eq_neg_of_add_eq_zero_left hz, neg_smul]
  have : (a : ℂ) = s * conj s * b := by
    rw [← ha, hf, pairing, U.dagger_smul, Linear.comp_smul, Linear.smul_comp, smul_smul,
      endScalar_smul, map_neg, ← hb]
    simp only [pairing]
    ring
  rw [hab] at this
  have ha0 : (2 : ℂ) * a = 0 := by linear_combination this
  have : a = 0 := by simpa using ha0
  simp [this] at hneg

end UnitaryStructure

namespace SlicedTangle

open RibbonCategory

variable [RightRigidCategory C] [RibbonCategory C] [HasScalarEnd_o ℂ (𝟙_ C)] {κ : Type w}
  {F : κ → C} {U : UnitaryStructure C} {a : κ → ℂ} (h : DaggerDuality F U a)

/-- The ends of a row of pairs of opposite directions, one pair for each colour. -/
def cutPairEnds : List κ → List (TangleEnd κ)
  | [] => []
  | c :: l => (c, true) :: (c, false) :: cutPairEnds l

include h

omit [HasScalarEnd_o ℂ (𝟙_ C)] in
/-- A diagram followed by one upside down evaluates to the composite with the adjoint, divided by
the weight of the line of ends between them. -/
theorem eval_comp_upsideDown {s : List (TangleEnd κ)} (x y : SlicedTangle κ (NoCoupon κ) [] s) :
    (x.comp y.upsideDown).eval F (noCouponMap F) = (upwardWeight a s)⁻¹ •
      (x.eval F (noCouponMap F) ≫ U.dagger (y.eval F (noCouponMap F))) := by
  have hy : U.dagger (y.eval F (noCouponMap F)) =
      upwardWeight a s • y.upsideDown.eval F (noCouponMap F) := by
    have := dagger_evalPath h y.slices y.isPath
    rwa [show upwardWeight a ([] : List (TangleEnd κ)) = 1 from rfl, div_one] at this
  rw [hy, eval_comp, Linear.comp_smul, smul_smul,
    inv_mul_cancel₀ (upwardWeight_ne_zero h.ne_zero s), one_smul]

variable (hd : ∀ c, ∃ r : ℝ, 0 < r ∧ qdim ℂ (F c) = r)
include hd

/-- Divided by the weight of the ends, the square norm of a morphism from the unit object to a row
of pairs of opposite directions is a nonnegative real number. -/
theorem exists_real_normSq_div_upwardWeight (l : List κ)
    (f : 𝟙_ C ⟶ endsObject F (cutPairEnds l)) :
    ∃ t : ℝ, 0 ≤ t ∧ U.pairing f f / upwardWeight a (cutPairEnds l) = t := by
  suffices H : ∃ (v : 𝟙_ C ⟶ endsObject F (cutPairEnds l)) (t : ℝ), 0 < t ∧
      U.pairing v v / upwardWeight a (cutPairEnds l) = t by
    obtain ⟨v, t, ht, hv⟩ := H
    have hv0 : U.pairing v v ≠ 0 := fun h0 => by
      rw [h0, zero_div] at hv
      exact ht.ne' (Complex.ofReal_eq_zero.1 hv.symm)
    obtain ⟨u, hu, hf⟩ := U.exists_real_mul_normSq hv0 f
    exact ⟨u * t, mul_nonneg hu ht.le,
      by rw [hf, mul_div_assoc, hv, Complex.ofReal_mul]⟩
  clear f
  induction l with
  | nil =>
    refine ⟨𝟙 _, 1, one_pos, ?_⟩
    rw [show upwardWeight a (cutPairEnds ([] : List κ)) = 1 from rfl, div_one, Complex.ofReal_one]
    exact endScalar_eq_iff.2 (((Category.id_comp _).trans
      (U.toMonoidalUnitaryStructure.dagger_id' _)).trans (one_smul ℂ _).symm)
  | cons c l ih =>
    obtain ⟨v, t, ht, hv⟩ := ih
    obtain ⟨r, hr, hcr⟩ := hd c
    set g : endsObject F ([] : List (TangleEnd κ)) ⟶ endsObject F [(c, true), (c, false)] :=
      (Generator.cup (Coupon := NoCoupon κ) (c, true)).eval F (noCouponMap F)
    have hg : g ≫ U.dagger g = (a c * qdim ℂ (F c)) • 𝟙 _ := by
      have hc : catDim (F c) = qdim ℂ (F c) • 𝟙 (𝟙_ C) := (endScalar_smul_id _).symm
      simp only [g, Generator.eval]
      erw [U.dagger_comp, U.toMonoidalUnitaryStructure.dagger_whiskerLeft, U.dagger_rightUnitor_inv,
        dagger_cupMap h]
      erw [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
        Category.id_comp, Linear.comp_smul]
      show a c • (η_ (F c) (F c)ᘁ ≫ leftEvaluation (F c)) = _
      rw [coevaluation_leftEvaluation, hc, smul_smul]
      rfl
    have hp : U.dagger (padEnds F [] (cutPairEnds l) g) = padEnds F [] (cutPairEnds l) (U.dagger g) :=
      dagger_padEnds [] _ g
    refine ⟨v ≫ padEnds F [] (cutPairEnds l) g, r * t, mul_pos hr ht, ?_⟩
    have hgg : padEnds F [] (cutPairEnds l) g ≫ padEnds F [] (cutPairEnds l) (U.dagger g) =
        (a c * qdim ℂ (F c)) • 𝟙 _ := by
      rw [← padEnds_comp, hg, padEnds_smul]
      congr 1
      exact padEnds_eqToHom F [] _ rfl
    have hn : endScalar ℂ ((v ≫ padEnds F [] (cutPairEnds l) g) ≫
        U.dagger (v ≫ padEnds F [] (cutPairEnds l) g)) = a c * qdim ℂ (F c) * U.pairing v v := by
      rw [U.dagger_comp, hp, Category.assoc, reassoc_of% hgg, Linear.smul_comp,
        Category.id_comp, Linear.comp_smul, endScalar_smul]
      rfl
    change endScalar ℂ _ / _ = _
    erw [hn]
    have hw : upwardWeight a (cutPairEnds (c :: l)) = a c * upwardWeight a (cutPairEnds l) := by
      simp [upwardWeight, cutPairEnds]
    rw [hw, hcr, mul_assoc, mul_div_mul_left _ _ (h.ne_zero c), mul_div_assoc, hv,
      Complex.ofReal_mul]

/-- The scalars of diagrams cut along one row of pairs of opposite directions form a positive
semidefinite matrix. -/
theorem re_sum_endScalar_comp_upsideDown_nonneg {ι : Type i} (S : Finset ι) (z : ι → ℂ)
    (l : List κ) (x : ι → SlicedTangle κ (NoCoupon κ) [] (cutPairEnds l)) :
    0 ≤ (∑ p ∈ S, ∑ q ∈ S, z p * conj (z q) *
      endScalar ℂ (X := 𝟙_ C) (((x p).comp (x q).upsideDown).eval F (noCouponMap F))).re := by
  set v : 𝟙_ C ⟶ endsObject F (cutPairEnds l) := ∑ p ∈ S, z p • (x p).eval F (noCouponMap F)
  obtain ⟨t, ht, hv⟩ := exists_real_normSq_div_upwardWeight h hd l v
  suffices H : ∑ p ∈ S, ∑ q ∈ S, z p * conj (z q) *
      endScalar ℂ (X := 𝟙_ C) (((x p).comp (x q).upsideDown).eval F (noCouponMap F)) =
      U.pairing v v / upwardWeight a (cutPairEnds l) by
    rw [H, hv]
    exact ht
  rw [show U.pairing v v = _ from U.pairing_sum_smul S z
    (fun p => (x p).eval F (noCouponMap F)), Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [eval_comp_upsideDown h, div_eq_mul_inv, mul_assoc _ _ (upwardWeight a (cutPairEnds l))⁻¹]
  exact congrArg _ ((endScalar_smul _ _).trans (mul_comm _ _))

end SlicedTangle

end Canon

end

/-
Opers for sl₂ and the group of adjoint type.
-/
import Canon.Lemmas.ComplementaryLemmas.SlTwoCoordinates
import Canon.RepresentationTheory.GeometricLanglands.Oper.Nilpotent

/-!
# Nilpotent opers for `sl₂`

The Chevalley generators of `sl₂` give a datum `slTwoDatum k` for nilpotent opers.  Elements of
`S ⊗ sl₂` are written `comb k x y z = x f + y h + z e`.

* The Borel subgroup `B(S)` of the group of adjoint type, which is defined by its action on the Lie
  algebra, consists of the conjugations `adj k a b` by the matrices with rows `a, b` and `0, 1`
  (`adj_mem`, `exists_eq_adj`).
* `gauge_adj_iff`: the action of these elements on connections.
* `bijective_normalForm`: every nilpotent oper is `t ∂_t + t f + v(t) e` for exactly one series `v`.
* `gaugeRel_unit`: the connections `t ∂_t + t f` and `t ∂_t + u t f` are the same oper for every
  unit `u`.

For every semisimple Lie algebra, gauge equivalence is an equivalence relation
(`equivalence_gaugeRel`).
-/

noncomputable section

open LieAlgebra PowerSeries TensorProduct
open LieAlgebra.Sl2Chevalley LieAlgebra.SpecialLinear

namespace ComplementaryLemmas.AdjointOper

attribute [local instance 100] LieRing.ofAssociativeRing

section Borel

variable (k : Type*) [Field k] [CharZero k] {S : Type*} [CommRing S] [Algebra k S]

/-- The Chevalley generators of `sl₂`. -/
def slTwoDatum : BorelGaugeDatum Unit (cartan k) where
  toBasis := basis k
  finiteDimensional := inferInstance
  isKilling := inferInstance

/-- An element lies in the Borel subalgebra if its coefficient of `f` is zero. -/
theorem comb_mem_borel_iff (x y z : S) :
    comb k x y z ∈ (slTwoDatum k).borel.toSubmodule.baseChange S ↔ x = 0 := by
  constructor
  · intro hx
    have h1 : (slTwoDatum k).borel ≤ upper k := by
      refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ (⟨-, rfl⟩ | ⟨-, rfl⟩)
      · exact (h_val k).2.2
      · exact (e_val k).2.2
    have h2 : (slTwoDatum k).borel.toSubmodule.baseChange S ≤ LinearMap.ker (entry k 1 0) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      have h3 : m.val 1 0 = 0 := h1 hm
      change entry k 1 0 (1 ⊗ₜ m) = 0
      rw [entry_tmul, h3, map_zero, mul_zero]
    exact (entry_comb k x y z).1.symm.trans (h2 hx)
  · rintro rfl
    rw [comb, zero_tmul, zero_add]
    exact add_mem (Submodule.tmul_mem_baseChange_of_mem _
        (LieSubalgebra.subset_lieSpan (Or.inl ⟨(), rfl⟩)))
      (Submodule.tmul_mem_baseChange_of_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨(), rfl⟩)))

/-- Two is a unit in an algebra over a field of characteristic zero. -/
theorem isUnit_two (k : Type*) [Field k] [CharZero k] (S : Type*) [CommRing S] [Algebra k S] :
    IsUnit (2 : S) := by
  rw [← map_ofNat (algebraMap k S)]
  exact (IsUnit.mk0 2 two_ne_zero).map _

/-- The multiples of `f`. -/
theorem tmul_f (s : S) (i : Unit) : s ⊗ₜ[k] (slTwoDatum k).f i = comb k s 0 0 := by
  rw [comb, zero_tmul, zero_tmul, add_zero, add_zero]
  rfl

/-- Conjugations by upper triangular matrices lie in the Borel subgroup. -/
theorem adj_mem (a : Sˣ) (b : S) : adj k a b ∈ (slTwoDatum k).arcBorel S := by
  have h := a.mul_inv
  refine ⟨fun v w => ?_, fun v => ?_, fun i => ⟨a⁻¹, ?_⟩⟩
  · rw [← comb_entry k v, ← comb_entry k w]
    change adjEnd k a b _ = ⁅adjEnd k a b _, adjEnd k a b _⁆
    rw [lie_comb, adjEnd_comb, adjEnd_comb, adjEnd_comb, lie_comb, comb_eq_iff]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · rw [← comb_entry k v]
    change adjEnd k a b _ ∈ _ ↔ _
    rw [adjEnd_comb, comb_mem_borel_iff, comb_mem_borel_iff, Units.mul_right_eq_zero]
  · change adjEnd k a b _ - _ ∈ _
    rw [tmul_f, tmul_f, adjEnd_comb, comb_sub, comb_mem_borel_iff, mul_one, sub_self]

/-- The Borel subgroup consists of the conjugations by upper triangular matrices. -/
theorem exists_eq_adj {g : LinearMap.GeneralLinearGroup S (S ⊗[k] sl (Fin 2) k)}
    (hg : g ∈ (slTwoDatum k).arcBorel S) : ∃ (a : Sˣ) (b : S), g = adj k a b := by
  obtain ⟨h1, h2, h3⟩ := hg
  obtain ⟨c, hc⟩ := h3 ()
  obtain ⟨x, y, z, hf⟩ : ∃ x y z, g.1 (comb k 1 0 0) = comb k x y z :=
    ⟨_, _, _, (comb_entry k _).symm⟩
  obtain ⟨x', s, r, hh⟩ : ∃ x y z, g.1 (comb k 0 1 0) = comb k x y z :=
    ⟨_, _, _, (comb_entry k _).symm⟩
  obtain ⟨x'', q, p, he⟩ : ∃ x y z, g.1 (comb k 0 0 1) = comb k x y z :=
    ⟨_, _, _, (comb_entry k _).symm⟩
  rw [tmul_f, tmul_f, hf, comb_sub, comb_mem_borel_iff, sub_eq_zero] at hc
  have hx' := (h2 (comb k 0 1 0)).2 ((comb_mem_borel_iff k _ _ _).2 rfl)
  have hx'' := (h2 (comb k 0 0 1)).2 ((comb_mem_borel_iff k _ _ _).2 rfl)
  rw [hh, comb_mem_borel_iff] at hx'
  rw [he, comb_mem_borel_iff] at hx''
  subst hc hx' hx''
  have e1 := h1 (comb k 0 1 0) (comb k 0 0 1)
  have e2 := h1 (comb k 0 0 1) (comb k 1 0 0)
  have e3 := h1 (comb k 0 1 0) (comb k 1 0 0)
  rw [lie_comb, hh, he, lie_comb] at e1
  rw [lie_comb, hf, he, lie_comb] at e2
  rw [lie_comb, hh, hf, lie_comb] at e3
  have n1 : comb k (2 * (0 * 0 - 1 * 0) : S) (0 * 0 - 0 * 1) (2 * (1 * 1 - 0 * 0)) =
      (2 : S) • comb k 0 0 1 := by
    rw [← comb_smul]
    congr 1 <;> ring
  have n2 : comb k (2 * (0 * 0 - 0 * 1) : S) (1 * 1 - 0 * 0) (2 * (0 * 0 - 1 * 0)) =
      comb k (0 : S) 1 0 := by
    congr 1 <;> ring
  have n3 : comb k (2 * (0 * 0 - 1 * 1) : S) (0 * 1 - 0 * 0) (2 * (1 * 0 - 0 * 0)) =
      (-2 : S) • comb k 1 0 0 := by
    rw [← comb_smul]
    congr 1 <;> ring
  rw [n1, map_smul, he, ← comb_smul, comb_eq_iff] at e1
  rw [n2, hh, comb_eq_iff] at e2
  rw [n3, map_smul, hf, ← comb_smul, comb_eq_iff] at e3
  have u := isUnit_two k S
  have hq : q = 0 := u.mul_left_cancel (by linear_combination e1.2.1)
  have hs : s = 1 := c.isUnit.mul_left_cancel (u.mul_left_cancel (by linear_combination e3.1))
  subst hq hs
  have hp : p = ↑c⁻¹ := by
    rw [← mul_one p, ← c.mul_inv, ← mul_assoc]
    linear_combination -(↑c⁻¹ : S) * e2.2.1
  subst hp
  refine ⟨c⁻¹, ↑c⁻¹ * y, Units.ext (ext_comb k ?_ ?_ ?_)⟩
  · change _ = adjEnd k _ _ _
    rw [hf, adjEnd_comb, comb_eq_iff, inv_inv]
    refine ⟨(mul_one _).symm, by linear_combination (-y) * c.mul_inv, ?_⟩
    have hz : 2 * z = r * y := u.mul_left_cancel (by linear_combination -e3.2.2)
    exact u.mul_left_cancel (by linear_combination hz + y * e2.2.2 + (2 * ↑c⁻¹ * y ^ 2) * c.mul_inv)
  · change _ = adjEnd k _ _ _
    rw [hh, adjEnd_comb, comb_eq_iff, inv_inv]
    exact ⟨by ring, by ring, by linear_combination e2.2.2⟩
  · change _ = adjEnd k _ _ _
    rw [he, adjEnd_comb, comb_eq_iff, inv_inv]
    exact ⟨by ring, by ring, by ring⟩

end Borel

section Gauge

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- The connection `t ∂_t + A`, applied to `x f + y h + z e`. -/
theorem eulerConnection_comb (A : R⟦X⟧ ⊗[k] sl (Fin 2) k) (x y z : R⟦X⟧) :
    eulerConnection A (comb k x y z) =
      comb k (X * d⁄dX R x) (X * d⁄dX R y) (X * d⁄dX R z) + ⁅A, comb k x y z⁆ := rfl

variable [CharZero k]

/-- The gauge transform of `t ∂_t + x f + y h + z e`. -/
theorem gauge_adj_iff (a : R⟦X⟧ˣ) (b x y z x' y' z' : R⟦X⟧) :
    (∀ v, (adj k a b).1 (eulerConnection (comb k x y z) v) =
      eulerConnection (comb k x' y' z') ((adj k a b).1 v)) ↔
      x = x' * (a : R⟦X⟧) ∧
        2 * ((a : R⟦X⟧) * y') = 2 * ((a : R⟦X⟧) * y + b * x) - X * d⁄dX R (a : R⟦X⟧) ∧
        z' = (a : R⟦X⟧) * z + b ^ 2 * (↑a⁻¹ : R⟦X⟧) * x - X * d⁄dX R b - 2 * b * y' := by
  have h := a.mul_inv
  have u := isUnit_two k R⟦X⟧
  have h0 : d⁄dX R (2 : R⟦X⟧) = 0 := by simpa using (d⁄dX R).map_natCast 2
  constructor
  · intro H
    have H1 := H (comb k 0 0 1)
    have H2 := H (comb k 0 1 0)
    change adjEnd k a b _ = eulerConnection _ (adjEnd k a b _) at H1 H2
    rw [eulerConnection_comb, lie_comb, ← comb_add, adjEnd_comb, adjEnd_comb, eulerConnection_comb,
      lie_comb, ← comb_add, comb_eq_iff] at H1 H2
    simp only [map_zero, Derivation.map_one_eq_zero, mul_zero, mul_one, sub_zero, zero_sub,
      zero_add, add_zero, map_neg, Derivation.leibniz, smul_eq_mul, h0] at H1 H2
    obtain ⟨-, H3, H4⟩ := H1
    refine ⟨neg_injective H3, by linear_combination -H4, u.mul_left_cancel ?_⟩
    linear_combination H2.2.2
  · rintro ⟨h1, h2, h3⟩ v
    have h4 : d⁄dX R (↑a⁻¹ : R⟦X⟧) = - (↑a⁻¹ * ↑a⁻¹ * d⁄dX R (a : R⟦X⟧)) := by
      have := congr_arg (d⁄dX R) h
      simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul] at this
      grind
    rw [← comb_entry k v]
    change adjEnd k a b _ = eulerConnection _ (adjEnd k a b _)
    rw [eulerConnection_comb, lie_comb, ← comb_add, adjEnd_comb, adjEnd_comb, eulerConnection_comb,
      lie_comb, ← comb_add, comb_eq_iff]
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, h0, h4]
    generalize entry k 1 0 v = c1, entry k 0 0 v = c2, entry k 0 1 v = c3
    generalize d⁄dX R c1 = d1, d⁄dX R c2 = d2, d⁄dX R c3 = d3
    refine ⟨?_, ?_, ?_⟩
    · grind
    · grind
    · grind

end Gauge

section Equivalence

variable {ι k 𝔤 : Type*} [Fintype ι] [Field k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {H : LieSubalgebra k 𝔤} (D : BorelGaugeDatum ι H) {R : Type*} [CommRing R] [Algebra k R]

/-- Gauge equivalence is an equivalence relation. -/
theorem equivalence_gaugeRel : Equivalence (D.GaugeRel (R := R)) where
  refl _ := ⟨1, one_mem _, fun _ => rfl⟩
  symm := by
    rintro A A' ⟨g, hg, h⟩
    have hi (x) : g.1 (g⁻¹.1 x) = x := LinearMap.congr_fun g.mul_inv x
    have hi' (x) : g⁻¹.1 (g.1 x) = x := LinearMap.congr_fun g.inv_mul x
    exact ⟨g⁻¹, inv_mem hg, fun x => by rw [← hi' (eulerConnection A _), h, hi]⟩
  trans := by
    rintro A A' A'' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨g' * g, mul_mem hg' hg, fun x => ?_⟩
    rw [Units.val_mul, Module.End.mul_apply, h, h', Module.End.mul_apply]

end Equivalence

section NormalForm

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- The value of `x f + y h + z e` at `t = 0`. -/
theorem rTensor_comb (x y z : R⟦X⟧) : (atZero k R).toLinearMap.rTensor (sl (Fin 2) k)
    (comb k x y z) = comb k (constantCoeff x) (constantCoeff y) (constantCoeff z) := rfl

variable [CharZero k]

/-- The coefficients of an oper form. -/
theorem operMatrix_eq {d : Unit → ℕ} (F : OperForm (slTwoDatum k) R d) {y z : R⟦X⟧}
    (h : F.q = comb k 0 y z) : BorelGaugeDatum.operMatrix F = comb k (X ^ d () * F.φ ()) y z := by
  rw [BorelGaugeDatum.operMatrix, Fintype.sum_unique, h, tmul_f, ← comb_add, add_zero, zero_add,
    zero_add]

/-- An element of the Borel subalgebra is nilpotent if its coefficient of `h` is zero. -/
theorem isNilpotent_ad_iff [IsReduced R] (y z : R) :
    IsNilpotent (LieAlgebra.ad R (R ⊗[k] sl (Fin 2) k) (comb k 0 y z)) ↔ y = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have h1 (n : ℕ) : ((LieAlgebra.ad R (R ⊗[k] sl (Fin 2) k) (comb k 0 y z)) ^ n) (comb k 0 0 1) =
        comb k 0 0 ((2 * y) ^ n) := by
      induction n with
      | zero => rw [pow_zero, pow_zero, Module.End.one_apply]
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, ad_apply, lie_comb, comb_eq_iff]
        exact ⟨by ring, by ring, by ring⟩
    have h2 := h1 n
    rw [hn, LinearMap.zero_apply, eq_comm] at h2
    have h3 : comb k (0 : R) 0 0 = 0 := by simp only [comb, zero_tmul, add_zero]
    rw [← h3, comb_eq_iff] at h2
    exact (isUnit_two k R).mul_right_eq_zero.1 (eq_zero_of_pow_eq_zero h2.2.2)
  · rintro rfl
    refine ⟨3, LinearMap.ext fun v => ?_⟩
    rw [← comb_entry k v, pow_succ, pow_succ, pow_one, Module.End.mul_apply, Module.End.mul_apply,
      ad_apply, ad_apply, ad_apply, lie_comb, lie_comb, lie_comb, LinearMap.zero_apply]
    simp [comb]

/-- The oper `t ∂_t + t f + v(t) e`. -/
def normalForm [IsReduced R] (v : R⟦X⟧) : (slTwoDatum k).LambdaNilpForm R 1 where
  φ _ := 1
  isUnit_φ _ := by rw [map_one]; exact isUnit_one
  q := comb k 0 0 v
  q_mem := (comb_mem_borel_iff k _ _ _).2 rfl
  isNilpotent_residue := by
    rw [operMatrix_eq k _ rfl, rTensor_comb, mul_one, Pi.one_apply, pow_one, constantCoeff_X,
      map_zero, isNilpotent_ad_iff]

/-- The coefficients of `t ∂_t + t f + v(t) e`. -/
theorem operMatrix_normalForm [IsReduced R] (v : R⟦X⟧) :
    BorelGaugeDatum.operMatrix (normalForm k v).toOperForm = comb k X 0 v := by
  rw [operMatrix_eq k _ rfl, Pi.one_apply, pow_one]
  congr 1
  exact mul_one _

/-- **Every nilpotent oper for `sl₂` is `t ∂_t + t f + v(t) e` for exactly one series `v`.** -/
theorem bijective_normalForm [IsReduced R] : Function.Bijective fun v : R⟦X⟧ =>
    (Quot.mk _ (normalForm k v) : (slTwoDatum k).NilpOper R) := by
  have u := isUnit_two k R⟦X⟧
  constructor
  · intro v w h
    obtain ⟨g, hg, h2⟩ := (((equivalence_gaugeRel (slTwoDatum k) (R := R)).comap fun
      F : (slTwoDatum k).LambdaNilpForm R 1 =>
        BorelGaugeDatum.operMatrix F.toOperForm).eqvGen_iff).1 (Quot.eqvGen_exact h)
    obtain ⟨a, b, rfl⟩ := exists_eq_adj k hg
    dsimp only at h2
    rw [operMatrix_normalForm, operMatrix_normalForm, gauge_adj_iff] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    have ha : a = 1 := by
      rw [← Units.val_eq_one, ← X_mul_inj, ← h3, mul_one]
    subst ha
    have hb : b = 0 := by
      refine u.mul_left_cancel (X_mul_cancel ?_)
      rw [Units.val_one, Derivation.map_one_eq_zero] at h4
      linear_combination -h4
    subst hb
    rw [h5]
    simp
  · rintro ⟨F⟩
    obtain ⟨y, z, hq⟩ : ∃ y z, F.q = comb k 0 y z := by
      have h := F.q_mem
      rw [← comb_entry k F.q, comb_mem_borel_iff] at h
      exact ⟨_, _, by rw [← h, comb_entry]⟩
    have hF := operMatrix_eq k F.toOperForm hq
    have hn := F.isNilpotent_residue
    rw [hF, rTensor_comb, Pi.one_apply, pow_one, map_mul, constantCoeff_X, zero_mul,
      isNilpotent_ad_iff, ← X_dvd_iff] at hn
    obtain ⟨y, rfl⟩ := hn
    obtain ⟨a, ha⟩ := isUnit_iff_constantCoeff.2 (F.isUnit_φ ())
    obtain ⟨c, hc⟩ := u.exists_right_inv
    have h := a.mul_inv
    set b : R⟦X⟧ := c * (↑a⁻¹ * d⁄dX R (a : R⟦X⟧)) - y with hb
    refine ⟨(a : R⟦X⟧) * z + b ^ 2 * (↑a⁻¹ : R⟦X⟧) * (X * (a : R⟦X⟧)) -
        X * d⁄dX R b - 2 * b * 0,
      (Quot.sound ⟨adj k a b, adj_mem k a b, ?_⟩).symm⟩
    rw [hF, operMatrix_normalForm, gauge_adj_iff, Pi.one_apply, pow_one, ← ha]
    refine ⟨rfl, ?_, rfl⟩
    rw [hb]
    linear_combination (-X * d⁄dX R (a : R⟦X⟧) * (a * ↑a⁻¹)) * hc - (X * d⁄dX R (a : R⟦X⟧)) * h

/-- The opers `t ∂_t + t f` and `t ∂_t + u t f` are the same for every unit `u`. -/
theorem gaugeRel_unit (u : Rˣ) :
    (slTwoDatum k).GaugeRel (comb k (X : R⟦X⟧) 0 0) (comb k (C (u : R) * X) 0 0) := by
  refine ⟨adj k (Units.map (C (R := R)).toMonoidHom u⁻¹) 0, adj_mem k _ _,
    (gauge_adj_iff k _ _ _ _ _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
  · change X = C (u : R) * X * C (↑u⁻¹ : R)
    rw [mul_right_comm, ← map_mul, u.mul_inv, map_one, one_mul]
  · change _ = _ - X * d⁄dX R (C (↑u⁻¹ : R))
    rw [derivative_C]
    ring
  · rw [map_zero]
    ring

end NormalForm

end ComplementaryLemmas.AdjointOper

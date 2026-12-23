/-
Semifree algebras whose zeroth homology is a finite extension of the ground field.
-/
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.FieldTheory.PrimitiveElement

/-!
# A model of a finite field extension

Over a field of characteristic zero let `A` be semifree with `H₀` a finite field extension and
with acyclic linear complex. A primitive element `θ` gives a map to `A` from the semifree algebra
of the single equation `p`, the minimal polynomial of `θ`. As `p` is separable both linear
complexes are acyclic, so the map is onto in homology, and the source has no cycles above degree
zero but zero.

## Main results

* `DerivedGeometry.Koszul.eq_zero_of_one_equation`: one nonzero equation has no higher cycles;
* `DerivedGeometry.exists_d_eq_of_isField_zeroHomology`: the higher homology of `A` vanishes.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial DirectSum

namespace DerivedGeometry

namespace Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n : ℕ} (f : Fin 1 → MvPolynomial (Fin n) k)

/-- For one nonzero equation in a domain the only cycle of positive degree is zero. -/
theorem eq_zero_of_one_equation [IsDomain k] (hf : f 0 ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    {r : (algebra f).obj.carrier} (hr : r ∈ (algebra f).obj.deg (d : ℤ))
    (hdr : (algebra f).obj.d r = 0) : r = 0 := by
  set G := generators f
  set s := Presentation.substitution (coordinate f)
  set e := G.gen (eqIndex f 0)
  have he : e ∈ (algebra f).obj.deg 1 := G.gen_mem (eqIndex f 0)
  have hs := Presentation.substitution_mem (coordinate f)
  have hee : e * e = 0 := by
    have h := (algebra f).property he he
    simp only [show ((1 : ℤ) * 1).negOnePow = -1 by rw [one_mul, Int.negOnePow_one],
      Units.val_neg, Units.val_one, neg_one_smul] at h
    have h2 : (2 : k) • (e * e) = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact h
    have hu : IsUnit (2 : k) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℚ) ≠ 0)).map
        (algebraMap ℚ k)
    exact hu.smul_eq_zero.1 h2
  have key : ∀ r, ∃ p q, r = s p + s q * e := fun r => by
    induction r using G.induction_on with
    | hone => exact ⟨1, 0, by simp⟩
    | hzero => exact ⟨0, 0, by simp⟩
    | hadd a b ha hb =>
      obtain ⟨p, q, rfl⟩ := ha
      obtain ⟨p', q', rfl⟩ := hb
      exact ⟨p + p', q + q', by simp only [map_add, add_mul]; abel⟩
    | hsmul c a ha =>
      obtain ⟨p, q, rfl⟩ := ha
      exact ⟨c • p, c • q, by simp only [map_smul, smul_add, Algebra.smul_mul_assoc]⟩
    | hgen i a ha =>
      obtain ⟨p, q, rfl⟩ := ha
      rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨X l * p, X l * q, ?_⟩
        rw [map_mul, map_mul, mul_add, mul_assoc, gen_varIndex, Presentation.substitution_X]
      · refine ⟨0, p, ?_⟩
        rw [Subsingleton.elim j 0, map_zero, zero_add, mul_add, ← mul_assoc]
        have hc : ∀ p, e * s p = s p * e := fun p => by
          simpa using (algebra f).property he (hs p)
        rw [hc, hc, mul_assoc, hee, mul_zero, add_zero]
  obtain ⟨p, q, rfl⟩ := key r
  have hq : s q * e ∈ (algebra f).obj.deg 1 := by simpa using SetLike.mul_mem_graded (hs q) he
  rcases eq_or_lt_of_le hd with rfl | hd
  · rw [Nat.cast_one] at hr
    have hp : s p = 0 := by
      rw [← decompose_of_mem_same (algebra f).obj.deg (hs p)]
      exact decompose_of_mem_ne _ (by simpa using sub_mem hr hq) (by decide)
    rw [hp, zero_add] at hdr ⊢
    rw [(algebra f).obj.d_mul e (hs q), Presentation.d_substitution, zero_mul, zero_add,
      Int.negOnePow_zero, Units.val_one, one_smul, d_gen_eq, ← map_mul] at hdr
    let y : G.Index → (ofAlgebra k (MvPolynomial (Fin n) k)).obj.carrier :=
      Function.extend (varIndex f) (fun l => X l) 0
    have hy : ∀ i, y i ∈ (ofAlgebra k (MvPolynomial (Fin n) k)).obj.deg (G.degree i : ℤ) :=
      fun i => by
        rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
        · rw [degree_varIndex]
          exact mem_degreeZeroDeg_zero _
        · show Function.extend _ _ _ _ ∈ _
          rw [Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => varIndex_ne_eqIndex f l j hl]
          exact zero_mem _
    have hleft : ∀ p, G.extend y (s p) = p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
          G.extend_one]
        exact (Algebra.algebraMap_eq_smul_one a).symm
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p l hp =>
        rw [map_mul, G.extend_mul hy, hp, Presentation.substitution_X, ← gen_varIndex,
          G.extend_gen hy]
        exact congrArg (p * ·) ((show Function.Injective (varIndex f) from
          fun a b h => (varIndex_inj f).1 h).extend_apply _ _ l)
    have h0 := hleft (q * f 0)
    rw [hdr, map_zero] at h0
    rw [(mul_eq_zero.1 h0.symm).resolve_right hf, map_zero, zero_mul]
  · rw [← decompose_of_mem_same (algebra f).obj.deg hr, decompose_add, DirectSum.add_apply,
      Submodule.coe_add, decompose_of_mem_ne _ (hs p) (by omega),
      decompose_of_mem_ne _ hq (by omega), add_zero]

end Koszul

variable {k : Type u} [Field k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- **Vanishing of the higher homology**: if `H₀` is a finite field extension of a field of
characteristic zero and the linear complex is acyclic, every cycle of positive degree bounds. -/
theorem exists_d_eq_of_isField_zeroHomology (hF : IsField A.zeroHomology)
    [Module.Finite k A.zeroHomology]
    (hlin : ∀ (n : ℕ) (x : G.LinearModule), (∀ i, G.degree i ≠ n → x i = 0) → G.linearD x = 0 →
      ∃ y : G.LinearModule, (∀ i, G.degree i ≠ n + 1 → y i = 0) ∧ G.linearD y = x)
    {n : ℕ} (hn : 1 ≤ n) {a : A.obj.carrier} (ha : a ∈ A.obj.deg (n : ℤ))
    (hda : A.obj.d a = 0) : ∃ c ∈ A.obj.deg ((n : ℤ) + 1), A.obj.d c = a := by
  let _ : Field A.zeroHomology := hF.toField
  have : CharZero k := charZero_of_injective_ringHom (algebraMap ℚ k).injective
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element k A.zeroHomology
  have hint : IsIntegral k θ := IsIntegral.of_finite k θ
  obtain ⟨t, rfl⟩ : ∃ t, A.toZeroHomology t = θ := Ideal.Quotient.mk_surjective θ
  set θ := A.toZeroHomology t
  let x : Fin 1 → A.zeroCycles := fun _ => t
  let up : Polynomial k →ₐ[k] MvPolynomial (Fin 1) k := Polynomial.aeval (X 0)
  let down : MvPolynomial (Fin 1) k →ₐ[k] Polynomial k := aeval fun _ => Polynomial.X
  have hx : ∀ p, Presentation.classMap x (up p) = Polynomial.aeval θ p := fun p => by
    rw [← Polynomial.aeval_algHom_apply]
    simp [Presentation.classMap, x, θ]
  have hud : ∀ p, up (down p) = p := fun p =>
    DFunLike.congr_fun (show up.comp down = AlgHom.id k _ from MvPolynomial.algHom_ext fun i => by
      simp [up, down, Subsingleton.elim i 0]) p
  set P := minpoly k θ
  let f : Fin 1 → MvPolynomial (Fin 1) k := fun _ => up P
  have hf : ∀ j, Presentation.classMap x (f j) = 0 := fun j => by rw [hx, minpoly.aeval]
  choose b hb hdb using fun j => (G.classZero_eq_zero_iff (Presentation.substitution_mem x (f j))).1
    (by rw [Presentation.classZero_substitution, hf j])
  obtain ⟨φ, hφv, -⟩ := Koszul.exists_hom f x b hb hdb
  let GK := Koszul.generators f
  let π := Presentation.classMap (Koszul.coordinate f)
  have hπ : ∀ p, mapZeroHomology φ (π p) = Presentation.classMap x p := fun p => by
    refine DFunLike.congr_fun (show (mapZeroHomology φ).comp π = Presentation.classMap x from
      MvPolynomial.algHom_ext fun i => ?_) p
    rw [AlgHom.comp_apply, ← Presentation.classZero_substitution GK, ← classZero_map G GK,
      Presentation.substitution_X, ← Presentation.classZero_substitution G,
      Presentation.substitution_X]
    exact congrArg G.classZero (hφv i)
  have hbij : Function.Bijective (mapZeroHomology φ) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun h hh => ?_, fun h => ?_⟩
    · obtain ⟨p, rfl⟩ := Koszul.classMap_surjective f h
      rw [hπ, ← hud p, hx] at hh
      obtain ⟨q, hq⟩ := minpoly.dvd k θ hh
      rw [← hud p, hq, map_mul, map_mul, show π (up P) = 0 by
        rw [← RingHom.mem_ker, Koszul.ker_classMap]
        exact Ideal.subset_span ⟨0, rfl⟩, zero_mul]
    · have htop : Algebra.adjoin k {θ} = ⊤ := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ,
          IntermediateField.top_toSubalgebra]
      obtain ⟨p, rfl⟩ : h ∈ (Polynomial.aeval (R := k) θ).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval, htop]
        trivial
      exact ⟨π (up p), (hπ _).trans (hx p)⟩
  have hder : IsUnit (π (pderiv 0 (f 0))) := by
    have h : mapZeroHomology φ (π (pderiv 0 (f 0))) ≠ 0 := by
      rw [hπ, show f 0 = Polynomial.aeval (X 0) P from rfl, Derivation.map_aeval, pderiv_X_self,
        smul_eq_mul, mul_one]
      exact (hx _).trans_ne ((minpoly.irreducible hint).separable.aeval_derivative_ne_zero
        (minpoly.aeval k θ))
    have := isUnit_iff_ne_zero.2 h
    rwa [show mapZeroHomology φ (π (pderiv 0 (f 0))) =
      RingEquiv.ofBijective (mapZeroHomology φ) hbij (π (pderiv 0 (f 0))) from rfl,
      MulEquiv.isUnit_map] at this
  have hK : ∀ (m : ℕ) (z : GK.LinearModule), (∀ i, GK.degree i ≠ m → z i = 0) →
      GK.linearD z = 0 → ∃ z₁ : GK.LinearModule,
        (∀ i, GK.degree i ≠ m + 1 → z₁ i = 0) ∧ GK.linearD z₁ = z := by
    intro m z hz hdz
    rcases m with _ | _ | m
    · refine ⟨Finsupp.single (Koszul.eqIndex f 0) (z (Koszul.varIndex f 0) * ↑hder.unit⁻¹),
        fun i hi => Finsupp.single_eq_of_ne (by rintro rfl; exact hi rfl), ?_⟩
      rw [Koszul.linearD_eqIndex, Koszul.eq_sum_varIndex f hz, Fin.sum_univ_one, Fin.sum_univ_one,
        mul_assoc, hder.val_inv_mul, mul_one]
      simp
    · have hz' := Koszul.eq_sum_eqIndex f hz
      rw [Fin.sum_univ_one] at hz'
      rw [hz', Koszul.linearD_eqIndex, Fin.sum_univ_one, Finsupp.single_eq_zero] at hdz
      refine ⟨0, fun _ _ => rfl, ?_⟩
      rw [map_zero, hz', hder.mul_left_eq_zero.1 hdz, Finsupp.single_zero]
    · exact ⟨0, fun _ _ => rfl, by rw [map_zero, Koszul.eq_zero_of_two_le f (by omega) hz]⟩
  have hfib := hasAcyclicLinearFibre_of_linearComplex G GK φ hbij fun m z y hz hy hdz hzy => by
    obtain ⟨z₁, hz₁, rfl⟩ := hK m z hz hdz
    obtain ⟨r, hr, rfl⟩ := GK.exists_linearPart_eq (Nat.le_add_left 1 m) z₁ hz₁
    rw [← GK.linearPart_d, ← linearPart_map G GK, φ.hom.map_d, G.linearPart_d] at hzy
    obtain ⟨y₂, hy₂, hy₂'⟩ := hlin (m + 1) (y - G.linearPart (φ.hom.toAlgHom r))
      (fun i hi => by
        rw [Finsupp.sub_apply, hy i hi, G.linearPart_apply_eq_zero (φ.hom.map_mem hr)
          (by exact_mod_cast hi), sub_zero])
      (by rw [map_sub, hzy, sub_self])
    exact ⟨GK.linearPart r, y₂, hz₁, hy₂, rfl, by rw [← linearPart_map G GK, hy₂']⟩
  obtain ⟨r, hr, hdr, c, hc, rfl⟩ := hfib.exists_cycle_lift (GA := G) (n := n) ha hda
  refine ⟨c, hc, ?_⟩
  have hdu : down (up P) = P := DFunLike.congr_fun (show down.comp up = AlgHom.id k _ from
    Polynomial.algHom_ext (by simp [up, down])) P
  rw [Koszul.eq_zero_of_one_equation f
    (fun h => minpoly.ne_zero hint (hdu.symm.trans ((congrArg down h).trans (map_zero _))))
    hn hr hdr, map_zero, zero_add]

end DerivedGeometry

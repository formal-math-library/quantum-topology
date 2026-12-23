/-
The lowest weight corner of a cyclotomic tensor product algebra of finite type.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Vanish.LowestVector
import Canon.Bridge.Proofs.KacMoody.Canonical.Vanish.Vanishing
import Canon.Lemmas.RootSystem.LongestWordWeights

/-!
# The lowest weight corner of a cyclotomic tensor product algebra

Let `C` be a Cartan datum of finite type and `λ - ν₀` the weight of the lowest weight vector of
`V(λ)`. The part `ν₀` of `K₀(T^(λ))` maps into the line of that vector, so the algebra `T^(λ)(ν₀)`
has one indecomposable graded projective up to shift; as the vector is the image of a class whose
norm is a power of `q`, its graded endomorphisms are the scalars. Hence there is an idempotent `ε`
of degree zero whose corner is the scalars and which generates the unit ideal.

## Main results

* `Canon.TensorProductAlgebra.exists_lowestIdempotent`: the idempotent.
* `Canon.TensorProductAlgebra.exists_lowestContent`: with the vanishing left of a second red
  strand.
-/

noncomputable section

universe u v

namespace Canon.TensorProductAlgebra

open Canon.QuantumGroup Canon.QuantumGroup.HighestWeightTensor CategoryTheory
open _root_.QuantumGroup.IntegrableModule.RootForm
open TensorProduct

variable {I : Type u} [Fintype I] {C : _root_.QuantumGroup.CartanDatum I}
  {k : Type v} [Field k] (P : KLRParameters C.toOther k) (lam : Fin 1 → I → ℕ)

open scoped Classical in
/-- The classes in the lowest part map into the line of the lowest weight vector. -/
theorem exists_map_lof_eq_smul (hC : C.IsFiniteType) {l : List I} (hl : C.IsLongestWord l)
    {ν₀ : I →₀ ℕ}
    (hν₀ : extremalVector C (lam (Fin.last 0)) l ∈ weightSpace C (lam (Fin.last 0)) ν₀)
    {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor C.toOther lam}
    (hη : ∀ l, η (classOfList P lam l) = standardVector C.toOther lam l)
    (x : GradedProjective.K0 (degreePiece P lam ν₀)) :
    ∃ a : RatFunc ℚ, η (DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀ x) =
      a • snoc C.toOther lam (empty C.toOther (Fin.init lam) 1 ⊗ₜ
        (ofOther C (lam (Fin.last 0))).symm (extremalVector C (lam (Fin.last 0)) l)) := by
  set X := snoc C.toOther lam (empty C.toOther (Fin.init lam) 1 ⊗ₜ
    (ofOther C (lam (Fin.last 0))).symm (extremalVector C (lam (Fin.last 0)) l)) with hX
  let π : K0 P lam →ₗ[LaurentPolynomial ℤ] K0 P lam :=
    DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀ ∘ₗ DirectSum.component (LaurentPolynomial ℤ) _ _ ν₀
  have hπ1 : ∀ y, π (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
        (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν₀ y) =
      DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀ y := fun y =>
    congrArg (DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀) DFinsupp.single_eq_same
  have hπ0 : ∀ ν, ν ≠ ν₀ → ∀ y, π (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν y) = 0 :=
    fun ν h y => (congrArg (DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀)
      (DFinsupp.single_eq_of_ne (Ne.symm h))).trans (map_zero _)
  have hline : ∀ f : List (Option I) →₀ LaurentPolynomial ℤ,
      ∃ a : RatFunc ℚ, η (π (classCombination P lam f)) = a • X := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb, add_smul]⟩
    | single w c =>
      suffices h : ∃ a : RatFunc ℚ, η (π (classOfList P lam w)) = a • X by
        obtain ⟨a, ha⟩ := h
        refine ⟨integralLaurentHom c * a, ?_⟩
        rw [classCombination, Finsupp.linearCombination_single, map_smul, map_smul, ha,
          HighestWeightTensor.laurent_smul_def, mul_smul]
      by_cases h : Stendhal.redCount w = 1
      · obtain ⟨ν, t, rfl⟩ := Stendhal.exists_triple_val.2 h
        rcases exists_eq_none_cons_map_some_or_isViolated t with ⟨u, hu, hwt⟩ | ⟨i, z, hz⟩
        · by_cases hν : ν = ν₀
          · subst hν
            obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
              (prod_map_opF_vector_mem_span C (lam (Fin.last 0)) hC hl hν₀ (u := u.reverse)
                (by rw [_root_.QuantumGroup.LusztigFree.weight_reverse, hwt]))
            refine ⟨a, ?_⟩
            rw [classOfList_val, K0.of, hπ1,
              ← K0.of, ← classOfList_val, hη, hu, standardVector_none_cons_map_some, hX,
              ← map_smul, ← tmul_smul]
            congr 2
            apply (ofOther C (lam (Fin.last 0))).injective
            rw [ofOther_prod_F_smul, map_smul, LinearEquiv.apply_symm_apply, ha]
          · refine ⟨0, ?_⟩
            rw [classOfList_val, K0.of, zero_smul, hπ0 ν hν, map_zero]
        · refine ⟨0, ?_⟩
          rw [hz, classOfList_cons_some, map_zero, map_zero, zero_smul]
      · exact ⟨0, by rw [classOfList_of_redCount_ne P lam h, map_zero, map_zero, zero_smul]⟩
  obtain ⟨c, f, hc, hf⟩ := exists_smul_eq_classCombination P lam
    (DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀ x)
  obtain ⟨a, ha⟩ := hline f
  refine ⟨(integralLaurentHom c)⁻¹ * a, smul_left_cancel_laurent lam hc ?_⟩
  rw [← hf, map_smul, map_smul, hπ1] at ha
  rw [ha, HighestWeightTensor.laurent_smul_def, smul_smul,
    mul_inv_cancel_left₀ ((map_ne_zero_iff _ integralLaurentHom_injective).2 hc)]

omit [Fintype I] in
/-- Two absolutely local modules whose classes map into one line are shifts of one another. -/
theorem exists_shift_iso_of_map_eq_smul {ν : I →₀ ℕ}
    {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor C.toOther lam}
    (hinj : Function.Injective η) {X : HighestWeightTensor C.toOther lam}
    {Y Y' : GradedProjective (degreePiece P lam ν)} (hY : GradedProjective.IsAbsolutelyLocal Y)
    (hY' : GradedProjective.IsAbsolutelyLocal Y') {a b : RatFunc ℚ}
    (ha : η (K0.of P lam Y) = a • X) (hb : η (K0.of P lam Y') = b • X) :
    ∃ n : ℤ, Nonempty ((GradedProjective.shift n).obj Y' ≅ Y) := by
  classical
  by_contra h
  let F : Bool → GradedProjective (degreePiece P lam ν) := fun s => if s then Y else Y'
  have hF : ∀ s, GradedProjective.IsAbsolutelyLocal (F s) := by
    rintro (_ | _)
    · exact hY'
    · exact hY
  have hne : ∀ (s t : Bool) (n : ℤ),
      Nonempty ((GradedProjective.shift n).obj (F s) ≅ F t) → s = t := by
    intro s t n
    rcases s with _ | _ <;> rcases t with _ | _ <;> rintro ⟨e⟩
    · rfl
    · exact absurd ⟨n, ⟨e⟩⟩ h
    · exact absurd ⟨-n, ⟨(GradedProjective.shift (-n)).mapIso e.symm ≪≫
        GradedProjective.shiftShiftIso Y n (-n) 0 (by omega) ≪≫
        GradedProjective.shiftZeroIso Y⟩⟩ h
    · rfl
  have hli := GradedProjective.linearIndependent_of (degreePiece_fg P lam)
    (degreePiece_bddBelow P lam) hF hne
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul, ← map_zero η] at ha
    have h1 := hinj ha
    rw [K0.of, ← map_zero (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν)] at h1
    exact hli.ne_zero true (DirectSum.of_injective ν h1)
  obtain ⟨e, f, he, hef⟩ := NegativeHalf.exists_integralLaurentHom_mul (b / a)
  have h1 : e • K0.of P lam Y' = f • K0.of P lam Y := hinj <| by
    rw [map_smul, map_smul, ha, hb, HighestWeightTensor.laurent_smul_def,
      HighestWeightTensor.laurent_smul_def, smul_smul, smul_smul,
      ← hef, mul_assoc, div_mul_cancel₀ b ha0]
  rw [K0.of, K0.of, ← map_smul, ← map_smul] at h1
  have h2 : e • GradedProjective.K0.of (F false) + (-f) • GradedProjective.K0.of (F true) = 0 := by
    rw [show GradedProjective.K0.of (F false) = GradedProjective.K0.of Y' from rfl,
      show GradedProjective.K0.of (F true) = GradedProjective.K0.of Y from rfl,
      DirectSum.of_injective ν h1, neg_smul, add_neg_cancel]
  have h3 := (Fintype.linearIndependent_iff.1 hli) (fun s => if s then -f else e)
    (by rw [Fintype.sum_bool]; simpa [add_comm] using h2) false
  exact he (by simpa using h3)

end Canon.TensorProductAlgebra

namespace Canon.GradedProjective

open CategoryTheory

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

/-- A retract of the summand of a homogeneous idempotent is the summand of one. -/
theorem exists_iso_ofIdempotent_of_retract [SetLike.GradedMonoid 𝒜] {a : ℤ} {e : A}
    {he : e ∈ 𝒜 0} {hee : e * e = e} {Q : GradedProjective 𝒜}
    (s : Q ⟶ ofIdempotent a e he hee) (r : ofIdempotent a e he hee ⟶ Q) (h : s ≫ r = 𝟙 Q) :
    ∃ (ε : A) (hε : ε ∈ 𝒜 0) (hεε : ε * ε = ε), Nonempty (Q ≅ ofIdempotent a ε hε hεε) := by
  have hidem : matrix (r ≫ s) * matrix (r ≫ s) = matrix (r ≫ s) := by
    rw [← matrix_comp, Category.assoc, ← Category.assoc s, h, Category.id_comp]
  have hs : matrix s * matrix (r ≫ s) = matrix s := by
    rw [← matrix_comp, ← Category.assoc, h, Category.id_comp]
  have hr : matrix (r ≫ s) * matrix r = matrix r := by
    rw [← matrix_comp, Category.assoc, h, Category.comp_id]
  refine ⟨matrix (r ≫ s) () (), ?_, ?_, ⟨?_⟩⟩
  · have h0 := matrix_mem (r ≫ s) () ()
    change _ ∈ 𝒜 (a - a) at h0
    rwa [sub_self] at h0
  · have h0 := congrFun₂ hidem () ()
    change ∑ _l : Unit, matrix (r ≫ s) () () * matrix (r ≫ s) () () = _ at h0
    simpa using h0
  · exact
      { hom := homMk (X := Q) (matrix (Y := ofIdempotent a e he hee) s)
          (matrix_mem (Y := ofIdempotent a e he hee) s)
          (idem_mul_matrix (Y := ofIdempotent a e he hee) s) hs
        inv := homMk (Y := Q) (matrix (X := ofIdempotent a e he hee) r)
          (matrix_mem (X := ofIdempotent a e he hee) r) hr
          (matrix_mul_idem (X := ofIdempotent a e he hee) r)
        hom_inv_id := hom_ext (congrArg matrix h)
        inv_hom_id := hom_ext rfl }

/-- If the maps of degree `d` of a nonzero summand `A ε` into itself are at most the scalars for
`d = 0` and none otherwise, then the corner of `ε` consists of the scalars. -/
theorem exists_eq_smul_of_finrank_le [GradedRing 𝒜] (hfin : ∀ n, (𝒜 n).FG) {ε : A}
    {hεd : ε ∈ 𝒜 0} {hεε : ε * ε = ε} (hε : ε ≠ 0)
    (h : ∀ d, Module.finrank k ((shift d).obj (ofIdempotent 0 ε hεd hεε) ⟶
      ofIdempotent 0 ε hεd hεε) ≤ if d = 0 then 1 else 0) {b : A} (hb : ε * b * ε = b) :
    ∃ c : k, b = c • ε := by
  classical
  set Y := ofIdempotent 0 ε hεd hεε
  have := fun d => finiteDimensional_hom hfin ((shift d).obj Y) Y
  have hcorner : ∀ (d : ℤ) b, b ∈ 𝒜 d → ε * b * ε = b → b ∈ Submodule.span k {ε} := by
    intro d b hd hεb
    have hl : ε * b = b := by rw [← hεb, ← mul_assoc, ← mul_assoc, hεε]
    have hr : b * ε = b := by rw [← hεb, mul_assoc, hεε]
    let f : (shift d).obj Y ⟶ Y :=
      homMk (X := (shift d).obj Y) (Y := Y) (Matrix.of fun _ _ => b)
        (fun _ _ => by
          show b ∈ 𝒜 (0 + d - 0)
          rwa [zero_add, sub_zero])
        (Matrix.ext fun _ _ => by
          show ∑ _l : Unit, ε * b = b
          simpa using hl)
        (Matrix.ext fun _ _ => by
          show ∑ _l : Unit, b * ε = b
          simpa using hr)
    by_cases hd0 : d = 0
    · subst hd0
      let g : (shift 0).obj Y ⟶ Y := (shiftZeroIso Y).hom
      have hg : g ≠ 0 := fun h0 => hε (congrFun₂ (congrArg matrix h0) () ())
      have h1 : Module.finrank k ((shift 0).obj Y ⟶ Y) = 1 :=
        le_antisymm (by simpa using h 0) (Module.finrank_pos_iff.2 ⟨⟨g, 0, hg⟩⟩)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 hg f
      exact Submodule.mem_span_singleton.2 ⟨c, (congrFun₂ (congrArg matrix hc) () () :)⟩
    · have := Module.finrank_zero_iff.1 (Nat.le_zero.1 ((h d).trans_eq (if_neg hd0)))
      have h0 : b = 0 := congrFun₂ (congrArg matrix (Subsingleton.elim f 0)) () ()
      rw [h0]
      exact zero_mem _
  suffices hmem : b ∈ Submodule.span k {ε} by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    exact ⟨c, hc.symm⟩
  rw [← DirectSum.sum_support_decompose 𝒜 b]
  refine Submodule.sum_mem _ fun d _ => hcorner d _ (SetLike.coe_mem _) ?_
  have h1 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := b * ε) (j := d) hεd
  have h2 := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (a := b) (i := d) hεd
  rw [zero_add] at h1
  rw [add_zero] at h2
  rw [mul_assoc, ← h2, ← h1, ← mul_assoc, hb]

/-- If every module with a local endomorphism ring is a shift of `A ε`, then `ε` generates the
unit ideal. -/
theorem one_mem_factorIdeal_of_forall_iso [SetLike.GradedMonoid 𝒜] (hfin : ∀ n, (𝒜 n).FG) {ε : A}
    {hεd : ε ∈ 𝒜 0} {hεε : ε * ε = ε}
    (h : ∀ Z : GradedProjective 𝒜, IsLocalRing (End Z) →
      ∃ m : ℤ, Nonempty ((shift m).obj (ofIdempotent 0 ε hεd hεε) ≅ Z)) :
    (1 : A) ∈ factorIdeal k ε := by
  obtain ⟨M, R, s, r, -, -, hsr, hR, -⟩ := exists_local_decomposition hfin (free (𝒜 := 𝒜) 0)
  have h1 : ∑ j, matrix (r j ≫ s j) () () = (1 : A) := by
    have h0 := congrFun₂ (congrArg matrix hsr) () ()
    rw [show matrix (∑ j, r j ≫ s j) = ∑ j, matrix (r j ≫ s j) from
      map_sum (⟨⟨matrix, rfl⟩, fun _ _ => rfl⟩ :
        (free (𝒜 := 𝒜) 0 ⟶ free 0) →+ Matrix _ _ A) _ _] at h0
    exact (Matrix.sum_apply () () Finset.univ fun j => matrix (r j ≫ s j)).symm.trans h0
  rw [← h1]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨m, ⟨i⟩⟩ := h (R j) (hR j)
  have h2 : matrix (r j ≫ s j) = matrix (r j ≫ i.inv) *
      ((shift m).obj (ofIdempotent 0 ε hεd hεε)).idem * matrix (i.hom ≫ s j) := by
    rw [← matrix_id, ← matrix_comp, ← matrix_comp]
    congr 1
    simp
  rw [h2]
  have hmul : ∀ B C : Matrix Unit Unit A,
      (B * Matrix.of (fun _ _ : Unit => ε) * C) () () = B () () * ε * C () () := fun B C => by
    simp [Matrix.mul_apply]
  exact (hmul _ _).symm ▸ mul_mem_factorIdeal _ _ _

end Canon.GradedProjective

namespace Canon.TensorProductAlgebra

open Canon.QuantumGroup Canon.QuantumGroup.HighestWeightTensor CategoryTheory
open _root_.QuantumGroup.IntegrableModule.RootForm
open TensorProduct

variable {I : Type u} [Fintype I] {C : _root_.QuantumGroup.CartanDatum I}
  {k : Type v} [Field k] (P : KLRParameters C.toOther k) (lam : Fin 1 → I → ℕ)

omit [Fintype I] in
/-- A module whose class, times `r`, has a power of `q` as Euler norm has at most the scalars as
graded endomorphisms. -/
theorem finrank_hom_le_of_norm {ν : I →₀ ℕ} (Y : GradedProjective (degreePiece P lam ν))
    (hY : 𝟙 Y ≠ 0) {r : LaurentPolynomial ℤ} {e : ℤ}
    (h : LaurentPolynomial.invert r * (r * homDimension P lam Y Y) = LaurentPolynomial.T e)
    (m : ℤ) :
    Module.finrank k ((GradedProjective.shift m).obj Y ⟶ Y) ≤ if m = 0 then 1 else 0 := by
  set G := homDimension P lam Y Y
  let ev : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  have hevT : ∀ m, ev (LaurentPolynomial.T m) = 1 := fun m => by simp [ev]
  have hevinv : ∀ p, ev (LaurentPolynomial.invert p) = ev p := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T m s => simp [hevT, eq_intCast LaurentPolynomial.C s]
  have hevsum : ∀ p : LaurentPolynomial ℤ, ev p = p.coeff.sum fun _ x => x := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => rfl)
        fun _ _ _ => rfl]
    | C_mul_T m s =>
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index rfl, LaurentPolynomial.single_eq_C_mul_T, map_mul, hevT]
      simp [ev]
  have hcoeff : ∀ x, G.coeff x =
      (Module.finrank k ((GradedProjective.shift x).obj Y ⟶ Y) : ℤ) := fun x => rfl
  have := fun x => GradedProjective.finiteDimensional_hom (degreePiece_fg P lam (ν := ν))
    ((GradedProjective.shift x).obj Y) Y
  have hpos : 1 ≤ G.coeff 0 := by
    rw [hcoeff, Nat.one_le_cast]
    refine Module.finrank_pos_iff.2 ⟨⟨(GradedProjective.shiftZeroIso Y).hom, 0, fun h0 => hY ?_⟩⟩
    rw [← (GradedProjective.shiftZeroIso Y).inv_hom_id]
    exact (congrArg _ h0).trans Limits.comp_zero
  have hsum : (G.coeff.sum fun _ x => x) = 1 := by
    have h' := congrArg ev h
    rw [map_mul, map_mul, hevinv, hevT, ← mul_assoc] at h'
    rw [← hevsum]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h' with ⟨-, h''⟩ | ⟨h'', -⟩
    · exact h''
    · exact absurd h'' (by nlinarith [mul_self_nonneg (ev r)])
  have hle : ∑ x ∈ ({0, m} : Finset ℤ), G.coeff x ≤ 1 := by
    rw [← hsum, Finsupp.sum_of_support_subset G.coeff
      (Finset.subset_union_left (s₂ := {0, m})) _ fun _ _ => rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun x _ _ => by rw [hcoeff]; exact Int.natCast_nonneg _
  split_ifs with hm
  · subst hm
    rw [Finset.pair_eq_singleton, Finset.sum_singleton, hcoeff] at hle
    exact_mod_cast hle
  · rw [Finset.sum_pair (Ne.symm hm), hcoeff m] at hle
    omega

open scoped Classical in
/-- The lowest idempotent: `T^(λ)(ν₀)` has an idempotent of degree zero whose corner consists of
the scalars and which generates the unit ideal. -/
theorem exists_lowestIdempotent (hC : C.IsFiniteType) {l : List I} (hl : C.IsLongestWord l)
    {ν₀ : I →₀ ℕ}
    (hν₀ : extremalVector C (lam (Fin.last 0)) l ∈ weightSpace C (lam (Fin.last 0)) ν₀) :
    ∃ ε : TensorProductAlgebra P lam ν₀, IsIdempotentElem ε ∧ ε ∈ degreePiece P lam ν₀ 0 ∧
      ε ≠ 0 ∧ (∀ a, ε * a * ε = a → ∃ c : k, a = c • ε) ∧
      1 ∈ GradedProjective.factorIdeal k ε := by
  obtain ⟨ζ, hζ⟩ := exists_standardVectorLift P lam
  obtain ⟨η, hinj, hη⟩ := exists_injective_map_of_lift P lam ζ hζ
  set n := lam (Fin.last 0) with hn
  set X := snoc C.toOther lam (empty C.toOther (Fin.init lam) 1 ⊗ₜ
    (ofOther C n).symm (extremalVector C n l)) with hX
  obtain ⟨z, u, ⟨c, hc, hu⟩, hz, e, he⟩ := exists_lowestClass P lam hC hη hl.1
  have hzX : η z = c • X := by
    rw [hz, hX, ← map_smul, ← tmul_smul]
    congr 2
    apply (ofOther C n).injective
    rw [hu, map_smul, LinearEquiv.apply_symm_apply]
  have hX0 : X ≠ 0 := by
    intro h0
    rw [hzX, h0, smul_zero, map_zero] at he
    exact Units.ne_zero _ he.symm
  obtain ⟨u₀, hu₀, c₀, hc₀, hxu⟩ :=
    exists_smul_extremalVector_eq_prod_map_opF C n hC hl.1 hν₀
  let w : Stendhal.Triple ν₀ 1 := ⟨none :: u₀.reverse.map some, by
    rw [← hu₀, ← _root_.QuantumGroup.LusztigFree.weight_reverse, toMultiset_weight,
      Multiset.replicate_one, ← Multiset.cons_coe, add_comm, Multiset.singleton_add,
      Multiset.map_coe]⟩
  have hw : η (K0.of P lam (projective P lam w)) = c₀ • X := by
    rw [← classOfList_val, hη, standardVector_none_cons_map_some, hX, ← map_smul, ← tmul_smul]
    congr 2
    apply (ofOther C n).injective
    rw [ofOther_prod_F_smul, List.reverse_reverse, map_smul, LinearEquiv.apply_symm_apply, hxu]
  obtain ⟨N, Q, σ, ρ, hσρ, -, -, hQ, hsum⟩ :=
    GradedProjective.exists_local_decomposition (degreePiece_fg P lam) (projective P lam w)
  obtain ⟨t⟩ : Nonempty (Fin N) := by
    by_contra hN
    have : IsEmpty (Fin N) := not_nonempty_iff.1 hN
    rw [K0.of, hsum, Finset.univ_eq_empty, Finset.sum_empty, map_zero, map_zero] at hw
    exact smul_ne_zero hc₀ hX0 hw.symm
  obtain ⟨ε, hεd, hεε, ⟨iso⟩⟩ :=
    GradedProjective.exists_iso_ofIdempotent_of_retract (σ t) (ρ t) (hσρ t)
  set Y := GradedProjective.ofIdempotent 0 ε hεd hεε
  have hYloc : IsLocalRing (End Y) := by
    have := hQ t
    have hnt : Nontrivial (End Y) := (Iso.conj iso).injective.nontrivial
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
    obtain ⟨g, rfl⟩ := (Iso.conj iso).surjective f
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel g 1) with h | h
    · exact Or.inl (h.map (Iso.conj iso))
    · refine Or.inr ?_
      have h1 : Iso.conj iso (1 - g) = 1 - Iso.conj iso g := by
        refine ((congrArg (iso.inv ≫ ·) (Preadditive.sub_comp (𝟙 (Q t)) g iso.hom)).trans
          (Preadditive.comp_sub iso.inv _ _)).trans ?_
        rw [Category.id_comp, iso.inv_hom_id]
        rfl
      exact h1 ▸ h.map (Iso.conj iso)
  have habs := fun (Z : GradedProjective (degreePiece P lam ν₀)) (hZ : IsLocalRing (End Z)) =>
    isAbsolutelyLocal_of_isLocalRing P lam Z hZ
  obtain ⟨a, ha⟩ := exists_map_lof_eq_smul P lam hC hl hν₀ hη (GradedProjective.K0.of Y)
  have huniq : ∀ Z : GradedProjective (degreePiece P lam ν₀), IsLocalRing (End Z) →
      ∃ m : ℤ, Nonempty ((GradedProjective.shift m).obj Y ≅ Z) := fun Z hZ => by
    obtain ⟨b, hb⟩ := exists_map_lof_eq_smul P lam hC hl hν₀ hη (GradedProjective.K0.of Z)
    exact exists_shift_iso_of_map_eq_smul P lam hinj (habs Z hZ) (habs Y hYloc) hb ha
  have hspan : Submodule.span (LaurentPolynomial ℤ) {GradedProjective.K0.of Y} = ⊤ :=
    GradedProjective.span_local_eq_top (degreePiece_fg P lam) _ fun Z hZ => by
      obtain ⟨m, ⟨i⟩⟩ := huniq Z hZ
      rw [← GradedProjective.K0.of_eq_of_iso i, ← GradedProjective.K0.T_smul_of]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  -- the lowest class is a multiple of the class of `Y`
  obtain ⟨f, g, hf, hfg⟩ := NegativeHalf.exists_integralLaurentHom_mul (c / c₀)
  have hfz : f • z = DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀
      (g • GradedProjective.K0.of (projective P lam w)) := hinj <| by
    rw [map_smul, map_smul, map_smul, ← K0.of, hw, hzX, HighestWeightTensor.laurent_smul_def,
      HighestWeightTensor.laurent_smul_def,
      smul_smul, smul_smul, ← hfg, mul_assoc, div_mul_cancel₀ c hc₀]
  let π : K0 P lam →ₗ[LaurentPolynomial ℤ] K0 P lam :=
    DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀ ∘ₗ DirectSum.component (LaurentPolynomial ℤ) _ _ ν₀
  have hπ1 : ∀ y, π (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
        (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν₀ y) =
      DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀ y := fun y =>
    congrArg (DirectSum.lof (LaurentPolynomial ℤ) _ _ ν₀) DFinsupp.single_eq_same
  have hπ : π z = z := hinj (smul_left_cancel_laurent lam hf (by
    rw [← map_smul, ← map_smul, ← map_smul, hfz, hπ1]))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    ((Submodule.eq_top_iff'.1 hspan) (DirectSum.component (LaurentPolynomial ℤ) _ _ ν₀ z))
  have hzr : z = r • K0.of P lam Y := by
    rw [K0.of, ← map_smul, hr]
    exact hπ.symm
  -- so the graded endomorphisms of `Y` are the scalars
  set G := homDimension P lam Y Y with hG
  have hnorm : LaurentPolynomial.invert r * (r * G) = LaurentPolynomial.T e := by
    refine laurentExpansion_injective ?_
    have h := eulerSeries_eq_of_map P lam hη z z
    rw [he, hzr, eulerSeries_smul_left, eulerSeries_smul_right, eulerSeries_apply,
      eulerForm_of] at h
    rw [map_mul, map_mul, h, KLR.laurentExpansion, RingHom.comp_apply, integralLaurentHom_T]
  have hfin := finrank_hom_le_of_norm P lam Y (habs Y hYloc).1 hnorm
  have hε0 : ε ≠ 0 := fun h0 =>
    (habs Y hYloc).1 (GradedProjective.hom_ext (Matrix.ext fun _ _ => h0))
  exact ⟨ε, hεε, hεd, hε0,
    fun b hb => GradedProjective.exists_eq_smul_of_finrank_le (degreePiece_fg P lam) hε0 hfin hb,
    GradedProjective.one_mem_factorIdeal_of_forall_iso (degreePiece_fg P lam) huniq⟩

/-- The longest element of the Weyl group takes the weight with all values `N` to its
opposite. -/
theorem extremalWeight_of_forall_eq {l : List I} (hl : C.IsLongestWord l) {n : I → ℕ} {N : ℕ}
    (hn : ∀ j, n j = N) (j : I) : extremalWeight C n l j = -(N : ℤ) := by
  classical
  have hC := _root_.QuantumGroup.CartanDatum.IsLongestWord.isFiniteType C hl
  have hsmul : ∀ (a : ℤ) (w : List I) (x : I → ℤ),
      C.weightWord w (a • x) = a • C.weightWord w x := by
    intro a w x
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [_root_.QuantumGroup.CartanDatum.weightWord_cons,
        _root_.QuantumGroup.CartanDatum.weightWord_cons, ih]
      funext j
      simp only [_root_.QuantumGroup.CartanDatum.simpleReflection, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
  have h2 : C.toWeight (C.twoRho : I →₀ ℤ) = fun _ => (2 : ℤ) :=
    funext fun j => hC.toWeight_twoRho_apply j
  have h := C.toWeight_wordProd l C.twoRho
  rw [_root_.QuantumGroup.CartanDatum.IsLongestWord.wordProd_twoRho C hl, Finsupp.coe_neg,
    _root_.QuantumGroup.CartanDatum.toWeight_neg, h2] at h
  have h3 : C.weightWord l (fun _ => (N : ℤ) * 2) = fun _ => -((N : ℤ) * 2) := by
    rw [show (fun _ : I => (N : ℤ) * 2) = (N : ℤ) • fun _ : I => (2 : ℤ) from rfl, hsmul, ← h]
    funext j
    simp
  have h4 : C.weightWord l (fun j => (n j : ℤ)) j * 2 = -((N : ℤ) * 2) := by
    have := congrFun (hsmul 2 l fun j => (n j : ℤ)) j
    rw [show ((2 : ℤ) • fun j => (n j : ℤ)) = fun _ : I => (N : ℤ) * 2 from
      funext fun j => by simp [hn j, mul_comm], h3] at this
    simpa [mul_comm] using this.symm
  rw [extremalWeight_eq_foldr]
  change C.weightWord l (fun j => (n j : ℤ)) j = _
  omega

open scoped Classical in
/-- **The lowest content.** In finite type there is a content `ν₀` whose weight `λ - ν₀` is
antidominant, and `-λ` when all the values of `λ` are equal, such that every triple with a first
red strand labelled `λ` and more than `ν₀` black strands before the next one is zero, `T^(λ)(ν)`
is zero unless `ν ≤ ν₀`, and `T^(λ)(ν₀)` has an idempotent of degree zero
with scalar corner that generates the unit ideal. -/
theorem exists_lowestContent (hC : C.IsFiniteType) :
    ∃ ν₀ : I →₀ ℕ,
      (∀ j, (lam 0 j : ℤ) - (ν₀.sum fun i m => (m : ℤ) * C.cartan j i) ≤ 0) ∧
      (∀ N : ℕ, (∀ j, lam 0 j = N) →
        ∀ j, (lam 0 j : ℤ) - (ν₀.sum fun i m => (m : ℤ) * C.cartan j i) = -(N : ℤ)) ∧
      (∀ {ℓ : ℕ} (μ : Fin (ℓ + 1) → I → ℕ), μ 0 = lam 0 → ∀ {ν : I →₀ ℕ}
        (w : Stendhal.Triple ν (ℓ + 1)) (u : List I) (z : List (Option I)),
        w.1 = none :: (u.map some ++ z) → ¬(u : Multiset I) ≤ Finsupp.toMultiset ν₀ →
          e P μ w = 0) ∧
      (∀ ν : I →₀ ℕ, ¬ν ≤ ν₀ → Subsingleton (TensorProductAlgebra P lam ν)) ∧
      ∃ ε : TensorProductAlgebra P lam ν₀, IsIdempotentElem ε ∧ ε ∈ degreePiece P lam ν₀ 0 ∧
        ε ≠ 0 ∧ (∀ a, ε * a * ε = a → ∃ c : k, a = c • ε) ∧
        1 ∈ GradedProjective.factorIdeal k ε := by
  obtain ⟨l, hl⟩ := hC.exists_isLongestWord
  obtain ⟨ν₀, hν₀, hwt, -⟩ := prod_braidOp_extremalVector C (lam 0) hC hl.1
  refine ⟨ν₀, fun j => ?_, fun N hN j => ?_, fun μ hμ ν w u z hw hu => ?_,
    fun ν hν => subsingleton_of_not_le P hC hl hν₀ hν, exists_lowestIdempotent P lam hC hl hν₀⟩
  · rw [← hwt j]
    exact (extremalVector_of_isLongestWord C (lam 0) hC hl j).2.2
  · rw [← hwt j, extremalWeight_of_forall_eq hl hN]
  · refine e_eq_zero_of_not_weight_le P hC hl hν₀ μ hμ w hw fun hle => hu ?_
    rw [← toMultiset_weight]
    exact Finsupp.toMultiset_strictMono.monotone hle

end Canon.TensorProductAlgebra

end

/-
The invariants at a complex level in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.ColouredTrace
import Canon.Bridge.Proofs.QuantumLie.WeylFamily
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.QuantumInvariant.ColourLinear
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredSplitCurl

/-!
# The value of a coloured closed braid at a complex level in the two parts of the library

This library computes the invariant of a closed braid over `ℂ(s)` in a sum of highest weight
modules and then substitutes `ζ` for `s`; the other one works at `ζ` in Weyl modules. The
invariant is one integral Laurent polynomial at every parameter, so the two numbers agree, the
module `V_{-w₀ λ}` of this library being the dual of the Weyl module of `λ`.

## Main statements

* `QuantumGroup.isColouredInvariant_eval_braidValue`: one module on each component.
* `QuantumGroup.isColourValue_eval_braidValue`: combinations of modules on the components.
* `QuantumGroup.exists_support_kirbyColor`: the Kirby colours agree.
* `QuantumGroup.isColourValue_kirbyValue`: every component coloured by the Kirby colour.
-/

noncomputable section

open Canon (evalLaurent LusztigSpecialisation)
open Canon.LusztigSpecialisation
open QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie
open scoped LaurentPolynomial

namespace QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The longest element followed by the opposite permutes the coordinates of the weights. -/
theorem exists_equiv_weightWord_apply {w₀ : List I} (hw₀ : C.IsLongestWord w₀) :
    ∃ σ : I ≃ I, ∀ (x : I → ℤ) (i : I), C.weightWord w₀ x i = -x (σ i) := by
  classical
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hrev := CartanDatum.IsLongestWord.reverse C hw₀
  have key : ∀ i, ∃ k, ∀ x : I → ℤ, C.weightWord w₀ x i = -x k := by
    intro i
    obtain ⟨k, hk⟩ := CartanDatum.IsLongestWord.exists_wordProd_single_eq C hrev i
    have hd : (C.d i : ℤ) = C.d k := by
      have h1 := C.latticeForm_wordProd w₀.reverse (Finsupp.single i 1) (Finsupp.single i 1)
      rw [hk, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg,
        CartanDatum.latticeForm_single_single, CartanDatum.latticeForm_single_single,
        C.cartan_diag, C.cartan_diag] at h1
      linarith
    refine ⟨k, fun x => ?_⟩
    have h := C.scaledWeightForm_weightWord w₀.reverse
      (C.toWeight (Finsupp.single i 1 : I →₀ ℤ)) (C.weightWord w₀ x)
    rw [C.weightWord_reverse_weightWord, ← C.toWeight_wordProd, hk,
      CartanDatum.scaledWeightForm_toWeight_left,
      CartanDatum.scaledWeightForm_toWeight_left] at h
    have h' := mul_left_cancel₀ (C.index_pos hC).ne' h
    simp [CartanDatum.form, Finsupp.single_apply, ← hd] at h'
    rw [← mul_neg] at h'
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne') h'.symm
  choose σ hσ using key
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 fun a b h => ?_), fun x i => ?_⟩
  · by_contra hne
    have ha := hσ a (C.weightWord w₀.reverse (Pi.single a 1))
    have hb := hσ b (C.weightWord w₀.reverse (Pi.single a 1))
    rw [C.weightWord_weightWord_reverse, Pi.single_eq_same] at ha
    rw [C.weightWord_weightWord_reverse, Pi.single_eq_of_ne (Ne.symm hne), ← h, ← ha] at hb
    exact zero_ne_one hb
  · exact hσ i x

variable [DecidableEq I]

/-- The variable of the rational functions gives a parameter at which the substitution of
rational Laurent polynomials is injective. -/
theorem injective_evalLaurent_ratParam_pow (hC : C.IsFiniteType) :
    Function.Injective (evalLaurent ((ratParam : (RatFunc ℂ)ˣ) ^ C.index)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (L : ℤ) = C.index := ⟨_, Int.toNat_of_nonneg (C.index_pos hC).le⟩
  have hL0 : 0 < L := by
    have := C.index_pos hC
    omega
  rw [← hL, zpow_natCast, injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have h0 : evalLaurent ((ratParam : (RatFunc ℂ)ˣ) ^ L) p.toLaurent = 0 := by
    rw [hp, map_mul, hf, zero_mul]
  have e : (evalLaurent ((ratParam : (RatFunc ℂ)ˣ) ^ L)).comp Polynomial.toLaurent =
      ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp (Polynomial.expand ℂ L).toRingHom).comp
        (Polynomial.mapRingHom (Rat.castHom ℂ)) :=
    Polynomial.ringHom_ext' (RingHom.ext_rat _ _) (by
      simp [evalLaurent, ratParam, RatFunc.algebraMap_X, Units.val_pow_eq_pow_val])
  rw [← RingHom.comp_apply, e, RingHom.comp_apply, RingHom.comp_apply,
    FaithfulSMul.algebraMap_eq_zero_iff] at h0
  have hp0 : p = 0 :=
    (Polynomial.map_eq_zero (Rat.castHom ℂ)).1 ((Polynomial.expand_eq_zero hL0).1 h0)
  rw [hp0, map_zero] at hp
  exact ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero).1 hp.symm

/-- An integral Laurent polynomial in a power of the variable is a Laurent polynomial, and
substitution in it gives the polynomial in the power of the number. -/
theorem eval_eval₂_ratParam_pow (m : ℕ) (P : ℤ[T;T⁻¹]) (ζ : ℂˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ)) (ratParam ^ m) P ∈ laurentRing ℂ ∧
      RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
          (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ)) (ratParam ^ m) P) =
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (ζ ^ m) P := by
  have hX : (RatFunc.X : RatFunc ℂ) ^ (m : ℕ) = ((ratParam ^ m : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    simp [ratParam]
  let t : (laurentRing ℂ)ˣ :=
    { val := ⟨RatFunc.X ^ (m : ℤ), zpow_mem_laurentRing _⟩
      inv := ⟨RatFunc.X ^ (-(m : ℤ)), zpow_mem_laurentRing _⟩
      val_inv := Subtype.ext (by simp [RatFunc.X_ne_zero])
      inv_val := Subtype.ext (by simp [RatFunc.X_ne_zero]) }
  set x : laurentRing ℂ := LaurentPolynomial.eval₂ (Int.castRingHom _) t P with hx
  have hval : (x : RatFunc ℂ) =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ)) (ratParam ^ m) P := by
    rw [hx, ← Subring.subtype_apply]
    clear hx x
    induction P using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T k a =>
      simp only [map_mul, LaurentPolynomial.eval₂_T, eq_intCast,
        map_intCast]
      congr 1
      have ht : Units.map (laurentRing ℂ).subtype.toMonoidHom t = ratParam ^ m :=
        Units.ext (by simp [t, ratParam])
      rw [← ht, ← map_zpow]
      rfl
  refine ⟨hval ▸ x.2, ?_⟩
  rw [← hval, ← laurentEval_apply (ζ : ℂ) ζ.ne_zero, hx]
  clear hval hx x
  induction P using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T k a =>
    simp only [map_mul, LaurentPolynomial.eval₂_T, eq_intCast,
      map_intCast]
    congr 1
    have ht : Units.map (laurentEval (ζ : ℂ) ζ.ne_zero).toMonoidHom t = ζ ^ m := by
      refine Units.ext ?_
      show RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (RatFunc.X ^ (m : ℤ)) = _
      rw [zpow_natCast, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]
      simp [Polynomial.eval₂_pow]
    rw [← ht, ← map_zpow]
    rfl

variable {C} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) ((ratParam : (RatFunc ℂ)ˣ) ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ}
  (hcol : IsHighestWeightSum C ratParam ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
  (hd : ∃ i, C.d i = 1) {n : ℕ} (w : List (Fin (n - 1) × Bool))

include hcol hw₀ hd in
/-- The state sum with one module on each component is the integral Laurent polynomial that is
the coloured number of the other part of the library at every parameter. -/
theorem exists_braidValue_eq_eval₂ (g : ReshetikhinTuraev.Component w → I → ℕ)
    (hg : ∀ c, (-C.weightWord w₀ fun i => (g c i : ℤ)) ∈ Set.range col) :
    ∃ P : ℤ[T;T⁻¹],
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
          (fun c μ => if (-C.weightWord w₀ fun i => (g c i : ℤ)) = μ then 1 else 0) =
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ))
          (ratParam ^ (C.toOther.connectionIndex / C.toOther.weightDenominator)) P ∧
      ∀ ζ : ℂˣ, IsColouredInvariant C.toOther (C.toOther.quantumParameter ζ)
        (C.toOther.rMatrixRoot ζ)
        (fun j => WeylModule C.toOther (C.toOther.quantumParameter ζ) (g j))
        (Canon.BraidGroup.ofWord w) (ReshetikhinTuraev.Component.mk w)
        (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (C.toOther.rMatrixRoot ζ) P) := by
  classical
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hD := C.isFiniteType_toOther hC
  have hs := injective_evalLaurent_ratParam_pow C hC
  have hidx := C.natCast_connectionIndex_toOther hC
  set t : (RatFunc ℂ)ˣ :=
    ratParam ^ (C.toOther.connectionIndex / C.toOther.weightDenominator) with htdef
  have ht : t = ratParam ^ (C.index / C.toOther.weightDenominator) := by
    rw [htdef, ← hidx, ← Int.natCast_div, zpow_natCast]
  have htL : t ^ C.toOther.weightDenominator = (ratParam : (RatFunc ℂ)ˣ) ^ C.index := by
    rw [htdef, ← pow_mul, Nat.div_mul_cancel hD.weightDenominator_dvd_connectionIndex, ← hidx,
      zpow_natCast]
  have hcl := Braid.comp_mk_toPerm_ofWord w (fun c => c)
  obtain ⟨P, hP⟩ := exists_laurent_isColouredInvariant hD g (Canon.BraidGroup.ofWord w)
    (ReshetikhinTuraev.Component.mk w) hcl
  refine ⟨P, ?_, fun ζ => hP _ _ (hD.rMatrixRoot_pow ζ)⟩
  let g' : {x // x ∈ Finset.univ.image g} → I → ℕ := Subtype.val
  let φ : ReshetikhinTuraev.Component w → {x // x ∈ Finset.univ.image g} :=
    fun c => ⟨g c, Finset.mem_image_of_mem g (Finset.mem_univ c)⟩
  obtain ⟨N', b, part, wt, hoff, hsurj, hb, hsum⟩ :=
    exists_basis_isHighestWeightSum_weylModule C ratParam hs hw₀ g'
  have hsum' := hsum Subtype.val_injective
  obtain ⟨y, hy⟩ := exists_isColouredInvariant_weylModule g' hD htL (Canon.BraidGroup.ofWord w)
    (φ ∘ ReshetikhinTuraev.Component.mk w) fun p => congrArg φ (hcl p)
  obtain ⟨-, -, -, -, word, R, θ, hR, hθ, -⟩ := hy.exists_eq_trace
  have hname : Function.Injective fun j => -C.weightWord w₀ fun i => (g' j i : ℤ) := by
    intro j j' h
    have h' := congrArg (C.weightWord w₀.reverse) (neg_inj.1 h)
    rw [C.weightWord_reverse_weightWord, C.weightWord_reverse_weightWord] at h'
    exact Subtype.val_injective (funext fun i => Int.ofNat_inj.1 (congrFun h' i))
  have key := isColouredInvariant_braidValue C ratParam hs part hoff hb
    (fun j => isTypeOne_weylModule C.toOther _ (g' j)) hname (w₀ := w₀) hsum' hw₀ hd ht hR hθ w φ
  refine (braidValue_eq_of_isHighestWeightSum C ratParam ρ (dualRep C ratParam hs b)
    (pow_index_pow_ne_one_of_injective C ratParam hs) hcol hsum' hw₀ hw₀ w _ fun k μ hμ => ?_).trans
      (IsColouredInvariant.eq_of_rename (g := g') hD φ (hP _ t htL) key).symm
  have hk : (-C.weightWord w₀ fun i => (g k i : ℤ)) = μ := by
    by_contra h
    exact hμ (if_neg h)
  subst hk
  obtain ⟨a, ha⟩ := hsurj (φ k)
  exact ⟨hg k, a, by simp [ha, g', φ]⟩

include hcol hw₀ hd in
/-- **One module on each component.** The state sum evaluated at `ζ` is the coloured number at
`ζ`. -/
theorem isColouredInvariant_eval_braidValue (ζ : ℂˣ) (g : ReshetikhinTuraev.Component w → I → ℕ)
    (hg : ∀ c, (-C.weightWord w₀ fun i => (g c i : ℤ)) ∈ Set.range col) :
    braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        (fun c μ => if (-C.weightWord w₀ fun i => (g c i : ℤ)) = μ then 1 else 0) ∈ laurentRing ℂ ∧
      IsColouredInvariant C.toOther (C.toOther.quantumParameter ζ) (C.toOther.rMatrixRoot ζ)
        (fun j => WeylModule C.toOther (C.toOther.quantumParameter ζ) (g j))
        (Canon.BraidGroup.ofWord w) (ReshetikhinTuraev.Component.mk w)
        (RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
          (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
            fun c μ => if (-C.weightWord w₀ fun i => (g c i : ℤ)) = μ then 1 else 0)) := by
  obtain ⟨P, hP, hζ⟩ := exists_braidValue_eq_eval₂ hcol hw₀ hd w g hg
  obtain ⟨hmem, he⟩ := eval_eval₂_ratParam_pow
    (C.toOther.connectionIndex / C.toOther.weightDenominator) P ζ
  rw [hP]
  exact ⟨hmem, he.symm ▸ hζ ζ⟩

include hcol hw₀ hd in
/-- The quantum dimension evaluated at `ζ` is that of the Weyl module. -/
theorem eval_quantumDim (ζ : ℂˣ) (g : I → ℕ)
    (hg : (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ Set.range col) :
    IsStrongKirbyLevel.quantumDim C ratParam ρ col (-C.weightWord w₀ fun i => (g i : ℤ)) ∈
        laurentRing ℂ ∧
      RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
          (IsStrongKirbyLevel.quantumDim C ratParam ρ col (-C.weightWord w₀ fun i => (g i : ℤ))) =
        C.toOther.weylQuantumDimension (C.toOther.quantumParameter ζ) g := by
  obtain ⟨hmem, h⟩ := isColouredInvariant_eval_braidValue hcol hw₀ hd
    ([] : List (Fin (1 - 1) × Bool)) ζ (fun _ => g) fun _ => hg
  rw [quantumDim_eq_braidValue_nil C ratParam ρ (braiding C ratParam ρ ρ w₀)]
  refine ⟨hmem, ?_⟩
  rw [Canon.BraidGroup.ofWord_nil] at h
  rw [h.eq_prod_one, Fin.prod_univ_one]
  rfl

omit [Fintype I] in
/-- The first slots of the components, as a product over the components. -/
theorem exists_prod_first_slot_eq {K : Type*} [CommMonoid K] :
    ∃ first : ReshetikhinTuraev.Component w → Fin n,
      ∀ F : ReshetikhinTuraev.Component w → Fin n → K,
        (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
            ReshetikhinTuraev.Component.mk w j then F (ReshetikhinTuraev.Component.mk w j) j else 1) =
          ∏ k, F k (first k) := by
  classical
  choose first hmk hfst huniq using exists_first_slot w
  refine ⟨first, fun F => ?_⟩
  rw [← Finset.prod_filter]
  refine Finset.prod_bij' (fun j _ => ReshetikhinTuraev.Component.mk w j) (fun k _ => first k)
    (fun j _ => Finset.mem_univ _) (fun k _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hfst k⟩)
    (fun j hj => (huniq _ j rfl (Finset.mem_filter.1 hj).2).symm) (fun k _ => hmk k) fun j hj => ?_
  exact congrArg _ (huniq _ j rfl (Finset.mem_filter.1 hj).2)

omit [Fintype I] in
/-- A product of functions supported in finite sets is the sum over the points of the sets. -/
theorem prod_eq_sum_piFinset {α β K : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    [CommSemiring K] (S : α → Finset β) (f : α → β → K) (hf : ∀ a x, f a x ≠ 0 → x ∈ S a)
    (x : α → β) :
    ∏ a, f a (x a) =
      ∑ G ∈ Fintype.piFinset S, (∏ a, f a (G a)) * ∏ a, if G a = x a then 1 else 0 := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum S fun a b => f a b * if b = x a then 1 else 0]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  by_cases h : x a ∈ S a
  · rw [if_pos h]
  · rw [if_neg h]
    by_contra hne
    exact h (hf a _ hne)

/-- The state sum is the sum over the choices of one module on each component. -/
theorem braidValue_eq_sum_piFinset {K : Type*} [Field K] {s : Kˣ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (col : ι → I → ℤ) (c : Matrix (ι × ι) (ι × ι) K)
    (S : ReshetikhinTuraev.Component w → Finset (I → ℤ))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) (hω : ∀ k μ, ω k μ ≠ 0 → μ ∈ S k) :
    braidValue C s ρ col c w ω =
      ∑ G ∈ Fintype.piFinset S, (∏ k, ω k (G k)) *
        braidValue C s ρ col c w fun k μ => if G k = μ then 1 else 0 := by
  obtain ⟨first, hfirst⟩ := exists_prod_first_slot_eq (K := K) w
  simp only [braidValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hfirst fun k j => ω k (col (f j)), prod_eq_sum_piFinset S ω hω fun k => col (f (first k)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [hfirst fun k j => if G k = col (f j) then 1 else 0, mul_assoc]

include hcol hw₀ hd in
/-- **Combinations of modules on the components.** The state sum evaluated at `ζ` is the value of
the coloured closed braid at `ζ`, when the colour of the module of `λ` in the other part of the library is
the colour of the module of `-w₀ λ` in this one. -/
theorem isColourValue_eval_braidValue (ζ : ℂˣ)
    (Ω : ReshetikhinTuraev.Component w → Canon.CartanDatum.Colour I ℂ)
    (S : ReshetikhinTuraev.Component w → Finset (I → ℕ)) (hS : ∀ k, (Ω k).support ⊆ S k)
    (hSr : ∀ k, ∀ g ∈ S k, (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ Set.range col)
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → RatFunc ℂ)
    (hω : ∀ k μ, ω k μ ≠ 0 → ∃ g ∈ S k, (-C.weightWord w₀ fun i => (g i : ℤ)) = μ)
    (hωΩ : ∀ k, ∀ g ∈ S k, ω k (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ laurentRing ℂ ∧
      RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (ω k (-C.weightWord w₀ fun i => (g i : ℤ))) = Ω k g) :
    C.toOther.IsColourValue ζ (Canon.BraidGroup.ofWord w) (ReshetikhinTuraev.Component.mk w) Ω
      (RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
        (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w ω)) := by
  classical
  refine ⟨⟨ReshetikhinTuraev.Component.mk_surjective w, fun p q => ?_⟩, ?_⟩
  · rw [← Equiv.Perm.sameCycle_inv, Braid.inv_toPerm_ofWord]
    exact Quotient.eq''
  have hinj : Function.Injective fun g : I → ℕ => -C.weightWord w₀ fun i => (g i : ℤ) := by
    intro a b h
    have h' := congrArg (C.weightWord w₀.reverse) (neg_inj.1 h)
    rw [C.weightWord_reverse_weightWord, C.weightWord_reverse_weightWord] at h'
    exact funext fun i => Int.ofNat_inj.1 (congrFun h' i)
  refine ⟨fun g => RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
    (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
      fun c μ => if (-C.weightWord w₀ fun i => (g c i : ℤ)) = μ then 1 else 0),
    fun g hg => (isColouredInvariant_eval_braidValue hcol hw₀ hd w ζ g fun c =>
      hSr c _ (hS c (by simp only [Fintype.mem_piFinset] at hg; exact hg c))).2, ?_⟩
  have hterm : ∀ g : {g // g ∈ Fintype.piFinset S},
      ((∏ k, ω k (-C.weightWord w₀ fun i => (g.1 k i : ℤ))) *
        braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
          fun c μ => if (-C.weightWord w₀ fun i => (g.1 c i : ℤ)) = μ then 1 else 0) ∈
        laurentRing ℂ ∧
      RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
          ((∏ k, ω k (-C.weightWord w₀ fun i => (g.1 k i : ℤ))) *
            braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
              fun c μ => if (-C.weightWord w₀ fun i => (g.1 c i : ℤ)) = μ then 1 else 0) =
        (∏ k, Ω k (g.1 k)) * RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
          (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
            fun c μ => if (-C.weightWord w₀ fun i => (g.1 c i : ℤ)) = μ then 1 else 0) := by
    intro g
    have hg' := Fintype.mem_piFinset.1 g.2
    have hb := (isColouredInvariant_eval_braidValue hcol hw₀ hd w ζ g.1
      fun c => hSr c _ (hg' c)).1
    have hp := prod_mem fun k (_ : k ∈ Finset.univ) => (hωΩ k _ (hg' k)).1
    refine ⟨mul_mem hp hb, ?_⟩
    rw [← laurentEval_apply (ζ : ℂ) ζ.ne_zero ⟨_, mul_mem hp hb⟩,
      show (⟨_, mul_mem hp hb⟩ : laurentRing ℂ) = (∏ k, ⟨_, (hωΩ k _ (hg' k)).1⟩) * ⟨_, hb⟩ from
        Subtype.ext (by simp), map_mul, map_prod]
    exact congrArg (· * _) (Finset.prod_congr rfl fun k _ => (hωΩ k _ (hg' k)).2)
  have hsum := map_sum (laurentEval (ζ : ℂ) ζ.ne_zero)
    (fun g => (⟨_, (hterm g).1⟩ : laurentRing ℂ)) Finset.univ
  simp only [laurentEval_apply, AddSubmonoidClass.coe_finsetSum] at hsum
  rw [braidValue_eq_sum_piFinset w ρ col _ (fun k => (S k).image fun g =>
      -C.weightWord w₀ fun i => (g i : ℤ)) ω fun k μ hμ => Finset.mem_image.2 (hω k μ hμ),
    Fintype.piFinset_image, Finset.sum_image fun a _ b _ h => funext fun k => hinj (congrFun h k),
    ← Finset.sum_coe_sort, hsum, Finset.sum_congr rfl fun g _ => (hterm g).2, Finset.sum_coe_sort
      (Fintype.piFinset S) fun g => (∏ k, Ω k (g k)) * RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
        (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
          fun c μ => if (-C.weightWord w₀ fun i => (g c i : ℤ)) = μ then 1 else 0)]
  symm
  convert Finset.sum_subset (Fintype.piFinset_subset _ _ hS) fun g _ hg => ?_
  obtain ⟨k, hk⟩ : ∃ k, g k ∉ (Ω k).support := by
    simpa [Fintype.mem_piFinset] using hg
  exact mul_eq_zero_of_left
    (Finset.prod_eq_zero (f := fun j => Ω j (g j)) (Finset.mem_univ k)
      (Finsupp.notMem_support_iff.1 hk)) _

include hcol hw₀ hd in
/-- The colour `Ω(ζ)` is supported on the images of finitely many weights of the other part of the library,
and there evaluates to `Ω_g(ζ)`. -/
theorem exists_support_kirbyColor (ζ : ℂˣ)
    (hbox : IsStrongKirbyLevel.box C (ζ : ℂ) ⊆ Set.range col) :
    ∃ S : Finset (I → ℕ), (C.toOther.kirbyCandidate ζ).support ⊆ S ∧
      (∀ g ∈ S, (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ Set.range col) ∧
      (∀ μ, IsStrongKirbyLevel.kirbyColor C (ζ : ℂ) ρ col μ ≠ 0 →
        ∃ g ∈ S, (-C.weightWord w₀ fun i => (g i : ℤ)) = μ) ∧
      ∀ g ∈ S,
        IsStrongKirbyLevel.kirbyColor C (ζ : ℂ) ρ col (-C.weightWord w₀ fun i => (g i : ℤ)) ∈
            laurentRing ℂ ∧
          RatFunc.eval (RingHom.id ℂ) (ζ : ℂ)
              (IsStrongKirbyLevel.kirbyColor C (ζ : ℂ) ρ col
                (-C.weightWord w₀ fun i => (g i : ℤ))) = C.toOther.kirbyCandidate ζ g := by
  classical
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  have hneg : ∀ g : I → ℕ, (-C.weightWord w₀ fun i => (g i : ℤ)) = fun i => (g (σ i) : ℤ) :=
    fun g => funext fun i => by rw [Pi.neg_apply, hσ, neg_neg]
  set B := 2 * orderOf (ζ ^ (2 * C.toOther.connectionIndex)) * C.toOther.connectionIndex with hB
  have hbound : 2 * (orderOf ((ζ : ℂ) ^ (2 * C.index)) : ℤ) * C.index = (B : ℤ) := by
    rw [hB, ← orderOf_units, ← C.natCast_connectionIndex_toOther hC]
    simp [← zpow_natCast]
  have hmem : ∀ g : I → ℕ, (g ∈ Fintype.piFinset fun _ : I => Finset.range B) ↔
      (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ IsStrongKirbyLevel.box C (ζ : ℂ) := by
    intro g
    rw [hneg, IsStrongKirbyLevel.box, Set.mem_ofPred_eq, hbound, Fintype.mem_piFinset]
    simp only [Finset.mem_range, Int.natCast_nonneg, true_and, Nat.cast_lt]
    exact σ.forall_congr_right.symm
  refine ⟨Fintype.piFinset fun _ : I => Finset.range B, fun g hg => ?_,
    fun g hg => hbox ((hmem g).1 hg), fun μ hμ => ?_, fun g hg => ?_⟩
  · by_contra h
    refine Finsupp.mem_support_iff.1 hg ?_
    rw [Canon.CartanDatum.kirbyCandidate, ← hB, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun x hx =>
      Finsupp.single_eq_of_ne' (by rintro rfl; exact h (by convert hx))
  · have hμb : μ ∈ IsStrongKirbyLevel.box C (ζ : ℂ) := by
      by_contra h
      exact hμ (if_neg h)
    refine ⟨fun i => (μ (σ.symm i)).toNat, ?_, funext fun i => ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
      have := hμb (σ.symm i)
      rw [hbound] at this
      omega
    · rw [hneg]
      simp [Int.toNat_of_nonneg (hμb i).1]
  · have hg' := (hmem g).1 hg
    simp only [IsStrongKirbyLevel.kirbyColor, if_pos hg']
    obtain ⟨h1, h2⟩ := eval_quantumDim hcol hw₀ hd ζ g (hbox hg')
    refine ⟨h1, h2.trans ?_⟩
    rw [Canon.CartanDatum.kirbyCandidate, ← hB, Finsupp.finsetSum_apply,
      Finset.sum_eq_single g (fun x _ hx => Finsupp.single_eq_of_ne' hx)
        fun h => (h (by convert hg)).elim,
      Finsupp.single_eq_same]

include hcol hw₀ hd in
/-- **The Kirby colour.** The invariant coloured by the Kirby colour at `ζ` is the value of the
closed braid coloured by the colour `Ω_g(ζ)` of the other part of the library. -/
theorem isColourValue_kirbyValue (ζ : ℂˣ)
    (hbox : IsStrongKirbyLevel.box C (ζ : ℂ) ⊆ Set.range col) :
    C.toOther.IsColourValue ζ (Canon.BraidGroup.ofWord w) (ReshetikhinTuraev.Component.mk w)
      (fun _ => C.toOther.kirbyCandidate ζ)
      (IsStrongKirbyLevel.kirbyValue C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) w) := by
  obtain ⟨S, hS, hSr, hω, hωΩ⟩ := exists_support_kirbyColor hcol hw₀ hd ζ hbox
  exact isColourValue_eval_braidValue hcol hw₀ hd w ζ _ (fun _ => S) (fun _ => hS) (fun _ => hSr) _
    (fun _ => hω) fun _ => hωΩ

end QuantumGroup

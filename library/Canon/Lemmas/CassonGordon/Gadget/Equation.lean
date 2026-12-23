/-
The signature equation of the closed model of gadgets, caps and fillings.
-/
import Canon.Lemmas.CassonGordon.Gadget.Caps
import Canon.Lemmas.CassonGordon.Signature.CutFixedPart
import Canon.Lemmas.CassonGordon.Signature.InducedPiece
import Canon.Lemmas.CassonGordon.SliceBound.FixedWeight

/-!
# The equation of the closed model

For a weight negative on one pair of conjugate characters and positive on the others the defect of
an invariant subspace is the change of its signature plus four times the signature of its fixed
classes: twice the change by a weight negative on the trivial character, subtracted.  If all
weights see one signature the defects of invariant pieces to which the signatures add up sum
to zero.  So when a closed manifold is cut into `R` gadgets with fixed classes of signature `σ`,
caps of the legs and `R` fillings, `σ` and the defects of the caps are bounded as the fillings are.

## Main definitions

* `CassonGordon.weightDefect`: the defect of a subspace.

## Main results

* `CassonGordon.sum_weightDefect_eq_zero`: additivity.
* `CassonGordon.weightDefect_translates`: the defect of the translates of a piece.
* `CassonGordon.weightDefect_cap`: the defect of a cap.
* `CassonGordon.abs_add_capTerms_le`: the bound.
-/

open Set Function AlgebraicTopology MonoidAlgebra LinearMap.BilinForm PretzelColour Pointwise

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G]

/-- The defect of a subspace at a weight negative on a pair of characters, against the trivial
character. -/
def weightDefect {H : Type*} [AddCommGroup H] [Module ℚ H] (B : LinearMap.BilinForm ℚ H)
    (ρ : Representation ℚ G H) (w : MonoidAlgebra ℚ G) (A : Submodule ℚ H) : ℤ :=
  (B.weighted ρ w).signatureOn A - B.signatureOn A + 4 * B.signatureOn (A ⊓ fixedPart ⊤ ρ)

variable [Fintype G] [Fintype (⊤ : Subgroup G)] {χ : G →* Circle}

/-- The Fourier values of the reflection in the invariant classes are `-1` at the trivial
characters and `1` at the others. -/
theorem fourierValue_subgroupReflection_top (j : ℕ) [Decidable (∀ g, (χ g : ℂ) ^ j = 1)] :
    fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (subgroupReflection ⊤)) j =
      if ∀ g, (χ g : ℂ) ^ j = 1 then -1 else 1 := by
  classical
  have hcoeff : ∀ g, (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ)
      (subgroupReflection (⊤ : Subgroup G))).coeff g =
      (if 1 = g then 1 else 0) - 2 * (Fintype.card G : ℝ)⁻¹ := fun g => by
    have hsum : ∑ h : (⊤ : Subgroup G), (if (h : G) = g then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨g, trivial⟩ : (⊤ : Subgroup G))
        (fun l _ hl => if_neg fun e => hl (Subtype.ext e))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    simp only [MonoidAlgebra.coeff_mapRingHom, subgroupReflection, subgroupAverage, coeff_sub,
      coeff_smul, coeff_sum, one_def, coeff_single, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, smul_eq_mul, hsum,
      Subgroup.card_top, Rat.coe_castHom]
    rw [Nat.card_eq_fintype_card]
    push_cast [apply_ite]
    ring
  simp only [fourierValue, hcoeff, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_one, Circle.coe_one,
    one_pow, Complex.one_re, ← Complex.re_sum]
  split_ifs with h
  · simp [Finset.sum_congr rfl fun g _ => h g]
    norm_num
  · simp [sum_pow_eq_zero χ h]

omit [Fintype (⊤ : Subgroup G)] in
/-- The idempotents of the trivial characters are that of the power zero. -/
theorem eigenIdempotent_eq_zero_iff {j : ℕ} :
    eigenIdempotent χ j = eigenIdempotent χ 0 ↔ ∀ g, (χ g : ℂ) ^ j = 1 := by
  have hm : eigenMultiplicity χ 0 = 1 := eigenMultiplicity_zero χ
  refine ⟨fun h g => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun w : MonoidAlgebra ℝ G => w.coeff g) h
    simp only [coeff_eigenIdempotent, eigenMultiplicity_congr χ h, hm, Nat.cast_one, one_mul,
      pow_zero, Complex.one_re] at h1
    rw [div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at h1
    have hn : Complex.normSq ((χ g : ℂ) ^ j) = 1 := by rw [map_pow, Circle.normSq_coe, one_pow]
    rw [Complex.normSq_apply, h1] at hn
    have him : ((χ g : ℂ) ^ j).im = 0 := mul_self_eq_zero.1 (by linarith)
    exact Complex.ext (by rw [h1, Complex.one_re]) (by rw [him, Complex.one_im])
  · have hmj : eigenMultiplicity χ j = 1 := if_pos fun g => by
      rw [mul_comm, pow_mul, h g, one_pow]
    ext g
    rw [coeff_eigenIdempotent, coeff_eigenIdempotent, hmj, hm, h g, pow_zero]

/-- **Additivity.**  If the signatures of invariant subspaces add to those of a space on which
all weights see one signature, their defects add up to zero. -/
theorem sum_weightDefect_eq_zero {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H} (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) {κ : Type*} [Fintype κ] {A : κ → Submodule ℚ H}
    (hA : ∀ p g, ∀ x ∈ A p, ρ g x ∈ A p)
    (hall : ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (Fintype.card G : ℤ) * ∑ p, (B.weighted ρ w).signatureOn (A p) =
        (circulantForm w).signatureOn ⊤ * ∑ p, B.signatureOn (A p))
    (hχ : Injective χ) {i : ℕ} (hi : i < Fintype.card G) (hm : eigenMultiplicity χ i = 2)
    {w : MonoidAlgebra ℚ G} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    ∑ p, weightDefect B ρ w (A p) = 0 := by
  classical
  have hr := hall _ (isUnit_subgroupReflection ⊤) (mapDomain_inv_subgroupReflection ⊤)
  rw [signatureOn_circulantForm_eq χ hχ Fintype.card_pos (mapDomain_inv_subgroupReflection ⊤)
      (fun k hk => by
        rw [fourierValue_subgroupReflection_top, if_pos (eigenIdempotent_eq_zero_iff.1 hk)]
        exact neg_one_lt_zero)
      fun k hk => by
        rw [fourierValue_subgroupReflection_top,
          if_neg fun h => hk (eigenIdempotent_eq_zero_iff.2 h)]
        exact zero_lt_one,
    eigenMultiplicity_zero, Finset.sum_congr rfl fun p _ =>
      signatureOn_weighted_reflection_of_invariant (⊤ : Subgroup G) hB hρ (hA p)] at hr
  have hsplit := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) =>
    signatureOn_inf_fixed_add_inf_moving (⊤ : Subgroup G) hB hρ (hA p)
  have hwtop := hall w hu hw
  rw [signatureOn_circulantForm_eq χ hχ hi hw hneg hpos, hm] at hwtop
  have hne : (Fintype.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hr hsplit
  simp only [weightDefect, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast at hr hwtop
  refine (mul_eq_zero.1 (?_ : (Fintype.card G : ℤ) * _ = 0)).resolve_left hne
  linear_combination hwtop - 2 * hr + 2 * (Fintype.card G : ℤ) * hsplit

section Pieces

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {O : singularChain X 4 → X → Prop}

omit [Fintype (⊤ : Subgroup G)] in
/-- **The translates of a piece with fixed classes.**  If a piece is kept by a subgroup on which
the character is not trivial, is moved off itself by the other elements and has only classes fixed
by the subgroup, the defect of its translates is four times its signature. -/
theorem weightDefect_translates (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hχ : Injective χ) {i : ℕ} (hi : i < Fintype.card G) (H : Subgroup G)
    (hH : ∃ h ∈ H, (χ h : ℂ) ^ i ≠ 1)
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k)
    {U : Set X} (hU : IsOpen U) (hkeep : ∀ g ∈ H, g • U = U)
    (hdisj : ∀ g ∉ H, Disjoint U (g • U))
    (hfix : ∀ g ∈ H, ∀ x ∈ classesIn U 2, cohomologyRep G X 2 g x = x) :
    weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
        (classesIn (⋃ g : G, g • U) 2) =
      4 * (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn U 2) := by
  classical
  have := Oriented.finiteDimensional_middle hO (by norm_num : (4 : ℕ) ≠ 0) (k := 2) rfl
  have hρ := Oriented.selfPairing_cohomologyRep hO hg (rfl : 2 + 2 = 4)
  have hinv : ∀ g : G, g • (⋃ g' : G, g' • U) = ⋃ g' : G, g' • U := fun g => by
    rw [smul_set_iUnion]
    refine Function.Surjective.iUnion_comp (Equiv.mulLeft g).surjective (fun g' : G => g' • U) ▸ ?_
    exact iUnion_congr fun g' => by rw [Equiv.coe_mulLeft, smul_smul]
  have hle : classesIn (⋃ g : G, g • U) 2 ≤ fixedPart H (cohomologyRep G X 2) := by
    rw [classesIn_iUnion_translates H hU hkeep hdisj]
    refine iSup_le fun g => ?_
    rintro _ ⟨x, hx, rfl⟩ l
    show cohomologyRep G X 2 (l : G) (cohomologyRep G X 2 g x) = cohomologyRep G X 2 g x
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
      hfix l l.2 x hx]
  rw [weightDefect, signatureOn_weighted_eq_of_le_fixedPart H χ hχ
      (Oriented.selfPairing_isSymm hO rfl even_two) hρ hw hi hH hneg hpos
      (fun g x hx => Oriented.cohomologyRep_mem_classesIn_self hinv g hx) hle,
    sub_self, zero_add, classesIn_iUnion_translates H hU hkeep hdisj,
    signatureOn_iSup_translates_inf_fixedPart_top H hρ
      (fun g hg x hx => hkeep g hg ▸ cohomologyRep_mem_classesIn g hx)
      (fun g hg x hx y hy => Oriented.selfPairing_eq_zero_of_disjoint hO rfl (hU.smul g)
        (hdisj g hg) hx (cohomologyRep_mem_classesIn g hy)),
    inf_eq_left.2 fun x hx (l : H) => hfix l l.2 x hx]

open Knot.CassonGordon in
open SquareSurface in
/-- **The defect of a cap** is four times the difference of its sums at the character and at
zero. -/
theorem weightDefect_cap {N : ℕ} [NeZero N] [Fact (1 < N)] {b c : ℤ} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hbc : (N : ℤ) ∣ b * c - 1) (hb : IsUnit (b : ZMod N))
    {φ : Multiplicative (ZMod N) →* G}
    {e : C(InducedQuotient φ (cornerData hb).Punctured, X)} (he : Topology.IsOpenEmbedding e)
    (hee : ∀ (g : G) x, e (g • x) = g • e x)
    {OP : singularChain (SquareSurface N (b : ZMod N)) 4 → SquareSurface N (b : ZMod N) → Prop}
    (hOP : IsOrientation OP)
    (hneg' : Oriented.selfPairing hOP (rfl : 2 + 2 = 4) =
      -Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (b : ZMod N))) rfl)
    (hor : MapsOrientation (subsetInclusion ((cornerData hb).puncture : Set _))
      (pullbackOrientation
        (e.comp (inducedClass φ 1) : C((cornerData hb).Punctured, X)) O) OP)
    (hχ : Injective χ) {t : ℤ}
    (hT : (χ (φ (Multiplicative.ofAdd 1)) : ℂ) = ZMod.stdAddChar (t : ZMod N))
    {i : ℕ} (hi : i < Fintype.card G) (hm : eigenMultiplicity χ i = 2)
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
        (classesIn (range e) 2) = 4 * (pairSum N c (i * t) - pairSum N c 0) := by
  classical
  have := Oriented.finiteDimensional_middle hO (by norm_num : (4 : ℕ) ≠ 0) (k := 2) rfl
  have hinv : ∀ g : G, g • range e = range e := fun g => by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun ⟨u, hu⟩ => ⟨g • u, by rw [hee, hu, smul_inv_smul]⟩,
      fun ⟨u, hu⟩ => ⟨g⁻¹ • u, by rw [hee, hu]⟩⟩
  have hA : ∀ g, ∀ x ∈ classesIn (range e) 2, cohomologyRep G X 2 g x ∈ classesIn (range e) 2 :=
    fun g x hx => Oriented.cohomologyRep_mem_classesIn_self hinv g hx
  have h0 := signatureOn_cap_sub hO hg hbc hb he hee hOP hneg' hor hχ hT
    (mapDomain_inv_subgroupReflection (⊤ : Subgroup G)) Fintype.card_pos
    (fun k hk => by
      rw [fourierValue_subgroupReflection_top, if_pos (eigenIdempotent_eq_zero_iff.1 hk)]
      exact neg_one_lt_zero)
    fun k hk => by
      rw [fourierValue_subgroupReflection_top, if_neg fun h => hk (eigenIdempotent_eq_zero_iff.2 h)]
      exact zero_lt_one
  have hi' := signatureOn_cap_sub hO hg hbc hb he hee hOP hneg' hor hχ hT hw hi hneg hpos
  have hB := Oriented.selfPairing_isSymm hO (rfl : 2 + 2 = 4) even_two
  have hρ := Oriented.selfPairing_cohomologyRep hO hg (rfl : 2 + 2 = 4)
  rw [signatureOn_weighted_reflection_of_invariant _ hB hρ hA, eigenMultiplicity_zero,
    Nat.cast_zero, zero_mul, ← signatureOn_inf_fixed_add_inf_moving (⊤ : Subgroup G) hB hρ hA]
    at h0
  rw [hm] at hi'
  push_cast at h0 hi'
  rw [weightDefect]
  linarith

/-- **The bound of the closed model.** -/
theorem abs_add_capTerms_le (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hχ : Injective χ) {i : ℕ} (hi : i < Fintype.card G) (hm : eigenMultiplicity χ i = 2)
    -- the pieces
    {ι κW κF : Type} [Fintype ι] [Fintype κW] [Fintype κF] {κC : ι → Type} [∀ l, Fintype (κC l)]
    {W : κW → Set X} {C : (l : ι) → κC l → Set X} {F : κF → Set X}
    (hinvW : ∀ p (g : G), g • W p = W p) (hinvC : ∀ l p (g : G), g • C l p = C l p)
    (hinvF : ∀ p (g : G), g • F p = F p)
    (hall : ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (Fintype.card G : ℤ) *
          (∑ p, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2)
              w).signatureOn (classesIn (W p) 2) +
            (∑ l, ∑ p, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2)
                w).signatureOn (classesIn (C l p) 2) +
              ∑ p, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2)
                w).signatureOn (classesIn (F p) 2))) =
        (circulantForm w).signatureOn ⊤ *
          (∑ p, (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (W p) 2) +
            (∑ l, ∑ p, (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (C l p) 2) +
              ∑ p, (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (F p) 2))))
    -- their numbers
    {R : ℕ} (hR : 0 < R) (hW : Fintype.card κW = R) (hF : Fintype.card κF = R)
    {N : ι → ℕ} (hN : ∀ l, N l = 1 ∨ Fintype.card (κC l) * N l ^ 2 = R)
    -- their defects
    {σ : ℤ}
    (hWdef : ∀ p, ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
        fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0) →
      (∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
        0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) →
      weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
        (classesIn (W p) 2) = 4 * σ)
    {c t : ι → ℤ}
    (hC : ∀ l p, ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
        fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0) →
      (∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
        0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) →
      weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
        (classesIn (C l p) 2) = 4 * (pairSum (N l) (c l) (t l) - pairSum (N l) (c l) 0))
    {n : ℕ}
    (hFfix : ∀ p, (Oriented.selfPairing hO (k := 2) rfl).signatureOn
      (classesIn (F p) 2 ⊓ fixedPart ⊤ (cohomologyRep G X 2)) = 0)
    (hFbound : ∀ p, ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
        fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0) →
      (∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
        0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) →
      (((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
          (classesIn (F p) 2) -
        (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (F p) 2)).natAbs ≤
          4 * (1 + n)) :
    |(σ : ℚ) + ∑ l, capTerm (N l) (c l) (t l)| ≤ 1 + n := by
  classical
  obtain ⟨w, hu, hw, hneg, hpos⟩ := exists_rat_weight χ hχ (j := i)
  have := Oriented.finiteDimensional_middle hO (by norm_num : (4 : ℕ) ≠ 0) (k := 2) rfl
  have hzero := sum_weightDefect_eq_zero (Oriented.selfPairing_isSymm hO rfl even_two)
    (Oriented.selfPairing_cohomologyRep hO hg rfl)
    (A := fun p => classesIn (Sum.elim W (Sum.elim (fun q : Σ l, κC l => C q.1 q.2) F) p) 2)
    (fun p g x hx => Oriented.cohomologyRep_mem_classesIn_self
      (by rcases p with p | ⟨l, p⟩ | p
          exacts [hinvW p, hinvC l p, hinvF p]) g hx)
    (fun u huu huw => by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma]
        using hall u huu huw)
    hχ hi hm hu hw hneg hpos
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma] at hzero
  rw [Finset.sum_congr rfl fun p _ => hWdef p w hu hw hneg hpos,
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => hC l p w hu hw hneg hpos]
    at hzero
  simp only [Finset.sum_const, Finset.card_univ, hW, nsmul_eq_mul] at hzero
  set D : κF → ℤ := fun p =>
    weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w (classesIn (F p) 2)
  have hD : |∑ p, D p| ≤ (R : ℤ) * (4 * (1 + n)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (4 * (1 + (n : ℤ))) fun p _ => ?_).trans_eq ?_)
    · show |weightDefect _ _ _ _| ≤ _
      rw [weightDefect, hFfix, mul_zero, add_zero, Int.abs_eq_natAbs]
      exact_mod_cast hFbound p w hu hw hneg hpos
    · rw [Finset.card_univ, hF, nsmul_eq_mul]
  have hl : ∀ l, ((Fintype.card (κC l) : ℤ) : ℚ) *
      ((4 * (pairSum (N l) (c l) (t l) - pairSum (N l) (c l) 0) : ℤ) : ℚ) =
        4 * (R : ℚ) * capTerm (N l) (c l) (t l) := fun l => by
    rcases hN l with h | h
    · simp [capTerm, h, pairSum, Knot.LensDefect.sawtooth]
    · have hN0 : N l ≠ 0 := fun e => by rw [e] at h; simp at h; omega
      rw [capTerm, ← h]
      push_cast
      field_simp
  have hq : |4 * (R : ℚ) * ((σ : ℚ) + ∑ l, capTerm (N l) (c l) (t l))| ≤
      (R : ℚ) * (4 * (1 + n)) := by
    rw [mul_add, Finset.mul_sum, ← Finset.sum_congr rfl fun l _ => hl l]
    have hz := congrArg (Int.cast (R := ℚ)) hzero
    have hD' : |((∑ p, D p : ℤ) : ℚ)| ≤ (R : ℚ) * (4 * (1 + n)) := by exact_mod_cast hD
    rw [← abs_neg] at hD'
    refine le_of_eq_of_le (congrArg abs ?_) hD'
    push_cast at hz ⊢
    linear_combination hz
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 4 * R)] at hq
  refine le_of_mul_le_mul_left (a := 4 * (R : ℚ)) ?_ (by positivity)
  linarith

end Pieces

end CassonGordon

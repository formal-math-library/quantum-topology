/-
The symbol ring and characteristic loci in local coordinates.
-/
import Canon.ClassicalLanglands.DModule.CotangentBundle
import Canon.ClassicalLanglands.DModule.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization

/-!
# The order filtration and symbols in local coordinates

On an affine open with coordinates the order filtration of `D_X(U)` is the order filtration of
its frame, the associated graded ring is the polynomial ring over the functions in the symbols of
the coordinate derivations, and the characteristic locus of a module is given by the annihilator
of the graded module of any good filtration for the frame.

## Main results

* `ClassicalLanglands.mem_orderFiltration_iff`.
* `ClassicalLanglands.symbolHom_bijective`: `Γ(U)[ξ] ≅ gr D_X(U)`.
* `ClassicalLanglands.characteristicLocus_eq_zeroLocus`: characteristic loci through frames.
* `ClassicalLanglands.restrictSymbols_symbolHom`: compatibility with basic open subsets.
-/

universe u

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}

/-- Normal forms of a frame moved along an isomorphism. -/
theorem mapEquiv_nf (F : DifferentialFrame R D n) (e : D ≃+* E) (s : MvPolynomial (Fin n) R) :
    (F.mapEquiv e).nf s = e (F.nf s) := by
  induction s using MvPolynomial.induction_on with
  | C a => rw [nf_C, nf_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [nf_mul_X, nf_mul_X, map_mul, hp]; rfl

end DifferentialFrame

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

section Graded

variable {D : Type u} [Ring D] {F : ℕ → AddSubgroup D} (hF : IsCommutatorFiltration F)

/-- Classes of elements that differ by lower order are equal. -/
theorem gradedClass_eq_of_sub_mem {p : ℕ} {P Q : D} (hP : P ∈ F p) (hQ : Q ∈ F p)
    (h : P - Q ∈ belowDegree F p) : gradedClass hF P hP = gradedClass hF Q hQ := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 fun q => ?_
  change (Polynomial.monomial p P - Polynomial.monomial p Q).coeff q ∈ _
  rw [← map_sub, Polynomial.coeff_monomial]
  split_ifs with hq
  · exact hq ▸ h
  · exact zero_mem _

theorem gradedClass_add {p : ℕ} {P Q : D} (hP : P ∈ F p) (hQ : Q ∈ F p) :
    gradedClass hF P hP + gradedClass hF Q hQ = gradedClass hF (P + Q) (add_mem hP hQ) :=
  (map_add (Ideal.Quotient.mk (reesIdeal hF)) _ _).symm.trans
    (congrArg _ (Subtype.ext (map_add (Polynomial.monomial p) P Q).symm))

theorem gradedClass_zero (p : ℕ) : gradedClass hF (0 : D) (zero_mem (F p)) = 0 :=
  (congrArg _ (Subtype.ext (map_zero (Polynomial.monomial p)))).trans (map_zero _)

theorem coeff_mem_belowDegree_of_sum_gradedClass_eq_zero {s : Finset ℕ} {P : ℕ → D}
    (hP : ∀ a, P a ∈ F a) (h : ∑ a ∈ s, gradedClass hF (P a) (hP a) = 0) {b : ℕ} (hb : b ∈ s) :
    P b ∈ belowDegree F b := by
  classical
  have h' : Ideal.Quotient.mk (reesIdeal hF) (∑ a ∈ s, reesMonomial hF (P a) (hP a)) = 0 := by
    rw [map_sum]
    exact h
  have hmem := Ideal.Quotient.eq_zero_iff_mem.1 h' b
  rw [AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single b (fun a _ ha => by
      change (Polynomial.monomial a (P a)).coeff b = 0
      rw [Polynomial.coeff_monomial, if_neg ha]) (fun hn => absurd hb hn)] at hmem
  change (Polynomial.monomial b (P b)).coeff b ∈ _ at hmem
  rwa [Polynomial.coeff_monomial, if_pos rfl] at hmem

theorem exists_sum_gradedClass_eq (y : GradedQuotient hF) :
    ∃ (s : Finset ℕ) (P : ℕ → D) (hP : ∀ a, P a ∈ F a),
      ∑ a ∈ s, gradedClass hF (P a) (hP a) = y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨f.1.support, fun a => f.1.coeff a, fun a => f.2 a,
    (map_sum (Ideal.Quotient.mk (reesIdeal hF)) _ _).symm.trans (congrArg _ (Subtype.ext ?_))⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  exact f.1.sum_monomial_eq

end Graded

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The value on `U` of a normal form is the operator of the polynomial. -/
theorem evalOperators_nf (s : MvPolynomial (Fin n) Γ(X.left, U)) :
    (evalOperators X hU.isCompact ((differentialFrameOn X hU c).nf s)).1 = c.operator s := by
  rw [differentialFrameOn, DifferentialFrame.mapEquiv_nf]
  exact (congrArg Subtype.val ((AlgEquiv.ofBijective _
    (evalOperators_bijective X hU c)).apply_symm_apply (c.differentialFrame.nf s))).trans
      (c.coe_normalFormHom s)

/-- The order filtration of `D_X(U)` is that of the frame. -/
theorem mem_orderFiltration_iff {p : ℕ} {P : differentialOperatorsOn X U} :
    P ∈ orderFiltration X U p ↔ P ∈ (differentialFrameOn X hU c).orderLT (p + 1) := by
  classical
  constructor
  · intro hP
    obtain ⟨s, hs, hsP⟩ := c.isDifferentialOperatorLE_iff.1 (hP ⟨U, le_rfl⟩)
    have hPs : P = (differentialFrameOn X hU c).nf s :=
      evalOperators_injective X hU (Subtype.ext ((evalOperators_nf hU c s).trans hsP).symm)
    rw [hPs]
    exact (differentialFrameOn X hU c).nf_mem_orderLT (DifferentialFrame.mem_polyLT.2 fun α hα =>
      Nat.lt_succ_of_le ((le_totalDegree (mem_support_iff.2 hα)).trans hs))
  · rintro ⟨s, hs, rfl⟩
    refine isDifferentialOperatorLE_of_basis X ((differentialFrameOn X hU c).nf s).2.1
      (fun T => ∃ g : Γ(X.left, U), T = X.left.basicOpen g) (fun V hV x hx => ?_) ?_
    · obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hV hx)
      exact ⟨_, hgV, hxg, g, rfl⟩
    rintro ⟨V, hV⟩ ⟨g, rfl⟩
    have hdeg :
        (MvPolynomial.map (restrictSections X (X.left.basicOpen_le g)).toRingHom s).totalDegree ≤ p := by
      refine Finset.sup_le fun α hα => ?_
      exact Nat.lt_succ_iff.1 (DifferentialFrame.mem_polyLT.1 hs α
        (mem_support_iff.1 (support_map_subset _ s hα)))
    have h := (basicOpenCoordinates X hU g c).isDifferentialOperatorLE_operator hdeg
    rw [← evalOperators_nf (hU.basicOpen g) (basicOpenCoordinates X hU g c),
      ← restrictOperators_nf X hU g c s] at h
    exact h

/-- The part below degree `p` is the part of order `< p`. -/
theorem belowDegree_orderFiltration {p : ℕ} {P : differentialOperatorsOn X U} :
    P ∈ belowDegree (orderFiltration X U) p ↔ P ∈ (differentialFrameOn X hU c).orderLT p := by
  cases p with
  | zero => rw [DifferentialFrame.orderLT_zero]; rfl
  | succ p => exact mem_orderFiltration_iff hU c

/-- The lifts of the coordinate derivations have order at most one. -/
theorem op_mem_orderFiltration (i : Fin n) :
    (differentialFrameOn X hU c).op i ∈ orderFiltration X U 1 :=
  (mem_orderFiltration_iff hU c).2 ((differentialFrameOn X hU c).op_mem_orderLT i)

/-- The map `Γ(U)[ξ] → gr D_X(U)` sending `ξᵢ` to the symbol of the `i`-th derivation. -/
def symbolHom : MvPolynomial (Fin n) Γ(X.left, U) →+* SymbolRing X U :=
  eval₂Hom (functionSymbol X U) fun i => principalSymbol _ (op_mem_orderFiltration hU c i)

omit [CharZero k] in
theorem principalSymbol_congr {p q : ℕ} (hpq : p = q) {P Q : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) (hQ : Q ∈ orderFiltration X U q) (h : P = Q) :
    principalSymbol P hP = principalSymbol Q hQ := by
  subst hpq h
  rfl

theorem nf_mem_orderFiltration {a : ℕ} {s : MvPolynomial (Fin n) Γ(X.left, U)}
    (hs : s.IsHomogeneous a) :
    (differentialFrameOn X hU c).nf s ∈ orderFiltration X U a :=
  (mem_orderFiltration_iff hU c).2 ((differentialFrameOn X hU c).nf_mem_orderLT
    (DifferentialFrame.isHomogeneous_mem_polyLT hs))

theorem symbolHom_monomial (α : Fin n →₀ ℕ) (a : Γ(X.left, U)) :
    symbolHom hU c (monomial α a) = principalSymbol _
      (nf_mem_orderFiltration hU c (isHomogeneous_monomial a (rfl : α.degree = α.degree))) := by
  obtain ⟨d, hd⟩ : ∃ d, α.degree = d := ⟨_, rfl⟩
  induction d generalizing α with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff α).1 hd
    have h0 : (differentialFrameOn X hU c).nf (monomial 0 a) = mulOn X U a := by
      rw [show monomial (0 : Fin n →₀ ℕ) a = C a from rfl, DifferentialFrame.nf_C,
        coe_differentialFrameOn_coeff]
    rw [principalSymbol_congr hd _
      (show mulOn X U a ∈ orderFiltration X U 0 from fun _ => IsDifferentialOperatorLE.lsmul _) h0,
      show monomial (0 : Fin n →₀ ℕ) a = C a from rfl, symbolHom, eval₂Hom_C]
    exact congrArg (Ideal.Quotient.mk _)
      (Subtype.ext (Polynomial.monomial_zero_left (a := mulOn X U a)).symm)
  | succ d ih =>
    obtain ⟨β, i, rfl⟩ := DifferentialFrame.exists_eq_add_single
      (show α ≠ 0 by rintro rfl; simp at hd)
    have hβ : β.degree = d := by
      rw [map_add, Finsupp.degree_single] at hd
      omega
    have hmul : monomial (β + Finsupp.single i 1) a = monomial β a * MvPolynomial.X i := by
      rw [show (MvPolynomial.X i : MvPolynomial _ Γ(X.left, U)) = monomial (Finsupp.single i 1) 1
        from rfl, monomial_mul, mul_one]
    conv_lhs => rw [hmul, map_mul, ih β hβ]
    rw [show symbolHom hU c (MvPolynomial.X i) =
        principalSymbol _ (op_mem_orderFiltration hU c i) from eval₂Hom_X' _ _ _,
      principalSymbol_mul]
    exact principalSymbol_congr (by simp) _ _
      (by rw [hmul, DifferentialFrame.nf_mul_X])

/-- A homogeneous symbol goes to the class of its normal form. -/
theorem symbolHom_isHomogeneous {a : ℕ} {s : MvPolynomial (Fin n) Γ(X.left, U)}
    (hs : s.IsHomogeneous a) :
    symbolHom hU c s = principalSymbol _ (nf_mem_orderFiltration hU c hs) := by
  have h : ∀ t ∈ homogeneousSubmodule (Fin n) Γ(X.left, U) a,
      ∃ ht, symbolHom hU c t = principalSymbol ((differentialFrameOn X hU c).nf t) (p := a) ht := by
    intro t ht
    rw [t.as_sum]
    refine Finset.sum_induction _ (fun t => ∃ ht, symbolHom hU c t =
      principalSymbol ((differentialFrameOn X hU c).nf t) (p := a) ht) ?_ ?_ ?_
    · rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
      refine ⟨by rw [map_add]; exact add_mem hx hy, ((symbolHom hU c).map_add x y).trans
        ((congrArg₂ (· + ·) ex ey).trans ((gradedClass_add _ hx hy).trans
          (principalSymbol_congr rfl _ _ ((differentialFrameOn X hU c).nf.map_add x y).symm)))⟩
    · refine ⟨by rw [map_zero]; exact zero_mem _, ?_⟩
      exact (symbolHom hU c).map_zero.trans ((gradedClass_zero _ a).symm.trans
        (principalSymbol_congr rfl _ _ (differentialFrameOn X hU c).nf.map_zero.symm))
    · intro α hα
      have hd : α.degree = a := by
        by_contra hne
        exact mem_support_iff.1 hα (((mem_homogeneousSubmodule _ _).1 ht).coeff_eq_zero hne)
      refine ⟨nf_mem_orderFiltration hU c (isHomogeneous_monomial _ hd), ?_⟩
      rw [symbolHom_monomial]
      exact principalSymbol_congr hd _ _ rfl
  obtain ⟨_, e⟩ := h s hs
  exact e

/-- The symbol of an operator of order at most `p` in the two descriptions. -/
theorem principalSymbol_eq_symbolHom {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) :
    principalSymbol P hP = symbolHom hU c ((differentialFrameOn X hU c).symbol p P) := by
  rw [symbolHom_isHomogeneous hU c ((differentialFrameOn X hU c).symbol_isHomogeneous p P)]
  exact gradedClass_eq_of_sub_mem _ hP _ ((belowDegree_orderFiltration hU c).2
    ((differentialFrameOn X hU c).sub_nf_symbol_mem ((mem_orderFiltration_iff hU c).1 hP)))

/-- In coordinates `gr D_X(U) ≅ Γ(U)[ξ]`. -/
theorem symbolHom_bijective : Function.Bijective (symbolHom hU c) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun y => ?_⟩
  · rw [← sum_homogeneousComponent s, map_sum, Finset.sum_congr rfl fun a _ =>
      symbolHom_isHomogeneous hU c (homogeneousComponent_isHomogeneous a s)] at hs
    rw [← sum_homogeneousComponent s]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [← (differentialFrameOn X hU c).symbol_nf (homogeneousComponent_isHomogeneous a s)]
    exact (differentialFrameOn X hU c).symbol_eq_zero ((belowDegree_orderFiltration hU c).1
      (coeff_mem_belowDegree_of_sum_gradedClass_eq_zero _ _ hs ha))
  · obtain ⟨t, P, hP, rfl⟩ := exists_sum_gradedClass_eq _ y
    refine ⟨∑ q ∈ t, (differentialFrameOn X hU c).symbol q (P q), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => (principalSymbol_eq_symbolHom hU c (hP q)).symm

variable {N : Type u} [AddCommGroup N] [Module (differentialOperatorsOn X U) N]

/-- The levels of a good filtration for the frame form a good filtration. -/
theorem isGoodFiltration_level {G : (differentialFrameOn X hU c).Filtration N} (hG : G.IsGood) :
    IsGoodFiltration (X := X) (U := U) fun q => G.level (q + 1) := by
  classical
  refine ⟨G.exhaustive_succ, ?_⟩
  obtain ⟨T, hT⟩ := hG.exists_generators
  refine ⟨T.toList.length, fun i => ((T.toList.get i).2 : N), fun i => (T.toList.get i).1,
    fun q => (hT q).trans (congrArg AddSubgroup.closure (Set.ext fun x => ⟨?_, ?_⟩))⟩
  · rintro ⟨t, ht, htq, P, hP, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 ht)
    exact ⟨i, htq, P, (mem_orderFiltration_iff hU c).2 hP, rfl⟩
  · rintro ⟨i, hi, P, hP, rfl⟩
    exact ⟨_, Finset.mem_toList.1 (List.get_mem _ i), hi, P, (mem_orderFiltration_iff hU c).1 hP,
      rfl⟩

/-- The symbol annihilator of the levels is the image of the annihilator of the graded module. -/
theorem symbolAnnihilator_level (G : (differentialFrameOn X hU c).Filtration N) :
    symbolAnnihilator (X := X) (U := U) (fun q => G.level (q + 1)) =
      (Module.annihilator (MvPolynomial (Fin n) Γ(X.left, U)) G.Gr).map (symbolHom hU c) := by
  have hlev : ∀ p q : ℕ, extendByZero (fun q => G.level (q + 1)) ((p : ℤ) + q - 1) =
      G.level (p + q) := by
    intro p q
    rcases e : p + q with _ | r
    · rw [extendByZero_of_neg _ (by omega), G.level_zero]
    · rw [show (p : ℤ) + q - 1 = (r : ℕ) by omega, extendByZero_natCast]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 fun s hs => ?_)
  · rintro t ⟨p, P, hP, hlow, rfl⟩
    rw [principalSymbol_eq_symbolHom hU c hP]
    refine Ideal.mem_map_of_mem _ (Module.mem_annihilator.2 fun y => ?_)
    induction y using G.gr_induction with
    | zero => rw [smul_zero]
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
    | cls j x =>
      rw [G.symbol_smul_cls ((mem_orderFiltration_iff hU c).1 hP), G.cls_eq_zero_iff]
      exact hlev p j ▸ hlow j x x.2
  · rw [Ideal.mem_comap, ← sum_homogeneousComponent s, map_sum]
    refine sum_mem fun a _ => Ideal.subset_span ⟨a, _, _, fun q x hx => ?_,
      symbolHom_isHomogeneous hU c (homogeneousComponent_isHomogeneous a s)⟩
    rw [hlev]
    exact (G.mem_annihilator_iff (homogeneousComponent_isHomogeneous a s)).1
      (G.homogeneousComponent_mem_annihilator hs a) q x hx

/-- The characteristic locus is cut out by the annihilator of the graded module of any good
filtration for the frame. -/
theorem characteristicLocus_eq_zeroLocus {G : (differentialFrameOn X hU c).Filtration N}
    (hG : G.IsGood) :
    characteristicLocus X U N =
      PrimeSpectrum.comap (symbolHom hU c) ⁻¹' PrimeSpectrum.zeroLocus
        (Module.annihilator (MvPolynomial (Fin n) Γ(X.left, U)) G.Gr :
          Set (MvPolynomial (Fin n) Γ(X.left, U))) := by
  rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span, ← Ideal.map,
    ← symbolAnnihilator_level]
  ext 𝔭
  refine ⟨fun ⟨F, hF, hle⟩ => ?_, fun h => ⟨_, isGoodFiltration_level hU c hG, ?_⟩⟩
  · rw [← zeroLocus_symbolAnnihilator_eq hF (isGoodFiltration_level hU c hG)]
    exact hle
  · exact h

/-- The symbols restrict coefficientwise to basic open subsets. -/
theorem restrictSymbols_symbolHom (g : Γ(X.left, U)) :
    (restrictSymbols X (X.left.basicOpen_le g)).comp (symbolHom hU c) =
      (symbolHom (hU.basicOpen g) (basicOpenCoordinates X hU g c)).comp
        (MvPolynomial.map (restrictSections X (X.left.basicOpen_le g)).toRingHom) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
  · simp only [RingHom.comp_apply, map_C, symbolHom, eval₂Hom_C]
    exact (RingHom.congr_fun (functionSymbol_restrict X (X.left.basicOpen_le g)) a).symm
  · simp only [RingHom.comp_apply, map_X, symbolHom, eval₂Hom_X', restrictSymbols_principalSymbol]
    exact principalSymbol_congr rfl _ _ (restrictOperators_op X hU g c i)

end ClassicalLanglands

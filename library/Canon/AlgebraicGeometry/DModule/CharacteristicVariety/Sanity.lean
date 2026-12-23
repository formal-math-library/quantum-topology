import Canon.AlgebraicGeometry.DModule.CharacteristicVariety
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

noncomputable section

open MvPolynomial CategoryTheory

namespace DModule.Sanity

variable (k : Type) [Field k] [CharZero k]

/-- The fibre coordinate `ξ` of `T*𝔸¹`. -/
abbrev fibreCoord : CotangentCoordRing k 1 := X (Sum.inr 0)

/-- The zero section `{ξ = 0}` of `T*𝔸¹`. -/
abbrev zeroSection : Set (PrimeSpectrum (CotangentCoordRing k 1)) :=
  PrimeSpectrum.zeroLocus {fibreCoord k}

omit [CharZero k] in
variable {k} in
/-- Multiplication operators have order `< j + 1` for every `j`. -/
lemma mulLeft_mem_orderLT {n : ℕ} (g : MvPolynomial (Fin n) k) (j : ℕ) :
    LinearMap.mulLeft k g ∈
      Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin n) k)) (j + 1) := by
  rw [Algebra.mem_diffOpOrderLT_succ]
  intro b
  convert zero_mem (Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin n) k)) j)
  refine LinearMap.ext fun x => ?_
  simp [Algebra.diffOpCommutator, mul_left_comm]

/-- The multiplication operator by `g` as a differential operator. -/
def mulOp (g : MvPolynomial (Fin 1) k) : Algebra.diffOp k (MvPolynomial (Fin 1) k) :=
  ⟨LinearMap.mulLeft k g, by
    show _ ∈ Algebra.diffOpAlong _
    exact Submodule.mem_iSup_of_mem 1 (mulLeft_mem_orderLT g 0)⟩

omit [CharZero k] in
variable {k} in
/-- `[∂, b] = ∂b`. -/
lemma commutator_pderiv (b : MvPolynomial (Fin 1) k) :
    Algebra.diffOpCommutator (AlgHom.id k (MvPolynomial (Fin 1) k))
      ((pderiv 0 : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) :
        Module.End k (MvPolynomial (Fin 1) k)) b = LinearMap.mulLeft k (pderiv 0 b) := by
  refine LinearMap.ext fun x => ?_
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, Derivation.coeFn_coe, Derivation.leibniz,
    smul_eq_mul]
  ring

omit [CharZero k] in
variable {k} in
/-- `∂ = d/dx` has order `< 2`. -/
lemma pderiv_mem_orderLT :
    ((pderiv 0 : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) :
      Module.End k (MvPolynomial (Fin 1) k)) ∈
        Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin 1) k)) (1 + 1) :=
  (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [commutator_pderiv]
    exact mulLeft_mem_orderLT _ 0

/-- `∂ = d/dx` as a differential operator of order `≤ 1`. -/
def derivOp : Algebra.diffOp k (MvPolynomial (Fin 1) k) :=
  ⟨((pderiv 0 : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) :
      Module.End k (MvPolynomial (Fin 1) k)), by
    show _ ∈ Algebra.diffOpAlong _
    exact Submodule.mem_iSup_of_mem 2 pderiv_mem_orderLT⟩

/-- The filtration `F^j = A` of `O_X = A`. -/
def topFiltration :
    Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k) where
  piece _ := ⊤
  smul_mem _ _ _ _ := AddSubgroup.mem_top _
  exhaustive _ := ⟨0, AddSubgroup.mem_top _⟩

/-- The filtration `F^j = 0` of the zero module. -/
def botFiltration : Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) PUnit.{1} where
  piece _ := ⊥
  smul_mem _ _ m _ := by rw [Subsingleton.elim m 0, smul_zero]; exact zero_mem _
  exhaustive m := ⟨0, by rw [Subsingleton.elim m 0]; exact zero_mem _⟩

variable {k} in
/-- On `𝔸¹`, `σ_i(P) = (ad_x^i P)(1)/i! · ξ^i`. -/
lemma symbol_one (i : ℕ) (P : Module.End k (MvPolynomial (Fin 1) k)) :
    symbol k 1 i P = C ((i.factorial : k))⁻¹ * rename Sum.inl ((adCoord k 1 0 ^ i) P 1) *
      X (Sum.inr 0) ^ i := by
  simp [symbol, Finset.Nat.antidiagonalTuple_one, List.ofFn_succ]

/-- `σ_1(∂) = ξ`. -/
lemma symbol_derivOp : symbol k 1 1 (derivOp k) = fibreCoord k := by
  rw [symbol_one]
  simp [derivOp, adCoord]

/-- The characteristic ideal of `(O_X, F^j = A)` is `(ξ)`. -/
lemma charIdeal_topFiltration : charIdeal (topFiltration k) = Ideal.span {fibreCoord k} := by
  apply le_antisymm
  · rw [charIdeal, Ideal.span_le]
    rintro s ⟨i, P, hP, hann, rfl⟩
    rw [SetLike.mem_coe, symbol_one]
    rcases i with _ | i
    · have h1 := hann 0 1 (AddSubgroup.mem_top _)
      have h2 : (P : Module.End k (MvPolynomial (Fin 1) k)) 1 = 0 := by
        simpa [Algebra.DModuleFiltration.pieceBelow, Subalgebra.smul_def] using h1
      simp [h2]
    · exact Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton _)) _ (Nat.succ_pos i))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨1, derivOp k, pderiv_mem_orderLT,
      fun j m _ => by rw [Nat.add_comm]; exact AddSubgroup.mem_top _,
      (symbol_derivOp k).symm⟩

/-- Test (Kashiwara, Example 5.1): `Ch(O_X)` for the good filtration `F^j = O_X` on `𝔸¹` is
the zero section `{ξ = 0}` of `T*𝔸¹`. -/
theorem characteristicVariety_topFiltration :
    characteristicVariety (topFiltration k) = zeroSection k := by
  rw [characteristicVariety, charIdeal_topFiltration, PrimeSpectrum.zeroLocus_span]

omit [CharZero k] in
/-- The filtration `F^j = O_X` of `O_X` on `𝔸¹` is good (generated by `1` in degree `0`). -/
theorem isGood_topFiltration : IsGood (topFiltration k) := by
  refine ⟨{(1, 0)}, fun j => le_antisymm (fun g _ => AddSubgroup.subset_closure ?_) le_top⟩
  refine ⟨1, 0, Finset.mem_singleton_self _, Nat.zero_le _, mulOp k g, ?_, ?_⟩
  · rw [Nat.sub_zero]
    exact mulLeft_mem_orderLT g j
  · rw [Subalgebra.smul_def, Module.End.smul_def]
    simp [mulOp]

/-- The singular support of `O_X` on `𝔸¹` lies in the zero section. -/
theorem singularSupport_affineLine_subset :
    singularSupport k 1 (MvPolynomial (Fin 1) k) ⊆ zeroSection k :=
  (Set.iInter₂_subset (topFiltration k) (isGood_topFiltration k)).trans
    (characteristicVariety_topFiltration k).subset

omit [CharZero k] in
variable {k} in
/-- An operator of order `≤ 0` on `k[x]` is multiplication by `P 1`. -/
lemma apply_eq_mul_of_order_zero (P : Module.End k (MvPolynomial (Fin 1) k))
    (hP : P ∈ Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin 1) k)) (0 + 1))
    (m : MvPolynomial (Fin 1) k) : P m = m * P 1 := by
  have h := congrArg (fun Q => Q 1) ((Submodule.mem_bot _).1
    ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP m))
  simpa [Algebra.diffOpCommutator, sub_eq_zero] using h

variable {k} in
/-- For EVERY filtration `θ` of `O_X` on `𝔸¹`, `charIdeal θ ≤ (ξ)`: a symbol of degree
`≥ 1` carries `ξ^i`, and an order-`0` symbol `f = P 1` with `f F^j ⊆ F^{j-1}` is nilpotent on
`1 ∈ F^j`, hence `0` in the domain `k[x]`. -/
lemma charIdeal_le_span_fibreCoord
    (θ : Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) :
    charIdeal θ ≤ Ideal.span {fibreCoord k} := by
  rw [charIdeal, Ideal.span_le]
  rintro s ⟨i, P, hP, hann, rfl⟩
  rw [SetLike.mem_coe, symbol_one]
  rcases i with _ | i
  · obtain ⟨f, hfP⟩ : ∃ f, (P : Module.End k (MvPolynomial (Fin 1) k)) 1 = f := ⟨_, rfl⟩
    have hf : ∀ j, ∀ m ∈ θ.piece j, f * m ∈ θ.pieceBelow j := fun j m hm => by
      have h := hann j m hm
      rwa [Subalgebra.smul_def, Module.End.smul_def, apply_eq_mul_of_order_zero _ hP,
        mul_comm, hfP, Nat.zero_add] at h
    have hpow : ∀ t, ∀ m ∈ θ.piece t, f ^ (t + 1) * m = 0 := by
      intro t
      induction t with
      | zero =>
        intro m hm
        simpa [Algebra.DModuleFiltration.pieceBelow] using hf 0 m hm
      | succ t ih =>
        intro m hm
        rw [pow_succ, mul_assoc]
        exact ih _ (hf (t + 1) m hm)
    obtain ⟨J, hJ⟩ := θ.exhaustive 1
    have h0 : f = 0 := pow_eq_zero_iff (Nat.succ_ne_zero J) |>.1 (by simpa using hpow J 1 hJ)
    simp [hfP, h0]
  · exact Ideal.mul_mem_left _ _
      (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton _)) _ (Nat.succ_pos i))

/-- Test (Kashiwara, Example 5.1): the singular support of `O_X` on `𝔸¹` is the zero section
`{ξ = 0}` of `T*𝔸¹` (`⊇` holds for every filtration, so no independence theorem is needed). -/
theorem singularSupport_affineLine :
    singularSupport k 1 (MvPolynomial (Fin 1) k) = zeroSection k := by
  refine (singularSupport_affineLine_subset k).antisymm ?_
  refine Set.subset_iInter₂ fun θ _ => ?_
  rw [zeroSection, ← PrimeSpectrum.zeroLocus_span]
  exact PrimeSpectrum.zeroLocus_anti_mono_ideal (charIdeal_le_span_fibreCoord θ)

variable {k} in
/-- Degenerate: the characteristic ideal of any filtration of the zero module is the unit
ideal (the symbol `σ_0(1) = 1` annihilates `gr 0`). -/
theorem charIdeal_punit (θ : Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) PUnit.{1}) :
    charIdeal θ = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨0, 1, ?_, fun j m _ => ?_, ?_⟩
  · refine (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp [Algebra.diffOpCommutator]
  · rw [Subsingleton.elim ((1 : Algebra.diffOp k (MvPolynomial (Fin 1) k)) • m) 0]
    exact zero_mem _
  · rw [symbol_one]
    simp

variable {k} in
/-- Degenerate: the zero module has empty characteristic variety for every filtration. -/
theorem characteristicVariety_punit
    (θ : Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) PUnit.{1}) :
    characteristicVariety θ = ∅ :=
  PrimeSpectrum.zeroLocus_empty_iff_eq_top.2 (charIdeal_punit θ)

/-- Degenerate: the zero module has empty singular support. -/
theorem singularSupport_punit : singularSupport k 1 PUnit.{1} = ∅ := by
  refine Set.subset_empty_iff.1 ((Set.iInter₂_subset (botFiltration k) ?_).trans
    (characteristicVariety_punit _).subset)
  exact ⟨∅, fun j => AddSubgroup.ext fun m => by
    rw [Subsingleton.elim m 0]
    exact iff_of_true (zero_mem _) (zero_mem _)⟩

/-- `O_X` on `𝔸¹` lies in `D_Λ^coh(X)` for `Λ` the zero section. -/
theorem affineLine_mem_coherentWithSingularSupport :
    coherentWithSingularSupport k 1 (zeroSection k)
      (ModuleCat.of (Algebra.diffOp k (MvPolynomial (Fin 1) k)) (MvPolynomial (Fin 1) k)) := by
  refine ⟨⟨⟨{1}, eq_top_iff.2 fun g _ => ?_⟩⟩, singularSupport_affineLine_subset k⟩
  rw [Finset.coe_singleton]
  refine Submodule.mem_span_singleton.2 ⟨mulOp k g, ?_⟩
  rw [Subalgebra.smul_def, Module.End.smul_def]
  simp [mulOp]

/-- Degenerate: the zero module lies in `D_∅^coh(X)`. -/
theorem punit_mem_coherentWithSingularSupport :
    coherentWithSingularSupport k 1 ∅
      (ModuleCat.of (Algebra.diffOp k (MvPolynomial (Fin 1) k)) PUnit.{1}) :=
  ⟨⟨⟨∅, eq_top_iff.2 fun m _ => by rw [Subsingleton.elim m 0]; exact zero_mem _⟩⟩,
    (singularSupport_punit k).subset⟩

/-- Exclusion: `O_X` on `𝔸¹` is not in `D_∅^coh(X)`, because its singular support is not
empty. The proof uses the zero section. -/
theorem affineLine_not_mem_coherentWithSingularSupport_empty :
    ¬ coherentWithSingularSupport k 1 ∅
      (ModuleCat.of (Algebra.diffOp k (MvPolynomial (Fin 1) k)) (MvPolynomial (Fin 1) k)) := by
  rintro ⟨-, h⟩
  have hξ : ¬ IsUnit (fibreCoord k) := fun hu => by
    simpa using hu.map (eval (0 : Fin 1 ⊕ Fin 1 → k))
  have hne : zeroSection k ≠ ∅ := by
    rw [zeroSection, ← PrimeSpectrum.zeroLocus_span, Ne,
      PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.span_singleton_eq_top]
    exact hξ
  exact hne (Set.subset_empty_iff.1 ((singularSupport_affineLine k).symm.subset.trans h))

/-- `O_X` on `𝔸¹` lies in `D_Λ(X)` for `Λ` the zero section. -/
theorem affineLine_mem_withSingularSupport :
    withSingularSupport k 1 (zeroSection k)
      (ModuleCat.of (Algebra.diffOp k (MvPolynomial (Fin 1) k)) (MvPolynomial (Fin 1) k)) :=
  ObjectProperty.le_ind _ _ (affineLine_mem_coherentWithSingularSupport k)

/-- Degenerate: the defect of the zero module is `⊥` (its singular support is empty). -/
theorem defect_punit : defect k 1 PUnit.{1} = ⊥ := by
  rw [defect, singularSupport_punit]
  have h : topologicalKrullDim (∅ : Set (PrimeSpectrum (CotangentCoordRing k 1))) = ⊥ := by
    rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
    exact ⟨fun s => by
      obtain ⟨x, _⟩ := s.isIrreducible.nonempty
      exact isEmptyElim x⟩
  rw [h]
  rfl

variable {k} in
/-- `def(F) ≤ dim X` for every `D_X`-module on `𝔸ⁿ` (`dim SS(F) ≤ dim T*X = 2n`). -/
theorem defect_le (n : ℕ) (F : Type) [AddCommGroup F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin n) k)) F] :
    defect k n F ≤ (((n : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) := by
  have hdim : topologicalKrullDim (singularSupport k n F) ≤
      (((2 * n : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    refine (topologicalKrullDim_subspace_le _ _).trans ?_
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin]
    simp [two_mul]
  unfold defect
  generalize topologicalKrullDim (singularSupport k n F) = d at hdim ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd (WithBot.coe_le_coe.1 hdim) (not_le.2 (ENat.natCast_lt_top _))
    | coe m =>
      have hm : m ≤ 2 * n := by exact_mod_cast hdim
      show ((((m : ℤ) - n : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) ≤ _
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))

variable {k} in
/-- Degenerate: every multiplicity `m_d` of the zero module vanishes. -/
theorem multiplicity_punit (θ : Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) PUnit.{1})
    (M : SymbolModule θ) (d : ℕ) : multiplicity M d = 0 := by
  simp [multiplicity, charIdeal_punit, Ideal.minimalPrimes_top]

variable {k} in
/-- The multiplicity of `gr F` vanishes at every point off the characteristic variety. -/
theorem multiplicityAt_eq_zero_of_not_mem {n : ℕ} {F : Type} [AddCommGroup F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin n) k)) F]
    {θ : Algebra.DModuleFiltration k (MvPolynomial (Fin n) k) F} (M : SymbolModule θ)
    {p : PrimeSpectrum (CotangentCoordRing k n)} (hp : p ∉ characteristicVariety θ) :
    multiplicityAt M p = 0 := by
  have hker : charIdeal θ ≤ RingHom.ker M.act := by
    rw [charIdeal, Ideal.span_le]
    rintro s ⟨i, P, hP, hann, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    refine DirectSum.addHom_ext fun j m => ?_
    refine (M.act_symbol i P hP j m).trans ?_
    induction m using QuotientAddGroup.induction_on with
    | H m =>
      have h0 : θ.symbolAction P hP j (m : θ.gradedPiece j) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2
          (AddSubgroup.mem_addSubgroupOf.2 (hann j m m.2))
      rw [h0, map_zero]
      rfl
  obtain ⟨s, hs, hsp⟩ : ∃ s ∈ charIdeal θ, s ∉ p.asIdeal := by
    by_contra h
    exact hp ((PrimeSpectrum.mem_zeroLocus _ _).2 fun s hs =>
      Classical.byContradiction fun hn => h ⟨s, hs, hn⟩)
  have hact : M.act s = 0 := RingHom.mem_ker.1 (hker hs)
  let _ : Module (CotangentCoordRing k n) θ.associatedGraded := Module.compHom _ M.act
  have h0 : ∀ x : LocalizedModule p.asIdeal.primeCompl θ.associatedGraded, x = 0 := fun x => by
    induction x using LocalizedModule.induction_on with
    | h m t =>
      rw [← LocalizedModule.zero_mk t, LocalizedModule.mk_eq]
      refine ⟨⟨s, hsp⟩, ?_⟩
      rw [smul_zero, smul_zero, Submonoid.smul_def]
      show M.act s (t • m) = 0
      rw [hact]
      rfl
  have : Subsingleton (LocalizedModule p.asIdeal.primeCompl θ.associatedGraded) :=
    ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  show Module.length (Localization.AtPrime p.asIdeal)
    (LocalizedModule p.asIdeal.primeCompl θ.associatedGraded) = 0
  exact Module.length_eq_zero

omit [CharZero k] in
variable {k} in
/-- Gr β and γ: `(Gr β)(P)(p) = P(γ(p))` for every `P ∈ k[x, ξ]` and `p ∈ k²ⁿ`. -/
theorem eval_symbolAutomorphism (n : ℕ) (F G : Fin n → MvPolynomial (Fin n) k)
    (p : Fin n ⊕ Fin n → k) (P : CotangentCoordRing k n) :
    eval p (symbolAutomorphism k n F G P) = eval (cotangentLift k n F G p) P := by
  have hae : ∀ (q : CotangentCoordRing k n) (f : Fin n ⊕ Fin n → k), aeval f q = eval f q :=
    fun _ _ => rfl
  have hG : ∀ q : MvPolynomial (Fin n) k, eval (p ∘ Sum.inl) (aeval G q) =
      eval (fun l => eval (p ∘ Sum.inl) (G l)) q := fun q =>
    congrArg (fun φ : MvPolynomial (Fin n) k →ₐ[k] k => φ q) (comp_aeval G (aeval (p ∘ Sum.inl)))
  have key : (aeval p).comp (symbolAutomorphism k n F G) = aeval (cotangentLift k n F G p) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    rcases s with i | i
    · simp [symbolAutomorphism, cotangentLift, hae, eval_rename]
    · simp [symbolAutomorphism, cotangentLift, hae, eval_rename, hG]
  exact congrArg (fun φ : CotangentCoordRing k n →ₐ[k] k => φ P) key

omit [CharZero k] in
/-- For `F(x) = 2x`, `G(x) = x/2` on `𝔸¹`, `Gr β(ξ) = 2ξ` (`ξ ↦ (F' ∘ G) ξ`). -/
theorem symbolAutomorphism_scaling_fibre :
    symbolAutomorphism k 1 (fun _ => C 2 * X 0) (fun _ => C 2⁻¹ * X 0) (X (Sum.inr 0)) =
      C 2 * X (Sum.inr 0) := by
  simp [symbolAutomorphism]

omit [CharZero k] in
/-- For `F(x) = 2x`, `G(x) = x/2` on `𝔸¹`, `Gr β(x) = x/2` (`x ↦ G(x)`). -/
theorem symbolAutomorphism_scaling_base :
    symbolAutomorphism k 1 (fun _ => C 2 * X 0) (fun _ => C 2⁻¹ * X 0) (X (Sum.inl 0)) =
      C 2⁻¹ * X (Sum.inl 0) := by
  simp [symbolAutomorphism]

omit [CharZero k] in
/-- Degenerate: for the identity `F = G = (x_1, …, x_n)` of `𝔸ⁿ`, `Gr β` is the identity. -/
theorem symbolAutomorphism_id (n : ℕ) :
    symbolAutomorphism k n X X = AlgHom.id k (CotangentCoordRing k n) := by
  refine MvPolynomial.algHom_ext fun s => ?_
  rcases s with i | i
  · simp [symbolAutomorphism]
  · simp [symbolAutomorphism, pderiv_X, Pi.single_apply]

end DModule.Sanity

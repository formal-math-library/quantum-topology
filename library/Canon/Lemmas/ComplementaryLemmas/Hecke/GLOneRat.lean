import Canon.Lemmas.ComplementaryLemmas.Hecke.GLOne
import Canon.Lemmas.ComplementaryLemmas.Hecke.Level
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Hecke operators for `GL_1` over the rational numbers

For `F = ℚ`, `n = 1` and an open level `K` the space `X_K` is discrete.  At the level `K(5)` the
Hecke operator of the idele `2` at the place `5`, and `1` elsewhere, is no scalar on `H^0(X_K; R)`.
-/

open AlgebraicTopology NumberField IsDedekindDomain HeightOneSpectrum

noncomputable section

namespace ComplementaryLemmas.LocallySymmetricSpace

section Discrete

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F))}
  {K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}

/-- If `ℝ_{>0}K_∞` and `K` are open, then `X_K` is discrete. -/
theorem discreteTopology_of_isOpen
    (hinf : IsOpen (glArchimedeanLevel F n Kinf : Set (GL (Fin n) (InfiniteAdeleRing F))))
    (hK : IsOpen (K : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))) :
    DiscreteTopology (NumberField.LocallySymmetricSpace Kinf K) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  refine isOpen_coinduced.2 ?_
  have h : IsOpen (DoubleCoset.doubleCoset x (SetLike.coe (glDiagonal F n).range)
      (SetLike.coe ((glArchimedeanLevel F n Kinf).prod K))) := (hinf.prod hK).mul_left
  convert h using 1
  ext y
  exact (Quotient.eq.trans (Setoid.comm' _)).trans (DoubleCoset.rel_iff.trans
    DoubleCoset.mem_doubleCoset.symm)

end Discrete

/-- For `F = ℚ` and `n = 1` the group `ℝ_{>0}K_∞` is open. -/
theorem isOpen_glArchimedeanLevel_rat (Kinf : Subgroup (GL (Fin 1) (InfiniteAdeleRing ℚ))) :
    IsOpen (glArchimedeanLevel ℚ 1 Kinf : Set (GL (Fin 1) (InfiniteAdeleRing ℚ))) := by
  let φ : InfiniteAdeleRing ℚ →+* ℝ :=
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
      (Pi.evalRingHom _ Rat.infinitePlace)
  have hφc : Continuous φ :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal _).continuous.comp
      (continuous_apply _)
  have hφq : ∀ q : ℚ, φ (algebraMap ℚ _ q) = q := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ _)) (Rat.castHom ℝ)) q
  have hU : IsOpen {g : GL (Fin 1) (InfiniteAdeleRing ℚ) | 0 < φ (g 0 0)} :=
    isOpen_Ioi.preimage (hφc.comp (Units.continuous_val.matrix_elem 0 0))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hU.mem_nhds (by simp)) ?_)
  intro g hg
  refine Subgroup.subset_closure (Or.inr ⟨Matrix.GeneralLinearGroup.det g, ?_, ?_⟩)
  · have h := (InfiniteAdeleRing.denseRange_algebraMap ℚ).open_subset_closure_inter
      (isOpen_Ioi.preimage hφc) (Set.mem_preimage.2 hg)
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
    refine closure_mono ?_ h
    rintro _ ⟨hq, q, rfl⟩
    rw [Set.mem_preimage, hφq, Set.mem_Ioi, Rat.cast_pos] at hq
    exact ⟨q, hq, by simp⟩
  · refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i
    fin_cases j
    simp

/-- The place `5` of `ℚ`. -/
def placeFive : HeightOneSpectrum (𝓞 ℚ) := by
  have h : Prime (5 : 𝓞 ℚ) := (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).1 (by
    rw [map_ofNat]
    exact Nat.prime_iff_prime_int.1 Nat.prime_five)
  exact ⟨Ideal.span {5}, (Ideal.span_singleton_prime h.ne_zero).2 h,
    (Ideal.span_singleton_eq_bot).not.2 h.ne_zero⟩

/-- An integer is in the maximal ideal at the place `5` when it is divisible by `5`. -/
theorem valued_intCast_lt_one_iff (m : ℤ) :
    Valued.v (m : placeFive.adicCompletion ℚ) < 1 ↔ (5 : ℤ) ∣ m := by
  have h : Valued.v (algebraMap ℚ (placeFive.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ m)) =
      placeFive.valuation ℚ (algebraMap (𝓞 ℚ) ℚ m) := placeFive.valuedAdicCompletion_eq_valuation' _
  rw [show (m : placeFive.adicCompletion ℚ) = algebraMap ℚ (placeFive.adicCompletion ℚ)
    (algebraMap (𝓞 ℚ) ℚ m) by simp, h, valuation_of_algebraMap, intValuation_lt_one_iff_mem]
  refine Ideal.mem_span_singleton.trans ?_
  rw [← map_dvd_iff Rat.ringOfIntegersEquiv, map_ofNat, map_intCast]
  rfl

open scoped Classical in
/-- The finite adele `2` at the place `5`, and `1` elsewhere. -/
def adeleTwoAtFive : FiniteAdeleRing (𝓞 ℚ) ℚ :=
  ⟨fun v => if v = placeFive then 2 else 1, Filter.Eventually.of_forall fun v => by
    show (if v = placeFive then (2 : v.adicCompletion ℚ) else 1) ∈ v.adicCompletionIntegers ℚ
    split_ifs
    · exact ofNat_mem _ 2
    · exact one_mem _⟩

/-- At every place the adele `2` at `5`, and `1` elsewhere, is a unit. -/
theorem valued_adeleTwoAtFive (v : HeightOneSpectrum (𝓞 ℚ)) : Valued.v (adeleTwoAtFive v) = 1 := by
  by_cases hv : v = placeFive
  · subst hv
    refine (congrArg Valued.v (if_pos rfl)).trans
      (le_antisymm (ofNat_mem (placeFive.adicCompletionIntegers ℚ) 2) (not_lt.1 fun h => ?_))
    have := (valued_intCast_lt_one_iff 2).1 (by exact_mod_cast h)
    norm_num at this
  · exact (congrArg Valued.v (if_neg hv)).trans (map_one _)

/-- The element of `GL_1(𝔸_{ℚ,f})` that is `2` at the place `5`, and `1` elsewhere. -/
def twoAtFive : GL (Fin 1) (FiniteAdeleRing (𝓞 ℚ) ℚ) :=
  Matrix.GeneralLinearGroup.scalar (Fin 1) (FiniteAdeleRing.isUnit_iff.2
    ⟨fun v => (Valuation.ne_zero_iff Valued.v).1 (by rw [valued_adeleTwoAtFive]; exact one_ne_zero),
      .of_forall valued_adeleTwoAtFive⟩ : IsUnit adeleTwoAtFive).unit

/-- The idele `2` at the place `5`, and `1` elsewhere, is no product of a rational number and an
element of `K(5)`. -/
theorem twoAtFive_ne_mul (γ : GL (Fin 1) ℚ) {k : GL (Fin 1) (FiniteAdeleRing (𝓞 ℚ) ℚ)}
    (hk : k ∈ Level.principalLevel ℚ 1 5) : (glDiagonal ℚ 1 γ).2 * k ≠ twoAtFive := by
  intro h
  obtain ⟨⟨B, hB, hBk⟩, ⟨C, hC, hCk⟩⟩ := hk
  have hmul {A : Type} [CommRing A] (g h : GL (Fin 1) A) :
      (g * h).1 0 0 = g.1 0 0 * h.1 0 0 := by
    simp [Matrix.mul_apply]
  have hκ : k.1 0 0 = 1 + 5 * B 0 0 := by
    refine (congrArg (fun A : Matrix (Fin 1) (Fin 1) _ => A 0 0) hBk).symm.trans ?_
    simp
  have hκ' : (k⁻¹).1 0 0 = 1 + 5 * C 0 0 := by
    refine (congrArg (fun A : Matrix (Fin 1) (Fin 1) _ => A 0 0) hCk).symm.trans ?_
    simp
  have h1 : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (γ.1 0 0) * (1 + 5 * B 0 0) =
      adeleTwoAtFive := by
    rw [← hκ]
    refine (hmul (glDiagonal ℚ 1 γ).2 k).symm.trans ((congrArg (fun g => g.1 0 0) h).trans ?_)
    simp [twoAtFive]
  have h2 : (1 + 5 * B 0 0) * (1 + 5 * C 0 0) = 1 := by
    rw [← hκ, ← hκ', ← hmul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  generalize γ.1 0 0 = q at h1
  have e1 : ∀ v : HeightOneSpectrum (𝓞 ℚ), algebraMap ℚ (v.adicCompletion ℚ) q *
      (1 + 5 * (B 0 0) v) = adeleTwoAtFive v := fun v => by
    have h := congrArg (Level.component v) h1
    simp only [map_mul, map_add, map_one, map_ofNat] at h
    exact h
  have hq : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ q = 1 := fun v => by
    have hb : Valued.v (1 + 5 * (B 0 0) v) ≤ 1 :=
      add_mem (one_mem _) (mul_mem (ofNat_mem (v.adicCompletionIntegers ℚ) 5) (hB 0 0 v))
    have hc : Valued.v (1 + 5 * (C 0 0) v) ≤ 1 :=
      add_mem (one_mem _) (mul_mem (ofNat_mem (v.adicCompletionIntegers ℚ) 5) (hC 0 0 v))
    have e2 : Valued.v (1 + 5 * (B 0 0) v) * Valued.v (1 + 5 * (C 0 0) v) = 1 := by
      have h := congrArg (fun x => Valued.v (Level.component v x)) h2
      simp only [map_mul, map_add, map_one, map_ofNat] at h
      exact h
    have e3 := congrArg Valued.v (e1 v)
    rw [valued_adeleTwoAtFive, map_mul,
      le_antisymm hb (e2.symm.le.trans (mul_le_of_le_one_right' hc)), mul_one] at e3
    exact (v.valuedAdicCompletion_eq_valuation' q).symm.trans e3
  obtain ⟨r, hr⟩ := mem_integers_of_valuation_le_one (R := 𝓞 ℚ) ℚ q fun v => (hq v).le
  obtain ⟨s, hs⟩ := mem_integers_of_valuation_le_one (R := 𝓞 ℚ) ℚ q⁻¹ fun v => by
    rw [map_inv₀, hq, inv_one]
  have hrs : Rat.ringOfIntegersEquiv r * Rat.ringOfIntegersEquiv s = 1 := by
    rw [← map_mul, ← map_one Rat.ringOfIntegersEquiv]
    refine congrArg _ (FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ ?_)
    rw [map_mul, hr, hs, map_one]
    exact mul_inv_cancel₀ fun h0 => by
      have := hq placeFive
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hr' : q = (Rat.ringOfIntegersEquiv r : ℤ) := by rw [← hr, Rat.ringOfIntegersEquiv_apply_coe]
  generalize Rat.ringOfIntegersEquiv r = m at hr' hrs
  subst hr'
  have h5 : Valued.v ((2 - m : ℤ) : placeFive.adicCompletion ℚ) < 1 := by
    have e5 : adeleTwoAtFive placeFive = 2 := if_pos rfl
    have e6 := e1 placeFive
    rw [e5, map_intCast] at e6
    have e7 : ((2 - m : ℤ) : placeFive.adicCompletion ℚ) = (5 : ℤ) * (m * (B 0 0) placeFive) := by
      push_cast
      rw [← e6]
      ring
    rw [e7, map_mul]
    exact mul_lt_one_of_lt_of_le ((valued_intCast_lt_one_iff 5).2 dvd_rfl)
      (mul_mem (intCast_mem (placeFive.adicCompletionIntegers ℚ) m) (hB 0 0 placeFive))
  rw [valued_intCast_lt_one_iff] at h5
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hrs with rfl | rfl <;> norm_num at h5

variable (Kinf : Subgroup (GL (Fin 1) (InfiniteAdeleRing ℚ)))

/-- The right translation of `X_K`, `K = K(5)`, by the idele `2` at the place `5` moves the class of
`1`. -/
theorem translate_twoAtFive_ne (h) :
    translate Kinf (K' := Level.principalLevel ℚ 1 5) (K := Level.principalLevel ℚ 1 5) twoAtFive h
      (Quotient.mk _ 1) ≠ Quotient.mk _ 1 := fun he => by
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, e⟩ := DoubleCoset.rel_iff.1 (Quotient.exact he.symm)
  refine twoAtFive_ne_mul γ (Subgroup.mem_prod.1 hk).2 ?_
  have e' := congrArg Prod.snd e
  simpa using e'.symm

/-- For `K = K(5)` the Hecke operator `[KgK]` of the idele `g` that is `2` at the place `5`, and `1`
elsewhere, is no scalar on `H^0(X_K; R)`. -/
theorem op_twoAtFive_ne_smul_one {R : Type*} [CommRing R] [Nontrivial R]
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) (FiniteAdeleRing (𝓞 ℚ) ℚ)))
      (Level.principalLevel ℚ 1 5) (Level.principalLevel ℚ 1 5)]
    (T : NumberField.LocallySymmetricSpace.CohomologyHeckeAction Kinf
      (Level.principalLevel ℚ 1 5) R 0) (c : R) : T.op twoAtFive ≠ c • 1 := fun hc => by
  classical
  have := normal_glOne (Level.principalLevel ℚ 1 5)
  have := discreteTopology_of_isOpen (isOpen_glArchimedeanLevel_rat Kinf)
    (Level.isOpen_principalLevel ℚ 1 5)
  let X := NumberField.LocallySymmetricSpace Kinf (Level.principalLevel ℚ 1 5)
  let e := singularCohomologyZeroEquivFun R X R eq_of_joined_of_totallyDisconnectedSpace
  let t := translate Kinf twoAtFive (le_map_conj_of_normal (K := Level.principalLevel ℚ 1 5) _)
  have key : ∀ (f : X → R) (x : X), c * f x = f (t x) := fun f x => by
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (e.symm f)
    obtain ⟨ψ, hψ, h⟩ := T.op_mk twoAtFive φ
    rw [heckeCochain_of_le Kinf (le_map_conj_of_normal _)] at hψ
    have hf : ∀ y, f y = φ.1 (SingularSimplex.vertexAt y) := fun y => by
      rw [← singularCohomologyZeroEquivFun_mk eq_of_joined_of_totallyDisconnectedSpace φ y, hφ]
      exact (congrFun (e.apply_symm_apply f) y).symm
    rw [hc] at h
    have h' := congrFun (congrArg e h) x
    rw [hf, hf]
    refine Eq.trans ?_ (h'.trans (congrFun hψ _))
    rfl
  let p : X := Quotient.mk _ 1
  let q : X := Quotient.mk _ (1, twoAtFive⁻¹)
  have hq : t q = p := congrArg (Quotient.mk _) (by ext1 <;> simp)
  have h1 := key (Pi.single p 1) p
  have h2 := key (Pi.single p 1) q
  rw [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (translate_twoAtFive_ne Kinf _)] at h1
  rw [h1, zero_mul, hq, Pi.single_eq_same] at h2
  exact zero_ne_one h2

end ComplementaryLemmas.LocallySymmetricSpace

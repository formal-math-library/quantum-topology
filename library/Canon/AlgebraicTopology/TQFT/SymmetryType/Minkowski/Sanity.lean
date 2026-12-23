import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Algebra.Star.Unitary

open Matrix MeasureTheory CliffordAlgebra
open scoped Pointwise InnerProductSpace

noncomputable section

namespace Minkowski

/-- The Minkowski form in coordinates: `q(v) = ∑ᵢ ηᵢ vᵢ²`, `η = (1, -1, …, -1)`. -/
theorem form_apply (n : ℕ) (v : Space n) :
    form n v = ∑ i, v i * ((if (i : ℕ) = 0 then 1 else -1) * v i) := by
  simp only [form, pairing, LinearMap.BilinMap.toQuadraticMap_apply, toLinearMap₂'_apply',
      dotProduct, mulVec_diagonal, ite_mul, one_mul, neg_mul, mul_ite, mul_neg]

/-- In dimension `m + 1`, `q(v) ≤ v₀²`. -/
theorem form_le (m : ℕ) (v : Space (m + 1)) : form (m + 1) v ≤ v 0 * v 0 := by
  rw [form_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, one_mul, Fin.val_succ, Nat.add_one_ne_zero, if_false]
  have : ∑ i : Fin m, v i.succ * (-1 * v i.succ) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by nlinarith [mul_self_nonneg (v i.succ)]
  linarith

/-- Timelike vectors have nonzero time coordinate. -/
theorem time_ne_zero {m : ℕ} {v : Space (m + 1)} (hv : v ∈ timelike (m + 1)) : v 0 ≠ 0 := by
  intro h
  have h1 : 0 < form (m + 1) v := hv
  have := form_le m v
  rw [h, mul_zero] at this
  linarith

/-- A time orientation never contains two vectors with opposite time coordinates. -/
theorem not_mem_flip {m : ℕ} (o : TimeOrientation (m + 1)) {x y : Space (m + 1)}
    (hx : x ∈ o.1) (hy : y ∈ o.1) (h : y 0 = -x 0) : False := by
  obtain ⟨v, hv, hC⟩ := o.2
  have hsub : o.1 ⊆ timelike (m + 1) := hC ▸ connectedComponentIn_subset _ _
  have hpc : IsPreconnected ((fun w : Space (m + 1) => w 0) '' o.1) :=
    (hC ▸ isPreconnected_connectedComponentIn).image _ (continuous_apply 0).continuousOn
  have hx0 := time_ne_zero (hsub hx)
  have hz : (0 : ℝ) ∈ (fun w : Space (m + 1) => w 0) '' o.1 := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact hpc.Icc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hlt.le, by show 0 ≤ y 0; rw [h]; linarith⟩
    · exact hpc.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨by show y 0 ≤ 0; rw [h]; linarith, hgt.le⟩
  obtain ⟨w, hw, hw0⟩ := hz
  exact time_ne_zero (hsub hw) hw0

/-- The unit time vector `e₀`. -/
abbrev e₀ (m : ℕ) : Space (m + 1) := Pi.single 0 1

theorem e₀_timelike (m : ℕ) : e₀ m ∈ timelike (m + 1) := by
  show 0 < form (m + 1) (e₀ m)
  rw [form_apply, Fin.sum_univ_succ]; simp only [Pi.single_eq_same, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, ↓reduceIte, mul_one, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_zero,
      Finset.sum_const_zero, add_zero, zero_lt_one]

theorem neg_e₀_timelike (m : ℕ) : -e₀ m ∈ timelike (m + 1) := by
  show 0 < form (m + 1) (-e₀ m)
  rw [QuadraticMap.map_neg]; exact e₀_timelike m

/-- The future time orientation: the component of `e₀`. -/
def future (m : ℕ) : TimeOrientation (m + 1) :=
  ⟨connectedComponentIn (timelike (m + 1)) (e₀ m), e₀ m, e₀_timelike m, rfl⟩

/-- Degenerate case: in dimension `0` there are no timelike vectors, so no time orientation. -/
theorem isEmpty_timeOrientation_zero : IsEmpty (TimeOrientation 0) :=
  ⟨fun ⟨_, v, hv, _⟩ => by
    have h : 0 < form 0 v := hv
    rw [Subsingleton.elim v 0, map_zero] at h
    exact lt_irrefl _ h⟩

/-- Non-instance: the whole timelike set is not a time orientation (it has two components). -/
theorem timelike_ne_timeOrientation (m : ℕ) (o : TimeOrientation (m + 1)) :
    o.1 ≠ timelike (m + 1) := fun h =>
  not_mem_flip o (h ▸ e₀_timelike m) (h ▸ neg_e₀_timelike m) (by simp only [Pi.neg_apply,
      Pi.single_eq_same])

/-- The time reversal `diag(-1, 1, …, 1)`. -/
def timeReversal (m : ℕ) : lorentzGroup (m + 1) :=
  ⟨⟨diagonal fun i => if (i : ℕ) = 0 then -1 else 1,
    diagonal fun i => if (i : ℕ) = 0 then -1 else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; split_ifs <;> norm_num,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; split_ifs <;> norm_num⟩,
    fun v => by
      simp only [form_apply, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring⟩

/-- Time reversal is a Lorentz transformation that preserves no time orientation:
`O†_{1,n-1} ≠ O_{1,n-1}`. -/
theorem timeReversal_not_mem_orthochronous (m : ℕ) (o : TimeOrientation (m + 1)) :
    timeReversal m ∉ orthochronousGroup o := by
  intro h
  obtain ⟨v, hv, hC⟩ := o.2
  have hvo : v ∈ o.1 := hC ▸ mem_connectedComponentIn hv
  have hmem : timeReversal m • v ∈ o.1 := by
    have h' : timeReversal m • o.1 = o.1 := h
    rw [← h']; exact Set.smul_mem_smul_set hvo
  refine not_mem_flip o hvo hmem ?_
  show (diagonal (fun i : Fin (m + 1) => if (i : ℕ) = 0 then (-1 : ℝ) else 1) *ᵥ v) 0 = -v 0
  simp only [Fin.val_eq_zero_iff, mulVec_diagonal, ↓reduceIte, neg_mul, one_mul]

/-- Non-instance (signature): the swap of the time and space axes is not Lorentzian. -/
theorem swap_not_mem_lorentzGroup :
    ∀ A : GL (Fin 2) ℝ, (A : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] → A ∉ lorentzGroup 2 := by
  intro A hA h
  have := h (Pi.single 0 1)
  rw [hA, form_apply, form_apply] at this
  simp only [mulVec, dotProduct, of_apply, cons_val', cons_val_fin_one, Fin.isValue,
      Fin.sum_univ_two, cons_val_zero, Pi.single_eq_same, mul_one, cons_val_one, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, Fin.val_eq_zero_iff, ite_mul,
      one_mul, neg_mul, mul_ite, mul_neg, ↓reduceIte, zero_add, neg_zero] at this
  norm_num at this

/-- Non-instance: the trivial homomorphism is not relativistically invariant (translations are
not in its image). -/
theorem not_isRelativisticallyInvariant_one (m : ℕ) (o : TimeOrientation (m + 1)) :
    ¬ IsRelativisticallyInvariant (1 : Unit →* timeOrientationPreserving o) := by
  intro h
  have hmem : (SemidirectProduct.inl (Multiplicative.ofAdd (e₀ m)) : IsometryGroup (m + 1)) ∈
      identityComponent (m + 1) := by
    rw [identityComponent, Subgroup.mem_comap, SemidirectProduct.rightHom_inl]; exact one_mem _
  obtain ⟨x, ⟨y, rfl⟩, hu⟩ := h hmem
  have := congrArg (fun g : IsometryGroup (m + 1) => Multiplicative.toAdd g.left 0) hu
  simp only [MonoidHom.one_apply, Subgroup.subtype_apply, OneMemClass.coe_one,
      SemidirectProduct.one_left, toAdd_one, Pi.zero_apply, SemidirectProduct.left_inl, toAdd_ofAdd,
      Pi.single_eq_same, zero_ne_one] at this

/-- The central element of the Poincaré group is nontrivial. -/
theorem centralElement_ne_one {n : ℕ} (P : PoincareGroup n) : P.centralElement ≠ 1 := by
  have : Nontrivial P.cover.ker :=
    nontrivial_of_ne _ _ (Nat.card_eq_two_iff.mp P.card_ker).choose_spec.choose_spec.1
  intro h
  exact (exists_ne (1 : P.cover.ker)).choose_spec (Subtype.ext (by
    simpa [PoincareGroup.centralElement] using h))

/-- `((-1)^F)² = 1`. -/
theorem fermionParity_sq {n : ℕ} {H : Type*} [Group H] (P : PoincareGroup n) (σ : P.G →* H) :
    fermionParity P σ ^ 2 = 1 := by
  have : Nontrivial P.cover.ker :=
    nontrivial_of_ne _ _ (Nat.card_eq_two_iff.mp P.card_ker).choose_spec.choose_spec.1
  have h2 := pow_card_eq_one' (x := (exists_ne (1 : P.cover.ker)).choose)
  rw [P.card_ker] at h2
  simp only [fermionParity, PoincareGroup.centralElement, ← map_pow]
  rw [← Subgroup.coe_pow, h2, Subgroup.coe_one, map_one]

/-- `(-1)^F = 1` when the central element does not act (trivial `σ`). -/
theorem fermionParity_one {n : ℕ} {H : Type*} [Group H] (P : PoincareGroup n) :
    fermionParity P (1 : P.G →* H) = 1 := rfl

/-- Degenerate case: no Poincaré group in dimension `0` is connected (a connected double cover of a
point does not exist), so connectedness cannot be required below dimension `3`. -/
theorem not_connectedSpace_poincareGroup_zero (P : PoincareGroup 0) : ¬ ConnectedSpace P.G := by
  intro hc
  refine centralElement_ne_one P ?_
  have hall : ∀ g : P.G, P.cover g = 1 := fun g => by
    apply Subtype.ext; apply SemidirectProduct.ext
    · exact funext fun i => Fin.elim0 i
    · exact Subtype.ext (Units.ext (Matrix.ext fun i => Fin.elim0 i))
  have hd := (P.isCoveringMap 1).discreteTopology_fiber
  have huniv : P.cover ⁻¹' {1} = Set.univ := Set.eq_univ_of_forall hall
  have : PreconnectedSpace (P.cover ⁻¹' {1}) :=
    Subtype.preconnectedSpace (huniv ▸ isPreconnected_univ)
  have hs := subsingleton_of_preconnected_totallyDisconnected (α := P.cover ⁻¹' {1})
  exact congrArg Subtype.val (hs.elim ⟨_, hall P.centralElement⟩ ⟨1, hall 1⟩)

/-- The projection `X × I → X` with `I` discrete is a covering map. -/
theorem isCoveringMap_fst {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [DiscreteTopology I] : IsCoveringMap (Prod.fst : X × I → X) := fun _ =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
      (Homeomorph.Set.univ _).trans ((Homeomorph.Set.univ X).symm.prodCongr (.refl I)),
      fun _ => rfl⟩

/-- Positive instance for `n ≤ 2`: the trivial double cover `(I_{1,n-1})₀ × {±1} → (I_{1,n-1})₀`,
the `Spin_{1,1}`-induced Poincaré group when `n = 2`. -/
def trivialPoincareGroup (n : ℕ) (hn : n ≤ 2) : PoincareGroup n where
  G := identityComponent n × ℤˣ
  cover := MonoidHom.fst _ _
  surjective_cover := Prod.fst_surjective
  isCoveringMap := isCoveringMap_fst
  card_ker := by
    rw [MonoidHom.ker_fst, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      Subgroup.card_bot, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int,
      one_mul]
  connectedSpace_of_le h := absurd (h.trans hn) (by norm_num)
  exists_section_of_le _ := ⟨MonoidHom.inl _ _, continuous_id.prodMk continuous_const, rfl⟩

/-- Positive instance: a Poincaré group exists in spacetime dimension `2`. -/
instance : Nonempty (PoincareGroup 2) := ⟨trivialPoincareGroup 2 le_rfl⟩

/-- In dimension `2`, the auxiliary `fermionParity` is nontrivial for the projection `σ` of the
trivial cover onto its `{±1}` factor (`σ` is not tied to any `ρ`). -/
theorem fermionParity_snd_ne_one :
    fermionParity (trivialPoincareGroup 2 le_rfl) (MonoidHom.snd _ ℤˣ) ≠ 1 := by
  set P := trivialPoincareGroup 2 le_rfl
  have hne := centralElement_ne_one P
  have hker : P.cover P.centralElement = 1 := by
    have : Nontrivial P.cover.ker :=
      nontrivial_of_ne _ _ (Nat.card_eq_two_iff.mp P.card_ker).choose_spec.choose_spec.1
    exact (exists_ne (1 : P.cover.ker)).choose.2
  intro h
  exact hne (Prod.ext hker h)

/-- Exactness at the kernel `K` of `ρ`, the group of internal symmetries: its elements map
trivially to `O†_{1,n-1}`. -/
theorem linearPart_internal {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) {k : H}
    (hk : k ∈ ρ.ker) : T.linearPart (k : H ⧸ T.N) = 1 := by
  have hk' : ρ k = 1 := hk
  apply Subtype.ext
  change SemidirectProduct.rightHom (ρ k : IsometryGroup n) = 1
  rw [hk']; rfl

/-- Exactness at the left: the kernel `K` of `ρ` embeds in `H̄_{1,n-1}`. -/
theorem internal_injective {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) {k₁ k₂ : H}
    (h₁ : k₁ ∈ ρ.ker) (h₂ : k₂ ∈ ρ.ker)
    (h : (k₁ : H ⧸ T.N) = k₂) : k₁ = k₂ := by
  have hN : k₁⁻¹ * k₂ ∈ T.N := QuotientGroup.eq.mp h
  have hK : k₁⁻¹ * k₂ ∈ ρ.ker := mul_mem (inv_mem h₁) h₂
  have : k₁⁻¹ * k₂ ∈ T.N ⊓ ρ.ker := ⟨hN, hK⟩
  rw [T.inf_ker, Subgroup.mem_bot, inv_mul_eq_one] at this
  exact this

/-- Exactness of (2.1) at `H̄_{1,n-1}`: the kernel of the induced map `ρₙ` is the image of the
kernel `K` of `ρ`. -/
theorem ker_linearPart {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) :
    T.linearPart.ker = ρ.ker.map (QuotientGroup.mk' T.N) := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H h =>
  constructor
  · intro hx
    have hr : (ρ h : IsometryGroup n).right = 1 := congrArg Subtype.val hx
    have hmem : (ρ h : IsometryGroup n) ∈ (SemidirectProduct.inl.range :
        Subgroup (IsometryGroup n)) := by
      refine ⟨(ρ h : IsometryGroup n).left, ?_⟩
      ext
      · simp only [SemidirectProduct.left_inl]
      · simp only [SemidirectProduct.right_inl, OneMemClass.coe_one, Units.val_one, hr]
    rw [← T.map_eq] at hmem
    obtain ⟨t, ht, hth⟩ := hmem
    refine ⟨t⁻¹ * h, ?_, ?_⟩
    · apply Subtype.ext
      simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply] at hth
      simp only [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, hth, inv_mul_cancel,
          OneMemClass.coe_one]
    · rw [QuotientGroup.mk'_apply, QuotientGroup.eq]
      have := T.normal.conj_mem t ht h⁻¹
      convert this using 1
      group
  · rintro ⟨k, hk, hkx⟩
    rw [← hkx]
    exact linearPart_internal T hk

/-- Instance: for `ρ = id` on `I†(o)`, the translations of `I†(o)` form a translation lift. -/
def standardLift {n : ℕ} (o : TimeOrientation n) :
    TranslationLift (MonoidHom.id (timeOrientationPreserving o)) where
  N := SemidirectProduct.inl.range.comap (timeOrientationPreserving o).subtype
  normal := by
    refine Subgroup.Normal.comap ?_ _
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact MonoidHom.normal_ker _
  map_eq := by
    rw [MonoidHom.comp_id, Subgroup.map_comap_eq, Subgroup.range_subtype]
    refine inf_eq_right.mpr ?_
    rintro _ ⟨v, rfl⟩
    show SemidirectProduct.rightHom (SemidirectProduct.inl v) ∈ orthochronousGroup o
    rw [SemidirectProduct.rightHom_inl]
    exact one_mem _
  inf_ker := by rw [MonoidHom.ker_id, inf_bot_eq]

/-- For the standard lift, the induced map `ρₙ : H̄_{1,n-1} → O†_{1,n-1}` is onto. -/
theorem linearPart_standardLift_surjective {n : ℕ} (o : TimeOrientation n) :
    Function.Surjective (standardLift o).linearPart := by
  intro A
  have hA : (SemidirectProduct.inr (A : lorentzGroup n) : IsometryGroup n) ∈
      timeOrientationPreserving o := by
    rw [timeOrientationPreserving, Subgroup.mem_comap, SemidirectProduct.rightHom_inr]
    exact A.2
  refine ⟨QuotientGroup.mk (s := (standardLift o).N) ⟨_, hA⟩, ?_⟩
  exact Subtype.ext rfl

/-- The momentum `-e₀` (negative energy) is not in the dual of the future cone. -/
theorem neg_e₀_not_mem_dual (m : ℕ) :
    -e₀ m ∉ (PointedCone.dual (pairing (m + 1)) (future m).1 : Set (Space (m + 1))) := by
  intro h
  have := h (mem_connectedComponentIn (e₀_timelike m))
  simp only [pairing, Fin.val_eq_zero_iff, e₀, toLinearMap₂'_apply', dotProduct, Pi.single_apply,
      mulVec_diagonal, Pi.neg_apply, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Left.nonneg_neg_iff] at this
  norm_num at this

/-- The trivial representation has positive energy (energy-momentum concentrated at `0`). -/
theorem isPositiveEnergy_one {n : ℕ} (o : TimeOrientation n) :
    IsPositiveEnergy o (1 : Multiplicative (Space n) →* unitary (ℂ →L[ℂ] ℂ)) := by
  intro ψ
  refine ⟨(‖ψ‖₊ ^ 2) • Measure.dirac 0, inferInstance, ?_, fun x => ?_⟩
  · rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem
      (Set.notMem_compl_iff.mpr (by simp only [SetLike.mem_coe, zero_mem])), smul_zero]
  · rw [integral_smul_nnreal_measure, integral_dirac]
    simp only [MonoidHom.one_apply, OneMemClass.coe_one, one_apply_eq_self,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, map_zero, LinearMap.zero_apply,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, NNReal.smul_def, NNReal.coe_pow,
        coe_nnnorm, Complex.real_smul, Complex.ofReal_pow, mul_one]

/-- Elements of `(O_{1,n-1})₀` preserve every time orientation. -/
theorem connectedComponentOfOne_le_orthochronousGroup {n : ℕ} (o : TimeOrientation n) :
    Subgroup.connectedComponentOfOne (lorentzGroup n) ≤ orthochronousGroup o := by
  obtain ⟨v, hv, hC⟩ := o.2
  have hcont : Continuous fun A : lorentzGroup n => A • v :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_mulVec continuous_const
  have hpres : ∀ (A : lorentzGroup n) (w : Space n), w ∈ timelike n → A • w ∈ timelike n :=
    fun A w hw => by
      show 0 < form n (((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w)
      rw [A.2 w]; exact hw
  have key : ∀ A ∈ Subgroup.connectedComponentOfOne (lorentzGroup n), A • o.1 ⊆ o.1 := by
    intro A hA
    have hK : (fun B : lorentzGroup n => B • v) '' connectedComponent 1 ⊆ o.1 := by
      rw [hC]
      refine (isPreconnected_connectedComponent.image _
        hcont.continuousOn).subset_connectedComponentIn ⟨1, mem_connectedComponent, one_smul _ v⟩ ?_
      rintro _ ⟨B, -, rfl⟩; exact hpres B v hv
    have hAv : A • v ∈ o.1 := hK ⟨A, hA, rfl⟩
    have hsub : A • o.1 ⊆ timelike n := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hC] at hw
      exact hpres A w (connectedComponentIn_subset _ _ hw)
    have hpc : IsPreconnected (A • o.1) := by
      rw [hC]
      exact isPreconnected_connectedComponentIn.image _
        (continuous_const.matrix_mulVec continuous_id).continuousOn
    have := hpc.subset_connectedComponentIn (Set.smul_mem_smul_set
      (hC ▸ mem_connectedComponentIn hv : v ∈ o.1)) hsub
    rw [← connectedComponentIn_eq (hC ▸ hAv : A • v ∈ connectedComponentIn (timelike n) v)] at this
    rwa [hC] at this ⊢
  intro A hA
  refine le_antisymm (key A hA) ?_
  have h2 := Set.smul_set_mono (a := A) (key A⁻¹ (inv_mem hA))
  rwa [smul_inv_smul] at h2

/-- `(I_{1,n-1})₀ ⊆ I†(o)`: the condition of relativistic invariance can be met. -/
theorem identityComponent_le_timeOrientationPreserving {n : ℕ} (o : TimeOrientation n) :
    identityComponent n ≤ timeOrientationPreserving o :=
  Subgroup.comap_mono (connectedComponentOfOne_le_orthochronousGroup o)

/-- Agreement: the identity of `I†(o)` is relativistically invariant. -/
theorem isRelativisticallyInvariant_id (m : ℕ) :
    IsRelativisticallyInvariant (MonoidHom.id (timeOrientationPreserving (future m))) := by
  intro g hg
  exact ⟨⟨g, identityComponent_le_timeOrientationPreserving _ hg⟩, ⟨_, rfl⟩, rfl⟩

/-- The character `x ↦ e^{-i x₀}` of the translations, acting on `ℂ`. -/
def negTimeCharacter (m : ℕ) : Multiplicative (Space (m + 1)) →* unitary (ℂ →L[ℂ] ℂ) where
  toFun x := ⟨algebraMap ℂ (ℂ →L[ℂ] ℂ) (Complex.exp (-Complex.I * (x.toAdd 0 : ℂ))), by
    have hc : star (Complex.exp (-Complex.I * (x.toAdd 0 : ℂ))) *
        Complex.exp (-Complex.I * (x.toAdd 0 : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_neg_I,
        Complex.conj_ofReal, neg_mul, add_neg_cancel, Complex.exp_zero]
    have hc' := (mul_comm _ _).trans hc
    simp only [Unitary.mem_iff, ← algebraMap_star_comm, ← map_mul, hc, hc', map_one,
      and_self]⟩
  map_one' := by
    apply Subtype.ext
    simp only [toAdd_one, Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      map_one]
    rfl
  map_mul' x y := by
    apply Subtype.ext
    simp only [toAdd_mul, Pi.add_apply, Complex.ofReal_add, Submonoid.coe_mul, mul_add,
      Complex.exp_add, map_mul]

/-- Non-instance: the negative-energy character `x ↦ e^{-i x₀}` is not of positive energy for the
future orientation (Fourier uniqueness forces its spectral measure to be `δ_{-e₀}`). -/
theorem not_isPositiveEnergy_negTimeCharacter (m : ℕ) :
    ¬ IsPositiveEnergy (future m) (negTimeCharacter m) := by
  intro h
  obtain ⟨μ, hμ, hzero, hint⟩ := h 1
  have heq : μ = Measure.dirac (-e₀ m) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let x : Space (m + 1) := fun i =>
      (if (i : ℕ) = 0 then 1 else -1) * L (fun j => if i = j then 1 else 0)
    have hL : ∀ p, pairing (m + 1) p x = L p := fun p => by
      rw [show L p = L.toLinearMap p from rfl, L.toLinearMap.pi_apply_eq_sum_univ p]
      simp only [pairing, Matrix.toLinearMap₂'_apply', dotProduct, mulVec_diagonal, x]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul, ContinuousLinearMap.coe_coe]
      split_ifs <;> ring
    have hx := hint (.ofAdd x)
    simp only [negTimeCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self, smul_eq_mul,
      mul_one] at hx
    simp only [RCLike.inner_apply, map_one, mul_one] at hx
    rw [charFunDual_dirac, charFunDual_apply]
    have h0 : L (-e₀ m) = -x 0 := by
      rw [← hL]
      simp only [pairing, Fin.val_eq_zero_iff, e₀, map_neg, LinearMap.neg_apply,
          toLinearMap₂'_apply', dotProduct, Pi.single_apply, mulVec_diagonal, ite_mul, one_mul,
          neg_mul, mul_ite, zero_mul, mul_neg, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero,
          neg_zero, Finset.sum_const_zero, add_zero]
    have hv : ∀ v, Complex.exp (L v * Complex.I) =
        Complex.exp (Complex.I * (pairing (m + 1) v x : ℂ)) := fun v => by rw [hL, mul_comm]
    simp_rw [hv]
    rw [← hx, hL, h0, Complex.ofReal_neg, neg_mul, mul_neg]
  rw [heq, Measure.dirac_apply_of_mem (neg_e₀_not_mem_dual m)] at hzero
  exact one_ne_zero hzero

end Minkowski

namespace Minkowski

/-- Inhabitant of `PoincareGroup` in spacetime dimension `2`: the `Spin_{1,1}`-induced Poincaré
group `(I_{1,1})₀ × {±1} → (I_{1,1})₀`. For `n = 2` the identity component is simply connected, so
the cover induced by `Spin_{1,1}` is the split double cover, which is what the module's definition
asks for at `n ≤ 2`; the kernel `{±1}` is the fermion-parity centre.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered (pdf p. 9). -/
def poincareGroupTwo : PoincareGroup 2 := trivialPoincareGroup 2 le_rfl

/-- The carrier of `poincareGroupTwo` is `(I_{1,1})₀ × {±1}` and its cover the first projection. -/
theorem poincareGroupTwo_cover (g : poincareGroupTwo.G) :
    poincareGroupTwo.cover g = (g : identityComponent 2 × ℤˣ).1 := rfl

/-- Inhabitant of `TranslationLift` in spacetime dimension `4` with the future time orientation:
`H_{1,3} = I†_{1,3}` itself, `ρ = id`, `N = ℝ^{1,3}` the translations — the bosonic case of (2.1)
with no internal symmetry (`K = 1`).
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, eq. (2.1) (pdf p. 10). -/
def standardLiftFour : TranslationLift (MonoidHom.id (timeOrientationPreserving (future 3))) :=
  standardLift (future 3)

/-- In `standardLiftFour` the induced `ρ₄ : H̄_{1,3} → O†_{1,3}` of (2.1) is onto. -/
theorem linearPart_standardLiftFour_surjective :
    Function.Surjective standardLiftFour.linearPart :=
  linearPart_standardLift_surjective (future 3)

end Minkowski

namespace Minkowski

/-- In dimension `4`, the action of the time reversal `diag(-1, 1, 1, 1)` sends the translation
`e₀` to `-e₀`; this rules out the trivial homomorphism, which acts by the identity
automorphism and would fix `e₀`.
Catalogue: qt-def-poincar-group. -/
theorem lorentzAction_timeReversal_e₀ :
    lorentzAction (3 + 1) (timeReversal 3) (Multiplicative.ofAdd (e₀ 3)) =
      Multiplicative.ofAdd (-e₀ 3) := by
  apply Multiplicative.toAdd.injective
  funext i
  change (diagonal (fun i : Fin (3 + 1) => if (i : ℕ) = 0 then (-1 : ℝ) else 1) *ᵥ e₀ 3) i =
    (-e₀ 3) i
  fin_cases i <;> simp only [Nat.reduceAdd, Fin.val_eq_zero_iff, Fin.isValue, Fin.zero_eta,
      mulVec_diagonal, ↓reduceIte, Pi.single_eq_same, mul_one, Pi.neg_apply, Fin.mk_one,
      one_ne_zero, ne_eq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, neg_zero,
      Fin.reduceFinMk, Fin.reduceEq]

end Minkowski

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.SymmetryType.Basic

open Minkowski

/-- The Poincaré group of two-dimensional Minkowski spacetime: `(I_{1,1})₀ × {±1}` with the
projection onto `(I_{1,1})₀`, the `Spin_{1,1}`-induced (trivial) double cover. -/
def poincareGroupTwo : PoincareGroup 2 := trivialPoincareGroup 2 le_rfl

/-- The translations `ℝ^{1,3} ⊂ I†_{1,3}` as a normal subgroup of `H = I†_{1,3}` (`ρ = id`),
for the future time orientation of four-dimensional Minkowski spacetime. -/
def translationLiftFour : TranslationLift (MonoidHom.id (timeOrientationPreserving (future 3))) :=
  standardLift (future 3)

end QT.Witnesses.AlgebraicTopology.TQFT.SymmetryType.Basic


namespace Minkowski

/-- For every time orientation, the identity of `I†(o)` admits a translation lift: the lifts are
not an empty notion. -/
theorem nonempty_translationLift_id {n : ℕ} (o : TimeOrientation n) :
    Nonempty (TranslationLift (MonoidHom.id (timeOrientationPreserving o))) :=
  ⟨standardLift o⟩

end Minkowski

/-! ### The quotient `H̄ = H / N` and the sequence `1 → K → H̄ → O†`

The subgroup of a translation lift is a normal subgroup that `ρ` carries isomorphically onto the
translations, and conversely; for `ρ = id` it is the group of translations, the internal
symmetry group is trivial and `H̄ → O†` is a bijection; for `H = I† × K'` the internal symmetry
group is `K'`, which embeds in `H̄` as the kernel of `H̄ → O†`; under relativistic invariance
the image of `H̄ → O†` contains the identity component of the Lorentz group. -/

namespace Minkowski

open SemidirectProduct

/-- The value of the descended map on the class of `h` is the linear part of the affine isometry
`ρ h` of spacetime: the isometry moves the difference of two points by it. -/
theorem linearPart_smul_sub {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) (h : H) (x y : Space n) :
    (ρ h : IsometryGroup n) • x - (ρ h : IsometryGroup n) • y =
      ((T.linearPart (h : H ⧸ T.N) : orthochronousGroup o) : lorentzGroup n) • (x - y) := by
  change ((((ρ h : IsometryGroup n).right : lorentzGroup n) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ x + (ρ h : IsometryGroup n).left.toAdd -
      (((((ρ h : IsometryGroup n).right : lorentzGroup n) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ y + (ρ h : IsometryGroup n).left.toAdd) =
      ((((ρ h : IsometryGroup n).right : lorentzGroup n) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ (x - y)
  rw [Matrix.mulVec_sub]
  abel

/-- Relativistic invariance: the image of the descended map `H̄ → O†` contains the identity
component of the Lorentz group. -/
theorem connectedComponentOfOne_le_range_linearPart {n : ℕ} {H : Type*} [Group H]
    {o : TimeOrientation n} {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ)
    (hρ : IsRelativisticallyInvariant ρ) :
    Subgroup.connectedComponentOfOne (lorentzGroup n) ≤
      T.linearPart.range.map (orthochronousGroup o).subtype := by
  intro A hA
  have h1 : (inr A : IsometryGroup n) ∈ identityComponent n := by
    rw [identityComponent, Subgroup.mem_comap, rightHom_inr]
    exact hA
  obtain ⟨g, ⟨h, rfl⟩, hg⟩ := hρ h1
  refine ⟨T.linearPart (h : H ⧸ T.N), ⟨_, rfl⟩, ?_⟩
  have h2 : ((ρ h : timeOrientationPreserving o) : IsometryGroup n) = inr A := hg
  have h3 : ((T.linearPart (h : H ⧸ T.N) : orthochronousGroup o) : lorentzGroup n) =
      (ρ h : IsometryGroup n).right := rfl
  rw [Subgroup.subtype_apply, h3, h2, right_inr]

/-- The homomorphism `ρ` is injective on the lifted translations. -/
theorem injOn_N {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) :
    Set.InjOn ρ (T.N : Set H) := by
  intro x hx y hy h
  have hmem : x⁻¹ * y ∈ T.N ⊓ ρ.ker :=
    ⟨T.N.mul_mem (T.N.inv_mem hx) hy,
      MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, h, inv_mul_cancel])⟩
  rw [T.inf_ker, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hmem

/-- Every translation is the image under `ρ` of exactly one element of the lifted
translations: `ρ` carries `N` isomorphically onto `ℝ^{1,n-1}`. -/
theorem existsUnique_mem_N {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) (v : Space n) :
    ∃! x : H, x ∈ T.N ∧ ((ρ x : timeOrientationPreserving o) : IsometryGroup n) =
      inl (Multiplicative.ofAdd v) := by
  have hv : (inl (Multiplicative.ofAdd v) : IsometryGroup n) ∈
      (inl.range : Subgroup (IsometryGroup n)) := ⟨_, rfl⟩
  rw [← T.map_eq] at hv
  obtain ⟨x, hx, hxv⟩ := hv
  refine ⟨x, ⟨hx, hxv⟩, fun y hy => ?_⟩
  exact injOn_N T hy.1 hx (Subtype.ext (hy.2.trans hxv.symm))

/-- The elements of the lifted translations are sent by `ρ` to translations. -/
theorem right_eq_one_of_mem_N {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    {ρ : H →* timeOrientationPreserving o} (T : TranslationLift ρ) {x : H} (hx : x ∈ T.N) :
    ((ρ x : timeOrientationPreserving o) : IsometryGroup n).right = 1 := by
  have h : ((ρ x : timeOrientationPreserving o) : IsometryGroup n) ∈
      (inl.range : Subgroup (IsometryGroup n)) := by
    rw [← T.map_eq]
    exact ⟨x, hx, rfl⟩
  obtain ⟨v, hv⟩ := h
  rw [← hv, right_inl]

/-- A normal subgroup that `ρ` maps injectively onto the translations is a translation lift,
and every translation lift is of this kind: the notion is the source's normal subgroup mapped
isomorphically onto `ℝ^{1,n-1}`. -/
theorem exists_translationLift_iff {n : ℕ} {H : Type*} [Group H] {o : TimeOrientation n}
    (ρ : H →* timeOrientationPreserving o) (N : Subgroup H) :
    (∃ T : TranslationLift ρ, T.N = N) ↔
      N.Normal ∧ Set.InjOn ρ (N : Set H) ∧
        ∀ g : IsometryGroup n, (∃ x ∈ N, ((ρ x : timeOrientationPreserving o) :
          IsometryGroup n) = g) ↔ g.right = 1 := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨T.normal, injOn_N T, fun g => ⟨?_, fun hg => ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact right_eq_one_of_mem_N T hx
    · obtain ⟨x, ⟨hx, hxv⟩, -⟩ := existsUnique_mem_N T (Multiplicative.toAdd g.left)
      refine ⟨x, hx, hxv.trans ?_⟩
      ext
      · rw [left_inl, ofAdd_toAdd]
      · rw [right_inl, hg]
  · rintro ⟨hN, hinj, hmap⟩
    refine ⟨{ N := N, normal := hN, map_eq := ?_, inf_ker := ?_ }, rfl⟩
    · ext g
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hr := (hmap _).mp ⟨x, hx, rfl⟩
        exact ⟨((ρ x : timeOrientationPreserving o) : IsometryGroup n).left,
          SemidirectProduct.ext (left_inl _) ((right_inl _).trans hr.symm)⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨x, hx, hxv⟩ := (hmap (inl v)).mpr (right_inl v)
        exact ⟨x, hx, hxv⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx, hk⟩
      rw [Subgroup.mem_bot]
      exact hinj hx (one_mem N) (by rw [MonoidHom.mem_ker.mp hk, map_one])

/-- For `ρ = id` the lifted translations are unique: every translation lift has the
translations of `I†(o)` as its subgroup. -/
theorem translationLift_id_N {n : ℕ} {o : TimeOrientation n}
    (T : TranslationLift (MonoidHom.id (timeOrientationPreserving o))) :
    T.N = (standardLift o).N := by
  ext x
  constructor
  · intro hx
    show (x : IsometryGroup n) ∈ (inl.range : Subgroup (IsometryGroup n))
    rw [← T.map_eq]
    exact ⟨x, hx, rfl⟩
  · intro hx
    have hx' : (x : IsometryGroup n) ∈ (inl.range : Subgroup (IsometryGroup n)) := hx
    rw [← T.map_eq] at hx'
    obtain ⟨y, hy, e⟩ := hx'
    have hyx : y = x := Subtype.ext e
    exact hyx ▸ hy

/-- Non-example: in dimension at least one the trivial subgroup is not a translation lift for
`ρ = id`. -/
theorem not_exists_translationLift_bot (m : ℕ) (o : TimeOrientation (m + 1)) :
    ¬ ∃ T : TranslationLift (MonoidHom.id (timeOrientationPreserving o)), T.N = ⊥ := by
  rintro ⟨T, hT⟩
  obtain ⟨x, ⟨hx, hxv⟩, -⟩ := existsUnique_mem_N T (e₀ m)
  rw [hT, Subgroup.mem_bot] at hx
  rw [hx, map_one] at hxv
  have := congrArg (fun g : IsometryGroup (m + 1) => Multiplicative.toAdd g.left 0) hxv
  simp at this

/-- Non-example: in dimension at least one the trivial homomorphism has no translation lift;
the translations are not in its image. -/
theorem isEmpty_translationLift_one (m : ℕ) (o : TimeOrientation (m + 1)) (H : Type*)
    [Group H] : IsEmpty (TranslationLift (1 : H →* timeOrientationPreserving o)) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨x, ⟨-, hxv⟩, -⟩ := existsUnique_mem_N T (e₀ m)
  have := congrArg (fun g : IsometryGroup (m + 1) => Multiplicative.toAdd g.left 0) hxv
  simp at this

/-- In the source's example `H = I†(o)`, `ρ = id` the descended map `H̄ → O†` is a bijection:
the quotient of the isometries by the translations is the group of linear parts. -/
theorem linearPart_standardLift_bijective {n : ℕ} (o : TimeOrientation n) :
    Function.Bijective (standardLift o).linearPart := by
  refine ⟨?_, linearPart_standardLift_surjective o⟩
  rw [← MonoidHom.ker_eq_bot_iff, ker_linearPart, MonoidHom.ker_id, Subgroup.map_bot]

/-- A model of the source's general situation: `H = I†(o) × K'` with `ρ` the first projection.
The translations of the first factor form a translation lift. -/
def prodLift {n : ℕ} (o : TimeOrientation n) (K' : Type) [Group K'] :
    TranslationLift (MonoidHom.fst (timeOrientationPreserving o) K') where
  N := (standardLift o).N.prod ⊥
  normal := Subgroup.prod_normal _ _
  map_eq := by
    ext g
    constructor
    · rintro ⟨⟨x, k⟩, ⟨hx, -⟩, rfl⟩
      exact hx
    · intro hg
      have hg' : g ∈ timeOrientationPreserving o := by
        obtain ⟨v, rfl⟩ := hg
        rw [timeOrientationPreserving, Subgroup.mem_comap, rightHom_inl]
        exact one_mem _
      exact ⟨(⟨g, hg'⟩, 1), ⟨hg, Subgroup.mem_bot.mpr rfl⟩, rfl⟩
  inf_ker := by
    rw [eq_bot_iff]
    rintro ⟨x, k⟩ ⟨⟨-, hk⟩, hx⟩
    rw [Subgroup.mem_bot]
    exact Prod.ext (MonoidHom.mem_ker.mp hx) (Subgroup.mem_bot.mp hk)

/-- In the model the second factor embeds in the quotient `H̄`. -/
theorem mk_prodLift_inr_injective {n : ℕ} (o : TimeOrientation n) (K' : Type) [Group K'] :
    Function.Injective fun k : K' =>
      (((1, k) : timeOrientationPreserving o × K') :
        (timeOrientationPreserving o × K') ⧸ (prodLift o K').N) := by
  intro k₁ k₂ h
  have h' := internal_injective (prodLift o K')
    (MonoidHom.mem_ker.mpr rfl)
    (MonoidHom.mem_ker.mpr rfl) h
  exact congrArg Prod.snd h'

/-- In the model the descended map kills the classes of the second factor, and only those:
the sequence `1 → K' → H̄ → O†` is exact. -/
theorem linearPart_prodLift_eq_one_iff {n : ℕ} (o : TimeOrientation n) (K' : Type) [Group K']
    (x : (timeOrientationPreserving o × K') ⧸ (prodLift o K').N) :
    (prodLift o K').linearPart x = 1 ↔
      ∃ k : K', x = (((1, k) : timeOrientationPreserving o × K') :
        (timeOrientationPreserving o × K') ⧸ (prodLift o K').N) := by
  rw [← MonoidHom.mem_ker, ker_linearPart]
  constructor
  · rintro ⟨⟨y, k⟩, hy, rfl⟩
    have hy1 : y = 1 := MonoidHom.mem_ker.mp hy
    exact ⟨k, by rw [hy1]; rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(1, k), MonoidHom.mem_ker.mpr rfl, rfl⟩

/-- With a second factor of order two the descended map is not injective: the internal symmetry
is seen in the quotient `H̄`. -/
theorem linearPart_prodLift_not_injective {n : ℕ} (o : TimeOrientation n) :
    ¬ Function.Injective (prodLift o ℤˣ).linearPart := by
  intro h
  have h1 : (prodLift o ℤˣ).linearPart
      (((1, -1) : timeOrientationPreserving o × ℤˣ) :
        (timeOrientationPreserving o × ℤˣ) ⧸ (prodLift o ℤˣ).N) = 1 :=
    (linearPart_prodLift_eq_one_iff o ℤˣ _).mpr ⟨-1, rfl⟩
  have h2 := h (h1.trans (map_one _).symm)
  have h3 := mk_prodLift_inr_injective o ℤˣ (h2 : _ = (((1, 1) : timeOrientationPreserving o × ℤˣ) :
        (timeOrientationPreserving o × ℤˣ) ⧸ (prodLift o ℤˣ).N))
  revert h3
  decide

end Minkowski

namespace Minkowski

/-- The Minkowski form in dimension `m + 1` is `v₀²` minus the sum of the squares of the
other coordinates. -/
theorem form_succ (m : ℕ) (v : Space (m + 1)) :
    form (m + 1) v = v 0 * v 0 - ∑ i : Fin m, v i.succ * v i.succ := by
  rw [form_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, one_mul, Fin.val_succ, Nat.add_one_ne_zero, if_false,
    neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- The timelike vectors form an open set. -/
theorem isOpen_timelike (n : ℕ) : IsOpen (timelike n) := by
  have hc : Continuous fun v : Space n => form n v := by
    simp only [form_apply]
    fun_prop
  exact isOpen_lt continuous_const hc

/-- For a timelike `v` whose time coordinate has the sign `s = ±1`, the straight segment
from `s e₀` to `v` consists of timelike vectors. -/
theorem segment_subset_timelike {m : ℕ} {v : Space (m + 1)} (hv : v ∈ timelike (m + 1)) {s : ℝ}
    (hs : s * s = 1) (hsv : 0 < s * v 0) : segment ℝ (s • e₀ m) v ⊆ timelike (m + 1) := by
  rintro w ⟨a, b, ha, hb, hab, rfl⟩
  have hF : 0 < form (m + 1) v := hv
  show 0 < form (m + 1) (a • s • e₀ m + b • v)
  rw [form_succ] at hF ⊢
  have h0 : (a • s • e₀ m + b • v) 0 = a * s + b * v 0 := by simp
  have hi : ∀ i : Fin m, (a • s • e₀ m + b • v) i.succ = b * v i.succ := fun i => by
    simp [Fin.succ_ne_zero]
  simp only [h0, hi]
  have hsum : ∑ i : Fin m, b * v i.succ * (b * v i.succ) =
      b * b * ∑ i : Fin m, v i.succ * v i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1
    nlinarith
  · have h1 : 0 < b * b * (v 0 * v 0 - ∑ i : Fin m, v i.succ * v i.succ) := by positivity
    have h2 : 0 ≤ a * b * (s * v 0) := by positivity
    nlinarith [mul_self_nonneg a]

/-- The past time orientation: the component of `-e₀`. -/
def past (m : ℕ) : TimeOrientation (m + 1) :=
  ⟨connectedComponentIn (timelike (m + 1)) (-e₀ m), -e₀ m, neg_e₀_timelike m, rfl⟩

/-- A timelike vector lies in the component of `s e₀`, where `s = ±1` is the sign of its
time coordinate. -/
theorem mem_connectedComponentIn_timelike {m : ℕ} {v : Space (m + 1)}
    (hv : v ∈ timelike (m + 1)) {s : ℝ} (hs : s * s = 1) (hsv : 0 < s * v 0) :
    v ∈ connectedComponentIn (timelike (m + 1)) (s • e₀ m) :=
  (convex_segment (s • e₀ m) v).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ _ _) (segment_subset_timelike hv hs hsv) (right_mem_segment ℝ _ _)

/-- On a time orientation the time coordinate has a constant sign. -/
theorem time_pos_of_mem {m : ℕ} (o : TimeOrientation (m + 1)) {x y : Space (m + 1)}
    (hx : x ∈ o.1) (hy : y ∈ o.1) (h : 0 < x 0) : 0 < y 0 := by
  obtain ⟨v, hv, hC⟩ := o.2
  have hsub : o.1 ⊆ timelike (m + 1) := hC ▸ connectedComponentIn_subset _ _
  have hpc : IsPreconnected ((fun w : Space (m + 1) => w 0) '' o.1) :=
    (hC ▸ isPreconnected_connectedComponentIn).image _ (continuous_apply 0).continuousOn
  by_contra hy0
  obtain ⟨w, hw, hw0⟩ := hpc.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨not_lt.1 hy0, h.le⟩
  exact time_ne_zero (hsub hw) hw0

/-- The future time orientation is the set of timelike vectors with positive time coordinate
(the future cone). -/
theorem mem_future_iff (m : ℕ) (v : Space (m + 1)) :
    v ∈ (future m).1 ↔ v ∈ timelike (m + 1) ∧ 0 < v 0 := by
  have he : e₀ m ∈ (future m).1 := mem_connectedComponentIn (e₀_timelike m)
  constructor
  · intro hv
    exact ⟨connectedComponentIn_subset _ _ hv,
      time_pos_of_mem (future m) he hv (by simp)⟩
  · rintro ⟨hv, h0⟩
    have := mem_connectedComponentIn_timelike hv (s := 1) (by norm_num) (by simpa using h0)
    rwa [one_smul] at this

/-- The past time orientation is the set of timelike vectors with negative time coordinate (the
past cone). -/
theorem mem_past_iff (m : ℕ) (v : Space (m + 1)) :
    v ∈ (past m).1 ↔ v ∈ timelike (m + 1) ∧ v 0 < 0 := by
  have he : -e₀ m ∈ (past m).1 := mem_connectedComponentIn (neg_e₀_timelike m)
  constructor
  · intro hv
    refine ⟨connectedComponentIn_subset _ _ hv, ?_⟩
    by_contra h0
    have hpos : 0 < v 0 := lt_of_le_of_ne (not_lt.1 h0)
      (Ne.symm (time_ne_zero (connectedComponentIn_subset _ _ hv)))
    have := time_pos_of_mem (past m) hv he hpos
    simp at this
    linarith
  · rintro ⟨hv, h0⟩
    have := mem_connectedComponentIn_timelike hv (s := -1) (by norm_num) (by linarith)
    rwa [neg_one_smul] at this

/-- Every time orientation of Minkowski space of dimension `m + 1` is the future or the past one:
the timelike vectors have no component besides the two cones. -/
theorem timeOrientation_eq_future_or_past (m : ℕ) (o : TimeOrientation (m + 1)) :
    o = future m ∨ o = past m := by
  obtain ⟨C, v, hv, rfl⟩ := o
  rcases lt_or_gt_of_ne (time_ne_zero hv) with h | h
  · right
    refine Subtype.ext ?_
    have := mem_connectedComponentIn_timelike hv (s := -1) (by norm_num) (by linarith)
    rw [neg_one_smul] at this
    exact (connectedComponentIn_eq this).symm
  · left
    refine Subtype.ext ?_
    have := mem_connectedComponentIn_timelike hv (s := 1) (by norm_num) (by simpa using h)
    rw [one_smul] at this
    exact (connectedComponentIn_eq this).symm

/-- The future and the past time orientation are different. -/
theorem future_ne_past (m : ℕ) : future m ≠ past m := fun h => by
  have he : e₀ m ∈ (future m).1 := mem_connectedComponentIn (e₀_timelike m)
  rw [h] at he
  exact not_mem_flip (past m) he (mem_connectedComponentIn (neg_e₀_timelike m))
    (by simp only [Pi.neg_apply])

/-- The source's count: the timelike vectors of Minkowski space of dimension `m + 1` have exactly
two components, so there are exactly two time orientations. -/
theorem card_timeOrientation (m : ℕ) : Nat.card (TimeOrientation (m + 1)) = 2 :=
  Nat.card_eq_two_iff.2 ⟨future m, past m, future_ne_past m,
    Set.eq_univ_of_forall fun o => by
      rcases timeOrientation_eq_future_or_past m o with h | h <;> simp [h]⟩

end Minkowski

/-! ### The orthochronous group, the identity component and the isometry group

A Lorentz matrix is orthochronous exactly when its time-time entry is positive, and this does
not depend on the time orientation; boosts lie in the identity component and the space
reflection does not; the isometry group is the group of all isometries of Minkowski space, its
product is twisted by the action of the Lorentz group on the translations, and its identity
component is its connected component of the identity. -/

namespace Minkowski

/-- The classical criterion: a Lorentz matrix preserves the future time orientation exactly
when its time-time entry `(A e₀)₀ = A₀₀` is positive. -/
theorem mem_orthochronousGroup_future_iff {m : ℕ} (A : lorentzGroup (m + 1)) :
    A ∈ orthochronousGroup (future m) ↔ 0 < (A • e₀ m) 0 := by
  have he : e₀ m ∈ (future m).1 := mem_connectedComponentIn (e₀_timelike m)
  have htl : ∀ (B : lorentzGroup (m + 1)) (w : Space (m + 1)), w ∈ timelike (m + 1) →
      B • w ∈ timelike (m + 1) := fun B w hw => by
    show 0 < form (m + 1) (((B : GL (Fin (m + 1)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ w)
    rw [B.2 w]; exact hw
  have key : ∀ B : lorentzGroup (m + 1), 0 < (B • e₀ m) 0 →
      B • (future m).1 ⊆ (future m).1 := by
    intro B hB
    have hBe : B • e₀ m ∈ (future m).1 :=
      (mem_future_iff m _).mpr ⟨htl B _ (e₀_timelike m), hB⟩
    have hpc : IsPreconnected (B • (future m).1) :=
      isPreconnected_connectedComponentIn.image _
        (continuous_const.matrix_mulVec continuous_id).continuousOn
    have hsub : B • (future m).1 ⊆ timelike (m + 1) := by
      rintro _ ⟨w, hw, rfl⟩
      exact htl B _ (connectedComponentIn_subset _ _ hw)
    have h := hpc.subset_connectedComponentIn (Set.smul_mem_smul_set he) hsub
    rwa [← connectedComponentIn_eq hBe] at h
  constructor
  · intro h
    have h' : A • (future m).1 = (future m).1 := h
    have hmem : A • e₀ m ∈ (future m).1 := by
      rw [← h']; exact Set.smul_mem_smul_set he
    exact ((mem_future_iff m _).mp hmem).2
  · intro hA
    have hinv : 0 < (A⁻¹ • e₀ m) 0 := by
      by_contra hneg
      have ht := htl A⁻¹ _ (e₀_timelike m)
      have hlt : (A⁻¹ • e₀ m) 0 < 0 := lt_of_le_of_ne (not_lt.mp hneg) (time_ne_zero ht)
      have hmem : -(A⁻¹ • e₀ m) ∈ (future m).1 := by
        refine (mem_future_iff m _).mpr ⟨?_, by rw [Pi.neg_apply]; linarith⟩
        show 0 < form (m + 1) (-(A⁻¹ • e₀ m))
        rw [QuadraticMap.map_neg]; exact ht
      have h2 := key A hA (Set.smul_mem_smul_set hmem)
      rw [smul_neg, smul_inv_smul] at h2
      have := ((mem_future_iff m _).mp h2).2
      simp only [Pi.neg_apply, Pi.single_eq_same] at this
      linarith
    show A • (future m).1 = (future m).1
    refine le_antisymm (key A hA) ?_
    have h2 := Set.smul_set_mono (a := A) (key A⁻¹ hinv)
    rwa [smul_inv_smul] at h2

/-- The orthochronous group does not depend on the time orientation chosen. -/
theorem orthochronousGroup_eq {m : ℕ} (o o' : TimeOrientation (m + 1)) :
    orthochronousGroup o = orthochronousGroup o' := by
  have hpast : (past m).1 = -(future m).1 := by
    ext v
    have e : -v ∈ timelike (m + 1) ↔ v ∈ timelike (m + 1) := by
      show 0 < form (m + 1) (-v) ↔ 0 < form (m + 1) v
      rw [QuadraticMap.map_neg]
    rw [Set.mem_neg, mem_past_iff, mem_future_iff, Pi.neg_apply, neg_pos, e]
  have key : orthochronousGroup (past m) = orthochronousGroup (future m) := by
    ext A
    show A • (past m).1 = (past m).1 ↔ A • (future m).1 = (future m).1
    rw [hpast, Set.smul_set_neg, neg_inj]
  rcases timeOrientation_eq_future_or_past m o with rfl | rfl <;>
    rcases timeOrientation_eq_future_or_past m o' with rfl | rfl
  · rfl
  · exact key.symm
  · exact key
  · rfl

/-- The boost of rapidity `t` in the plane: the hyperbolic rotation
`(x₀, x₁) ↦ (x₀ cosh t + x₁ sinh t, x₀ sinh t + x₁ cosh t)`. -/
def boost (t : ℝ) : lorentzGroup 2 :=
  ⟨⟨!![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t],
    !![Real.cosh t, -Real.sinh t; -Real.sinh t, Real.cosh t],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.cosh_sq t],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.cosh_sq t]⟩,
    fun v => by
      simp only [form_apply, Fin.sum_univ_two, mulVec, dotProduct]
      simp
      nlinarith [Real.cosh_sq t]⟩


/-- A boost moves the unit time vector: `B(t) e₀ = (cosh t, sinh t)`. -/
theorem boost_smul_e₀ (t : ℝ) : boost t • e₀ 1 = ![Real.cosh t, Real.sinh t] := by
  show !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t] *ᵥ (Pi.single 0 1) = _
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Nontrivial members: a translation followed by a boost lies in the identity component of the
isometry group. -/
theorem inl_mul_inr_boost_mem_identityComponent (v : Space 2) (t : ℝ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd v) * SemidirectProduct.inr (boost t) :
      IsometryGroup 2) ∈ identityComponent 2 := by
  rw [identityComponent, Subgroup.mem_comap, map_mul, SemidirectProduct.rightHom_inl,
    SemidirectProduct.rightHom_inr, one_mul]
  show boost t ∈ connectedComponent (1 : lorentzGroup 2)
  have hzero : boost 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    show !![Real.cosh 0, Real.sinh 0; Real.sinh 0, Real.cosh 0] = (1 : Matrix (Fin 2) (Fin 2) ℝ)
    simp only [Real.cosh_zero, Real.sinh_zero]
    exact one_fin_two.symm
  have hcont : Continuous boost := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        first | exact Real.continuous_cosh | exact Real.continuous_sinh
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        first | exact Real.continuous_cosh | exact Real.continuous_sinh.neg
  have h := hcont.image_connectedComponent_subset (0 : ℝ)
  rw [hzero, PreconnectedSpace.connectedComponent_eq_univ] at h
  exact h ⟨t, Set.mem_univ _, rfl⟩


/-- The reflection of the space axis of the plane, `diag(1, -1)`. -/
def spaceReflection : lorentzGroup 2 :=
  ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    fun v => by
      simp only [form_apply, Fin.sum_univ_two, mulVec, dotProduct]
      simp⟩

/-- The identity component of the isometry group excludes the space reflection, with any
translation part: the determinant of the linear part is positive on it. -/
theorem inl_mul_inr_spaceReflection_not_mem_identityComponent (v : Space 2) :
    (SemidirectProduct.inl (Multiplicative.ofAdd v) * SemidirectProduct.inr spaceReflection :
      IsometryGroup 2) ∉ identityComponent 2 := by
  rw [identityComponent, Subgroup.mem_comap, map_mul, SemidirectProduct.rightHom_inl,
    SemidirectProduct.rightHom_inr, one_mul]
  intro h
  have hdet : ((spaceReflection : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    show (!![(1 : ℝ), 0; 0, -1]).det = -1
    simp only [det_fin_two_of, mul_neg, mul_one, mul_zero, sub_zero]
  have hcont : Continuous fun B : lorentzGroup 2 =>
      ((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_det
  have hpc : IsPreconnected ((fun B : lorentzGroup 2 =>
      ((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det) '' connectedComponent 1) :=
    isPreconnected_connectedComponent.image _ hcont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc
      ((spaceReflection : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det
      (((1 : lorentzGroup 2) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    ⟨by rw [hdet]; norm_num,
      by simp only [OneMemClass.coe_one, Units.val_one, det_one, zero_le_one]⟩
  obtain ⟨B, -, hB⟩ := hpc.Icc_subset ⟨spaceReflection, h, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩ h0
  exact (Matrix.GeneralLinearGroup.det (B : GL (Fin 2) ℝ)).ne_zero hB


/-- The identity component of the isometry group is its connected component of the identity,
for the topology of `ℝⁿ × O(1, n - 1)`. -/
theorem identityComponent_eq_connectedComponentOfOne (n : ℕ) :
    identityComponent n = Subgroup.connectedComponentOfOne (IsometryGroup n) := by
  have hi : Topology.IsInducing fun g : IsometryGroup n => (g.left.toAdd, g.right) := ⟨rfl⟩
  have hr : Continuous fun g : IsometryGroup n => g.right := continuous_snd.comp hi.continuous
  have hinl : Continuous fun v : Space n =>
      (SemidirectProduct.inl (Multiplicative.ofAdd v) : IsometryGroup n) :=
    hi.continuous_iff.mpr (continuous_id.prodMk continuous_const)
  have hinr : Continuous fun A : lorentzGroup n => (SemidirectProduct.inr A : IsometryGroup n) :=
    hi.continuous_iff.mpr (continuous_const.prodMk continuous_id)
  ext g
  constructor
  · intro hg
    have h1 : SemidirectProduct.inl g.left ∈
        Subgroup.connectedComponentOfOne (IsometryGroup n) := by
      have := hinl.image_connectedComponent_subset (0 : Space n)
      rw [PreconnectedSpace.connectedComponent_eq_univ, ofAdd_zero, map_one] at this
      exact this ⟨g.left.toAdd, Set.mem_univ _, rfl⟩
    have h2 : SemidirectProduct.inr g.right ∈
        Subgroup.connectedComponentOfOne (IsometryGroup n) := by
      have := hinr.image_connectedComponent_subset (1 : lorentzGroup n)
      rw [map_one] at this
      exact this ⟨g.right, hg, rfl⟩
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    exact mul_mem h1 h2
  · intro hg
    exact hr.image_connectedComponent_subset (1 : IsometryGroup n) ⟨g, hg, rfl⟩

/-- The space reflection is orthochronous, although it is not in the identity component. -/
theorem spaceReflection_mem_orthochronousGroup :
    spaceReflection ∈ orthochronousGroup (future 1) := by
  rw [mem_orthochronousGroup_future_iff]
  show 0 < (!![(1 : ℝ), 0; 0, -1] *ᵥ (Pi.single 0 1 : Fin 2 → ℝ)) 0
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The isometry `(v, A)` acts on Minkowski space by `x ↦ A x + v`. -/
theorem isometryGroup_smul {n : ℕ} (g : IsometryGroup n) (x : Space n) :
    g • x = ((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + g.left.toAdd := rfl

/-- The isometry group is the group of all isometries of Minkowski space: a map of `ℝⁿ` onto
itself preserves the interval exactly when it is the action of a group element, which is then
unique. -/
theorem surjective_isometry_iff_existsUnique_smul (n : ℕ) (f : Space n → Space n) :
    (Function.Surjective f ∧ ∀ x y, form n (f x - f y) = form n (x - y)) ↔
      ∃! g : IsometryGroup n, ∀ x, g • x = f x := by
  have two_mul_pairing : ∀ x y : Space n,
      2 * pairing n x y = form n x + form n y - form n (x - y) := fun x y => by
    have hc : pairing n y x = pairing n x y := by
      simp only [pairing, toLinearMap₂'_apply', dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [form, LinearMap.BilinMap.toQuadraticMap_apply, map_sub, LinearMap.sub_apply]
    rw [hc]
    ring
  have eq_zero_of_pairing_eq_zero : ∀ v : Space n, (∀ w, pairing n v w = 0) → v = 0 := by
    intro v h
    funext i
    have hi := h (Pi.single i 1)
    simp only [pairing, toLinearMap₂'_apply', dotProduct, mulVec_diagonal] at hi
    rw [Finset.sum_eq_single i] at hi
    · rw [Pi.single_eq_same, mul_one] at hi
      have hε : (if (i : ℕ) = 0 then (1 : ℝ) else -1) ≠ 0 := by
        split_ifs <;> norm_num
      exact (mul_eq_zero.mp hi).resolve_right hε
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  have eq_of_smul_eq : ∀ g g' : IsometryGroup n, (∀ x : Space n, g • x = g' • x) → g = g' := by
    intro g g' h
    have hl : g.left = g'.left := by
      have h0 := h 0
      rw [isometryGroup_smul, isometryGroup_smul, mulVec_zero, mulVec_zero, zero_add,
        zero_add] at h0
      exact Multiplicative.toAdd.injective h0
    have hr : ((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        ((g'.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
      have hx := h x
      rw [isometryGroup_smul, isometryGroup_smul, hl] at hx
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
      exact add_right_cancel hx
    exact SemidirectProduct.ext hl (Subtype.ext (Units.ext hr))
  constructor
  · rintro ⟨hs, hq⟩
    obtain ⟨L, hLdef⟩ : ∃ L : Space n → Space n, ∀ x, L x = f x - f 0 := ⟨_, fun _ => rfl⟩
    have hLsurj : Function.Surjective L := fun w => by
      obtain ⟨z, hz⟩ := hs (w + f 0)
      exact ⟨z, by rw [hLdef, hz, add_sub_cancel_right]⟩
    have hLq : ∀ x, form n (L x) = form n x := fun x => by
      rw [hLdef, hq, sub_zero]
    have hLd : ∀ x y, form n (L x - L y) = form n (x - y) := fun x y => by
      rw [hLdef, hLdef, sub_sub_sub_cancel_right]
      exact hq x y
    have hLp : ∀ x y, pairing n (L x) (L y) = pairing n x y := fun x y => by
      have h1 := two_mul_pairing (L x) (L y)
      rw [hLq, hLq, hLd, ← two_mul_pairing x y] at h1
      linarith
    have hLadd : ∀ x y, L (x + y) = L x + L y := fun x y => by
      rw [← sub_eq_zero]
      refine eq_zero_of_pairing_eq_zero _ fun w => ?_
      obtain ⟨z, rfl⟩ := hLsurj w
      rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hLp, hLp, hLp, map_add,
        LinearMap.add_apply, sub_self]
    have hLsmul : ∀ (c : ℝ) x, L (c • x) = c • L x := fun c x => by
      rw [← sub_eq_zero]
      refine eq_zero_of_pairing_eq_zero _ fun w => ?_
      obtain ⟨z, rfl⟩ := hLsurj w
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hLp, hLp, map_smul,
        LinearMap.smul_apply, sub_self]
    have hLinj : Function.Injective L := fun x y hxy => by
      rw [← sub_eq_zero]
      refine eq_zero_of_pairing_eq_zero _ fun w => ?_
      rw [← hLp (x - y) w, show L (x - y) = L x - L y by
        rw [sub_eq_add_neg, hLadd, ← neg_one_smul ℝ y, hLsmul, neg_one_smul, ← sub_eq_add_neg],
        hxy, sub_self, map_zero, LinearMap.zero_apply]
    obtain ⟨e, he⟩ : ∃ e : Space n ≃ₗ[ℝ] Space n, ∀ x, e x = L x :=
      ⟨LinearEquiv.ofBijective ⟨⟨L, hLadd⟩, hLsmul⟩ ⟨hLinj, hLsurj⟩, fun _ => rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : GL (Fin n) ℝ, ∀ v, (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = L v :=
      ⟨⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
        by rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id],
        by rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]⟩,
        fun v => (LinearMap.toMatrix'_mulVec _ v).trans (he v)⟩
    have hAmem : A ∈ lorentzGroup n := fun v => by rw [hA]; exact hLq v
    have hg : ∀ x, (⟨Multiplicative.ofAdd (f 0), ⟨A, hAmem⟩⟩ : IsometryGroup n) • x = f x :=
      fun x => by
        rw [isometryGroup_smul]
        show (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + f 0 = f x
        rw [hA, hLdef, sub_add_cancel]
    exact ⟨_, hg, fun g' hg' => eq_of_smul_eq _ _ fun x => (hg' x).trans (hg x).symm⟩
  · rintro ⟨g, hg, -⟩
    refine ⟨fun y => ⟨g⁻¹ • y, by rw [← hg, smul_inv_smul]⟩, fun x y => ?_⟩
    rw [← hg, ← hg, isometryGroup_smul, isometryGroup_smul, add_sub_add_right_eq_sub,
      ← mulVec_sub]
    exact g.right.2 (x - y)

/-- The product is twisted: conjugation by a Lorentz transformation `A` carries the translation
by `v` to the translation by `A v`. -/
theorem inr_mul_inl_mul_inr_inv {n : ℕ} (A : lorentzGroup n) (v : Space n) :
    (SemidirectProduct.inr A * SemidirectProduct.inl (Multiplicative.ofAdd v) *
      SemidirectProduct.inr A⁻¹ : IsometryGroup n) =
      SemidirectProduct.inl (Multiplicative.ofAdd (A • v)) :=
  (SemidirectProduct.inl_aut A (Multiplicative.ofAdd v)).symm

/-- A value of the twisted product: the translation part of `(0, T) (e₀, 1)`, for the time
reversal `T`, is `T e₀ = -e₀`, not `e₀` as in the direct product. -/
theorem left_inr_timeReversal_mul_inl_e₀ :
    (SemidirectProduct.inr (timeReversal 1) *
      SemidirectProduct.inl (Multiplicative.ofAdd (e₀ 1)) : IsometryGroup 2).left.toAdd 0 = -1 := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, one_mul]
  show (diagonal (fun i : Fin (1 + 1) => if (i : ℕ) = 0 then (-1 : ℝ) else 1) *ᵥ e₀ 1) 0 = -1
  simp only [Fin.val_eq_zero_iff, mulVec_diagonal, ↓reduceIte, Pi.single_eq_same, mul_one]

/-- The boost with `cosh = 5/4` and `sinh = 3/4`: the matrix `(5/4, 3/4; 3/4, 5/4)`, with inverse
`(5/4, -3/4; -3/4, 5/4)`. -/
def rationalBoost : lorentzGroup 2 :=
  ⟨⟨!![5 / 4, 3 / 4; 3 / 4, 5 / 4], !![5 / 4, -3 / 4; -3 / 4, 5 / 4],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    fun v => by
      simp only [form_apply, Fin.sum_univ_two, mulVec, dotProduct]
      simp
      ring⟩

/-- The inverse of the matrix of the rational boost. -/
@[simp]
theorem coe_rationalBoost_inv :
    ((rationalBoost : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![5 / 4, -3 / 4; -3 / 4, 5 / 4] :=
  (Matrix.coe_units_inv (rationalBoost : GL (Fin 2) ℝ)).symm

/-- A value of the twisted product that tells the action of the Lorentz group on the translations
from the contragredient one: the translation part of `(0, B) (e₀, 1)`, for the boost `B` with
`cosh = 5/4` and `sinh = 3/4`, is `B e₀ = (5/4, 3/4)`; were `B` to act by `v ↦ v B⁻¹`, the inverse
transpose, it would be `(5/4, -3/4)`. -/
theorem left_inr_rationalBoost_mul_inl :
    (SemidirectProduct.inr rationalBoost * SemidirectProduct.inl (Multiplicative.ofAdd ![1, 0]) :
      IsometryGroup 2).left.toAdd = ![5 / 4, 3 / 4] := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, one_mul]
  show (!![5 / 4, 3 / 4; 3 / 4, 5 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![5 / 4, 3 / 4]
  simp only [cons_mulVec, cons_dotProduct, dotProduct_of_isEmpty, add_zero, empty_mulVec,
    head_cons, tail_cons, mul_one, mul_zero]

/-- The action of a boost on the translation `e₀`: `B(t) e₀ = (cosh t, sinh t)`; for the
contragredient action the second coordinate would be `-sinh t`. -/
theorem lorentzAction_boost_e₀ (t : ℝ) :
    lorentzAction 2 (boost t) (Multiplicative.ofAdd (e₀ 1)) =
      Multiplicative.ofAdd ![Real.cosh t, Real.sinh t] :=
  congrArg Multiplicative.ofAdd (boost_smul_e₀ t)

/-- What preserving the time orientation means for an isometry of spacetime: it carries the
chosen cone of timelike directions at each point `x` onto the chosen cone at the image of `x`. -/
theorem mem_timeOrientationPreserving_iff_image {n : ℕ} (o : TimeOrientation n)
    (g : IsometryGroup n) (x : Space n) :
    g ∈ timeOrientationPreserving o ↔ (fun y => g • (x + y) - g • x) '' o.1 = o.1 := by
  have h : (fun y => g • (x + y) - g • x) =
      fun y => ((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y := by
    funext y
    rw [isometryGroup_smul, isometryGroup_smul, mulVec_add]
    abel
  rw [h]
  exact Iff.rfl

/-- Every translation preserves the time orientation. -/
theorem inl_mem_timeOrientationPreserving {n : ℕ} (o : TimeOrientation n) (v : Space n) :
    (SemidirectProduct.inl (Multiplicative.ofAdd v) : IsometryGroup n) ∈
      timeOrientationPreserving o := by
  rw [timeOrientationPreserving, Subgroup.mem_comap, SemidirectProduct.rightHom_inl]
  exact one_mem _

/-- Non-members: the time reversal followed by any translation is an isometry that preserves no
time orientation. -/
theorem inl_mul_inr_timeReversal_not_mem_timeOrientationPreserving (m : ℕ)
    (o : TimeOrientation (m + 1)) (v : Space (m + 1)) :
    (SemidirectProduct.inl (Multiplicative.ofAdd v) * SemidirectProduct.inr (timeReversal m) :
      IsometryGroup (m + 1)) ∉ timeOrientationPreserving o := by
  rw [timeOrientationPreserving, Subgroup.mem_comap, map_mul, SemidirectProduct.rightHom_inl,
    SemidirectProduct.rightHom_inr, one_mul]
  exact timeReversal_not_mem_orthochronous m o

/-- The inclusion of the identity component `(I_{1,n-1})₀` into `I†(o)` is relativistically
invariant. -/
theorem isRelativisticallyInvariant_inclusion {n : ℕ} (o : TimeOrientation n) :
    IsRelativisticallyInvariant
      (Subgroup.inclusion (identityComponent_le_timeOrientationPreserving o)) := by
  intro g hg
  exact ⟨⟨g, identityComponent_le_timeOrientationPreserving o hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩

/-- Relativistic invariance does not ask for surjectivity: in dimension two the inclusion of the
identity component, which is invariant, misses the space reflection. -/
theorem inclusion_identityComponent_not_surjective :
    ¬ Function.Surjective
      (Subgroup.inclusion (identityComponent_le_timeOrientationPreserving (future 1))) := by
  intro h
  have hmem : (SemidirectProduct.inr spaceReflection : IsometryGroup 2) ∈
      timeOrientationPreserving (future 1) := by
    rw [timeOrientationPreserving, Subgroup.mem_comap, SemidirectProduct.rightHom_inr]
    exact spaceReflection_mem_orthochronousGroup
  obtain ⟨x, hx⟩ := h ⟨_, hmem⟩
  have hx' : (x : IsometryGroup 2) = SemidirectProduct.inr spaceReflection :=
    congrArg Subtype.val hx
  have hx2 := x.2
  rw [hx'] at hx2
  have h0 := inl_mul_inr_spaceReflection_not_mem_identityComponent 0
  rw [ofAdd_zero, map_one, one_mul] at h0
  exact h0 hx2

/-- The translations, as a homomorphism into `I†(o)`. -/
def translationHom {n : ℕ} (o : TimeOrientation n) :
    Multiplicative (Space n) →* timeOrientationPreserving o :=
  (SemidirectProduct.inl : Multiplicative (Space n) →* IsometryGroup n).codRestrict _ fun v => by
    rw [timeOrientationPreserving, Subgroup.mem_comap, SemidirectProduct.rightHom_inl]
    exact one_mem _

/-- Containing the translations is not enough for relativistic invariance: the image of the
translations misses the boosts. -/
theorem not_isRelativisticallyInvariant_translationHom :
    ¬ IsRelativisticallyInvariant (translationHom (future 1)) := by
  intro h
  have hb : (SemidirectProduct.inr (boost 1) : IsometryGroup 2) ∈ identityComponent 2 := by
    have h0 := inl_mul_inr_boost_mem_identityComponent 0 1
    rwa [ofAdd_zero, map_one, one_mul] at h0
  obtain ⟨_, ⟨v, rfl⟩, hx⟩ := h hb
  have h1 := congrArg SemidirectProduct.right hx
  rw [SemidirectProduct.right_inr] at h1
  have h1' : boost 1 = 1 := h1.symm
  have h2 := congrArg (fun A : lorentzGroup 2 => (A • e₀ 1) 1) h1'
  simp only [boost_smul_e₀, one_smul, cons_val_one, cons_val_fin_one, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne] at h2
  exact one_ne_zero (Real.sinh_eq_zero.mp h2)

/-- The stabiliser of the origin, as a homomorphism into `I†(o)`: the orthochronous Lorentz
matrix `A` goes to the isometry `x ↦ A x`. -/
def stabiliserHom {n : ℕ} (o : TimeOrientation n) :
    orthochronousGroup o →* timeOrientationPreserving o :=
  ((SemidirectProduct.inr : lorentzGroup n →* IsometryGroup n).comp
    (orthochronousGroup o).subtype).codRestrict _ fun A => by
      rw [timeOrientationPreserving, Subgroup.mem_comap, MonoidHom.comp_apply,
        SemidirectProduct.rightHom_inr]
      exact A.2

/-- Having every orthochronous linear part in the image is not enough for relativistic
invariance: the stabiliser of the origin misses the translations. -/
theorem not_isRelativisticallyInvariant_stabiliserHom :
    ¬ IsRelativisticallyInvariant (stabiliserHom (future 1)) := by
  intro h
  have ht : (SemidirectProduct.inl (Multiplicative.ofAdd (e₀ 1)) : IsometryGroup 2) ∈
      identityComponent 2 := by
    rw [identityComponent, Subgroup.mem_comap, SemidirectProduct.rightHom_inl]
    exact one_mem _
  obtain ⟨_, ⟨A, rfl⟩, hx⟩ := h ht
  have h1 := congrArg (fun g : IsometryGroup 2 => Multiplicative.toAdd g.left 0) hx
  simp [stabiliserHom] at h1

/-- For a relativistically invariant `ρ`, the linear parts of the image contain the identity
component of the Lorentz group. -/
theorem connectedComponentOfOne_le_range_of_isRelativisticallyInvariant {n : ℕ} {H : Type*}
    [Group H] {o : TimeOrientation n} {ρ : H →* timeOrientationPreserving o}
    (hρ : IsRelativisticallyInvariant ρ) :
    Subgroup.connectedComponentOfOne (lorentzGroup n) ≤
      (SemidirectProduct.rightHom.comp ((timeOrientationPreserving o).subtype.comp ρ)).range := by
  intro A hA
  have hmem : (SemidirectProduct.inr A : IsometryGroup n) ∈ identityComponent n := by
    rw [identityComponent, Subgroup.mem_comap, SemidirectProduct.rightHom_inr]; exact hA
  obtain ⟨_, ⟨h, rfl⟩, hx⟩ := hρ hmem
  exact ⟨h, by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hx, SemidirectProduct.rightHom_inr]⟩

end Minkowski

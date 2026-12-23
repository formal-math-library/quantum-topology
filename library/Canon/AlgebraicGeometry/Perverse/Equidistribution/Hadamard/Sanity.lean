import Canon.AlgebraicGeometry.Perverse.Equidistribution.Hadamard
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ZMod

universe u v

open MeasureTheory

noncomputable section

namespace MeasureTheory.Measure

instance : MeasurableSpace (Multiplicative ℤ) := ⊤

instance : MeasurableSingletonClass (Multiplicative ℤ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The character `n ↦ iⁿ` of `ℤ` as a representation on `ℂ`. -/
def charI : Representation ℂ (Multiplicative ℤ) ℂ where
  toFun n := (Complex.I ^ Multiplicative.toAdd n) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [zpow_add₀ Complex.I_ne_zero, mul_comm]

/-- The Fourier–Laplace transform of `δ_1` on `ℤ` at `n ↦ iⁿ` is `Tr(i) = i`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplace_dirac_charI :
    (dirac (Multiplicative.ofAdd (1 : ℤ))).fourierLaplace charI = Complex.I := by
  rw [fourierLaplace, integral_dirac]
  show LinearMap.trace ℂ ℂ ((Complex.I ^ (1 : ℤ)) • LinearMap.id) = Complex.I
  rw [map_smul, LinearMap.trace_id]
  simp

/-- At the trivial representation on `V` the transform is `μ(G) · dim V`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplace_trivial {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    μ.fourierLaplace (Representation.trivial ℂ G V) = μ.real Set.univ * Module.finrank ℂ V := by
  rw [fourierLaplace]
  simp [Representation.trivial, LinearMap.trace_one, integral_const]

/-- For a probability measure, the transform at the virtual representation `ℂ² - ℂ` (trivial
actions) is `2 - 1 = 1`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplaceVirtual_trivial {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] :
    μ.fourierLaplaceVirtual (Representation.trivial ℂ G (Fin 2 → ℂ))
      (Representation.trivial ℂ G ℂ) = 1 := by
  rw [fourierLaplaceVirtual, fourierLaplace_trivial, fourierLaplace_trivial]
  simp
  norm_num

/-- Positivity: for `μ` positive of finite mass and `p` unitary, `μ̂(p ⊗ p̄)` is real and `≥ 0`
(for unitary `p`, `p̄ ≅ p^∨ = p.dual`; the integrand is `Tr p(g) · Tr p(g⁻¹) = |Tr p(g)|²`).
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplace_tprod_dual_nonneg {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (p : Representation ℂ G V) (hp : ∀ g v w, inner ℂ (p g v) (p g w) = inner ℂ v w) :
    (μ.fourierLaplace (p.tprod p.dual)).im = 0 ∧
      0 ≤ (μ.fourierLaplace (p.tprod p.dual)).re := by
  have hadj : ∀ g, p g⁻¹ = LinearMap.adjoint (p g) := by
    intro g
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    rw [← hp g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have htr : ∀ g, LinearMap.trace ℂ V (p g⁻¹) = starRingEnd ℂ (LinearMap.trace ℂ V (p g)) := by
    intro g
    let b := stdOrthonormalBasis ℂ V
    rw [hadj, LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b,
      _root_.map_sum (starRingEnd ℂ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.adjoint_inner_right, inner_conj_symm]
  have hf : ∀ g, LinearMap.trace ℂ (TensorProduct ℂ V (Module.Dual ℂ V)) ((p.tprod p.dual) g) =
      ((‖LinearMap.trace ℂ V (p g)‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [Representation.tprod_apply, LinearMap.trace_tensorProduct', Representation.dual_apply,
      LinearMap.trace_transpose', htr, Complex.mul_conj']
    push_cast; rfl
  unfold fourierLaplace
  simp_rw [hf]
  rw [_root_.integral_complex_ofReal]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]; exact integral_nonneg fun _ => by positivity⟩

instance : MeasurableSpace (ConjClasses (Multiplicative ℤ)) := ⊤

instance : MeasurableSingletonClass (ConjClasses (Multiplicative ℤ)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The class character of the trivial representation on `V` is the constant `dim V`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem classCharacter_trivial {G : Type*} [Group G] (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    (Representation.trivial ℂ G V).classCharacter = fun _ => (Module.finrank ℂ V : ℂ) := by
  funext x
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
  show LinearMap.trace ℂ V _ = _
  simp [Representation.trivial, LinearMap.trace_one]

/-- The class transform of the pushforward of `δ_1` to `ConjClasses ℤ` at `n ↦ iⁿ` agrees with
the transform of `δ_1` on `ℤ` (both are `Tr(i) = i`).
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplaceClass_map_dirac_charI :
    ((dirac (Multiplicative.ofAdd (1 : ℤ))).map ConjClasses.mk).fourierLaplaceClass charI =
      (dirac (Multiplicative.ofAdd (1 : ℤ))).fourierLaplace charI := by
  unfold fourierLaplaceClass fourierLaplace
  rw [map_dirac' measurable_from_top, integral_dirac, integral_dirac]
  rfl

/-- For a probability measure on `ConjClasses G`, the class transform at the virtual
representation `ℂ² - ℂ` (trivial actions) is `2 - 1 = 1`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplaceClassVirtual_trivial {G : Type*} [Group G]
    [MeasurableSpace (ConjClasses G)] (ν : Measure (ConjClasses G)) [IsProbabilityMeasure ν] :
    ν.fourierLaplaceClassVirtual (Representation.trivial ℂ G (Fin 2 → ℂ))
      (Representation.trivial ℂ G ℂ) = 1 := by
  unfold fourierLaplaceClassVirtual fourierLaplaceClass
  rw [classCharacter_trivial, classCharacter_trivial, integral_const, integral_const]
  simp
  norm_num

/-- At `δ_1` on `ℤ`, the transform at the virtual representation `(n ↦ iⁿ) - ℂ` (trivial action)
is `i - 1`: it sees the action of `ρ₁`, not only `dim ρ₁ - dim ρ₂`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplaceVirtual_dirac_charI_trivial :
    (dirac (Multiplicative.ofAdd (1 : ℤ))).fourierLaplaceVirtual charI
      (Representation.trivial ℂ _ ℂ) = Complex.I - 1 := by
  rw [fourierLaplaceVirtual, fourierLaplace_dirac_charI, fourierLaplace_trivial]
  simp

/-- The class transform of the pushforward of `δ_1` to `ConjClasses ℤ` at the virtual
representation `(n ↦ iⁿ) - ℂ` (trivial action) is `i - 1`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplaceClassVirtual_map_dirac_charI_trivial :
    ((dirac (Multiplicative.ofAdd (1 : ℤ))).map ConjClasses.mk).fourierLaplaceClassVirtual charI
      (Representation.trivial ℂ _ ℂ) = Complex.I - 1 := by
  rw [fourierLaplaceClassVirtual, fourierLaplaceClass_map_dirac_charI, fourierLaplace_dirac_charI,
    fourierLaplaceClass, classCharacter_trivial, integral_const, map_dirac' measurable_from_top]
  simp

end MeasureTheory.Measure

namespace ConjClasses

/-- In the non-abelian `S₃`, the class of a transposition squares to the class of `1`; and the
`0`-th power of every conjugacy class is the class of `1`.
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
theorem npow_two_swap_and_npow_zero :
    npow 2 (ConjClasses.mk (Equiv.swap (0 : Fin 3) 1)) = ConjClasses.mk 1 ∧
      ∀ x : ConjClasses (Equiv.Perm (Fin 3)), npow 0 x = ConjClasses.mk 1 := by
  refine ⟨?_, fun x => ?_⟩
  · show ConjClasses.mk (Equiv.swap (0 : Fin 3) 1 ^ 2) = _
    rw [sq, Equiv.swap_mul_self]
  · obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    show ConjClasses.mk (g ^ 0) = _
    rw [pow_zero]

end ConjClasses

namespace EquidistributionDatum

/-- The data (2.1.1) on `G = ℤ × ZMod 2` (discrete), `deg = fst`, `G° = 0 × ZMod 2`,
`q = 2`, `S = ℕ`, `x_n` the class of `(d n, 1)`. -/
def ofDegrees (d : ℕ → ℤ) :
    EquidistributionDatum.{0, 0} (Multiplicative ℤ × Multiplicative (ZMod 2)) where
  deg := MonoidHom.fst _ _
  surjective_deg := Prod.fst_surjective
  isOpen_ker := isOpen_discrete _
  isCompact_ker := by
    refine ((Set.finite_range fun a : Multiplicative (ZMod 2) =>
      ((1 : Multiplicative ℤ), a)).subset ?_).isCompact
    rintro ⟨g, a⟩ hg
    exact ⟨a, by rw [show g = 1 from MonoidHom.mem_ker.mp hg]⟩
  q := 2
  one_lt_q := one_lt_two
  S := ℕ
  countable_S := inferInstance
  infinite_S := inferInstance
  x n := ConjClasses.mk (Multiplicative.ofAdd (d n), Multiplicative.ofAdd 1)

/-- For `x_n` of degree `n + 1` and `q = 2`: `N_2 = ω_{-1}(x_2) = 2³ = 8`.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem absNorm_ofDegrees_succ : (ofDegrees fun n => (n : ℤ) + 1).absNorm (2 : ℕ) = 8 := by
  show (2 : ℝ) ^ (((2 : ℕ) : ℤ) + 1) = 8
  norm_num

/-- Hypothesis (A) holds on an abelian `G`: the centre is `G` and maps onto `ℤ`.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem hypothesisA_ofDegrees (d : ℕ → ℤ) : (ofDegrees d).HypothesisA := by
  unfold HypothesisA
  rw [Subgroup.center_eq_top, Subgroup.map_top_of_surjective _ (ofDegrees d).surjective_deg]
  infer_instance

/-- The non-abelian group `ZMod 3 ⋊ ℤ`, `ℤ` acting on `ZMod 3` by inversion. -/
abbrev ZMod3InvSdp :=
  Multiplicative (ZMod 3) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ

instance : TopologicalSpace ZMod3InvSdp := ⊥

instance : DiscreteTopology ZMod3InvSdp := ⟨rfl⟩

/-- The data (2.1.1) on `G = ZMod 3 ⋊ ℤ` (discrete), `deg` the projection to `ℤ`,
`G° = ZMod 3` (finite), `q = 2`, `S = ℕ`, every `x_n` the class of `(0, 1)`. -/
def zmod3InvSdp : EquidistributionDatum.{0, 0} ZMod3InvSdp where
  deg := SemidirectProduct.rightHom
  surjective_deg := SemidirectProduct.rightHom_surjective
  isOpen_ker := isOpen_discrete _
  isCompact_ker := by
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.coe_range]
    exact (Set.finite_range _).isCompact
  q := 2
  one_lt_q := one_lt_two
  S := ℕ
  countable_S := inferInstance
  infinite_S := inferInstance
  x _ := ConjClasses.mk (SemidirectProduct.inr (Multiplicative.ofAdd 1))

/-- Hypothesis (A) holds on the non-abelian `ZMod 3 ⋊ ℤ` (`ℤ` acting by inversion), although the
centre does not map onto `Γ`: its image is `2ℤ`, of index `2` (an element of odd degree inverts
`ZMod 3`, so it is not central).
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem hypothesisA_zmod3InvSdp :
    zmod3InvSdp.HypothesisA ∧ (Subgroup.center ZMod3InvSdp).map zmod3InvSdp.deg ≠ ⊤ := by
  have hinv : (MulEquiv.inv (Multiplicative (ZMod 3))) ^ 2 = 1 :=
    MulEquiv.ext fun a => inv_inv a
  refine ⟨?_, fun htop => ?_⟩
  · have hK : (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ))).FiniteIndex :=
      ⟨by rw [AddSubgroup.index_toSubgroup, Int.index_zmultiples]; decide⟩
    refine Subgroup.finiteIndex_of_le (H := AddSubgroup.toSubgroup (AddSubgroup.zmultiples 2)) ?_
    rintro x hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((Multiplicative.mem_toSubgroup _ _).mp hx)
    refine ⟨SemidirectProduct.inr x, Subgroup.mem_center_iff.mpr fun h => ?_,
      SemidirectProduct.rightHom_inr x⟩
    have hφ : zpowersHom _ (MulEquiv.inv (Multiplicative (ZMod 3))) x = 1 := by
      rw [zpowersHom_apply, ← hk, smul_eq_mul, mul_comm, zpow_mul, zpow_ofNat, hinv, one_zpow]
    ext
    · simp [hφ]
    · simp [add_comm]
  · obtain ⟨g, hg, hdeg⟩ := (Subgroup.eq_top_iff' _).mp htop (Multiplicative.ofAdd 1)
    have hr : g.right = Multiplicative.ofAdd 1 := hdeg
    have h := congrArg SemidirectProduct.left
      (Subgroup.mem_center_iff.mp hg (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, hr, zpowersHom_apply, toAdd_ofAdd,
      zpow_one, MulEquiv.inv_apply] at h
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h'
    revert h'
    generalize Multiplicative.toAdd g.left = a
    decide +revert

open AlgebraicGeometry CategoryTheory in
/-- (2.1.3), its `N_v` part: on the instance `ofScheme` (`q = |k|`, `S` the closed
points, `x_v` of degree `deg v`), `N_v = ω_{-1}(x_v) = |k|^{deg v}`.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem absNorm_ofScheme {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {k : Type u} [Field k] [Fintype k] {X₀ : Scheme.{u}} (s : X₀ ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [Countable (closedPoints X₀)]
    [Infinite (closedPoints X₀)] (deg : G →* Multiplicative ℤ) (h₁ : Function.Surjective deg)
    (h₂ : IsOpen (deg.ker : Set G)) (h₃ : IsCompact (deg.ker : Set G))
    (x : ∀ v : closedPoints X₀, deg.conjClassesOfDegree (s.residueDegree v))
    (v : closedPoints X₀) :
    (ofScheme s deg h₁ h₂ h₃ x).absNorm v = (Fintype.card k : ℝ) ^ (s.residueDegree v : ℤ) := by
  obtain ⟨g, hg, hgx⟩ := (x v).2
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hg
  show (Fintype.card k : ℝ) ^ (Multiplicative.toAdd (ConjClasses.mkEquiv.symm
    (ConjClasses.map deg (x v).1))) = _
  rw [← hgx]
  show _ ^ (Multiplicative.toAdd (ConjClasses.mkEquiv.symm (ConjClasses.mkEquiv (deg g)))) = _
  rw [Equiv.symm_apply_apply, hg, toAdd_ofAdd]

/-- Hypothesis (B) holds when `x_n` has degree `n + 1`: `N_n = 2^{n+1}`, `Σ 2^{-(n+1)σ} < ∞`.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem hypothesisB_ofDegrees_succ : (ofDegrees fun n => (n : ℤ) + 1).HypothesisB := by
  refine ⟨fun (n : ℕ) => ?_, fun σ hσ => ?_⟩
  · show (1 : ℝ) < 2 ^ ((n : ℤ) + 1)
    exact one_lt_zpow₀ one_lt_two (by omega)
  · have hr : (0 : ℝ) ≤ 2 ^ (-σ) := by positivity
    have hr1 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have key : ∀ n : ℕ, ((2 : ℝ) ^ ((n : ℤ) + 1)) ^ (-σ) = 2 ^ (-σ) * (2 ^ (-σ)) ^ n := by
      intro n
      rw [← pow_succ', ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    show Summable fun n : ℕ => ((2 : ℝ) ^ ((n : ℤ) + 1)) ^ (-σ)
    simp_rw [key]
    exact (summable_geometric_of_lt_one hr hr1).mul_left _

/-- Non-instances of (B): with every `x_n` of degree `1`, (B″) fails (`Σ_n 2^{-2}` diverges);
with `x_n` of degree `n`, (B′) fails (`N_0 = 1`).
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem not_hypothesisB_ofDegrees :
    ¬ (ofDegrees fun _ => 1).HypothesisB ∧ ¬ (ofDegrees fun n => (n : ℤ)).HypothesisB := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h.2 2 one_lt_two
    change Summable fun _ : ℕ => ((2 : ℝ) ^ (1 : ℤ)) ^ (-(2 : ℝ)) at h2
    rw [summable_const_iff] at h2
    exact absurd h2 (by positivity)
  · have h0 := h.1 (0 : ℕ)
    change (1 : ℝ) < 2 ^ ((0 : ℕ) : ℤ) at h0
    simp at h0

instance : MeasurableSpace (ConjClasses (Multiplicative ℤ × Multiplicative (ZMod 2))) := ⊤

/-- For `x_n` of degree `n + 1`, `μ_S` of the class of `(2, 1)` is `deg(x_1) N_1^{-1} = 2/4`:
the only `(v, n)` with `x_vⁿ = (2, 1)` is `(1, 1)` (`x_0² = (2, 0)`).
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
theorem frobeniusMeasure_ofDegrees_succ :
    (ofDegrees fun n => (n : ℤ) + 1).frobeniusMeasure
      {ConjClasses.mk (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)} =
        ENNReal.ofReal (1 / 2) := by
  rw [frobeniusMeasure, Measure.sum_apply _ MeasurableSpace.measurableSet_top,
    tsum_eq_single (⟨(1 : ℕ), 1⟩ : (ofDegrees fun n => (n : ℤ) + 1).S × ℕ+)]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem, smul_eq_mul, mul_one]
    · congr 1
      show ((((1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ (((1 : ℕ) : ℤ) + 1)) ^ (-((1 : ℕ) : ℤ)) =
        1 / 2
      norm_num
    · exact Set.mem_singleton_iff.mpr rfl
  · rintro ⟨(m : ℕ), ⟨k, hk0⟩⟩ hp
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top,
      Set.indicator_of_notMem, smul_zero]
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    change ConjClasses.mk ((Multiplicative.ofAdd ((m : ℤ) + 1),
      Multiplicative.ofAdd (1 : ZMod 2)) ^ k) = _ at hmem
    have h := Prod.ext_iff.mp (ConjClasses.mk_injective hmem)
    simp only [Prod.pow_fst, Prod.pow_snd] at h
    have h1 := congrArg Multiplicative.toAdd h.1
    have h2 := congrArg Multiplicative.toAdd h.2
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h1 h2
    have h1' : k * (m + 1) = 2 := by exact_mod_cast h1
    have hk : k ≤ 2 := Nat.le_of_dvd two_pos ⟨m + 1, h1'.symm⟩
    interval_cases k
    · exact hp (by rw [show m = 1 by omega]; rfl)
    · revert h2; decide

/-- With `x_0` of degree `1` and every other `x_v` of degree `0` (weight `0`), the transform of
`μ_S` at the trivial character is its mass `Σ_{n > 0} 1 · 2^{-n} = 1`.
Catalogue: rt-def-fourier-transform-locally-compact-group. -/
theorem fourierLaplaceClass_frobeniusMeasure_ofDegrees_trivial :
    (ofDegrees fun n => if n = 0 then 1 else 0).frobeniusMeasure.fourierLaplaceClass
      (Representation.trivial ℂ _ ℂ) = 1 := by
  unfold Measure.fourierLaplaceClass
  rw [Measure.classCharacter_trivial, integral_const]
  suffices h : (ofDegrees fun n => if n = 0 then 1 else 0).frobeniusMeasure Set.univ = 1 by
    simp [Measure.real, h]
  rw [frobeniusMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_prod']
  change ∑' (a : ℕ) (b : ℕ+), ENNReal.ofReal (((if a = 0 then 1 else 0 : ℤ) : ℝ) *
    ((2 : ℝ) ^ (if a = 0 then 1 else 0 : ℤ)) ^ (-((b : ℕ) : ℤ))) = 1
  rw [tsum_eq_single 0 fun a ha => by simp [ha]]
  simp only [if_true, Int.cast_one, one_mul, zpow_one]
  have h : (fun n : ℕ => (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) = fun n => 1 / 2 / 2 ^ n := by
    funext n
    rw [zpow_neg, zpow_natCast, pow_succ]
    field_simp
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ)))),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (by rw [h]; exact summable_geometric_two' 1), h, tsum_geometric_two', ENNReal.ofReal_one]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- `dg` gives `G° = ker deg` volume `1`.
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
theorem haar_ker (D : EquidistributionDatum.{u, v} G) : D.haar D.deg.ker = 1 :=
  Measure.haarMeasure_self

/-- `μ` vanishes on `G°` (degree `0` is excluded: `ω_{-1} = 1` there).
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
theorem haarPos_ker (D : EquidistributionDatum.{u, v} G) : D.haarPos D.deg.ker = 0 := by
  rw [haarPos, Measure.restrict_apply D.isOpen_ker.measurableSet]
  convert measure_empty (μ := D.haar)
  ext g
  simp only [Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hg
  simp [omega₁, hg]

/-- `μ` gives the degree-`1` coset `deg⁻¹(1)` (a translate of `G°`, where `ω_{-1} = q > 1`)
volume `1`.
Catalogue: rt-con-graded-set-conjugacy-classes-g-measures-s-s. -/
theorem haarPos_deg_one (D : EquidistributionDatum.{u, v} G) :
    D.haarPos (D.deg ⁻¹' {Multiplicative.ofAdd 1}) = 1 := by
  obtain ⟨g₁, hg₁⟩ := D.surjective_deg (Multiplicative.ofAdd 1)
  have hset : D.deg ⁻¹' {Multiplicative.ofAdd 1} =
      (fun h => g₁⁻¹ * h) ⁻¹' (D.deg.ker : Set G) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
      map_mul, map_inv, hg₁]
    rw [inv_mul_eq_one, eq_comm]
  have hsub : D.deg ⁻¹' {Multiplicative.ofAdd 1} ⊆ {g | 1 < (D.omega₁ g)⁻¹} := by
    intro h hh
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hh
    simp only [Set.mem_ofPred_eq, omega₁, hh, toAdd_ofAdd, zpow_neg, zpow_one, inv_inv]
    exact D.one_lt_q
  have : Measure.IsMulLeftInvariant D.haar := Measure.isMulLeftInvariant_haarMeasure _
  rw [haarPos, Measure.restrict_eq_self _ hsub, hset, measure_preimage_mul, haar_ker]

end EquidistributionDatum

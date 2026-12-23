/-
Tests for compact simple groups of unitary matrices and principal triples.
-/
import Canon.Gauge.PrincipalTriple
import Canon.Gauge.SimpleGroup
import Canon.Lemmas.FurtherTheory.PrincipalTriple.Combination
import Canon.Lemmas.FurtherTheory.PrincipalTriple.Simple
import Canon.Lemmas.FurtherTheory.PrincipalTriple.SixDimensional
import Canon.Lemmas.FurtherTheory.PrincipalTriple.Symplectic
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Gauge.TorusHalfLine

/-!
# Tests for `Gauge.IsCompactSimpleUnitaryGroup` and `Gauge.IsPrincipalTriple`

* `SU(n)`, for `n ≥ 2`, and `SO(3)` are compact simple groups; the trivial group, `U(2)`, the
  product `SU(2) × SU(2)`, the cone over `SU(2)`, `SU(2)` times half an irrational line of a torus
  and the unitary `2 × 2` matrices of determinant `1` or `-1`, which are not connected, are not; a
  compact, simple, simply connected group of unitary matrices is one.
* In `SU(2)` the standard triple is principal, whereas the zero triple is not.
* In `SU(n)` the principal triples are the irreducible unitary representations of `su(2)` on `ℂⁿ`.
  There is one for each `n`, and under it `su(n)` has the spins `1, 2, …, n - 1`, each once.  For
  `n = 3` the rotations of `ℝ³` are principal, whereas the standard triple in the corner of `SU(3)`
  is not, although its third member is regular.
* In `SO(6)` a principal triple kills a vector, and in `Sp(3)` a triple with commutant zero need not
  be principal.
* For a principal triple of a compact simple group the centraliser of `t₁ + i t₂` has the dimension
  of a maximal torus, no member is zero, the commutant is zero, and all non-zero complex
  combinations are regular.
-/

namespace Gauge.PrincipalTripleSanity

open Module Matrix
open scoped Matrix.Norms.L2Operator Quaternion ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Groups -/

/-- A compact, simple, simply connected group of unitary matrices is a compact simple group. -/
theorem isCompactSimpleUnitaryGroup_of_simplyConnected {G : Submonoid (Matrix n n ℂ)}
    (h : IsCompactSimplyConnectedSimple G) (hu : ∀ g ∈ G, g ∈ unitaryGroup n ℂ) :
    IsCompactSimpleUnitaryGroup G where
  mem_unitaryGroup := hu
  isClosed := h.isCompact.isClosed
  isConnected := by
    have := h.simplyConnectedSpace
    exact isConnected_iff_connectedSpace.2 inferInstance
  exists_mul_ne_mul := h.exists_mul_ne_mul
  eq_bot_or_eq_of_ideal := h.eq_bot_or_eq_of_ideal

/-- `SU(n)` is a compact simple group for every `n ≥ 2`. -/
theorem isCompactSimpleUnitaryGroup_specialUnitaryGroup [Nontrivial n] :
    IsCompactSimpleUnitaryGroup (specialUnitaryGroup n ℂ) where
  mem_unitaryGroup _ hg := (mem_specialUnitaryGroup_iff.1 hg).1
  isClosed := isCompact_specialUnitaryGroup.isClosed
  isConnected := FurtherTheory.PrincipalTriple.isConnected_specialUnitaryGroup
  exists_mul_ne_mul := FurtherTheory.PrincipalTriple.exists_mul_ne_mul_specialUnitaryGroup
  eq_bot_or_eq_of_ideal := FurtherTheory.PrincipalTriple.eq_bot_or_eq_of_ideal_specialUnitaryGroup

/-- `SU(2)` is a compact simple group. -/
theorem isCompactSimpleUnitaryGroup_specialUnitaryGroup_two :
    IsCompactSimpleUnitaryGroup (specialUnitaryGroup (Fin 2) ℂ) :=
  isCompactSimpleUnitaryGroup_specialUnitaryGroup

/-- `SO(3)`, which is not simply connected, is a compact simple group. -/
theorem isCompactSimpleUnitaryGroup_specialOrthogonalGroup_three :
    IsCompactSimpleUnitaryGroup ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) where
  mem_unitaryGroup _ hg := map_specialOrthogonalGroup_three_le_unitaryGroup hg
  isClosed := isCompact_map_specialOrthogonalGroup_three.isClosed
  isConnected := by
    have h : IsConnected (Metric.sphere (0 : ℍ[ℝ]) 1) := by
      have := Quaternion.simplyConnectedSpace_sphere
      exact isConnected_iff_connectedSpace.2 inferInstance
    have hc : Continuous fun q : ℍ[ℝ] => (rotationMatrix q).map Complex.ofRealHom :=
      Continuous.matrix_map continuous_rotationMatrix Complex.continuous_ofReal
    convert h.image _ hc.continuousOn using 1
    ext U
    constructor
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨q, hq, rfl⟩ := exists_rotationMatrix_eq hR
      exact ⟨q, by simpa using hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, rotationMatrix_mem_specialOrthogonalGroup (by simpa using hq), rfl⟩
  exists_mul_ne_mul := exists_mul_ne_mul_lieAlgebra_map_specialOrthogonalGroup_three
  eq_bot_or_eq_of_ideal := eq_bot_or_eq_of_ideal_lieAlgebra_map_specialOrthogonalGroup_three

/-- The trivial group, whose Lie algebra is abelian, is not a compact simple group. -/
theorem not_isCompactSimpleUnitaryGroup_bot :
    ¬ IsCompactSimpleUnitaryGroup (⊥ : Submonoid (Matrix n n ℂ)) := fun h => by
  obtain ⟨X, hX, Y, hY, hne⟩ := h.exists_mul_ne_mul
  have hX' : X ∈ lieAlgebra (⊥ : Submonoid (Matrix n n ℂ)) := hX
  have hY' : Y ∈ lieAlgebra (⊥ : Submonoid (Matrix n n ℂ)) := hY
  rw [lieAlgebra_bot, Set.mem_singleton_iff] at hX' hY'
  rw [hX', hY'] at hne
  exact hne rfl

/-- A skew-Hermitian matrix is in the Lie algebra of the unitary group. -/
theorem mem_lieAlgebra_unitaryGroup_two {X : Matrix (Fin 2) (Fin 2) ℂ} (h : Xᴴ = -X) :
    X ∈ lieAlgebra (unitaryGroup (Fin 2) ℂ) := fun t => by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose]
  rw [conjTranspose_smul, h, star_trivial, smul_neg, Matrix.exp_neg]
  exact nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))

/-- `U(2)` is not simple: the multiples of `i` are an ideal of its Lie algebra. -/
theorem not_isCompactSimpleUnitaryGroup_unitaryGroup_two :
    ¬ IsCompactSimpleUnitaryGroup (unitaryGroup (Fin 2) ℂ) := fun h => by
  set Z : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • 1
  have hsub : (Submodule.span ℝ {Z} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆
      lieAlgebra (unitaryGroup (Fin 2) ℂ) := fun X hX => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hX
    exact mem_lieAlgebra_unitaryGroup_two (by simp [Z, conjTranspose_smul])
  have hcom : ∀ X ∈ lieAlgebra (unitaryGroup (Fin 2) ℂ), ∀ Y ∈ Submodule.span ℝ {Z},
      X * Y - Y * X ∈ Submodule.span ℝ {Z} := fun X _ Y hY => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hY
    simp [Z]
  rcases h.eq_bot_or_eq_of_ideal (Submodule.span ℝ {Z}) hsub hcom with h' | h'
  · have := (Submodule.span_singleton_eq_bot (R := ℝ)).1 h'
    simpa [Z] using congrFun (congrFun this 0) 0
  · have hm : SU2Rep.su2Mat 1 0 0 ∈ (Submodule.span ℝ {Z} : Set _) := by
      rw [h']
      exact mem_lieAlgebra_unitaryGroup_two (SU2Rep.mem_su2_iff.1 (SU2Rep.su2Mat_mem 1 0 0)).1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
    have e0 := congrFun (congrFun hr 0) 0
    have e1 := congrFun (congrFun hr 1) 1
    simp [Z, SU2Rep.su2Mat, Complex.ext_iff] at e0 e1
    rw [e0] at e1
    norm_num at e1

/-- The product `SU(2) × SU(2)` is semisimple but not simple: a factor gives an ideal. -/
theorem not_isCompactSimpleUnitaryGroup_blockDiagonal :
    ¬ IsCompactSimpleUnitaryGroup ((Submonoid.pi Set.univ fun _ : Fin 2 =>
      specialUnitaryGroup (Fin 2) ℂ).map (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ)) := fun h =>
  let ⟨I, hI, hid, h0, h1⟩ := exists_ideal_lieAlgebra_blockDiagonal_specialUnitaryGroup_two _
    (mem_map_blockDiagonalRingHom_pi _)
  (h.eq_bot_or_eq_of_ideal I hI hid).elim h0 h1

/-- The cone over `SU(2)` is compact and connected with Lie algebra `su(2)`, but not unitary. -/
theorem not_isCompactSimpleUnitaryGroup_cone :
    ¬ IsCompactSimpleUnitaryGroup specialUnitaryCone := fun h =>
  not_isUnit_zero (isUnit_of_mem_unitaryGroup (h.mem_unitaryGroup 0 zero_mem_specialUnitaryCone))

/-- `SU(2)` times half an irrational line of a torus is unitary and connected with Lie algebra
`su(2)`, but not closed. -/
theorem not_isCompactSimpleUnitaryGroup_halfLineExtension :
    ¬ IsCompactSimpleUnitaryGroup halfLineExtension := fun h =>
  not_isClosed_halfLineExtension h.isClosed

/-- The unitary matrices of determinant `1` or `-1`: two copies of `SU(2)`. -/
def signedSpecialUnitaryGroup : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
  unitaryGroup (Fin 2) ℂ ⊓ MonoidHom.mker ((powMonoidHom 2).comp detMonoidHom)

/-- The second copy adds nothing to the Lie algebra. -/
theorem lieAlgebra_signedSpecialUnitaryGroup :
    lieAlgebra signedSpecialUnitaryGroup = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  refine Set.Subset.antisymm (fun X hX t => mem_specialUnitaryGroup_iff.2 ⟨(hX t).1, ?_⟩)
    fun X hX t => ⟨(hX t).1, ?_⟩
  · have h : (NormedSpace.exp ((t / 2) • X)).det ^ 2 = 1 := (hX (t / 2)).2
    rw [← h, sq, ← det_mul, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
      add_halves]
  · have h : (NormedSpace.exp (t • X)).det = 1 := (hX t).2
    change (NormedSpace.exp (t • X)).det ^ 2 = 1
    rw [h, one_pow]

/-- The unitary matrices of determinant `1` or `-1` are a compact group with Lie algebra `su(2)`,
but not connected. -/
theorem not_isCompactSimpleUnitaryGroup_signedSpecialUnitaryGroup :
    ¬ IsCompactSimpleUnitaryGroup signedSpecialUnitaryGroup := fun h => by
  have hr : diagonal ![1, -1] ∈ signedSpecialUnitaryGroup := by
    refine ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [star_eq_conjTranspose]
    · change (diagonal ![(1 : ℂ), -1]).det ^ 2 = 1
      simp
  obtain ⟨U, hU, h0⟩ := h.isConnected.isPreconnected.intermediate_value hr (one_mem _)
    (f := fun U => U.det.re) (by fun_prop) (show (0 : ℝ) ∈ _ by simp)
  rcases mul_self_eq_one_iff.1 ((sq U.det).symm.trans hU.2) with h2 | h2 <;> simp [h2] at h0

/-! ### Principal triples -/

/-- A standard basis of `su(2)`. -/
def standardTriple : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![SU2Rep.su2Mat 0 (1 / 2) 0, SU2Rep.su2Mat 0 0 (1 / 2), SU2Rep.su2Mat (1 / 2) 0 0]

/-- The combination `t₁ + i t₂` of the standard basis is minus the lowering matrix. -/
theorem standardTriple_nilpotent :
    standardTriple 0 + Complex.I • standardTriple 1 = !![0, 0; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standardTriple, SU2Rep.su2Mat, Complex.ext_iff]
  norm_num

/-- The elements of the complexified Lie algebra of `SU(2)` have trace zero. -/
theorem trace_eq_zero_of_mem_span {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup n ℂ))) : X.trace = 0 := by
  induction hX using Submodule.span_induction with
  | mem Y hY => exact ((mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY).2
  | zero => simp
  | add Y Z _ _ hY hZ => simp [hY, hZ]
  | smul r Y _ hY => simp [hY]

/-- The standard basis of `su(2)` is a principal triple of `SU(2)`. -/
theorem isPrincipalTriple_standardTriple :
    IsPrincipalTriple (specialUnitaryGroup (Fin 2) ℂ) standardTriple := by
  have hmem : ∀ a, standardTriple a ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
    intro a; fin_cases a <;> exact su2Mat_mem_lieAlgebra _ _ _
  refine ⟨hmem, ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  iterate 3 · simp only [standardTriple, Matrix.cons_val, su2Mat_commutator]; norm_num
  rw [standardTriple_nilpotent]
  calc finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin 2) ℂ) !![0, 0; -1, 0])
      ≤ finrank ℂ (Submodule.span ℂ {(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)}) := by
        refine Submodule.finrank_mono fun X hX => ?_
        obtain ⟨hX, hc⟩ := hX
        have ht := trace_eq_zero_of_mem_span hX
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hc
        have h00 := congrFun (congrFun hc 0) 0
        have h10 := congrFun (congrFun hc 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
        rw [Matrix.trace_fin_two] at ht
        refine Submodule.mem_span_singleton.2 ⟨X 1 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> grind
    _ = 1 := finrank_span_singleton fun h => by simpa using congrFun (congrFun h 1) 0
    _ ≤ _ := by
        refine Submodule.one_le_finrank_iff.2 fun hbot => ?_
        have hz : ∀ {y : Matrix (Fin 2) (Fin 2) ℂ}, y ∈ complexCentralizer
            (specialUnitaryGroup (Fin 2) ℂ) x → y = 0 := fun hy => by
          rw [hbot] at hy; exact (Submodule.mem_bot ℂ).1 hy
        by_cases h0 : x = 0
        · subst h0
          have := congrFun (congrFun (hz (y := standardTriple 0)
            ⟨Submodule.subset_span (hmem 0), by simp⟩) 0) 1
          simp [standardTriple, SU2Rep.su2Mat] at this
        · exact h0 (hz ⟨hx, by simp⟩)

/-- The zero triple satisfies the relations but is not principal. -/
theorem not_isPrincipalTriple_zero :
    ¬ IsPrincipalTriple (specialUnitaryGroup (Fin 2) ℂ) (fun _ => 0) := fun h => by
  obtain ⟨hmem, -, hreg⟩ := isPrincipalTriple_standardTriple
  set e := standardTriple 0 + Complex.I • standardTriple 1
  have h1 := h.2.2 (standardTriple 2) (Submodule.subset_span (hmem 2))
  have h0 : complexCentralizer (specialUnitaryGroup (Fin 2) ℂ)
      ((0 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • 0) =
      Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
    rw [smul_zero, add_zero]
    refine inf_eq_left.2 fun y _ => ?_
    simp
  have h1' := (h0 ▸ h1 : finrank ℂ (Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))) ≤
    finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin 2) ℂ) (standardTriple 2)))
  have hle : complexCentralizer (specialUnitaryGroup (Fin 2) ℂ) (standardTriple 2) <
      Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    have : standardTriple 0 ∈ complexCentralizer (specialUnitaryGroup (Fin 2) ℂ)
        (standardTriple 2) := heq ▸ Submodule.subset_span (hmem 0)
    have hc := this.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hc
    have := congrFun (congrFun hc 0) 1
    simp [standardTriple, SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] at this
    norm_num at this
  exact (Submodule.finrank_lt_finrank_of_lt hle).not_ge h1'

/-! ### Special unitary groups -/

/-- In `SU(n)` a triple is principal exactly when it makes `ℂⁿ` an irreducible unitary
representation of `su(2)`. -/
theorem isPrincipalTriple_specialUnitaryGroup_iff {t : Fin 3 → Matrix n n ℂ} :
    IsPrincipalTriple (specialUnitaryGroup n ℂ) t ↔
      ((∀ a, (t a)ᴴ = -t a) ∧ t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
        t 2 * t 0 - t 0 * t 2 = t 1) ∧
      ∀ W : Submodule ℂ (n → ℂ), (∀ a, ∀ w ∈ W, t a *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    have hrel := h.2.1
    exact ⟨⟨fun a => ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (h.1 a)).1, hrel⟩,
      (FurtherTheory.PrincipalTriple.isPrincipalTriple_specialUnitaryGroup_iff h.1 hrel.1 hrel.2.1
        hrel.2.2).1 h⟩
  · rintro ⟨⟨hskew, hrel⟩, hirr⟩
    have hcomm : ∀ x y : Matrix n n ℂ, (x * y - y * x).trace = 0 := fun x y => by
      rw [trace_sub, trace_mul_comm, sub_self]
    have htr : ∀ a, (t a).trace = 0 := fun a => by
      fin_cases a
      exacts [hrel.2.1 ▸ hcomm _ _, hrel.2.2 ▸ hcomm _ _, hrel.1 ▸ hcomm _ _]
    exact (FurtherTheory.PrincipalTriple.isPrincipalTriple_specialUnitaryGroup_iff
      (fun a => (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨hskew a, htr a⟩) hrel.1 hrel.2.1
        hrel.2.2).2 hirr

/-- The representation of spin `m / 2`, in which `i t₃` has the eigenvalues
`m / 2, m / 2 - 1, …, -m / 2`, is a principal triple of `SU(m + 1)`. -/
theorem exists_isPrincipalTriple_specialUnitaryGroup (m : ℕ) :
    ∃ t, IsPrincipalTriple (specialUnitaryGroup (Fin (m + 1)) ℂ) t ∧
      Complex.I • t 2 = diagonal fun k : Fin (m + 1) => (m / 2 - (k : ℕ) : ℂ) := by
  refine ⟨_, FurtherTheory.PrincipalTriple.isPrincipalTriple_spinTriple m, ?_⟩
  simp [FurtherTheory.PrincipalTriple.spinTriple, FurtherTheory.PrincipalTriple.ofRaise, smul_smul,
    FurtherTheory.PrincipalTriple.spinWeight]

/-- The infinitesimal rotations of `ℝ³` about the axes. -/
def rotationTriple : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0], !![0, -1, 0; 1, 0, 0; 0, 0, 0]]

/-- They are a principal triple of `SU(3)`. -/
theorem isPrincipalTriple_rotationTriple :
    IsPrincipalTriple (specialUnitaryGroup (Fin 3) ℂ) rotationTriple := by
  refine isPrincipalTriple_specialUnitaryGroup_iff.2 ⟨⟨fun a => ?_, ?_, ?_, ?_⟩, fun W hW => ?_⟩
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [rotationTriple]
  iterate 3
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotationTriple]
  · refine or_iff_not_imp_left.2 fun hne => ?_
    obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 hne
    -- the multiples of one basis vector, and so of all, lie in `W`
    have h1 : ∀ a, Pi.single a (w a) ∈ W := fun a => by
      convert W.add_mem hw (hW a _ (hW a _ hw)) using 1
      ext i
      fin_cases a <;> fin_cases i <;> simp [rotationTriple, vecHead, vecTail]
    have h2 : ∀ a z, Pi.single a z ∈ W → Pi.single (a + 1) z ∈ W := fun a z h => by
      convert hW (a + 2) _ h using 1
      ext i
      fin_cases a <;> fin_cases i <;> simp [rotationTriple]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hw0
    have h3 : ∀ b, Pi.single b (w a) ∈ W := fun b => by
      obtain rfl | rfl | rfl : b = a ∨ b = a + 1 ∨ b = a + 1 + 1 := by
        fin_cases a <;> fin_cases b <;> simp
      exacts [h1 _, h2 _ _ (h1 _), h2 _ _ (h2 _ _ (h1 _))]
    refine eq_top_iff.2 fun v _ => ?_
    rw [← Finset.univ_sum_single v]
    refine W.sum_mem fun b _ => ?_
    have h4 := W.smul_mem (v b / w a) (h3 b)
    rwa [← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ ha] at h4

variable {t : Fin 3 → Matrix n n ℂ}

/-- Under a principal triple `su(n)` is the sum of representations of spin `1, 2, …, n - 1`, one of
each: the vectors of highest weight `j`, which `t₁ + i t₂` kills and `i t₃` multiplies by `j`, are a
line for these `j` and zero for all others. -/
theorem finrank_highestWeight (h : IsPrincipalTriple (specialUnitaryGroup n ℂ) t) (j : ℕ) :
    finrank ℂ (complexCentralizer (specialUnitaryGroup n ℂ) (t 0 + Complex.I • t 1) ⊓
      Module.End.eigenspace (LinearMap.mulLeft ℂ (Complex.I • t 2) -
        LinearMap.mulRight ℂ (Complex.I • t 2)) (j : ℂ) : Submodule ℂ (Matrix n n ℂ)) =
      if j ∈ Finset.Icc 1 (Fintype.card n - 1) then 1 else 0 := by
  have hrank := FurtherTheory.PrincipalTriple.finrank_eq_card_sub_one h
  rw [FurtherTheory.PrincipalTriple.complexCentralizer_eq_span_pow h] at hrank ⊢
  have hpow := FurtherTheory.PrincipalTriple.raise_pow
    (FurtherTheory.PrincipalTriple.raise_relation h.2.1.2.1 h.2.1.2.2)
  set e := t 0 + Complex.I • t 1
  set D : Module.End ℂ (Matrix n n ℂ) :=
    LinearMap.mulLeft ℂ (Complex.I • t 2) - LinearMap.mulRight ℂ (Complex.I • t 2)
  have hD : ∀ k : ℕ, D (e ^ k) = (k : ℂ) • e ^ k := hpow
  have hli : LinearIndependent ℂ fun k : Fin (Fintype.card n - 1) => e ^ ((k : ℕ) + 1) :=
    linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_fin]; exact hrank.symm)
  -- a highest weight vector of weight `j` has no part along the powers other than `e ^ j`
  have hmem : ∀ X ∈ Submodule.span ℂ (Set.range fun k : Fin (Fintype.card n - 1) =>
      e ^ ((k : ℕ) + 1)) ⊓ D.eigenspace j, X ∈ Submodule.span ℂ {e ^ j} ∧
        (j ∉ Finset.Icc 1 (Fintype.card n - 1) → X = 0) := by
    rintro X ⟨hX, hDX⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
    have h1 : ∀ k : Fin (Fintype.card n - 1), (k : ℕ) + 1 ≠ j → c k = 0 := fun k hk => by
      have h2 : ∑ k : Fin (Fintype.card n - 1),
          (c k * (((k : ℕ) + 1 : ℕ) - j)) • e ^ ((k : ℕ) + 1) = 0 := by
        have h3 := Module.End.mem_eigenspace_iff.1 hDX
        rw [map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
        refine (Finset.sum_congr rfl fun k _ => ?_).trans h3
        rw [map_smul, hD, smul_smul, smul_smul, ← sub_smul, mul_sub, mul_comm (j : ℂ)]
      exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h2 k)).resolve_right
        (sub_ne_zero.2 (Nat.cast_injective.ne hk))
    refine ⟨Submodule.sum_mem _ fun k _ => ?_, fun hj => Finset.sum_eq_zero fun k _ => ?_⟩
    · by_cases hk : (k : ℕ) + 1 = j
      · exact Submodule.smul_mem _ _ (hk ▸ Submodule.mem_span_singleton_self _)
      · rw [h1 k hk, zero_smul]
        exact Submodule.zero_mem _
    · rw [h1 k fun hk => hj (Finset.mem_Icc.2 (by omega)), zero_smul]
  split_ifs with hj
  · obtain ⟨k, hk⟩ : ∃ k : Fin (Fintype.card n - 1), (k : ℕ) + 1 = j :=
      ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; simp; omega⟩
    have hj' : e ^ j ∈ Submodule.span ℂ (Set.range fun k : Fin (Fintype.card n - 1) =>
        e ^ ((k : ℕ) + 1)) ⊓ D.eigenspace j :=
      ⟨Submodule.subset_span ⟨k, congrArg (e ^ ·) hk⟩, Module.End.mem_eigenspace_iff.2 (hD j)⟩
    rw [le_antisymm (fun X hX => (hmem X hX).1) ((Submodule.span_singleton_le_iff_mem _ _).2 hj')]
    exact finrank_span_singleton (hk ▸ hli.ne_zero k)
  · rw [(Submodule.eq_bot_iff _).2 fun X hX => (hmem X hX).2 hj, finrank_bot]

/-- The standard basis of `su(2)` in the corner of `su(3)`. -/
def cornerTriple : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 1 / 2, 0; -(1 / 2), 0, 0; 0, 0, 0],
    !![0, Complex.I / 2, 0; Complex.I / 2, 0, 0; 0, 0, 0],
    !![Complex.I / 2, 0, 0; 0, -(Complex.I / 2), 0; 0, 0, 0]]

/-- The corner triple lies in `su(3)` and satisfies the relations. -/
theorem cornerTriple_relations :
    (∀ a, cornerTriple a ∈ lieAlgebra (specialUnitaryGroup (Fin 3) ℂ)) ∧
      cornerTriple 0 * cornerTriple 1 - cornerTriple 1 * cornerTriple 0 = cornerTriple 2 ∧
      cornerTriple 1 * cornerTriple 2 - cornerTriple 2 * cornerTriple 1 = cornerTriple 0 ∧
      cornerTriple 2 * cornerTriple 0 - cornerTriple 0 * cornerTriple 2 = cornerTriple 1 := by
  refine ⟨fun a => (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [cornerTriple, Complex.ext_iff] <;>
      norm_num
  · fin_cases a <;> simp [cornerTriple, Matrix.trace_fin_three]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cornerTriple, Complex.ext_iff] <;> norm_num

/-- The corner embedding of `su(2)` in `su(3)` is not principal: it kills the last basis vector. -/
theorem not_isPrincipalTriple_cornerTriple :
    ¬ IsPrincipalTriple (specialUnitaryGroup (Fin 3) ℂ) cornerTriple := fun h => by
  have hkill : ∀ a, cornerTriple a *ᵥ Pi.single 2 1 = 0 := fun a => by
    ext i
    fin_cases a <;> fin_cases i <;> simp [cornerTriple]
  rcases (isPrincipalTriple_specialUnitaryGroup_iff.1 h).2 (Submodule.span ℂ {Pi.single 2 1})
    (fun a w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [mulVec_smul, hkill, smul_zero]
      exact Submodule.zero_mem _) with h' | h'
  · simpa using Submodule.span_singleton_eq_bot.1 h'
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h' ▸ Submodule.mem_top : (Pi.single 0 1 : Fin 3 → ℂ) ∈ Submodule.span ℂ {Pi.single 2 1})
    simpa using congrFun hc 0

/-- The member `t₃` of the corner triple is regular nevertheless. -/
theorem finrank_complexCentralizer_cornerTriple_two_le {x : Matrix (Fin 3) (Fin 3) ℂ}
    (hx : x ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 3) ℂ))) :
    finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin 3) ℂ) (cornerTriple 2)) ≤
      finrank ℂ (complexCentralizer (specialUnitaryGroup (Fin 3) ℂ) x) := by
  refine (FurtherTheory.PrincipalTriple.finrank_le_of_cyclic (u := 1) ?_).trans
    (FurtherTheory.PrincipalTriple.card_sub_one_le_finrank (trace_eq_zero_of_mem_span hx))
  have h0 := fun k : ℕ => Submodule.subset_span (R := ℂ)
    (Set.mem_range_self (f := fun k : ℕ => cornerTriple 2 ^ k *ᵥ (1 : Fin 3 → ℂ)) k)
  set W := Submodule.span ℂ (Set.range fun k : ℕ => cornerTriple 2 ^ k *ᵥ (1 : Fin 3 → ℂ))
  have hd : cornerTriple 2 = diagonal ![Complex.I / 2, -(Complex.I / 2), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cornerTriple]
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = v 2 • (cornerTriple 2 ^ 0 *ᵥ 1) +
      (-Complex.I * (v 0 - v 1)) • (cornerTriple 2 ^ 1 *ᵥ 1) +
      (4 * v 2 - 2 * (v 0 + v 1)) • (cornerTriple 2 ^ 2 *ᵥ 1) := by
    have hI := Complex.I_mul_I
    ext i
    fin_cases i <;> simp [hd, diagonal_pow, mulVec_diagonal] <;> grind
  rw [hv]
  exact W.add_mem (W.add_mem (W.smul_mem _ (h0 0)) (W.smul_mem _ (h0 1))) (W.smul_mem _ (h0 2))

/-! ### Other classical groups -/

/-- The triple of `SO(6)` of the representations of dimensions five and one is principal, although
it kills a vector. -/
theorem exists_isPrincipalTriple_mulVec_eq_zero :
    ∃ t, IsPrincipalTriple ((specialOrthogonalGroup (Fin 6) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 6) (Fin 6) ℝ →+* Matrix (Fin 6) (Fin 6) ℂ)) t ∧
      ∃ v ≠ 0, ∀ a, t a *ᵥ v = 0 :=
  ⟨_, FurtherTheory.PrincipalTriple.isPrincipalTriple_quadrupoleTriple, Pi.single 5 1, by simp,
    FurtherTheory.PrincipalTriple.quadrupoleTriple_mulVec_single⟩

/-- In `Sp(3)` the sum of the irreducible representations of dimensions two and four has commutant
zero, but it is not principal. -/
theorem exists_commutant_eq_zero_not_isPrincipalTriple
    {G : Submonoid (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)}
    (hG : G = symplecticGroup (Fin 3) ℂ ⊓ unitaryGroup (Fin 3 ⊕ Fin 3) ℂ) :
    ∃ t : Fin 3 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ,
      (∀ a, t a ∈ lieAlgebra G) ∧
      (t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
        t 2 * t 0 - t 0 * t 2 = t 1) ∧
      (∀ X ∈ lieAlgebra G, (∀ a, t a * X = X * t a) → X = 0) ∧ ¬ IsPrincipalTriple G t := by
  subst hG
  exact ⟨_, FurtherTheory.PrincipalTriple.twoFourTriple_mem,
    FurtherTheory.PrincipalTriple.twoFourTriple_relations,
    fun _ => FurtherTheory.PrincipalTriple.eq_zero_of_commute_twoFourTriple,
    FurtherTheory.PrincipalTriple.not_isPrincipalTriple_twoFourTriple⟩

/-! ### Compact simple groups -/

variable {G : Submonoid (Matrix n n ℂ)}

/-- The element `t₁ + i t₂` of a principal triple is nilpotent. -/
theorem isNilpotent_add_smul (h : IsPrincipalTriple G t) :
    IsNilpotent (t 0 + Complex.I • t 1) :=
  FurtherTheory.PrincipalTriple.isNilpotent_of_raise
    (FurtherTheory.PrincipalTriple.raise_relation h.2.1.2.1 h.2.1.2.2)

/-- Every non-zero complex combination of a principal triple is regular. -/
theorem finrank_complexCentralizer_combination_le (h : IsPrincipalTriple G t) {c : Fin 3 → ℂ}
    (hc : c ≠ 0) {x : Matrix n n ℂ} (hx : x ∈ Submodule.span ℂ (lieAlgebra G)) :
    finrank ℂ (complexCentralizer G (∑ a, c a • t a)) ≤ finrank ℂ (complexCentralizer G x) :=
  (FurtherTheory.PrincipalTriple.finrank_combination_le h.1 h.2.1.1 h.2.1.2.1 h.2.1.2.2 hc).trans
    (h.2.2 x hx)

/-- The centraliser of `t₁ + i t₂` has the rank of the group as its dimension: the dimension of
every commutative centraliser of an element of the Lie algebra. -/
theorem finrank_complexCentralizer_eq (hG : IsCompactSimpleUnitaryGroup G)
    (h : IsPrincipalTriple G t) {T : Matrix n n ℂ} (hT : T ∈ lieAlgebra G)
    (hcomm : ∀ X ∈ complexCentralizer G T, ∀ Y ∈ complexCentralizer G T, X * Y = Y * X) :
    finrank ℂ (complexCentralizer G (t 0 + Complex.I • t 1)) =
      finrank ℂ (complexCentralizer G T) :=
  FurtherTheory.PrincipalTriple.finrank_eq_of_isPrincipalTriple hG.mem_unitaryGroup hG.isClosed h hT
    hcomm

/-- The commutant of a principal triple in the Lie algebra of a compact simple group is zero. -/
theorem eq_zero_of_commute (hG : IsCompactSimpleUnitaryGroup G) (h : IsPrincipalTriple G t)
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) (hc : ∀ a, t a * X = X * t a) : X = 0 := by
  have h1 := two_mul_re_trace_le_casimir hG h (Submodule.subset_span hX)
  simp only [hc, sub_self, mul_zero, zero_mul, trace_zero, Complex.zero_re, Finset.sum_const_zero,
    neg_zero] at h1
  obtain ⟨h2, h3⟩ := Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X).trace_nonneg
  have h4 : (Xᴴ * X).trace.re = 0 := by linarith
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext h4 h3.symm)

/-- A principal triple of a compact simple group is an embedding of `su(2)`: no member is zero. -/
theorem ne_zero (hG : IsCompactSimpleUnitaryGroup G) (h : IsPrincipalTriple G t) (a : Fin 3) :
    t a ≠ 0 := fun h0 => by
  have key : ∀ x y z : Matrix n n ℂ, x * y - y * x = z → z * x - x * z = y → x = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by
    rintro x y z h1 h3 rfl
    exact ⟨rfl, by simpa using h3.symm, by simpa using h1.symm⟩
  obtain ⟨h1, h2, h3⟩ := h.2.1
  have hz : t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 := by
    fin_cases a
    · exact key _ _ _ h1 h3 h0
    · obtain ⟨ha, hb, hc⟩ := key _ _ _ h2 h1 h0
      exact ⟨hc, ha, hb⟩
    · obtain ⟨ha, hb, hc⟩ := key _ _ _ h3 h2 h0
      exact ⟨hb, hc, ha⟩
  obtain ⟨X, hX, Y, -, hXY⟩ := hG.exists_mul_ne_mul
  refine hXY ?_
  rw [eq_zero_of_commute hG h hX (by simp [Fin.forall_fin_succ, hz.1, hz.2.1, hz.2.2]), zero_mul,
    mul_zero]

end

end Gauge.PrincipalTripleSanity

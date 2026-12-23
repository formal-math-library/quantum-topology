import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Correction
import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Correction.Sanity

open scoped Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.Correction

open DiskBundle

/-- `N_k' ≠ 0` exactly when `Θ^{k+5}`, `Θ^{k+4}`, `π_{k+4} SO_4` and `π_{k+3} SO_4` have finite
exponent. -/
theorem cobordismOrder_ne_zero_iff (k : ℕ) :
    cobordismOrder k ≠ 0 ↔
      AddMonoid.exponent (ComplementaryLemmas.HomotopySphereGroup (k + 5)) ≠ 0 ∧
      AddMonoid.exponent (ComplementaryLemmas.HomotopySphereGroup (k + 4)) ≠ 0 ∧
      Monoid.exponent (π_ (k + 4) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) ≠ 0 ∧
        Monoid.exponent (π_ (k + 3) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) ≠ 0 := by
  simp only [cobordismOrder, iterationOrder, ne_eq, mul_eq_zero, not_or, and_assoc]

/-- Finite homotopy groups give finite exponents: `Finite (π_ 4 SO_4)` and `Finite (π_ 5 SO_4)`
(Serre; `π_n SO_4 ≅ π_n S³ × π_n S³`) give `N_1' ≠ 0` if `Θ^6` and `Θ^5` have finite exponent. -/
theorem cobordismOrder_one_ne_zero
    (h6 : AddMonoid.exponent (ComplementaryLemmas.HomotopySphereGroup (1 + 5)) ≠ 0)
    (h5 : AddMonoid.exponent (ComplementaryLemmas.HomotopySphereGroup (1 + 4)) ≠ 0)
    [Finite (π_ 5 (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1)]
    [Finite (π_ 4 (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1)] :
    cobordismOrder 1 ≠ 0 :=
  (cobordismOrder_ne_zero_iff 1).2
    ⟨h6, h5, Monoid.exponent_ne_zero_of_finite, Monoid.exponent_ne_zero_of_finite⟩

/-- If `Θ^{k+5}` and `Θ^{k+4}` are trivial (the earlier case `Θ = Θ' = PUnit`), `N_k' ≠ 0` exactly
when `π_{k+4} SO_4` and `π_{k+3} SO_4` have finite exponent. -/
theorem cobordismOrder_punit_ne_zero_iff (k : ℕ)
    [Subsingleton (ComplementaryLemmas.HomotopySphereGroup (k + 5))]
    [Subsingleton (ComplementaryLemmas.HomotopySphereGroup (k + 4))] :
    cobordismOrder k ≠ 0 ↔
      Monoid.exponent (π_ (k + 4) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) ≠ 0 ∧
        Monoid.exponent (π_ (k + 3) (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1) ≠ 0 :=
  (cobordismOrder_ne_zero_iff k).trans
    ⟨fun h ↦ h.2.2, fun h ↦
      ⟨by rw [AddMonoid.exp_eq_one_of_subsingleton]; exact one_ne_zero,
        by rw [AddMonoid.exp_eq_one_of_subsingleton]; exact one_ne_zero, h⟩⟩

/-- If `Θ^6` and `Θ^5` are trivial, `Finite (π_ 4 SO_4)` and `Finite (π_ 5 SO_4)` give
`N_1' ≠ 0`. -/
theorem cobordismOrder_punit_one_ne_zero
    [Subsingleton (ComplementaryLemmas.HomotopySphereGroup (1 + 5))]
    [Subsingleton (ComplementaryLemmas.HomotopySphereGroup (1 + 4))]
    [Finite (π_ 5 (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1)]
    [Finite (π_ 4 (Matrix.specialOrthogonalGroup (Fin 4) ℝ) 1)] :
    cobordismOrder 1 ≠ 0 :=
  (cobordismOrder_punit_ne_zero_iff 1).2
    ⟨Monoid.exponent_ne_zero_of_finite, Monoid.exponent_ne_zero_of_finite⟩

section Trivial

open Set Function Metric
open scoped unitInterval

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝓠" n:max => modelWithCornersEuclideanQuadrant n

/-- The trivial `(D^d, ∂)`-bundle `B × D^d → B`: one chart, identity transitions. -/
def trivialDiskBundle (k d : ℕ) (B : Type*) [TopologicalSpace B]
    [ChartedSpace (EuclideanQuadrant k) B] : DiskBundle (𝓠 k) B d where
  ι := Unit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := trivial
  coordChange _ _ _ := 1
  coordChange_self _ _ _ := rfl
  coordChange_comp _ _ _ _ _ := mul_one _
  contMDiffOn_coordChange _ _ := contMDiff_snd.contMDiffOn
  collarRadius _ := 0
  collarRadius_lt_one _ := zero_lt_one
  coordChange_collar _ _ _ _ _ _ := rfl

variable {k : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]

theorem continuous_trivialDiskBundle_snd {d : ℕ} :
    Continuous fun p : (trivialDiskBundle k d B).toFiberBundleCore.TotalSpace ↦
      (show 𝔼 d from p.2) := by
  set Z := (trivialDiskBundle k d B).toFiberBundleCore
  have h := (Z.localTriv ()).continuousOn
  rw [show (Z.localTriv ()).source = univ from
    eq_univ_of_forall fun p ↦ (Z.mem_localTriv_source () p).2 trivial] at h
  exact continuous_snd.comp (continuousOn_univ.1 h)

theorem continuous_trivialDiskBundle_mk {d : ℕ} :
    Continuous fun q : B × 𝔼 d ↦
      (⟨q.1, q.2⟩ : (trivialDiskBundle k d B).toFiberBundleCore.TotalSpace) := by
  set Z := (trivialDiskBundle k d B).toFiberBundleCore
  have h := (Z.localTriv ()).toOpenPartialHomeomorph.continuousOn_symm
  rw [show (Z.localTriv ()).toOpenPartialHomeomorph.target = univ from
    eq_univ_of_forall fun q ↦ (Z.mem_localTriv_target () q).2 trivial] at h
  exact (continuousOn_univ.1 h).congr fun q ↦ rfl

/-- The trivial bundle is standard over every subset of the base. -/
theorem trivialDiskBundle_isStandardOn {d : ℕ} (A : Set B) :
    (trivialDiskBundle k d B).IsStandardOn A := fun _ _ _ _ _ ↦ rfl

/-- Every `s ∈ [0, 1]` is `(j + t)/N` for a slab `j < N` and `t ∈ [0, 1]`. -/
theorem exists_slab {N : ℕ} (hN : N ≠ 0) (s : unitInterval) :
    ∃ j : Fin N, ∃ t : unitInterval, ((j : ℝ) + t) / N = s := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  set j := min ⌊(N : ℝ) * s⌋₊ (N - 1) with hj
  have hjN : j < N := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hjle : (j : ℝ) ≤ N * s := (Nat.cast_le.2 (min_le_left _ _)).trans
    (Nat.floor_le (mul_nonneg hN'.le hs0))
  have hjge : (N : ℝ) * s ≤ j + 1 := by
    rcases le_total ⌊(N : ℝ) * s⌋₊ (N - 1) with h | h
    · rw [hj, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [hj, min_eq_right h, Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
  refine ⟨⟨j, hjN⟩, ⟨N * s - j, by linarith, by linarith⟩, ?_⟩
  simp only
  field_simp
  ring

variable [NeZero k] (cube : B ≃ₜ I^(Fin k))

theorem continuous_cubeSlab (N : ℕ) (j : Fin N) : Continuous (cubeSlab (k := k) N j) :=
  continuous_id.update 0 (continuous_projIcc.comp
    ((continuous_const.add ((continuous_apply 0).subtype_val)).div_const _))


/-- The trivial bundle is covered by `N` continuous copies of itself for `N ≠ 0`: `Φ_j` moves `b`
onto the `j`-th slab and is the identity on the fibre, and the copies agree on the common walls.
This is weaker than `IsIterate`, which asks for smooth maps. -/
theorem trivialDiskBundle_exists_slabMaps {d N : ℕ} (hN : N ≠ 0) :
    ∃ Φ : Fin N → (trivialDiskBundle k d B).toFiberBundleCore.TotalSpace →
        (trivialDiskBundle k d B).toFiberBundleCore.TotalSpace,
      (∀ j, Continuous (Φ j)) ∧
      (∀ j x, cube (Φ j x).proj = cubeSlab N j (cube x.proj)) ∧
      (∀ y, ∃ j x, Φ j x = y) ∧
      ∀ (j j' : Fin N) (b b' : B) (v : 𝔼 d), (j' : ℕ) = j + 1 → cube b 0 = 1 → cube b' 0 = 0 →
        (∀ i, i ≠ 0 → cube b i = cube b' i) → Φ j ⟨b, v⟩ = Φ j' ⟨b', v⟩ := by
  refine ⟨fun j x ↦ ⟨cube.symm (cubeSlab N j (cube x.proj)), x.2⟩, fun j ↦ ?_, fun j x ↦ ?_,
    fun y ↦ ?_, ?_⟩
  · exact continuous_trivialDiskBundle_mk.comp
      ((cube.symm.continuous.comp ((continuous_cubeSlab N j).comp
        (cube.continuous.comp (FiberBundleCore.continuous_proj _)))).prodMk
        continuous_trivialDiskBundle_snd)
  · exact cube.apply_symm_apply (cubeSlab N j (cube x.proj))
  · obtain ⟨j, t, ht⟩ := exists_slab hN (cube y.proj 0)
    refine ⟨j, ⟨cube.symm (update (cube y.proj) 0 t), y.2⟩, ?_⟩
    have hc : cubeSlab N j (update (cube y.proj) 0 t) = cube y.proj := by
      rw [cubeSlab, update_idem, update_self, ht, projIcc_val]
      exact update_eq_self _ _
    change (⟨cube.symm (cubeSlab N j (cube (cube.symm _))), y.2⟩ :
      (trivialDiskBundle k d B).toFiberBundleCore.TotalSpace) = y
    rw [cube.apply_symm_apply, hc, cube.symm_apply_apply]
  · intro j j' b b' v hj h1 h0 h
    change (⟨cube.symm (cubeSlab N j (cube b)), v⟩ :
      (trivialDiskBundle k d B).toFiberBundleCore.TotalSpace) =
      ⟨cube.symm (cubeSlab N j' (cube b')), v⟩
    rw [DiskBundle.CorrectionSanity.cubeSlab_wall N j j' hj (cube b) (cube b')
      h1 h0 h]

/-- `D^4 × B ≅ E` for the trivial bundle, `(u, b) ↦ ⟨b, u⟩`. -/
def trivialIota :
    closedBall (0 : 𝔼 4) 1 × B ≃ₜ (trivialDiskBundle k 4 B).totalSpace where
  toFun q := ⟨⟨q.2, (q.1 : 𝔼 4)⟩, mem_closedBall_zero_iff.1 q.1.2⟩
  invFun p := (⟨show 𝔼 4 from p.1.2, mem_closedBall_zero_iff.2 p.2⟩, p.1.proj)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_trivialDiskBundle_mk.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  continuous_invFun := ((continuous_trivialDiskBundle_snd.comp continuous_subtype_val).subtype_mk
    _).prodMk ((FiberBundleCore.continuous_proj _).comp continuous_subtype_val)

end Trivial

end HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.Correction

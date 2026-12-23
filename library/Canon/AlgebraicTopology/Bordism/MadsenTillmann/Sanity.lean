import Canon.AlgebraicTopology.Bordism.MadsenTillmann
import Canon.Lemmas.ComplementaryLemmas.Scanning.LittleCubes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests of the scanning map

* Scanning functions vanish to all orders on the boundary of the cube. The example of the source is
  compatible with all manifolds over the open cube, and so are its mixtures with a compatible one.
* The scanning map is a continuous map to the `p`-fold loop space. With the windows that the source
  allows it is not: a point of the plane is seen until it suddenly disappears.
* The scanning map respects the little cubes.
-/

open Set Manifold Topology Operad
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.Scanning

variable {p m : ℕ}

section Functoriality

variable {d N : ℕ} {Y : Type*} [TopologicalSpace Y] [MulAction (GL (Fin N) ℝ) Y]
  [ContinuousSMul (GL (Fin N) ℝ) Y] {ξ : EquivariantGrassmannMap d N Y}

variable (ξ) in
/-- The structured submanifolds of `ℝ^N`. -/
abbrev Space : Type _ :=
  EquivariantStructuredSubmanifolds (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) ξ
    finrank_euclideanSpace_fin

theorem structured_ext {S T : Space ξ}
    (h : (S.1 : Set (EuclideanSpace ℝ (Fin N))) = T.1)
    (h' : ∀ v hS hT, S.2.toContinuousMap ⟨v, hS⟩ = T.2.toContinuousMap ⟨v, hT⟩) : S = T := by
  obtain ⟨⟨W, hW⟩, θ, hθ⟩ := S
  obtain ⟨⟨W', hW'⟩, θ', hθ'⟩ := T
  obtain rfl : W = W' := h
  obtain rfl : θ = θ' := ContinuousMap.ext fun w => h' w.1 w.2 w.2
  rfl

variable (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs : Φ.source = univ) (hΦ : Φ ∈ contDiffGroupoid ∞ (𝓡 N))

theorem structuredPreimage_apply
    (W : Space ξ) {v : EuclideanSpace ℝ (Fin N)}
    (hv : Φ v ∈ (W.1 : Set (EuclideanSpace ℝ (Fin N)))) {q : (euclideanFrameBundle N).E} {χ : Y}
    (hq : W.2.toContinuousMap ⟨Φ v, hv⟩ = Quot.mk _ (q, χ)) :
    (structuredPreimage Φ hs hΦ W).2.toContinuousMap ⟨v, hv⟩ =
      Quot.mk _ (⟨v, q.2.trans (preimageFrameEquiv Φ hs hΦ v)⟩, χ) := by
  change preimageAssociatedMap Φ hs hΦ v (W.2.toContinuousMap ⟨Φ v, hv⟩) = _
  rw [hq]
  rfl

theorem structuredPreimage_comp
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs' : Ψ.source = univ) (hΨ : Ψ ∈ contDiffGroupoid ∞ (𝓡 N))
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (hs'' : Θ.source = univ) (hΘ : Θ ∈ contDiffGroupoid ∞ (𝓡 N)) (h : ∀ v, Θ v = Ψ (Φ v))
    (W : Space ξ) :
    structuredPreimage Θ hs'' hΘ W =
      structuredPreimage Φ hs hΦ (structuredPreimage Ψ hs' hΨ W) := by
  have hdiff : ∀ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))),
      Φ.source = univ → Φ ∈ contDiffGroupoid ∞ (𝓡 N) → Differentiable ℝ Φ := fun Φ hs hΦ =>
    (contDiffOn_univ.1 (hs ▸ contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_of_mem_contDiffGroupoid hΦ))).differentiable (by simp)
  refine structured_ext (Set.ext fun v => show Θ v ∈ (W.1 : Set _) ↔ Ψ (Φ v) ∈ (W.1 : Set _) by
    rw [h]) fun v hS hT => ?_
  have hS' : Θ v ∈ (W.1 : Set _) := hS
  have hT' : Ψ (Φ v) ∈ (W.1 : Set _) := hT
  obtain ⟨⟨q, χ⟩, hq⟩ := Quot.exists_rep (W.2.toContinuousMap ⟨Ψ (Φ v), hT'⟩)
  have hq' : W.2.toContinuousMap ⟨Θ v, hS'⟩ = Quot.mk _ (q, χ) :=
    (congrArg _ (Subtype.ext (h v))).trans hq.symm
  rw [structuredPreimage_apply Θ hs'' hΘ W hS' hq', structuredPreimage_apply Φ hs hΦ
    (structuredPreimage Ψ hs' hΨ W) hT (structuredPreimage_apply Ψ hs' hΨ W hT' hq.symm)]
  refine congrArg (fun p : (Fin N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) =>
    (Quot.mk _ (⟨v, p⟩, χ) : (euclideanFrameBundle N).Associated Y)) ?_
  have key : preimageFrameEquiv Θ hs'' hΘ v =
      (preimageFrameEquiv Ψ hs' hΨ (Φ v)).trans (preimageFrameEquiv Φ hs hΦ v) := by
    refine LinearEquiv.symm_bijective.injective (LinearEquiv.ext fun u => ?_)
    change fderiv ℝ Θ v u = fderiv ℝ Ψ (Φ v) (fderiv ℝ Φ v u)
    rw [show (Θ : _ → _) = Ψ ∘ Φ from funext h, fderiv_comp v (hdiff Ψ hs' hΨ _) (hdiff Φ hs hΦ _)]
    rfl
  rw [key]
  rfl

end Functoriality

section ScanningFunctions

/-- All derivatives of a scanning function vanish on the boundary of the cube. -/
theorem iteratedFDeriv_toFun_eq_zero (ε : ScanningFunction p) (i : Fin p) (n : ℕ) {x : Fin p → ℝ}
    (hx : x ∉ univ.pi fun _ : Fin p => Ioo (0 : ℝ) 1) :
    iteratedFDeriv ℝ n (ε.toFun i) x = 0 := by
  have hcl : IsClosed {x : Fin p → ℝ | iteratedFDeriv ℝ n (ε.toFun i) x = 0} :=
    isClosed_eq ((ε.contDiff i).continuous_iteratedFDeriv (by exact_mod_cast le_top))
      continuous_const
  have hmem : x ∈ closure ((Icc (0 : Fin p → ℝ) 1)ᶜ) := by
    rw [closure_compl, mem_compl_iff, ← pi_univ_Icc, interior_pi_set finite_univ]
    simpa only [Pi.zero_apply, Pi.one_apply, interior_Icc] using hx
  refine closure_minimal (fun y hy => ?_) hcl hmem
  have h0 : ε.toFun i =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hy) fun y hy =>
      ε.eq_zero_of_notMem i y hy
  exact (h0.iteratedFDeriv ℝ n).eq_of_nhds.trans (by simp)

theorem cubeProj_scanChart (z ε : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin (p + m))) (i : Fin p) :
    cubeProj p m (scanChart z ε x) i = z i + ε i * Real.arctan (x (Fin.castAdd m i)) := by
  simp only [cubeProj, scanChart, PiLp.toLp_apply, Fin.append_left]

/-- The point of `ℝ^p × ℝ^m` with the coordinates `z` and `y`. -/
def pt (z : Fin p → ℝ) (y : Fin m → ℝ) : EuclideanSpace ℝ (Fin (p + m)) :=
  WithLp.toLp 2 (Fin.append z y)

theorem scanChart_pt_zero (z ε : Fin p → ℝ) (y : Fin m → ℝ) : scanChart z ε (pt 0 y) = pt z y := by
  refine (WithLp.ext_iff _).2 (funext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k)
  · simp only [scanChart, pt, PiLp.toLp_apply, Fin.append_left, Pi.zero_apply, Real.arctan_zero,
      mul_zero, add_zero]
  · simp only [scanChart, pt, PiLp.toLp_apply, Fin.append_right]

theorem pt_cubeProj (w : EuclideanSpace ℝ (Fin (p + m))) :
    pt (cubeProj p m w) (fun j => w (Fin.natAdd p j)) = w := by
  refine (WithLp.ext_iff _).2 (funext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k)
  · simp only [pt, cubeProj, Fin.append_left]
  · simp only [pt, Fin.append_right]

/-- What the source asks of a compatible scanning function: all sides of the window are positive at
the points of the submanifold. -/
theorem pos_of_mem {ε : ScanningFunction p} {W : Set (EuclideanSpace ℝ (Fin (p + m)))}
    (h : ε.IsCompatible W) {w : EuclideanSpace ℝ (Fin (p + m))} (hw : w ∈ W) (i : Fin p) :
    0 < ε.toFun i (cubeProj p m w) :=
  h.2 _ (pt 0 fun j => w (Fin.natAdd p j)) (by rwa [scanChart_pt_zero, pt_cubeProj]) i

/-- If the windows lie in the cube and their sides vanish together, as they do for `p = 1` and in
the example of the source, then `IsCompatible` is the condition of the source. -/
theorem isCompatible_iff_of_vanish_together {ε : ScanningFunction p}
    {W : Set (EuclideanSpace ℝ (Fin (p + m)))}
    (hε : ∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin (p + m)),
      cubeProj p m (scanChart z (fun i => ε.toFun i z) x) ∈ Icc (0 : Fin p → ℝ) 1)
    (h0 : ∀ z i j, ε.toFun i z = 0 → ε.toFun j z = 0) :
    ε.IsCompatible W ↔ ∀ w ∈ W, ∀ i, 0 < ε.toFun i (cubeProj p m w) := by
  refine ⟨fun h w hw i => pos_of_mem h hw i, fun h => ⟨hε, fun z x hx i => ?_⟩⟩
  refine (ε.nonneg i z).lt_of_ne fun hi => ?_
  have hz : cubeProj p m (scanChart z (fun i => ε.toFun i z) x) = z := funext fun j => by
    rw [cubeProj_scanChart, h0 z i j hi.symm, zero_mul, add_zero]
  exact (h _ hx i).ne (by rw [hz]; exact hi)

theorem expNegInvGlue_le_one (t : ℝ) : expNegInvGlue t ≤ 1 := by
  rw [expNegInvGlue]
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

theorem expNegInvGlue_le_self {t : ℝ} (ht : 0 ≤ t) : expNegInvGlue t ≤ t := by
  obtain rfl | ht := ht.eq_or_lt
  · exact (expNegInvGlue.zero).le
  · rw [expNegInvGlue, if_neg (not_le.2 ht), Real.exp_neg]
    refine inv_le_of_inv_le₀ ht ?_
    linarith [Real.add_one_le_exp t⁻¹]

/-- A bump function that is positive exactly on the open unit cube. -/
def cubeBump (p : ℕ) (x : Fin p → ℝ) : ℝ :=
  ∏ l, expNegInvGlue (x l) * expNegInvGlue (1 - x l)

theorem contDiff_cubeBump : ContDiff ℝ ∞ (cubeBump p) := contDiff_prod fun l _ =>
  (expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ l)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ l)))

theorem cubeBump_pos {x : Fin p → ℝ} (hx : x ∈ univ.pi fun _ : Fin p => Ioo (0 : ℝ) 1) :
    0 < cubeBump p x :=
  Finset.prod_pos fun l _ => mul_pos (expNegInvGlue.pos_of_pos (hx l (mem_univ l)).1)
    (expNegInvGlue.pos_of_pos (sub_pos.2 (hx l (mem_univ l)).2))

theorem cubeBump_nonneg (x : Fin p → ℝ) : 0 ≤ cubeBump p x :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem cubeBump_eq_zero {x : Fin p → ℝ} (hx : x ∉ Icc (0 : Fin p → ℝ) 1) : cubeBump p x = 0 := by
  have h : ∃ l, x l ≤ 0 ∨ 1 ≤ x l := by
    by_contra! h
    exact hx ⟨fun l => (h l).1.le, fun l => (h l).2.le⟩
  obtain ⟨l, hl⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ l) (mul_eq_zero.2 (hl.imp ?_ fun h => ?_))
  · exact expNegInvGlue.zero_of_nonpos
  · exact expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)

theorem cubeBump_le {x : Fin p → ℝ} (hx : x ∈ Icc (0 : Fin p → ℝ) 1) (i : Fin p) :
    cubeBump p x ≤ x i ∧ cubeBump p x ≤ 1 - x i := by
  have h : cubeBump p x ≤ expNegInvGlue (x i) * expNegInvGlue (1 - x i) := by
    rw [cubeBump, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
      (Finset.prod_le_one (fun _ _ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
        fun _ _ => mul_le_one₀ (expNegInvGlue_le_one _) (expNegInvGlue.nonneg _)
          (expNegInvGlue_le_one _))
  exact ⟨h.trans ((mul_le_of_le_one_right (expNegInvGlue.nonneg _) (expNegInvGlue_le_one _)).trans
      (expNegInvGlue_le_self (hx.1 i))),
    h.trans ((mul_le_of_le_one_left (expNegInvGlue.nonneg _) (expNegInvGlue_le_one _)).trans
      (expNegInvGlue_le_self (sub_nonneg.2 (hx.2 i))))⟩

/-- The scanning function of the source's example, up to a factor: all sides are half the bump
function. -/
def bumpScanning (p : ℕ) : ScanningFunction p where
  toFun _ x := 2⁻¹ * cubeBump p x
  contDiff _ := contDiff_const.mul contDiff_cubeBump
  nonneg _ x := mul_nonneg (by norm_num) (cubeBump_nonneg x)
  eq_zero_of_notMem _ _ hx := mul_eq_zero_of_right _ (cubeBump_eq_zero hx)

theorem bumpScanning_window {z : Fin p → ℝ} (hz : z ∈ Icc (0 : Fin p → ℝ) 1)
    (x : EuclideanSpace ℝ (Fin (p + m))) :
    cubeProj p m (scanChart z (fun i => (bumpScanning p).toFun i z) x) ∈ Icc (0 : Fin p → ℝ) 1 := by
  have key : ∀ i, cubeProj p m (scanChart z (fun i => (bumpScanning p).toFun i z) x) i ∈
      Icc (0 : ℝ) 1 := fun i => by
    obtain ⟨h0, h1⟩ := cubeBump_le hz i
    have hb := cubeBump_nonneg z
    have h2 : |2⁻¹ * cubeBump p z * Real.arctan (x (Fin.castAdd m i))| ≤ cubeBump p z := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hb), mul_right_comm]
      refine mul_le_of_le_one_left hb ?_
      have : |Real.arctan (x (Fin.castAdd m i))| ≤ 2 := abs_le.2
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan (x (Fin.castAdd m i)), Real.pi_le_four],
          by linarith [Real.arctan_lt_pi_div_two (x (Fin.castAdd m i)), Real.pi_le_four]⟩
      linarith
    rw [cubeProj_scanChart]
    change z i + 2⁻¹ * cubeBump p z * _ ∈ _
    rw [abs_le] at h2
    constructor <;> linarith [h2.1, h2.2]
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

/-- The scanning function of the source's example is compatible with all submanifolds over the open
cube. -/
theorem bumpScanning_isCompatible {W : Set (EuclideanSpace ℝ (Fin (p + m)))}
    (hW : ∀ w ∈ W, cubeProj p m w ∈ univ.pi fun _ => Ioo 0 1) : (bumpScanning p).IsCompatible W :=
  (isCompatible_iff_of_vanish_together (fun _ hz x => bumpScanning_window hz x)
    fun _ _ _ h => h).2 fun w hw _ => mul_pos (by norm_num) (cubeBump_pos (hW w hw))

/-- The scanning function `t ε + (1 - t) ε'`. -/
def mix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ε ε' : ScanningFunction p) : ScanningFunction p where
  toFun i x := t * ε.toFun i x + (1 - t) * ε'.toFun i x
  contDiff i := (contDiff_const.mul (ε.contDiff i)).add (contDiff_const.mul (ε'.contDiff i))
  nonneg i x := add_nonneg (mul_nonneg ht.1 (ε.nonneg i x))
    (mul_nonneg (sub_nonneg.2 ht.2) (ε'.nonneg i x))
  eq_zero_of_notMem i x hx := by
    rw [ε.eq_zero_of_notMem i x hx, ε'.eq_zero_of_notMem i x hx, mul_zero, mul_zero, add_zero]

/-- On the straight way from a compatible scanning function to that of the example, by which the
source extends families of them, all are compatible. -/
theorem mix_isCompatible {W : Set (EuclideanSpace ℝ (Fin (p + m)))} {ε : ScanningFunction p}
    (hW : ∀ w ∈ W, cubeProj p m w ∈ univ.pi fun _ => Ioo 0 1) (hε : ε.IsCompatible W) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : (mix t ht (bumpScanning p) ε).IsCompatible W := by
  obtain rfl | ht0 := ht.1.eq_or_lt
  · have : mix 0 ht (bumpScanning p) ε = ε := by
      obtain ⟨f, h1, h2, h3⟩ := ε
      simp only [mix, zero_mul, sub_zero, one_mul, zero_add]
    rwa [this]
  have hwin : ∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin (p + m)),
      cubeProj p m (scanChart z (fun i => (mix t ht (bumpScanning p) ε).toFun i z) x) ∈
        Icc (0 : Fin p → ℝ) 1 := by
    intro z hz x
    have h : cubeProj p m (scanChart z (fun i => (mix t ht (bumpScanning p) ε).toFun i z) x) =
        t • cubeProj p m (scanChart z (fun i => (bumpScanning p).toFun i z) x) +
          (1 - t) • cubeProj p m (scanChart z (fun i => ε.toFun i z) x) := funext fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, cubeProj_scanChart, mix, smul_eq_mul]
      ring
    rw [h]
    exact convex_Icc _ _ (bumpScanning_window hz x) (hε.1 z hz x) ht.1 (sub_nonneg.2 ht.2)
      (add_sub_cancel _ _)
  refine ⟨hwin, fun z x hx i => ?_⟩
  by_cases hz : z ∈ univ.pi fun _ : Fin p => Ioo (0 : ℝ) 1
  · exact add_pos_of_pos_of_nonneg (mul_pos ht0 (mul_pos (by norm_num) (cubeBump_pos hz)))
      (mul_nonneg (sub_nonneg.2 ht.2) (ε.nonneg i z))
  · refine (hz ?_).elim
    have h : cubeProj p m (scanChart z (fun i => (mix t ht (bumpScanning p) ε).toFun i z) x) = z :=
      funext fun i => by
        rw [cubeProj_scanChart, toFun_eq_zero_of_notMem _ _ hz, zero_mul, add_zero]
    exact h ▸ hW _ hx

end ScanningFunctions

section ScanningMap

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (GL (Fin (p + m)) ℝ) X]
  [ContinuousSMul (GL (Fin (p + m)) ℝ) X] {ξ : EquivariantGrassmannMap d (p + m) X}

/-- Every structured submanifold over the open cube can be scanned. -/
theorem exists_forget_eq (W : CubeSubmanifolds p m ξ) :
    ∃ q : AugmentedSubmanifolds p m ξ, AugmentedSubmanifolds.forget ξ q = W :=
  ⟨⟨(W, bumpScanning p), bumpScanning_isCompatible W.2⟩, rfl⟩

/-- From the point `x` of the cube the scanning map sees the part of the submanifold in the window
at `x`, if the window has positive sides, and nothing otherwise. -/
theorem mem_scanningMap_iff (q : AugmentedSubmanifolds p m ξ) (x : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin (p + m))) :
    y ∈ ((q.scanningMap x).1 : Set (EuclideanSpace ℝ (Fin (p + m)))) ↔
      (∀ i, 0 < q.1.2.toFun i x) ∧ scanChart x (fun i => q.1.2.toFun i x) y ∈
        (q.1.1.1.1 : Set (EuclideanSpace ℝ (Fin (p + m)))) :=
  mem_scanningStructured _ _ _ _

/-- The submanifold that is seen from a point of the cube depends continuously on this point. -/
theorem continuous_scanningMap_apply (q : AugmentedSubmanifolds p m ξ) : Continuous q.scanningMap :=
  continuous_scanningStructured _ _ q.2.2

variable (ξ) in
/-- The scanning map as a continuous map from the submanifolds with compatible scanning functions to
the `p`-fold loop space of the space of submanifolds of `ℝ^p × ℝ^m`, based at the empty one. -/
def scan : C(AugmentedSubmanifolds p m ξ, GenLoop (Fin p) (Space ξ) ξ.emptyStructured) :=
  scanningLoop fun q => q.2.2

theorem scan_apply (q : AugmentedSubmanifolds p m ξ) (x : Fin p → unitInterval) :
    scan ξ q x = q.scanningMap fun i => x i :=
  rfl

end ScanningMap

section ShrinkingSide

/-- The structured submanifolds that miss a compact set form an open set. -/
theorem isOpen_disjoint {d N : ℕ} {Y : Type*} [TopologicalSpace Y] [MulAction (GL (Fin N) ℝ) Y]
    [ContinuousSMul (GL (Fin N) ℝ) Y] {ξ : EquivariantGrassmannMap d N Y}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    IsOpen {V : EquivariantStructuredSubmanifolds (𝓡 N) (M := EuclideanSpace ℝ (Fin N)) ξ
      finrank_euclideanSpace_fin | Disjoint (V.1 : Set (EuclideanSpace ℝ (Fin N))) K} := by
  refine isOpen_iSup_iff.2 fun P => isOpen_coinduced.2 ?_
  have hcl : IsClosed {q : P.toEmbeddedPlot.Dom × EuclideanSpace ℝ (Fin N) |
      q.2 ∈ (P.toEmbeddedPlot.toFun q.1 : Set (EuclideanSpace ℝ (Fin N)))} :=
    P.toEmbeddedPlot.isPlot.1
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have himage := isClosedMap_fst_of_compactSpace (X := P.toEmbeddedPlot.Dom) (Y := K) _
    (hcl.preimage (f := fun q : P.toEmbeddedPlot.Dom × K => (q.1, q.2.1)) (by fun_prop))
  rw [← isClosed_compl_iff]
  refine (congrArg IsClosed (Set.ext fun u => ?_)).mp himage
  constructor
  · rintro ⟨⟨u, x⟩, hx, rfl⟩ h
    exact disjoint_left.1 h hx x.2
  · intro h
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h
    exact ⟨(u, ⟨x, hx'⟩), hx, rfl⟩

/-- The tangential structure that every set of points of the plane has, in one way. -/
def points : EquivariantGrassmannMap 0 (2 + 0) Unit where
  toFun _ := ⟨⊥, finrank_bot ℝ _⟩
  map_smul _ _ := (Submodule.map_bot _).symm
  continuous_toFun := continuous_const

theorem points_plane : points.plane () = ⊥ := Submodule.map_bot _

/-- Windows in the square whose width shrinks to zero on the way up to the height `3/4`, while they
stay high. -/
def slit : ScanningFunction 2 where
  toFun i x := if i = 0 then cubeBump 2 x * expNegInvGlue (3 / 4 - x 1) else
    cubeBump 2 x / cubeBump 2 ![1 / 2, 3 / 4]
  contDiff i := by
    split_ifs
    · exact contDiff_cubeBump.mul (expNegInvGlue.contDiff.comp
        (contDiff_const.sub (contDiff_apply ℝ ℝ 1)))
    · exact contDiff_cubeBump.div_const _
  nonneg i x := by
    split_ifs
    · exact mul_nonneg (cubeBump_nonneg x) (expNegInvGlue.nonneg _)
    · exact div_nonneg (cubeBump_nonneg x) (cubeBump_nonneg _)
  eq_zero_of_notMem i x hx := by
    have : cubeBump 2 x = 0 := cubeBump_eq_zero hx
    split_ifs <;> simp only [this, zero_mul, zero_div]

theorem slit_pos {x : Fin 2 → ℝ} (hx : x ∈ univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 1) (h : x 1 < 3 / 4)
    (i : Fin 2) : 0 < slit.toFun i x := by
  simp only [slit]
  split_ifs
  · exact mul_pos (cubeBump_pos hx) (expNegInvGlue.pos_of_pos (sub_pos.2 h))
  · refine div_pos (cubeBump_pos hx) (cubeBump_pos fun i _ => ?_)
    fin_cases i <;> norm_num

/-- The point `(1/2, 1/2)` of the plane. -/
def centre : EuclideanSpace ℝ (Fin (2 + 0)) := WithLp.toLp 2 fun _ => 1 / 2

theorem not_continuous_slit : ¬ Continuous fun x =>
    scanningStructured (m := 0) (points.affineStructured () centre) slit x := by
  intro hf
  let z : Fin 2 → ℝ := ![1 / 2, 3 / 4]
  have hz : z ∈ univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 1 := fun i _ => by
    fin_cases i <;> norm_num [z]
  have hz1 : slit.toFun 1 z = 1 := div_self (cubeBump_pos hz).ne'
  let a : (Fin 2 → ℝ) → ℝ := fun x => (1 / 2 - x 1) / slit.toFun 1 x
  have ha : ContinuousAt a z := (continuousAt_const.sub (continuous_apply 1).continuousAt).div
    (slit.contDiff 1).continuous.continuousAt (by rw [hz1]; exact one_ne_zero)
  have haz : a z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simp only [a, hz1, div_one]
    constructor <;> norm_num [z] <;> linarith [Real.two_le_pi]
  let y : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin (2 + 0)) := fun x =>
    WithLp.toLp 2 ![0, Real.tan (a x)]
  have hy : ContinuousAt y z := by
    have htan : ContinuousAt (fun x => Real.tan (a x)) z :=
      (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo haz).ne').comp ha
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [continuousAt_const, htan]
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 + 0))) (‖y z‖ + 1)
  have h1 : ∀ᶠ x in 𝓝 z, y x ∈ K := by
    filter_upwards [hy.norm.eventually (gt_mem_nhds (lt_add_one ‖y z‖))] with x hx
    exact mem_closedBall_zero_iff.2 hx.le
  have h2 : ∀ᶠ x in 𝓝 z, Disjoint ((scanningStructured (m := 0) (points.affineStructured () centre)
      slit x).1 : Set (EuclideanSpace ℝ (Fin (2 + 0)))) K := by
    refine hf.continuousAt.eventually ((isOpen_disjoint (isCompact_closedBall _ _)).mem_nhds ?_)
    have : ¬ ∀ i, 0 < slit.toFun i z := fun h => (h 0).ne' (by
      change cubeBump 2 z * expNegInvGlue (3 / 4 - 3 / 4) = 0
      rw [sub_self, expNegInvGlue.zero, mul_zero])
    have e : scanningStructured (m := 0) (points.affineStructured () centre) slit z =
      points.emptyStructured := dif_neg this
    exact (congrArg (fun V : EquivariantStructuredSubmanifolds (𝓡 (2 + 0))
      (M := EuclideanSpace ℝ (Fin (2 + 0))) points finrank_euclideanSpace_fin =>
      Disjoint (V.1 : Set (EuclideanSpace ℝ (Fin (2 + 0)))) K) e).mpr (empty_disjoint K)
  have h3 : ∀ᶠ x in 𝓝 z, x ∈ univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) 1 :=
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds hz
  have h4 : ∀ᶠ x in 𝓝 z, a x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ha.eventually (isOpen_Ioo.mem_nhds haz)
  have hpath : Filter.Tendsto (fun t : ℝ => (![1 / 2, 3 / 4 - t] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 z) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact tendsto_const_nhds
    · exact (continuous_const.sub continuous_id).tendsto' 0 _ (sub_zero _)
  obtain ⟨t, ⟨⟨⟨hK, hd⟩, hx⟩, hat⟩, ht⟩ := ((hpath.eventually (((h1.and h2).and h3).and h4)).and
    self_mem_nhdsWithin).exists
  let x : Fin 2 → ℝ := ![1 / 2, 3 / 4 - t]
  have hpos : ∀ i, 0 < slit.toFun i x := slit_pos hx (sub_lt_self _ ht)
  refine disjoint_left.1 hd ?_ hK
  rw [scanningStructured, dif_pos hpos]
  change scanChart x (fun i => slit.toFun i x) (y x) ∈ AffineSubspace.mk' centre (points.plane ())
  have e : scanChart x (fun i => slit.toFun i x) (y x) = centre := by
    refine (WithLp.ext_iff _).2 (funext fun k => ?_)
    fin_cases k
    · change 1 / 2 + slit.toFun 0 x * Real.arctan 0 = 1 / 2
      rw [Real.arctan_zero, mul_zero, add_zero]
    · change x 1 + slit.toFun 1 x * Real.arctan (Real.tan (a x)) = 1 / 2
      rw [Real.arctan_tan hat.1 hat.2, mul_div_cancel₀ _ (hpos 1).ne', add_sub_cancel]
  rw [e]
  exact AffineSubspace.self_mem_mk' _ _

theorem eq_centre {w : EuclideanSpace ℝ (Fin (2 + 0))}
    (hw : w ∈ ((points.affineStructured () centre).1 : Set (EuclideanSpace ℝ (Fin (2 + 0))))) :
    w = centre := by
  change w ∈ AffineSubspace.mk' centre (points.plane ()) at hw
  rw [points_plane, AffineSubspace.mem_mk', Submodule.mem_bot] at hw
  exact vsub_eq_zero_iff_eq.1 hw

/-- Windows with positive sides at the points of a submanifold, which is the condition as we read it in the
source, do not suffice in our formalisation: a point of the plane is seen from below the height `3/4` and has suddenly
disappeared there. -/
theorem exists_not_continuous : ∃ (W : CubeSubmanifolds 2 0 points) (ε : ScanningFunction 2),
    (∀ w ∈ (W.1.1 : Set (EuclideanSpace ℝ (Fin (2 + 0)))), ∀ i,
      0 < ε.toFun i (cubeProj 2 0 w)) ∧ ¬ Continuous (scanningStructured (m := 0) W.1 ε) := by
  refine ⟨⟨points.affineStructured () centre, fun w hw => ?_⟩, slit, fun w hw => ?_,
    not_continuous_slit⟩ <;> rw [eq_centre hw]
  · exact fun _ _ => show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num
  · exact slit_pos (fun _ _ => show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num)

/-- These windows are not compatible with the point. -/
theorem slit_not_isCompatible :
    ¬ slit.IsCompatible ({centre} : Set (EuclideanSpace ℝ (Fin (2 + 0)))) :=
  fun h => not_continuous_slit <| continuous_scanningStructured _ _ fun x y hy =>
    h.2 x y (eq_centre hy)

end ShrinkingSide

section LittleCubes

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (GL (Fin (p + m)) ℝ) X]
  [ContinuousSMul (GL (Fin (p + m)) ℝ) X] {ξ : EquivariantGrassmannMap d (p + m) X}

/-- Inside a little cube the windows are those of its scanning function, shrunk by its side
lengths. -/
theorem operadComp_of_mem (c : (littleCubes p).ops k) (ε : Fin k → ScanningFunction p) (i : Fin p)
    {j : Fin k} {x : Fin p → ℝ} (hx : x ∈ (c.1 j).openBox) :
    (ScanningFunction.operadComp c ε).toFun i x =
      ((c.1 j).hi i - (c.1 j).lo i) * (ε j).toFun i (cubeBack (c.1 j) x) :=
  congrFun (sidesLittleCubes_of_mem c ε hx) i

/-- Outside the little cubes there are no windows. -/
theorem operadComp_of_notMem (c : (littleCubes p).ops k) (ε : Fin k → ScanningFunction p)
    (i : Fin p) {x : Fin p → ℝ} (hx : ∀ j, x ∉ (c.1 j).openBox) :
    (ScanningFunction.operadComp c ε).toFun i x = 0 :=
  congrFun (sidesLittleCubes_of_notMem c.1 ε hx) i

theorem scanningFunction_ext {ε ε' : ScanningFunction p}
    (h : ∀ i x, ε.toFun i x = ε'.toFun i x) : ε = ε' := by
  obtain ⟨f, h1, h2, h3⟩ := ε
  obtain ⟨f', h1', h2', h3'⟩ := ε'
  obtain rfl : f = f' := funext fun i => funext fun x => h i x
  rfl

theorem operadComp_apply (c : (littleCubes p).ops k) (ε : Fin k → ScanningFunction p) (i : Fin p)
    (x : Fin p → ℝ) : (ScanningFunction.operadComp c ε).toFun i x =
      ∑ j, ((c.1 j).hi i - (c.1 j).lo i) * (ε j).toFun i (cubeBack (c.1 j) x) :=
  rfl

/-- The identity little cube acts on scanning functions as the identity. -/
theorem operadComp_one (ε : ScanningFunction p) :
    ScanningFunction.operadComp (littleCubes p).one (fun _ => ε) = ε :=
  scanningFunction_ext fun i x => by
    rw [operadComp_apply, Fin.sum_univ_one]
    change (1 - 0) * ε.toFun i (fun l => (x l - 0) / (1 - 0)) = ε.toFun i x
    simp only [sub_zero, one_mul, div_one]

/-- A composite of little cubes acts on scanning functions as its parts do in turn. -/
theorem operadComp_comp (js : Fin k → ℕ) (c : (littleCubes p).ops k)
    (b : ∀ i, (littleCubes p).ops (js i)) (ε : Fin (∑ i, js i) → ScanningFunction p) :
    ScanningFunction.operadComp ((littleCubes p).comp js c b) ε =
      ScanningFunction.operadComp c fun i => ScanningFunction.operadComp (b i) fun l =>
        ε (finSigmaFinEquiv ⟨i, l⟩) :=
  scanningFunction_ext fun i x => by
    have hc : ∀ j l, (((littleCubes p).comp js c b).1 (finSigmaFinEquiv ⟨j, l⟩)) =
        (c.1 j).comp ((b j).1 l) := fun j l => by
      change (match finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, l⟩) with
        | ⟨i, l⟩ => (c.1 i).comp ((b i).1 l)) = _
      rw [Equiv.symm_apply_apply]
    simp only [operadComp_apply, Finset.mul_sum]
    rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hc, ← mul_assoc]
    refine congrArg₂ _ ?_ (congrArg _ (funext fun r => ?_))
    · simp only [LittleCube.comp]
      ring
    · simp only [LittleCube.comp, cubeBack]
      have h1 := (width_pos (c.1 j) r).ne'
      have h2 := (width_pos ((b j).1 l) r).ne'
      rw [add_sub_add_right_eq_sub, ← mul_sub, ← div_div]
      congr 1
      field_simp
      ring

theorem cubeBack_toFun (c : LittleCube p) (u : Fin p → ℝ) : cubeBack c (c.toFun u) = u :=
  funext fun l => by
    rw [cubeBack, LittleCube.toFun, add_sub_cancel_right,
      mul_div_cancel_left₀ _ (width_pos c l).ne']

theorem toFun_cubeBack (c : LittleCube p) (x : Fin p → ℝ) : c.toFun (cubeBack c x) = x :=
  funext fun l => by
    rw [LittleCube.toFun, cubeBack, mul_div_cancel₀ _ (width_pos c l).ne', sub_add_cancel]

theorem cubeProj_cubeMap (c : LittleCube p) (w : EuclideanSpace ℝ (Fin (p + m))) :
    cubeProj p m (cubeMap c w) = c.toFun (cubeProj p m w) := funext fun i => by
  simp only [cubeMap, cubeProj, Fin.append_left]

theorem cubeMap_natAdd (c : LittleCube p) (w : EuclideanSpace ℝ (Fin (p + m))) (l : Fin m) :
    cubeMap c w (Fin.natAdd p l) = w (Fin.natAdd p l) := by
  simp only [cubeMap, Fin.append_right]

theorem scanChart_toFun (c : LittleCube p) (u ε : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin (p + m))) :
    scanChart (c.toFun u) (fun i => (c.hi i - c.lo i) * ε i) v = cubeMap c (scanChart u ε v) := by
  rw [scanChart_littleCube, cubeBack_toFun]

/-- What is seen of a structured submanifold through the window that fills a little cube. -/
def boxView (c : LittleCube p) (V : Space ξ) : Space ξ :=
  structuredPreimage (scanChartPartialHomeomorph (fun i => (c.lo i + c.hi i) / 2)
    (fun i => (c.hi i - c.lo i) / Real.pi)
    fun i => div_pos (sub_pos.2 (c.lo_lt_hi i)) Real.pi_pos) rfl (scanChart_mem_groupoid _ _ _) V

/-- `V` consists of the structured submanifolds `W j`, moved into the little cubes: through the
`j`-th little cube one sees of `V` what is seen of `W j` through the unit cube, and `V` lies over
the little cubes. -/
def IsMovedInto (c : (littleCubes p).ops k) (W : Fin k → Space ξ) (V : Space ξ) : Prop :=
  (∀ v ∈ (V.1 : Set (EuclideanSpace ℝ (Fin (p + m)))), ∃ j, cubeProj p m v ∈ (c.1 j).openBox) ∧
    ∀ j, boxView (c.1 j) V = boxView LittleCube.unit (W j)

theorem scanChart_box (c : LittleCube p) (v : EuclideanSpace ℝ (Fin (p + m))) :
    scanChart (fun i => (c.lo i + c.hi i) / 2) (fun i => (c.hi i - c.lo i) / Real.pi) v =
      cubeMap c (scanChart
        (fun i => ((LittleCube.unit : LittleCube p).lo i + LittleCube.unit.hi i) / 2)
        (fun i => ((LittleCube.unit : LittleCube p).hi i - LittleCube.unit.lo i) / Real.pi) v) := by
  refine (WithLp.ext_iff _).2 (funext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k)
  · simp only [scanChart, cubeMap, Fin.append_left, LittleCube.toFun, cubeProj, LittleCube.unit,
      Pi.zero_apply, Pi.one_apply]
    ring
  · simp only [scanChart, cubeMap, Fin.append_right]

/-- The windows of a compatible scanning function lie in the open cube, unless some side is zero. -/
theorem window_mem_Ioo {ε : ScanningFunction p} {W : Set (EuclideanSpace ℝ (Fin (p + m)))}
    (h : ε.IsCompatible W) {u : Fin p → ℝ} (hu : u ∈ Icc (0 : Fin p → ℝ) 1)
    (hpos : ∀ i, 0 < ε.toFun i u) (v : EuclideanSpace ℝ (Fin (p + m))) (i : Fin p) :
    scanChart u (fun i => ε.toFun i u) v (Fin.castAdd m i) ∈ Ioo (0 : ℝ) 1 :=
  scanChart_mem_openCube (h.1 u hu) (fun i => (hpos i).le) (fun i _ => by_contra fun hi =>
    (hpos i).ne' (toFun_eq_zero_of_notMem ε i fun hu => hi (hu i trivial))) v i trivial

theorem toFun_mem_openBox_iff {c : LittleCube p} {u : Fin p → ℝ} :
    c.toFun u ∈ c.openBox ↔ u ∈ univ.pi fun _ : Fin p => Ioo (0 : ℝ) 1 := by
  rw [← cubeBack_mem_iff, cubeBack_toFun]

theorem notMem_openBox_of_notMem {c : (littleCubes p).ops k} {j : Fin k} {u : Fin p → ℝ}
    (hu : u ∈ Icc (0 : Fin p → ℝ) 1) (hu' : u ∉ univ.pi fun _ : Fin p => Ioo (0 : ℝ) 1)
    (j' : Fin k) : (c.1 j).toFun u ∉ (c.1 j').openBox := by
  intro h
  by_cases hj : j = j'
  · subst hj
    exact hu' (toFun_mem_openBox_iff.1 h)
  · have hcont : Continuous (c.1 j).toFun := continuous_pi fun i => by
      simp only [LittleCube.toFun]
      fun_prop
    have hopen : IsOpen (c.1 j').openBox := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hcl : u ∈ closure (univ.pi fun _ : Fin p => Ioo (0 : ℝ) 1) := by
      rw [closure_pi_set]
      exact fun l _ => by
        rw [closure_Ioo zero_ne_one]
        exact ⟨hu.1 l, hu.2 l⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _ (hopen.preimage hcont) h
    exact disjoint_left.1 (c.2 hj) (toFun_mem_openBox_iff.2 hy') hy

/-- At the points of the `j`-th little cube the windows are those of the `j`-th scanning function,
shrunk by the side lengths of the cube. -/
theorem operadComp_toFun (c : (littleCubes p).ops k) (ε : Fin k → ScanningFunction p) (j : Fin k)
    {u : Fin p → ℝ} (hu : u ∈ Icc (0 : Fin p → ℝ) 1) (i : Fin p) :
    (ScanningFunction.operadComp c ε).toFun i ((c.1 j).toFun u) =
      ((c.1 j).hi i - (c.1 j).lo i) * (ε j).toFun i u := by
  by_cases hu' : u ∈ univ.pi fun _ : Fin p => Ioo (0 : ℝ) 1
  · rw [operadComp_of_mem c _ i (toFun_mem_openBox_iff.2 hu'), cubeBack_toFun]
  · rw [operadComp_of_notMem c _ i (notMem_openBox_of_notMem hu hu'),
      toFun_eq_zero_of_notMem _ _ hu', mul_zero]

/-- **The scanning map respects the little cubes.** When submanifolds are moved into little cubes,
with their windows, the scanning map of the result is at the points of the `j`-th little cube the
scanning map of the `j`-th submanifold. -/
theorem scanningStructured_toFun {c : (littleCubes p).ops k}
    {q : Fin k → AugmentedSubmanifolds p m ξ} {V : Space ξ}
    (hV : IsMovedInto c (fun j => (q j).1.1.1) V) (j : Fin k) {u : Fin p → ℝ}
    (hu : u ∈ Icc (0 : Fin p → ℝ) 1) :
    scanningStructured V (ScanningFunction.operadComp c fun j => (q j).1.2) ((c.1 j).toFun u) =
      (q j).scanningMap u := by
  have hside : ∀ i, 0 < (c.1 j).hi i - (c.1 j).lo i := fun i => sub_pos.2 ((c.1 j).lo_lt_hi i)
  have hε : ∀ i, (ScanningFunction.operadComp c fun j => (q j).1.2).toFun i ((c.1 j).toFun u) =
      ((c.1 j).hi i - (c.1 j).lo i) * (q j).1.2.toFun i u := operadComp_toFun c _ j hu
  by_cases h : ∀ i, 0 < (q j).1.2.toFun i u
  · have h' : ∀ i, 0 < (ScanningFunction.operadComp c fun j => (q j).1.2).toFun i
        ((c.1 j).toFun u) := fun i => by rw [hε]; exact mul_pos (hside i) (h i)
    let A := scanChartPartialHomeomorph (m := m) u (fun i => (q j).1.2.toFun i u) h
    let B := scanChartPartialHomeomorph (m := m)
      (fun i => ((LittleCube.unit : LittleCube p).lo i + LittleCube.unit.hi i) / 2)
      (fun i => ((LittleCube.unit : LittleCube p).hi i - LittleCube.unit.lo i) / Real.pi)
      fun i => div_pos (sub_pos.2 ((LittleCube.unit : LittleCube p).lo_lt_hi i)) Real.pi_pos
    have hAB : ∀ v, A v ∈ B.target := fun v i => by
      have := window_mem_Ioo (q j).2 hu h v i
      change (scanChart u (fun i => (q j).1.2.toFun i u) v (Fin.castAdd m i) - (0 + 1) / 2) /
        ((1 - 0) / Real.pi) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
      rw [sub_zero, div_div_eq_mul_div, div_one]
      constructor <;> nlinarith [Real.pi_pos, this.1, this.2]
    let G := A.trans B.symm
    have hG : G.source = univ := by
      rw [OpenPartialHomeomorph.trans_source]
      exact eq_univ_of_forall fun v => ⟨mem_univ _, hAB v⟩
    have hG' : G ∈ contDiffGroupoid ∞ (𝓡 (p + m)) := (contDiffGroupoid ∞ (𝓡 (p + m))).trans
      (scanChart_mem_groupoid _ _ _) ((contDiffGroupoid ∞ (𝓡 (p + m))).symm
        (scanChart_mem_groupoid _ _ _))
    have hBG : ∀ v, B (G v) = A v := fun v => B.right_inv (hAB v)
    rw [AugmentedSubmanifolds.scanningMap, scanningStructured_of_pos _ h,
      scanningStructured_of_pos _ h', structuredPreimage_comp G hG hG' _ rfl
        (scanChart_mem_groupoid _ _ _) _ rfl (scanChart_mem_groupoid _ _ h) fun v => (hBG v).symm,
      structuredPreimage_comp G hG hG' (scanChartPartialHomeomorph (m := m)
        (fun i => ((c.1 j).lo i + (c.1 j).hi i) / 2)
        (fun i => ((c.1 j).hi i - (c.1 j).lo i) / Real.pi) fun i => div_pos (hside i) Real.pi_pos)
        rfl (scanChart_mem_groupoid _ _ _) _ rfl (scanChart_mem_groupoid _ _ h') fun v => ?_]
    · exact congrArg (structuredPreimage G hG hG') (hV.2 j)
    · change scanChart ((c.1 j).toFun u) (fun i => (ScanningFunction.operadComp c
        fun j => (q j).1.2).toFun i ((c.1 j).toFun u)) v = scanChart _ _ (G v)
      rw [funext hε, scanChart_toFun, scanChart_box]
      exact congrArg (cubeMap (c.1 j)) (hBG v).symm
  · have h' : ¬ ∀ i, 0 < (ScanningFunction.operadComp c fun j => (q j).1.2).toFun i
        ((c.1 j).toFun u) := fun h' => h fun i => by
      have := h' i
      rw [hε] at this
      exact pos_of_mul_pos_right this (hside i).le
    rw [AugmentedSubmanifolds.scanningMap, scanningStructured, scanningStructured, dif_neg h,
      dif_neg h']

/-- What is seen of the union of sets that have been moved into little cubes, with their windows,
from the points of the `j`-th little cube, is what is seen of the `j`-th set. -/
theorem scanningSet_operadComp (c : (littleCubes p).ops k) {ε : Fin k → ScanningFunction p}
    {W : Fin k → Set (EuclideanSpace ℝ (Fin (p + m)))} (hε : ∀ j, (ε j).IsCompatible (W j))
    (hW : ∀ j, ∀ w ∈ W j, cubeProj p m w ∈ univ.pi fun _ => Ioo (0 : ℝ) 1) (j : Fin k)
    {u : Fin p → ℝ} (hu : u ∈ Icc (0 : Fin p → ℝ) 1) :
    scanningSet {v | ∃ j, ∃ w ∈ W j, cubeProj p m v = (c.1 j).toFun (cubeProj p m w) ∧
      ∀ l, v (Fin.natAdd p l) = w (Fin.natAdd p l)} (ScanningFunction.operadComp c ε)
        ((c.1 j).toFun u) = scanningSet (W j) (ε j) u := by
  have hside : ∀ i, 0 < (c.1 j).hi i - (c.1 j).lo i := fun i => sub_pos.2 ((c.1 j).lo_lt_hi i)
  have hc := operadComp_toFun c ε j hu
  have hpos : (∀ i, 0 < (ScanningFunction.operadComp c ε).toFun i ((c.1 j).toFun u)) ↔
      ∀ i, 0 < (ε j).toFun i u := forall_congr' fun i => by
    rw [hc, mul_pos_iff_of_pos_left (hside i)]
  by_cases h : ∀ i, 0 < (ε j).toFun i u
  · rw [scanningSet, scanningSet, if_pos h, if_pos (hpos.2 h), funext hc]
    ext v
    rw [mem_preimage, mem_preimage, scanChart_toFun]
    have hv := window_mem_Ioo (hε j) hu h v
    constructor
    · rintro ⟨j', w, hw, h1, h2⟩
      rw [cubeProj_cubeMap] at h1
      have hj : j = j' := by
        by_contra hj
        have h3 : (c.1 j').toFun (cubeProj p m w) ∈ (c.1 j).openBox := by
          rw [← h1]
          exact toFun_mem_openBox_iff.2 fun i _ => hv i
        exact disjoint_left.1 (c.2 hj) h3 (toFun_mem_openBox_iff.2 (hW j' w hw))
      subst hj
      have h3 : w = scanChart u (fun i => (ε j).toFun i u) v := by
        rw [← pt_cubeProj w, ← pt_cubeProj (scanChart u (fun i => (ε j).toFun i u) v),
          ← cubeBack_toFun (c.1 j) (cubeProj p m w), ← h1, cubeBack_toFun]
        refine congrArg _ (funext fun l => ?_)
        rw [← h2 l, cubeMap_natAdd]
      exact h3 ▸ hw
    · exact fun hw => ⟨j, _, hw, cubeProj_cubeMap _ _, fun l => cubeMap_natAdd _ _ _⟩
  · rw [scanningSet, scanningSet, if_neg h, if_neg fun h' => h (hpos.1 h')]

/-- Outside the little cubes the scanning map is the base point, the empty submanifold. -/
theorem scanningStructured_of_notMem [Nonempty (Fin p)] (c : (littleCubes p).ops k)
    (ε : Fin k → ScanningFunction p) (V : Space ξ) {x : Fin p → ℝ} (hx : ∀ j, x ∉ (c.1 j).openBox) :
    scanningStructured V (ScanningFunction.operadComp c ε) x = ξ.emptyStructured :=
  dif_neg fun h => (h (Classical.arbitrary _)).ne' (operadComp_of_notMem c ε _ hx)

/-- What has been moved into a little cube is there what it was in the unit cube. -/
theorem cubeMap_mem_iff {c : (littleCubes p).ops k} {W : Fin k → Space ξ} {V : Space ξ}
    (hV : IsMovedInto c W V) (j : Fin k) {w : EuclideanSpace ℝ (Fin (p + m))}
    (hw : cubeProj p m w ∈ univ.pi fun _ => Ioo (0 : ℝ) 1) :
    cubeMap (c.1 j) w ∈ (V.1 : Set (EuclideanSpace ℝ (Fin (p + m)))) ↔
      w ∈ ((W j).1 : Set (EuclideanSpace ℝ (Fin (p + m)))) := by
  let B := scanChartPartialHomeomorph (m := m)
    (fun i => ((LittleCube.unit : LittleCube p).lo i + LittleCube.unit.hi i) / 2)
    (fun i => ((LittleCube.unit : LittleCube p).hi i - LittleCube.unit.lo i) / Real.pi)
    fun i => div_pos (sub_pos.2 ((LittleCube.unit : LittleCube p).lo_lt_hi i)) Real.pi_pos
  have hB : w ∈ B.target := fun i => by
    have := hw i (mem_univ i)
    simp only [cubeProj, mem_Ioo] at this
    change (w (Fin.castAdd m i) - (0 + 1) / 2) /
      ((1 - 0) / Real.pi) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
    rw [sub_zero, div_div_eq_mul_div, div_one]
    constructor <;> nlinarith [Real.pi_pos, this.1, this.2]
  have h1 : B (B.symm w) = w := B.right_inv hB
  have h2 := congrArg
    (fun S : Space ξ => B.symm w ∈ (S.1 : Set (EuclideanSpace ℝ (Fin (p + m))))) (hV.2 j)
  have h3 : scanChart (fun i => ((c.1 j).lo i + (c.1 j).hi i) / 2)
      (fun i => ((c.1 j).hi i - (c.1 j).lo i) / Real.pi) (B.symm w) = cubeMap (c.1 j) w := by
    rw [scanChart_box]
    exact congrArg (cubeMap (c.1 j)) h1
  have h4 : (cubeMap (c.1 j) w ∈ (V.1 : Set (EuclideanSpace ℝ (Fin (p + m))))) =
      (B (B.symm w) ∈ ((W j).1 : Set (EuclideanSpace ℝ (Fin (p + m))))) := by
    rw [← h3]
    exact h2
  rw [h4, h1]

/-- Submanifolds with compatible windows that are moved into little cubes keep compatible
windows. -/
theorem operadComp_isCompatible {c : (littleCubes p).ops k}
    {q : Fin k → AugmentedSubmanifolds p m ξ} {V : Space ξ}
    (hV : IsMovedInto c (fun j => (q j).1.1.1) V) :
    (ScanningFunction.operadComp c fun j => (q j).1.2).IsCompatible
      (V.1 : Set (EuclideanSpace ℝ (Fin (p + m)))) := by
  have hside : ∀ j i, 0 < (c.1 j).hi i - (c.1 j).lo i := fun j i => sub_pos.2 ((c.1 j).lo_lt_hi i)
  have hin : ∀ j, ∀ z ∈ (c.1 j).openBox, ∀ x : EuclideanSpace ℝ (Fin (p + m)),
      scanChart z (fun i => (ScanningFunction.operadComp c fun j => (q j).1.2).toFun i z) x =
        cubeMap (c.1 j) (scanChart (cubeBack (c.1 j) z)
          (fun i => (q j).1.2.toFun i (cubeBack (c.1 j) z)) x) := fun j z hz x => by
    rw [← scanChart_toFun, toFun_cubeBack]
    exact congrArg (fun e => scanChart z e x) (funext fun i => operadComp_of_mem c _ i hz)
  have hout : ∀ z, (∀ j, z ∉ (c.1 j).openBox) → ∀ x : EuclideanSpace ℝ (Fin (p + m)), cubeProj p m
      (scanChart z (fun i => (ScanningFunction.operadComp c fun j => (q j).1.2).toFun i z) x) = z :=
    fun z hz x => funext fun i => by
      rw [cubeProj_scanChart, operadComp_of_notMem c _ i hz, zero_mul, add_zero]
  have hIcc : ∀ j, ∀ z ∈ (c.1 j).openBox, cubeBack (c.1 j) z ∈ Icc (0 : Fin p → ℝ) 1 :=
    fun j z hz =>
      have h := (cubeBack_mem_iff _ _).2 hz
      ⟨fun l => (h l (mem_univ l)).1.le, fun l => (h l (mem_univ l)).2.le⟩
  refine ⟨fun z hz x => ?_, fun z x hx i => ?_⟩
  · by_cases h : ∃ j, z ∈ (c.1 j).openBox
    · obtain ⟨j, hj⟩ := h
      have := (q j).2.1 _ (hIcc j z hj) x
      rw [hin j z hj, cubeProj_cubeMap]
      refine ⟨fun l => ?_, fun l => ?_⟩
      · exact add_nonneg (mul_nonneg (hside j l).le (this.1 l)) ((c.1 j).zero_le_lo l)
      · have h1 := mul_le_mul_of_nonneg_left (this.2 l) (hside j l).le
        rw [Pi.one_apply, mul_one] at h1
        change _ + _ ≤ (1 : ℝ)
        linarith [(c.1 j).hi_le_one l]
    · rw [hout z (not_exists.1 h)]
      exact hz
  · by_cases h : ∃ j, z ∈ (c.1 j).openBox
    · obtain ⟨j, hj⟩ := h
      rw [operadComp_of_mem c _ i hj]
      refine mul_pos (hside j i) ((q j).2.2 _ x ?_ i)
      rw [hin j z hj] at hx
      refine (cubeMap_mem_iff hV j (not_not.1 fun h => ?_)).1 hx
      obtain ⟨j', hj'⟩ := hV.1 _ hx
      rw [cubeProj_cubeMap] at hj'
      exact notMem_openBox_of_notMem ((q j).2.1 _ (hIcc j z hj) x) h j' hj'
    · obtain ⟨j, hj⟩ := hV.1 _ hx
      rw [hout z (not_exists.1 h)] at hj
      exact (h ⟨j, hj⟩).elim

/-- The homeomorphism of `ℝ^p × ℝ^m` that undoes the rectilinear embedding of a little cube, times
the identity. -/
def unbox (c : LittleCube p) :
    EuclideanSpace ℝ (Fin (p + m)) ≃ₜ EuclideanSpace ℝ (Fin (p + m)) where
  toFun w := pt (cubeBack c (cubeProj p m w)) fun j => w (Fin.natAdd p j)
  invFun := cubeMap c
  left_inv w := by
    have h : cubeProj p m (pt (cubeBack c (cubeProj p m w)) fun j => w (Fin.natAdd p j)) =
        cubeBack c (cubeProj p m w) := funext fun i => by simp only [pt, cubeProj, Fin.append_left]
    simp only [cubeMap, h, toFun_cubeBack]
    conv_rhs => rw [← pt_cubeProj w]
    simp only [pt, Fin.append_right]
  right_inv w := by
    change pt (cubeBack c (cubeProj p m (cubeMap c w))) _ = w
    rw [cubeProj_cubeMap, cubeBack_toFun]
    conv_rhs => rw [← pt_cubeProj w]
    simp only [cubeMap, pt, Fin.append_right]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      Fin.addCases (fun i => ?_) (fun j => ?_) k)
    · simp only [Fin.append_left, cubeBack, cubeProj]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      Fin.addCases (fun i => ?_) (fun j => ?_) k)
    · simp only [Fin.append_left, LittleCube.toFun, cubeProj]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop

theorem unbox_mem_groupoid (c : LittleCube p) :
    (unbox (m := m) c).toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 (p + m)) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  refine ⟨ContDiff.contDiffOn ((contDiff_piLp 2).2 fun k =>
    Fin.addCases (fun i => ?_) (fun j => ?_) k), ContDiff.contDiffOn ((contDiff_piLp 2).2 fun k =>
    Fin.addCases (fun i => ?_) (fun j => ?_) k)⟩
  · change ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (p + m)) =>
      (Fin.append (cubeBack c (cubeProj p m w)) fun j => w (Fin.natAdd p j)) (Fin.castAdd m i)
    simp only [Fin.append_left, cubeBack, cubeProj]
    exact ((contDiff_piLp_apply 2).sub contDiff_const).div_const _
  · change ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (p + m)) =>
      (Fin.append (cubeBack c (cubeProj p m w)) fun j => w (Fin.natAdd p j)) (Fin.natAdd p j)
    simp only [Fin.append_right]
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (p + m)) =>
      (Fin.append (c.toFun (cubeProj p m w)) fun j => w (Fin.natAdd p j)) (Fin.castAdd m i)
    simp only [Fin.append_left, LittleCube.toFun, cubeProj]
    exact (contDiff_const.mul (contDiff_piLp_apply 2)).add contDiff_const
  · change ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (p + m)) =>
      (Fin.append (c.toFun (cubeProj p m w)) fun j => w (Fin.natAdd p j)) (Fin.natAdd p j)
    simp only [Fin.append_right]
    exact contDiff_piLp_apply 2

/-- A structured submanifold over the open cube can be moved into a little cube. -/
theorem isMovedInto_one (c : (littleCubes p).ops 1) (W : CubeSubmanifolds p m ξ) :
    IsMovedInto c (fun _ => W.1) (structuredPreimage (unbox (c.1 0)).toOpenPartialHomeomorph rfl
      (unbox_mem_groupoid (c.1 0)) W.1) := by
  refine ⟨fun v hv => ⟨0, ?_⟩, fun j => ?_⟩
  · have := W.2 _ hv
    refine (cubeBack_mem_iff _ _).1 ?_
    have h : cubeProj p m (unbox (c.1 0) v) = cubeBack (c.1 0) (cubeProj p m v) :=
      funext fun i => by
        change (Fin.append (cubeBack (c.1 0) (cubeProj p m v)) fun j => v (Fin.natAdd p j)) _ = _
        rw [Fin.append_left]
    exact h ▸ this
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    refine (structuredPreimage_comp _ rfl (scanChart_mem_groupoid _ _ _) _ rfl
      (unbox_mem_groupoid (c.1 0)) _ rfl (scanChart_mem_groupoid _ _ _) (fun v => ?_) W.1).symm
    change _ = unbox (c.1 0) (scanChart _ _ v)
    rw [scanChart_box]
    exact ((unbox (c.1 0)).apply_symm_apply _).symm

end LittleCubes

end ComplementaryLemmas.Scanning

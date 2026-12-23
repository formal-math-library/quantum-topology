/-
Z-paths between points of the zero section, where the fibre functions are `w ^ 2` or `-w ^ 2`.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.Reduced
import Canon.Lemmas.ComplementaryLemmas.ZPath.Regular
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Z-paths along the zero section

On the trivial line bundle over the line let the fibre functions be `w ^ 2`, or `-w ^ 2`. Between
two points of the zero section there is at most one Z-path without constant pieces: it runs
along the zero section.

## Main statements

* `ComplementaryLemmas.ZPath.ZeroSection.slide`: the Z-path along the zero section from `0` to `-1`;
* `equivalent_sq`, `equivalent_neg_sq`: two Z-paths without constant pieces between points of the
  zero section are equivalent;
* `samePath_sq`, `samePath_neg_sq`: any two Z-paths between such points are the same up to constant
  pieces.
-/

open Set Bundle Manifold

noncomputable section

namespace ComplementaryLemmas.ZPath.ZeroSection

/-- The trivial line bundle over the line. -/
abbrev Line : Type := TotalSpace ℝ (Bundle.Trivial ℝ ℝ)

/-- Two points of the zero section in the same fibre agree. -/
theorem ext_of_snd_eq_zero {x y : Line} (h : x.proj = y.proj) (hx : x.2 = 0) (hy : y.2 = 0) :
    x = y := by
  obtain ⟨b, w⟩ := x
  obtain ⟨b', w'⟩ := y
  cases h
  cases hx
  cases hy
  rfl

/-- A point is critical for a function of the fibre coordinate if the derivative vanishes there. -/
theorem mem_fiberwiseCriticalSet_iff (g : ℝ → ℝ) (b w : ℝ) :
    (⟨b, w⟩ : Line) ∈ fiberwiseCriticalSet (fun z : Line => g z.2) ↔ deriv g w = 0 := by
  change fderiv ℝ g w = 0 ↔ _
  exact ⟨fun h => by rw [← fderiv_apply_one_eq_deriv, h]; rfl,
    fun h => by rw [← toSpanSingleton_deriv, h, ContinuousLinearMap.toSpanSingleton_zero]⟩

/-- The critical points of `w ^ 2` are the points of the zero section. -/
theorem mem_fiberwiseCriticalSet_sq {x : Line} :
    x ∈ fiberwiseCriticalSet (fun z : Line => z.2 ^ 2) ↔ x.2 = 0 := by
  refine (mem_fiberwiseCriticalSet_iff (fun w => w ^ 2) x.1 x.2).trans ?_
  simp

/-- The critical points of `-w ^ 2` are the points of the zero section. -/
theorem mem_fiberwiseCriticalSet_neg_sq {x : Line} :
    x ∈ fiberwiseCriticalSet (fun z : Line => -(z.2 ^ 2)) ↔ x.2 = 0 := by
  refine (mem_fiberwiseCriticalSet_iff (fun w => -(w ^ 2)) x.1 x.2).trans ?_
  simp

/-- The arc `t ↦ (p + t (q - p), 0)` of the zero section. -/
def arc (p q : ℝ) : PathSegment Line := ⟨0, 1, fun t => ⟨p + t * (q - p), 0⟩⟩

/-- Every embedded arc of the zero section is a straight one up to reparametrisation. -/
theorem reparam_arc {σ : PathSegment Line} (hσ : σ.IsEmbedding) (hlt : σ.lo < σ.hi)
    (h0 : ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).2 = 0) :
    (arc (σ.toFun σ.lo).proj (σ.toFun σ.hi).proj).Reparam σ := by
  obtain ⟨-, hc, hinj⟩ := hσ
  set p := (σ.toFun σ.lo).proj with hp
  set q := (σ.toFun σ.hi).proj with hq
  have hm := left_mem_Icc.2 hlt.le
  have hM := right_mem_Icc.2 hlt.le
  have hpq : q - p ≠ 0 := sub_ne_zero.2 fun h =>
    hlt.ne' (hinj hM hm (ext_of_snd_eq_zero h (h0 _ hM) (h0 _ hm)))
  let φ : ℝ → ℝ := fun t => ((σ.toFun t).proj - p) / (q - p)
  have hφ0 : φ σ.lo = 0 := by simp [φ, hp]
  have hφ1 : φ σ.hi = 1 := div_self hpq
  have hφc : ContinuousOn φ (Icc σ.lo σ.hi) :=
    (((FiberBundle.continuous_proj ℝ (Bundle.Trivial ℝ ℝ)).comp_continuousOn hc).sub
      continuousOn_const).div_const _
  have hφ : StrictMonoOn φ (Icc σ.lo σ.hi) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hlt.le (by rw [hφ0, hφ1]; exact zero_le_one) hφc
      fun s hs t ht h => hinj hs ht (ext_of_snd_eq_zero ?_ (h0 s hs) (h0 t ht))
    exact sub_left_inj.1 ((div_left_inj' hpq).1 h)
  refine ⟨φ, hφ, ?_, fun t ht => ext_of_snd_eq_zero ?_ (h0 t ht) rfl⟩
  · refine Subset.antisymm (image_subset_iff.2 fun t ht => ?_) ?_
    · exact ⟨hφ0.symm.trans_le (hφ.monotoneOn hm ht ht.1),
        (hφ.monotoneOn ht hM ht.2).trans_eq hφ1⟩
    · have := intermediate_value_Icc hlt.le hφc
      rwa [hφ0, hφ1] at this
  · change _ = p + φ t * (q - p)
    rw [div_mul_cancel₀ _ hpq]
    ring

variable {f ξ : Line → ℝ} {h : ℝ → ℝ} {η : (b : ℝ) → TangentSpace 𝓘(ℝ) b} {x y : Line}

/-- Each piece of a Z-path is embedded. -/
theorem isEmbedding_seg (γ : Bundle.ZPath 𝓘(ℝ) f ξ h η x y) (i : Fin γ.n) :
    (γ.seg i).IsEmbedding := by
  rcases hv : γ.vertical i with _ | _
  · exact (γ.horizontal i hv).1.1
  · exact (γ.flowLine i hv).1.1.1

/-- If the critical points are the points of the zero section, a horizontal piece runs there. -/
theorem snd_eq_zero_of_horizontal (hcrit : ∀ z ∈ fiberwiseCriticalSet f, z.2 = 0)
    (γ : Bundle.ZPath 𝓘(ℝ) f ξ h η x y) (i : Fin γ.n) (hi : γ.vertical i = false) :
    ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi, ((γ.seg i).toFun t).2 = 0 := by
  obtain ⟨⟨-, p, ⟨z, -, rfl⟩, hp⟩, -⟩ := γ.horizontal i hi
  exact fun t ht => hcrit _ (connectedComponentIn_subset _ _ (hp ht))

/-- If the critical points and the zeros of `f` are the points of the zero section, a Z-path
between two such points has all its corners there, since `f` does not increase along it. -/
theorem snd_eq_zero (hf : ∀ z : Line, f z = 0 ↔ z.2 = 0)
    (hcrit : ∀ z ∈ fiberwiseCriticalSet f, z.2 = 0) (γ : Bundle.ZPath 𝓘(ℝ) f ξ h η x y)
    (hx : x.2 = 0) (hy : y.2 = 0) (i : Fin γ.n) :
    ((γ.seg i).toFun (γ.seg i).lo).2 = 0 ∧ ((γ.seg i).toFun (γ.seg i).hi).2 = 0 := by
  have hle : ∀ i, f ((γ.seg i).toFun (γ.seg i).hi) ≤ f ((γ.seg i).toFun (γ.seg i).lo) := by
    intro i
    rcases hv : γ.vertical i with _ | _
    · have h0 := snd_eq_zero_of_horizontal hcrit γ i hv
      have hlt := (γ.horizontal i hv).2.1.le
      rw [(hf _).2 (h0 _ (right_mem_Icc.2 hlt)), (hf _).2 (h0 _ (left_mem_Icc.2 hlt))]
    · have := γ.descending i
      rwa [hv] at this
  have hlo : ∀ (m : ℕ) (hm : m < γ.n), f ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).lo) ≤ 0 := by
    intro m
    induction m with
    | zero => exact fun hm => by rw [γ.start _ rfl, (hf x).2 hx]
    | succ m ih =>
      exact fun hm => by
        rw [← γ.chain ⟨m, by omega⟩ _ rfl]
        exact (hle _).trans (ih _)
  have hhi : ∀ (k m : ℕ) (hm : m < γ.n), m + k + 1 = γ.n →
      0 ≤ f ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).hi) := by
    intro k
    induction k with
    | zero => exact fun m hm hk => by rw [γ.finish _ hk, (hf y).2 hy]
    | succ k ih =>
      exact fun m hm hk => by
        rw [γ.chain _ ⟨m + 1, by omega⟩ rfl]
        exact (ih (m + 1) _ (by omega)).trans (hle _)
  have h1 := hlo i.1 i.2
  have h2 := hhi (γ.n - 1 - i.1) i.1 i.2 (by omega)
  exact ⟨(hf _).1 (h1.antisymm (h2.trans (hle i))), (hf _).1 (((hle i).trans h1).antisymm h2)⟩

/-- A Z-path without constant pieces between points of the zero section is one horizontal piece. -/
theorem horizontal_of_isReduced (hf : ∀ z : Line, f z = 0 ↔ z.2 = 0)
    (hcrit : ∀ z ∈ fiberwiseCriticalSet f, z.2 = 0) {γ : Bundle.ZPath 𝓘(ℝ) f ξ h η x y}
    (hγ : IsReduced γ) (hx : x.2 = 0) (hy : y.2 = 0) :
    γ.n = 1 ∧ ∀ i, γ.vertical i = false := by
  have hv : ∀ i, γ.vertical i = false := by
    intro i
    by_contra hv
    obtain ⟨⟨⟨hle, -, hinj⟩, b, hb⟩, -⟩ := (γ.flowLine i (by simpa using hv)).1
    obtain ⟨h0, h1⟩ := snd_eq_zero hf hcrit γ hx hy i
    refine (hγ i).ne (hinj (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) (ext_of_snd_eq_zero ?_ h0 h1))
    rw [hb _ (left_mem_Icc.2 hle), hb _ (right_mem_Icc.2 hle)]
  refine ⟨?_, hv⟩
  by_contra hn
  have hpos := γ.pos
  have := γ.alternate ⟨0, hpos⟩ ⟨1, by omega⟩ rfl
  rw [hv, hv] at this
  exact absurd this (by decide)

/-- If the critical points and the zeros of `f` are the points of the zero section, two Z-paths
without constant pieces between points of the zero section are equivalent. -/
theorem equivalent_of_isReduced (hf : ∀ z : Line, f z = 0 ↔ z.2 = 0)
    (hcrit : ∀ z ∈ fiberwiseCriticalSet f, z.2 = 0) {γ γ' : Bundle.ZPath 𝓘(ℝ) f ξ h η x y}
    (hγ : IsReduced γ) (hγ' : IsReduced γ') (hx : x.2 = 0) (hy : y.2 = 0) : γ.Equivalent γ' := by
  have key : ∀ {γ : Bundle.ZPath 𝓘(ℝ) f ξ h η x y}, IsReduced γ → γ.n = 1 ∧
      ∀ i, (arc x.proj y.proj).Reparam (γ.seg i) := by
    intro γ hγ
    obtain ⟨hn, hv⟩ := horizontal_of_isReduced hf hcrit hγ hx hy
    refine ⟨hn, fun i => ?_⟩
    have := reparam_arc (isEmbedding_seg γ i) (hγ i) (snd_eq_zero_of_horizontal hcrit γ i (hv i))
    rwa [γ.start i (by omega), γ.finish i (by omega)] at this
  exact ⟨(key hγ).1.trans (key hγ').1.symm, fun i =>
    reparam_trans (reparam_symm ((key hγ).2 i)) ((key hγ').2 _)⟩

/-- Two Z-paths for `w ^ 2` without constant pieces between points of the zero section are
equivalent. -/
theorem equivalent_sq {γ γ' : Bundle.ZPath 𝓘(ℝ) (fun z : Line => z.2 ^ 2) ξ h η x y}
    (hγ : IsReduced γ) (hγ' : IsReduced γ') (hx : x.2 = 0) (hy : y.2 = 0) : γ.Equivalent γ' :=
  equivalent_of_isReduced (fun _ => sq_eq_zero_iff) (fun _ => mem_fiberwiseCriticalSet_sq.1)
    hγ hγ' hx hy

/-- Two Z-paths for `-w ^ 2` without constant pieces between points of the zero section are
equivalent. -/
theorem equivalent_neg_sq {γ γ' : Bundle.ZPath 𝓘(ℝ) (fun z : Line => -(z.2 ^ 2)) ξ h η x y}
    (hγ : IsReduced γ) (hγ' : IsReduced γ') (hx : x.2 = 0) (hy : y.2 = 0) : γ.Equivalent γ' :=
  equivalent_of_isReduced (fun _ => neg_eq_zero.trans sq_eq_zero_iff)
    (fun _ => mem_fiberwiseCriticalSet_neg_sq.1) hγ hγ' hx hy

/-- Any two Z-paths for `w ^ 2` between points of the zero section are the same up to constant
pieces. -/
theorem samePath_sq (γ γ' : Bundle.ZPath 𝓘(ℝ) (fun z : Line => z.2 ^ 2) ξ h η x y)
    (hx : x.2 = 0) (hy : y.2 = 0) : SamePath γ γ' :=
  samePath_iff.2 (equivalent_sq (isReduced_reduce γ) (isReduced_reduce γ') hx hy)

/-- Any two Z-paths for `-w ^ 2` between points of the zero section are the same up to constant
pieces. -/
theorem samePath_neg_sq (γ γ' : Bundle.ZPath 𝓘(ℝ) (fun z : Line => -(z.2 ^ 2)) ξ h η x y)
    (hx : x.2 = 0) (hy : y.2 = 0) : SamePath γ γ' :=
  samePath_iff.2 (equivalent_neg_sq (isReduced_reduce γ) (isReduced_reduce γ') hx hy)

/-- The curve `t ↦ -t` is a flow line of the field `-1` of the base. -/
theorem isBaseFlowLine_neg :
    PathSegment.IsBaseFlowLine 𝓘(ℝ) (fun _ : ℝ => (1 : ℝ)) ⟨0, 1, fun t => -t⟩ :=
  ⟨zero_lt_one, ⟨zero_le_one, continuous_neg.continuousOn, neg_injective.injOn⟩,
    PathSegment.isRegular_of_hasDerivAt contDiff_neg (fun t _ => hasDerivAt_neg t)
      fun _ _ _ => neg_ne_zero.2 one_ne_zero,
    fun t _ => ⟨1, one_pos, hasMFDerivAt_iff_hasFDerivAt.2
      ((hasDerivAt_neg t).congr_deriv (congrArg Neg.neg (one_smul ℝ (1 : ℝ))).symm)⟩⟩

/-- The Z-path along the zero section from `0` to `-1`, for a function that is critical there, the
height `b` of the base and the field `1`. -/
def slide (hf : ∀ z : Line, z.2 = 0 → z ∈ fiberwiseCriticalSet f) :
    Bundle.ZPath 𝓘(ℝ) f ξ (fun b => b) (fun _ => (1 : ℝ)) ⟨0, 0⟩ ⟨-1, 0⟩ where
  n := 1
  seg _ := ⟨0, 1, fun t => ⟨-t, 0⟩⟩
  vertical _ := false
  pos := one_pos
  descending _ := neg_le_neg zero_le_one
  start _ _ := by simp
  finish _ _ := by simp
  chain i j hij := by omega
  alternate i j hij := by omega
  flowLine _ h := absurd h (by decide)
  horizontal _ _ := by
    have hc : Continuous fun t : ℝ => (⟨-t, 0⟩ : Line) :=
      (Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp
        (continuous_neg.prodMk continuous_const)
    refine ⟨⟨⟨zero_le_one, hc.continuousOn, fun s _ t _ h => neg_injective
      (congrArg (fun z : Line => z.proj) h)⟩, _, ⟨⟨0, 0⟩, hf _ rfl, rfl⟩, fun t _ => ?_⟩,
      zero_lt_one, isBaseFlowLine_neg⟩
    exact (isPreconnected_range hc).subset_connectedComponentIn ⟨0, by simp⟩
      (range_subset_iff.2 fun t => hf _ rfl) ⟨t, rfl⟩
  single _ _ := zero_lt_one

end ComplementaryLemmas.ZPath.ZeroSection

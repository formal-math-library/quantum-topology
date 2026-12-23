import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Lemmas.ComplementaryLemmas.MorseTheory.CrossingField
import Canon.Lemmas.ComplementaryLemmas.MorseTheory.PairIndices
import Canon.Lemmas.Links2.Morse.SphereGradient
import Canon.Published2.Morse.GradientLike.Sanity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Order.IntermediateValue

namespace FiberwiseMorseSanity

open Set Filter Bundle Manifold
open ComplementaryLemmas.CancellingPair ComplementaryLemmas.CrossingField
open scoped Manifold ContDiff Topology

noncomputable section

/-- The trivial line bundle over `ℝ`. -/
abbrev T := TotalSpace ℝ (Bundle.Trivial ℝ ℝ)

/-- The point of the model space of dimension zero. -/
abbrev Pt := EuclideanSpace ℝ (Fin 0)

@[simp] lemma fiberPoint_triv (b w : ℝ) : (fiberPoint b w : T) = ⟨b, w⟩ := rfl

lemma continuous_mk (b : ℝ) : Continuous fun w : ℝ ↦ (⟨b, w⟩ : T) :=
  (Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp (continuous_const.prodMk continuous_id)

lemma continuous_snd' : Continuous fun x : T ↦ x.2 :=
  continuous_snd.comp (Bundle.Trivial.homeomorphProd ℝ ℝ).continuous

/-- The fibre coordinate is smooth for Mathlib's charts `FiberBundle.chartedSpace` on `T`. -/
lemma contMDiff_snd_triv : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ fun x : T ↦ x.2 :=
  (((trivializationAt ℝ (Bundle.Trivial ℝ ℝ) 0).contMDiff_iff (IB := 𝓘(ℝ)) (n := ∞)
    (f := id) fun _ ↦ mem_univ _).1 contMDiff_id).2

/-- Mathlib's extended chart of `T` at any point is `y ↦ (y.proj, y.2)`. -/
lemma extChartAt_triv (x y : T) : extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) x y = (y.proj, y.2) := by
  rw [FiberBundle.extChartAt]
  simp
  rfl

lemma extChartAt_triv_source (x : T) : (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) x).source = univ := by
  rw [FiberBundle.extChartAt]
  simp [chartAt_self_eq]

lemma fderiv_eq_smul {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y) :
    fderiv ℝ g = fun y ↦ g' y • (1 : ℝ →L[ℝ] ℝ) := by
  funext y
  rw [(hg y).hasFDerivAt.fderiv]
  ext
  simp

lemma mfderiv_real_eq_zero_iff {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y) (y : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) g y = 0 ↔ g' y = 0 := by
  rw [mfderiv_eq_fderiv, (hg y).hasFDerivAt.fderiv]
  constructor
  · intro h
    have h1 : ContinuousLinearMap.toSpanSingleton ℝ (g' y) 1 = (0 : ℝ →L[ℝ] ℝ) 1 := by
      rw [h]
      rfl
    simpa using h1
  · intro h
    have h1 : ContinuousLinearMap.toSpanSingleton ℝ (g' y) = 0 := by
      ext
      simp [h]
    exact h1

lemma chartHessian_real (g : ℝ → ℝ) (x u v : ℝ) {g' g'' : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : ∀ y, HasDerivAt g' (g'' y) y) :
    secondDerivInChart 𝓘(ℝ) g x u v = g'' x * u * v := by
  have e : secondDerivInChart 𝓘(ℝ) g x = fderiv ℝ (fderiv ℝ g) x := by
    simp [secondDerivInChart, chartAt_self_eq]
  rw [e, fderiv_eq_smul hg, ((hg' x).smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.fderiv]
  simp
  ring

lemma isMorseFunction_real {g g' g'' : ℝ → ℝ} (hs : ContDiff ℝ ∞ g)
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : ∀ y, HasDerivAt g' (g'' y) y)
    (hnd : ∀ y, g' y = 0 → g'' y ≠ 0) : HasBijectiveCriticalHessian 𝓘(ℝ) g := by
  refine ⟨contMDiff_iff_contDiff.2 hs, fun y hy ↦ ?_⟩
  have hne := hnd y ((mfderiv_real_eq_zero_iff hg y).1 hy)
  refine ⟨fun u v huv ↦ ?_, fun φ ↦ ⟨φ 1 / g'' y, ?_⟩⟩
  · have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) huv
    simp only [chartHessian_real g y _ _ hg hg', mul_one] at this
    exact mul_left_cancel₀ hne this
  · ext
    rw [chartHessian_real g y _ _ hg hg']
    field_simp

lemma not_isMorseFunction_real {g g' g'' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) (y : ℝ) (h1 : g' y = 0) (h2 : g'' y = 0) :
    ¬ HasBijectiveCriticalHessian 𝓘(ℝ) g := by
  rintro ⟨-, h⟩
  have hy : mfderiv 𝓘(ℝ) 𝓘(ℝ) g y = 0 := (mfderiv_real_eq_zero_iff hg y).2 h1
  have key : secondDerivInChart 𝓘(ℝ) g y 1 = secondDerivInChart 𝓘(ℝ) g y 0 := by
    ext
    rw [chartHessian_real g y _ _ hg hg', chartHessian_real g y _ _ hg hg', h2]
    ring
  exact one_ne_zero ((h y hy).1 key)

lemma morseIndex_real_pos {g g' g'' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) {x : ℝ} (hx : 0 < g'' x) : morseIndex 𝓘(ℝ) g x = 0 := by
  refine IsGreatest.csSup_eq ⟨⟨⊥, by simp, by simp⟩, ?_⟩
  rintro n ⟨V, rfl, hV⟩
  have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv ↦ by
    by_contra hne
    have h := hV v hv hne
    rw [chartHessian_real g x _ _ hg hg'] at h
    nlinarith [mul_pos hx (mul_self_pos.2 hne)]
  subst this
  simp

lemma morseIndex_real_neg {g g' g'' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) {x : ℝ} (hx : g'' x < 0) : morseIndex 𝓘(ℝ) g x = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨⊤, by simp, fun v _ hv ↦ ?_⟩, ?_⟩
  · rw [chartHessian_real g x _ _ hg hg']
    nlinarith [mul_self_pos.2 hv]
  · rintro n ⟨V, rfl, -⟩
    simpa using V.finrank_le

lemma contMDiff_section_model {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {η : V → V}
    (hη : ContDiff ℝ ∞ η) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ fun b ↦ (⟨b, η b⟩ : TangentBundle 𝓘(ℝ, V) V) :=
  fun x ↦ (Bundle.contMDiffAt_section x).2 <| by
    simpa [trivializationAt_model_space_apply] using (contMDiff_iff_contDiff.2 hη).contMDiffAt

lemma continuous_of_contMDiff_section {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : V → V}
    (hη : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ fun b ↦ (⟨b, η b⟩ : TangentBundle 𝓘(ℝ, V) V)) :
    Continuous η :=
  continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp hη.continuous)

lemma hasDerivAt_sq (y : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

lemma hasDerivAt_cube (y : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * y ^ 2) y := by
  simpa using hasDerivAt_pow 3 y

lemma hasDerivAt_const_mul (c y : ℝ) : HasDerivAt (fun w : ℝ ↦ c * w) c y := by
  simpa using (hasDerivAt_id y).const_mul c

lemma hasDerivAt_cubic (y : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) (y ^ 2 - y) y :=
  (((hasDerivAt_cube y).div_const 3).sub ((hasDerivAt_sq y).div_const 2)).congr_deriv (by ring)

lemma hasDerivAt_cubic' (y : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 2 - w) (2 * y - 1) y :=
  (hasDerivAt_sq y).sub (hasDerivAt_id y)

/-- `w ↦ w²` is a Morse function on `ℝ`. -/
theorem isMorseFunction_sq : HasBijectiveCriticalHessian 𝓘(ℝ) fun w : ℝ ↦ w ^ 2 :=
  isMorseFunction_real (contDiff_id.pow 2) hasDerivAt_sq (hasDerivAt_const_mul 2)
    fun _ _ ↦ two_ne_zero

/-- `w ↦ w³` is not Morse: its critical point `0` is degenerate. -/
theorem not_isMorseFunction_cube : ¬ HasBijectiveCriticalHessian 𝓘(ℝ) fun w : ℝ ↦ w ^ 3 :=
  not_isMorseFunction_real (g' := fun y ↦ 3 * y ^ 2) (g'' := fun y ↦ 6 * y)
    hasDerivAt_cube (fun y ↦ ((hasDerivAt_sq y).const_mul 3).congr_deriv (by ring)) 0
    (by simp) (by simp)

/-- On the trivial line bundle, `x ↦ x.2²` is fiberwise Morse. -/
theorem isFiberwiseMorse_sq : HasFibrewiseBijectiveHessian 𝓘(ℝ) fun x : T ↦ x.2 ^ 2 :=
  ⟨(contDiff_id.pow 2).comp_contMDiff contMDiff_snd_triv, fun _ ↦ isMorseFunction_sq⟩

/-- The bundle projection `x ↦ x.proj` is smooth but not fiberwise Morse: it is constant on
fibres, so every point is a degenerate fibre-critical point. -/
theorem not_isFiberwiseMorse_proj : ¬ HasFibrewiseBijectiveHessian 𝓘(ℝ) fun x : T ↦ x.proj := by
  rintro ⟨-, h⟩
  exact not_isMorseFunction_real (g := fun _ : ℝ ↦ (0 : ℝ)) (g' := fun _ ↦ 0) (g'' := fun _ ↦ 0)
    (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _) 0 rfl rfl (h 0)

/-- The Morse index of `-w²` at its maximum `0` is `1`. -/
theorem morseIndex_neg_sq : morseIndex 𝓘(ℝ) (fun w : ℝ ↦ -w ^ 2) 0 = 1 :=
  morseIndex_real_neg (g' := fun y ↦ -(2 * y)) (g'' := fun _ ↦ -2)
    (fun y ↦ (hasDerivAt_sq y).neg) (fun y ↦ (hasDerivAt_const_mul 2 y).neg)
    (by norm_num)

/-- The Morse index of `w²` at its minimum `0` is `0`. -/
theorem morseIndex_sq : morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 2) 0 = 0 :=
  morseIndex_real_pos hasDerivAt_sq (hasDerivAt_const_mul 2) (by norm_num)

lemma not_continuous_sign_comp {u : ℝ → ℝ} {a c : ℝ} (ha : u a < 0) (hc : 0 < u c) :
    ¬ Continuous fun w ↦ Real.sign (u w) := by
  intro hcont
  obtain ⟨w, hw⟩ := intermediate_value_univ a c hcont
    (show (1 / 2 : ℝ) ∈ Icc _ _ by
      simp only [Real.sign_of_neg ha, Real.sign_of_pos hc]; norm_num)
  rcases Real.sign_apply_eq (u w) with h | h | h <;> simp only [h] at hw <;> norm_num at hw

/-- Dimension zero: on a point, the zero function with the zero field is an h-gradient. Its one
point is both the critical point of index `0` and that of index `k = 0`. -/
theorem isHGradient_point : IsHGradient 𝓘(ℝ, Pt) (fun _ : Pt ↦ (0 : ℝ)) fun _ ↦ 0 := by
  have hs : ∀ v : Pt, v = 0 := fun v ↦ by ext i; exact i.elim0
  have hg := Published2.Morse.GradientLikeSanity.isGradientLike_standardField 0 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hg
  refine ⟨(funext fun v ↦ hs _ : Published2.Morse.standardField 0 = fun _ : Pt ↦ (0 : Pt)) ▸ hg,
    fun b i hi ↦ ⟨b, ⟨mem_pathComponent_self b, isCriticalPoint_iff_fderiv.2
      ⟨differentiableAt_const 0, fderiv_const_apply 0⟩, ?_⟩, fun c _ ↦ (hs c).trans (hs b).symm⟩⟩
  have hi0 : i = 0 := by
    rcases hi with rfl | rfl
    · rfl
    · simp [finrank_euclideanSpace]
  rw [hi0]
  exact morseIndex_eq_zero_of_nonneg fun u ↦ by rw [hs u]; simp

/-- **Example.** The function `pair` on the line, with one minimum and one maximum, and its
gradient-like field are an h-gradient. -/
theorem isHGradient_pair : IsHGradient 𝓘(ℝ) pair field := by
  refine ⟨isGradientLike, fun b i hi ↦ ?_⟩
  rw [Module.finrank_self] at hi
  obtain ⟨c, hc, hu⟩ := existsUnique_isCriticalPoint hi
  exact ⟨c, ⟨PathConnectedSpace.joined b c, hc⟩, fun d hd ↦ hu d hd.2⟩

/-- A flat field is rejected: the third power of the field vanishes to third order at the critical
points of `pair`, so it is linear in no coordinates there. -/
theorem not_isHGradient_flat : ¬ IsHGradient 𝓘(ℝ) pair fun b ↦ field b ^ 3 := by
  intro h
  obtain ⟨n, k, φ, -, hφ⟩ := h.1.exists_chart 0 (isCriticalPoint_pair_iff.2 (.inl rfl))
  have hd : HasFDerivAt (fun b ↦ field b ^ 3) (0 : ℝ →L[ℝ] ℝ) 0 := by
    have h1 := (contDiff_field.differentiable (by simp) 0).hasFDerivAt.pow 3
    have h2 : field 0 = 0 := field_eq_zero_iff.2 (.inl rfl)
    simpa [h2] using h1
  have := (Published2.Morse.GradientLikeSanity.linearisation_of_isLinearChart hd hφ).1 1
  simp at this

/-- No field is an h-gradient of `b²` on `ℝ`: this function has no critical point of index
`k = 1`. -/
theorem not_isHGradient_sq (η : ℝ → ℝ) : ¬ IsHGradient 𝓘(ℝ) (fun b : ℝ ↦ b ^ 2) η := by
  rintro ⟨-, h⟩
  obtain ⟨c, ⟨-, hc, hi⟩, -⟩ := h 0 1 (Or.inr (by simp))
  have hd : deriv (fun b : ℝ ↦ b ^ 2) = fun b ↦ 2 * b := funext fun b ↦ (hasDerivAt_sq b).deriv
  have hi0 : morseIndexB 𝓘(ℝ) (fun b : ℝ ↦ b ^ 2) c = 0 :=
    Published2.Morse.Line.morseIndexB_eq_zero
      (by rw [hd, (hasDerivAt_const_mul 2 c).deriv]; exact two_pos)
  exact zero_ne_one (hi0.symm.trans hi)

/-- **Example.** Each sphere of positive dimension has an h-gradient, that of a function with one
minimum, one maximum and no other critical points. -/
theorem exists_isHGradient_sphere {n : ℕ} (hn : n ≠ 0) :
    ∃ (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
      (η : ∀ x, TangentSpace (𝓡 n) x), IsHGradient (𝓡 n) h η := by
  obtain ⟨h, η, p, q, hpq, hη, hcrit, -, -, hp, hq⟩ :=
    Published2.Morse.exists_isGradientLike_poles n one_pos
  have hc : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero hn)
  refine ⟨h, η, hη, fun b i hi ↦ ?_⟩
  rw [finrank_euclideanSpace_fin] at hi
  rcases hi with rfl | rfl
  · refine ⟨p, ⟨PathConnectedSpace.joined b p, (hcrit p).2 (.inl rfl), hp⟩, fun c ⟨_, hc, hi⟩ ↦
      ((hcrit c).1 hc).resolve_right ?_⟩
    rintro rfl
    exact hn (hq.symm.trans hi)
  · refine ⟨q, ⟨PathConnectedSpace.joined b q, (hcrit q).2 (.inr rfl), hq⟩, fun c ⟨_, hc, hi⟩ ↦
      ((hcrit c).1 hc).resolve_left ?_⟩
    rintro rfl
    exact hn (hi.symm.trans hp)

/-- `0` is the base point of `ℝ` for `h = -b²` (its maximal point). -/
theorem isHBasePoint_neg_sq : IsHBasePoint (fun b : ℝ ↦ -b ^ 2) 0 :=
  fun b _ ↦ by nlinarith [sq_nonneg b]

/-- Exclusion: `1` is not the base point of `ℝ` for `h = -b²`: `0` lies in its path component
(`ℝ` is path-connected) and `h 0 = 0 > -1 = h 1`. -/
theorem not_isHBasePoint_neg_sq_one : ¬ IsHBasePoint (fun b : ℝ ↦ -b ^ 2) 1 := by
  intro h
  have := h 0 (PathConnectedSpace.joined 1 0)
  norm_num at this

lemma isPreconnected_level (c : ℝ) : IsPreconnected {x : T | x.2 = c} := by
  have : {x : T | x.2 = c} = range fun b : ℝ ↦ (⟨b, c⟩ : T) := by
    ext ⟨b, w⟩
    constructor
    · rintro (rfl : w = c)
      exact ⟨b, rfl⟩
    · rintro ⟨b', h⟩
      exact (congrArg (fun z : T ↦ z.2) h).symm
  rw [this]
  exact isPreconnected_range ((Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp
    (continuous_id.prodMk continuous_const))

/-- For `f = x.2² + x.proj` the fiberwise critical set is the zero section `{x.2 = 0}` (the
critical set of `f` on the total space is empty). -/
theorem fiberwiseCriticalSet_sq_add :
    fiberwiseCriticalSet (fun x : T ↦ x.2 ^ 2 + x.proj) = {x | x.2 = 0} := by
  ext x
  show fderiv ℝ (fun w : ℝ ↦ w ^ 2 + x.proj) x.2 = 0 ↔ x.2 = 0
  rw [fderiv_add_const, fderiv_eq_smul hasDerivAt_sq]
  constructor
  · intro h
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
  · intro h
    simp [h]

/-- The zero section is a critical locus of `x.2² + x.proj`. -/
theorem isCriticalLocus_sq_add : IsCriticalLocus (fun x : T ↦ x.2 ^ 2 + x.proj) {x | x.2 = 0} := by
  refine ⟨⟨0, 0⟩, by rw [fiberwiseCriticalSet_sq_add]; rfl, ?_⟩
  rw [fiberwiseCriticalSet_sq_add]
  exact subset_antisymm ((isPreconnected_level 0).subset_connectedComponentIn rfl subset_rfl)
    (connectedComponentIn_subset _ _)

/-- The cubic fiberwise function `x.2³/3 - x.2²/2`. -/
def fCubic : T → ℝ := fun x ↦ x.2 ^ 3 / 3 - x.2 ^ 2 / 2

/-- Its gradient `x.2² - x.2`, as a vertical field. -/
def ξCubic : T → ℝ := fun x ↦ x.2 ^ 2 - x.2

lemma fiberwiseCriticalSet_cubic : fiberwiseCriticalSet fCubic = {x | x.2 = 0 ∨ x.2 = 1} := by
  ext x
  show fderiv ℝ (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) x.2 = 0 ↔ _
  rw [fderiv_eq_smul hasDerivAt_cubic]
  constructor
  · intro h
    have h' : x.2 ^ 2 - x.2 = 0 := by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
    have : x.2 * (x.2 - 1) = 0 := by rw [← h']; ring
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> simp [h]

lemma snd_eq_of_mem_cc {x y : T} (hx : x ∈ fiberwiseCriticalSet fCubic)
    (hy : y ∈ connectedComponentIn (fiberwiseCriticalSet fCubic) x) : y.2 = x.2 := by
  have himg : IsPreconnected
      ((fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fCubic) x) :=
    isPreconnected_connectedComponentIn.image _ continuous_snd'.continuousOn
  have hxm : x.2 ∈ (fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fCubic) x :=
    ⟨x, mem_connectedComponentIn hx, rfl⟩
  have hym : y.2 ∈ (fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fCubic) x :=
    ⟨y, hy, rfl⟩
  have key : ∀ z ∈ (fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fCubic) x,
      z = 0 ∨ z = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have := connectedComponentIn_subset _ _ hz
    rwa [fiberwiseCriticalSet_cubic] at this
  by_contra hne
  have h01 : (0 : ℝ) ∈ (fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fCubic) x ∧
      (1 : ℝ) ∈ (fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fCubic) x := by
    rcases key _ hxm with h1 | h1 <;> rcases key _ hym with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · exact ⟨by rw [← h1]; exact hxm, by rw [← h2]; exact hym⟩
    · exact ⟨by rw [← h2]; exact hym, by rw [← h1]; exact hxm⟩
    · exact absurd (h2.trans h1.symm) hne
  obtain ⟨z, hz, hz'⟩ := himg.Icc_subset h01.1 h01.2
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  rcases key z.2 ⟨z, hz, rfl⟩ with h | h <;> linarith [show z.2 = 1 / 2 from hz']

lemma cc_cubic (c : ℝ) (hc : c = 0 ∨ c = 1) :
    connectedComponentIn (fiberwiseCriticalSet fCubic) ⟨0, c⟩ = {x : T | x.2 = c} := by
  have hx : (⟨0, c⟩ : T) ∈ fiberwiseCriticalSet fCubic := by
    rw [fiberwiseCriticalSet_cubic]; exact hc
  refine subset_antisymm (fun y hy ↦ snd_eq_of_mem_cc hx hy) ?_
  refine (isPreconnected_level c).subset_connectedComponentIn rfl fun y hy ↦ ?_
  rw [fiberwiseCriticalSet_cubic]
  show y.2 = 0 ∨ y.2 = 1
  rw [show y.2 = c from hy]
  exact hc

/-- Each of the two levels `{x.2 = 0}`, `{x.2 = 1}` is a critical locus of the cubic. -/
theorem isCriticalLocus_cubic (c : ℝ) (hc : c = 0 ∨ c = 1) :
    IsCriticalLocus fCubic {x : T | x.2 = c} :=
  ⟨⟨0, c⟩, by rw [fiberwiseCriticalSet_cubic]; exact hc, (cc_cubic c hc).symm⟩

/-- The whole critical set of the cubic (two disjoint lines) is not a critical locus. -/
theorem not_isCriticalLocus_cubic : ¬ IsCriticalLocus fCubic (fiberwiseCriticalSet fCubic) := by
  rintro ⟨x, hx, hp⟩
  have h0 : (⟨0, 1⟩ : T) ∈ connectedComponentIn (fiberwiseCriticalSet fCubic) x := by
    rw [← hp, fiberwiseCriticalSet_cubic]; exact Or.inr rfl
  have h1 : (⟨0, 0⟩ : T) ∈ connectedComponentIn (fiberwiseCriticalSet fCubic) x := by
    rw [← hp, fiberwiseCriticalSet_cubic]; exact Or.inl rfl
  have e0 := snd_eq_of_mem_cc hx h0
  have e1 := snd_eq_of_mem_cc hx h1
  have : (1 : ℝ) = 0 := e0.trans e1.symm
  norm_num at this

/-- On a trivial bundle over `ℝ` a field that is the same gradient-like field on all fibres is a
v-gradient. -/
lemma isVGradient_triv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : TotalSpace F (Bundle.Trivial ℝ F) → ℝ} {η : F → F}
    (h1 : ∀ b, Published2.Morse.IsGradientLike 𝓘(ℝ, F) (fiberRep f b) η) (h2 : ContDiff ℝ ∞ η) :
    IsVGradient 𝓘(ℝ) f fun x ↦ η x.2 := by
  refine ⟨h1, fun b ↦ ?_⟩
  show ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
    (fun z : ℝ × F ↦ fderiv ℝ (fun w : F ↦ w) z.2 (η z.2)) _
  simp only [fderiv_fun_id, ContinuousLinearMap.id_apply]
  exact (h2.comp_contMDiff contMDiff_snd).contMDiffOn

/-- **Example.** On each fibre of the trivial line bundle the function `pair`, with one minimum and
one maximum, has its gradient-like field as a v-gradient. -/
theorem isVGradient_pair : IsVGradient 𝓘(ℝ) (fun x : T ↦ pair x.2) fun x ↦ field x.2 :=
  isVGradient_triv (fun _ ↦ isGradientLike) contDiff_field

/-- The opposite of this field is no v-gradient: the function decreases along it. -/
theorem not_isVGradient_pair_neg :
    ¬ IsVGradient 𝓘(ℝ) (fun x : T ↦ pair x.2) fun x ↦ -field x.2 := by
  intro h
  have hc : ¬ IsCriticalPoint 𝓘(ℝ) pair 1 := isCriticalPoint_pair_iff.not.2 (by norm_num)
  have h1 : (0 : ℝ) < fderiv ℝ pair 1 (field 1) := by
    have := isGradientLike.pos 1 hc
    rwa [mfderiv_eq_fderiv] at this
  have h2 : (0 : ℝ) < fderiv ℝ pair 1 (-field 1) := by
    have := (h.1 0).pos 1 hc
    rwa [mfderiv_eq_fderiv] at this
  rw [map_neg] at h2
  linarith

/-- A discontinuous vertical field along which the function increases, the sign of the field, is no
v-gradient: it is not smooth along the fibres. -/
theorem not_isVGradient_pair_sign :
    ¬ IsVGradient 𝓘(ℝ) (fun x : T ↦ pair x.2) fun x ↦ Real.sign (field x.2) :=
  fun h ↦ not_continuous_sign_comp (u := field) (a := 1 / 4) (c := 1)
    (field_neg (by norm_num) (by norm_num)) (field_pos_of_half_lt (by norm_num))
    (continuous_of_contMDiff_section (h.1 0).contMDiff_field)

/-- **Example.** On the fibres of the trivial plane bundle the saddle function `x₁² - x₀²` has the
v-gradient `(-x₀, x₁)`. -/
theorem isVGradient_saddle :
    IsVGradient (E := Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ) (fun x ↦ saddle x.2)
      fun x ↦ Published2.Morse.standardField 1 x.2 := by
  refine isVGradient_triv (fun b ↦ ?_) ?_
  · have e : (fiberRep (E := Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ saddle x.2) b) = fun v : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, if (i : ℕ) < 1 then -v i ^ 2 else v i ^ 2 := funext fun v ↦ by
      show v 1 ^ 2 - v 0 ^ 2 = _
      simp [Fin.sum_univ_two]
      ring
    rw [e]
    exact Published2.Morse.GradientLikeSanity.isGradientLike_standardField 2 1
  · refine contDiff_euclidean.2 fun i ↦ ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- A field that is flat at the saddle is rejected: the saddle function increases along `crossing`
off the origin, but this field is linear in no coordinates there. -/
theorem not_isVGradient_crossing :
    ¬ IsVGradient (E := Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ) (fun x ↦ saddle x.2)
      fun x ↦ crossing x.2 := by
  intro h
  have h0 : IsCriticalPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) saddle 0 :=
    isCriticalPoint_iff_fderiv.2 ⟨contDiff_saddle.differentiable (by simp) 0,
      (fderiv_saddle_eq_zero_iff 0).2 rfl⟩
  obtain ⟨n, k, φ, -, hφ⟩ := (h.1 0).exists_chart 0 h0
  have := (Published2.Morse.GradientLikeSanity.linearisation_of_isLinearChart
    hasFDerivAt_crossing_zero hφ).1 (EuclideanSpace.single 0 1)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) this

/-- The field `crossing` shows what the linear coordinates are for: without them the ascending
manifold of a saddle may contain the two lines `x₀ = x₁ / 2` and `x₀ = -x₁ / 2` of each fibre, which
cross at the saddle. -/
theorem mem_ascending_crossing (b : ℝ) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w 0 = w 1 / 2 ∨ w 0 = -(w 1 / 2)) :
    (⟨b, w⟩ : TotalSpace _ (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 2)))) ∈
      ascendingManifold (fun x ↦ crossing x.2) {x | x.2 = 0} := by
  obtain ⟨γ, hγ, h0, hlim⟩ := exists_orbit_tendsto hw
  refine ⟨γ, hγ, h0, ⟨b, 0⟩, rfl, ?_⟩
  exact ((Bundle.Trivial.homeomorphProd ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
    (continuous_const.prodMk continuous_id)).tendsto 0 |>.comp hlim

lemma trajectory_sigmoid (b s : ℝ) :
    IsVerticalTrajectory ξCubic b fun t ↦ Real.sigmoid (t + s) := by
  intro t
  refine ((Real.hasDerivAt_sigmoid (t + s)).comp t ((hasDerivAt_id t).add_const s)).congr_deriv ?_
  show Real.sigmoid (t + s) * (1 - Real.sigmoid (t + s)) * 1 =
    -(Real.sigmoid (t + s) ^ 2 - Real.sigmoid (t + s))
  ring

/-- `(b, sigmoid s)` lies in the descending manifold of the maximum locus `{x.2 = 0}`: its
`-ξ`-trajectory `sigmoid (t + s)` tends to `0` as `t → -∞`. -/
theorem sigmoid_mem_descending (b s : ℝ) :
    (⟨b, Real.sigmoid s⟩ : T) ∈ descendingManifold ξCubic {x : T | x.2 = 0} := by
  refine ⟨fun t ↦ Real.sigmoid (t + s), trajectory_sigmoid b s, ?_, ⟨b, 0⟩, rfl, ?_⟩
  · show Real.sigmoid (0 + s) = Real.sigmoid s
    rw [zero_add]
  exact ((continuous_mk b).tendsto 0).comp
    (Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id))

/-- `(b, sigmoid s)` lies in the ascending manifold of the minimum locus `{x.2 = 1}`. -/
theorem sigmoid_mem_ascending (b s : ℝ) :
    (⟨b, Real.sigmoid s⟩ : T) ∈ ascendingManifold ξCubic {x : T | x.2 = 1} := by
  refine ⟨fun t ↦ Real.sigmoid (t + s), trajectory_sigmoid b s, ?_, ⟨b, 1⟩, rfl, ?_⟩
  · show Real.sigmoid (0 + s) = Real.sigmoid s
    rw [zero_add]
  exact ((continuous_mk b).tendsto 1).comp
    (Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id))

lemma fCubic_antitone {b : ℝ} {γ : ℝ → ℝ} (hγ : IsVerticalTrajectory ξCubic b γ) :
    Antitone fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2 :=
  antitone_of_hasDerivAt_nonpos (f' := fun t ↦ -(γ t ^ 2 - γ t) ^ 2)
    (fun t ↦ ((hasDerivAt_cubic (γ t)).comp t (hγ t)).congr_deriv
      (show (γ t ^ 2 - γ t) * -(γ t ^ 2 - γ t) = _ by ring))
    fun t ↦ by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (γ t ^ 2 - γ t)]

/-- Exclusion: the maximum point `(b, 0)` is not in the descending manifold of the minimum locus
`{x.2 = 1}`: `f` decreases along `-ξ`-trajectories and `f(0) = 0 > -1/6 = f(1)`. -/
theorem not_mem_descending_cubic (b : ℝ) :
    (⟨b, 0⟩ : T) ∉ descendingManifold ξCubic {x : T | x.2 = 1} := by
  rintro ⟨γ, hγ, h0, y, hy, hlim⟩
  have hlim' : Tendsto γ atBot (𝓝 1) := by
    have := (continuous_snd'.tendsto y).comp hlim
    rwa [show y.2 = 1 from hy] at this
  have hf : Tendsto (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) atBot (𝓝 ((1 : ℝ) ^ 3 / 3 - 1 ^ 2 / 2)) :=
    ((hlim'.pow 3).div_const 3).sub ((hlim'.pow 2).div_const 2)
  have hle : ∀ᶠ t in atBot, (0 : ℝ) ≤ γ t ^ 3 / 3 - γ t ^ 2 / 2 := by
    filter_upwards [eventually_le_atBot 0] with t ht
    have := fCubic_antitone hγ ht
    simp only [show γ 0 = 0 from h0] at this
    norm_num at this
    linarith
  have := ge_of_tendsto hf hle
  norm_num at this

lemma mem_descending_zero (b w : ℝ) (hw : w ∈ Icc (0 : ℝ) (1 / 2)) :
    (⟨b, w⟩ : T) ∈ descendingManifold ξCubic {x : T | x.2 = 0} := by
  rcases hw.1.eq_or_lt with rfl | hpos
  · refine ⟨fun _ ↦ 0, fun t ↦ ?_, rfl, ⟨b, 0⟩, rfl, tendsto_const_nhds⟩
    show HasDerivAt (fun _ ↦ (0 : ℝ)) (-((0 : ℝ) ^ 2 - 0)) t
    simpa using hasDerivAt_const t (0 : ℝ)
  · obtain ⟨s, rfl⟩ : w ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨hpos, by linarith [hw.2]⟩
    exact sigmoid_mem_descending b s

lemma span_tangentCone_descending_zero (b : ℝ) :
    Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨b, w⟩ : T) ∈ descendingManifold ξCubic {x : T | x.2 = 0}} 0) = ⊤ := by
  have h1 : (1 / 2 : ℝ) ∈ tangentConeAt ℝ
      {w : ℝ | (⟨b, w⟩ : T) ∈ descendingManifold ξCubic {x : T | x.2 = 0}} 0 := by
    have := mem_tangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1 / 2)
      (s := {w : ℝ | (⟨b, w⟩ : T) ∈ descendingManifold ξCubic {x : T | x.2 = 0}})
      (by rw [segment_eq_Icc (by norm_num)]; exact fun w hw ↦ mem_descending_zero b w hw)
    simpa using this
  refine eq_top_iff.2 fun v _ ↦ ?_
  have := Submodule.smul_mem _ (2 * v) (Submodule.subset_span h1)
  convert this using 1
  simp only [smul_eq_mul]
  ring

/-- Clause (2), non-vacuous case: the descending manifold of the maximum locus `{x.2 = 0}` of the
cubic (fibrewise the interval `[0, 1)`, vertical tangent line `ℝ`) is fiberwise orientable along
the locus, with `k = 1` and the form `v ↦ v 0`. -/
theorem isFiberwiseOrientableAlong_cubic :
    IsFiberwiseOrientableAlong (descendingManifold ξCubic {x : T | x.2 = 0}) {x : T | x.2 = 0} := by
  unfold IsFiberwiseOrientableAlong
  intro V τ
  refine ⟨1, fun _ ↦ AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id, fun x hx ↦ ?_⟩
  have hV : V x = ⊤ := by
    show Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξCubic {x : T | x.2 = 0}} x.2) = ⊤
    rw [show x.2 = 0 from hx]
    exact span_tangentCone_descending_zero x.proj
  refine ⟨by rw [hV]; simp, ⟨fun _ ↦ 1, fun _ ↦ by rw [hV]; trivial, by simp⟩,
    AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id, Eventually.of_forall fun y v _ ↦ ?_⟩
  show 0 < v 0 ↔ 0 < fderiv ℝ (fun w : ℝ ↦ w) y.2 (v 0)
  simp [fderiv_fun_id]

lemma eq_zero_of_mem_tangentConeAt_zero {v : ℝ} (hv : v ∈ tangentConeAt ℝ ({0} : Set ℝ) 0) :
    v = 0 := by
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have h : ∀ᶠ n in l, c n • d n = 0 := by
    filter_upwards [hds] with n hn
    have h' : d n = 0 := by simpa using hn
    simp [h']
  exact tendsto_nhds_unique hcd (tendsto_const_nhds.congr' (h.mono fun _ h ↦ h.symm))

/-- Exclusion for clause (2): `S = {x.2 = 0} ∪ {0 < x.proj}` is not fiberwise orientable along the
zero section, since its vertical tangent space along it is `ℝ` over `b > 0` and `0` over `b ≤ 0`,
so there is no common dimension `k`. -/
theorem not_isFiberwiseOrientableAlong_jump :
    ¬ IsFiberwiseOrientableAlong ({x : T | x.2 = 0} ∪ {x : T | 0 < x.proj}) {x : T | x.2 = 0} := by
  unfold IsFiberwiseOrientableAlong
  intro h
  extract_lets V τ at h
  obtain ⟨k, σ, h⟩ := h
  have hV1 : V ⟨1, 0⟩ = ⊤ := by
    show Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨1, w⟩ : T) ∈ {x : T | x.2 = 0} ∪ {x : T | 0 < x.proj}} 0) = ⊤
    have : {w : ℝ | (⟨1, w⟩ : T) ∈ {x : T | x.2 = 0} ∪ {x : T | 0 < x.proj}} = univ :=
      eq_univ_of_forall fun _ ↦ Or.inr (show (0 : ℝ) < 1 from one_pos)
    rw [this, tangentConeAt_univ, Submodule.span_univ]
  have hV0 : V ⟨-1, 0⟩ = ⊥ := by
    show Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨-1, w⟩ : T) ∈ {x : T | x.2 = 0} ∪ {x : T | 0 < x.proj}} 0) = ⊥
    have : {w : ℝ | (⟨-1, w⟩ : T) ∈ {x : T | x.2 = 0} ∪ {x : T | 0 < x.proj}} = {0} := by
      ext w
      show w = 0 ∨ (0 : ℝ) < -1 ↔ w = 0
      norm_num
    rw [this, Submodule.span_eq_bot]
    exact fun v hv ↦ eq_zero_of_mem_tangentConeAt_zero hv
  have h1 := (h ⟨1, 0⟩ rfl).1
  have h0 := (h ⟨-1, 0⟩ rfl).1
  rw [hV1, finrank_top, Module.finrank_self] at h1
  rw [hV0, finrank_bot] at h0
  omega

/-- `D_q ∩ A_p` for the minimum locus `q = {x.2 = 1}` (index `0`) and the maximum locus
`p = {x.2 = 0}` (index `1`) is a `0/1`-intersection. -/
theorem isIndexIntersection_cubic : IsIndexIntersection fCubic ξCubic 0 1
    (descendingManifold ξCubic {x : T | x.2 = 1} ∩ ascendingManifold ξCubic {x : T | x.2 = 0}) := by
  refine ⟨_, _, isCriticalLocus_cubic 1 (Or.inr rfl), isCriticalLocus_cubic 0 (Or.inl rfl),
    fun x hx ↦ ?_, fun x hx ↦ ?_, rfl⟩
  · show morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) x.2 = 0
    rw [show x.2 = 1 from hx]
    exact morseIndex_real_pos hasDerivAt_cubic hasDerivAt_cubic' (by norm_num)
  · show morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) x.2 = 1
    rw [show x.2 = 0 from hx]
    exact morseIndex_real_neg hasDerivAt_cubic hasDerivAt_cubic' (by norm_num)

/-- Exclusion: the cubic has no `2/(2+l)`-intersection, since each of its critical loci
(`{x.2 = 0}` and `{x.2 = 1}`) has index `1` or `0`, never `2`. -/
theorem not_isIndexIntersection_cubic_two (l : ℕ) (S : Set T) :
    ¬ IsIndexIntersection fCubic ξCubic 2 l S := by
  rintro ⟨_, q, ⟨x, hx, rfl⟩, -, hp, -⟩
  have h2 := hp x (mem_connectedComponentIn hx)
  change morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) x.2 = 2 at h2
  have hx' : x.2 = 0 ∨ x.2 = 1 := by rwa [fiberwiseCriticalSet_cubic] at hx
  rcases hx' with h | h <;> rw [h] at h2
  · rw [morseIndex_real_neg hasDerivAt_cubic hasDerivAt_cubic' (by norm_num)] at h2
    exact absurd h2 (by norm_num)
  · rw [morseIndex_real_pos hasDerivAt_cubic hasDerivAt_cubic' (by norm_num)] at h2
    exact absurd h2 (by norm_num)

/-- The `0/1`-intersection of the cubic, `D_q ∩ A_p` for the minimum locus `q = {x.2 = 1}` and
the maximum locus `p = {x.2 = 0}`, is empty (Assumption 3.1(3) holds here): along `-ξ`, `f`
decreases, so a point of it would have `0 = f(0) ≤ f(x) ≤ f(1) = -1/6`. -/
theorem descending_inter_ascending_cubic_eq_empty :
    descendingManifold ξCubic {x : T | x.2 = 1} ∩ ascendingManifold ξCubic {x : T | x.2 = 0}
      = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨γ, hγ, h0, y, hy, hlim⟩,
    ⟨γ', hγ', h0', y', hy', hlim'⟩⟩ ↦ ?_
  have hγlim : Tendsto γ atBot (𝓝 1) := by
    have := (continuous_snd'.tendsto y).comp hlim
    rwa [show y.2 = 1 from hy] at this
  have hγ'lim : Tendsto γ' atTop (𝓝 0) := by
    have := (continuous_snd'.tendsto y').comp hlim'
    rwa [show y'.2 = 0 from hy'] at this
  have hf : Tendsto (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) atBot (𝓝 ((1 : ℝ) ^ 3 / 3 - 1 ^ 2 / 2)) :=
    ((hγlim.pow 3).div_const 3).sub ((hγlim.pow 2).div_const 2)
  have hf' : Tendsto (fun t ↦ γ' t ^ 3 / 3 - γ' t ^ 2 / 2) atTop
      (𝓝 ((0 : ℝ) ^ 3 / 3 - 0 ^ 2 / 2)) :=
    ((hγ'lim.pow 3).div_const 3).sub ((hγ'lim.pow 2).div_const 2)
  have hle : ∀ᶠ t in atBot, x.2 ^ 3 / 3 - x.2 ^ 2 / 2 ≤ γ t ^ 3 / 3 - γ t ^ 2 / 2 := by
    filter_upwards [eventually_le_atBot 0] with t ht
    have := fCubic_antitone hγ ht
    simp only [show γ 0 = x.2 from h0] at this
    exact this
  have hge : ∀ᶠ t in atTop, γ' t ^ 3 / 3 - γ' t ^ 2 / 2 ≤ x.2 ^ 3 / 3 - x.2 ^ 2 / 2 := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := fCubic_antitone hγ' ht
    simp only [show γ' 0 = x.2 from h0'] at this
    exact this
  have a := ge_of_tendsto hf hle
  have b := le_of_tendsto hf' hge
  norm_num at a b
  linarith

/-- In `M'_pq` for the cubic (`p = {x.2 = 0}`, `q = {x.2 = 1}`) the points `(b, sigmoid 0)` and
`(b, sigmoid 1)` of one trajectory are identified. -/
theorem trajectorySpace_sigmoid (b : ℝ) :
    (Quot.mk _ ⟨⟨b, Real.sigmoid 0⟩, sigmoid_mem_descending b 0, sigmoid_mem_ascending b 0⟩ :
      TrajectorySpace ξCubic {x : T | x.2 = 0} {x : T | x.2 = 1}) =
    Quot.mk _ ⟨⟨b, Real.sigmoid 1⟩, sigmoid_mem_descending b 1, sigmoid_mem_ascending b 1⟩ :=
  Quot.sound ⟨fun t ↦ Real.sigmoid (t + 0), trajectory_sigmoid b 0,
    show Real.sigmoid (0 + 0) = Real.sigmoid 0 by rw [add_zero], 1,
    show (⟨b, Real.sigmoid (1 + 0)⟩ : T) = ⟨b, Real.sigmoid 1⟩ by rw [add_zero]⟩

/-- Separation in `M'_pq` for the cubic: points over different base points are not identified
(the induced projection `TrajectorySpace.proj` tells them apart). -/
theorem trajectorySpace_sigmoid_ne (b b' : ℝ) (h : b ≠ b') :
    (Quot.mk _ ⟨⟨b, Real.sigmoid 0⟩, sigmoid_mem_descending b 0, sigmoid_mem_ascending b 0⟩ :
      TrajectorySpace ξCubic {x : T | x.2 = 0} {x : T | x.2 = 1}) ≠
    Quot.mk _ ⟨⟨b', Real.sigmoid 0⟩, sigmoid_mem_descending b' 0, sigmoid_mem_ascending b' 0⟩ :=
  fun he ↦ h (congrArg (TrajectorySpace.proj ξCubic _ _) he)

/-- The zero section and the fibre over `0` are transverse at `(0, 0)`. -/
theorem isTransverseAt_axes :
    IsTransverseAt 𝓘(ℝ) {x : T | x.2 = 0} {x : T | x.proj = 0} ⟨0, 0⟩ := by
  unfold IsTransverseAt
  intro φ
  have hx : φ ⟨0, 0⟩ = (0, 0) := extChartAt_triv _ _
  have hU : ∀ y : T, y ∈ φ.source := fun y ↦ by
    show y ∈ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) _).source
    rw [extChartAt_triv_source]
    exact mem_univ _
  have hφ : ∀ y : T, φ y = (y.proj, y.2) := extChartAt_triv _
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈
      tangentConeAt ℝ (φ '' ({x : T | x.2 = 0} ∩ φ.source)) (φ ⟨0, 0⟩) := by
    rw [hx]
    have := mem_tangentConeAt_of_segment_subset (s := φ '' ({x : T | x.2 = 0} ∩ φ.source))
      (x := ((0 : ℝ), (0 : ℝ))) (y := ((1 : ℝ), (0 : ℝ))) ?_
    · simpa using this
    rintro z ⟨a, c, -, -, -, rfl⟩
    exact ⟨⟨c, 0⟩, ⟨rfl, hU _⟩, by rw [hφ]; simp⟩
  have h2 : ((0 : ℝ), (1 : ℝ)) ∈
      tangentConeAt ℝ (φ '' ({x : T | x.proj = 0} ∩ φ.source)) (φ ⟨0, 0⟩) := by
    rw [hx]
    have := mem_tangentConeAt_of_segment_subset (s := φ '' ({x : T | x.proj = 0} ∩ φ.source))
      (x := ((0 : ℝ), (0 : ℝ))) (y := ((0 : ℝ), (1 : ℝ))) ?_
    · simpa using this
    rintro z ⟨a, c, -, -, -, rfl⟩
    exact ⟨⟨0, c⟩, ⟨rfl, hU _⟩, by rw [hφ]; simp⟩
  rw [eq_top_iff]
  rintro ⟨a, c⟩ -
  have : ((a, c) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [this]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

lemma snd_eq_zero_of_mem_tangentConeAt {s : Set (ℝ × ℝ)} (hs : ∀ z ∈ s, z.2 = 0) {v : ℝ × ℝ}
    (hv : v ∈ tangentConeAt ℝ s (0, 0)) : v.2 = 0 := by
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have h1 : Tendsto (fun n ↦ (c n • d n).2) l (𝓝 v.2) := (continuous_snd.tendsto _).comp hcd
  have h2 : ∀ᶠ n in l, (c n • d n).2 = 0 := by
    filter_upwards [hds] with n hn
    have h' : (d n).2 = 0 := by simpa using hs _ hn
    simp [h']
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))

/-- Exclusion for clause (1): the zero section is not transverse to itself at `(0, 0)` (both
tangent cones lie in the horizontal line `{z.2 = 0}`, so their spans cannot span `ℝ × ℝ`). -/
theorem not_isTransverseAt_zeroSection :
    ¬ IsTransverseAt 𝓘(ℝ) {x : T | x.2 = 0} {x : T | x.2 = 0} ⟨0, 0⟩ := by
  unfold IsTransverseAt
  intro h
  extract_lets φ at h
  have hx : φ ⟨0, 0⟩ = (0, 0) := extChartAt_triv _ _
  have hφ : ∀ y : T, φ y = (y.proj, y.2) := extChartAt_triv _
  have hle : Submodule.span ℝ (tangentConeAt ℝ (φ '' ({x : T | x.2 = 0} ∩ φ.source)) (φ ⟨0, 0⟩)) ≤
      LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
    rw [Submodule.span_le, hx]
    refine fun v hv ↦ snd_eq_zero_of_mem_tangentConeAt ?_ hv
    rintro z ⟨y, ⟨hy, -⟩, rfl⟩
    rw [hφ]
    exact hy
  have := sup_le hle hle (h.ge (Submodule.mem_top (x := ((0 : ℝ), (1 : ℝ)))))
  simp at this

lemma fiberwiseCriticalSet_linear : fiberwiseCriticalSet (fun x : T ↦ x.2) = ∅ := by
  ext x
  show fderiv ℝ (fun w : ℝ ↦ w) x.2 = 0 ↔ False
  rw [fderiv_eq_smul (g' := fun _ ↦ 1) hasDerivAt_id']
  refine ⟨fun h ↦ ?_, False.elim⟩
  have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
  simp at this

/-- Degenerate case (no critical loci): the fibre coordinate `x.2` with the constant field `1`
satisfies the standing assumption (clauses (1), (2), (3) hold vacuously; it is standard
everywhere). -/
theorem standingAssumption_linear : IsFiberwiseMorseSmale 𝓘(ℝ) (fun x : T ↦ x.2) fun _ ↦ 1 where
  isFiberwiseMorse := ⟨contMDiff_snd_triv, fun _ ↦
    isMorseFunction_real (g' := fun _ ↦ 1) (g'' := fun _ ↦ 0) contDiff_id
      hasDerivAt_id' (fun _ ↦ hasDerivAt_const _ _) fun _ h ↦ absurd h one_ne_zero⟩
  isVGradient := isVGradient_triv (F := ℝ) (η := fun _ ↦ 1) (fun _ ↦
    { contMDiff := contMDiff_id
      contMDiff_field := contMDiff_section_model contDiff_const
      pos := fun w _ ↦ by
        rw [mfderiv_eq_fderiv]
        exact lt_of_lt_of_eq one_pos
          (congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (fderiv_fun_id (x := w))).symm
      exists_chart := fun w hw ↦ by
        have h1 := (Published2.Morse.Line.isCriticalPoint_iff differentiable_id w).1 hw
        rw [deriv_id] at h1
        exact absurd h1 one_ne_zero }) contDiff_const
  morseSmale := by
    rintro p q ⟨x, hx, -⟩
    rw [fiberwiseCriticalSet_linear] at hx
    exact hx.elim
  orientable := by
    rintro p ⟨x, hx, -⟩
    rw [fiberwiseCriticalSet_linear] at hx
    exact hx.elim
  noIndexIntersection := by
    rintro i l S - ⟨p, q, ⟨x, hx, -⟩, -⟩
    rw [fiberwiseCriticalSet_linear] at hx
    exact hx.elim
  standard := ⟨ContinuousLinearMap.id ℝ ℝ, 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- `x.2²` with its gradient violates the standing assumption: it is not linear outside the unit
disk of the fibres (clause (4)). -/
theorem not_standingAssumption_sq :
    ¬ IsFiberwiseMorseSmale 𝓘(ℝ) (fun x : T ↦ x.2 ^ 2) fun x ↦ 2 * x.2 := by
  rintro ⟨-, -, -, -, -, L, v, hL⟩
  have hl : ∀ w : ℝ, L w = w * L 1 := fun w ↦ by
    rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]
  have h2 : (2 : ℝ) ^ 2 = L 2 := (hL 0 2 (by norm_num)).1
  have h3 : (3 : ℝ) ^ 2 = L 3 := (hL 0 3 (by norm_num)).1
  rw [hl] at h2 h3
  linarith

namespace Pair

/-- The function `pair` on each fibre of `T`. -/
def fStd : T → ℝ := fun x ↦ pair x.2

/-- Its gradient-like field `field` on each fibre, as a vertical field. -/
def ξStd : T → ℝ := fun x ↦ field x.2

/-- The level `{x.2 = c}` of `T`. -/
abbrev L (c : ℝ) : Set T := {x : T | x.2 = c}

lemma hasDerivAt_pair (w : ℝ) : HasDerivAt pair (deriv pair w) w :=
  (contDiff_pair.differentiable (by simp) w).hasDerivAt

lemma hasDerivAt_deriv_pair (w : ℝ) : HasDerivAt (deriv pair) (deriv (deriv pair) w) w :=
  ((contDiff_infty_iff_deriv.1 contDiff_pair).2.differentiable (by simp) w).hasDerivAt

lemma field_zero : field 0 = 0 := field_eq_zero_iff.2 (.inl rfl)

lemma field_half : field (1 / 2) = 0 := field_eq_zero_iff.2 (.inr rfl)

/-- A trajectory of `-field` through a zero `c` of `field` is constant, since integral curves of a
locally Lipschitz field are unique. -/
lemma traj_const {γ : ℝ → ℝ} (hγ : ∀ t, HasDerivAt γ (-field (γ t)) t) {c t₀ : ℝ}
    (hc : field c = 0) (h : γ t₀ = c) (t : ℝ) : γ t = c := by
  have hL : LocallyLipschitz fun w ↦ -field w :=
    (contDiff_field.neg.of_le (by simp)).locallyLipschitz
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hS : IsClopen {t | γ t = c} := by
    refine ⟨isClosed_eq hcont continuous_const, isOpen_iff_mem_nhds.2 fun t₁ ht₁ ↦ ?_⟩
    have ht₁' : γ t₁ = c := ht₁
    obtain ⟨K, U, hU, hK⟩ := hL c
    exact ODE_solution_unique_of_eventually (v := fun _ w ↦ -field w) (s := fun _ ↦ U)
      (K := K) (t₀ := t₁) (f := γ) (g := fun _ ↦ c) (Eventually.of_forall fun _ ↦ hK)
      ((Eventually.of_forall hγ).and (hcont.continuousAt.preimage_mem_nhds (ht₁' ▸ hU)))
      (Eventually.of_forall fun s ↦ ⟨by simpa [hc] using hasDerivAt_const s c,
        mem_of_mem_nhds hU⟩) ht₁'
  have ht : t ∈ {t | γ t = c} := by
    rw [hS.eq_univ ⟨t₀, h⟩]
    trivial
  exact ht

lemma never_cross {γ : ℝ → ℝ} (hc : Continuous γ) {a : ℝ} (hne : ∀ t, γ t ≠ a) (t s : ℝ) :
    (γ t < a → γ s < a) ∧ (a < γ t → a < γ s) := by
  constructor
  · intro ht
    by_contra hs
    obtain ⟨r, hr⟩ := intermediate_value_univ t s hc ⟨ht.le, not_lt.1 hs⟩
    exact hne r hr
  · intro ht
    by_contra hs
    obtain ⟨r, hr⟩ := intermediate_value_univ s t hc ⟨not_lt.1 hs, ht.le⟩
    exact hne r hr

/-- Every trajectory of `-field` is constant at a critical point or stays, monotonically, in one of
`(-∞, 0)`, `(0, 1/2)`, `(1/2, ∞)`. -/
lemma regime {γ : ℝ → ℝ} (hγ : ∀ t, HasDerivAt γ (-field (γ t)) t) :
    (∀ t, γ t = 0) ∨ (∀ t, γ t = 1 / 2) ∨ ((∀ t, γ t < 0) ∧ Antitone γ) ∨
      ((∀ t, 0 < γ t ∧ γ t < 1 / 2) ∧ Monotone γ) ∨ ((∀ t, 1 / 2 < γ t) ∧ Antitone γ) := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  by_cases h0 : ∃ t, γ t = 0
  · obtain ⟨t₀, ht₀⟩ := h0
    exact Or.inl (traj_const hγ field_zero ht₀)
  by_cases h1 : ∃ t, γ t = 1 / 2
  · obtain ⟨t₀, ht₀⟩ := h1
    exact Or.inr (Or.inl (traj_const hγ field_half ht₀))
  push Not at h0 h1
  have c0 := never_cross hcont h0
  have c1 := never_cross hcont h1
  right; right
  rcases lt_or_gt_of_ne (h0 0) with hn | hp
  · have hall : ∀ t, γ t < 0 := fun t ↦ (c0 0 t).1 hn
    exact Or.inl ⟨hall, antitone_of_hasDerivAt_nonpos hγ fun t ↦ by
      simp only [Pi.zero_apply]; linarith [field_pos_of_neg (hall t)]⟩
  rcases lt_or_gt_of_ne (h1 0) with hn' | hp'
  · have hall : ∀ t, 0 < γ t ∧ γ t < 1 / 2 := fun t ↦ ⟨(c0 0 t).2 hp, (c1 0 t).1 hn'⟩
    exact Or.inr (Or.inl ⟨hall, monotone_of_hasDerivAt_nonneg hγ fun t ↦ by
      simp only [Pi.zero_apply]; linarith [field_neg (hall t).1 (hall t).2]⟩)
  · have hall : ∀ t, 1 / 2 < γ t := fun t ↦ (c1 0 t).2 hp'
    exact Or.inr (Or.inr ⟨hall, antitone_of_hasDerivAt_nonpos hγ fun t ↦ by
      simp only [Pi.zero_apply]; linarith [field_pos_of_half_lt (hall t)]⟩)

lemma eq_zero_of_mem_tangentConeAt_singleton {c v : ℝ}
    (hv : v ∈ tangentConeAt ℝ ({c} : Set ℝ) c) : v = 0 := by
  obtain ⟨α, l, hl, a, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have h : ∀ᶠ n in l, a n • d n = 0 := by
    filter_upwards [hds] with n hn
    have h' : d n = 0 := by simpa using hn
    simp [h']
  exact tendsto_nhds_unique hcd (tendsto_const_nhds.congr' (h.mono fun _ h ↦ h.symm))

lemma fiberwiseCriticalSet_std : fiberwiseCriticalSet fStd = {x | x.2 = 0 ∨ x.2 = 1 / 2} := by
  ext x
  refine Iff.trans ?_ isCriticalPoint_pair_iff
  rw [isCriticalPoint_iff_fderiv, and_iff_right (contDiff_pair.differentiable (by simp) _)]
  rfl

lemma snd_eq_of_mem_cc_std {x y : T} (hx : x ∈ fiberwiseCriticalSet fStd)
    (hy : y ∈ connectedComponentIn (fiberwiseCriticalSet fStd) x) : y.2 = x.2 := by
  set C := connectedComponentIn (fiberwiseCriticalSet fStd) x
  have himg : IsPreconnected ((fun z : T ↦ z.2) '' C) :=
    isPreconnected_connectedComponentIn.image _ continuous_snd'.continuousOn
  have hxm : x.2 ∈ (fun z : T ↦ z.2) '' C := ⟨x, mem_connectedComponentIn hx, rfl⟩
  have hym : y.2 ∈ (fun z : T ↦ z.2) '' C := ⟨y, hy, rfl⟩
  have key : ∀ z ∈ (fun z : T ↦ z.2) '' C, z = 0 ∨ z = 1 / 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have := connectedComponentIn_subset _ _ hz
    rwa [fiberwiseCriticalSet_std] at this
  by_contra hne
  have h01 : (0 : ℝ) ∈ (fun z : T ↦ z.2) '' C ∧ (1 / 2 : ℝ) ∈ (fun z : T ↦ z.2) '' C := by
    rcases key _ hxm with h1 | h1 <;> rcases key _ hym with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · exact ⟨by rw [← h1]; exact hxm, by rw [← h2]; exact hym⟩
    · exact ⟨by rw [← h2]; exact hym, by rw [← h1]; exact hxm⟩
    · exact absurd (h2.trans h1.symm) hne
  obtain ⟨z, hz, hz'⟩ := himg.Icc_subset h01.1 h01.2
    (show (1 / 4 : ℝ) ∈ Icc 0 (1 / 2) by constructor <;> norm_num)
  rcases key z.2 ⟨z, hz, rfl⟩ with h | h <;> linarith [show z.2 = 1 / 4 from hz']

lemma cc_std {x : T} (hx : x ∈ fiberwiseCriticalSet fStd) :
    connectedComponentIn (fiberwiseCriticalSet fStd) x = L x.2 := by
  refine subset_antisymm (fun y hy ↦ snd_eq_of_mem_cc_std hx hy) ?_
  refine (isPreconnected_level x.2).subset_connectedComponentIn rfl fun y hy ↦ ?_
  have hx' := hx
  rw [fiberwiseCriticalSet_std] at hx' ⊢
  show y.2 = 0 ∨ y.2 = 1 / 2
  rw [show y.2 = x.2 from hy]
  exact hx'

/-- The critical loci of `fStd` are exactly the levels `{x.2 = 0}` and `{x.2 = 1/2}`. -/
theorem isCriticalLocus_std_iff {p : Set T} :
    IsCriticalLocus fStd p ↔ p = L 0 ∨ p = L (1 / 2) := by
  have key (c : ℝ) (hc : c = 0 ∨ c = 1 / 2) : IsCriticalLocus fStd (L c) := by
    have hx : (⟨0, c⟩ : T) ∈ fiberwiseCriticalSet fStd := by
      rw [fiberwiseCriticalSet_std]; exact hc
    exact ⟨⟨0, c⟩, hx, (cc_std hx).symm⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [cc_std hx]
    rw [fiberwiseCriticalSet_std] at hx
    exact hx.imp (fun h ↦ by rw [h]) fun h ↦ by rw [h]
  · rintro (rfl | rfl)
    · exact key 0 (.inl rfl)
    · exact key (1 / 2) (.inr rfl)

lemma index_L0 {x : T} (hx : x ∈ L 0) :
    morseIndex 𝓘(ℝ) (fiberRep fStd x.proj) (trivializationCoord x) = 1 := by
  change morseIndex 𝓘(ℝ) pair x.2 = 1
  rw [show x.2 = 0 from hx]
  exact morseIndex_real_neg hasDerivAt_pair hasDerivAt_deriv_pair deriv_deriv_pair_zero

lemma index_Lhalf {x : T} (hx : x ∈ L (1 / 2)) :
    morseIndex 𝓘(ℝ) (fiberRep fStd x.proj) (trivializationCoord x) = 0 := by
  change morseIndex 𝓘(ℝ) pair x.2 = 0
  rw [show x.2 = 1 / 2 from hx]
  exact morseIndex_real_pos hasDerivAt_pair hasDerivAt_deriv_pair deriv_deriv_pair_half

lemma lim_snd {x : T} {γ : ℝ → ℝ} {l : Filter ℝ} {c : ℝ} {y : T} (hy : y ∈ L c)
    (hlim : Tendsto (fun t ↦ (fiberPoint x.proj (γ t) : T)) l (𝓝 y)) : Tendsto γ l (𝓝 c) := by
  have := (continuous_snd'.tendsto y).comp hlim
  rwa [show y.2 = c from hy] at this

lemma mem_A0 {x : T} (h : x ∈ ascendingManifold ξStd (L 0)) : x.2 = 0 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, -⟩
  · rw [← h0', h]
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · have := le_of_tendsto hl (eventually_ge_atTop 0 |>.mono fun t ht ↦ hm ht)
    linarith [h 0]
  · have := ge_of_tendsto hl (eventually_ge_atTop 0 |>.mono fun t ht ↦ hm ht)
    linarith [(h 0).1]
  · have := ge_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith

lemma mem_Dhalf {x : T} (h : x ∈ descendingManifold ξStd (L (1 / 2))) : x.2 = 1 / 2 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, -⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · rw [← h0', h]
  · have := le_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith
  · have := le_of_tendsto hl (eventually_le_atBot 0 |>.mono fun t ht ↦ hm ht)
    linarith [(h 0).2]
  · have := ge_of_tendsto hl (eventually_le_atBot 0 |>.mono fun t ht ↦ hm ht)
    linarith [h 0]

lemma mem_D0 {x : T} (h : x ∈ descendingManifold ξStd (L 0)) : x.2 < 1 / 2 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [← h0', h]; norm_num
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · rw [← h0']; linarith [h 0]
  · rw [← h0']; exact (h 0).2
  · have := ge_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith

lemma mem_Ahalf {x : T} (h : x ∈ ascendingManifold ξStd (L (1 / 2))) : 0 < x.2 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · rw [← h0', h]; norm_num
  · have := le_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith
  · rw [← h0']; exact (h 0).1
  · rw [← h0']; linarith [h 0]

lemma trajectory_sigmoid_std (b s : ℝ) :
    IsVerticalTrajectory ξStd b fun t ↦ Real.sigmoid (t + s) / 2 := by
  intro t
  have hσ0 := Real.sigmoid_pos (t + s)
  have hσ1 := Real.sigmoid_lt_one (t + s)
  refine (((Real.hasDerivAt_sigmoid (t + s)).comp t
    ((hasDerivAt_id t).add_const s)).div_const 2).congr_deriv ?_
  show Real.sigmoid (t + s) * (1 - Real.sigmoid (t + s)) * 1 / 2 = -field (Real.sigmoid (t + s) / 2)
  rw [field_of_sq_le_half (by nlinarith)]
  ring

lemma mem_D0_of {b w : ℝ} (hw : w ∈ Ico (0 : ℝ) (1 / 2)) :
    (⟨b, w⟩ : T) ∈ descendingManifold ξStd (L 0) := by
  rcases hw.1.eq_or_lt with rfl | hpos
  · refine ⟨fun _ ↦ 0, fun t ↦ ?_, rfl, ⟨b, 0⟩, rfl, tendsto_const_nhds⟩
    show HasDerivAt (fun _ ↦ (0 : ℝ)) (-field 0) t
    simpa [field_zero] using hasDerivAt_const t (0 : ℝ)
  · obtain ⟨s, hs⟩ : 2 * w ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨by linarith, by linarith [hw.2]⟩
    refine ⟨fun t ↦ Real.sigmoid (t + s) / 2, trajectory_sigmoid_std b s, ?_, ⟨b, 0⟩, rfl,
      ?_⟩
    · show Real.sigmoid (0 + s) / 2 = w
      rw [zero_add, hs]
      ring
    · have : Tendsto (fun t : ℝ ↦ Real.sigmoid (t + s) / 2) atBot (𝓝 (0 / 2)) :=
        (Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s
          tendsto_id)).div_const 2
      rw [zero_div] at this
      exact ((continuous_mk b).tendsto 0).comp this

lemma mem_Ahalf_of {b w : ℝ} (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) :
    (⟨b, w⟩ : T) ∈ ascendingManifold ξStd (L (1 / 2)) := by
  rcases hw.2.eq_or_lt with rfl | hlt
  · refine ⟨fun _ ↦ 1 / 2, fun t ↦ ?_, rfl, ⟨b, 1 / 2⟩, rfl, tendsto_const_nhds⟩
    show HasDerivAt (fun _ ↦ (1 / 2 : ℝ)) (-field (1 / 2)) t
    rw [field_half, neg_zero]
    exact hasDerivAt_const t (1 / 2 : ℝ)
  · obtain ⟨s, hs⟩ : 2 * w ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨by linarith [hw.1], by linarith⟩
    refine ⟨fun t ↦ Real.sigmoid (t + s) / 2, trajectory_sigmoid_std b s, ?_,
      ⟨b, 1 / 2⟩, rfl, ?_⟩
    · show Real.sigmoid (0 + s) / 2 = w
      rw [zero_add, hs]
      ring
    · have : Tendsto (fun t : ℝ ↦ Real.sigmoid (t + s) / 2) atTop (𝓝 (1 / 2)) :=
        (Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s
          tendsto_id)).div_const 2
      exact ((continuous_mk b).tendsto (1 / 2)).comp this

/-- If `S` contains every horizontal line through a vertical segment `[w, w']` (`w ≠ w'`), the
tangent cone of `S` at `(b, w)` spans `ℝ × ℝ` in Mathlib's chart. -/
lemma span_top_of_strip {S : Set T} {b w w' : ℝ} (hne : w ≠ w')
    (hS : ∀ b' u, u ∈ segment ℝ w w' → (⟨b', u⟩ : T) ∈ S) :
    let φ := extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) (⟨b, w⟩ : T)
    Submodule.span ℝ (tangentConeAt ℝ (φ '' (S ∩ φ.source)) (φ ⟨b, w⟩)) = ⊤ := by
  intro φ
  have hx : φ ⟨b, w⟩ = (b, w) := extChartAt_triv _ _
  have hU : ∀ y : T, y ∈ φ.source := fun y ↦ by
    show y ∈ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) _).source
    rw [extChartAt_triv_source]
    exact mem_univ _
  have hφ : ∀ y : T, φ y = (y.proj, y.2) := extChartAt_triv _
  have hmem : ∀ z : ℝ × ℝ, z.2 ∈ segment ℝ w w' → z ∈ φ '' (S ∩ φ.source) := fun z hz ↦
    ⟨⟨z.1, z.2⟩, ⟨hS _ _ hz, hU _⟩, by rw [hφ]⟩
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ tangentConeAt ℝ (φ '' (S ∩ φ.source)) (φ ⟨b, w⟩) := by
    rw [hx]
    have := mem_tangentConeAt_of_segment_subset (s := φ '' (S ∩ φ.source))
      (x := (b, w)) (y := (b + 1, w)) ?_
    · simpa using this
    rintro z ⟨p, q, -, -, hpq, rfl⟩
    refine hmem _ ?_
    show p * w + q * w ∈ segment ℝ w w'
    rw [← add_mul, hpq, one_mul]
    exact left_mem_segment ℝ w w'
  have h2 : ((0 : ℝ), w' - w) ∈ tangentConeAt ℝ (φ '' (S ∩ φ.source)) (φ ⟨b, w⟩) := by
    rw [hx]
    have := mem_tangentConeAt_of_segment_subset (s := φ '' (S ∩ φ.source))
      (x := (b, w)) (y := (b, w')) ?_
    · simpa using this
    rintro z ⟨p, q, hp, hq, hpq, rfl⟩
    exact hmem _ ⟨p, q, hp, hq, hpq, rfl⟩
  rw [eq_top_iff]
  rintro ⟨a, c⟩ -
  have hd : w' - w ≠ 0 := sub_ne_zero.2 hne.symm
  have : ((a, c) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + (c / (w' - w)) • ((0 : ℝ), w' - w) := by
    ext
    · simp
    · simp [div_mul_cancel₀ c hd]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

lemma transverse_left {S S' : Set T} {b w w' : ℝ} (hne : w ≠ w')
    (hS : ∀ b' u, u ∈ segment ℝ w w' → (⟨b', u⟩ : T) ∈ S) :
    IsTransverseAt 𝓘(ℝ) S S' ⟨b, w⟩ := by
  unfold IsTransverseAt
  intro φ
  rw [span_top_of_strip hne hS, top_sup_eq]

lemma transverse_right {S S' : Set T} {b w w' : ℝ} (hne : w ≠ w')
    (hS : ∀ b' u, u ∈ segment ℝ w w' → (⟨b', u⟩ : T) ∈ S') :
    IsTransverseAt 𝓘(ℝ) S S' ⟨b, w⟩ := by
  unfold IsTransverseAt
  intro φ
  rw [span_top_of_strip hne hS, sup_top_eq]

lemma orientable_L0 : IsFiberwiseOrientableAlong (descendingManifold ξStd (L 0)) (L 0) := by
  unfold IsFiberwiseOrientableAlong
  intro V τ
  refine ⟨1, fun _ ↦ AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id, fun x hx ↦ ?_⟩
  have hV : V x = ⊤ := by
    show Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L 0)} x.2) = ⊤
    rw [show x.2 = 0 from hx]
    have h1 : (1 / 4 : ℝ) ∈ tangentConeAt ℝ
        {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L 0)} 0 := by
      have := mem_tangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1 / 4)
        (s := {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L 0)})
        (by
          rw [segment_eq_Icc (by norm_num)]
          exact fun w hw ↦ mem_D0_of ⟨hw.1, by linarith [hw.2]⟩)
      simpa using this
    refine eq_top_iff.2 fun v _ ↦ ?_
    have := Submodule.smul_mem _ (4 * v) (Submodule.subset_span h1)
    convert this using 1
    simp only [smul_eq_mul]
    ring
  refine ⟨by rw [hV]; simp, ⟨fun _ ↦ 1, fun _ ↦ by rw [hV]; trivial, by simp⟩,
    AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id, Eventually.of_forall fun y v _ ↦ ?_⟩
  show 0 < v 0 ↔ 0 < fderiv ℝ (fun w : ℝ ↦ w) y.2 (v 0)
  simp [fderiv_fun_id]

lemma orientable_Lhalf :
    IsFiberwiseOrientableAlong (descendingManifold ξStd (L (1 / 2))) (L (1 / 2)) := by
  unfold IsFiberwiseOrientableAlong
  intro V τ
  refine ⟨0, fun _ ↦ AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ), fun x hx ↦ ?_⟩
  have hV : V x = ⊥ := by
    show Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L (1 / 2))} x.2) = ⊥
    rw [show x.2 = 1 / 2 from hx, Submodule.span_eq_bot]
    intro v hv
    refine eq_zero_of_mem_tangentConeAt_singleton (c := 1 / 2) (tangentConeAt_mono ?_ hv)
    intro w hw
    exact mem_Dhalf hw
  refine ⟨by rw [hV]; simp, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩,
    AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ), Eventually.of_forall fun y v _ ↦ ?_⟩
  simp

/-- **Example.** A datum as in Watanabe's Assumption 3.1 on the trivial line bundle `ℝ × ℝ → ℝ`. On
each fibre the function has a cancelling pair of critical points: a maximum on `{w = 0}` (index `1`)
and a minimum on `{w = 1/2}` (index `0`), joined by the sigmoid trajectories of the opposite of its
gradient-like field. Outside the unit disk of the fibre the function is `w` and the field is `1`.
Clauses (1)–(3) are checked on the two critical loci, and none of them is empty. The
`0/1`-intersection `D_{w=1/2} ∩ A_{w=0}` is empty. -/
theorem morseSmale_prepWitness : IsFiberwiseMorseSmale 𝓘(ℝ) fStd ξStd where
  isFiberwiseMorse := ⟨contDiff_pair.contMDiff.comp contMDiff_snd_triv, fun _ ↦
    isMorseFunction_real contDiff_pair hasDerivAt_pair hasDerivAt_deriv_pair fun y hy ↦ by
      rcases deriv_pair_eq_zero_iff.1 hy with rfl | rfl
      exacts [deriv_deriv_pair_zero.ne, deriv_deriv_pair_half.ne']⟩
  isVGradient := isVGradient_pair
  morseSmale := by
    rintro p q hp hq ⟨b, w⟩ ⟨hD, hA⟩
    rcases isCriticalLocus_std_iff.1 hp with rfl | rfl <;> rcases isCriticalLocus_std_iff.1 hq with rfl | rfl
    · have hw : w = 0 := mem_A0 hA
      subst hw
      refine transverse_left (w' := 1 / 4) (by norm_num) fun b' u hu ↦ mem_D0_of ?_
      rw [segment_eq_Icc (by norm_num)] at hu
      exact ⟨hu.1, by linarith [hu.2]⟩
    · have h1 : w < 1 / 2 := mem_D0 hD
      have h0 : 0 < w := mem_Ahalf hA
      refine transverse_left (w' := (w + 1 / 2) / 2) (by intro h; linarith) fun b' u hu ↦
        mem_D0_of ?_
      rw [segment_eq_Icc (by linarith)] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · have h1 : w = 1 / 2 := mem_Dhalf hD
      have h0 : w = 0 := mem_A0 hA
      rw [h0] at h1
      norm_num at h1
    · have hw : w = 1 / 2 := mem_Dhalf hD
      subst hw
      refine transverse_right (w' := 1 / 4) (by norm_num) fun b' u hu ↦ mem_Ahalf_of ?_
      rw [segment_symm, segment_eq_Icc (by norm_num)] at hu
      exact ⟨by linarith [hu.1], hu.2⟩
  orientable := by
    intro p hp
    rcases isCriticalLocus_std_iff.1 hp with rfl | rfl
    · exact orientable_L0
    · exact orientable_Lhalf
  noIndexIntersection := by
    rintro i l S hl ⟨p, q, hp, hq, hpi, hqi, rfl⟩
    rcases isCriticalLocus_std_iff.1 hp with rfl | rfl <;> rcases isCriticalLocus_std_iff.1 hq with rfl | rfl
    · have h1 := hpi ⟨0, 0⟩ rfl
      have h2 := hqi ⟨0, 0⟩ rfl
      rw [index_L0 rfl] at h1 h2
      omega
    · have h1 := hpi ⟨0, 0⟩ rfl
      have h2 := hqi ⟨0, 1 / 2⟩ rfl
      rw [index_L0 rfl] at h1
      rw [index_Lhalf rfl] at h2
      omega
    · refine eq_empty_of_forall_notMem fun x ⟨hD, hA⟩ ↦ ?_
      have h1 := mem_Dhalf hD
      rw [mem_A0 hA] at h1
      norm_num at h1
    · have h1 := hpi ⟨0, 1 / 2⟩ rfl
      have h2 := hqi ⟨0, 1 / 2⟩ rfl
      rw [index_Lhalf rfl] at h1 h2
      omega
  standard := ⟨ContinuousLinearMap.id ℝ ℝ, 1, fun _ _ hw ↦
    ⟨pair_of_one_le_abs (le_of_lt hw), field_of_one_le_abs (le_of_lt hw)⟩⟩

end Pair

end

end FiberwiseMorseSanity

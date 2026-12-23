import Canon.Geometry.Manifold.MorseTheory.ZPath
import Canon.Lemmas.ComplementaryLemmas.MorseTheory.FlowLine
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide
import Canon.Lemmas.ComplementaryLemmas.ZPath.LineFunction
import Canon.Lemmas.ComplementaryLemmas.ZPath.OddSlide
import Canon.Lemmas.ComplementaryLemmas.ZPath.Orientation
import Canon.Lemmas.ComplementaryLemmas.ZPath.Reduced
import Canon.Lemmas.ComplementaryLemmas.ZPath.Regular
import Canon.Lemmas.ComplementaryLemmas.ZPath.Sign
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Order.IntermediateValue

namespace ZPathSanity

open Set Filter Bundle Manifold CategoryTheory
open scoped Manifold ContDiff Topology
open ComplementaryLemmas.PathSegment (isRegular_iff isRegular_of_hasDerivAt isRegular_point)
open ComplementaryLemmas.ZPath (morseIndex_eq_zero morseIndex_eq_one le_of_hasDerivAt_neg sign_someVector
  not_pos_neg lineForm lineForm_apply lineForm_ne_zero lineOrientation pos_lineOrientation_iff
  finrank_plane planeForm planeForm_apply planeForm_ne_zero planeOrientation)

noncomputable section

section FlowLine

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {J : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {ξ : TotalSpace F E → F}
  {σ : PathSegment (TotalSpace F E)}

/-- The field vanishes at no inner point of a flow line, so a flow line does not pass through a
critical point. -/
theorem isFlowLine_field_ne_zero (hσ : σ.IsFlowLine ξ) :
    ∀ t ∈ Ioo σ.lo σ.hi, ξ (σ.toFun t) ≠ 0 := by
  intro t ht h0
  obtain ⟨C, -, hC⟩ := hσ.2.2 t ht
  refine (isRegular_iff.1 hσ.2.1).2 (ht.1.trans ht.2) t (Ioo_subset_Icc_self ht) ?_
  rw [hC.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (ht.1.trans ht.2) t (Ioo_subset_Icc_self ht)), h0, smul_zero, neg_zero]

/-- The field vanishes at no inner point of a flow line in the base. -/
theorem isBaseFlowLine_field_ne_zero {η : (b : B) → TangentSpace J b} {α : PathSegment B}
    (hα : α.IsBaseFlowLine J η) : ∀ t ∈ Ioo α.lo α.hi, η (α.toFun t) ≠ 0 := by
  intro t ht h0
  obtain ⟨C, -, hC⟩ := hα.2.2.2 t ht
  refine hα.2.2.1.2 (ht.1.trans ht.2) t (Ioo_subset_Icc_self ht) ?_
  rw [hC.hasMFDerivWithinAt.mfderivWithin (uniqueDiffOn_Icc (ht.1.trans ht.2) t
    (Ioo_subset_Icc_self ht)).uniqueMDiffWithinAt, h0, smul_zero, neg_zero]
  exact ContinuousLinearMap.toSpanSingleton_zero ℝ

omit [NormedSpace ℝ F] in
lemma fiberPoint_trivializationCoord {b : B} {x : TotalSpace F E} (hx : x.proj = b) :
    fiberPoint b (trivializationCoord x) = x := by
  subst hx
  exact (trivializationAt F E x.proj).symm_apply_mk_proj
    FiberBundle.mem_trivializationAt_proj_source

/-- **A flow line is part of a single trajectory** of `-ξ`, run in another time. -/
theorem isFlowLine_subset_trajectory (hσ : σ.IsFlowLine ξ) {m : ℝ} (hm : m ∈ Ioo σ.lo σ.hi)
    (hξ : LocallyLipschitz fun w ↦ ξ (fiberPoint (σ.toFun m).proj w)) {γ : ℝ → F}
    (hγ : IsVerticalTrajectory ξ (σ.toFun m).proj γ) (h0 : γ 0 = trivializationCoord (σ.toFun m)) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Ioo σ.lo σ.hi) ∧ φ m = 0 ∧
      ∀ t ∈ Ioo σ.lo σ.hi, trivializationCoord (σ.toFun t) = γ (φ t) := by
  obtain ⟨⟨-, b, hb⟩, hr, hd⟩ := id hσ
  have hb : ∀ t ∈ Ioo σ.lo σ.hi, (σ.toFun t).proj = (σ.toFun m).proj := fun t ht ↦
    (hb t (Ioo_subset_Icc_self ht)).trans (hb m (Ioo_subset_Icc_self hm)).symm
  set w : ℝ → F := fun t ↦ trivializationCoord (σ.toFun t) with hw
  set v : F → F := fun w ↦ -ξ (fiberPoint (σ.toFun m).proj w) with hv
  have hvw : ∀ t ∈ Ioo σ.lo σ.hi, v (w t) = -ξ (σ.toFun t) := fun t ht ↦
    congrArg (fun x ↦ -ξ x) (fiberPoint_trivializationCoord (hb t ht))
  have hC : ∀ t ∈ Ioo σ.lo σ.hi, 0 < ‖deriv w t‖ / ‖v (w t)‖ ∧
      HasDerivAt w ((‖deriv w t‖ / ‖v (w t)‖) • v (w t)) t := by
    intro t ht
    obtain ⟨C, hC, hD⟩ := hd t ht
    have h0 : 0 < ‖ξ (σ.toFun t)‖ := norm_pos_iff.2 (isFlowLine_field_ne_zero hσ t ht)
    have e : ‖deriv w t‖ / ‖v (w t)‖ = C := by
      rw [hD.deriv, hvw t ht, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg hC.le,
        mul_div_assoc, div_self h0.ne', mul_one]
    rw [e, hvw t ht, smul_neg]
    exact ⟨hC, hD⟩
  have hs : ContDiffOn ℝ ∞ w (Ioo σ.lo σ.hi) :=
    (isRegular_iff.1 hr).1.mono Ioo_subset_Icc_self
  have hvc : LocallyLipschitz v := hξ.neg
  obtain ⟨φ, h1, h2, -, h3⟩ := ComplementaryLemmas.FlowLine.exists_time_change hvc hm
    ((hs.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).norm.div
      (hvc.continuous.comp_continuousOn hs.continuousOn).norm fun t ht h ↦
        (hC t ht).1.ne' (by rw [show ‖v (w t)‖ = 0 from h, div_zero]))
    (fun t ht ↦ (hC t ht).1) (fun t ht ↦ (hC t ht).2) hγ h0
  exact ⟨φ, h2, h1, h3⟩

/-- A piece of a smooth trajectory of `-ξ` is a flow line if the trajectory is not a point and does
not return. -/
theorem isFlowLine_of_trajectory {b : B} {γ : ℝ → F} (hγ : IsVerticalTrajectory ξ b γ)
    (hs : ContDiff ℝ ∞ γ) {c d : ℝ} (hcd : c ≤ d) (hinj : InjOn γ (Icc c d))
    (h0 : ∀ t ∈ Icc c d, ξ (fiberPoint b (γ t)) ≠ 0) :
    PathSegment.IsFlowLine ξ ⟨c, d, fun t ↦ fiberPoint b (γ t)⟩ := by
  have hproj : ∀ w : F, (fiberPoint (E := E) b w).proj = b := fun w ↦
    (trivializationAt F E b).proj_symm_apply' (FiberBundle.mem_baseSet_trivializationAt' b)
  have hcoord : ∀ w : F, trivializationCoord (fiberPoint (E := E) b w) = w := fun w ↦ by
    have h : ∀ y : TotalSpace F E, y.proj = b →
        trivializationCoord y = (trivializationAt F E b y).2 := by
      rintro y rfl
      rfl
    rw [h _ (hproj w), fiberPoint,
      (trivializationAt F E b).apply_symm_apply' (FiberBundle.mem_baseSet_trivializationAt' b)]
  have hcont : Continuous (fiberPoint (E := E) b) :=
    (trivializationAt F E b).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (Continuous.prodMk_right b) fun w ↦
        (trivializationAt F E b).mem_target.2 (FiberBundle.mem_baseSet_trivializationAt' b)
  refine ⟨⟨⟨hcd, (hcont.comp hs.continuous).continuousOn, fun s hs t ht h ↦ hinj hs ht ?_⟩, b,
    fun t _ ↦ hproj _⟩, ?_, fun t ht ↦ ⟨1, one_pos, ?_⟩⟩
  · have := congrArg trivializationCoord h
    simpa only [hcoord] using this
  · simp only [hcoord]
    exact isRegular_of_hasDerivAt hs (fun t _ ↦ hγ t) fun _ t ht ↦ neg_ne_zero.2 (h0 t ht)
  · simp only [hcoord, one_smul]
    exact hγ t

end FlowLine

section Sign

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {J : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F}
  {h : B → ℝ} {η : (b : B) → TangentSpace J b} {x y : TotalSpace F E} {α : PathSegment B}

/-- The sign of a flow line does not depend on its parameter. -/
theorem sign_reparam (d : IISignData f ξ α) {σ τ : PathSegment (TotalSpace F E)}
    (hσ : σ.IsFlowLine ξ) (hτ : τ.IsFlowLine ξ) (h : σ.Reparam τ) : d.sign σ = d.sign τ := by
  obtain ⟨φ, -, hφ, h⟩ := h
  by_cases hp : ∀ T ∈ Icc σ.lo σ.hi, ∀ t w p q i, IsIIPoint f ξ α t w p q i →
      σ.toFun T ≠ pullbackChart α.toFun t (t, w)
  · rw [d.sign_eq_one σ hσ hp, d.sign_eq_one τ hτ fun S hS t w p q i hz e ↦
      hp (φ S) (hφ.le ⟨S, hS, rfl⟩) t w p q i hz ((h S hS).symm.trans e)]
  · push Not at hp
    obtain ⟨T, hT, t, w, p, q, i, hz, e⟩ := hp
    obtain ⟨S, hS, rfl⟩ := hφ.ge hT
    rw [d.sign_eq σ hσ _ hT t w p q i hz e, d.sign_eq τ hτ S hS t w p q i hz ((h S hS).trans e)]

/-- A segment of a Z-path is vertical if and only if it runs in one fibre. -/
theorem vertical_iff (γ : ZPath J f ξ h η x y) (i : Fin γ.n) : γ.vertical i = true ↔
    ∃ b, ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi, ((γ.seg i).toFun t).proj = b := by
  refine ⟨fun hv ↦ (γ.flowLine i hv).1.1.2, fun ⟨b, hb⟩ ↦ ?_⟩
  by_contra hv
  obtain ⟨-, hlt, hα⟩ := γ.horizontal i (Bool.eq_false_of_not_eq_true hv)
  have h1 := left_mem_Icc.2 hlt.le
  have h2 := right_mem_Icc.2 hlt.le
  exact hlt.ne (hα.2.1.2.2 h1 h2 ((hb _ h1).trans (hb _ h2).symm))

/-- Equivalent Z-paths have the same sign, so their classes can be counted with signs. -/
theorem sign_eq_of_equivalent (d : IISignData f ξ α) {γ γ' : ZPath J f ξ h η x y}
    (hγ : γ.Equivalent γ') : γ.sign J d = γ'.sign J d := by
  obtain ⟨e, hγ⟩ := hγ
  refine Fintype.prod_equiv (finCongr e) _ _ fun i ↦ ?_
  have hv : γ.vertical i = true ↔ γ'.vertical (finCongr e i) = true := by
    rw [vertical_iff, vertical_iff]
    obtain ⟨φ, -, hφ, h⟩ := hγ i
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, fun t ht ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b, fun t ht ↦ ?_⟩⟩
    · exact (congrArg TotalSpace.proj (h t ht)).trans (hb _ (hφ.le ⟨t, ht, rfl⟩))
    · obtain ⟨s, hs, rfl⟩ := hφ.ge ht
      exact (congrArg TotalSpace.proj (h s hs)).symm.trans (hb s hs)
  by_cases h : γ.vertical i = true
  · rw [if_pos h, if_pos (hv.1 h)]
    exact sign_reparam d (γ.flowLine i h).1 (γ'.flowLine _ (hv.1 h)).1 (hγ i)
  · rw [if_neg h, if_neg (hv.not.1 h)]

/-- The sign of a Z-path is `1` or `-1`. -/
theorem sign_zPath (d : IISignData f ξ α) (γ : ZPath J f ξ h η x y) :
    γ.sign J d = 1 ∨ γ.sign J d = -1 := by
  refine Finset.prod_induction _ (fun z : ℤ ↦ z = 1 ∨ z = -1) ?_ (.inl rfl) fun i _ ↦ ?_
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  · split_ifs with hv
    exacts [ComplementaryLemmas.ZPath.sign_flowLine d (γ.flowLine i hv).1, .inl rfl]

/-- A Z-path that starts with a horizontal segment can also be written with a constant vertical one
in front. The two are not equivalent: if `count` did not ask for vertical ends, it would count this
path twice. -/
theorem exists_vertical_start (γ : ZPath J f ξ h η x y) (hv : γ.vertical ⟨0, γ.pos⟩ = false) :
    ∃ (γ' : ZPath J f ξ h η x y) (e : γ'.n = γ.n + 1), γ'.vertical ⟨0, γ'.pos⟩ = true ∧
      (∀ i : Fin γ.n, (γ'.seg (Fin.cast e.symm i.succ)).Reparam (γ.seg i)) ∧
        ¬ γ'.Equivalent γ := by
  obtain ⟨γ', hγ⟩ := ComplementaryLemmas.ZPath.exists_dropsFirst γ hv
  exact ⟨γ', hγ.choose, ComplementaryLemmas.ZPath.vertical_of_not_lt γ' _ hγ.choose_spec.1,
    hγ.choose_spec.2, ComplementaryLemmas.ZPath.not_equivalent_of_dropsFirst hγ⟩

end Sign

/-- The trivial line bundle over `ℝ`. -/
abbrev T := TotalSpace ℝ (Bundle.Trivial ℝ ℝ)

lemma continuous_mk' : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : T) :=
  (Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous

lemma continuous_snd' : Continuous fun x : T ↦ x.2 :=
  continuous_snd.comp (Bundle.Trivial.homeomorphProd ℝ ℝ).continuous

lemma mk_eq_mk_iff {b b' w w' : ℝ} : (⟨b, w⟩ : T) = ⟨b', w'⟩ ↔ b = b' ∧ w = w' := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma fderiv_eq_zero_iff {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y) (y : ℝ) :
    fderiv ℝ g y = 0 ↔ g' y = 0 := by
  rw [(hg y).hasFDerivAt.fderiv]
  constructor
  · intro h
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
  · intro h
    rw [h]
    simp

lemma hasDerivAt_sq (y : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

lemma hasDerivAt_cubic (y : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) (y ^ 2 - y) y :=
  ((((hasDerivAt_pow 3 y).div_const 3).sub ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv
    (by push_cast; ring)

/-- The base function `h = b` and the field `η = 1` (gradient-like for `h`). -/
def hB : ℝ → ℝ := fun b ↦ b
/-- The base field `η = 1`. -/
def ηB : (b : ℝ) → TangentSpace 𝓘(ℝ) b := fun _ ↦ (1 : ℝ)

/-- Fibre functions and vertical fields. -/
def fLin : T → ℝ := fun x ↦ x.2
def ξ1 : T → ℝ := fun _ ↦ 1
def fSq : T → ℝ := fun x ↦ x.2 ^ 2
def ξSq : T → ℝ := fun x ↦ 2 * x.2
def fC : T → ℝ := fun x ↦ x.2 ^ 3 / 3 - x.2 ^ 2 / 2
def ξC : T → ℝ := fun x ↦ x.2 ^ 2 - x.2

lemma ξSq_eq (x : T) : ξSq x = 2 * (x.2 - (fun _ ↦ 0 : ℝ → ℝ) x.proj) :=
  congrArg (2 * ·) (sub_zero (x.2 : ℝ)).symm

lemma mem_cs_sq (x : T) : x ∈ fiberwiseCriticalSet fSq ↔ x.2 = 0 := by
  show fderiv ℝ (fun w : ℝ ↦ w ^ 2) x.2 = 0 ↔ _
  rw [fderiv_eq_zero_iff hasDerivAt_sq]
  constructor <;> intro h <;> linarith

lemma mem_cs_cubic (x : T) : x ∈ fiberwiseCriticalSet fC ↔ x.2 = 0 ∨ x.2 = 1 := by
  show fderiv ℝ (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) x.2 = 0 ↔ _
  rw [fderiv_eq_zero_iff hasDerivAt_cubic]
  constructor
  · intro h
    have : x.2 * (x.2 - 1) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> simp [h]

lemma not_mem_cs_lin (x : T) : x ∉ fiberwiseCriticalSet fLin := by
  show ¬ fderiv ℝ (fun w : ℝ ↦ w) x.2 = 0
  rw [fderiv_eq_zero_iff (g' := fun _ ↦ 1) fun y ↦ hasDerivAt_id' y]
  norm_num

/-- The segment `T ↦ (0, -T)` on `[0, 1]`. -/
def σDown : PathSegment T := ⟨0, 1, fun t ↦ ⟨0, -t⟩⟩
/-- The segment `T ↦ (0, T)` on `[0, 1]`. -/
def σUp : PathSegment T := ⟨0, 1, fun t ↦ ⟨0, t⟩⟩
/-- The base segment `T ↦ -T` on `[0, 1]`. -/
def αNeg : PathSegment ℝ := ⟨0, 1, fun t ↦ -t⟩

/-- `T ↦ (0, -T)` is a flow-line of `-ξ` for `ξ = 1`. -/
theorem isFlowLine_down : σDown.IsFlowLine ξ1 := by
  refine ⟨⟨⟨zero_le_one, ?_, fun a _ b _ h ↦ ?_⟩, 0, fun _ _ ↦ rfl⟩,
    isRegular_of_hasDerivAt contDiff_neg (fun t _ ↦ hasDerivAt_neg t) fun _ _ _ ↦ by norm_num,
    fun t _ ↦ ⟨1, one_pos, ?_⟩⟩
  · exact (continuous_mk'.comp (continuous_const.prodMk continuous_neg)).continuousOn
  · have h2 : -a = -b := congrArg (fun x : T ↦ x.2) h
    linarith
  · show HasDerivAt (fun t : ℝ ↦ -t) (-((1 : ℝ) • (1 : ℝ))) t
    simpa using hasDerivAt_neg t

/-- `T ↦ (0, T)` (moving along `+ξ`) is not a flow-line of `-ξ` for `ξ = 1`. -/
theorem not_isFlowLine_up : ¬ σUp.IsFlowLine ξ1 := by
  rintro ⟨-, -, h⟩
  obtain ⟨C, hC, hd⟩ := h (1 / 2) (show (1 / 2 : ℝ) ∈ Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
  have := hd.unique (show HasDerivAt (fun t ↦ trivializationCoord (σUp.toFun t)) 1 (1 / 2) from
    hasDerivAt_id _)
  simp only [ξ1, smul_eq_mul, mul_one] at this
  linarith

/-- `T ↦ -T` is a flow-line of `-η` in the base for `η = 1`. -/
theorem isBaseFlowLine_neg : αNeg.IsBaseFlowLine 𝓘(ℝ) ηB :=
  ⟨zero_lt_one, ⟨zero_le_one, continuous_neg.continuousOn, neg_injective.injOn⟩,
    isRegular_of_hasDerivAt contDiff_neg (fun t _ ↦ hasDerivAt_neg t) fun _ _ _ ↦ by norm_num,
    fun t _ ↦ ⟨1, one_pos, hasMFDerivAt_iff_hasFDerivAt.2
    (show HasDerivAt (fun t : ℝ ↦ -t) (-((1 : ℝ) • (1 : ℝ))) t by simpa using hasDerivAt_neg t)⟩⟩

/-- The vertical segment `T ↦ (0, 1 - T)` on `[0, 1]`. -/
def σV : PathSegment T := ⟨0, 1, fun t ↦ ⟨0, 1 - t⟩⟩
/-- The horizontal segment `T ↦ (-T, 0)` on `[0, 1]`. -/
def σH : PathSegment T := ⟨0, 1, fun t ↦ ⟨-t, 0⟩⟩
/-- The constant segment at `(0, 0)` on `[0, 0]`. -/
def σC : PathSegment T := ⟨0, 0, fun _ ↦ ⟨0, 0⟩⟩

/-- `σV` is descending as a vertical segment for `f = w²`. -/
theorem isDescending_vertical : σV.IsDescending fSq hB true := by
  show ((1 : ℝ) - 1) ^ 2 ≤ (1 - 0) ^ 2
  norm_num

/-- `σH` (moving down in `h = b`) is descending as a horizontal segment. -/
theorem isDescending_horizontal : σH.IsDescending fSq hB false := by
  show -(1 : ℝ) ≤ -0
  norm_num

/-- The reverse of `σH` (moving up in `h`) is not descending as a horizontal segment. -/
theorem not_isDescending_horizontal_reverse : ¬ σH.reverse.IsDescending fSq hB false := by
  show ¬ -((0 : ℝ) + 1 - 1) ≤ -(0 + 1 - 0)
  norm_num

lemma zeroSection_subset :
    range (fun b : ℝ ↦ (⟨b, 0⟩ : T)) ⊆
      connectedComponentIn (fiberwiseCriticalSet fSq) (⟨0, 0⟩ : T) :=
  (isPreconnected_range (continuous_mk'.comp
    (continuous_id.prodMk continuous_const))).subset_connectedComponentIn ⟨0, rfl⟩
    (range_subset_iff.2 fun _ ↦ (mem_cs_sq _).2 rfl)

lemma isHorizontal_σH : σH.IsHorizontal fSq := by
  refine ⟨⟨zero_le_one, ?_, fun a _ b _ h ↦ ?_⟩, _, ⟨⟨0, 0⟩, (mem_cs_sq _).2 rfl, rfl⟩,
    fun t _ ↦ zeroSection_subset ⟨-t, rfl⟩⟩
  · exact (continuous_mk'.comp (continuous_neg.prodMk continuous_const)).continuousOn
  · have h2 : -a = -b := congrArg (fun x : T ↦ x.proj) h
    linarith

lemma isFlowLine_σV : σV.IsFlowLine ξSq := by
  refine ⟨⟨⟨zero_le_one, ?_, fun a _ b _ h ↦ ?_⟩, 0, fun _ _ ↦ rfl⟩,
    isRegular_of_hasDerivAt (g' := fun _ ↦ -1) (contDiff_const.sub contDiff_id)
      (fun t _ ↦ show HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t by
        simpa using (hasDerivAt_id t).const_sub 1)
      fun _ _ _ ↦ by norm_num, fun t ht ↦ ?_⟩
  · exact (continuous_mk'.comp (continuous_const.prodMk
      (continuous_const.sub continuous_id))).continuousOn
  · have h2 : 1 - a = 1 - b := congrArg (fun x : T ↦ x.2) h
    linarith
  · have ht2 : t < 1 := ht.2
    have hpos : 0 < 2 * (1 - t) := by linarith
    refine ⟨1 / (2 * (1 - t)), by positivity, ?_⟩
    show HasDerivAt (fun t : ℝ ↦ 1 - t) (-((1 / (2 * (1 - t))) • (2 * (1 - t)))) t
    rw [smul_eq_mul, one_div_mul_cancel hpos.ne']
    simpa using (hasDerivAt_id t).const_sub 1

lemma isFlowLine_σC : σC.IsFlowLine ξSq :=
  ⟨⟨⟨le_rfl, continuousOn_const, fun _ ha _ hb _ ↦ (le_antisymm ha.2 ha.1).trans
    (le_antisymm hb.2 hb.1).symm⟩, 0, fun _ _ ↦ rfl⟩, isRegular_point 0 _,
    fun _ hT ↦ absurd (hT.1.trans hT.2) (lt_irrefl 0)⟩

/-- The Z-path `(σV, σH)` from `(0, 1)` to `(-1, 0)`: down the fibre to the critical locus, then
along it. -/
def γ2 : ZPath 𝓘(ℝ) fSq ξSq hB ηB ⟨0, 1⟩ ⟨-1, 0⟩ where
  n := 2
  seg := ![σV, σH]
  vertical := ![true, false]
  pos := two_pos
  descending := Fin.forall_fin_two.2 ⟨isDescending_vertical, isDescending_horizontal⟩
  start := by intro i hi; fin_cases i <;> simp_all [σV]
  finish := by intro i hi; fin_cases i <;> simp_all [σH]
  chain := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σV, σH]
  alternate := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  flowLine := Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨isFlowLine_σV, fun h ↦ absurd rfl h⟩,
    fun h ↦ absurd h (by decide)⟩
  horizontal := Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide),
    fun _ ↦ ⟨isHorizontal_σH, zero_lt_one, isBaseFlowLine_neg⟩⟩
  single := fun _ h ↦ absurd h (by norm_num)

/-- The Z-path `(σC, σH)` from `(0, 0)` to `(-1, 0)`: a constant vertical segment, then `σH`. -/
def γ0 : ZPath 𝓘(ℝ) fSq ξSq hB ηB ⟨0, 0⟩ ⟨-1, 0⟩ where
  n := 2
  seg := ![σC, σH]
  vertical := ![true, false]
  pos := two_pos
  descending := Fin.forall_fin_two.2 ⟨le_refl (fSq ⟨0, 0⟩), isDescending_horizontal⟩
  start := by intro i hi; fin_cases i <;> simp_all [σC]
  finish := by intro i hi; fin_cases i <;> simp_all [σH]
  chain := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σC, σH]
  alternate := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  flowLine := Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨isFlowLine_σC, fun h ↦ absurd rfl h⟩,
    fun h ↦ absurd h (by decide)⟩
  horizontal := Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide),
    fun _ ↦ ⟨isHorizontal_σH, zero_lt_one, isBaseFlowLine_neg⟩⟩
  single := fun _ h ↦ absurd h (by norm_num)

/-- There is a Z-path with a horizontal segment: `(σV, σH)` from `(0, 1)` to `(-1, 0)`. -/
theorem zPath_nonempty : Nonempty (ZPath 𝓘(ℝ) fSq ξSq hB ηB ⟨0, 1⟩ ⟨-1, 0⟩) := ⟨γ2⟩

lemma seg_isEmbedding {f : T → ℝ} {ξ : T → ℝ} {h : ℝ → ℝ} {η : (b : ℝ) → TangentSpace 𝓘(ℝ) b}
    {x y : T} (γ : ZPath 𝓘(ℝ) f ξ h η x y)
    (i : Fin γ.n) : (γ.seg i).IsEmbedding := by
  cases hv : γ.vertical i
  · exact (γ.horizontal i hv).1.1
  · exact (γ.flowLine i hv).1.1.1

/-- A single-segment Z-path is never a loop (its segment is a non-constant embedding). -/
theorem zPath_n_ne_one_of_loop (γ : ZPath 𝓘(ℝ) fSq ξSq hB ηB ⟨0, 0⟩ ⟨0, 0⟩) : γ.n ≠ 1 := by
  intro hn
  let i : Fin γ.n := ⟨0, by omega⟩
  have hlt := γ.single i hn
  have h := (seg_isEmbedding γ i).2.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
    ((γ.start i rfl).trans (γ.finish i (by simp [i, hn])).symm)
  exact hlt.ne h

/-- The inverse of `(σV, σH)` starts at the end `(-1, 0)` of `γ2`. -/
theorem inverse_start :
    (γ2.inverse ⟨0, two_pos⟩).toFun (γ2.inverse ⟨0, two_pos⟩).lo = ⟨-1, 0⟩ := by
  show (⟨-((0 : ℝ) + 1 - 0), 0⟩ : T) = ⟨-1, 0⟩
  norm_num

/-- The inverse of `(σV, σH)` ends at the start `(0, 1)` of `γ2`. -/
theorem inverse_finish :
    (γ2.inverse ⟨1, one_lt_two⟩).toFun (γ2.inverse ⟨1, one_lt_two⟩).hi = ⟨0, 1⟩ := by
  show (⟨0, 1 - ((0 : ℝ) + 1 - 1)⟩ : T) = ⟨0, 1⟩
  norm_num

/-- The identity segment of `ℝ` on `[0, 1]`. -/
def idSeg : PathSegment ℝ := ⟨0, 1, id⟩

/-- A segment is not an orientation-preserving reparametrisation of its reverse. -/
theorem not_reparam_reverse : ¬ idSeg.Reparam idSeg.reverse := by
  rintro ⟨φ, hφ, -, h⟩
  have h0 : 1 = φ 0 := by simpa [idSeg, PathSegment.reverse] using h 0 ⟨le_rfl, zero_le_one⟩
  have h1 : 0 = φ 1 := by simpa [idSeg, PathSegment.reverse] using h 1 ⟨zero_le_one, le_rfl⟩
  have := hφ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_lt_one
  linarith

/-- Running `idSeg` at half speed on `[0, 2]` is a reparametrisation of it. -/
theorem reparam_halfSpeed : idSeg.Reparam ⟨0, 2, fun t ↦ t / 2⟩ := by
  refine ⟨fun t ↦ t / 2, fun a _ b _ hab ↦ by linarith, ?_, fun _ _ ↦ rfl⟩
  show (fun t : ℝ ↦ t / 2) '' Icc 0 2 = Icc 0 1
  ext y
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨2 * y, ⟨by linarith, by linarith⟩, by ring⟩

/-- The sign of a Z-path with one vertical and one horizontal segment is that of the vertical
one. -/
theorem sign_γ2 {α : PathSegment ℝ} (d : IISignData fSq ξSq α) : γ2.sign 𝓘(ℝ) d = d.sign σV := by
  show ∏ i : Fin 2, (if ![true, false] i = true then d.sign (![σV, σH] i) else 1) = _
  simp [Fin.prod_univ_two]

lemma trajectory_sigmoid (b s : ℝ) :
    IsVerticalTrajectory ξC b fun t ↦ Real.sigmoid (t + s) := by
  intro t
  refine ((Real.hasDerivAt_sigmoid (t + s)).comp t ((hasDerivAt_id t).add_const s)).congr_deriv ?_
  show Real.sigmoid (t + s) * (1 - Real.sigmoid (t + s)) * 1 =
    -(Real.sigmoid (t + s) ^ 2 - Real.sigmoid (t + s))
  ring

lemma sigmoid_mem_D (b s : ℝ) {p : Set T} (hp : (⟨b, 0⟩ : T) ∈ p) :
    (⟨b, Real.sigmoid s⟩ : T) ∈ descendingManifold ξC p :=
  ⟨fun t ↦ Real.sigmoid (t + s), trajectory_sigmoid b s,
    show Real.sigmoid (0 + s) = Real.sigmoid s by rw [zero_add], ⟨b, 0⟩, hp,
    (continuous_mk'.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
      (Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id))⟩

lemma sigmoid_mem_A (b s : ℝ) {p : Set T} (hp : (⟨b, 1⟩ : T) ∈ p) :
    (⟨b, Real.sigmoid s⟩ : T) ∈ ascendingManifold ξC p :=
  ⟨fun t ↦ Real.sigmoid (t + s), trajectory_sigmoid b s,
    show Real.sigmoid (0 + s) = Real.sigmoid s by rw [zero_add], ⟨b, 1⟩, hp,
    (continuous_mk'.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
      (Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id))⟩

lemma fC_antitone {b : ℝ} {γ : ℝ → ℝ} (hγ : IsVerticalTrajectory ξC b γ) :
    Antitone fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2 :=
  antitone_of_hasDerivAt_nonpos (f' := fun t ↦ -(γ t ^ 2 - γ t) ^ 2)
    (fun t ↦ ((hasDerivAt_cubic (γ t)).comp t (hγ t)).congr_deriv
      (show (γ t ^ 2 - γ t) * -(γ t ^ 2 - γ t) = _ by ring))
    fun t ↦ by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (γ t ^ 2 - γ t)]

lemma snd_tendsto {l : Filter ℝ} {b : ℝ} {γ : ℝ → ℝ} {y : T}
    (h : Tendsto (fun t ↦ fiberPoint (E := Bundle.Trivial ℝ ℝ) b (γ t)) l (𝓝 y)) :
    Tendsto γ l (𝓝 y.2) :=
  (continuous_snd'.tendsto y).comp h

lemma span_tangentCone_top (S : Set ℝ) {a b c : ℝ} (hS : Ioo a b ⊆ S) (hc : c ∈ Ioo a b) :
    Submodule.span ℝ (tangentConeAt ℝ S c) = ⊤ := by
  rw [tangentConeAt_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hc.1 hc.2) hS),
    Submodule.span_univ]

lemma linearIndependent_single {v : ℝ} (hv : v ≠ 0) :
    LinearIndependent ℝ (Fin.append (Fin.append (Fin.elim0 : Fin 0 → ℝ) Fin.elim0)
      fun _ : Fin 1 ↦ v) := by
  have : Unique (Fin (0 + 0 + 1)) := inferInstanceAs (Unique (Fin 1))
  refine linearIndependent_unique_iff.2 ?_
  have e : (Fin.append (Fin.append (Fin.elim0 : Fin 0 → ℝ) Fin.elim0) fun _ : Fin 1 ↦ v)
      default = v := rfl
  exact fun h ↦ hv (e.symm.trans ((congrArg (Fin.append (Fin.append (Fin.elim0 : Fin 0 → ℝ)
    Fin.elim0) fun _ : Fin 1 ↦ v) (Subsingleton.elim _ _)).trans h))

/-- The standard `k`-forms on the line: `1` in degree `0`, `w ↦ w` in degree `1`, `0` above. -/
def stdForm : (k : ℕ) → ℝ [⋀^Fin k]→ₗ[ℝ] ℝ
  | 0 => AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1
  | 1 => AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id
  | _ + 2 => 0

lemma isCoorientationAlong_zero {k : ℕ} (hk : k = 0) (S : Set ℝ) :
    IsCoorientationAlong S fun _ : ℝ ↦ stdForm k := by
  subst hk
  refine fun z _ ↦ ⟨⟨fun h ↦ ?_, fun v ⟨j, _⟩ ↦ j.elim0⟩, fun v hv ↦ Eventually.of_forall
    fun _ ↦ mul_self_pos.2 hv⟩
  have := congrArg (fun φ : ℝ [⋀^Fin 0]→ₗ[ℝ] ℝ ↦ φ Fin.elim0) h
  simp [stdForm] at this

lemma isCoorientationAlong_one {k : ℕ} (hk : k = 1) {S : Set ℝ} {c : ℝ} (hS : S ⊆ {c}) :
    IsCoorientationAlong S fun _ : ℝ ↦ stdForm k := by
  subst hk
  refine fun z hz ↦ ⟨⟨fun h ↦ ?_, fun v ⟨j, hj⟩ ↦ ?_⟩, fun v hv ↦ Eventually.of_forall
    fun _ ↦ mul_self_pos.2 hv⟩
  · have := congrArg (fun φ : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ ↦ φ fun _ ↦ 1) h
    simp [stdForm] at this
  · have hacc : ¬ AccPt z (𝓟 S) := by
      rw [accPt_iff_nhds]
      push Not
      exact ⟨univ, univ_mem, fun y hy ↦ (hS hy.2).trans (hS hz).symm⟩
    have hle : Submodule.span ℝ (tangentConeAt ℝ S z) ≤ ⊥ :=
      Submodule.span_le.2 fun x hx ↦ by simpa using tangentConeAt_subset_zero hacc hx
    have h0 : v j = 0 := (Submodule.mem_bot ℝ).1 (hle hj)
    show v 0 = 0
    rwa [Subsingleton.elim (0 : Fin 1) j]

lemma append_zero_zero {k i : ℕ} (hk : k = 0) (hi : i = 0) (u : Fin k → ℝ) (v : Fin i → ℝ)
    (e : Fin 1 → ℝ) (j : Fin (1 + (k + i))) : Fin.append e (Fin.append u v) j = e 0 := by
  subst hk hi
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ Fin.addCases (fun j ↦ j.elim0) (fun j ↦ j.elim0) j) j
  rw [Fin.append_left, Subsingleton.elim j 0]

/-- The sign of a trajectory in a fibre `ℝ` with both normal frames empty is the sign of `-ξ_b`. -/
lemma sign_trajectory_line {ξ : T → ℝ} {a : ℝ} {b : T} {p q : Set T} {k i : ℕ}
    {ωD : ℝ [⋀^Fin k]→ₗ[ℝ] ℝ} {ωA : ℝ [⋀^Fin i]→ₗ[ℝ] ℝ} (hk : k = 0) (hi : i = 0)
    (c : TrajectoryCoorientation ξ a b p q ωD ωA) :
    c.sign lineOrientation = SignType.sign (-ξ b) := by
  unfold TrajectoryCoorientation.sign
  rw [lineOrientation, sign_someVector, lineForm_apply, Function.comp_apply, append_zero_zero hk hi]

lemma pos_lineOrientation_append {k i : ℕ} (h : k + i = Module.finrank ℝ ℝ)
    (hki : (k = 0 ∧ i = 1) ∨ (k = 1 ∧ i = 0)) (u : Fin k → ℝ) (v : Fin i → ℝ)
    (hu : 0 < stdForm k u) (hv : 0 < stdForm i v) :
    0 < lineOrientation.someVector (Fin.append u v ∘ Fin.cast h.symm) := by
  have hs := sign_someVector lineForm lineForm_ne_zero (Fin.append u v ∘ Fin.cast h.symm)
  rw [lineForm_apply] at hs
  rcases hki with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : (Fin.append u v ∘ Fin.cast h.symm) ⟨0, by simp⟩ = v 0 := by
      simp [Fin.append, Fin.addCases]
    rw [e, sign_pos (show 0 < v 0 by simpa [stdForm] using hv)] at hs
    exact sign_eq_one_iff.1 hs
  · have e : (Fin.append u v ∘ Fin.cast h.symm) ⟨0, by simp⟩ = u 0 := by
      simp [Fin.append, Fin.addCases]
    rw [e, sign_pos (show 0 < u 0 by simpa [stdForm] using hu)] at hs
    exact sign_eq_one_iff.1 hs

/-- Frames at a trajectory point of a fibre `ℝ` where `D_p`, `A_q` are open (both frames empty). -/
def trajectoryCoorientationLine {ξ : T → ℝ} {a : ℝ} {b : T} {p q : Set T} {k i : ℕ}
    (hk : k = 0) (hi : i = 0) (hb : b ∈ descendingManifold ξ p ∩ ascendingManifold ξ q)
    (hD : Submodule.span ℝ (tangentConeAt ℝ
      {w | fiberPoint (E := Bundle.Trivial ℝ ℝ) a w ∈ descendingManifold ξ p}
        (trivializationCoord b)) = ⊤)
    (hA : Submodule.span ℝ (tangentConeAt ℝ
      {w | fiberPoint (E := Bundle.Trivial ℝ ℝ) a w ∈ ascendingManifold ξ q}
        (trivializationCoord b)) = ⊤)
    (hξ : ξ b ≠ 0) : TrajectoryCoorientation ξ a b p q (stdForm k) (stdForm i) := by
  subst hk hi
  exact
    { normalD := Fin.elim0
      normalA := Fin.elim0
      mem := hb
      complD := by rw [range_eq_empty, Submodule.span_empty, hD]; exact isCompl_bot_top
      complA := by rw [range_eq_empty, Submodule.span_empty, hA]; exact isCompl_bot_top
      adaptedD := fun j ↦ j.elim0
      adaptedA := fun j ↦ j.elim0
      posD := by simp [stdForm]
      posA := by simp [stdForm]
      finrank_eq := by simp
      linearIndependent := linearIndependent_single (neg_ne_zero.2 hξ) }

lemma fC_le_of_mem_A {b q : T} (hb : b ∈ ascendingManifold ξC {q}) : fC q ≤ fC b := by
  obtain ⟨γ', hγ', h0', y', hy', hlim'⟩ := hb
  rw [mem_singleton_iff] at hy'
  subst hy'
  have hl' : Tendsto γ' atTop (𝓝 y'.2) := snd_tendsto hlim'
  have hf : Tendsto (fun t ↦ γ' t ^ 3 / 3 - γ' t ^ 2 / 2) atTop
      (𝓝 (y'.2 ^ 3 / 3 - y'.2 ^ 2 / 2)) := ((hl'.pow 3).div_const 3).sub ((hl'.pow 2).div_const 2)
  have hle : ∀ᶠ t in atTop, γ' t ^ 3 / 3 - γ' t ^ 2 / 2 ≤ fC b := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := fC_antitone hγ' ht
    have h0w : γ' 0 = b.2 := h0'
    simp only [h0w] at this
    exact this
  exact le_of_tendsto hf hle

/-- The trajectory from the maximum to the minimum of the cubic over `a` meets each level between
their values in one point. -/
lemma S_level (a : ℝ) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    descendingManifold ξC {(⟨a, 0⟩ : T)} ∩ ascendingManifold ξC {(⟨a, 1⟩ : T)} ∩
      fC ⁻¹' {fC ⟨a, c⟩} = {⟨a, c⟩} := by
  ext ⟨b, w⟩
  constructor
  · rintro ⟨⟨⟨γ, hγ, h0', y, hy, hlim⟩, ⟨γ', hγ', h0'', y', hy', hlim'⟩⟩, hlev⟩
    rw [mem_singleton_iff] at hy hy'
    subst hy hy'
    have hb : b = a := tendsto_nhds_unique tendsto_const_nhds
      (((FiberBundle.continuous_proj ℝ (Bundle.Trivial ℝ ℝ)).tendsto _).comp hlim)
    have hl : Tendsto γ atBot (𝓝 0) := snd_tendsto hlim
    have hl' : Tendsto γ' atTop (𝓝 1) := snd_tendsto hlim'
    have hv : w ^ 3 / 3 - w ^ 2 / 2 = c ^ 3 / 3 - c ^ 2 / 2 := hlev
    have hc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
    have hc' : Continuous γ' := continuous_iff_continuousAt.2 fun t ↦ (hγ' t).continuousAt
    have h0w : γ 0 = w := h0'
    have h0w' : γ' 0 = w := h0''
    have hpos : 0 < c ^ 2 * (3 - 2 * c) := mul_pos (pow_pos h0 2) (by linarith)
    have hpos' : 0 < (c - 1) ^ 2 * (2 * c + 1) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 h1.ne)) (by linarith)
    have hw1 : w ≤ 1 := by
      by_contra h1
      obtain ⟨t₁, ht₁, ht₁0⟩ := ((hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
        (eventually_le_atBot 0)).exists
      obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht₁0 hc.continuousOn
        ⟨ht₁.le, by rw [h0w]; linarith⟩
      have := fC_antitone hγ hs.2
      simp only [hs1, h0w] at this
      linarith
    have hw0 : 0 ≤ w := by
      by_contra h1
      obtain ⟨t₁, ht₁, ht₁0⟩ := ((hl'.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
        (eventually_ge_atTop 0)).exists
      obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht₁0 hc'.continuousOn
        ⟨by rw [h0w']; linarith, ht₁.le⟩
      have := fC_antitone hγ' hs.1
      simp only [hs1, h0w'] at this
      linarith
    have hfac : (w - c) * (2 * (w ^ 2 + w * c + c ^ 2) - 3 * (w + c)) = 0 := by
      linear_combination 6 * hv
    rcases mul_eq_zero.1 hfac with h | h
    · exact mk_eq_mk_iff.2 ⟨hb, by linarith⟩
    · nlinarith [mul_nonneg hw0 (sub_nonneg.2 hw1), mul_pos h0 (sub_pos.2 h1),
        mul_nonneg hw0 (sub_nonneg.2 h1.le), mul_nonneg h0.le (sub_nonneg.2 hw1)]
  · intro hx
    rw [mem_singleton_iff, mk_eq_mk_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨s, hs⟩ : w ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact ⟨h0, h1⟩
    exact ⟨⟨hs ▸ sigmoid_mem_D b s rfl, hs ▸ sigmoid_mem_A b s rfl⟩, rfl⟩

lemma S_max_min (a : ℝ) : descendingManifold ξC {(⟨a, 0⟩ : T)} ∩
    ascendingManifold ξC {(⟨a, 1⟩ : T)} ∩ fC ⁻¹' {fC ⟨a, 0⟩ - 1 / 12} = {⟨a, 1 / 2⟩} := by
  rw [show fC ⟨a, 0⟩ - 1 / 12 = fC ⟨a, 1 / 2⟩ by norm_num [fC]]
  exact S_level a (by norm_num) (by norm_num)

/-- In the fibre over `a`, the only point on a level below a critical point and on a trajectory
between critical points is `(a, 1/2)`, on the trajectory from the maximum to the minimum. -/
lemma DC_key {a : ℝ} {p q b : T} (hp : p = ⟨a, 0⟩ ∨ p = ⟨a, 1⟩) (hq : q = ⟨a, 0⟩ ∨ q = ⟨a, 1⟩)
    (hb : b ∈ descendingManifold ξC {p} ∩ ascendingManifold ξC {q} ∩ fC ⁻¹' {fC p - 1 / 12}) :
    p = ⟨a, 0⟩ ∧ q = ⟨a, 1⟩ ∧ b = ⟨a, 1 / 2⟩ := by
  have hA := fC_le_of_mem_A hb.1.2
  have hl : fC b = fC p - 1 / 12 := hb.2
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · simp only [fC] at hA hl; norm_num at hA hl; linarith
  · refine ⟨rfl, rfl, ?_⟩
    rw [S_max_min] at hb
    exact hb
  · simp only [fC] at hA hl; norm_num at hA hl; linarith
  · simp only [fC] at hA hl; norm_num at hA hl; linarith

/-- `A_p` of the maximum of the cubic is `{0}` in the fibre over `a`: along a trajectory to `0`, `f`
stays `≥ 0`, which excludes `w ≠ 0` (a trajectory from `w ≥ 3/2` would pass `1`, where `f < 0`). -/
lemma A_max_sub {a : ℝ} (w : ℝ) (hw : (⟨a, w⟩ : T) ∈ ascendingManifold ξC {(⟨a, 0⟩ : T)}) :
    w = 0 := by
  have hle := fC_le_of_mem_A hw
  simp only [fC] at hle
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := hw
  rw [mem_singleton_iff] at hy
  subst hy
  have hl : Tendsto γ atTop (𝓝 0) := snd_tendsto hlim
  have h0w : γ 0 = w := h0
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  by_contra hne
  have hw2 : 0 < w ^ 2 := lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 hne))
  have hw32 : 3 / 2 ≤ w := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hw2 (show 0 < 3 - 2 * w by linarith)]
  obtain ⟨t₁, ht₁, ht₁0⟩ := ((hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨s, -, hs1⟩ := intermediate_value_Icc' ht₁0 hc.continuousOn
    (show (1 : ℝ) ∈ Icc (γ t₁) (γ 0) from ⟨ht₁.le, by rw [h0w]; linarith⟩)
  have hf : Tendsto (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) atTop
      (𝓝 ((0 : ℝ) ^ 3 / 3 - 0 ^ 2 / 2)) := ((hl.pow 3).div_const 3).sub ((hl.pow 2).div_const 2)
  have := le_of_tendsto hf ((eventually_ge_atTop s).mono fun t ht ↦ fC_antitone hγ ht)
  simp only [hs1] at this
  norm_num at this

/-- `D_q` of the minimum of the cubic is `{1}` in the fibre over `a`: along a trajectory from `1`,
`f ≤ -1/6`, which leaves `w = 1` or `w ≤ -1/2`, and from `w ≤ -1/2` a trajectory would pass `0`. -/
lemma D_min_sub {a : ℝ} (w : ℝ) (hw : (⟨a, w⟩ : T) ∈ descendingManifold ξC {(⟨a, 1⟩ : T)}) :
    w = 1 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := hw
  rw [mem_singleton_iff] at hy
  subst hy
  have hl : Tendsto γ atBot (𝓝 1) := snd_tendsto hlim
  have h0w : γ 0 = w := h0
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hf : Tendsto (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) atBot
      (𝓝 ((1 : ℝ) ^ 3 / 3 - 1 ^ 2 / 2)) := ((hl.pow 3).div_const 3).sub ((hl.pow 2).div_const 2)
  have hge : ∀ s, ∀ᶠ t in atBot, γ s ^ 3 / 3 - γ s ^ 2 / 2 ≤ γ t ^ 3 / 3 - γ t ^ 2 / 2 :=
    fun s ↦ (eventually_le_atBot s).mono fun t ht ↦ fC_antitone hγ ht
  have hw6 : w ^ 3 / 3 - w ^ 2 / 2 ≤ 1 ^ 3 / 3 - 1 ^ 2 / 2 := by
    have := ge_of_tendsto hf (hge 0)
    rwa [h0w] at this
  by_contra hne
  have hpos : 0 < (w - 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  have hw1 : 2 * w + 1 ≤ 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hpos h]
  obtain ⟨t₁, ht₁, ht₁0⟩ := ((hl.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (eventually_le_atBot 0)).exists
  obtain ⟨s, -, hs1⟩ := intermediate_value_Icc' ht₁0 hc.continuousOn
    (show (0 : ℝ) ∈ Icc (γ 0) (γ t₁) from ⟨by rw [h0w]; linarith, by linarith⟩)
  have := ge_of_tendsto hf (hge s)
  simp only [hs1] at this
  norm_num at this

open scoped Classical in
/-- The codimension of `D_p` for the cubic: `0` at the maxima `(a, 0)`, `1` elsewhere. -/
def codimC (p : T) : ℕ := if p.2 = 0 then 0 else 1

lemma codimC_max (a : ℝ) : codimC ⟨a, 0⟩ = 0 := if_pos rfl

lemma codimC_min (a : ℝ) : codimC ⟨a, 1⟩ = 1 := if_neg one_ne_zero

lemma codimC_add (p : T) : codimC p + (1 - codimC p) = Module.finrank ℝ ℝ := by
  have : codimC p ≤ 1 := by unfold codimC; split_ifs <;> simp
  rw [Module.finrank_self]
  omega

open scoped Classical in
/-- The Morse-complex data of the cubic over `a`: critical points `(a, 0)` (maximum) and `(a, 1)`
(minimum), level `Q_p` at `f p - 1/12`, the standard orientation of `ℝ`; `o*(D_max)`, `o*(A_min)`
are the constant `0`-form `1` (open loci), `o*(A_max)`, `o*(D_min)` the `1`-form `w ↦ w` (the loci
are the points); at the only trajectory point `(a, 1/2)` both normal frames are empty. -/
def DC (a : ℝ) : MorseComplexData fC ξC a where
  crit := {⟨a, 0⟩, ⟨a, 1⟩}
  mem_crit := by
    rintro ⟨b, w⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, mk_eq_mk_iff, mem_cs_cubic]
    tauto
  level := fun p ↦ fC p - 1 / 12
  level_lt := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine ⟨by linarith, fun q hq hlt ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | (norm_num [fC] at hlt; done) | norm_num [fC]
  orientation := lineOrientation
  codimD := codimC
  codimA := fun p ↦ 1 - codimC p
  codim_add := fun p _ ↦ codimC_add p
  coD := fun p _ ↦ stdForm (codimC p)
  coA := fun p _ ↦ stdForm (1 - codimC p)
  isCoorientationD := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact isCoorientationAlong_zero (codimC_max a) _
    · exact isCoorientationAlong_one (codimC_min a) (c := 1) fun w hw ↦ D_min_sub w hw
  isCoorientationA := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact isCoorientationAlong_one (by rw [codimC_max]) (c := 0) fun w hw ↦ A_max_sub w hw
    · exact isCoorientationAlong_zero (by rw [codimC_min]) _
  normalised := by
    intro p hp u v _ _ hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine pos_lineOrientation_append (codimC_add p) ?_ u v hu hv
    rcases hp with rfl | rfl
    · exact Or.inl ⟨codimC_max a, by rw [codimC_max]⟩
    · exact Or.inr ⟨codimC_min a, by rw [codimC_min]⟩
  coorientation := fun p hp q hq _ b hb ↦ by
    obtain ⟨rfl, rfl, rfl⟩ := DC_key (by simpa using hp) (by simpa using hq) hb
    have hc : trivializationCoord (⟨a, 1 / 2⟩ : T) = 1 / 2 := rfl
    refine trajectoryCoorientationLine (codimC_max a) (by rw [codimC_min]) hb.1 ?_ ?_
      (by norm_num [ξC])
    · have hsub : Ioo (0 : ℝ) 1 ⊆ {w | fiberPoint a w ∈ descendingManifold ξC {⟨a, 0⟩}} :=
        fun w hw ↦ by
          obtain ⟨s, rfl⟩ : w ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hw
          exact sigmoid_mem_D a s rfl
      rw [hc]
      exact span_tangentCone_top _ hsub (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    · have hsub : Ioo (0 : ℝ) 1 ⊆ {w | fiberPoint a w ∈ ascendingManifold ξC {⟨a, 1⟩}} :=
        fun w hw ↦ by
          obtain ⟨s, rfl⟩ : w ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hw
          exact sigmoid_mem_A a s rfl
      rw [hc]
      exact span_tangentCone_top _ hsub (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)

lemma hasDerivAt_ξC (y : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 2 - w) (2 * y - 1) y :=
  ((hasDerivAt_pow 2 y).sub (hasDerivAt_id' y)).congr_deriv (by push_cast; ring)

/-- The fibre maxima `w = 0` of the cubic have index `1`. -/
lemma morseIndex_cubic_zero : morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) 0 = 1 :=
  morseIndex_eq_one hasDerivAt_cubic (hasDerivAt_ξC 0) (by norm_num)

/-- The fibre minima `w = 1` of the cubic have index `0`. -/
lemma morseIndex_cubic_one : morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) 1 = 0 :=
  morseIndex_eq_zero hasDerivAt_cubic (hasDerivAt_ξC 1) (by norm_num)

/-- `#M'_pq = 1` from the maximum to the minimum of the cubic: the logistic trajectory
meets `Q_p = {f = -1/12}` exactly at `(0, 1/2)`. -/
theorem incidence_max_min : (DC 0).incidence ⟨0, 0⟩ ⟨0, 1⟩ = 1 := by
  have hS : descendingManifold ξC {(⟨0, 0⟩ : T)} ∩ ascendingManifold ξC {(⟨0, 1⟩ : T)} ∩
      fC ⁻¹' {(DC 0).level ⟨0, 0⟩} = {⟨0, 1 / 2⟩} := S_max_min 0
  rw [MorseComplexData.incidence, hS, finsum_mem_singleton, MorseComplexData.sign,
    dif_pos ⟨by simp [DC], by simp [DC],
      morseIndex_cubic_zero.trans (congrArg (· + 1) morseIndex_cubic_one.symm),
      hS.symm ▸ mem_singleton _⟩]
  rw [show (DC 0).orientation = lineOrientation from rfl]
  refine (sign_trajectory_line (k := (DC 0).codimD ⟨0, 0⟩) (i := (DC 0).codimA ⟨0, 1⟩)
    (codimC_max 0)
    (show 1 - codimC ⟨0, 1⟩ = 0 by rw [codimC_min]) _).trans ?_
  rw [sign_pos (by show (0 : ℝ) < -ξC ⟨0, 1 / 2⟩; norm_num [ξC])]
  rfl

/-- `#M'_pp = 0`: no trajectory from the maximum back to itself meets the level below it. -/
theorem incidence_max_max : (DC 0).incidence ⟨0, 0⟩ ⟨0, 0⟩ = 0 := by
  have hS : descendingManifold ξC {(⟨0, 0⟩ : T)} ∩ ascendingManifold ξC {(⟨0, 0⟩ : T)} ∩
      fC ⁻¹' {(DC 0).level ⟨0, 0⟩} = ∅ := by
    ext ⟨b, w⟩
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, ⟨γ', hγ', h0', y', hy', hlim'⟩⟩, hlev⟩
    rw [mem_singleton_iff] at hy'
    subst hy'
    have hl' : Tendsto γ' atTop (𝓝 0) := snd_tendsto hlim'
    have hv : w ^ 3 / 3 - w ^ 2 / 2 = -1 / 12 := by
      have : fC ⟨b, w⟩ = fC ⟨0, 0⟩ - 1 / 12 := hlev
      simp only [fC] at this
      linarith
    have hf : Tendsto (fun t ↦ γ' t ^ 3 / 3 - γ' t ^ 2 / 2) atTop
        (𝓝 ((0 : ℝ) ^ 3 / 3 - 0 ^ 2 / 2)) := ((hl'.pow 3).div_const 3).sub ((hl'.pow 2).div_const 2)
    have hle : ∀ᶠ t in atTop, γ' t ^ 3 / 3 - γ' t ^ 2 / 2 ≤ -1 / 12 := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := fC_antitone hγ' ht
      have h0w : γ' 0 = w := h0'
      simp only [h0w] at this
      linarith
    have := le_of_tendsto hf hle
    norm_num at this
  rw [MorseComplexData.incidence, hS, finsum_mem_empty]

lemma morseIndex_sq : morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 2) 0 = 0 :=
  morseIndex_eq_zero hasDerivAt_sq ((hasDerivAt_id' 0).const_mul 2) (by norm_num)

/-- Descending manifolds of sets in the zero section of `w²` lie in the zero section. -/
lemma mem_D_sq_of {p : Set T} (hp : ∀ y ∈ p, y.2 = 0) {z : T}
    (hz : z ∈ descendingManifold ξSq p) : z.2 = 0 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := hz
  have hy0 : y.2 = 0 := hp y hy
  have hl : Tendsto γ atBot (𝓝 0) := hy0 ▸ snd_tendsto hlim
  have hanti : Antitone fun t ↦ γ t ^ 2 :=
    antitone_of_hasDerivAt_nonpos (f' := fun t ↦ -(4 * γ t ^ 2))
      (fun t ↦ ((hγ t).pow 2).congr_deriv (by
        change ((2 : ℕ) : ℝ) * γ t ^ (2 - 1) * -(2 * γ t) = -(4 * γ t ^ 2)
        push_cast
        ring))
      fun t ↦ by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (γ t)]
  have hle : γ 0 ^ 2 ≤ 0 ^ 2 :=
    ge_of_tendsto (hl.pow 2) ((eventually_le_atBot 0).mono fun t ht ↦ hanti ht)
  have : γ 0 = 0 := by nlinarith [sq_nonneg (γ 0)]
  rw [← this]
  exact h0.symm

open scoped Classical in
/-- The Morse-complex data of `w²` over `a`: one critical point `(a, 0)`, of index `0`. -/
def DQ (a : ℝ) : MorseComplexData fSq ξSq a where
  crit := {⟨a, 0⟩}
  mem_crit := by
    rintro ⟨b, w⟩
    simp only [Finset.mem_singleton, mk_eq_mk_iff, mem_cs_sq]
  level := fun p ↦ fSq p - 1
  level_lt := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    refine ⟨by linarith, fun q hq hlt ↦ ?_⟩
    simp only [Finset.mem_singleton] at hq
    subst hq
    exact absurd hlt (lt_irrefl _)
  orientation := lineOrientation
  codimD := fun _ ↦ 1
  codimA := fun _ ↦ 0
  codim_add := fun _ _ ↦ by simp
  coD := fun _ _ ↦ stdForm 1
  coA := fun _ _ ↦ stdForm 0
  isCoorientationD := fun p hp ↦ by
    rw [Finset.mem_singleton] at hp
    subst hp
    exact isCoorientationAlong_one rfl (c := 0) fun w hw ↦
      mem_D_sq_of (fun y hy ↦ by rw [mem_singleton_iff.1 hy]) hw
  isCoorientationA := fun _ _ ↦ isCoorientationAlong_zero rfl _
  normalised := fun _ _ u v _ _ hu hv ↦
    pos_lineOrientation_append (by simp) (Or.inr ⟨rfl, rfl⟩) u v hu hv
  coorientation := fun p hp _ _ _ b hb ↦ False.elim (by
    rw [Finset.mem_singleton] at hp
    subst hp
    have h1 : fSq b = fSq ⟨a, 0⟩ - 1 := hb.2
    simp only [fSq] at h1
    nlinarith [sq_nonneg b.2])

lemma DQ_isEmpty (k : ℕ) (hk : k ≠ 0) : IsEmpty ((DQ 0).crit.filter fun x ↦
    morseIndex 𝓘(ℝ, ℝ) (fiberRep fSq (0 : ℝ)) (trivializationCoord x) = k) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  rw [Finset.mem_filter] at hx
  obtain ⟨hx, hi⟩ := hx
  have hx' : x = ⟨0, 0⟩ := by simpa [DQ] using hx
  subst hx'
  exact hk (hi.symm.trans morseIndex_sq)

instance (k : ℕ) : Subsingleton ((DQ 0).Chains (k + 1)) :=
  haveI := DQ_isEmpty (k + 1) (Nat.succ_ne_zero k)
  inferInstance

lemma hdQ : ∀ k, (DQ 0).boundary k ∘ₗ (DQ 0).boundary (k + 1) = 0 := fun k ↦
  LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0]; simp

/-- Non-instance: the Morse complex of `w²` (`ℤ` in degree `0`, not acyclic) has no propagator. -/
theorem isEmpty_propagator_sq : IsEmpty ((DQ 0).Propagator hdQ) := by
  refine ⟨fun H ↦ ?_⟩
  have hmem : (⟨0, 0⟩ : T) ∈ (DQ 0).crit.filter fun x ↦
      morseIndex 𝓘(ℝ, ℝ) (fiberRep fSq (0 : ℝ)) (trivializationCoord x) = 0 :=
    Finset.mem_filter.2 ⟨by simp [DQ], morseIndex_sq⟩
  let e : (DQ 0).Chains 0 := Finsupp.single ⟨_, hmem⟩ 1
  have hd : dNext 0 H.hom = 0 := by
    have h0 : ((DQ 0).complex hdQ).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
      ((DQ 0).complex hdQ).shape _ _ (by simp)
    show ((DQ 0).complex hdQ).d 0 _ ≫ H.hom _ 0 = 0
    rw [h0, Limits.zero_comp]
  have hp : prevD 0 H.hom = 0 := by
    rw [prevD_eq H.hom (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
    have : Subsingleton (((DQ 0).complex hdQ).X 1) :=
      (inferInstance : Subsingleton ((DQ 0).Chains 1))
    ext x
    show (((DQ 0).complex hdQ).d 1 0).hom ((H.hom 0 1).hom x) = 0
    rw [Subsingleton.elim ((H.hom 0 1).hom x) 0, map_zero]
  have h := congrArg (fun φ ↦ φ.hom e) (H.comm 0)
  simp only [HomologicalComplex.id_f, hd, hp, HomologicalComplex.zero_f, add_zero,
    ModuleCat.hom_id, ModuleCat.hom_zero] at h
  exact Finsupp.single_ne_zero.2 one_ne_zero h

open scoped Classical in
/-- The Morse-complex data of the linear fibre function `w`: no critical points. -/
def D0 : MorseComplexData fLin ξ1 (0 : ℝ) where
  crit := ∅
  mem_crit := fun x ↦ by simp [not_mem_cs_lin x]
  level := fun p ↦ fLin p - 1
  level_lt := fun p hp ↦ absurd hp (Finset.notMem_empty p)
  orientation := lineOrientation
  codimD := fun _ ↦ 0
  codimA := fun _ ↦ 0
  codim_add := fun p hp ↦ absurd hp (Finset.notMem_empty p)
  coD := fun _ _ ↦ stdForm 0
  coA := fun _ _ ↦ stdForm 0
  isCoorientationD := fun p hp ↦ absurd hp (Finset.notMem_empty p)
  isCoorientationA := fun p hp ↦ absurd hp (Finset.notMem_empty p)
  normalised := fun p hp ↦ absurd hp (Finset.notMem_empty p)
  coorientation := fun p hp ↦ absurd hp (Finset.notMem_empty p)

instance (k : ℕ) : Subsingleton (D0.Chains k) :=
  haveI : IsEmpty (D0.crit.filter fun x ↦
      morseIndex 𝓘(ℝ, ℝ) (fiberRep fLin (0 : ℝ)) (trivializationCoord x) = k) :=
    ⟨fun ⟨x, hx⟩ ↦ by simp [D0] at hx⟩
  inferInstance

lemma hd0 : ∀ k, D0.boundary k ∘ₗ D0.boundary (k + 1) = 0 := fun k ↦
  LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0]; simp

/-- Degenerate case: the Morse complex without critical points (the zero complex) has a
propagator. -/
theorem nonempty_propagator_zero : Nonempty (D0.Propagator hd0) :=
  ⟨{ hom := fun _ _ ↦ 0
     comm := fun i ↦ by
       have : Subsingleton ((D0.complex hd0).X i) := (inferInstance : Subsingleton (D0.Chains i))
       ext x
       exact Subsingleton.elim _ _ }⟩

lemma proj_seg_le {f : T → ℝ} {ξ : T → ℝ} {x y : T} (γ : ZPath 𝓘(ℝ) f ξ hB ηB x y)
    (i : Fin γ.n) : ((γ.seg i).toFun (γ.seg i).hi).proj ≤ ((γ.seg i).toFun (γ.seg i).lo).proj := by
  have hd := γ.descending i
  cases hv : γ.vertical i
  · rw [hv] at hd
    exact hd
  · obtain ⟨⟨⟨hle, -, -⟩, b, hb⟩, -⟩ := (γ.flowLine i hv).1
    rw [hb _ ⟨hle, le_rfl⟩, hb _ ⟨le_rfl, hle⟩]

lemma proj_le {f : T → ℝ} {ξ : T → ℝ} {x y : T} (γ : ZPath 𝓘(ℝ) f ξ hB ηB x y) :
    y.proj ≤ x.proj := by
  have key : ∀ m (hm : m < γ.n),
      ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).hi).proj ≤ x.proj := by
    intro m
    induction m with
    | zero => intro hm; exact (proj_seg_le γ _).trans (le_of_eq (by rw [γ.start ⟨0, hm⟩ rfl]))
    | succ m ih =>
      intro hm
      have hc := γ.chain ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
      exact (proj_seg_le γ _).trans (by rw [← hc]; exact ih (by omega))
  have := key (γ.n - 1) (by have := γ.pos; omega)
  rwa [γ.finish ⟨γ.n - 1, by have := γ.pos; omega⟩ (by simp; have := γ.pos; omega)] at this

lemma count_form_empty {Z : Type*} (h : IsEmpty Z) (r : Z → Z → Prop) (s : Z → ℤ) :
    (Nat.card (Quot.mk r '' {z | s z = 1}) : ℤ) - Nat.card (Quot.mk r '' {z | s z = -1}) = 0 := by
  simp [Set.eq_empty_of_isEmpty]

lemma count_form_one {Z : Type*} (r : Z → Z → Prop) (s : Z → ℤ) (z₀ : Z) (hr : ∀ z z', r z z')
    (hs : ∀ z, s z = 1) :
    (Nat.card (Quot.mk r '' {z | s z = 1}) : ℤ) - Nat.card (Quot.mk r '' {z | s z = -1}) = 1 := by
  have h1 : Quot.mk r '' {z | s z = 1} = {Quot.mk r z₀} := by
    ext q
    induction q using Quot.ind with
    | mk z => exact ⟨fun _ ↦ Quot.sound (hr z z₀), fun _ ↦ ⟨z, hs z, rfl⟩⟩
  have h2 : {z | s z = -1} = ∅ := by
    ext z
    simp [hs z]
  rw [h1, h2, image_empty]
  simp

/-- `n_α(x, y) = 0` when `h(π x) < h(π y)`: Z-paths descend in `h ∘ π`. -/
theorem count_ascending (α : PathSegment ℝ) (d : IISignData fSq ξSq α) :
    ZPath.count 𝓘(ℝ) fSq ξSq hB ηB α d ⟨-1, 0⟩ ⟨0, 0⟩ = 0 := by
  dsimp only [ZPath.count]
  exact count_form_empty ⟨fun γ ↦ absurd (proj_le γ.1) (by show ¬ (0 : ℝ) ≤ -1; norm_num)⟩ _ _

/-- `n_α(x, y) = 0` over a flow-line with empty parameter interval: no Z-path lies over it. -/
theorem count_over_empty (d : IISignData fSq ξSq ⟨1, 0, fun t ↦ t⟩) :
    ZPath.count 𝓘(ℝ) fSq ξSq hB ηB ⟨1, 0, fun t ↦ t⟩ d ⟨0, 1⟩ ⟨-1, 0⟩ = 0 := by
  dsimp only [ZPath.count]
  refine count_form_empty ⟨fun γ ↦ ?_⟩ _ _
  obtain ⟨t, ht, -⟩ := γ.2.2.2 ⟨0, γ.1.pos⟩ _ ⟨le_rfl, (seg_isEmbedding γ.1 _).1⟩
  exact absurd (ht.1.trans ht.2) (by norm_num)

lemma T_ext {x y : T} (h1 : x.proj = y.proj) (h2 : x.2 = y.2) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

/-- A flow line for the fields `2 (w - g b)` that starts on the graph of `g` is constant. -/
lemma flowLine_quad_const {ξ : T → ℝ} {g : ℝ → ℝ} (hξ : ∀ x, ξ x = 2 * (x.2 - g x.proj))
    {σ : PathSegment T} (hσ : σ.IsFlowLine ξ) (h0 : (σ.toFun σ.lo).2 = g (σ.toFun σ.lo).proj) :
    σ.lo = σ.hi := by
  obtain ⟨⟨⟨hle, hc, hinj⟩, b, hb⟩, -, hd⟩ := hσ
  rw [hb _ ⟨le_rfl, hle⟩] at h0
  have hcw : ContinuousOn (fun t ↦ ((σ.toFun t).2 - g b) ^ 2) (Icc σ.lo σ.hi) :=
    ((continuous_snd'.comp_continuousOn hc).sub continuousOn_const).pow 2
  have hder : ∀ t ∈ Ioo σ.lo σ.hi, ∃ C : ℝ, 0 < C ∧
      HasDerivAt (fun t ↦ ((σ.toFun t).2 - g b) ^ 2) (-(4 * C * ((σ.toFun t).2 - g b) ^ 2)) t := by
    intro t ht
    obtain ⟨C, hC, hD⟩ := hd t ht
    have hD' : HasDerivAt (fun t ↦ (σ.toFun t).2) (-(C * (2 * ((σ.toFun t).2 - g b)))) t := by
      have h := hξ (σ.toFun t)
      rw [hb t (Ioo_subset_Icc_self ht)] at h
      rw [← h]
      exact hD
    exact ⟨C, hC, ((hD'.sub_const (g b)).pow 2).congr_deriv (by push_cast; ring)⟩
  have hanti : AntitoneOn (fun t ↦ ((σ.toFun t).2 - g b) ^ 2) (Icc σ.lo σ.hi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcw ?_ ?_ <;> rw [interior_Icc]
    · intro t ht
      obtain ⟨C, -, hD⟩ := hder t ht
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨C, hC, hD⟩ := hder t ht
      rw [hD.deriv]
      nlinarith [mul_nonneg hC.le (sq_nonneg ((σ.toFun t).2 - g b))]
  have hw : (σ.toFun σ.hi).2 = g b := by
    have := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [h0, sub_self] at this
    nlinarith [sq_nonneg ((σ.toFun σ.hi).2 - g b)]
  exact hinj ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ (T_ext (by rw [hb _ ⟨le_rfl, hle⟩, hb _ ⟨hle, le_rfl⟩])
    (by rw [h0, hw]))

variable {hh : ℝ → ℝ} {ηh : (b : ℝ) → TangentSpace 𝓘(ℝ) b} {f ξ : T → ℝ} {g : ℝ → ℝ} {x y : T}

/-- For the fields `2 (w - g b)`, a Z-path that starts on the graph of `g` stays on it. -/
lemma mem_graph_of_quad (hξ : ∀ x, ξ x = 2 * (x.2 - g x.proj))
    (hf : ∀ x ∈ fiberwiseCriticalSet f, x.2 = g x.proj) (γ : ZPath 𝓘(ℝ) f ξ hh ηh x y)
    (hx : x.2 = g x.proj) (i : Fin γ.n) :
    ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj := by
  have hseg : ∀ i : Fin γ.n,
      ((γ.seg i).toFun (γ.seg i).lo).2 = g ((γ.seg i).toFun (γ.seg i).lo).proj →
      ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
        ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj := fun i h0 t ht ↦ by
    cases hv : γ.vertical i
    · obtain ⟨⟨-, p, ⟨z, hz, rfl⟩, hmap⟩, -, -⟩ := γ.horizontal i hv
      exact hf _ (connectedComponentIn_subset _ _ (hmap ht))
    · have := flowLine_quad_const hξ (γ.flowLine i hv).1 h0
      rwa [le_antisymm (ht.2.trans this.ge) ht.1]
  have hlo : ∀ m (hm : m < γ.n), ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).lo).2 =
      g ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).lo).proj := by
    intro m
    induction m with
    | zero => intro hm; rw [γ.start ⟨0, hm⟩ rfl]; exact hx
    | succ m ih =>
      intro hm
      rw [← γ.chain ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl]
      exact hseg _ (ih (by omega)) _ ⟨(seg_isEmbedding γ _).1, le_rfl⟩
  exact hseg i (hlo i.1 i.2)

lemma vertical_parity (γ : ZPath 𝓘(ℝ) f ξ hh ηh x y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true) :
    ∀ j (hj : j < γ.n), γ.vertical ⟨j, hj⟩ = decide (j % 2 = 0)
  | 0, hj => by simpa using h0
  | j + 1, hj => by
    rw [γ.alternate ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl, vertical_parity γ h0 j (by omega)]
    by_cases h : j % 2 = 0 <;> simp [h] <;> omega

lemma vconst (γ : ZPath 𝓘(ℝ) f ξ hh ηh x y)
    (hg : ∀ i, ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj) (i : Fin γ.n)
    (hv : γ.vertical i = true) : (γ.seg i).lo = (γ.seg i).hi := by
  obtain ⟨⟨⟨hle, -, hinj⟩, b, hb⟩, -⟩ := (γ.flowLine i hv).1
  have e : ((γ.seg i).toFun (γ.seg i).lo).proj = ((γ.seg i).toFun (γ.seg i).hi).proj := by
    rw [hb _ ⟨le_rfl, hle⟩, hb _ ⟨hle, le_rfl⟩]
  exact hinj ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
    (T_ext e (by rw [hg i _ ⟨le_rfl, hle⟩, hg i _ ⟨hle, le_rfl⟩, e]))

/-- A Z-path on a graph whose first and last segments are vertical has three segments. -/
lemma n_eq_three (γ : ZPath 𝓘(ℝ) f ξ hh ηh x y)
    (hg : ∀ i, ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj)
    (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true) : γ.n = 3 := by
  have hpar := vertical_parity γ h0
  have hodd : (γ.n - 1) % 2 = 0 := by
    have := hpar (γ.n - 1) (Nat.sub_lt γ.pos one_pos)
    rw [h1] at this
    simpa using this.symm
  have hpos := γ.pos
  have hv : ∀ j (hj : j < γ.n), j % 2 = 0 → (γ.seg ⟨j, hj⟩).lo = (γ.seg ⟨j, hj⟩).hi :=
    fun j hj he ↦ vconst γ hg _ (by rw [hpar]; simpa using he)
  rcases (by omega : γ.n = 1 ∨ γ.n = 3 ∨ 5 ≤ γ.n) with hn | hn | hn
  · exact absurd (hv 0 (by omega) rfl) (γ.single ⟨0, by omega⟩ hn).ne
  · exact hn
  · have := (γ.flowLine ⟨2, by omega⟩ (by rw [hpar]; rfl)).2 (by simp) (by simp; omega)
    exact absurd (hv 2 (by omega) rfl) this.ne

lemma reparam_const {X : Type*} {σ τ : PathSegment X} (hσ : σ.lo = σ.hi) (hτ : τ.lo = τ.hi)
    (h : τ.toFun τ.lo = σ.toFun σ.lo) : σ.Reparam τ := by
  refine ⟨fun _ ↦ σ.lo, fun a ha b hb hab ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [← hτ] at ha hb
    exact absurd hab (by rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]; exact lt_irrefl _)
  · rw [← hτ, ← hσ, Icc_self, Icc_self, image_singleton]
  · rw [← hτ] at ht
    rw [le_antisymm ht.2 ht.1, h]

lemma reparam_core {g g' : ℝ → ℝ} {a b a' b' : ℝ} (hab : a ≤ b) (ha'b' : a' ≤ b')
    (hg : StrictMonoOn g (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hg' : StrictMonoOn g' (Icc a' b')) (hg'c : ContinuousOn g' (Icc a' b'))
    (ha : g' a' = g a) (hb : g' b' = g b) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc a' b') ∧ φ '' Icc a' b' = Icc a b ∧
      ∀ t ∈ Icc a' b', g' t = g (φ t) := by
  have hsub : ∀ t ∈ Icc a' b', g' t ∈ g '' Icc a b := fun t ht ↦
    intermediate_value_Icc hab hgc
      ⟨by rw [← ha]; exact hg'.monotoneOn ⟨le_rfl, ha'b'⟩ ht ht.1,
        by rw [← hb]; exact hg'.monotoneOn ht ⟨ha'b', le_rfl⟩ ht.2⟩
  refine ⟨fun t ↦ Function.invFunOn g (Icc a b) (g' t), fun t₁ h₁ t₂ h₂ hlt ↦ ?_, ?_,
    fun t ht ↦ (Function.invFunOn_eq (hsub t ht)).symm⟩
  · refine (hg.lt_iff_lt (Function.invFunOn_mem (hsub t₁ h₁))
      (Function.invFunOn_mem (hsub t₂ h₂))).1 ?_
    rw [Function.invFunOn_eq (hsub t₁ h₁), Function.invFunOn_eq (hsub t₂ h₂)]
    exact hg' h₁ h₂ hlt
  · ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Function.invFunOn_mem (hsub t ht)
    · intro hs
      obtain ⟨t, ht, hts⟩ : g s ∈ g' '' Icc a' b' := intermediate_value_Icc ha'b' hg'c
        ⟨by rw [ha]; exact hg.monotoneOn ⟨le_rfl, hab⟩ hs hs.1,
          by rw [hb]; exact hg.monotoneOn hs ⟨hab, le_rfl⟩ hs.2⟩
      refine ⟨t, ht, hg.injOn (Function.invFunOn_mem (hsub t ht)) hs ?_⟩
      rw [Function.invFunOn_eq (hsub t ht), hts]

/-- Two embedded segments of a graph with the same end points are reparametrisations of each
other. -/
lemma reparam_graph {σ τ : PathSegment T} (hσ : σ.IsEmbedding) (hτ : τ.IsEmbedding)
    (hσ0 : ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).2 = g (σ.toFun t).proj)
    (hτ0 : ∀ t ∈ Icc τ.lo τ.hi, (τ.toFun t).2 = g (τ.toFun t).proj)
    (hσl : σ.lo < σ.hi) (hτl : τ.lo < τ.hi)
    (hlo : τ.toFun τ.lo = σ.toFun σ.lo) (hhi : τ.toFun τ.hi = σ.toFun σ.hi) : σ.Reparam τ := by
  have hcp := FiberBundle.continuous_proj ℝ (Bundle.Trivial ℝ ℝ)
  have hgc : ContinuousOn (fun t ↦ (σ.toFun t).proj) (Icc σ.lo σ.hi) :=
    hcp.comp_continuousOn hσ.2.1
  have hg'c : ContinuousOn (fun t ↦ (τ.toFun t).proj) (Icc τ.lo τ.hi) :=
    hcp.comp_continuousOn hτ.2.1
  have hgi : InjOn (fun t ↦ (σ.toFun t).proj) (Icc σ.lo σ.hi) := fun s hs s' hs' e ↦
    hσ.2.2 hs hs' (T_ext e (by rw [hσ0 s hs, hσ0 s' hs']; exact congrArg g e))
  have hg'i : InjOn (fun t ↦ (τ.toFun t).proj) (Icc τ.lo τ.hi) := fun s hs s' hs' e ↦
    hτ.2.2 hs hs' (T_ext e (by rw [hτ0 s hs, hτ0 s' hs']; exact congrArg g e))
  have ha : (τ.toFun τ.lo).proj = (σ.toFun σ.lo).proj := by rw [hlo]
  have hb : (τ.toFun τ.hi).proj = (σ.toFun σ.hi).proj := by rw [hhi]
  have fin : ∀ φ : ℝ → ℝ, φ '' Icc τ.lo τ.hi = Icc σ.lo σ.hi →
      (∀ t ∈ Icc τ.lo τ.hi, (τ.toFun t).proj = (σ.toFun (φ t)).proj) →
      ∀ t ∈ Icc τ.lo τ.hi, τ.toFun t = σ.toFun (φ t) := fun φ himg hφ t ht ↦
    T_ext (hφ t ht) (by rw [hτ0 t ht, hσ0 (φ t) (himg ▸ mem_image_of_mem φ ht), hφ t ht])
  have hσm : σ.lo ∈ Icc σ.lo σ.hi := ⟨le_rfl, hσl.le⟩
  have hσM : σ.hi ∈ Icc σ.lo σ.hi := ⟨hσl.le, le_rfl⟩
  have hτm : τ.lo ∈ Icc τ.lo τ.hi := ⟨le_rfl, hτl.le⟩
  have hτM : τ.hi ∈ Icc τ.lo τ.hi := ⟨hτl.le, le_rfl⟩
  rcases hgc.strictMonoOn_of_injOn_Icc' hσl.le hgi with hg | hg <;>
    rcases hg'c.strictMonoOn_of_injOn_Icc' hτl.le hg'i with hg' | hg'
  · obtain ⟨φ, h1, h2, h3⟩ := reparam_core hσl.le hτl.le hg hgc hg' hg'c ha hb
    exact ⟨φ, h1, h2, fin φ h2 h3⟩
  · have := hg hσm hσM hσl
    have := hg' hτm hτM hτl
    simp only [ha, hb] at *
    linarith
  · have := hg hσm hσM hσl
    have := hg' hτm hτM hτl
    simp only [ha, hb] at *
    linarith
  · obtain ⟨φ, h1, h2, h3⟩ := reparam_core (g := fun t ↦ -(σ.toFun t).proj)
      (g' := fun t ↦ -(τ.toFun t).proj) hσl.le hτl.le hg.neg hgc.neg hg'.neg hg'c.neg
      (by simp only [ha]) (by simp only [hb])
    exact ⟨φ, h1, h2, fin φ h2 fun t ht ↦ neg_inj.1 (h3 t ht)⟩

/-- Two Z-paths on a graph whose first and last segments are vertical are equivalent. -/
lemma equivalent_of_graph {γ γ' : ZPath 𝓘(ℝ) f ξ hh ηh x y}
    (hg : ∀ i, ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj)
    (hg' : ∀ i, ∀ t ∈ Icc (γ'.seg i).lo (γ'.seg i).hi,
      ((γ'.seg i).toFun t).2 = g ((γ'.seg i).toFun t).proj)
    (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true)
    (h0' : γ'.vertical ⟨0, γ'.pos⟩ = true)
    (h1' : γ'.vertical ⟨γ'.n - 1, Nat.sub_lt γ'.pos one_pos⟩ = true) : γ.Equivalent γ' := by
  have hn := n_eq_three γ hg h0 h1
  have hn' := n_eq_three γ' hg' h0' h1'
  have e : γ.n = γ'.n := hn.trans hn'.symm
  have hp := vertical_parity γ h0
  have hp' := vertical_parity γ' h0'
  have c0 := vconst γ hg ⟨0, by omega⟩ (by rw [hp]; rfl)
  have c2 := vconst γ hg ⟨2, by omega⟩ (by rw [hp]; rfl)
  have c0' := vconst γ' hg' ⟨0, by omega⟩ (by rw [hp']; rfl)
  have c2' := vconst γ' hg' ⟨2, by omega⟩ (by rw [hp']; rfl)
  have s0 := γ.start ⟨0, by omega⟩ rfl
  have s0' := γ'.start ⟨0, by omega⟩ rfl
  have f2 := γ.finish ⟨2, by omega⟩ (by simp [hn])
  have f2' := γ'.finish ⟨2, by omega⟩ (by simp [hn'])
  have k01 := γ.chain ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
  have k12 := γ.chain ⟨1, by omega⟩ ⟨2, by omega⟩ rfl
  have k01' := γ'.chain ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
  have k12' := γ'.chain ⟨1, by omega⟩ ⟨2, by omega⟩ rfl
  have hh1 : γ.vertical ⟨1, by omega⟩ = false := by rw [hp]; rfl
  have hh1' : γ'.vertical ⟨1, by omega⟩ = false := by rw [hp']; rfl
  refine ⟨e, fun ⟨i, hi⟩ ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp only [Fin.cast_mk]
  · exact reparam_const c0 c0' (s0'.trans s0.symm)
  · have hH := γ.horizontal _ hh1
    have hH' := γ'.horizontal _ hh1'
    refine reparam_graph hH.1.1 hH'.1.1 (hg _) (hg' _) hH.2.1 hH'.2.1 ?_ ?_
    · rw [← k01, ← k01', ← c0, ← c0', s0, s0']
    · rw [k12, k12', c2, c2', f2, f2']
  · refine reparam_const c2 c2' ?_
    rw [c2, c2', f2, f2']

/-- A flow line that consists of critical points has the sign `1`. -/
theorem sign_eq_one_of_critical {α : PathSegment ℝ} (d : IISignData f ξ α) {σ : PathSegment T}
    (hσ : σ.IsFlowLine ξ) (h : ∀ t ∈ Icc σ.lo σ.hi, σ.toFun t ∈ fiberwiseCriticalSet f) :
    d.sign σ = 1 :=
  d.sign_eq_one σ hσ fun t ht _ _ _ _ _ hz e ↦ hz.2.2.2.2.2.2 (e ▸ h t ht)

lemma sign_eq_one_of_graph {α : PathSegment ℝ} (d : IISignData f ξ α)
    (hcrit : ∀ b, ⟨b, g b⟩ ∈ fiberwiseCriticalSet f) {γ : ZPath 𝓘(ℝ) f ξ hh ηh x y}
    (hg : ∀ i, ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj) : γ.sign 𝓘(ℝ) d = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  split_ifs with hv
  · refine sign_eq_one_of_critical d (γ.flowLine i hv).1 fun t ht ↦ ?_
    rw [show (γ.seg i).toFun t = ⟨((γ.seg i).toFun t).proj, g ((γ.seg i).toFun t).proj⟩ from
      T_ext rfl (hg i t ht)]
    exact hcrit _
  · rfl

/-- The number of Z-paths over `α` from `x` to `y` is `1` if all Z-paths from `x` to `y` stay on a
graph of critical points and one whose first and last segments are vertical lies over `α`. -/
theorem count_eq_one_of_graph {α : PathSegment ℝ} (d : IISignData f ξ α)
    (hcrit : ∀ b, ⟨b, g b⟩ ∈ fiberwiseCriticalSet f)
    (hall : ∀ γ : ZPath 𝓘(ℝ) f ξ hh ηh x y, ∀ i, ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj)
    (γ₀ : ZPath 𝓘(ℝ) f ξ hh ηh x y) (h0 : γ₀.vertical ⟨0, γ₀.pos⟩ = true)
    (h1 : γ₀.vertical ⟨γ₀.n - 1, Nat.sub_lt γ₀.pos one_pos⟩ = true)
    (hα : ∀ i, ∀ t ∈ Icc (γ₀.seg i).lo (γ₀.seg i).hi,
      ((γ₀.seg i).toFun t).proj ∈ α.toFun '' Icc α.lo α.hi) :
    ZPath.count 𝓘(ℝ) f ξ hh ηh α d x y = 1 := by
  dsimp only [ZPath.count]
  exact count_form_one _ _ ⟨γ₀, h0, h1, hα⟩
    (fun z z' ↦ equivalent_of_graph (hall z.1) (hall z'.1) z.2.1 z.2.2.1 z'.2.1 z'.2.2.1)
    fun z ↦ sign_eq_one_of_graph d hcrit (hall z.1)

lemma isFlowLine_constAt (ξ : T → ℝ) (c : ℝ) (x : T) :
    (⟨c, c, fun _ ↦ x⟩ : PathSegment T).IsFlowLine ξ :=
  ⟨⟨⟨le_rfl, continuousOn_const, fun _ ha _ hb _ ↦ (le_antisymm ha.2 ha.1).trans
    (le_antisymm hb.2 hb.1).symm⟩, x.proj, fun _ _ ↦ rfl⟩, isRegular_point c _,
    fun _ hT ↦ absurd (hT.1.trans hT.2) (lt_irrefl c)⟩

/-- A constant segment. -/
def σK (x : T) : PathSegment T := ⟨0, 0, fun _ ↦ x⟩

lemma isFlowLine_σK (ξ : T → ℝ) (x : T) : (σK x).IsFlowLine ξ :=
  isFlowLine_constAt ξ 0 x

/-- The normal-form Z-path `(const, σH, const)` from `(0, 0)` to `(-1, 0)`. -/
def γ3 : ZPath 𝓘(ℝ) fSq ξSq hB ηB ⟨0, 0⟩ ⟨-1, 0⟩ where
  n := 3
  seg := ![σK ⟨0, 0⟩, σH, σK ⟨-1, 0⟩]
  vertical := ![true, false, true]
  pos := three_pos
  descending := fun i ↦ by
    fin_cases i
    exacts [le_refl (fSq ⟨0, 0⟩), isDescending_horizontal, le_refl (fSq ⟨-1, 0⟩)]
  start := by intro i hi; fin_cases i <;> simp_all [σK]
  finish := by intro i hi; fin_cases i <;> simp_all [σK]
  chain := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σK, σH]
  alternate := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  flowLine := fun i hv ↦ by
    fin_cases i
    · exact ⟨isFlowLine_σK _ _, fun h ↦ absurd rfl h⟩
    · exact absurd hv (by decide)
    · exact ⟨isFlowLine_σK _ _, fun _ h ↦ absurd rfl h⟩
  horizontal := fun i hv ↦ by
    fin_cases i
    · exact absurd hv (by decide)
    · exact ⟨isHorizontal_σH, zero_lt_one, isBaseFlowLine_neg⟩
    · exact absurd hv (by decide)
  single := fun _ h ↦ absurd h (by norm_num)

/-- `n_α((0, 0), (-1, 0)) = 1` over `α = αNeg` for `f = w²`: `(const, σH, const)` is the
only class in normal form. -/
theorem count_αNeg (d : IISignData fSq ξSq αNeg) :
    ZPath.count 𝓘(ℝ) fSq ξSq hB ηB αNeg d ⟨0, 0⟩ ⟨-1, 0⟩ = 1 := by
  refine count_eq_one_of_graph (g := fun _ ↦ 0) d (fun _ ↦ (mem_cs_sq _).2 rfl)
    (fun γ ↦ mem_graph_of_quad (g := fun _ ↦ 0) ξSq_eq (fun x hx ↦ (mem_cs_sq x).1 hx) γ rfl) γ3
    rfl rfl fun i t ht ↦ ?_
  fin_cases i
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [αNeg, γ3, σK]⟩
  · exact ⟨t, ht, rfl⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [αNeg, γ3, σK]⟩

/-- The single horizontal segment `σH` is a Z-path from `(0, 0)` to `(-1, 0)`. -/
def γ1 : ZPath 𝓘(ℝ) fSq ξSq hB ηB ⟨0, 0⟩ ⟨-1, 0⟩ where
  n := 1
  seg := ![σH]
  vertical := ![false]
  pos := one_pos
  descending := fun i ↦ by fin_cases i; exact isDescending_horizontal
  start := by intro i hi; fin_cases i; simp [σH]
  finish := by intro i hi; fin_cases i; simp [σH]
  chain := by intro i j hij; fin_cases i; fin_cases j; simp at hij
  alternate := by intro i j hij; fin_cases i; fin_cases j; simp at hij
  flowLine := fun i h ↦ by fin_cases i; exact absurd h (by decide)
  horizontal := fun i _ ↦ by
    fin_cases i; exact ⟨isHorizontal_σH, zero_lt_one, isBaseFlowLine_neg⟩
  single := fun i _ ↦ by fin_cases i; exact zero_lt_one

/-- The Z-path `(σC', σH)` with the constant segment read on `[5, 5]` instead of `[0, 0]`. -/
def γ0s : ZPath 𝓘(ℝ) fSq ξSq hB ηB ⟨0, 0⟩ ⟨-1, 0⟩ where
  n := 2
  seg := ![⟨5, 5, fun _ ↦ ⟨0, 0⟩⟩, σH]
  vertical := ![true, false]
  pos := two_pos
  descending := Fin.forall_fin_two.2 ⟨le_refl (fSq ⟨0, 0⟩), isDescending_horizontal⟩
  start := by intro i hi; fin_cases i <;> simp_all
  finish := by intro i hi; fin_cases i <;> simp_all [σH]
  chain := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σH]
  alternate := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  flowLine := Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨isFlowLine_constAt _ 5 _, fun h ↦ absurd rfl h⟩,
    fun h ↦ absurd h (by decide)⟩
  horizontal := Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide),
    fun _ ↦ ⟨isHorizontal_σH, zero_lt_one, isBaseFlowLine_neg⟩⟩
  single := fun _ h ↦ absurd h (by norm_num)

/-- Reading the constant segment on another parameter interval gives an equivalent Z-path. -/
theorem equivalent_γ0_γ0s : γ0.Equivalent γ0s :=
  ⟨rfl, Fin.forall_fin_two.2 ⟨reparam_const rfl rfl rfl,
    ⟨id, strictMonoOn_id, image_id _, fun _ _ ↦ rfl⟩⟩⟩

/-- `(const, σH)` and `(σH)` are not equivalent (different numbers of segments): only the normal
form is counted by `ZPath.count`. -/
theorem not_equivalent_γ0_γ1 : ¬ γ0.Equivalent γ1 := fun ⟨e, _⟩ ↦ absurd e (by decide)

/-- The fibre function `w² + b`: its critical locus is the zero section, along which `f = b`. -/
def fB : T → ℝ := fun x ↦ x.2 ^ 2 + x.proj

lemma mem_cs_B (x : T) : x ∈ fiberwiseCriticalSet fB ↔ x.2 = 0 := by
  show fderiv ℝ (fun w : ℝ ↦ w ^ 2 + x.proj) x.2 = 0 ↔ _
  rw [fderiv_eq_zero_iff fun y ↦ (hasDerivAt_sq y).add_const x.proj]
  constructor <;> intro h <;> linarith

/-- Non-example: `f = w² + b` is not constant on its critical locus. -/
theorem not_graphCounting_B : ¬ GraphCountingAssumption 𝓘(ℝ) fB ξSq hB ηB := by
  intro h
  have hS : range (fun b : ℝ ↦ (⟨b, 0⟩ : T)) ⊆
      connectedComponentIn (fiberwiseCriticalSet fB) (⟨0, 0⟩ : T) :=
    (isPreconnected_range (continuous_mk'.comp
      (continuous_id.prodMk continuous_const))).subset_connectedComponentIn
      ⟨0, rfl⟩ (range_subset_iff.2 fun b ↦ (mem_cs_B _).2 rfl)
  have := h.constValue _ ⟨⟨0, 0⟩, (mem_cs_B _).2 rfl, rfl⟩ _ (hS ⟨0, rfl⟩) _ (hS ⟨1, rfl⟩)
  norm_num [fB] at this

/-- Degenerate case: for `f = w` and `h = b`, which have no critical points, nothing is asked. -/
theorem graphCounting_lin : GraphCountingAssumption 𝓘(ℝ) fLin ξ1 hB ηB := by
  refine ⟨fun p ⟨x, hx, _⟩ ↦ absurd hx (not_mem_cs_lin x), fun α _ h0 ↦ ?_⟩
  have h1 : fderiv ℝ (fun b : ℝ ↦ b) (α.toFun α.lo) = 0 := by
    rw [← mfderiv_eq_fderiv]
    exact h0
  rw [fderiv_eq_zero_iff (g' := fun _ ↦ 1) fun y ↦ hasDerivAt_id' y] at h1
  exact (one_ne_zero h1).elim

/-- The base function `h = b³/3 - b` (a maximum at `-1`, a minimum at `1`). -/
def h3 : ℝ → ℝ := fun b ↦ b ^ 3 / 3 - b
/-- The base field `η = b² - 1`, the gradient of `h3`. -/
def η3 : (b : ℝ) → TangentSpace 𝓘(ℝ) b := fun b ↦ (b ^ 2 - 1 : ℝ)

lemma hasDerivAt_h3 (b : ℝ) : HasDerivAt h3 (b ^ 2 - 1) b :=
  (((hasDerivAt_pow 3 b).div_const 3).sub (hasDerivAt_id' b)).congr_deriv (by push_cast; ring)

/-- The segment `T ↦ (T, g T)` on `[-1, 1]`, on the graph of `g`. -/
def σG (g : ℝ → ℝ) : PathSegment T := ⟨-1, 1, fun t ↦ ⟨t, g t⟩⟩

lemma isHorizontal_σG (hg : Continuous g) {p : Set T} (hp : IsCriticalLocus f p)
    (h : ∀ t, (⟨t, g t⟩ : T) ∈ p) : (σG g).IsHorizontal f :=
  ⟨⟨show (-1 : ℝ) ≤ 1 by norm_num, (continuous_mk'.comp (continuous_id.prodMk hg)).continuousOn,
    fun _ _ _ _ h ↦ congrArg (fun x : T ↦ x.proj) h⟩, p, hp, fun t _ ↦ h t⟩

lemma isBaseFlowLine_id : PathSegment.IsBaseFlowLine 𝓘(ℝ) η3 ⟨-1, 1, fun t ↦ t⟩ := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  refine ⟨h1, ⟨h1.le, continuous_id.continuousOn, Function.injective_id.injOn⟩,
    isRegular_of_hasDerivAt contDiff_id (fun t _ ↦ hasDerivAt_id t) fun _ _ _ ↦ one_ne_zero,
    fun t ht ↦ ?_⟩
  have ht : 0 < 1 - t ^ 2 := by
    obtain ⟨h1, h2⟩ := ht
    change -1 < t at h1
    change t < 1 at h2
    nlinarith
  have hD : HasDerivAt (fun t : ℝ ↦ t) (-((1 / (1 - t ^ 2)) * (t ^ 2 - 1))) t := by
    rw [show -((1 / (1 - t ^ 2)) * (t ^ 2 - 1)) = (1 : ℝ) by field_simp; ring]
    exact hasDerivAt_id t
  exact ⟨1 / (1 - t ^ 2), by positivity, hasMFDerivAt_iff_hasFDerivAt.2 hD⟩

/-- The Z-path from `(-1, g (-1))` to `(1, g 1)` along a graph in a critical locus, written with
points as its first and last segments. -/
def γG (hσ : (σG g).IsHorizontal f) : ZPath 𝓘(ℝ) f ξ h3 η3 ⟨-1, g (-1)⟩ ⟨1, g 1⟩ where
  n := 3
  seg := ![σK ⟨-1, g (-1)⟩, σG g, σK ⟨1, g 1⟩]
  vertical := ![true, false, true]
  pos := three_pos
  descending := fun i ↦ by
    fin_cases i
    · exact le_refl (f ⟨-1, g (-1)⟩)
    · show (1 : ℝ) ^ 3 / 3 - 1 ≤ (-1) ^ 3 / 3 - (-1)
      norm_num
    · exact le_refl (f ⟨1, g 1⟩)
  start := by intro i hi; fin_cases i <;> simp_all [σK]
  finish := by intro i hi; fin_cases i <;> simp_all [σK]
  chain := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σK, σG]
  alternate := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  flowLine := fun i hv ↦ by
    fin_cases i
    · exact ⟨isFlowLine_σK _ _, fun h ↦ absurd rfl h⟩
    · exact absurd hv (by decide)
    · exact ⟨isFlowLine_σK _ _, fun _ h ↦ absurd rfl h⟩
  horizontal := fun i hv ↦ by
    fin_cases i
    · exact absurd hv (by decide)
    · exact ⟨hσ, by norm_num [σG], isBaseFlowLine_id⟩
    · exact absurd hv (by decide)
  single := fun _ h ↦ absurd h (by norm_num)

/-- If all Z-paths from `(-1, g (-1))` to `(1, g 1)` run on the graph of `g`, which lies in a
critical locus, then their number over `α` is `1`. -/
lemma count_graph {α : PathSegment ℝ} (d : IISignData f ξ α)
    (hI : Icc (-1) 1 ⊆ α.toFun '' Icc α.lo α.hi)
    (hcrit : ∀ b, ⟨b, g b⟩ ∈ fiberwiseCriticalSet f) (hσ : (σG g).IsHorizontal f)
    (hall : ∀ γ : ZPath 𝓘(ℝ) f ξ h3 η3 ⟨-1, g (-1)⟩ ⟨1, g 1⟩, ∀ i,
      ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
        ((γ.seg i).toFun t).2 = g ((γ.seg i).toFun t).proj) :
    ZPath.count 𝓘(ℝ) f ξ h3 η3 α d ⟨-1, g (-1)⟩ ⟨1, g 1⟩ = 1 := by
  refine count_eq_one_of_graph d hcrit hall (γG hσ) rfl rfl fun i t ht ↦ hI ?_
  fin_cases i
  · show (-1 : ℝ) ∈ Icc (-1) 1
    norm_num
  · exact ht
  · show (1 : ℝ) ∈ Icc (-1) 1
    norm_num

/-- Descending manifolds of critical loci of `w²` lie in the zero section. -/
lemma mem_D_sq {p : Set T} (hp : IsCriticalLocus fSq p) {z : T}
    (hz : z ∈ descendingManifold ξSq p) : z.2 = 0 :=
  mem_D_sq_of (fun y hy ↦ by
    obtain ⟨w, -, rfl⟩ := hp
    exact (mem_cs_sq _).1 (connectedComponentIn_subset _ _ hy)) hz

/-- A flow line of `-η3` between critical points of `h3` whose indices differ by one runs from `-1`
to `1`. -/
lemma ends_of_isBaseFlowLine {α : PathSegment ℝ} (hα : α.IsBaseFlowLine 𝓘(ℝ) η3)
    (h0 : mfderiv 𝓘(ℝ) 𝓘(ℝ) h3 (α.toFun α.lo) = 0) (h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ) h3 (α.toFun α.hi) = 0)
    (hidx : morseIndex 𝓘(ℝ) h3 (α.toFun α.lo) = morseIndex 𝓘(ℝ) h3 (α.toFun α.hi) + 1) :
    α.toFun α.lo = -1 ∧ α.toFun α.hi = 1 ∧ Icc (-1) 1 ⊆ α.toFun '' Icc α.lo α.hi := by
  obtain ⟨hlt, hemb, -, hα⟩ := hα
  have hcrit : ∀ b, mfderiv 𝓘(ℝ) 𝓘(ℝ) h3 b = 0 → b = 1 ∨ b = -1 := fun b hb ↦ by
    have hb' : fderiv ℝ h3 b = 0 := by rw [← mfderiv_eq_fderiv]; exact hb
    rw [fderiv_eq_zero_iff hasDerivAt_h3] at hb'
    have : (b - 1) * (b + 1) = 0 := by linear_combination hb'
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hder : ∀ t ∈ Ioo α.lo α.hi, ∃ C : ℝ, 0 < C ∧
      HasDerivAt α.toFun (-(C * (α.toFun t ^ 2 - 1))) t := fun t ht ↦ by
    obtain ⟨C, hC, hD⟩ := hα t ht
    exact ⟨C, hC, hasMFDerivAt_iff_hasFDerivAt.1 hD⟩
  have hmono : h3 (α.toFun α.hi) ≤ h3 (α.toFun α.lo) :=
    le_of_hasDerivAt_neg hasDerivAt_h3 hlt.le hemb.2.1 hder
  rcases hcrit _ h0 with hl | hl <;> rcases hcrit _ h1 with hr | hr
  · rw [hl, hr] at hidx; omega
  · rw [hl, hr] at hmono; norm_num [h3] at hmono
  · refine ⟨hl, hr, ?_⟩
    rw [← hl, ← hr]
    exact intermediate_value_Icc hlt.le hemb.2.1
  · rw [hl, hr] at hidx; omega

/-- The `1`-form `v ↦ ℓ (v 0)` of a linear form `ℓ`. -/
def form1 {V : Type*} [AddCommGroup V] [Module ℝ V] (ℓ : V →ₗ[ℝ] ℝ) : V [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ V ℝ 0 ℓ

lemma form1_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (ℓ : V →ₗ[ℝ] ℝ) (v : Fin 1 → V) :
    form1 ℓ v = ℓ (v 0) := rfl

lemma isCompl_span_ker {V : Type*} [AddCommGroup V] [Module ℝ V] (ℓ : V →ₗ[ℝ] ℝ) (e : V)
    (he : ℓ e ≠ 0) : IsCompl (Submodule.span ℝ {e}) (LinearMap.ker ℓ) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hk
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at hk
    rw [(mul_eq_zero.1 hk).resolve_right he, zero_smul]
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    refine ⟨(ℓ v / ℓ e) • e, v - (ℓ v / ℓ e) • e, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_,
      add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he, sub_self]

lemma deriv_eq_zero_of_mem_tangentCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s U : Set V} {z : V} (hU : U ∈ 𝓝 z) (hz : z ∈ s) {g : V → ℝ} {g' : V →L[ℝ] ℝ}
    (hg : HasFDerivAt g g' z) (hs : ∀ w ∈ s ∩ U, g w = 0) {v : V}
    (hv : v ∈ tangentConeAt ℝ s z) : g' v = 0 := by
  rw [← tangentConeAt_inter_nhds hU] at hv
  have h1 := hg.hasFDerivWithinAt.mapsTo_tangent_cone hv
  have h2 : g '' (s ∩ U) ⊆ {0} := by
    rintro _ ⟨w, hw, rfl⟩
    exact hs w hw
  have h3 := tangentConeAt_mono h2 h1
  rw [hs z ⟨hz, mem_of_mem_nhds hU⟩] at h3
  have h4 : ¬ AccPt (0 : ℝ) (𝓟 ({0} : Set ℝ)) := by
    rw [accPt_iff_nhds]
    push Not
    exact ⟨univ, univ_mem, fun y hy ↦ hy.2⟩
  exact tangentConeAt_subset_zero h4 h3

lemma mem_tangentCone_of_forall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {z d : V} (h : ∀ θ ∈ Icc (0 : ℝ) 1, z + θ • d ∈ s) :
    d ∈ tangentConeAt ℝ s z := by
  have := mem_tangentConeAt_of_segment_subset (x := z) (y := z + d) (s := s) (by
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    simpa using h θ hθ)
  simpa using this

lemma span_tangentCone_eq_ker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {z : V} (ℓ : V →ₗ[ℝ] ℝ) (hup : ∀ v ∈ tangentConeAt ℝ s z, ℓ v = 0) (d₁ d₂ : V)
    (h₁ : d₁ ∈ tangentConeAt ℝ s z) (h₂ : d₂ ∈ tangentConeAt ℝ s z)
    (hspan : ∀ v, ℓ v = 0 → ∃ a b : ℝ, v = a • d₁ + b • d₂) :
    Submodule.span ℝ (tangentConeAt ℝ s z) = LinearMap.ker ℓ := by
  refine le_antisymm (Submodule.span_le.2 hup) fun v hv ↦ ?_
  obtain ⟨a, b, rfl⟩ := hspan v hv
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h₁))
    (Submodule.smul_mem _ _ (Submodule.subset_span h₂))

lemma hasDerivAt_sigmoid_add (s t : ℝ) : HasDerivAt (fun t ↦ Real.sigmoid (t + s))
    (Real.sigmoid (t + s) * (1 - Real.sigmoid (t + s))) t := by
  refine ((Real.hasDerivAt_sigmoid (t + s)).comp t ((hasDerivAt_id t).add_const s)).congr_deriv ?_
  ring

lemma cubic_antitone {γ : ℝ → ℝ} (h : ∀ t, HasDerivAt γ (γ t - γ t ^ 2) t) :
    Antitone fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2 :=
  antitone_of_hasDerivAt_nonpos (f' := fun t ↦ -(γ t ^ 2 - γ t) ^ 2)
    (fun t ↦ ((((hasDerivAt_pow 3 (γ t)).div_const 3).sub
      ((hasDerivAt_pow 2 (γ t)).div_const 2)).comp t (h t)).congr_deriv (by push_cast; ring))
    fun t ↦ by
      show -(γ t ^ 2 - γ t) ^ 2 ≤ 0
      nlinarith [sq_nonneg (γ t ^ 2 - γ t)]

/-- The rank-two trivial bundle over `ℝ`. -/
abbrev T2 := TotalSpace (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ))

lemma fiberPoint_T2 (b : ℝ) (w : Fin 2 → ℝ) :
    fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) b w = (⟨b, w⟩ : T2) := rfl

lemma continuous_mk2 : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦ (⟨p.1, p.2⟩ : T2) :=
  (Bundle.Trivial.homeomorphProd ℝ (Fin 2 → ℝ)).symm.continuous

lemma continuous_snd2 : Continuous fun x : T2 ↦ x.2 :=
  continuous_snd.comp (Bundle.Trivial.homeomorphProd ℝ (Fin 2 → ℝ)).continuous

lemma continuous_proj2 : Continuous fun x : T2 ↦ x.proj :=
  continuous_fst.comp (Bundle.Trivial.homeomorphProd ℝ (Fin 2 → ℝ)).continuous

/-- The family of planar fields `ξ_b(x, y) = (x² - x, (1 - 2x) y - b)`. -/
def ξHS : T2 → Fin 2 → ℝ := fun z ↦ ![z.2 0 ^ 2 - z.2 0, (1 - 2 * z.2 0) * z.2 1 - z.proj]

/-- The critical locus of the saddles `p_b = (0, b)`. -/
def pHS : Set T2 := {z | z.2 = ![0, z.proj]}

/-- The critical locus of the saddles `q_b = (1, -b)`. -/
def qHS : Set T2 := {z | z.2 = ![1, -z.proj]}

lemma tendsto_mk2 {l : Filter ℝ} {b : ℝ} {γ : ℝ → Fin 2 → ℝ} {c : Fin 2 → ℝ}
    (h0 : Tendsto (fun t ↦ γ t 0) l (𝓝 (c 0))) (h1 : Tendsto (fun t ↦ γ t 1) l (𝓝 (c 1))) :
    Tendsto (fun t ↦ fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) b (γ t)) l
      (𝓝 (⟨b, c⟩ : T2)) :=
  continuous_mk2.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨h0, h1⟩)))

lemma mem_D_HS (b s : ℝ) : (⟨b, ![Real.sigmoid s, b / (1 - Real.sigmoid s)]⟩ : T2) ∈
    descendingManifold ξHS pHS := by
  refine ⟨fun t ↦ ![Real.sigmoid (t + s), b / (1 - Real.sigmoid (t + s))], fun t ↦ ?_,
    by simp [trivializationCoord], ⟨b, ![0, b / (1 - 0)]⟩, by simp [pHS], ?_⟩
  · have h1 := hasDerivAt_sigmoid_add s t
    have hσ : 1 - Real.sigmoid (t + s) ≠ 0 := (sub_pos.2 (Real.sigmoid_lt_one _)).ne'
    refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h1.congr_deriv ?_,
      ((hasDerivAt_const t b).div (h1.const_sub 1) hσ).congr_deriv ?_⟩)
    · simp [fiberPoint_T2, ξHS]
      ring
    · simp [fiberPoint_T2, ξHS]
      field_simp
      ring
  · have h := Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id)
    exact tendsto_mk2 h (tendsto_const_nhds.div (tendsto_const_nhds.sub h) (by norm_num))

lemma mem_A_HS (b s : ℝ) : (⟨b, ![Real.sigmoid s, -b / Real.sigmoid s]⟩ : T2) ∈
    ascendingManifold ξHS qHS := by
  refine ⟨fun t ↦ ![Real.sigmoid (t + s), -b / Real.sigmoid (t + s)], fun t ↦ ?_,
    by simp [trivializationCoord], ⟨b, ![1, -b / 1]⟩, by simp [qHS], ?_⟩
  · have h1 := hasDerivAt_sigmoid_add s t
    have hσ : Real.sigmoid (t + s) ≠ 0 := (Real.sigmoid_pos _).ne'
    refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h1.congr_deriv ?_,
      ((hasDerivAt_const t (-b)).div h1 hσ).congr_deriv ?_⟩)
    · simp [fiberPoint_T2, ξHS]
      ring
    · simp [fiberPoint_T2, ξHS]
      field_simp
      ring
  · have h := Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id)
    exact tendsto_mk2 h (tendsto_const_nhds.div h one_ne_zero)

lemma mem_D_HS' (b : ℝ) (v : Fin 2 → ℝ) (hx : v 0 ∈ Ioo 0 1) (hy : v 1 * (1 - v 0) = b) :
    (⟨b, v⟩ : T2) ∈ descendingManifold ξHS pHS := by
  obtain ⟨s, hs⟩ : v 0 ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hx
  have h1 : 1 - v 0 ≠ 0 := (sub_pos.2 hx.2).ne'
  have hv : v = ![Real.sigmoid s, b / (1 - Real.sigmoid s)] := by
    ext i
    fin_cases i
    · simp [hs]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
      rw [eq_div_iff h1, hy]
  rw [hv]
  exact mem_D_HS b s

lemma mem_A_HS' (b : ℝ) (v : Fin 2 → ℝ) (hx : v 0 ∈ Ioo 0 1) (hy : v 1 * v 0 = -b) :
    (⟨b, v⟩ : T2) ∈ ascendingManifold ξHS qHS := by
  obtain ⟨s, hs⟩ : v 0 ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hx
  have h1 : v 0 ≠ 0 := hx.1.ne'
  have hv : v = ![Real.sigmoid s, -b / Real.sigmoid s] := by
    ext i
    fin_cases i
    · simp [hs]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
      rw [eq_div_iff h1, hy]
  rw [hv]
  exact mem_A_HS b s

lemma traj_HS {b : ℝ} {γ : ℝ → Fin 2 → ℝ} (hγ : IsVerticalTrajectory ξHS b γ) (t : ℝ) :
    HasDerivAt (fun t ↦ γ t 0) (γ t 0 - γ t 0 ^ 2) t ∧
      HasDerivAt (fun t ↦ γ t 1) ((2 * γ t 0 - 1) * γ t 1 + b) t := by
  have h := hasDerivAt_pi.1 (hγ t)
  refine ⟨(h 0).congr_deriv ?_, (h 1).congr_deriv ?_⟩
  · simp [fiberPoint_T2, ξHS]
  · simp [fiberPoint_T2, ξHS]
    ring

/-- Over the strip `2/5 < x < 3/5`, a point of `D_p` lies on `y (1 - x) = b`: along a trajectory
from `p_b`, `Q = y (1 - x) - b` solves `Q' = -(1 - x) Q` with `x ≤ 3/4` in the past, so
`Q² e^{t/2}` is antitone there and tends to `0` at `-∞`. -/
lemma D_HS_eq {b : ℝ} {v : Fin 2 → ℝ} (hx : v 0 ∈ Ioo (2 / 5 : ℝ) (3 / 5))
    (hz : (⟨b, v⟩ : T2) ∈ descendingManifold ξHS pHS) : v 1 * (1 - v 0) - b = 0 := by
  obtain ⟨γ, hγ, h0, y₀, hy₀, hlim⟩ := hz
  have h00 : γ 0 0 = v 0 := by rw [h0]; rfl
  have h01 : γ 0 1 = v 1 := by rw [h0]; rfl
  have hd := traj_HS hγ
  have hb : b = y₀.proj := tendsto_nhds_unique tendsto_const_nhds
    ((continuous_proj2.tendsto _).comp hlim)
  have hl : Tendsto γ atBot (𝓝 ![0, b]) := by
    have h := (continuous_snd2.tendsto y₀).comp hlim
    have e : y₀.2 = ![0, b] := by rw [hb]; exact hy₀
    rw [e] at h
    exact h
  have hl0 : Tendsto (fun t ↦ γ t 0) atBot (𝓝 0) := by simpa using tendsto_pi_nhds.1 hl 0
  have hl1 : Tendsto (fun t ↦ γ t 1) atBot (𝓝 b) := by simpa using tendsto_pi_nhds.1 hl 1
  have hc0 : Continuous fun t ↦ γ t 0 :=
    continuous_iff_continuousAt.2 fun t ↦ (hd t).1.continuousAt
  have hanti := cubic_antitone fun t ↦ (hd t).1
  have hle : ∀ t ≤ 0, γ t 0 ≤ 3 / 4 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' ht hc0.continuousOn
      (show (3 / 4 : ℝ) ∈ Icc (γ 0 0) (γ t 0) from ⟨by rw [h00]; linarith [hx.2], hlt.le⟩)
    have := hanti hs.2
    simp only [hs1, h00] at this
    nlinarith [hx.1, hx.2]
  have hQ : ∀ t, HasDerivAt (fun t ↦ γ t 1 * (1 - γ t 0) - b)
      (-(1 - γ t 0) * (γ t 1 * (1 - γ t 0) - b)) t := fun t ↦ by
    refine (((hd t).2.mul ((hd t).1.const_sub 1)).sub_const b).congr_deriv ?_
    ring
  have hG : ∀ t, HasDerivAt (fun t ↦ (γ t 1 * (1 - γ t 0) - b) ^ 2 * Real.exp (t / 2))
      (Real.exp (t / 2) * (γ t 1 * (1 - γ t 0) - b) ^ 2 * (2 * γ t 0 - 3 / 2)) t := fun t ↦ by
    refine (((hQ t).pow 2).mul ((hasDerivAt_id t).div_const 2).exp).congr_deriv ?_
    simp only [id, Pi.pow_apply]
    push_cast
    ring
  have hGa : AntitoneOn (fun t ↦ (γ t 1 * (1 - γ t 0) - b) ^ 2 * Real.exp (t / 2)) (Iic 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (fun t _ ↦ (hG t).continuousAt.continuousWithinAt) (fun t _ ↦ (hG t).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Iic] at ht
        have h1 := hle t (le_of_lt ht)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hGl : Tendsto (fun t ↦ (γ t 1 * (1 - γ t 0) - b) ^ 2 * Real.exp (t / 2)) atBot (𝓝 0) := by
    have := (((hl1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hl0)).sub_const b).pow 2).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2)))
    simpa using this
  have key := ge_of_tendsto hGl ((eventually_le_atBot 0).mono fun t ht ↦
    hGa (mem_Iic.2 ht) (mem_Iic.2 le_rfl) ht)
  simp only [zero_div, Real.exp_zero, mul_one, h00, h01] at key
  nlinarith [sq_nonneg (v 1 * (1 - v 0) - b)]

/-- Over the strip `2/5 < x < 3/5`, a point of `A_q` lies on `x y = -b`: along a trajectory to
`q_b`, `P = x y + b` solves `P' = x P` with `x ≥ 1/4` in the future, so `P² e^{-t/2}` is monotone
there and tends to `0` at `+∞`. -/
lemma A_HS_eq {b : ℝ} {v : Fin 2 → ℝ} (hx : v 0 ∈ Ioo (2 / 5 : ℝ) (3 / 5))
    (hz : (⟨b, v⟩ : T2) ∈ ascendingManifold ξHS qHS) : v 1 * v 0 + b = 0 := by
  obtain ⟨γ, hγ, h0, y₀, hy₀, hlim⟩ := hz
  have h00 : γ 0 0 = v 0 := by rw [h0]; rfl
  have h01 : γ 0 1 = v 1 := by rw [h0]; rfl
  have hd := traj_HS hγ
  have hb : b = y₀.proj := tendsto_nhds_unique tendsto_const_nhds
    ((continuous_proj2.tendsto _).comp hlim)
  have hl : Tendsto γ atTop (𝓝 ![1, -b]) := by
    have h := (continuous_snd2.tendsto y₀).comp hlim
    have e : y₀.2 = ![1, -b] := by rw [hb]; exact hy₀
    rw [e] at h
    exact h
  have hl0 : Tendsto (fun t ↦ γ t 0) atTop (𝓝 1) := by simpa using tendsto_pi_nhds.1 hl 0
  have hl1 : Tendsto (fun t ↦ γ t 1) atTop (𝓝 (-b)) := by simpa using tendsto_pi_nhds.1 hl 1
  have hc0 : Continuous fun t ↦ γ t 0 :=
    continuous_iff_continuousAt.2 fun t ↦ (hd t).1.continuousAt
  have hanti := cubic_antitone fun t ↦ (hd t).1
  have hge : ∀ t, 0 ≤ t → 1 / 4 ≤ γ t 0 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' ht hc0.continuousOn
      (show (1 / 4 : ℝ) ∈ Icc (γ t 0) (γ 0 0) from ⟨hlt.le, by rw [h00]; linarith [hx.1]⟩)
    have := hanti hs.1
    simp only [hs1, h00] at this
    nlinarith [hx.1, hx.2]
  have hP : ∀ t, HasDerivAt (fun t ↦ γ t 1 * γ t 0 + b) (γ t 0 * (γ t 1 * γ t 0 + b)) t :=
    fun t ↦ by
      refine (((hd t).2.mul (hd t).1).add_const b).congr_deriv ?_
      ring
  have hH : ∀ t, HasDerivAt (fun t ↦ (γ t 1 * γ t 0 + b) ^ 2 * Real.exp (-(t / 2)))
      (Real.exp (-(t / 2)) * (γ t 1 * γ t 0 + b) ^ 2 * (2 * γ t 0 - 1 / 2)) t := fun t ↦ by
    refine (((hP t).pow 2).mul ((hasDerivAt_id t).div_const 2).neg.exp).congr_deriv ?_
    simp only [id, Pi.pow_apply, Pi.neg_apply]
    push_cast
    ring
  have hHm : MonotoneOn (fun t ↦ (γ t 1 * γ t 0 + b) ^ 2 * Real.exp (-(t / 2))) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hH t).continuousAt.continuousWithinAt) (fun t _ ↦ (hH t).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        have h1 := hge t (le_of_lt ht)
        exact mul_nonneg (by positivity) (by linarith)
  have hHl : Tendsto (fun t ↦ (γ t 1 * γ t 0 + b) ^ 2 * Real.exp (-(t / 2))) atTop (𝓝 0) := by
    have := (((hl1.mul hl0).add_const b).pow 2).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    simpa using this
  have key := ge_of_tendsto hHl ((eventually_ge_atTop 0).mono fun t ht ↦
    hHm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht)
  simp only [zero_div, neg_zero, Real.exp_zero, mul_one, h00, h01] at key
  nlinarith [sq_nonneg (v 1 * v 0 + b)]

/-- The coordinates `(t, x, y)` of `α*E` for `α = id`. -/
abbrev V3 := ℝ × (Fin 2 → ℝ)

/-- The base flow-line `α = id` on `[-1, 1]`. -/
def αHS : PathSegment ℝ := ⟨-1, 1, fun t ↦ t⟩

/-- The point `(t₀, w₀) = (0, 1/2, 0)` of the i/i-intersection. -/
def zHS : V3 := (0, ![1 / 2, 0])

/-- `D_p` in the coordinates of `α*E`. -/
def SD : Set V3 := pullbackChart (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) (fun t : ℝ ↦ t) 0 ⁻¹'
  descendingManifold ξHS pHS

/-- `A_q` in the coordinates of `α*E`. -/
def SA : Set V3 := pullbackChart (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) (fun t : ℝ ↦ t) 0 ⁻¹'
  ascendingManifold ξHS qHS

lemma mem_SD (w : V3) (hx : w.2 0 ∈ Ioo 0 1) (hy : w.2 1 * (1 - w.2 0) = w.1) : w ∈ SD :=
  mem_D_HS' w.1 w.2 hx hy

lemma mem_SA (w : V3) (hx : w.2 0 ∈ Ioo 0 1) (hy : w.2 1 * w.2 0 = -w.1) : w ∈ SA :=
  mem_A_HS' w.1 w.2 hx hy

/-- The linear form `(t, x, y) ↦ y - 2t`, whose kernel is `T_z D_p`. -/
def ℓD : V3 →ₗ[ℝ] ℝ where
  toFun v := v.2 1 - 2 * v.1
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' c v := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- The linear form `(t, x, y) ↦ y + 2t`, whose kernel is `T_z A_q`. -/
def ℓA : V3 →ₗ[ℝ] ℝ where
  toFun v := v.2 1 + 2 * v.1
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' c v := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- The coordinate `x` of `α*E`. -/
def Lx : V3 →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ _)
/-- The coordinate `y` of `α*E`. -/
def Ly : V3 →L[ℝ] ℝ := (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ _)
/-- The coordinate `t` of `α*E`. -/
def Lt : V3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _

lemma strip_mem_nhds : {w : V3 | w.2 0 ∈ Ioo (2 / 5 : ℝ) (3 / 5)} ∈ 𝓝 zHS :=
  (isOpen_Ioo.preimage Lx.continuous).mem_nhds (by norm_num [zHS, Lx])

lemma span_SD : Submodule.span ℝ (tangentConeAt ℝ SD zHS) = LinearMap.ker ℓD := by
  refine span_tangentCone_eq_ker ℓD (fun v hv ↦ ?_) (0, ![1 / 4, 0]) (1, ![0, 2]) ?_ ?_ ?_
  · have hg := (Ly.hasFDerivAt.mul (Lx.hasFDerivAt.const_sub 1)).sub (Lt.hasFDerivAt (x := zHS))
    have h := deriv_eq_zero_of_mem_tangentCone strip_mem_nhds
      (mem_SD zHS (by norm_num [zHS]) (by norm_num [zHS])) hg
      (fun w hw ↦ D_HS_eq (b := w.1) (v := w.2) hw.2 hw.1) hv
    simp [Lx, Ly, Lt, zHS] at h
    simp only [ℓD, LinearMap.coe_mk, AddHom.coe_mk]
    linarith
  · refine mem_tangentCone_of_forall fun θ hθ ↦ mem_SD _ ?_ ?_
    · simp only [zHS]
      norm_num
      constructor <;> linarith [hθ.1, hθ.2]
    · simp [zHS]
  · refine mem_tangentCone_of_forall fun θ hθ ↦ mem_SD _ ?_ ?_ <;> norm_num [zHS]
    ring
  · intro v hv
    simp only [ℓD, LinearMap.coe_mk, AddHom.coe_mk] at hv
    refine ⟨4 * v.2 0, v.1, Prod.ext (by simp) (funext fun i ↦ ?_)⟩
    fin_cases i
    · simp
      ring
    · simp
      linarith

lemma span_SA : Submodule.span ℝ (tangentConeAt ℝ SA zHS) = LinearMap.ker ℓA := by
  refine span_tangentCone_eq_ker ℓA (fun v hv ↦ ?_) (0, ![1 / 4, 0]) (1, ![0, -2]) ?_ ?_ ?_
  · have hg := (Ly.hasFDerivAt.mul Lx.hasFDerivAt).add (Lt.hasFDerivAt (x := zHS))
    have h := deriv_eq_zero_of_mem_tangentCone strip_mem_nhds
      (mem_SA zHS (by norm_num [zHS]) (by norm_num [zHS])) hg
      (fun w hw ↦ A_HS_eq (b := w.1) (v := w.2) hw.2 hw.1) hv
    simp [Lx, Ly, Lt, zHS] at h
    simp only [ℓA, LinearMap.coe_mk, AddHom.coe_mk]
    linarith
  · refine mem_tangentCone_of_forall fun θ hθ ↦ mem_SA _ ?_ ?_
    · simp only [zHS]
      norm_num
      constructor <;> linarith [hθ.1, hθ.2]
    · simp [zHS]
  · refine mem_tangentCone_of_forall fun θ hθ ↦ mem_SA _ ?_ ?_ <;> norm_num [zHS]
    ring
  · intro v hv
    simp only [ℓA, LinearMap.coe_mk, AddHom.coe_mk] at hv
    refine ⟨4 * v.2 0, v.1, Prod.ext (by simp) (funext fun i ↦ ?_)⟩
    fin_cases i
    · simp
      ring
    · simp
      linarith

/-- The part `[-1, 1] × ℝ²` of `α*E` over the segment is a neighbourhood of `z`. -/
lemma Icc_prod_mem_nhds_zHS : Icc αHS.lo αHS.hi ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝 zHS :=
  prod_mem_nhds (Icc_mem_nhds (by norm_num [αHS, zHS]) (by norm_num [αHS, zHS])) univ_mem

lemma span_SD' : Submodule.span ℝ (tangentConeAt ℝ (SD ∩ Icc αHS.lo αHS.hi ×ˢ univ) zHS) =
    LinearMap.ker ℓD := by
  rw [tangentConeAt_inter_nhds Icc_prod_mem_nhds_zHS, span_SD]

lemma span_SA' : Submodule.span ℝ (tangentConeAt ℝ (SA ∩ Icc αHS.lo αHS.hi ×ˢ univ) zHS) =
    LinearMap.ker ℓA := by
  rw [tangentConeAt_inter_nhds Icc_prod_mem_nhds_zHS, span_SA]

lemma linearIndependent_three {V : Type*} [AddCommGroup V] [Module ℝ V] (u₁ u₂ u₃ : V)
    (h : ∀ a b c : ℝ, a • u₁ + b • u₂ + c • u₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinearIndependent ℝ (Fin.append (Fin.append (fun _ : Fin 1 ↦ u₁) fun _ : Fin 1 ↦ u₂)
      fun _ : Fin 1 ↦ u₃) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.univ_unique,
    Finset.sum_singleton] at hg
  obtain ⟨h1, h2, h3⟩ := h _ _ _ hg
  intro i
  refine Fin.addCases (fun j ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j) (fun k ↦ ?_) i <;>
    rw [Subsingleton.elim k default] <;> assumption

/-- Inhabitant: adapted frames at `z = (0, 1/2, 0)` of the handle slide for the coorientations
`[s (dy - 2 dt)]` of `D_p` and `[dy + 2 dt]` of `A_q` (`s ≠ 0`): `o*(D_p) = s (-∂_t + 2 ∂_y)`,
tangent to `A_q`, and `o*(A_q) = ∂_t + 2 ∂_y`, tangent to `D_p`, completed by `-ξ_z = ∂_x / 4`. -/
def iiCoorientationHS (s : ℝ) (hs : s ≠ 0) :
    IICoorientation ξHS αHS 0 ![1 / 2, 0] pHS qHS (form1 (s • ℓD)) (form1 ℓA) where
  normalD := fun _ ↦ (-s, ![0, 2 * s])
  normalA := fun _ ↦ (1, ![0, 2])
  mem := ⟨mem_SD zHS (by norm_num [zHS]) (by norm_num [zHS]),
    mem_SA zHS (by norm_num [zHS]) (by norm_num [zHS])⟩
  complD := by
    rw [range_const]
    erw [span_SD']
    refine isCompl_span_ker ℓD _ ?_
    simp only [ℓD, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
    intro h
    exact hs (by linarith)
  complA := by
    rw [range_const]
    erw [span_SA']
    refine isCompl_span_ker ℓA _ ?_
    simp only [ℓA, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
  adaptedD := fun _ ↦ by
    erw [span_SA']
    show ℓA _ = 0
    simp only [ℓA, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
  adaptedA := fun _ ↦ by
    erw [span_SD']
    show ℓD _ = 0
    simp only [ℓD, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
  posD := by
    rw [form1_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, ℓD, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
    nlinarith [mul_self_pos.2 hs]
  posA := by
    rw [form1_apply]
    simp only [ℓA, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
  finrank_eq := by simp
  linearIndependent := by
    refine linearIndependent_three _ _ _ fun a b c h ↦ ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrFun (congrArg Prod.snd h) 0
    have h3 := congrFun (congrArg Prod.snd h) 1
    simp [ξHS, pullbackChart, αHS] at h1 h2 h3
    norm_num at h1 h2 h3
    have ha : a = 0 := by
      have : a * s = 0 := by nlinarith
      exact (mul_eq_zero.1 this).resolve_right hs
    subst ha
    exact ⟨rfl, by linarith, by linarith⟩

/-- Inhabitant: adapted coorientation frames at the i/i-point `z = (0, 1/2, 0)` of the handle slide
`ξHS` over `αHS`, for the coorientations `[dy - 2 dt]` of `D_p` and `[dy + 2 dt]` of `A_q`. -/
theorem nonempty_iiCoorientationHS :
    Nonempty (IICoorientation ξHS αHS 0 ![1 / 2, 0] pHS qHS (form1 ℓD) (form1 ℓA)) :=
  ⟨one_smul ℝ ℓD ▸ iiCoorientationHS 1 one_ne_zero⟩

/-- The rank-three trivial bundle over `ℝ`. -/
abbrev T3 := TotalSpace (Fin 3 → ℝ) (Bundle.Trivial ℝ (Fin 3 → ℝ))

lemma fiberPoint_T3 (b : ℝ) (w : Fin 3 → ℝ) :
    fiberPoint (E := Bundle.Trivial ℝ (Fin 3 → ℝ)) b w = (⟨b, w⟩ : T3) := rfl

lemma continuous_mk3 : Continuous fun p : ℝ × (Fin 3 → ℝ) ↦ (⟨p.1, p.2⟩ : T3) :=
  (Bundle.Trivial.homeomorphProd ℝ (Fin 3 → ℝ)).symm.continuous

lemma continuous_snd3 : Continuous fun x : T3 ↦ x.2 :=
  continuous_snd.comp (Bundle.Trivial.homeomorphProd ℝ (Fin 3 → ℝ)).continuous

/-- The gradient `ξ = (x² - x, -y, w)` of `x³/3 - x²/2 - y²/2 + w²/2` on each fibre `ℝ³`. -/
def ξ3 : T3 → Fin 3 → ℝ := fun z ↦ ![z.2 0 ^ 2 - z.2 0, -z.2 1, z.2 2]

/-- The critical point `p = (0, 0, 0)` (index `2`) over `0`. -/
def p3 : T3 := ⟨0, ![0, 0, 0]⟩

/-- The critical point `q = (1, 0, 0)` (index `1`) over `0`. -/
def q3 : T3 := ⟨0, ![1, 0, 0]⟩

/-- The point `b = (1/2, 0, 0)` of the trajectory from `p` to `q`. -/
def b3 : T3 := ⟨0, ![1 / 2, 0, 0]⟩

lemma tendsto_mk3 {l : Filter ℝ} {γ : ℝ → Fin 3 → ℝ} {c : Fin 3 → ℝ}
    (h0 : Tendsto (fun t ↦ γ t 0) l (𝓝 (c 0))) (h1 : Tendsto (fun t ↦ γ t 1) l (𝓝 (c 1)))
    (h2 : Tendsto (fun t ↦ γ t 2) l (𝓝 (c 2))) :
    Tendsto (fun t ↦ fiberPoint (E := Bundle.Trivial ℝ (Fin 3 → ℝ)) 0 (γ t)) l
      (𝓝 (⟨0, c⟩ : T3)) :=
  continuous_mk3.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_pi_nhds.2 (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩)))

lemma mem_D3 (s y : ℝ) : (⟨0, ![Real.sigmoid s, y, 0]⟩ : T3) ∈ descendingManifold ξ3 {p3} := by
  refine ⟨fun t ↦ ![Real.sigmoid (t + s), y * Real.exp t, 0], fun t ↦ ?_,
    by simp [trivializationCoord], ⟨0, ![0, y * 0, 0]⟩, by simp [p3], ?_⟩
  · have h1 := hasDerivAt_sigmoid_add s t
    refine hasDerivAt_pi.2 (Fin.forall_fin_succ.2 ⟨h1.congr_deriv ?_, Fin.forall_fin_two.2
      ⟨((Real.hasDerivAt_exp t).const_mul y).congr_deriv ?_,
        (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_⟩⟩)
    · simp [fiberPoint_T3, ξ3]
      ring
    · simp [fiberPoint_T3, ξ3]
    · simp [fiberPoint_T3, ξ3]
  · exact tendsto_mk3
      (Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id))
      (tendsto_const_nhds.mul Real.tendsto_exp_atBot) tendsto_const_nhds

lemma mem_A3 (s w : ℝ) : (⟨0, ![Real.sigmoid s, 0, w]⟩ : T3) ∈ ascendingManifold ξ3 {q3} := by
  refine ⟨fun t ↦ ![Real.sigmoid (t + s), 0, w * Real.exp (-t)], fun t ↦ ?_,
    by simp [trivializationCoord], ⟨0, ![1, 0, w * 0]⟩, by simp [q3], ?_⟩
  · have h1 := hasDerivAt_sigmoid_add s t
    refine hasDerivAt_pi.2 (Fin.forall_fin_succ.2 ⟨h1.congr_deriv ?_, Fin.forall_fin_two.2
      ⟨(hasDerivAt_const t (0 : ℝ)).congr_deriv ?_,
        ((hasDerivAt_neg t).exp.const_mul w).congr_deriv ?_⟩⟩)
    · simp [fiberPoint_T3, ξ3]
      ring
    · simp [fiberPoint_T3, ξ3]
    · simp [fiberPoint_T3, ξ3]
  · exact tendsto_mk3
      (Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id))
      tendsto_const_nhds (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)

lemma traj3 {γ : ℝ → Fin 3 → ℝ} (hγ : IsVerticalTrajectory ξ3 (0 : ℝ) γ) (t : ℝ) :
    HasDerivAt (fun t ↦ γ t 1) (γ t 1) t ∧ HasDerivAt (fun t ↦ γ t 2) (-γ t 2) t := by
  have h := hasDerivAt_pi.1 (hγ t)
  refine ⟨(h 1).congr_deriv ?_, (h 2).congr_deriv ?_⟩
  · simp [fiberPoint_T3, ξ3]
  · simp [fiberPoint_T3, ξ3]

/-- `D_p ⊆ {w = 0}`: `w e^t` is constant along a trajectory and tends to `0` at `-∞`. -/
lemma D3_eq {v : Fin 3 → ℝ} (hz : (⟨0, v⟩ : T3) ∈ descendingManifold ξ3 {p3}) : v 2 = 0 := by
  obtain ⟨γ, hγ, h0, y₀, hy₀, hlim⟩ := hz
  rw [mem_singleton_iff] at hy₀
  subst hy₀
  have hd : ∀ t, HasDerivAt (fun t ↦ γ t 2 * Real.exp t) 0 t := fun t ↦ by
    refine ((traj3 hγ t).2.mul (Real.hasDerivAt_exp t)).congr_deriv ?_
    ring
  have hc : ∀ t, γ t 2 * Real.exp t = v 2 := fun t ↦ by
    have hm := monotone_of_hasDerivAt_nonneg hd (fun _ ↦ le_rfl)
    have ha := antitone_of_hasDerivAt_nonpos hd (fun _ ↦ le_rfl)
    have e : γ 0 2 * Real.exp 0 = v 2 := by rw [h0, Real.exp_zero, mul_one]; rfl
    rcases le_total t 0 with ht | ht
    · exact e ▸ le_antisymm (hm ht) (ha ht)
    · exact e ▸ le_antisymm (ha ht) (hm ht)
  have hl : Tendsto γ atBot (𝓝 ![0, 0, 0]) := (continuous_snd3.tendsto p3).comp hlim
  have hl2 : Tendsto (fun t ↦ γ t 2 * Real.exp t) atBot (𝓝 (0 * 0)) :=
    (by simpa using tendsto_pi_nhds.1 hl 2 : Tendsto (fun t ↦ γ t 2) atBot (𝓝 0)).mul
      Real.tendsto_exp_atBot
  simp only [hc, mul_zero] at hl2
  exact tendsto_nhds_unique tendsto_const_nhds hl2

/-- `A_q ⊆ {y = 0}`: `y e^{-t}` is constant along a trajectory and tends to `0` at `+∞`. -/
lemma A3_eq {v : Fin 3 → ℝ} (hz : (⟨0, v⟩ : T3) ∈ ascendingManifold ξ3 {q3}) : v 1 = 0 := by
  obtain ⟨γ, hγ, h0, y₀, hy₀, hlim⟩ := hz
  rw [mem_singleton_iff] at hy₀
  subst hy₀
  have hd : ∀ t, HasDerivAt (fun t ↦ γ t 1 * Real.exp (-t)) 0 t := fun t ↦ by
    refine ((traj3 hγ t).1.mul (hasDerivAt_neg t).exp).congr_deriv ?_
    ring
  have hc : ∀ t, γ t 1 * Real.exp (-t) = v 1 := fun t ↦ by
    have hm := monotone_of_hasDerivAt_nonneg hd (fun _ ↦ le_rfl)
    have ha := antitone_of_hasDerivAt_nonpos hd (fun _ ↦ le_rfl)
    have e : γ 0 1 * Real.exp (-0) = v 1 := by rw [h0, neg_zero, Real.exp_zero, mul_one]; rfl
    rcases le_total t 0 with ht | ht
    · exact e ▸ le_antisymm (hm ht) (ha ht)
    · exact e ▸ le_antisymm (ha ht) (hm ht)
  have hl : Tendsto γ atTop (𝓝 ![1, 0, 0]) := (continuous_snd3.tendsto q3).comp hlim
  have hl1 : Tendsto (fun t ↦ γ t 1 * Real.exp (-t)) atTop (𝓝 (0 * 0)) :=
    (by simpa using tendsto_pi_nhds.1 hl 1 : Tendsto (fun t ↦ γ t 1) atTop (𝓝 0)).mul
      Real.tendsto_exp_neg_atTop_nhds_zero
  simp only [hc, mul_zero] at hl1
  exact tendsto_nhds_unique tendsto_const_nhds hl1

lemma mem_D3' (v : Fin 3 → ℝ) (hx : v 0 ∈ Ioo 0 1) (hw : v 2 = 0) :
    fiberPoint (E := Bundle.Trivial ℝ (Fin 3 → ℝ)) 0 v ∈ descendingManifold ξ3 {p3} := by
  obtain ⟨s, hs⟩ : v 0 ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hx
  have hv : v = ![Real.sigmoid s, v 1, 0] := by
    ext i
    fin_cases i <;> simp [hs, hw]
  rw [fiberPoint_T3, hv]
  exact mem_D3 s (v 1)

lemma mem_A3' (v : Fin 3 → ℝ) (hx : v 0 ∈ Ioo 0 1) (hy : v 1 = 0) :
    fiberPoint (E := Bundle.Trivial ℝ (Fin 3 → ℝ)) 0 v ∈ ascendingManifold ξ3 {q3} := by
  obtain ⟨s, hs⟩ : v 0 ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hx
  have hv : v = ![Real.sigmoid s, 0, v 2] := by
    ext i
    fin_cases i <;> simp [hs, hy]
  rw [fiberPoint_T3, hv]
  exact mem_A3 s (v 2)

/-- `D_p` in the fibre coordinates over `0`. -/
def SD3 : Set (Fin 3 → ℝ) :=
  {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 3 → ℝ)) 0 w ∈ descendingManifold ξ3 {p3}}

/-- `A_q` in the fibre coordinates over `0`. -/
def SA3 : Set (Fin 3 → ℝ) :=
  {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 3 → ℝ)) 0 w ∈ ascendingManifold ξ3 {q3}}

lemma span_D3 : Submodule.span ℝ (tangentConeAt ℝ SD3 ![1 / 2, 0, 0]) =
    LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
  refine span_tangentCone_eq_ker _ (fun v hv ↦ ?_) ![1 / 4, 0, 0] ![0, 1, 0] ?_ ?_ ?_
  · exact deriv_eq_zero_of_mem_tangentCone (s := SD3) (U := univ) univ_mem
      (mem_D3' ![1 / 2, 0, 0] (by norm_num) (by simp)) (ContinuousLinearMap.proj 2).hasFDerivAt
      (fun w hw ↦ D3_eq (v := w) hw.1) hv
  · refine mem_tangentCone_of_forall (s := SD3) fun θ hθ ↦ mem_D3' _ ?_ (by simp)
    norm_num
    constructor <;> linarith [hθ.1, hθ.2]
  · exact mem_tangentCone_of_forall (s := SD3) fun θ hθ ↦ mem_D3' _ (by norm_num) (by simp)
  · intro v hv
    simp only [LinearMap.coe_proj, Function.eval] at hv
    refine ⟨4 * v 0, v 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
      ring
    · simp
    · simp [hv]

lemma span_A3 : Submodule.span ℝ (tangentConeAt ℝ SA3 ![1 / 2, 0, 0]) =
    LinearMap.ker (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
  refine span_tangentCone_eq_ker _ (fun v hv ↦ ?_) ![1 / 4, 0, 0] ![0, 0, 1] ?_ ?_ ?_
  · exact deriv_eq_zero_of_mem_tangentCone (s := SA3) (U := univ) univ_mem
      (mem_A3' ![1 / 2, 0, 0] (by norm_num) (by simp)) (ContinuousLinearMap.proj 1).hasFDerivAt
      (fun w hw ↦ A3_eq (v := w) hw.1) hv
  · refine mem_tangentCone_of_forall (s := SA3) fun θ hθ ↦ mem_A3' _ ?_ (by simp)
    norm_num
    constructor <;> linarith [hθ.1, hθ.2]
  · exact mem_tangentCone_of_forall (s := SA3) fun θ hθ ↦ mem_A3' _ (by norm_num) (by simp)
  · intro v hv
    simp only [LinearMap.coe_proj, Function.eval] at hv
    refine ⟨4 * v 0, v 2, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
      ring
    · simp [hv]
    · simp

/-- The coorientation `[dw]` of `D_p` (`D_p ⊆ {w = 0}`). -/
def ωD3 : (Fin 3 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ := form1 (LinearMap.proj 2)

/-- The coorientation `[dy]` of `A_q` (`A_q ⊆ {y = 0}`). -/
def ωA3 : (Fin 3 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ := form1 (LinearMap.proj 1)

/-- The point `b` lies on the trajectory from `p` to `q`: `b ∈ D_p ∩ A_q`. -/
theorem b3_mem : b3 ∈ descendingManifold ξ3 {p3} ∩ ascendingManifold ξ3 {q3} :=
  ⟨mem_D3' ![1 / 2, 0, 0] (by norm_num) (by simp),
    mem_A3' ![1 / 2, 0, 0] (by norm_num) (by simp)⟩

/-- Inhabitant: adapted frames at `b = (1/2, 0, 0)` of the trajectory of the gradient of
`x³/3 - x²/2 - y²/2 + w²/2` from `p = (0, 0, 0)` (index `2`) to `q = (1, 0, 0)` (index `1`), for
the coorientations `[dw]` of `D_p` and `[dy]` of `A_q`: `o*(D_p) = ∂_w` (tangent to `A_q`),
`o*(A_q) = ∂_y` (tangent to `D_p`), with `-ξ_b = ∂_x / 4`. -/
def trajectoryCoorientation3 : TrajectoryCoorientation ξ3 (0 : ℝ) b3 {p3} {q3} ωD3 ωA3 where
  normalD := fun _ ↦ ![0, 0, 1]
  normalA := fun _ ↦ ![0, 1, 0]
  mem := b3_mem
  complD := by
    rw [range_const]
    erw [span_D3]
    exact isCompl_span_ker _ _ (by simp)
  complA := by
    rw [range_const]
    erw [span_A3]
    exact isCompl_span_ker _ _ (by simp)
  adaptedD := fun _ ↦ by
    erw [span_A3]
    simp
  adaptedA := fun _ ↦ by
    erw [span_D3]
    simp
  posD := by simp [ωD3, form1_apply]
  posA := by simp [ωA3, form1_apply]
  finrank_eq := by simp
  linearIndependent := by
    refine linearIndependent_three _ _ _ fun a b c h ↦ ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [ξ3, b3] at h0 h1 h2
    norm_num at h0 h1 h2
    exact ⟨h2, h1, h0⟩

theorem nonempty_trajectoryCoorientation3 :
    Nonempty (TrajectoryCoorientation ξ3 (0 : ℝ) b3 {p3} {q3} ωD3 ωA3) :=
  ⟨trajectoryCoorientation3⟩

lemma finrank_V3 : Module.finrank ℝ V3 = 3 := by simp

/-- The coordinates `(t, x, y)` of `α*E = ℝ × ℝ²`. -/
def coordsV3 : V3 →ₗ[ℝ] Fin 3 → ℝ :=
  LinearMap.pi ![LinearMap.fst ℝ ℝ _, (LinearMap.proj 0).comp (LinearMap.snd ℝ ℝ _),
    (LinearMap.proj 1).comp (LinearMap.snd ℝ ℝ _)]

/-- The volume form `dt ∧ dx ∧ dy` of `α*E`. -/
def volV3 : V3 [⋀^Fin (Module.finrank ℝ V3)]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating.compLinearMap coordsV3).domDomCongr (finCongr finrank_V3.symm)

lemma volV3_apply (v : Fin (Module.finrank ℝ V3) → V3) :
    volV3 v = Matrix.det (Matrix.of fun i j ↦ coordsV3 (v (Fin.cast finrank_V3.symm i)) j) :=
  rfl

lemma volV3_ne_zero : volV3 ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : V3 [⋀^Fin (Module.finrank ℝ V3)]→ₗ[ℝ] ℝ ↦
    φ fun i ↦ ![((1 : ℝ), ![0, 0]), (0, ![1, 0]), (0, ![0, 1])] (Fin.cast finrank_V3 i)) h
  simp [volV3_apply, Matrix.det_fin_three, coordsV3] at this

/-- The orientation `dt ∧ dx ∧ dy` of `α*E = ℝ × ℝ²`. -/
def oHS : Orientation ℝ V3 (Fin (Module.finrank ℝ V3)) := rayOfNeZero ℝ volV3 volV3_ne_zero

/-- The sign is a function of the coorientation classes: every family of frames representing
`[s (dy - 2 dt)]` of `D_p` and `[dy + 2 dt]` of `A_q` at the handle-slide point has sign
`sign s` against `dt ∧ dx ∧ dy`. The frame `(-1, 0, -4)`, which represents the same class as
`(1, 0, 0)` mod `T_z D_p`, is excluded: it is not tangent to `A_q`. -/
theorem iiSign_HS (s : ℝ)
    (c : IICoorientation ξHS αHS 0 ![1 / 2, 0] pHS qHS (form1 (s • ℓD)) (form1 ℓA)) :
    c.sign oHS = SignType.sign s := by
  have hu : ℓA (c.normalD 0) = 0 := by
    have h := c.adaptedD 0
    erw [span_SA'] at h
    exact h
  have hw : ℓD (c.normalA 0) = 0 := by
    have h := c.adaptedA 0
    erw [span_SD'] at h
    exact h
  have hpu : 0 < s * ℓD (c.normalD 0) := c.posD
  have hpw : 0 < ℓA (c.normalA 0) := c.posA
  simp only [ℓA, ℓD, LinearMap.coe_mk, AddHom.coe_mk] at hu hw hpu hpw
  set ez : V3 := ((0 : ℝ), -ξHS (pullbackChart (E := Bundle.Trivial ℝ (Fin 2 → ℝ))
    αHS.toFun 0 (0, ![1 / 2, 0])))
  have e0 : ez.1 = 0 := rfl
  have e1 : ez.2 0 = 1 / 4 := by simp [ez, ξHS, pullbackChart, αHS]; norm_num
  have e2 : ez.2 1 = 0 := by simp [ez, ξHS, pullbackChart, αHS]
  unfold IICoorientation.sign
  rw [oHS, sign_someVector, volV3_apply, Matrix.det_fin_three]
  change ((SignType.sign (ez.1 * (c.normalD 0).2 0 * (c.normalA 0).2 1
    - ez.1 * (c.normalD 0).2 1 * (c.normalA 0).2 0 - ez.2 0 * (c.normalD 0).1 * (c.normalA 0).2 1
    + ez.2 0 * (c.normalD 0).2 1 * (c.normalA 0).1 + ez.2 1 * (c.normalD 0).1 * (c.normalA 0).2 0
    - ez.2 1 * (c.normalD 0).2 0 * (c.normalA 0).1) : SignType) : ℤ) = SignType.sign s
  rw [e0, e1, e2]
  congr 1
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have : 0 < (c.normalD 0).1 := by nlinarith
    rw [sign_neg hs, sign_neg (by nlinarith)]
  · simp [hs] at hpu
  · have : (c.normalD 0).1 < 0 := by nlinarith
    rw [sign_pos hs, sign_pos (by nlinarith)]

/-- Reversing the orientation of `α*E` reverses the i/i-sign on the handle slide. -/
theorem iiSign_HS_neg_orientation (s : ℝ)
    (c : IICoorientation ξHS αHS 0 ![1 / 2, 0] pHS qHS (form1 (s • ℓD)) (form1 ℓA)) :
    c.sign (-oHS) = -SignType.sign s := by
  have h := iiSign_HS s c
  unfold IICoorientation.sign at h ⊢
  rw [oHS, sign_someVector] at h
  rw [oHS, neg_rayOfNeZero, sign_someVector, AlternatingMap.neg_apply, Left.sign_neg,
    SignType.coe_neg, h]

/-- The i/i-sign of the handle slide for `o*(D_p) = [dy - 2dt]`, `o*(A_q) = [dy + 2dt]`
against `dt ∧ dx ∧ dy` is `+1`. -/
theorem iiSign_iiCoorientationHS : (iiCoorientationHS 1 one_ne_zero).sign oHS = 1 := by
  rw [iiSign_HS, sign_one]
  rfl

/-- Reversing `o*(D_p)` to `[-(dy - 2dt)]` flips the handle-slide sign to `-1`. -/
theorem iiSign_iiCoorientationHS_reverseD :
    (iiCoorientationHS (-1) (by norm_num)).sign oHS = -1 := by
  rw [iiSign_HS, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

/-- Reversing the orientation of `α*E` flips the handle-slide sign to `-1`. -/
theorem iiSign_iiCoorientationHS_reverseO :
    (iiCoorientationHS 1 one_ne_zero).sign (-oHS) = -1 := by
  rw [iiSign_HS_neg_orientation, sign_one]
  rfl

/-- On the handle slide, the sign of a flow line through the point `z = (0, 1/2, 0)` of the
`i/i`-intersection is `sign s`, if the coorientations at `z` are `s (dy - 2dt)` for the descending
and `dy + 2dt` for the ascending manifold, and `α* E` is oriented by `dt ∧ dx ∧ dy`. It does not
depend on the normal frames. -/
theorem sign_eq_HS {f : T2 → ℝ} (d : IISignData f ξHS αHS) (s : ℝ) {i : ℕ}
    (hz : IsIIPoint f ξHS αHS 0 ![1 / 2, 0] pHS qHS i) (hk : d.codimD pHS = 1)
    (hi : d.codimA qHS = 1) (hD : HEq (d.coD pHS (0, ![1 / 2, 0])) (form1 (s • ℓD)))
    (hA : HEq (d.coA qHS (0, ![1 / 2, 0])) (form1 ℓA)) (hO : d.orientation 0 = oHS)
    {σ : PathSegment T2} (hσ : σ.IsFlowLine ξHS) {T : ℝ} (hT : T ∈ Icc σ.lo σ.hi)
    (hσT : σ.toFun T = pullbackChart αHS.toFun 0 (0, ![1 / 2, 0])) :
    d.sign σ = SignType.sign s := by
  rw [d.sign_eq σ hσ T hT 0 _ pHS qHS i hz hσT, hO]
  generalize d.coorientation 0 ![1 / 2, 0] pHS qHS i hz = c
  revert c hD hA
  generalize d.coD pHS (0, ![1 / 2, 0]) = ωD
  generalize d.coA qHS (0, ![1 / 2, 0]) = ωA
  revert ωD ωA
  generalize d.codimD pHS = k at hk ⊢
  generalize d.codimA qHS = k' at hi ⊢
  subst hk hi
  intro ωD ωA hD hA c
  cases eq_of_heq hD
  cases eq_of_heq hA
  exact iiSign_HS s c

lemma finrank_R3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp

/-- The volume form `dx ∧ dy ∧ dw` of the fibre `ℝ³`. -/
def vol3 : (Fin 3 → ℝ) [⋀^Fin (Module.finrank ℝ (Fin 3 → ℝ))]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.domDomCongr (finCongr finrank_R3.symm)

lemma vol3_apply (v : Fin (Module.finrank ℝ (Fin 3 → ℝ)) → Fin 3 → ℝ) :
    vol3 v = Matrix.det (Matrix.of fun i j ↦ v (Fin.cast finrank_R3.symm i) j) := rfl

lemma vol3_ne_zero : vol3 ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : (Fin 3 → ℝ) [⋀^Fin (Module.finrank ℝ (Fin 3 → ℝ))]→ₗ[ℝ] ℝ ↦
    φ fun i ↦ ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1]] (Fin.cast finrank_R3 i)) h
  simp [vol3_apply, Matrix.det_fin_three] at this

/-- The orientation `dx ∧ dy ∧ dw` of the fibre `ℝ³`. -/
def o3 : Orientation ℝ (Fin 3 → ℝ) (Fin (Module.finrank ℝ (Fin 3 → ℝ))) :=
  rayOfNeZero ℝ vol3 vol3_ne_zero

/-- The trajectory sign at `b = (1/2, 0, 0)` in the fibre `ℝ³` (nonempty frames):
`(∂_x / 4, ∂_w, ∂_y)` has determinant `-1/4` against `dx ∧ dy ∧ dw`, so `ε(p,q)_b = -1`. -/
theorem trajectorySign3 : trajectoryCoorientation3.sign o3 = -1 := by
  unfold TrajectoryCoorientation.sign
  rw [o3, sign_someVector, vol3_apply, Matrix.det_fin_three]
  change ((SignType.sign ((-ξ3 b3) 0 * 0 * 0 - (-ξ3 b3) 0 * 1 * 1 - (-ξ3 b3) 1 * 0 * 0
    + (-ξ3 b3) 1 * 1 * 0 + (-ξ3 b3) 2 * 0 * 1 - (-ξ3 b3) 2 * 0 * 0) : SignType) : ℤ) = -1
  rw [sign_neg (by simp [ξ3, b3]; norm_num)]
  rfl

/-- The gradient `ξ = (x² - x, y)` of `x³/3 - x²/2 + y²/2` on each fibre `ℝ²`. -/
def ξ2 : T2 → Fin 2 → ℝ := fun z ↦ ![z.2 0 ^ 2 - z.2 0, z.2 1]

/-- The saddle `p = (0, 0)` (index `1`) over `0`. -/
def p2 : T2 := ⟨0, ![0, 0]⟩

/-- The minimum `q = (1, 0)` (index `0`) over `0`. -/
def q2 : T2 := ⟨0, ![1, 0]⟩

/-- The point `b = (1/2, 0)` of the trajectory from `p` to `q`. -/
def b2 : T2 := ⟨0, ![1 / 2, 0]⟩

lemma mem_D2 (s : ℝ) : (⟨0, ![Real.sigmoid s, 0]⟩ : T2) ∈ descendingManifold ξ2 {p2} := by
  refine ⟨fun t ↦ ![Real.sigmoid (t + s), 0], fun t ↦ ?_, by simp [trivializationCoord],
    ⟨0, ![0, 0]⟩, by simp [p2], ?_⟩
  · have h1 := hasDerivAt_sigmoid_add s t
    refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h1.congr_deriv ?_,
      (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_⟩)
    · simp [fiberPoint_T2, ξ2]
      ring
    · simp [fiberPoint_T2, ξ2]
  · exact tendsto_mk2
      (Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id))
      tendsto_const_nhds

lemma mem_A2 (s y : ℝ) : (⟨0, ![Real.sigmoid s, y]⟩ : T2) ∈ ascendingManifold ξ2 {q2} := by
  refine ⟨fun t ↦ ![Real.sigmoid (t + s), y * Real.exp (-t)], fun t ↦ ?_,
    by simp [trivializationCoord], ⟨0, ![1, y * 0]⟩, by simp [q2], ?_⟩
  · have h1 := hasDerivAt_sigmoid_add s t
    refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h1.congr_deriv ?_,
      ((hasDerivAt_neg t).exp.const_mul y).congr_deriv ?_⟩)
    · simp [fiberPoint_T2, ξ2]
      ring
    · simp [fiberPoint_T2, ξ2]
  · exact tendsto_mk2
      (Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id))
      (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)

/-- `D_p ⊆ {y = 0}`: `y e^t` is constant along a trajectory and tends to `0` at `-∞`. -/
lemma D2_eq {v : Fin 2 → ℝ} (hz : (⟨0, v⟩ : T2) ∈ descendingManifold ξ2 {p2}) : v 1 = 0 := by
  obtain ⟨γ, hγ, h0, y₀, hy₀, hlim⟩ := hz
  rw [mem_singleton_iff] at hy₀
  subst hy₀
  have h1 : ∀ t, HasDerivAt (fun t ↦ γ t 1) (-γ t 1) t := fun t ↦
    (hasDerivAt_pi.1 (hγ t) 1).congr_deriv (by simp [fiberPoint_T2, ξ2])
  have hd : ∀ t, HasDerivAt (fun t ↦ γ t 1 * Real.exp t) 0 t := fun t ↦ by
    refine ((h1 t).mul (Real.hasDerivAt_exp t)).congr_deriv ?_
    ring
  have hc : ∀ t, γ t 1 * Real.exp t = v 1 := fun t ↦ by
    have hm := monotone_of_hasDerivAt_nonneg hd (fun _ ↦ le_rfl)
    have ha := antitone_of_hasDerivAt_nonpos hd (fun _ ↦ le_rfl)
    have e : γ 0 1 * Real.exp 0 = v 1 := by rw [h0, Real.exp_zero, mul_one]; rfl
    rcases le_total t 0 with ht | ht
    · exact e ▸ le_antisymm (hm ht) (ha ht)
    · exact e ▸ le_antisymm (ha ht) (hm ht)
  have hl : Tendsto γ atBot (𝓝 ![0, 0]) := (continuous_snd2.tendsto p2).comp hlim
  have hl1 : Tendsto (fun t ↦ γ t 1 * Real.exp t) atBot (𝓝 (0 * 0)) :=
    (by simpa using tendsto_pi_nhds.1 hl 1 : Tendsto (fun t ↦ γ t 1) atBot (𝓝 0)).mul
      Real.tendsto_exp_atBot
  simp only [hc, mul_zero] at hl1
  exact tendsto_nhds_unique tendsto_const_nhds hl1

lemma mem_D2' (v : Fin 2 → ℝ) (hx : v 0 ∈ Ioo 0 1) (hy : v 1 = 0) :
    fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) 0 v ∈ descendingManifold ξ2 {p2} := by
  obtain ⟨s, hs⟩ : v 0 ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hx
  have hv : v = ![Real.sigmoid s, 0] := by
    ext i
    fin_cases i <;> simp [hs, hy]
  rw [fiberPoint_T2, hv]
  exact mem_D2 s

lemma mem_A2' (v : Fin 2 → ℝ) (hx : v 0 ∈ Ioo 0 1) :
    fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) 0 v ∈ ascendingManifold ξ2 {q2} := by
  obtain ⟨s, hs⟩ : v 0 ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hx
  have hv : v = ![Real.sigmoid s, v 1] := by
    ext i
    fin_cases i <;> simp [hs]
  rw [fiberPoint_T2, hv]
  exact mem_A2 s (v 1)

/-- `D_p` in the fibre coordinates over `0`. -/
def SD2 : Set (Fin 2 → ℝ) :=
  {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) 0 w ∈ descendingManifold ξ2 {p2}}

/-- `A_q` in the fibre coordinates over `0`. -/
def SA2 : Set (Fin 2 → ℝ) :=
  {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) 0 w ∈ ascendingManifold ξ2 {q2}}

lemma span_D2 : Submodule.span ℝ (tangentConeAt ℝ SD2 ![1 / 2, 0]) =
    LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) := by
  refine span_tangentCone_eq_ker _ (fun v hv ↦ ?_) ![1 / 4, 0] ![1 / 4, 0] ?_ ?_ ?_
  · exact deriv_eq_zero_of_mem_tangentCone (s := SD2) (U := univ) univ_mem
      (mem_D2' ![1 / 2, 0] (by norm_num) (by simp)) (ContinuousLinearMap.proj 1).hasFDerivAt
      (fun w hw ↦ D2_eq (v := w) hw.1) hv
  · refine mem_tangentCone_of_forall (s := SD2) fun θ hθ ↦ mem_D2' _ ?_ (by simp)
    norm_num
    constructor <;> linarith [hθ.1, hθ.2]
  · refine mem_tangentCone_of_forall (s := SD2) fun θ hθ ↦ mem_D2' _ ?_ (by simp)
    norm_num
    constructor <;> linarith [hθ.1, hθ.2]
  · intro v hv
    simp only [LinearMap.coe_proj, Function.eval] at hv
    refine ⟨4 * v 0, 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
      ring
    · simp [hv]

lemma span_A2 : Submodule.span ℝ (tangentConeAt ℝ SA2 ![1 / 2, 0]) = ⊤ := by
  have h : SA2 ∈ 𝓝 (![1 / 2, 0] : Fin 2 → ℝ) :=
    mem_of_superset ((isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds (by norm_num))
      fun w hw ↦ mem_A2' w hw
  rw [tangentConeAt_of_mem_nhds h, Submodule.span_univ]

/-- The coorientation `[dy]` of `D_p` (`D_p ⊆ {y = 0}`). -/
def ωD2 : (Fin 2 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ := form1 (LinearMap.proj 1)

/-- The coorientation `[1]` of the open `A_q`. -/
def ωA2 : (Fin 2 → ℝ) [⋀^Fin 0]→ₗ[ℝ] ℝ := AlternatingMap.constOfIsEmpty ℝ (Fin 2 → ℝ) (Fin 0) 1

lemma linearIndependent_two {V : Type*} [AddCommGroup V] [Module ℝ V] (u₁ u₂ : V)
    (h : ∀ a b : ℝ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0) :
    LinearIndependent ℝ (Fin.append (Fin.append (fun _ : Fin 1 ↦ u₁) (Fin.elim0 : Fin 0 → V))
      fun _ : Fin 1 ↦ u₂) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.univ_unique,
    Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hg
  obtain ⟨h1, h2⟩ := h _ _ hg
  intro i
  refine Fin.addCases (fun j ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ k.elim0) j) (fun k ↦ ?_) i <;>
    rw [Subsingleton.elim k default] <;> assumption

/-- The point `b` lies on the trajectory from `p` to `q`: `b ∈ D_p ∩ A_q`. -/
theorem b2_mem : b2 ∈ descendingManifold ξ2 {p2} ∩ ascendingManifold ξ2 {q2} :=
  ⟨mem_D2' ![1 / 2, 0] (by norm_num) (by simp), mem_A2' ![1 / 2, 0] (by norm_num)⟩

/-- Inhabitant: adapted frames at `b = (1/2, 0)` of the trajectory of the gradient of
`x³/3 - x²/2 + y²/2` from the saddle `p = (0, 0)` to the minimum `q = (1, 0)`, for the
coorientations `[dy]` of `D_p` and `[1]` of `A_q`: `o*(D_p) = ∂_y`, `o*(A_q)` empty, with
`-ξ_b = ∂_x / 4`. -/
def trajectoryCoorientation2 : TrajectoryCoorientation ξ2 (0 : ℝ) b2 {p2} {q2} ωD2 ωA2 where
  normalD := fun _ ↦ ![0, 1]
  normalA := Fin.elim0
  mem := b2_mem
  complD := by
    rw [range_const]
    erw [span_D2]
    exact isCompl_span_ker _ _ (by simp)
  complA := by
    rw [range_eq_empty, Submodule.span_empty]
    erw [span_A2]
    exact isCompl_bot_top
  adaptedD := fun _ ↦ by
    erw [span_A2]
    exact Submodule.mem_top
  adaptedA := fun j ↦ j.elim0
  posD := by simp [ωD2, form1_apply]
  posA := by simp [ωA2]
  finrank_eq := by simp
  linearIndependent := by
    refine linearIndependent_two _ _ fun a b h ↦ ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [ξ2, b2] at h0 h1
    norm_num at h0 h1
    exact ⟨h1, h0⟩

lemma finrank_R2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp

/-- The volume form `dx ∧ dy` of the fibre `ℝ²`. -/
def vol2 : (Fin 2 → ℝ) [⋀^Fin (Module.finrank ℝ (Fin 2 → ℝ))]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.domDomCongr (finCongr finrank_R2.symm)

lemma vol2_apply (v : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → Fin 2 → ℝ) :
    vol2 v = Matrix.det (Matrix.of fun i j ↦ v (Fin.cast finrank_R2.symm i) j) := rfl

lemma vol2_ne_zero : vol2 ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : (Fin 2 → ℝ) [⋀^Fin (Module.finrank ℝ (Fin 2 → ℝ))]→ₗ[ℝ] ℝ ↦
    φ fun i ↦ ![![(1 : ℝ), 0], ![0, 1]] (Fin.cast finrank_R2 i)) h
  simp [vol2_apply, Matrix.det_fin_two] at this

/-- The orientation `dx ∧ dy` of the fibre `ℝ²`. -/
def oR2 : Orientation ℝ (Fin 2 → ℝ) (Fin (Module.finrank ℝ (Fin 2 → ℝ))) :=
  rayOfNeZero ℝ vol2 vol2_ne_zero

/-- Test (even fibre dimension; pins the slot of `-ξ_b`): the saddle-to-minimum trajectory
sign at `b = (1/2, 0)` in the fibre `ℝ²` is `+1`: `ι(-ξ_b)(dx ∧ dy) = dy / 4` is positive on the
frame `∂_y` of `o*(D_p) = [dy]`, i.e. `(∂_x / 4, ∂_y)` has determinant `1/4`. With `-ξ_b` in the
last slot, `(∂_y, ∂_x / 4)` has determinant `-1/4`, and the sign would be `-1`. -/
theorem trajectorySign2 : trajectoryCoorientation2.sign oR2 = 1 := by
  unfold TrajectoryCoorientation.sign
  rw [oR2, sign_someVector, vol2_apply, Matrix.det_fin_two]
  change ((SignType.sign ((-ξ2 b2) 0 * 1 - (-ξ2 b2) 1 * 0) : SignType) : ℤ) = 1
  rw [sign_pos (by simp [ξ2, b2]; norm_num)]
  rfl

/-- The graph counting assumption over `h3`, `η3` for a family of functions on the line without
`i/i`-intersections, in which critical points of equal index lie on one critical locus. -/
lemma graphCounting_of {f ξ : T → ℝ}
    (hval : ∀ p, IsCriticalLocus f p → ∀ x ∈ p, ∀ y ∈ p, f x = f y)
    (hii : ∀ p q i, IsCriticalLocus f p → IsCriticalLocus f q →
      (∀ x ∈ p, morseIndex 𝓘(ℝ, ℝ) (fiberRep f x.proj) (trivializationCoord x) = i) →
      (∀ x ∈ q, morseIndex 𝓘(ℝ, ℝ) (fiberRep f x.proj) (trivializationCoord x) = i) →
      descendingManifold ξ p ∩ ascendingManifold ξ q ⊆ fiberwiseCriticalSet f)
    (hd : ∀ α : PathSegment ℝ, α.IsBaseFlowLine 𝓘(ℝ) η3 → Nonempty (IISignData f ξ α))
    (hn : ∀ (α : PathSegment ℝ) (d : IISignData f ξ α), Icc (-1) 1 ⊆ α.toFun '' Icc α.lo α.hi →
      ∀ x ∈ fiberwiseCriticalSet f, ∀ y ∈ fiberwiseCriticalSet f, x.proj = -1 → y.proj = 1 →
      morseIndex 𝓘(ℝ, ℝ) (fiberRep f x.proj) (trivializationCoord x) =
        morseIndex 𝓘(ℝ, ℝ) (fiberRep f y.proj) (trivializationCoord y) →
      (∃ p, IsCriticalLocus f p ∧ x ∈ p ∧ y ∈ p) ∧
        ZPath.count 𝓘(ℝ) f ξ h3 η3 α d x y = 1) :
    GraphCountingAssumption 𝓘(ℝ) f ξ h3 η3 := by
  refine ⟨hval, fun α hα h0 h1 hidx ↦ ⟨?_, hd α hα, fun d x y hx hy hxα hyα hxy ↦ ?_⟩⟩
  · rintro t - z - hz ⟨i, S, ⟨p, q, hp, hq, hpi, hqi, rfl⟩, hzS⟩
    exact absurd (hii p q i hp hq hpi hqi hzS) hz
  · obtain ⟨hl, hr, hI⟩ := ends_of_isBaseFlowLine hα h0 h1 hidx
    obtain ⟨hp, hc⟩ := hn α d hI x hx y hy (hxα.trans hl) (hyα.trans hr) hxy
    rw [hc, if_pos hp]

lemma pullbackTransition_T (α : ℝ → ℝ) (t₀ t₁ : ℝ) :
    pullbackTransition (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α t₀ t₁ = id :=
  rfl

lemma fderivWithin_pullbackTransition_T {k : ℕ} {α : PathSegment ℝ} (hα : α.lo < α.hi)
    (t₀ t₁ : ℝ) {z : ℝ × ℝ} (hz : z ∈ Icc α.lo α.hi ×ˢ (univ : Set ℝ)) (v : Fin k → ℝ × ℝ) :
    fderivWithin ℝ (pullbackTransition (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α.toFun t₀ t₁)
      (Icc α.lo α.hi ×ˢ univ) z ∘ v = v := by
  rw [pullbackTransition_T, fderivWithin_id (((uniqueDiffOn_Icc hα).prod uniqueDiffOn_univ) z hz)]
  rfl

/-- The area of the frame `∂/∂t, v` is `v`. -/
lemma planeForm_parameterFrame {k : ℕ} (e : k + 1 = Module.finrank ℝ (ℝ × ℝ)) (v : Fin k → ℝ)
    (j : Fin k) : planeForm (ComplementaryLemmas.parameterFrame v ∘ Fin.cast e.symm) = v j := by
  obtain rfl : k = 1 := by have := finrank_plane; omega
  rw [planeForm_apply, Subsingleton.elim j 0]
  have : (ComplementaryLemmas.parameterFrame v ∘ Fin.cast e.symm) (Fin.cast finrank_plane.symm 0) =
    (1, 0) := rfl
  have h1 : (ComplementaryLemmas.parameterFrame v ∘ Fin.cast e.symm) (Fin.cast finrank_plane.symm 1) =
    (0, v 0) := rfl
  rw [this, h1]
  simp

/-- In `α* E = ℝ × ℝ`, with the orientation `dt ∧ dw`, the frame `∂/∂t, v` is positive if and only
if `v` is. -/
lemma pos_planeOrientation_iff (e : Module.finrank ℝ ℝ + 1 = Module.finrank ℝ (ℝ × ℝ))
    (v : Fin (Module.finrank ℝ ℝ) → ℝ) :
    0 < planeOrientation.someVector (ComplementaryLemmas.parameterFrame v ∘ Fin.cast e.symm) ↔
      0 < lineOrientation.someVector v := by
  rw [← sign_eq_one_iff, planeOrientation, sign_someVector,
    planeForm_parameterFrame e v ⟨0, by simp⟩, sign_eq_one_iff, pos_lineOrientation_iff]

/-- The `0`-form `1` on `ℝ × ℝ`. -/
def one0 : (ℝ × ℝ) [⋀^Fin 0]→ₗ[ℝ] ℝ := AlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) 1

lemma one0_ne_zero : one0 ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : (ℝ × ℝ) [⋀^Fin 0]→ₗ[ℝ] ℝ ↦ φ Fin.elim0) h
  simp [one0] at this

lemma codim_eq_of_index {f : T → ℝ} {p : Set T} {i : ℕ}
    (hidx : ∀ x ∈ fiberwiseCriticalSet f,
      morseIndex 𝓘(ℝ, ℝ) (fiberRep f x.proj) (trivializationCoord x) = 0)
    (hp : IsCriticalLocus f p)
    (hi : ∀ x ∈ p, morseIndex 𝓘(ℝ, ℝ) (fiberRep f x.proj) (trivializationCoord x) = i) : i = 0 := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [← hi x (mem_connectedComponentIn hx), hidx x hx]

/-- The `1`-form `dw - c dt` on `α* E = ℝ × ℝ`, which vanishes on the line of slope `c`. -/
def slopeForm (c : ℝ) : (ℝ × ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  form1 (LinearMap.snd ℝ ℝ ℝ - c • LinearMap.fst ℝ ℝ ℝ)

lemma slopeForm_apply (c : ℝ) (v : Fin 1 → ℝ × ℝ) : slopeForm c v = (v 0).2 - c * (v 0).1 := rfl

lemma slopeForm_ne_zero (c : ℝ) : slopeForm c ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : (ℝ × ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ ↦ φ fun _ ↦ (0, 1)) h
  simp [slopeForm_apply] at this

/-- Along the graph of a function `g` with derivative `g'`, the form `dw - g' dt` is a
coorientation. -/
lemma isCoorientationAlongPullback_graph {α : PathSegment ℝ} (hα : α.lo < α.hi) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc α.lo α.hi, HasDerivWithinAt g (g' t) (Icc α.lo α.hi) t)
    (hg' : ContinuousOn g' (Icc α.lo α.hi)) {S : Set T}
    (hS : ∀ t ∈ Icc α.lo α.hi, ∀ w, (⟨α.toFun t, w⟩ : T) ∈ S → w = g t) :
    IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S
      fun z ↦ slopeForm (g' z.1) := by
  intro z hz hzS
  refine ⟨⟨slopeForm_ne_zero _, ?_⟩, fun v hv ↦ ?_⟩
  · rintro v ⟨j, hj⟩
    have hd : HasFDerivWithinAt (fun y : ℝ × ℝ ↦ y.2 - g y.1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - g' z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (pullbackChart (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α.toFun z.1 ⁻¹' S ∩
          Icc α.lo α.hi ×ˢ univ) z := by
      have h1 : HasFDerivWithinAt (fun y : ℝ × ℝ ↦ g y.1) (g' z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (pullbackChart (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α.toFun z.1 ⁻¹' S ∩
            Icc α.lo α.hi ×ˢ univ) z :=
        HasDerivWithinAt.comp_hasFDerivWithinAt (f := fun y : ℝ × ℝ ↦ y.1) z (hg z.1 hz)
          hasFDerivWithinAt_fst fun y hy ↦ hy.2.1
      exact hasFDerivWithinAt_snd.sub h1
    have hle : Submodule.span ℝ (tangentConeAt ℝ
        (pullbackChart (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α.toFun z.1 ⁻¹' S ∩
          Icc α.lo α.hi ×ˢ univ) z) ≤
        LinearMap.ker (LinearMap.snd ℝ ℝ ℝ - g' z.1 • LinearMap.fst ℝ ℝ ℝ) := by
      refine Submodule.span_le.2 fun w hw ↦ ?_
      have h1 := hd.mapsTo_tangent_cone hw
      have h2 : (fun y : ℝ × ℝ ↦ y.2 - g y.1) ''
          (pullbackChart (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α.toFun z.1 ⁻¹' S ∩
            Icc α.lo α.hi ×ˢ univ) ⊆ {0} := by
        rintro _ ⟨y, hy, rfl⟩
        exact sub_eq_zero.2 (hS y.1 hy.2.1 y.2 hy.1)
      have h3 := tangentConeAt_mono h2 h1
      rw [show z.2 - g z.1 = 0 from sub_eq_zero.2 (hS z.1 hz z.2 hzS)] at h3
      have h4 : ¬ AccPt (0 : ℝ) (𝓟 ({0} : Set ℝ)) := by
        rw [accPt_iff_nhds]
        push Not
        exact ⟨univ, univ_mem, fun y hy ↦ hy.2⟩
      exact tangentConeAt_subset_zero h4 h3
    have := hle hj
    rw [Subsingleton.elim j 0] at this
    exact this
  · have hc : ContinuousWithinAt (fun z' : ℝ × ℝ ↦ (v 0).2 - g' z'.1 * (v 0).1)
        (pullbackChart (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α.toFun z.1 ⁻¹' S ∩
          Icc α.lo α.hi ×ˢ univ) z :=
      continuousWithinAt_const.sub (((hg' z.1 hz).comp continuousWithinAt_fst
        fun y hy ↦ hy.2.1).mul continuousWithinAt_const)
    filter_upwards [eventually_mem_nhdsWithin, (continuousWithinAt_const.mul hc).eventually
      (lt_mem_nhds (mul_self_pos.2 hv))] with z' hz' h'
    rw [fderivWithin_pullbackTransition_T hα _ _ hz'.2]
    exact h'

lemma isCoorientationAlongPullback_one0 {α : PathSegment ℝ} (hα : α.lo < α.hi) (S : Set T) :
    IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S fun _ ↦ one0 :=
  fun _ _ _ ↦ ⟨⟨one0_ne_zero, fun _ ⟨j, _⟩ ↦ j.elim0⟩, fun v hv ↦
    eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
      rw [fderivWithin_pullbackTransition_T hα _ _ hz'.2]
      exact mul_self_pos.2 hv⟩

/-- The sign data along `α` for a family of functions on the line with one critical point, a
minimum, which lies at `g t` over `α t`. -/
def iiSignDataT {f ξ : T → ℝ} (α : PathSegment ℝ) (hα : α.lo < α.hi) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc α.lo α.hi, HasDerivWithinAt g (g' t) (Icc α.lo α.hi) t)
    (hg' : ContinuousOn g' (Icc α.lo α.hi))
    (hidx : ∀ x ∈ fiberwiseCriticalSet f,
      morseIndex 𝓘(ℝ, ℝ) (fiberRep f x.proj) (trivializationCoord x) = 0)
    (hcrit : ∀ p, IsCriticalLocus f p → descendingManifold ξ p ⊆ fiberwiseCriticalSet f)
    (hD : ∀ t ∈ Icc α.lo α.hi, ∀ w, (⟨α.toFun t, w⟩ : T) ∈ fiberwiseCriticalSet f → w = g t) :
    IISignData f ξ α where
  fibreOrientation := fun _ ↦ lineOrientation
  orientation := fun _ ↦ planeOrientation
  isOrientation := fun _ _ v hv ↦ eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
    rw [fderivWithin_pullbackTransition_T hα _ _ hz']
    exact hv
  orientation_iff := fun _ _ ↦ pos_planeOrientation_iff
  codimD := fun _ ↦ 1
  codimA := fun _ ↦ 0
  codimD_eq := fun p i hp hi ↦ by
    rw [codim_eq_of_index hidx hp hi]
    simp
  codimA_eq := fun q i hq hi ↦ (codim_eq_of_index hidx hq hi).symm
  coD := fun _ z ↦ slopeForm (g' z.1)
  coA := fun _ _ ↦ one0
  isCoorientationD := fun p hp ↦ isCoorientationAlongPullback_graph hα hg hg'
    fun t ht w hw ↦ hD t ht w (hcrit p hp hw)
  isCoorientationA := fun _ _ ↦ isCoorientationAlongPullback_one0 hα _
  normalised := fun t _ _ _ _ _ e u v _ _ hu _ ↦ (pos_lineOrientation_iff _).2 (by
    have h : 0 < u (0 : Fin 1) - g' t * 0 := hu
    rw [mul_zero, sub_zero] at h
    exact h)
  coorientation := fun _ _ p _ _ h ↦
    (h.2.2.2.2.2.2 (hcrit p h.2.1 h.2.2.2.2.2.1.1)).elim
  sign := fun _ ↦ 1
  sign_eq := fun _ _ _ _ _ _ p _ _ h ↦ (h.2.2.2.2.2.2 (hcrit p h.2.1 h.2.2.2.2.2.1.1)).elim
  sign_eq_one := fun _ _ _ ↦ rfl

lemma hasDerivAt_quad (b c y : ℝ) : HasDerivAt (fun w : ℝ ↦ (w - b) ^ 2 + c) (2 * (y - b)) y := by
  simpa [Function.comp_def] using
    ((hasDerivAt_pow 2 (y - b)).comp y ((hasDerivAt_id y).sub_const b)).add_const c

lemma morseIndex_quad (b c x : ℝ) : morseIndex 𝓘(ℝ) (fun w : ℝ ↦ (w - b) ^ 2 + c) x = 0 :=
  morseIndex_eq_zero (hasDerivAt_quad b c) (((hasDerivAt_id' x).sub_const b).const_mul 2)
    (by norm_num)

lemma critLocus_subset {f : T → ℝ} {p : Set T} (hp : IsCriticalLocus f p) :
    p ⊆ fiberwiseCriticalSet f := by
  obtain ⟨x, -, rfl⟩ := hp
  exact connectedComponentIn_subset _ _

/-- The families `(w - g b)² + c b` satisfy the hypotheses of `iiSignDataT`. -/
lemma morseIndex_of_quad {f : T → ℝ} {g c : ℝ → ℝ} (hf : ∀ x, f x = (x.2 - g x.proj) ^ 2 + c x.proj)
    (x : T) : morseIndex 𝓘(ℝ, ℝ) (fiberRep f x.proj) (trivializationCoord x) = 0 := by
  have e : fiberRep f x.proj = fun w : ℝ ↦ (w - g x.proj) ^ 2 + c x.proj := funext fun w ↦ hf ⟨_, w⟩
  rw [e]
  exact morseIndex_quad _ _ _

/-- The graph counting assumption holds for `f = w²`, whose critical points do not move. -/
theorem graphCounting_product : GraphCountingAssumption 𝓘(ℝ) fSq ξSq h3 η3 := by
  have hD : ∀ p, IsCriticalLocus fSq p → descendingManifold ξSq p ⊆ fiberwiseCriticalSet fSq :=
    fun p hp z hz ↦ (mem_cs_sq z).2 (mem_D_sq hp hz)
  have hS : IsCriticalLocus fSq (connectedComponentIn (fiberwiseCriticalSet fSq) (⟨0, 0⟩ : T)) :=
    ⟨_, (mem_cs_sq _).2 rfl, rfl⟩
  refine graphCounting_of (fun p hp x hx y hy ↦ ?_) (fun p q _ hp _ _ _ z hz ↦ hD p hp hz.1)
    (fun α hα ↦ ⟨iiSignDataT α hα.1 (g := fun _ ↦ 0) (g' := fun _ ↦ 0)
      (fun t _ ↦ hasDerivWithinAt_const ..) continuousOn_const
      (fun x _ ↦ morseIndex_of_quad (g := fun _ ↦ 0) (c := fun _ ↦ 0) (fun x ↦ by simp [fSq]) x) hD
      fun _ _ w hw ↦ (mem_cs_sq _).1 hw⟩)
    fun α d hI x hx y hy hxp hyp _ ↦ ?_
  · have hx' := (mem_cs_sq _).1 (critLocus_subset hp hx)
    have hy' := (mem_cs_sq _).1 (critLocus_subset hp hy)
    simp only [fSq, hx', hy']
  · obtain rfl : x = ⟨-1, 0⟩ := T_ext hxp ((mem_cs_sq x).1 hx)
    obtain rfl : y = ⟨1, 0⟩ := T_ext hyp ((mem_cs_sq y).1 hy)
    exact ⟨⟨_, hS, zeroSection_subset ⟨-1, rfl⟩, zeroSection_subset ⟨1, rfl⟩⟩,
      count_graph (g := fun _ ↦ 0) d hI (fun _ ↦ (mem_cs_sq _).2 rfl)
        (isHorizontal_σG continuous_const hS fun t ↦ zeroSection_subset ⟨t, rfl⟩)
        fun γ ↦ mem_graph_of_quad (g := fun _ ↦ 0) ξSq_eq (fun x hx ↦ (mem_cs_sq x).1 hx) γ rfl⟩

/-- The fibre function `(w - b)²`, with the diagonal as critical locus. -/
def fD : T → ℝ := fun x ↦ (x.2 - x.proj) ^ 2

/-- The fibre gradient `2 (w - b)` of `fD`. -/
def ξD : T → ℝ := fun x ↦ 2 * (x.2 - x.proj)

lemma mem_cs_D (x : T) : x ∈ fiberwiseCriticalSet fD ↔ x.2 = x.proj := by
  show fderiv ℝ (fun w : ℝ ↦ (w - x.proj) ^ 2) x.2 = 0 ↔ _
  rw [fderiv_eq_zero_iff fun y ↦ by simpa using hasDerivAt_quad x.proj 0 y]
  constructor <;> intro h <;> linarith

lemma continuous_proj' : Continuous fun x : T ↦ x.proj :=
  continuous_fst.comp (Bundle.Trivial.homeomorphProd ℝ ℝ).continuous

/-- Descending manifolds of sets in the diagonal lie in the diagonal. -/
lemma mem_D_D_of {p : Set T} (hp : ∀ y ∈ p, y.2 = y.proj) {z : T}
    (hz : z ∈ descendingManifold ξD p) : z.2 = z.proj := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := hz
  have hproj : y.proj = z.proj :=
    tendsto_nhds_unique ((continuous_proj'.tendsto y).comp hlim) tendsto_const_nhds
  have hl : Tendsto γ atBot (𝓝 z.proj) := ((hp y hy).trans hproj) ▸ snd_tendsto hlim
  have hanti : Antitone fun t ↦ (γ t - z.proj) ^ 2 :=
    antitone_of_hasDerivAt_nonpos (f' := fun t ↦ -(4 * (γ t - z.proj) ^ 2))
      (fun t ↦ (((hγ t).sub_const z.proj).pow 2).congr_deriv (by
        change ((2 : ℕ) : ℝ) * (γ t - z.proj) ^ (2 - 1) * -(2 * (γ t - z.proj)) = _
        push_cast
        ring))
      fun t ↦ by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (γ t - z.proj)]
  have hle : (γ 0 - z.proj) ^ 2 ≤ (z.proj - z.proj) ^ 2 :=
    ge_of_tendsto ((hl.sub_const z.proj).pow 2)
      ((eventually_le_atBot 0).mono fun t ht ↦ hanti ht)
  have : γ 0 = z.proj := by nlinarith [sq_nonneg (γ 0 - z.proj)]
  rw [← this]
  exact h0.symm

lemma diagonal_subset : range (fun b : ℝ ↦ (⟨b, b⟩ : T)) ⊆
    connectedComponentIn (fiberwiseCriticalSet fD) (⟨0, 0⟩ : T) :=
  (isPreconnected_range (continuous_mk'.comp
    (continuous_id.prodMk continuous_id))).subset_connectedComponentIn ⟨0, rfl⟩
    (range_subset_iff.2 fun _ ↦ (mem_cs_D _).2 rfl)

/-- The graph counting assumption holds for the family `(w - b)²`, whose minimum moves: along every
flow line `α` of `-η3` the descending manifold of the critical locus is a smooth curve, cooriented
by `dw - α' dt`. -/
theorem graphCounting_moving : GraphCountingAssumption 𝓘(ℝ) fD ξD h3 η3 := by
  have hD : ∀ p, IsCriticalLocus fD p → descendingManifold ξD p ⊆ fiberwiseCriticalSet fD :=
    fun p hp z hz ↦ (mem_cs_D z).2
      (mem_D_D_of (fun y hy ↦ (mem_cs_D y).1 (critLocus_subset hp hy)) hz)
  have hS : IsCriticalLocus fD (connectedComponentIn (fiberwiseCriticalSet fD) (⟨0, 0⟩ : T)) :=
    ⟨_, (mem_cs_D _).2 rfl, rfl⟩
  refine graphCounting_of (fun p hp x hx y hy ↦ ?_) (fun p q _ hp _ _ _ z hz ↦ hD p hp hz.1)
    (fun α hα ↦ ?_) fun α d hI x hx y hy hxp hyp _ ↦ ?_
  · have hx' := (mem_cs_D _).1 (critLocus_subset hp hx)
    have hy' := (mem_cs_D _).1 (critLocus_subset hp hy)
    simp only [fD, hx', hy', sub_self]
  · have hs : ContDiffOn ℝ ∞ α.toFun (Icc α.lo α.hi) := contMDiffOn_iff_contDiffOn.1 hα.2.2.1.1
    exact ⟨iiSignDataT α hα.1 (g := α.toFun)
      (g' := derivWithin α.toFun (Icc α.lo α.hi))
      (fun t ht ↦ ((hs.differentiableOn (by simp)) t ht).hasDerivWithinAt)
      (hs.continuousOn_derivWithin (uniqueDiffOn_Icc hα.1) (by simp))
      (fun x _ ↦ morseIndex_of_quad (g := id) (c := fun _ ↦ 0) (fun x ↦ by simp [fD]) x) hD
      fun _ _ w hw ↦ (mem_cs_D _).1 hw⟩
  · obtain rfl : x = ⟨-1, -1⟩ := T_ext hxp (((mem_cs_D x).1 hx).trans hxp)
    obtain rfl : y = ⟨1, 1⟩ := T_ext hyp (((mem_cs_D y).1 hy).trans hyp)
    exact ⟨⟨_, hS, diagonal_subset ⟨-1, rfl⟩, diagonal_subset ⟨1, rfl⟩⟩,
      count_graph (g := id) d hI (fun _ ↦ (mem_cs_D _).2 rfl)
        (isHorizontal_σG continuous_id hS fun t ↦ diagonal_subset ⟨t, rfl⟩)
        fun γ ↦ mem_graph_of_quad (by simp [ξD]) (fun x hx ↦ (mem_cs_D x).1 hx) γ rfl⟩

lemma morseIndex_fC {x : T} (hx : x ∈ fiberwiseCriticalSet fC) :
    morseIndex 𝓘(ℝ, ℝ) (fiberRep fC x.proj) (trivializationCoord x) = if x.2 = 0 then 1 else 0 := by
  show morseIndex 𝓘(ℝ) (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) x.2 = _
  rcases (mem_cs_cubic x).1 hx with h | h
  · rw [if_pos h, h, morseIndex_cubic_zero]
  · rw [if_neg (by rw [h]; norm_num), h, morseIndex_cubic_one]

/-- Fibre-critical points of the cubic of equal index lie on the same line `w = c`. -/
lemma snd_eq_of_morseIndex_eq {x y : T} (hx : x ∈ fiberwiseCriticalSet fC)
    (hy : y ∈ fiberwiseCriticalSet fC)
    (h : morseIndex 𝓘(ℝ, ℝ) (fiberRep fC x.proj) (trivializationCoord x) =
      morseIndex 𝓘(ℝ, ℝ) (fiberRep fC y.proj) (trivializationCoord y)) : x.2 = y.2 := by
  rw [morseIndex_fC hx, morseIndex_fC hy] at h
  rcases (mem_cs_cubic x).1 hx with h1 | h1 <;> rcases (mem_cs_cubic y).1 hy with h2 | h2 <;>
    simp_all

/-- The line `w = c` of `T`. -/
def lineT (c : ℝ) : Set T := {y | y.2 = c}

lemma isPreconnected_lineT (c : ℝ) : IsPreconnected (lineT c) := by
  have : lineT c = range fun b : ℝ ↦ (⟨b, c⟩ : T) := by
    ext y
    constructor
    · intro hy
      exact ⟨y.proj, T_ext rfl hy.symm⟩
    · rintro ⟨b, rfl⟩
      rfl
  rw [this]
  exact isPreconnected_range (continuous_mk'.comp (continuous_id.prodMk continuous_const))

/-- The critical loci of the cubic are the lines `w = 0` and `w = 1`. -/
lemma connectedComponentIn_fC {x : T} (hx : x ∈ fiberwiseCriticalSet fC) :
    connectedComponentIn (fiberwiseCriticalSet fC) x = lineT x.2 := by
  have hmem : ∀ z ∈ connectedComponentIn (fiberwiseCriticalSet fC) x, z.2 = 0 ∨ z.2 = 1 :=
    fun z hz ↦ (mem_cs_cubic z).1 (connectedComponentIn_subset _ _ hz)
  refine subset_antisymm (fun y hy ↦ ?_) ((isPreconnected_lineT x.2).subset_connectedComponentIn
    rfl fun y hy ↦ (mem_cs_cubic y).2 (by rw [show y.2 = x.2 from hy]; exact (mem_cs_cubic x).1 hx))
  have hpc : _root_.IsPreconnected
      ((fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fC) x) :=
    isPreconnected_connectedComponentIn.image _ continuous_snd'.continuousOn
  have hoc := hpc.ordConnected
  by_contra hne
  have hne : y.2 ≠ x.2 := hne
  have h01 : (0 : ℝ) ∈ (fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fC) x ∧
      (1 : ℝ) ∈ (fun z : T ↦ z.2) '' connectedComponentIn (fiberwiseCriticalSet fC) x := by
    have hx' := mem_connectedComponentIn hx
    rcases hmem x hx' with h1 | h1 <;> rcases hmem y hy with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · exact ⟨⟨x, hx', h1⟩, ⟨y, hy, h2⟩⟩
    · exact ⟨⟨y, hy, h2⟩, ⟨x, hx', h1⟩⟩
    · exact absurd (h2.trans h1.symm) hne
  obtain ⟨z, hz, hz2⟩ := hoc.out h01.1 h01.2 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  rcases hmem z hz with h | h <;> simp only [h] at hz2 <;> norm_num at hz2

lemma isCriticalLocus_fC {p : Set T} (hp : IsCriticalLocus fC p) :
    ∃ c, (c = 0 ∨ c = 1) ∧ p = lineT c := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact ⟨x.2, (mem_cs_cubic x).1 hx, connectedComponentIn_fC hx⟩

lemma isCriticalLocus_lineT {c : ℝ} (hc : c = 0 ∨ c = 1) : IsCriticalLocus fC (lineT c) :=
  ⟨⟨0, c⟩, (mem_cs_cubic _).2 hc, by
    rw [connectedComponentIn_fC ((mem_cs_cubic (⟨0, c⟩ : T)).2 hc)]⟩

lemma morseIndex_lineT {c : ℝ} (hc : c = 0 ∨ c = 1) {x : T} (hx : x ∈ lineT c) :
    morseIndex 𝓘(ℝ, ℝ) (fiberRep fC x.proj) (trivializationCoord x) = if c = 0 then 1 else 0 := by
  have hx' : x.2 = c := hx
  rw [morseIndex_fC ((mem_cs_cubic x).2 (hx' ▸ hc)), hx']

/-- Critical loci of the cubic of equal index are equal lines. -/
lemma lineT_eq_of_index {p q : Set T} {i : ℕ} (hp : IsCriticalLocus fC p)
    (hq : IsCriticalLocus fC q)
    (hpi : ∀ x ∈ p, morseIndex 𝓘(ℝ, ℝ) (fiberRep fC x.proj) (trivializationCoord x) = i)
    (hqi : ∀ x ∈ q, morseIndex 𝓘(ℝ, ℝ) (fiberRep fC x.proj) (trivializationCoord x) = i) :
    ∃ c, p = lineT c ∧ q = lineT c := by
  obtain ⟨c, hc, rfl⟩ := isCriticalLocus_fC hp
  obtain ⟨c', hc', rfl⟩ := isCriticalLocus_fC hq
  have h := (hpi ⟨0, c⟩ rfl).trans (hqi ⟨0, c'⟩ rfl).symm
  rw [morseIndex_lineT hc rfl, morseIndex_lineT hc' rfl] at h
  refine ⟨c, rfl, ?_⟩
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> simp_all

/-- A point of `D_p ∩ A_q` with `p`, `q` on the line `w = c` is fibre-critical: `f` decreases
along the trajectories from `f(c)` to `f(c)`, so it is constant and `ξ` vanishes. -/
lemma mem_cs_of_mem_DA {c : ℝ} {p q : Set T} (hp : p ⊆ lineT c) (hq : q ⊆ lineT c) {z : T}
    (hz : z ∈ descendingManifold ξC p ∩ ascendingManifold ξC q) :
    z ∈ fiberwiseCriticalSet fC := by
  obtain ⟨⟨γ, hγ, h0, y, hy, hlim⟩, ⟨γ', hγ', h0', y', hy', hlim'⟩⟩ := hz
  have hl : Tendsto γ atBot (𝓝 c) := (hp hy : y.2 = c) ▸ snd_tendsto hlim
  have hl' : Tendsto γ' atTop (𝓝 c) := (hq hy' : y'.2 = c) ▸ snd_tendsto hlim'
  have hf : Tendsto (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) atBot (𝓝 (c ^ 3 / 3 - c ^ 2 / 2)) :=
    ((hl.pow 3).div_const 3).sub ((hl.pow 2).div_const 2)
  have hf' : Tendsto (fun t ↦ γ' t ^ 3 / 3 - γ' t ^ 2 / 2) atTop (𝓝 (c ^ 3 / 3 - c ^ 2 / 2)) :=
    ((hl'.pow 3).div_const 3).sub ((hl'.pow 2).div_const 2)
  have h0w : γ 0 = z.2 := h0
  have h0w' : γ' 0 = z.2 := h0'
  have hup : ∀ t, γ t ^ 3 / 3 - γ t ^ 2 / 2 ≤ c ^ 3 / 3 - c ^ 2 / 2 := fun t ↦
    ge_of_tendsto hf ((eventually_le_atBot t).mono fun s hs ↦ fC_antitone hγ hs)
  have hlow : c ^ 3 / 3 - c ^ 2 / 2 ≤ γ 0 ^ 3 / 3 - γ 0 ^ 2 / 2 := by
    have := le_of_tendsto hf' ((eventually_ge_atTop 0).mono fun s hs ↦ fC_antitone hγ' hs)
    simp only [h0w'] at this
    rw [h0w]
    exact this
  have heq : ∀ t ∈ Iic (0 : ℝ), γ t ^ 3 / 3 - γ t ^ 2 / 2 = c ^ 3 / 3 - c ^ 2 / 2 := fun t ht ↦
    le_antisymm (hup t) (hlow.trans (fC_antitone hγ ht))
  have hder : HasDerivAt (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) (-(γ 0 ^ 2 - γ 0) ^ 2) 0 :=
    ((hasDerivAt_cubic (γ 0)).comp 0 (hγ 0)).congr_deriv
      (show (γ 0 ^ 2 - γ 0) * -(γ 0 ^ 2 - γ 0) = _ by ring)
  have hconst : HasDerivWithinAt (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (c ^ 3 / 3 - c ^ 2 / 2)).congr_of_mem heq
      (mem_Iic.2 le_rfl)
  have h2 := (uniqueDiffWithinAt_Iic 0).eq_deriv _ hder.hasDerivWithinAt hconst
  have h3 : γ 0 * (γ 0 - 1) = 0 := by nlinarith [sq_nonneg (γ 0 ^ 2 - γ 0)]
  refine (mem_cs_cubic z).2 ?_
  rw [← h0w]
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- No non-critical point of the cubic lies in a `D_p ∩ A_q` for critical loci of equal index. -/
lemma mem_cs_of_index {p q : Set T} {i : ℕ} (hp : IsCriticalLocus fC p)
    (hq : IsCriticalLocus fC q)
    (hpi : ∀ x ∈ p, morseIndex 𝓘(ℝ, ℝ) (fiberRep fC x.proj) (trivializationCoord x) = i)
    (hqi : ∀ x ∈ q, morseIndex 𝓘(ℝ, ℝ) (fiberRep fC x.proj) (trivializationCoord x) = i) {z : T}
    (hz : z ∈ descendingManifold ξC p ∩ ascendingManifold ξC q) :
    z ∈ fiberwiseCriticalSet fC := by
  obtain ⟨c, rfl, rfl⟩ := lineT_eq_of_index hp hq hpi hqi
  exact mem_cs_of_mem_DA subset_rfl subset_rfl hz

/-- `A_p` of the line of maxima lies in it (as `A_max_sub`, over every base point). -/
lemma mem_A_line0 {p : Set T} (hp : p ⊆ lineT 0) {z : T} (hz : z ∈ ascendingManifold ξC p) :
    z.2 = 0 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := hz
  have hl : Tendsto γ atTop (𝓝 0) := (hp hy : y.2 = 0) ▸ snd_tendsto hlim
  have h0w : γ 0 = z.2 := h0
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hf : Tendsto (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) atTop
      (𝓝 ((0 : ℝ) ^ 3 / 3 - 0 ^ 2 / 2)) := ((hl.pow 3).div_const 3).sub ((hl.pow 2).div_const 2)
  have hle : (0 : ℝ) ^ 3 / 3 - 0 ^ 2 / 2 ≤ z.2 ^ 3 / 3 - z.2 ^ 2 / 2 := by
    have := le_of_tendsto hf ((eventually_ge_atTop 0).mono fun t ht ↦ fC_antitone hγ ht)
    simp only [h0w] at this
    exact this
  by_contra hne
  have hw2 : 0 < z.2 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hw32 : 3 / 2 ≤ z.2 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hw2 (show 0 < 3 - 2 * z.2 by linarith)]
  obtain ⟨t₁, ht₁, ht₁0⟩ := ((hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨s, -, hs1⟩ := intermediate_value_Icc' ht₁0 hc.continuousOn
    (show (1 : ℝ) ∈ Icc (γ t₁) (γ 0) from ⟨ht₁.le, by rw [h0w]; linarith⟩)
  have := le_of_tendsto hf ((eventually_ge_atTop s).mono fun t ht ↦ fC_antitone hγ ht)
  simp only [hs1] at this
  norm_num at this

/-- `D_q` of the line of minima lies in it (as `D_min_sub`, over every base point). -/
lemma mem_D_line1 {p : Set T} (hp : p ⊆ lineT 1) {z : T} (hz : z ∈ descendingManifold ξC p) :
    z.2 = 1 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := hz
  have hl : Tendsto γ atBot (𝓝 1) := (hp hy : y.2 = 1) ▸ snd_tendsto hlim
  have h0w : γ 0 = z.2 := h0
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hf : Tendsto (fun t ↦ γ t ^ 3 / 3 - γ t ^ 2 / 2) atBot
      (𝓝 ((1 : ℝ) ^ 3 / 3 - 1 ^ 2 / 2)) := ((hl.pow 3).div_const 3).sub ((hl.pow 2).div_const 2)
  have hge : ∀ s, ∀ᶠ t in atBot, γ s ^ 3 / 3 - γ s ^ 2 / 2 ≤ γ t ^ 3 / 3 - γ t ^ 2 / 2 :=
    fun s ↦ (eventually_le_atBot s).mono fun t ht ↦ fC_antitone hγ ht
  have hw6 : z.2 ^ 3 / 3 - z.2 ^ 2 / 2 ≤ 1 ^ 3 / 3 - 1 ^ 2 / 2 := by
    have := ge_of_tendsto hf (hge 0)
    rwa [h0w] at this
  by_contra hne
  have hpos : 0 < (z.2 - 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  have hw1 : 2 * z.2 + 1 ≤ 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hpos h]
  obtain ⟨t₁, ht₁, ht₁0⟩ := ((hl.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (eventually_le_atBot 0)).exists
  obtain ⟨s, -, hs1⟩ := intermediate_value_Icc' ht₁0 hc.continuousOn
    (show (0 : ℝ) ∈ Icc (γ 0) (γ t₁) from ⟨by rw [h0w]; linarith, by linarith⟩)
  have := ge_of_tendsto hf (hge s)
  simp only [hs1] at this
  norm_num at this

/-- The standard `k`-forms on `α* E = ℝ × ℝ`: `1` in degree `0`, `dw` in degree `1`, `0` above. -/
def stdForm2 : (k : ℕ) → (ℝ × ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ
  | 0 => one0
  | 1 => slopeForm 0
  | _ + 2 => 0

lemma isCoorientationAlongPullback_zero {α : PathSegment ℝ} (hα : α.lo < α.hi) {k : ℕ}
    (hk : k = 0) (S : Set T) :
    IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S
      fun _ ↦ stdForm2 k := by
  subst hk
  exact isCoorientationAlongPullback_one0 hα S

lemma isCoorientationAlongPullback_one {α : PathSegment ℝ} (hα : α.lo < α.hi) {k : ℕ}
    (hk : k = 1) {S : Set T} {c : ℝ} (hS : ∀ z ∈ S, z.2 = c) :
    IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S
      fun _ ↦ stdForm2 k := by
  subst hk
  exact isCoorientationAlongPullback_graph hα (g := fun _ ↦ c) (g' := fun _ ↦ 0)
    (fun t _ ↦ hasDerivWithinAt_const ..) continuousOn_const fun t _ w hw ↦ hS _ hw

lemma stdForm2_vertical {k k' : ℕ} (e : k' = k) (u : Fin k → ℝ) :
    stdForm2 k' (fun j ↦ (0, u (Fin.cast e j))) = stdForm k u := by
  subst e
  match k' with
  | 0 => rfl
  | 1 => exact (show u 0 - 0 * 0 = u 0 by ring)
  | _ + 2 => rfl

open scoped Classical in
/-- The codimension of `D_p` in `α*E` for the cubic family: `0` for the line of maxima. -/
def codimDC (p : Set T) : ℕ := if p = lineT 0 then 0 else 1

lemma lineT_one_ne : lineT 1 ≠ lineT 0 := fun h ↦ by
  have : (⟨0, 1⟩ : T) ∈ lineT 0 := h ▸ (rfl : (⟨0, 1⟩ : T).2 = 1)
  exact one_ne_zero this

lemma codimDC_zero : codimDC (lineT 0) = 0 := if_pos rfl

lemma codimDC_one : codimDC (lineT 1) = 1 := if_neg lineT_one_ne

/-- `d` for the cubic family along a segment with `α.lo < α.hi`: `o(α*E)` constant;
`o*(D_max) = [1]`, `o*(A_max) = [dw]` (`A_max` is the line of maxima), `o*(D_min) = [dw]`
(`D_min` is the line of minima), `o*(A_min) = [1]`; no i/i points. -/
def iiSignDataC (α : PathSegment ℝ) (hα : α.lo < α.hi) : IISignData fC ξC α where
  fibreOrientation := fun _ ↦ lineOrientation
  orientation := fun _ ↦ planeOrientation
  isOrientation := fun _ _ v hv ↦ eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
    rw [fderivWithin_pullbackTransition_T hα _ _ hz']
    exact hv
  orientation_iff := fun _ _ ↦ pos_planeOrientation_iff
  codimD := codimDC
  codimA := fun p ↦ 1 - codimDC p
  codimD_eq := fun p i hp hi ↦ by
    obtain ⟨c, hc, rfl⟩ := isCriticalLocus_fC hp
    have h := hi ⟨0, c⟩ rfl
    rw [morseIndex_lineT hc rfl] at h
    rcases hc with rfl | rfl
    · rw [codimDC_zero, ← h]
      simp
    · rw [codimDC_one, ← h]
      simp
  codimA_eq := fun q i hq hi ↦ by
    obtain ⟨c, hc, rfl⟩ := isCriticalLocus_fC hq
    have h := hi ⟨0, c⟩ rfl
    rw [morseIndex_lineT hc rfl] at h
    rcases hc with rfl | rfl
    · rw [codimDC_zero, ← h]
      simp
    · rw [codimDC_one, ← h]
      simp
  coD := fun p _ ↦ stdForm2 (codimDC p)
  coA := fun q _ ↦ stdForm2 (1 - codimDC q)
  isCoorientationD := fun p hp ↦ by
    obtain ⟨c, hc, rfl⟩ := isCriticalLocus_fC hp
    rcases hc with rfl | rfl
    · exact isCoorientationAlongPullback_zero hα codimDC_zero _
    · exact isCoorientationAlongPullback_one hα codimDC_one fun z hz ↦ mem_D_line1 subset_rfl hz
  isCoorientationA := fun q hq ↦ by
    obtain ⟨c, hc, rfl⟩ := isCriticalLocus_fC hq
    rcases hc with rfl | rfl
    · exact isCoorientationAlongPullback_one hα (by rw [codimDC_zero])
        fun z hz ↦ mem_A_line0 subset_rfl hz
    · exact isCoorientationAlongPullback_zero hα (by rw [codimDC_one]) _
  normalised := fun t _ p hp w _ e u v _ _ hu hv ↦ by
    refine pos_lineOrientation_append e ?_ u v ((stdForm2_vertical rfl u).symm ▸ hu)
      ((stdForm2_vertical rfl v).symm ▸ hv)
    obtain ⟨c, hc, rfl⟩ := isCriticalLocus_fC hp
    rcases hc with rfl | rfl
    · exact .inl ⟨codimDC_zero, congrArg (1 - ·) codimDC_zero⟩
    · exact .inr ⟨codimDC_one, congrArg (1 - ·) codimDC_one⟩
  coorientation := fun _ _ _ _ _ h ↦
    (h.2.2.2.2.2.2 (mem_cs_of_index h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1)).elim
  sign := fun _ ↦ 1
  sign_eq := fun _ _ _ _ _ _ _ _ _ h ↦
    (h.2.2.2.2.2.2 (mem_cs_of_index h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1)).elim
  sign_eq_one := fun _ _ _ ↦ rfl

/-- The choices behind the signs exist for the family of cubics that does not change, over each
path. -/
theorem nonempty_iiSignData {α : PathSegment ℝ} (hα : α.lo < α.hi) :
    Nonempty (IISignData fC ξC α) :=
  ⟨iiSignDataC α hα⟩

lemma flowLine_fC_antitone {σ : PathSegment T} (hσ : σ.IsFlowLine ξC) :
    AntitoneOn (fun t ↦ fC (σ.toFun t)) (Icc σ.lo σ.hi) := by
  obtain ⟨⟨⟨-, hc, -⟩, -⟩, -, hd⟩ := hσ
  have hw : ContinuousOn (fun t ↦ (σ.toFun t).2) (Icc σ.lo σ.hi) :=
    continuous_snd'.comp_continuousOn hc
  have hcw : ContinuousOn (fun t ↦ fC (σ.toFun t)) (Icc σ.lo σ.hi) :=
    ((hw.pow 3).div_const 3).sub ((hw.pow 2).div_const 2)
  have hder : ∀ t ∈ Ioo σ.lo σ.hi, ∃ C : ℝ, 0 < C ∧ HasDerivAt (fun t ↦ fC (σ.toFun t))
      (((σ.toFun t).2 ^ 2 - (σ.toFun t).2) * -(C * ((σ.toFun t).2 ^ 2 - (σ.toFun t).2))) t := by
    intro t ht
    obtain ⟨C, hC, hD⟩ := hd t ht
    have hD' : HasDerivAt (fun t ↦ (σ.toFun t).2)
        (-(C * ((σ.toFun t).2 ^ 2 - (σ.toFun t).2))) t := hD
    exact ⟨C, hC, (hasDerivAt_cubic _).comp t hD'⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcw ?_ ?_ <;> rw [interior_Icc]
  · intro t ht
    obtain ⟨C, -, hD⟩ := hder t ht
    exact hD.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨C, hC, hD⟩ := hder t ht
    rw [hD.deriv]
    nlinarith [mul_nonneg hC.le (sq_nonneg ((σ.toFun t).2 ^ 2 - (σ.toFun t).2))]

lemma horiz_level_fC {σ : PathSegment T} (hσ : σ.IsHorizontal fC) :
    ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).2 = (σ.toFun σ.lo).2 := by
  obtain ⟨⟨hle, -, -⟩, p, hp, hmap⟩ := hσ
  obtain ⟨c, -, rfl⟩ := isCriticalLocus_fC hp
  intro t ht
  rw [show (σ.toFun t).2 = c from hmap ht, show (σ.toFun σ.lo).2 = c from hmap ⟨le_rfl, hle⟩]

lemma seg_bounds_fC {x y : T} (γ : ZPath 𝓘(ℝ) fC ξC hh ηh x y) (i : Fin γ.n) :
    ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi,
      fC ((γ.seg i).toFun (γ.seg i).hi) ≤ fC ((γ.seg i).toFun t) ∧
        fC ((γ.seg i).toFun t) ≤ fC ((γ.seg i).toFun (γ.seg i).lo) := by
  intro t ht
  have hle := ht.1.trans ht.2
  cases hv : γ.vertical i
  · have hH := (γ.horizontal i hv).1
    have e : ∀ s ∈ Icc (γ.seg i).lo (γ.seg i).hi,
        fC ((γ.seg i).toFun s) = fC ((γ.seg i).toFun (γ.seg i).lo) := fun s hs ↦ by
      unfold fC
      rw [horiz_level_fC hH s hs]
    rw [e t ht, e _ ⟨hle, le_rfl⟩]
    exact ⟨le_rfl, le_rfl⟩
  · have ha := flowLine_fC_antitone (γ.flowLine i hv).1
    exact ⟨ha ht ⟨hle, le_rfl⟩ ht.2, ha ⟨le_rfl, hle⟩ ht ht.1⟩

lemma fC_seg_le {x y : T} (γ : ZPath 𝓘(ℝ) fC ξC hh ηh x y) :
    ∀ m (hm : m < γ.n), fC ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).lo) ≤ fC x
  | 0, hm => by rw [γ.start ⟨0, hm⟩ rfl]
  | m + 1, hm => by
    rw [← γ.chain ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl]
    have hle := (seg_isEmbedding γ ⟨m, by omega⟩).1
    exact (seg_bounds_fC γ _ _ ⟨hle, le_rfl⟩).2.trans (fC_seg_le γ m (by omega))

lemma le_fC_seg {x y : T} (γ : ZPath 𝓘(ℝ) fC ξC hh ηh x y) :
    ∀ k m (hm : m < γ.n), m + k + 1 = γ.n →
      fC y ≤ fC ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).hi)
  | 0, m, hm, hk => by rw [γ.finish ⟨m, hm⟩ (by simpa using hk)]
  | k + 1, m, hm, hk => by
    rw [γ.chain ⟨m, hm⟩ ⟨m + 1, by omega⟩ rfl]
    have hle := (seg_isEmbedding γ ⟨m + 1, by omega⟩).1
    exact (le_fC_seg γ k (m + 1) (by omega) (by omega)).trans
      (seg_bounds_fC γ _ _ ⟨hle, le_rfl⟩).2

/-- Along a Z-path of the cubic between points of equal `f`, `f` is constant. -/
lemma fC_seg_eq {x y : T} (γ : ZPath 𝓘(ℝ) fC ξC hh ηh x y) (hxy : fC y = fC x) (i : Fin γ.n) :
    ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi, fC ((γ.seg i).toFun t) = fC x := by
  intro t ht
  have hb := seg_bounds_fC γ i t ht
  have h1 := fC_seg_le γ i.1 i.2
  have h2 := le_fC_seg γ (γ.n - 1 - i.1) i.1 i.2 (by omega)
  refine le_antisymm (hb.2.trans h1) ?_
  rw [← hxy]
  exact h2.trans hb.1

lemma cubic_roots {c v : ℝ} (hc : c = 0 ∨ c = 1)
    (h : v ^ 3 / 3 - v ^ 2 / 2 = c ^ 3 / 3 - c ^ 2 / 2) : v = c ∨ v = 3 / 2 - 2 * c := by
  rcases hc with rfl | rfl
  · have : v ^ 2 * (2 * v - 3) = 0 := by linear_combination 6 * h
    rcases mul_eq_zero.1 this with h' | h'
    · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h')
    · exact Or.inr (by linarith)
  · have : (v - 1) ^ 2 * (2 * v + 1) = 0 := by linear_combination 6 * h
    rcases mul_eq_zero.1 this with h' | h'
    · exact Or.inl (by linarith [pow_eq_zero_iff two_ne_zero |>.1 h'])
    · exact Or.inr (by linarith)

lemma cubic_mid {c : ℝ} (hc : c = 0 ∨ c = 1) :
    ((c + (3 / 2 - 2 * c)) / 2) ^ 3 / 3 - ((c + (3 / 2 - 2 * c)) / 2) ^ 2 / 2 ≠
      c ^ 3 / 3 - c ^ 2 / 2 := by
  rcases hc with rfl | rfl <;> norm_num

/-- An embedded segment starting at `w = c` whose points have `w ∈ {c, r}`, never the midpoint,
stays at `w = c`. -/
lemma seg_level {σ : PathSegment T} (hσ : σ.IsEmbedding) {c r : ℝ}
    (h0 : (σ.toFun σ.lo).2 = c)
    (hroot : ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).2 = c ∨ (σ.toFun t).2 = r)
    (hmid : ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).2 ≠ (c + r) / 2) :
    ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).2 = c := by
  intro t ht
  refine (hroot t ht).resolve_right fun hr ↦ ?_
  have hsub : Icc σ.lo t ⊆ Icc σ.lo σ.hi := Icc_subset_Icc le_rfl ht.2
  have hc : ContinuousOn (fun s ↦ (σ.toFun s).2) (Icc σ.lo t) :=
    (continuous_snd'.comp_continuousOn hσ.2.1).mono hsub
  have key : (c + r) / 2 ∈ (fun s ↦ (σ.toFun s).2) '' Icc σ.lo t := by
    rcases le_total c r with h | h
    · exact intermediate_value_Icc ht.1 hc ⟨by rw [h0]; linarith,
        by rw [hr]; linarith⟩
    · exact intermediate_value_Icc' ht.1 hc ⟨by rw [hr]; linarith,
        by rw [h0]; linarith⟩
  obtain ⟨s, hs, hs'⟩ := key
  exact hmid s (hsub hs) hs'

/-- Every Z-path of the cubic between two points of the line `w = c` of critical points stays on
that line. -/
lemma level_fC {x y : T} {c : ℝ} (hc : c = 0 ∨ c = 1) (hx : x.2 = c) (hy : y.2 = c)
    (γ : ZPath 𝓘(ℝ) fC ξC hh ηh x y) :
    ∀ i, ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi, ((γ.seg i).toFun t).2 = c := by
  have hxy : fC y = fC x := by simp only [fC, hx, hy]
  have hfx : fC x = c ^ 3 / 3 - c ^ 2 / 2 := by simp only [fC, hx]
  have hseg : ∀ i : Fin γ.n, ((γ.seg i).toFun (γ.seg i).lo).2 = c →
      ∀ t ∈ Icc (γ.seg i).lo (γ.seg i).hi, ((γ.seg i).toFun t).2 = c := fun i h0 ↦
    seg_level (seg_isEmbedding γ i) (r := 3 / 2 - 2 * c) h0
      (fun t ht ↦ cubic_roots hc ((fC_seg_eq γ hxy i t ht).trans hfx))
      fun t ht he ↦ cubic_mid hc (by
        have := (fC_seg_eq γ hxy i t ht).trans hfx
        unfold fC at this
        rwa [he] at this)
  have hlo : ∀ m (hm : m < γ.n), ((γ.seg ⟨m, hm⟩).toFun (γ.seg ⟨m, hm⟩).lo).2 = c := by
    intro m
    induction m with
    | zero => intro hm; rw [γ.start ⟨0, hm⟩ rfl]; exact hx
    | succ m ih =>
      intro hm
      rw [← γ.chain ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl]
      exact hseg _ (ih (by omega)) _ ⟨(seg_isEmbedding γ _).1, le_rfl⟩
  exact fun i ↦ hseg i (hlo i.1 i.2)

/-- Over a path that passes over `[-1, 1]` there is one Z-path between the points of one critical
locus of the cubic. -/
lemma count_cubic {c : ℝ} (hc : c = 0 ∨ c = 1) {α : PathSegment ℝ} (d : IISignData fC ξC α)
    (hI : Icc (-1) 1 ⊆ α.toFun '' Icc α.lo α.hi) :
    ZPath.count 𝓘(ℝ) fC ξC h3 η3 α d ⟨-1, c⟩ ⟨1, c⟩ = 1 :=
  count_graph (g := fun _ ↦ c) d hI (fun _ ↦ (mem_cs_cubic _).2 hc)
    (isHorizontal_σG continuous_const (isCriticalLocus_lineT hc) fun _ ↦ rfl)
    (level_fC hc rfl rfl)

/-- The graph counting assumption holds for the cubic family `w³/3 - w²/2`, which has a maximum and
a minimum in each fibre: a Z-path over a flow line of `-η3` between two points of one critical locus
stays on it. -/
theorem graphCounting_cubic : GraphCountingAssumption 𝓘(ℝ) fC ξC h3 η3 := by
  refine graphCounting_of (fun p hp x hx y hy ↦ ?_)
    (fun p q i hp hq hpi hqi z hz ↦ mem_cs_of_index hp hq hpi hqi hz)
    (fun α hα ↦ ⟨iiSignDataC α hα.1⟩) fun α d hI x hx y hy hxp hyp hxy ↦ ?_
  · obtain ⟨c, -, rfl⟩ := isCriticalLocus_fC hp
    unfold fC
    rw [show x.2 = c from hx, show y.2 = c from hy]
  · obtain ⟨c, hcx⟩ : ∃ c : ℝ, x.2 = c := ⟨_, rfl⟩
    have hc : c = 0 ∨ c = 1 := hcx ▸ (mem_cs_cubic x).1 hx
    obtain rfl : x = ⟨-1, c⟩ := T_ext hxp hcx
    obtain rfl : y = ⟨1, c⟩ := T_ext hyp ((snd_eq_of_morseIndex_eq hx hy hxy).symm.trans hcx)
    exact ⟨⟨lineT c, isCriticalLocus_lineT hc, rfl, rfl⟩, count_cubic hc d hI⟩

/-- The sum of two cubics on each fibre `ℝ²`. -/
def fCC : T2 → ℝ := fun z ↦
  (z.2 0 ^ 3 / 3 - z.2 0 ^ 2 / 2) + (z.2 1 ^ 3 / 3 - z.2 1 ^ 2 / 2)

/-- The gradient of `fCC`. -/
def ξCC : T2 → Fin 2 → ℝ := fun z ↦ ![z.2 0 ^ 2 - z.2 0, z.2 1 ^ 2 - z.2 1]

lemma isVerticalTrajectory_CC {γ : ℝ → Fin 2 → ℝ} :
    IsVerticalTrajectory ξCC (0 : ℝ) γ ↔ ∀ i, IsVerticalTrajectory ξC (0 : ℝ) fun t ↦ γ t i := by
  constructor
  · intro h i t
    refine (hasDerivAt_pi.1 (h t) i).congr_deriv ?_
    fin_cases i <;> simp [fiberPoint_T2, ξCC, ξC, fiberPoint]
  · intro h t
    refine hasDerivAt_pi.2 fun i ↦ (h i t).congr_deriv ?_
    fin_cases i <;> simp [fiberPoint_T2, ξCC, ξC, fiberPoint]

lemma tendsto_CC {l : Filter ℝ} {γ : ℝ → Fin 2 → ℝ} {c : Fin 2 → ℝ} :
    Tendsto (fun t ↦ fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) 0 (γ t)) l (𝓝 (⟨0, c⟩ : T2)) ↔
      ∀ i, Tendsto (fun t ↦ fiberPoint (E := Bundle.Trivial ℝ ℝ) 0 (γ t i)) l
        (𝓝 (⟨0, c i⟩ : T)) :=
  ⟨fun h i ↦ continuous_mk'.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_pi_nhds.1 ((continuous_snd2.tendsto _).comp h) i)),
    fun h ↦ tendsto_mk2 (snd_tendsto (h 0)) (snd_tendsto (h 1))⟩

/-- The descending manifolds of `fCC` are products of those of the cubic. -/
lemma mem_D_CC {v c : Fin 2 → ℝ} : (⟨0, v⟩ : T2) ∈ descendingManifold ξCC {(⟨0, c⟩ : T2)} ↔
    ∀ i, (⟨0, v i⟩ : T) ∈ descendingManifold ξC {(⟨0, c i⟩ : T)} := by
  constructor
  · rintro ⟨γ, hγ, h0, y, rfl, hlim⟩ i
    exact ⟨fun t ↦ γ t i, isVerticalTrajectory_CC.1 hγ i, congrFun h0 i, _, rfl,
      tendsto_CC.1 hlim i⟩
  · intro h
    choose γ hγ h0 y hy hlim using h
    exact ⟨fun t i ↦ γ i t, isVerticalTrajectory_CC.2 hγ, funext h0, _, rfl,
      tendsto_CC.2 fun i ↦ by rw [← mem_singleton_iff.1 (hy i)]; exact hlim i⟩

/-- The ascending manifolds of `fCC` are products of those of the cubic. -/
lemma mem_A_CC {v c : Fin 2 → ℝ} : (⟨0, v⟩ : T2) ∈ ascendingManifold ξCC {(⟨0, c⟩ : T2)} ↔
    ∀ i, (⟨0, v i⟩ : T) ∈ ascendingManifold ξC {(⟨0, c i⟩ : T)} := by
  constructor
  · rintro ⟨γ, hγ, h0, y, rfl, hlim⟩ i
    exact ⟨fun t ↦ γ t i, isVerticalTrajectory_CC.1 hγ i, congrFun h0 i, _, rfl,
      tendsto_CC.1 hlim i⟩
  · intro h
    choose γ hγ h0 y hy hlim using h
    exact ⟨fun t i ↦ γ i t, isVerticalTrajectory_CC.2 hγ, funext h0, _, rfl,
      tendsto_CC.2 fun i ↦ by rw [← mem_singleton_iff.1 (hy i)]; exact hlim i⟩

lemma mem_DA_C_self {c : ℝ} (hc : c = 0 ∨ c = 1) :
    (⟨0, c⟩ : T) ∈ descendingManifold ξC {(⟨0, c⟩ : T)} ∩ ascendingManifold ξC {(⟨0, c⟩ : T)} := by
  have h : IsVerticalTrajectory ξC (0 : ℝ) fun _ ↦ c := fun t ↦
    (hasDerivAt_const t c).congr_deriv (by rcases hc with rfl | rfl <;> simp [ξC, fiberPoint])
  exact ⟨⟨_, h, rfl, _, rfl, tendsto_const_nhds⟩, ⟨_, h, rfl, _, rfl, tendsto_const_nhds⟩⟩

lemma mem_D_C {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    (⟨0, w⟩ : T) ∈ descendingManifold ξC {(⟨0, 0⟩ : T)} := by
  rcases h0.eq_or_lt with rfl | h0
  · exact (mem_DA_C_self (.inl rfl)).1
  · obtain ⟨s, rfl⟩ : w ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact ⟨h0, h1⟩
    exact sigmoid_mem_D 0 s rfl

lemma mem_A_C {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1) :
    (⟨0, w⟩ : T) ∈ ascendingManifold ξC {(⟨0, 1⟩ : T)} := by
  rcases h1.eq_or_lt with rfl | h1
  · exact (mem_DA_C_self (.inr rfl)).2
  · obtain ⟨s, rfl⟩ : w ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact ⟨h0, h1⟩
    exact sigmoid_mem_A 0 s rfl

lemma hasFDerivAt_CC (w : Fin 2 → ℝ) : HasFDerivAt
    (fun w : Fin 2 → ℝ ↦ (w 0 ^ 3 / 3 - w 0 ^ 2 / 2) + (w 1 ^ 3 / 3 - w 1 ^ 2 / 2))
    ((w 0 ^ 2 - w 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      (w 1 ^ 2 - w 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) w := by
  have h (i : Fin 2) : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w i ^ 3 / 3 - w i ^ 2 / 2)
      ((w i ^ 2 - w i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) w :=
    HasDerivAt.comp_hasFDerivAt (f := fun w : Fin 2 → ℝ ↦ w i) w (hasDerivAt_cubic (w i))
      (hasFDerivAt_apply (𝕜 := ℝ) i w)
  exact (h 0).fun_add (h 1)

lemma mem_cs_CC (x : T2) : x ∈ fiberwiseCriticalSet fCC ↔ ∀ i, x.2 i = 0 ∨ x.2 i = 1 := by
  show fderiv ℝ (fun w : Fin 2 → ℝ ↦
      (w 0 ^ 3 / 3 - w 0 ^ 2 / 2) + (w 1 ^ 3 / 3 - w 1 ^ 2 / 2)) x.2 = 0 ↔ _
  rw [(hasFDerivAt_CC _).fderiv]
  have key : ∀ t : ℝ, t ^ 2 - t = 0 ↔ t = 0 ∨ t = 1 := fun t ↦ by
    rw [show t ^ 2 - t = t * (t - 1) by ring, mul_eq_zero, sub_eq_zero]
  constructor
  · intro h
    refine Fin.forall_fin_two.2 ⟨(key _).1 ?_, (key _).1 ?_⟩
    · simpa using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L ![1, 0]) h
    · simpa using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L ![0, 1]) h
  · intro h
    rw [(key _).2 (h 0), (key _).2 (h 1), zero_smul, zero_smul, add_zero]

lemma hessian_CC (c v : Fin 2 → ℝ) :
    secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) c v v =
      ∑ i, (2 * c i - 1) * v i ^ 2 := by
  have e : secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) c =
      fderiv ℝ (fderiv ℝ fun w : Fin 2 → ℝ ↦
        (w 0 ^ 3 / 3 - w 0 ^ 2 / 2) + (w 1 ^ 3 / 3 - w 1 ^ 2 / 2)) c := by
    simp only [secondDerivInChart, extChartAt_model_space_eq_id]
    rfl
  have h (i : Fin 2) : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (w i ^ 2 - w i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
      (((2 * c i - 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)) c := by
    have h' : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w i ^ 2 - w i)
        ((2 * c i - 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) c :=
      HasDerivAt.comp_hasFDerivAt (f := fun w : Fin 2 → ℝ ↦ w i) c
        (((hasDerivAt_pow 2 (c i)).sub (hasDerivAt_id' (c i))).congr_deriv (by push_cast; ring))
        (hasFDerivAt_apply (𝕜 := ℝ) i c)
    exact h'.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
  rw [e, funext fun w ↦ (hasFDerivAt_CC w).fderiv, ((h 0).fun_add (h 1)).fderiv]
  simp
  ring

/-- The index of `fCC` at a critical point `c` is the number of the coordinates `0` of `c`. -/
lemma morseIndex_CC {c : Fin 2 → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) c = Fintype.card {i // c i = 0} := by
  refine IsGreatest.csSup_eq ⟨⟨LinearMap.range (Function.ExtendByZero.linearMap ℝ
    (Subtype.val : {i // c i = 0} → Fin 2)), ?_, ?_⟩, ?_⟩
  · rw [LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card]
    intro v w h
    funext i
    simpa [Subtype.val_injective.extend_apply] using congrFun h i
  · rintro w ⟨u, rfl⟩ hw
    set w := Function.ExtendByZero.linearMap ℝ (Subtype.val : {i // c i = 0} → Fin 2) u
    have h (i : Fin 2) : (2 * c i - 1) * w i ^ 2 = -w i ^ 2 := by
      rcases hc i with h | h
      · rw [h]; ring
      · have : w i = 0 := Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ by
          have := j.2
          rw [hj, h] at this
          exact one_ne_zero this
        rw [this]; ring
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    rw [hessian_CC, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_neg_distrib, neg_lt_zero]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_iff.2 hi⟩
  · rintro n ⟨V, rfl, hV⟩
    have hinj : Function.Injective ((LinearMap.funLeft ℝ ℝ
        (Subtype.val : {i // c i = 0} → Fin 2)).domRestrict V) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hne
      refine (hV v v.2 fun h ↦ hne (Subtype.ext h)).not_ge ?_
      rw [hessian_CC]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rcases hc i with h | h
      · have : (v : Fin 2 → ℝ) i = 0 := congrFun hv ⟨i, h⟩
        rw [this]; simp
      · rw [h]; nlinarith [sq_nonneg ((v : Fin 2 → ℝ) i)]
    simpa using LinearMap.finrank_le_finrank_of_injective hinj

lemma proj_eq_of_mem_D {b : T2} {c : Fin 2 → ℝ}
    (hb : b ∈ descendingManifold ξCC {(⟨0, c⟩ : T2)}) : b.proj = 0 := by
  obtain ⟨γ, -, -, y, rfl, hlim⟩ := hb
  exact tendsto_nhds_unique tendsto_const_nhds ((continuous_proj2.tendsto _).comp hlim)

/-- The forms `1`, `ℓ`, `dx ∧ dy` and `0` on the plane. -/
def formCC (ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) : (k : ℕ) → (Fin 2 → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ
  | 0 => AlternatingMap.constOfIsEmpty ℝ (Fin 2 → ℝ) (Fin 0) 1
  | 1 => form1 ℓ
  | 2 => Matrix.detRowAlternating
  | _ + 3 => 0

lemma span_tangentCone_le_ker {ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ} {S : Set (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    {c : ℝ} (hz : z ∈ S) (hc : ∀ w ∈ S, ℓ w = c) :
    Submodule.span ℝ (tangentConeAt ℝ S z) ≤ LinearMap.ker ℓ :=
  Submodule.span_le.2 fun _ hx ↦ deriv_eq_zero_of_mem_tangentCone univ_mem hz
    (g := fun w ↦ ℓ w - c) (ℓ.toContinuousLinearMap.hasFDerivAt.sub_const c)
    (fun w hw ↦ sub_eq_zero.2 (hc w hw.1)) hx

lemma isCoorientationAlong_formCC {ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ} {k : ℕ} {S : Set (Fin 2 → ℝ)}
    (h : k = 0 ∨ (k = 1 ∧ ℓ ≠ 0 ∧ ∃ c, ∀ w ∈ S, ℓ w = c) ∨ (k = 2 ∧ ∃ c, S ⊆ {c})) :
    IsCoorientationAlong S fun _ ↦ formCC ℓ k := by
  refine fun z hz ↦ ⟨?_, fun v hv ↦ Eventually.of_forall fun _ ↦ mul_self_pos.2 hv⟩
  rcases h with rfl | ⟨rfl, hℓ, c, hc⟩ | ⟨rfl, c, hc⟩
  · refine ⟨fun h ↦ ?_, fun v ⟨j, _⟩ ↦ j.elim0⟩
    simpa [formCC] using congrArg (fun φ : (Fin 2 → ℝ) [⋀^Fin 0]→ₗ[ℝ] ℝ ↦ φ Fin.elim0) h
  · refine ⟨fun h ↦ hℓ (LinearMap.ext fun v ↦ congrArg
      (fun φ : (Fin 2 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ ↦ φ fun _ ↦ v) h), fun v ⟨j, hj⟩ ↦ ?_⟩
    rw [Subsingleton.elim j 0] at hj
    exact span_tangentCone_le_ker hz hc hj
  · refine ⟨fun h ↦ ?_, fun v ⟨j, hj⟩ ↦ ?_⟩
    · have := (Matrix.det_fin_two _).symm.trans (congrArg
        (fun φ : (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ φ ![![1, 0], ![0, 1]]) h)
      simp at this
    · have hacc : ¬ AccPt z (𝓟 S) := by
        rw [accPt_iff_nhds]
        push Not
        exact ⟨univ, univ_mem, fun y hy ↦ (hc hy.2).trans (hc hz).symm⟩
      have hle : Submodule.span ℝ (tangentConeAt ℝ S z) ≤ ⊥ :=
        Submodule.span_le.2 fun x hx ↦ by simpa using tangentConeAt_subset_zero hacc hx
      exact AlternatingMap.map_coord_zero _ j ((Submodule.mem_bot ℝ).1 (hle hj))

lemma pos_oR2_append {k i : ℕ} (h : k + i = Module.finrank ℝ (Fin 2 → ℝ))
    {ℓ ℓ' : (Fin 2 → ℝ) →ₗ[ℝ] ℝ} (u : Fin k → Fin 2 → ℝ) (v : Fin i → Fin 2 → ℝ)
    (hu : 0 < formCC ℓ k u) (hv : 0 < formCC ℓ' i v)
    (hki : (k = 0 ∧ i = 2) ∨ (k = 2 ∧ i = 0) ∨ (k = 1 ∧ i = 1 ∧ ∀ j j', 0 < ℓ (u j) →
      0 < ℓ' (v j') → 0 < u j 0 * v j' 1 - u j 1 * v j' 0)) :
    0 < oR2.someVector (Fin.append u v ∘ Fin.cast h.symm) := by
  refine sign_eq_one_iff.1 ?_
  rw [oR2, sign_someVector, vol2_apply, sign_eq_one_iff]
  rcases hki with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, huv⟩
  · refine hv.trans_eq (congrArg Matrix.det ?_)
    ext i j
    fin_cases i <;> simp [Fin.append, Fin.addCases]
  · refine hu.trans_eq (congrArg Matrix.det ?_)
    ext i j
    fin_cases i <;> simp [Fin.append, Fin.addCases]
  · rw [Matrix.det_fin_two]
    exact (huv 0 0 hu hv).trans_eq (by simp [Fin.append, Fin.addCases])

/-- The coorienting covector of a descending manifold of dimension one. -/
def ℓDCC (p : T2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := if p.2 0 = 0 then LinearMap.proj 1 else LinearMap.proj 0

/-- The coorienting covector of an ascending manifold of dimension one. -/
def ℓACC (p : T2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := if p.2 0 = 0 then -LinearMap.proj 0 else LinearMap.proj 1

lemma card_CC (a b : ℝ) :
    Fintype.card {i // ![a, b] i = 0} = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  rfl

lemma D_CC_eq {c w : Fin 2 → ℝ} {i : Fin 2}
    (hw : (⟨0, w⟩ : T2) ∈ descendingManifold ξCC {(⟨0, c⟩ : T2)}) (hi : c i = 1) : w i = 1 :=
  D_min_sub _ (hi ▸ mem_D_CC.1 hw i)

lemma A_CC_eq {c w : Fin 2 → ℝ} {i : Fin 2}
    (hw : (⟨0, w⟩ : T2) ∈ ascendingManifold ξCC {(⟨0, c⟩ : T2)}) (hi : c i = 0) : w i = 0 :=
  A_max_sub _ (hi ▸ mem_A_CC.1 hw i)

lemma mem_crit_CC {x : T2} : (x.proj = 0 ∧ x ∈ fiberwiseCriticalSet fCC) ↔
    x = ⟨0, ![0, 0]⟩ ∨ x = ⟨0, ![0, 1]⟩ ∨ x = ⟨0, ![1, 0]⟩ ∨ x = ⟨0, ![1, 1]⟩ := by
  rw [mem_cs_CC, Fin.forall_fin_two]
  constructor
  · obtain ⟨b, v⟩ := x
    rintro ⟨rfl, h0, h1⟩
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    simp only at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [hv, h0, h1] <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp

lemma linearIndependent_two' {V : Type*} [AddCommGroup V] [Module ℝ V] (u₁ u₂ : V)
    (h : ∀ a b : ℝ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0) :
    LinearIndependent ℝ (Fin.append (Fin.append (Fin.elim0 : Fin 0 → V) fun _ : Fin 1 ↦ u₁)
      fun _ : Fin 1 ↦ u₂) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.univ_unique,
    Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hg
  obtain ⟨h1, h2⟩ := h _ _ hg
  intro i
  refine Fin.addCases (fun j ↦ Fin.addCases (fun k ↦ k.elim0) (fun k ↦ ?_) j) (fun k ↦ ?_) i <;>
    rw [Subsingleton.elim k default] <;> assumption

/-- Adapted frames at a trajectory point `b` of `fCC` where one of the two manifolds is open. -/
lemma nonempty_trajectoryCoorientationCC {b p q : T2} {ℓ ℓ' : (Fin 2 → ℝ) →ₗ[ℝ] ℝ} {k i : ℕ}
    (hbpq : b ∈ descendingManifold ξCC {p} ∩ ascendingManifold ξCC {q})
    {V W : Submodule ℝ (Fin 2 → ℝ)} (e : Fin 2 → ℝ) (hξ : ξCC b ≠ 0)
    (hV : V = Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ))
      0 w ∈ descendingManifold ξCC {p}} (trivializationCoord b)))
    (hW : W = Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ))
      0 w ∈ ascendingManifold ξCC {q}} (trivializationCoord b)))
    (h : (k = 0 ∧ i = 1 ∧ 0 < ℓ' e ∧ V = ⊤ ∧ W = LinearMap.ker ℓ' ∧ ℓ' (ξCC b) = 0) ∨
      (k = 1 ∧ i = 0 ∧ 0 < ℓ e ∧ V = LinearMap.ker ℓ ∧ W = ⊤ ∧ ℓ (ξCC b) = 0)) :
    Nonempty (TrajectoryCoorientation ξCC 0 b {p} {q} (formCC ℓ k) (formCC ℓ' i)) := by
  have key (m : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (he : 0 < m e) (hm : m (ξCC b) = 0) (x y : ℝ)
      (hxy : x • e + y • -ξCC b = 0) : x = 0 ∧ y = 0 := by
    have hx : x = 0 := by simpa [hm, he.ne'] using congrArg m hxy
    refine ⟨hx, ?_⟩
    rw [hx, zero_smul, zero_add, smul_eq_zero] at hxy
    exact hxy.resolve_right (neg_ne_zero.2 hξ)
  rcases h with ⟨rfl, rfl, he, hV', hW', hb⟩ | ⟨rfl, rfl, he, hV', hW', hb⟩
  · exact ⟨{
      normalD := Fin.elim0
      normalA := fun _ ↦ e
      mem := hbpq
      complD := by rw [← hV, hV', range_eq_empty, Submodule.span_empty]; exact isCompl_bot_top
      complA := by rw [← hW, hW', range_const]; exact isCompl_span_ker _ _ he.ne'
      adaptedD := fun j ↦ j.elim0
      adaptedA := fun j ↦ by rw [← hV, hV']; exact Submodule.mem_top
      posD := by simp [formCC]
      posA := he
      finrank_eq := by simp
      linearIndependent := linearIndependent_two' _ _ (key ℓ' he hb) }⟩
  · exact ⟨{
      normalD := fun _ ↦ e
      normalA := Fin.elim0
      mem := hbpq
      complD := by rw [← hV, hV', range_const]; exact isCompl_span_ker _ _ he.ne'
      complA := by rw [← hW, hW', range_eq_empty, Submodule.span_empty]; exact isCompl_bot_top
      adaptedD := fun j ↦ by rw [← hW, hW']; exact Submodule.mem_top
      adaptedA := fun j ↦ j.elim0
      posD := he
      posA := by simp [formCC]
      finrank_eq := by simp
      linearIndependent := linearIndependent_two _ _ (key ℓ he hb) }⟩

lemma span_eq_top_of {S : Set (Fin 2 → ℝ)} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : ![a, 0] ∈ S) (h1 : ![0, b] ∈ S) : Submodule.span ℝ S = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  have : v = (v 0 / a) • ![a, 0] + (v 1 / b) • ![0, b] := by
    ext i
    fin_cases i <;> simp [ha, hb]
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h0))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1))

lemma top_eq_span_D {b : Fin 2 → ℝ} (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1 / 2) :
    ⊤ = Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) 0 w ∈
      descendingManifold ξCC {(⟨0, ![0, 0]⟩ : T2)}} b) := by
  refine (span_eq_top_of (a := 1 / 4) (b := 1 / 4) (by norm_num) (by norm_num) ?_ ?_).symm
  all_goals
    refine mem_tangentCone_of_forall fun θ hθ ↦ mem_D_CC.2 (Fin.forall_fin_two.2
      ⟨mem_D_C ?_ ?_, mem_D_C ?_ ?_⟩) <;> simp <;>
      linarith [hθ.1, hθ.2, (hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2]

lemma top_eq_span_A {b : Fin 2 → ℝ} (hb : ∀ i, 1 / 2 ≤ b i ∧ b i ≤ 1) :
    ⊤ = Submodule.span ℝ (tangentConeAt ℝ {w | fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) 0 w ∈
      ascendingManifold ξCC {(⟨0, ![1, 1]⟩ : T2)}} b) := by
  refine (span_eq_top_of (a := -1 / 4) (b := -1 / 4) (by norm_num) (by norm_num) ?_ ?_).symm
  all_goals
    refine mem_tangentCone_of_forall fun θ hθ ↦ mem_A_CC.2 (Fin.forall_fin_two.2
      ⟨mem_A_C ?_ ?_, mem_A_C ?_ ?_⟩) <;> simp <;>
      linarith [hθ.1, hθ.2, (hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2]

lemma ker_eq_span {ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ} {S : Set (Fin 2 → ℝ)} {z d : Fin 2 → ℝ} {c : ℝ}
    (hc : ∀ w ∈ S, ℓ w = c) (hd : ∀ θ ∈ Icc (0 : ℝ) 1, z + θ • d ∈ S)
    (hℓ : ∀ v, ℓ v = 0 → ∃ a : ℝ, v = a • d) :
    LinearMap.ker ℓ = Submodule.span ℝ (tangentConeAt ℝ S z) := by
  refine le_antisymm (fun v hv ↦ ?_) (span_tangentCone_le_ker ?_ hc)
  · obtain ⟨a, rfl⟩ := hℓ v hv
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_tangentCone_of_forall hd))
  · simpa using hd 0 ⟨le_rfl, zero_le_one⟩

lemma eq_half_of_mem {w : ℝ} (hD : (⟨0, w⟩ : T) ∈ descendingManifold ξC {(⟨0, 0⟩ : T)})
    (hA : (⟨0, w⟩ : T) ∈ ascendingManifold ξC {(⟨0, 1⟩ : T)})
    (hw : w ^ 3 / 3 - w ^ 2 / 2 = -1 / 12) : w = 1 / 2 := by
  have h : (⟨0, w⟩ : T) ∈ descendingManifold ξC {(⟨0, 0⟩ : T)} ∩
      ascendingManifold ξC {(⟨0, 1⟩ : T)} ∩ fC ⁻¹' {fC ⟨0, 0⟩ - 1 / 12} :=
    ⟨⟨hD, hA⟩, by show w ^ 3 / 3 - w ^ 2 / 2 = _; rw [hw]; norm_num [fC]⟩
  rw [S_max_min, mem_singleton_iff, mk_eq_mk_iff] at h
  exact h.2

lemma morseIndex_CC' {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) (trivializationCoord (⟨0, ![x, y]⟩ : T2)) =
      (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) :=
  (morseIndex_CC (c := ![x, y]) (Fin.forall_fin_two.2 ⟨hx, hy⟩)).trans (card_CC x y)

/-- The trajectories of `fCC` between critical points of index difference one, at the level below
the first. -/
lemma key_CC {p q b : T2}
    (hp : p = ⟨0, ![0, 0]⟩ ∨ p = ⟨0, ![0, 1]⟩ ∨ p = ⟨0, ![1, 0]⟩ ∨ p = ⟨0, ![1, 1]⟩)
    (hq : q = ⟨0, ![0, 0]⟩ ∨ q = ⟨0, ![0, 1]⟩ ∨ q = ⟨0, ![1, 0]⟩ ∨ q = ⟨0, ![1, 1]⟩)
    (h : morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) (trivializationCoord p) =
      morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) (trivializationCoord q) + 1)
    (hb : b ∈ descendingManifold ξCC {p} ∩ ascendingManifold ξCC {q} ∩ fCC ⁻¹' {fCC p - 1 / 12}) :
    (p = ⟨0, ![0, 0]⟩ ∧ q = ⟨0, ![0, 1]⟩ ∧ b = ⟨0, ![0, 1 / 2]⟩) ∨
      (p = ⟨0, ![0, 0]⟩ ∧ q = ⟨0, ![1, 0]⟩ ∧ b = ⟨0, ![1 / 2, 0]⟩) ∨
      (p = ⟨0, ![0, 1]⟩ ∧ q = ⟨0, ![1, 1]⟩ ∧ b = ⟨0, ![1 / 2, 1]⟩) ∨
      (p = ⟨0, ![1, 0]⟩ ∧ q = ⟨0, ![1, 1]⟩ ∧ b = ⟨0, ![1, 1 / 2]⟩) := by
  obtain ⟨b₀, v⟩ := b
  obtain ⟨⟨hD, hA⟩, hl⟩ := hb
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [morseIndex_CC', zero_ne_one, one_ne_zero, true_or, or_true, if_true,
      if_false] at h <;>
    norm_num at h <;> obtain rfl : b₀ = 0 := proj_eq_of_mem_D hD <;>
    simp only [fCC, mem_preimage, mem_singleton_iff] at hl
  · have h0 := A_CC_eq (i := 0) hA rfl
    have h1 := eq_half_of_mem (mem_D_CC.1 hD 1) (mem_A_CC.1 hA 1)
      (by rw [h0] at hl; norm_num at hl; linarith)
    exact .inl ⟨rfl, rfl, by rw [hv, h0, h1]⟩
  · have h1 := A_CC_eq (i := 1) hA rfl
    have h0 := eq_half_of_mem (mem_D_CC.1 hD 0) (mem_A_CC.1 hA 0)
      (by rw [h1] at hl; norm_num at hl; linarith)
    exact .inr (.inl ⟨rfl, rfl, by rw [hv, h0, h1]⟩)
  · have h1 := D_CC_eq (i := 1) hD rfl
    have h0 := eq_half_of_mem (mem_D_CC.1 hD 0) (mem_A_CC.1 hA 0)
      (by rw [h1] at hl; norm_num at hl; linarith)
    exact .inr (.inr (.inl ⟨rfl, rfl, by rw [hv, h0, h1]⟩))
  · have h0 := D_CC_eq (i := 0) hD rfl
    have h1 := eq_half_of_mem (mem_D_CC.1 hD 1) (mem_A_CC.1 hA 1)
      (by rw [h0] at hl; norm_num at hl; linarith)
    exact .inr (.inr (.inr ⟨rfl, rfl, by rw [hv, h0, h1]⟩))

lemma codim_CC_add (p : T2) : 2 - Fintype.card {i // p.2 i = 0} + Fintype.card {i // p.2 i = 0} =
    Module.finrank ℝ (Fin 2 → ℝ) := by
  rw [finrank_R2]
  exact Nat.sub_add_cancel ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin 2))

/-- A trajectory of `fCC` joins the maximum to the minimum, whose indices differ by two. -/
theorem mem_max_min_CC : (⟨0, ![1 / 2, 1 / 2]⟩ : T2) ∈
    descendingManifold ξCC {(⟨0, ![0, 0]⟩ : T2)} ∩ ascendingManifold ξCC {(⟨0, ![1, 1]⟩ : T2)} :=
  ⟨mem_D_CC.2 (Fin.forall_fin_two.2
    ⟨mem_D_C (by norm_num) (by norm_num), mem_D_C (by norm_num) (by norm_num)⟩),
    mem_A_CC.2 (Fin.forall_fin_two.2
      ⟨mem_A_C (by norm_num) (by norm_num), mem_A_C (by norm_num) (by norm_num)⟩)⟩

open scoped Classical in
/-- The Morse-complex data of the sum of two cubics over `0`, with one maximum, two saddles and one
minimum: the manifolds `D` and `A` of the critical points are products of points and intervals, with
the covectors `ℓDCC` and `ℓACC` for those of dimension one. -/
def DCC : MorseComplexData fCC ξCC (0 : ℝ) where
  crit := {⟨0, ![0, 0]⟩, ⟨0, ![0, 1]⟩, ⟨0, ![1, 0]⟩, ⟨0, ![1, 1]⟩}
  mem_crit x := by rw [mem_crit_CC]; simp
  level p := fCC p - 1 / 12
  level_lt p hp := by
    refine ⟨by linarith, fun q hq hlt ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first | (norm_num [fCC] at hlt; done) | norm_num [fCC]
  orientation := oR2
  codimD p := 2 - Fintype.card {i // p.2 i = 0}
  codimA p := Fintype.card {i // p.2 i = 0}
  codim_add p _ := codim_CC_add p
  coD p _ := formCC (ℓDCC p) _
  coA p _ := formCC (ℓACC p) _
  isCoorientationD p hp := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine isCoorientationAlong_formCC ?_
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [card_CC, ℓDCC]
    · simp
    · refine .inr (.inl ⟨by simp, ?_, 1, fun w hw ↦ ?_⟩)
      · intro h
        simpa using congrArg (fun m : (Fin 2 → ℝ) →ₗ[ℝ] ℝ ↦ m ![0, 1]) h
      · simpa using D_CC_eq (i := 1) hw rfl
    · refine .inr (.inl ⟨by simp, ?_, 1, fun w hw ↦ ?_⟩)
      · intro h
        simpa using congrArg (fun m : (Fin 2 → ℝ) →ₗ[ℝ] ℝ ↦ m ![1, 0]) h
      · simpa using D_CC_eq (i := 0) hw rfl
    · refine .inr (.inr ⟨by simp, ![1, 1], fun w hw ↦ ?_⟩)
      ext i
      fin_cases i
      exacts [D_CC_eq (i := 0) hw rfl, D_CC_eq (i := 1) hw rfl]
  isCoorientationA p hp := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine isCoorientationAlong_formCC ?_
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [card_CC, ℓACC]
    · refine .inr (.inr ⟨by simp, ![0, 0], fun w hw ↦ ?_⟩)
      ext i
      fin_cases i
      exacts [A_CC_eq (i := 0) hw rfl, A_CC_eq (i := 1) hw rfl]
    · refine .inr (.inl ⟨by simp, ?_, 0, fun w hw ↦ ?_⟩)
      · intro h
        simpa using congrArg (fun m : (Fin 2 → ℝ) →ₗ[ℝ] ℝ ↦ m ![1, 0]) h
      · simpa using A_CC_eq (i := 0) hw rfl
    · refine .inr (.inl ⟨by simp, ?_, 0, fun w hw ↦ ?_⟩)
      · intro h
        simpa using congrArg (fun m : (Fin 2 → ℝ) →ₗ[ℝ] ℝ ↦ m ![0, 1]) h
      · simpa using A_CC_eq (i := 1) hw rfl
    · simp
  normalised p hp u v hu hv hu' hv' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine pos_oR2_append (codim_CC_add p) u v hu' hv' ?_
    rcases hp with rfl | rfl | rfl | rfl
    · exact .inl (by simp [card_CC])
    · refine .inr (.inr ⟨by simp [card_CC], by simp [card_CC], fun j j' hj hj' ↦ ?_⟩)
      have h1 : u j 0 = 0 := span_tangentCone_le_ker (ℓ := LinearMap.proj 0) (c := 0)
        (mem_A_CC.2 (Fin.forall_fin_two.2 ⟨(mem_DA_C_self (.inl rfl)).2,
          (mem_DA_C_self (.inr rfl)).2⟩)) (fun w hw ↦ A_CC_eq (i := 0) hw rfl) (hu j)
      have h2 : v j' 1 = 0 := span_tangentCone_le_ker (ℓ := LinearMap.proj 1) (c := 1)
        (mem_D_CC.2 (Fin.forall_fin_two.2 ⟨(mem_DA_C_self (.inl rfl)).1,
          (mem_DA_C_self (.inr rfl)).1⟩)) (fun w hw ↦ D_CC_eq (i := 1) hw rfl) (hv j')
      simp [ℓDCC, ℓACC] at hj hj'
      nlinarith
    · refine .inr (.inr ⟨by simp [card_CC], by simp [card_CC], fun j j' hj hj' ↦ ?_⟩)
      have h1 : u j 1 = 0 := span_tangentCone_le_ker (ℓ := LinearMap.proj 1) (c := 0)
        (mem_A_CC.2 (Fin.forall_fin_two.2 ⟨(mem_DA_C_self (.inr rfl)).2,
          (mem_DA_C_self (.inl rfl)).2⟩)) (fun w hw ↦ A_CC_eq (i := 1) hw rfl) (hu j)
      have h2 : v j' 0 = 0 := span_tangentCone_le_ker (ℓ := LinearMap.proj 0) (c := 1)
        (mem_D_CC.2 (Fin.forall_fin_two.2 ⟨(mem_DA_C_self (.inr rfl)).1,
          (mem_DA_C_self (.inl rfl)).1⟩)) (fun w hw ↦ D_CC_eq (i := 0) hw rfl) (hv j')
      simp [ℓDCC, ℓACC] at hj hj'
      nlinarith
    · exact .inr (.inl (by simp [card_CC]))
  coorientation p hp q hq h b hb := by
    refine Classical.choice ?_
    rcases key_CC (by simpa using hp) (by simpa using hq) h hb with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine nonempty_trajectoryCoorientationCC hb.1 ![-1, 0] (fun h ↦ ?_)
        (top_eq_span_D (b := ![0, 1 / 2]) ?_)
        (ker_eq_span (ℓ := -LinearMap.proj 0) (z := ![0, 1 / 2]) (d := ![0, 1 / 2]) (c := 0)
          (fun w hw ↦ ?_) (fun θ hθ ↦ ?_) fun v hv ↦ ?_) (.inl ?_)
      · norm_num [ξCC] at h
      · norm_num [Fin.forall_fin_two]
      · simpa using A_CC_eq (i := 0) hw rfl
      · refine mem_A_CC.2 (Fin.forall_fin_two.2 ⟨?_, mem_A_C ?_ ?_⟩) <;> simp
        · exact (mem_DA_C_self (.inl rfl)).2
        · linarith [hθ.1]
        · linarith [hθ.2]
      · refine ⟨2 * v 1, ?_⟩
        ext i
        fin_cases i
        · simpa using hv
        · simp; ring
      · simp [card_CC, ℓACC, ξCC]
    · refine nonempty_trajectoryCoorientationCC hb.1 ![0, 1] (fun h ↦ ?_)
        (top_eq_span_D (b := ![1 / 2, 0]) ?_)
        (ker_eq_span (ℓ := LinearMap.proj 1) (z := ![1 / 2, 0]) (d := ![1 / 2, 0]) (c := 0)
          (fun w hw ↦ A_CC_eq (i := 1) hw rfl) (fun θ hθ ↦ ?_) fun v hv ↦ ?_) (.inl ?_)
      · norm_num [ξCC] at h
      · norm_num [Fin.forall_fin_two]
      · refine mem_A_CC.2 (Fin.forall_fin_two.2 ⟨mem_A_C ?_ ?_, ?_⟩) <;> simp
        · linarith [hθ.1]
        · linarith [hθ.2]
        · exact (mem_DA_C_self (.inl rfl)).2
      · refine ⟨2 * v 0, ?_⟩
        ext i
        fin_cases i
        · simp; ring
        · simpa using hv
      · simp [card_CC, ℓACC, ξCC]
    · refine nonempty_trajectoryCoorientationCC hb.1 ![0, 1] (fun h ↦ ?_)
        (ker_eq_span (ℓ := LinearMap.proj 1) (z := ![1 / 2, 1]) (d := ![-1 / 2, 0]) (c := 1)
          (fun w hw ↦ D_CC_eq (i := 1) hw rfl) (fun θ hθ ↦ ?_) fun v hv ↦ ?_)
        (top_eq_span_A (b := ![1 / 2, 1]) ?_) (.inr ?_)
      · norm_num [ξCC] at h
      · refine mem_D_CC.2 (Fin.forall_fin_two.2 ⟨mem_D_C ?_ ?_, ?_⟩) <;> simp
        · linarith [hθ.2]
        · linarith [hθ.1]
        · exact (mem_DA_C_self (.inr rfl)).1
      · refine ⟨-2 * v 0, ?_⟩
        ext i
        fin_cases i
        · simp; ring
        · simpa using hv
      · norm_num [Fin.forall_fin_two]
      · simp [card_CC, ℓDCC, ξCC]
    · refine nonempty_trajectoryCoorientationCC hb.1 ![1, 0] (fun h ↦ ?_)
        (ker_eq_span (ℓ := LinearMap.proj 0) (z := ![1, 1 / 2]) (d := ![0, -1 / 2]) (c := 1)
          (fun w hw ↦ D_CC_eq (i := 0) hw rfl) (fun θ hθ ↦ ?_) fun v hv ↦ ?_)
        (top_eq_span_A (b := ![1, 1 / 2]) ?_) (.inr ?_)
      · norm_num [ξCC] at h
      · refine mem_D_CC.2 (Fin.forall_fin_two.2 ⟨?_, mem_D_C ?_ ?_⟩) <;> simp
        · exact (mem_DA_C_self (.inr rfl)).1
        · linarith [hθ.2]
        · linarith [hθ.1]
      · refine ⟨-2 * v 1, ?_⟩
        ext i
        fin_cases i
        · simpa using hv
        · simp; ring
      · norm_num [Fin.forall_fin_two]
      · simp [card_CC, ℓDCC, ξCC]

/-- The sign of a trajectory of `fCC` where one of the two manifolds is open. -/
lemma sign_trajectory_CC {b p q : T2} {ℓ ℓ' : (Fin 2 → ℝ) →ₗ[ℝ] ℝ} {k i : ℕ} {r : ℝ}
    (h : (k = 0 ∧ i = 1 ∧ ∀ v : Fin 2 → ℝ, ξCC b 1 * v 0 - ξCC b 0 * v 1 = r * ℓ' v) ∨
      (k = 1 ∧ i = 0 ∧ ∀ v : Fin 2 → ℝ, ξCC b 1 * v 0 - ξCC b 0 * v 1 = r * ℓ v))
    (c : TrajectoryCoorientation ξCC 0 b {p} {q} (formCC ℓ k) (formCC ℓ' i)) :
    c.sign oR2 = SignType.sign r := by
  unfold TrajectoryCoorientation.sign
  rw [oR2, sign_someVector, vol2_apply, Matrix.det_fin_two]
  congr 1
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · have hpos : 0 < ℓ' (c.normalA 0) := c.posA
    rw [← mul_one (SignType.sign r), ← sign_pos hpos, ← sign_mul, ← h]
    congr 1
    simp [Fin.append, Fin.addCases]
    ring
  · have hpos : 0 < ℓ (c.normalD 0) := c.posD
    rw [← mul_one (SignType.sign r), ← sign_pos hpos, ← sign_mul, ← h]
    congr 1
    simp [Fin.append, Fin.addCases]
    ring

lemma incidence_CC_of {p q b : T2} {r : ℝ} (hp : p ∈ DCC.crit) (hq : q ∈ DCC.crit)
    (hidx : morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) (trivializationCoord p) =
      morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep fCC (0 : ℝ)) (trivializationCoord q) + 1)
    (hb : descendingManifold ξCC {p} ∩ ascendingManifold ξCC {q} ∩ fCC ⁻¹' {DCC.level p} = {b})
    (h : (DCC.codimD p = 0 ∧ DCC.codimA q = 1 ∧
        ∀ v : Fin 2 → ℝ, ξCC b 1 * v 0 - ξCC b 0 * v 1 = r * ℓACC q v) ∨
      (DCC.codimD p = 1 ∧ DCC.codimA q = 0 ∧
        ∀ v : Fin 2 → ℝ, ξCC b 1 * v 0 - ξCC b 0 * v 1 = r * ℓDCC p v)) :
    DCC.incidence p q = SignType.sign r := by
  rw [MorseComplexData.incidence, hb, finsum_mem_singleton, MorseComplexData.sign,
    dif_pos ⟨hp, hq, hidx, hb ▸ mem_singleton b⟩]
  exact sign_trajectory_CC h _

/-- The boundary of the maximum `(0, 0)` of `fCC` is the sum of the saddles `(0, 1)` and `(1, 0)`,
and their boundaries are the minimum `(1, 1)` and its negative: the boundary of the boundary of the
maximum is zero. -/
theorem incidence_CC :
    DCC.incidence ⟨0, ![0, 0]⟩ ⟨0, ![0, 1]⟩ = 1 ∧ DCC.incidence ⟨0, ![0, 0]⟩ ⟨0, ![1, 0]⟩ = 1 ∧
      DCC.incidence ⟨0, ![0, 1]⟩ ⟨0, ![1, 1]⟩ = 1 ∧
      DCC.incidence ⟨0, ![1, 0]⟩ ⟨0, ![1, 1]⟩ = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (incidence_CC_of (b := ⟨0, ![0, 1 / 2]⟩) (r := 1 / 4) (by simp [DCC]) (by simp [DCC])
      (by simp [morseIndex_CC']) (eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, fun b hb ↦ ?_⟩)
      (.inl ⟨by simp [DCC, card_CC], by simp [DCC, card_CC], fun v ↦ ?_⟩)).trans ?_
    · exact mem_D_CC.2 (Fin.forall_fin_two.2
        ⟨mem_D_C (by norm_num) (by norm_num), mem_D_C (by norm_num) (by norm_num)⟩)
    · exact mem_A_CC.2 (Fin.forall_fin_two.2
        ⟨(mem_DA_C_self (.inl rfl)).2, mem_A_C (by norm_num) (by norm_num)⟩)
    · norm_num [DCC, fCC]
    · rcases key_CC (by simp) (by simp) (by simp [morseIndex_CC']) hb with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        first | exact h3 | simp at h1 h2
    · simp [ξCC, ℓACC]
      ring
    · norm_num
  · refine (incidence_CC_of (b := ⟨0, ![1 / 2, 0]⟩) (r := 1 / 4) (by simp [DCC]) (by simp [DCC])
      (by simp [morseIndex_CC']) (eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, fun b hb ↦ ?_⟩)
      (.inl ⟨by simp [DCC, card_CC], by simp [DCC, card_CC], fun v ↦ ?_⟩)).trans ?_
    · exact mem_D_CC.2 (Fin.forall_fin_two.2
        ⟨mem_D_C (by norm_num) (by norm_num), mem_D_C (by norm_num) (by norm_num)⟩)
    · exact mem_A_CC.2 (Fin.forall_fin_two.2
        ⟨mem_A_C (by norm_num) (by norm_num), (mem_DA_C_self (.inl rfl)).2⟩)
    · norm_num [DCC, fCC]
    · rcases key_CC (by simp) (by simp) (by simp [morseIndex_CC']) hb with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        first | exact h3 | simp at h1 h2
    · simp [ξCC, ℓACC]
      ring
    · norm_num
  · refine (incidence_CC_of (b := ⟨0, ![1 / 2, 1]⟩) (r := 1 / 4) (by simp [DCC]) (by simp [DCC])
      (by simp [morseIndex_CC']) (eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, fun b hb ↦ ?_⟩)
      (.inr ⟨by simp [DCC, card_CC], by simp [DCC, card_CC], fun v ↦ ?_⟩)).trans ?_
    · exact mem_D_CC.2 (Fin.forall_fin_two.2
        ⟨mem_D_C (by norm_num) (by norm_num), (mem_DA_C_self (.inr rfl)).1⟩)
    · exact mem_A_CC.2 (Fin.forall_fin_two.2
        ⟨mem_A_C (by norm_num) (by norm_num), mem_A_C (by norm_num) (by norm_num)⟩)
    · norm_num [DCC, fCC]
    · rcases key_CC (by simp) (by simp) (by simp [morseIndex_CC']) hb with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        first | exact h3 | simp at h1 h2
    · simp [ξCC, ℓDCC]
      ring
    · norm_num
  · refine (incidence_CC_of (b := ⟨0, ![1, 1 / 2]⟩) (r := -1 / 4) (by simp [DCC]) (by simp [DCC])
      (by simp [morseIndex_CC']) (eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, fun b hb ↦ ?_⟩)
      (.inr ⟨by simp [DCC, card_CC], by simp [DCC, card_CC], fun v ↦ ?_⟩)).trans ?_
    · exact mem_D_CC.2 (Fin.forall_fin_two.2
        ⟨(mem_DA_C_self (.inr rfl)).1, mem_D_C (by norm_num) (by norm_num)⟩)
    · exact mem_A_CC.2 (Fin.forall_fin_two.2
        ⟨mem_A_C (by norm_num) (by norm_num), mem_A_C (by norm_num) (by norm_num)⟩)
    · norm_num [DCC, fCC]
    · rcases key_CC (by simp) (by simp) (by simp [morseIndex_CC']) hb with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        first | exact h3 | simp at h1 h2
    · norm_num [ξCC, ℓDCC]
    · norm_num

/-- The sign of an orientation of the line on a constant frame is that of the constant, up to the
sign on the frame `1`. -/
lemma sign_const_frame (o : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))) (r : ℝ) :
    o.someVector (fun _ ↦ r) = r * o.someVector fun _ ↦ 1 := by
  have h := o.someVector.map_smul_univ (fun _ ↦ r) fun _ ↦ 1
  simpa using h

lemma someVector_one_ne_zero (o : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))) :
    o.someVector (fun _ ↦ 1) ≠ 0 := by
  intro h0
  refine Module.Ray.someVector_ne_zero o (AlternatingMap.ext fun v ↦ ?_)
  have hv : v = fun _ ↦ v ⟨0, by simp⟩ := funext fun j ↦ congrArg v (Subsingleton.elim _ _)
  rw [hv, sign_const_frame, h0, mul_zero]
  rfl

lemma mem_crit_cubic {a : ℝ} (D : MorseComplexData fC ξC a) {x : T} :
    x ∈ D.crit ↔ x = ⟨a, 0⟩ ∨ x = ⟨a, 1⟩ := by
  obtain ⟨b, w⟩ := x
  rw [D.mem_crit, mem_cs_cubic, mk_eq_mk_iff, mk_eq_mk_iff]
  tauto

/-- The number of trajectories from the maximum to the minimum of the cubic is `1` or `-1`,
according to the orientation of the fibre. -/
theorem incidence_cubic {a : ℝ} (D : MorseComplexData fC ξC a) :
    D.incidence ⟨a, 0⟩ ⟨a, 1⟩ = if 0 < D.orientation.someVector (fun _ ↦ 1) then 1 else -1 := by
  have hp : (⟨a, 0⟩ : T) ∈ D.crit := (mem_crit_cubic D).2 (.inl rfl)
  have hq : (⟨a, 1⟩ : T) ∈ D.crit := (mem_crit_cubic D).2 (.inr rfl)
  obtain ⟨hl, hl'⟩ := D.level_lt _ hp
  have hl' := hl' _ hq (by norm_num [fC])
  obtain ⟨c, hc, hcl⟩ : ∃ c ∈ Ioo (0 : ℝ) 1, fC ⟨a, c⟩ = D.level ⟨a, 0⟩ := by
    have hcont : ContinuousOn (fun c : ℝ ↦ c ^ 3 / 3 - c ^ 2 / 2) (Icc 0 1) := by fun_prop
    exact intermediate_value_Ioo' zero_le_one hcont ⟨hl', hl⟩
  have hS := S_level a hc.1 hc.2
  rw [hcl] at hS
  have hidx : morseIndex 𝓘(ℝ, ℝ) (fiberRep fC a) (trivializationCoord (⟨a, 0⟩ : T)) =
      morseIndex 𝓘(ℝ, ℝ) (fiberRep fC a) (trivializationCoord (⟨a, 1⟩ : T)) + 1 :=
    morseIndex_cubic_zero.trans (congrArg (· + 1) morseIndex_cubic_one.symm)
  rw [MorseComplexData.incidence, hS, finsum_mem_singleton, MorseComplexData.sign,
    dif_pos ⟨hp, hq, hidx, hS.symm ▸ mem_singleton _⟩]
  generalize D.coorientation _ hp _ hq hidx _ _ = t
  have hk : D.codimD ⟨a, 0⟩ = 0 ∧ D.codimA ⟨a, 1⟩ = 0 := by
    have := t.finrank_eq
    rw [Module.finrank_self] at this
    omega
  have hframe : (Fin.append (fun _ : Fin 1 ↦ -ξC ⟨a, c⟩) (Fin.append t.normalD t.normalA) ∘
      Fin.cast ((Nat.add_comm 1 _).trans t.finrank_eq).symm) = fun _ ↦ c - c ^ 2 := by
    funext j
    rw [Function.comp_apply, append_zero_zero hk.1 hk.2]
    simp [ξC]
  unfold TrajectoryCoorientation.sign
  rw [hframe, sign_const_frame, sign_mul, sign_pos (by nlinarith [hc.1, hc.2]), one_mul]
  rcases (someVector_one_ne_zero D.orientation).lt_or_gt with h | h
  · rw [sign_neg h, if_neg h.not_gt]
    rfl
  · rw [sign_pos h, if_pos h]
    rfl

/-- An orientation of a space that is no point has a positive frame. -/
lemma exists_pos_someVector {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    (o : Module.Ray ℝ (V [⋀^ι]→ₗ[ℝ] ℝ)) (j : ι) : ∃ v, 0 < o.someVector v := by
  by_contra! h
  refine o.someVector_ne_zero (AlternatingMap.ext fun v ↦ le_antisymm (h v) ?_)
  have h1 := h (Function.update v j (-v j))
  rw [AlternatingMap.map_update_neg, Function.update_eq_self] at h1
  simpa using h1

/-- The total space of `α* E` is a strip of the plane here, so an orientation of it does not depend
on the point. -/
lemma orientation_eq {f ξ : T → ℝ} {α : PathSegment ℝ} (hα : α.lo < α.hi) (d : IISignData f ξ α)
    {s t : ℝ} (hs : s ∈ Icc α.lo α.hi) (ht : t ∈ Icc α.lo α.hi) :
    d.orientation s = d.orientation t := by
  refine isPreconnected_Icc.induction₂ (fun s t ↦ d.orientation s = d.orientation t)
    (fun s hs ↦ ?_) (fun _ _ _ _ _ _ ↦ Eq.trans) (fun _ _ _ _ ↦ Eq.symm) hs ht
  obtain ⟨v, hv⟩ := exists_pos_someVector (d.orientation s) (Fin.cast finrank_plane.symm 0)
  have hc : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝[Icc α.lo α.hi] s)
      (𝓝[Icc α.lo α.hi ×ˢ univ] (s, 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto s).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht ↦ ⟨ht, trivial⟩⟩
  filter_upwards [hc.eventually (d.isOrientation (s, 0) hs v hv), self_mem_nhdsWithin] with t ht htI
  rw [fderivWithin_pullbackTransition_T hα _ _ ⟨htI, trivial⟩] at ht
  refine ((d.orientation s).eq_or_eq_neg (d.orientation t) (by simp)).resolve_right fun h ↦ ?_
  exact not_pos_neg _ ht (h ▸ hv)

/-- Nor does the orientation of the fibre. -/
theorem fibreOrientation_eq {f ξ : T → ℝ} {α : PathSegment ℝ} (hα : α.lo < α.hi)
    (d : IISignData f ξ α) {s t : ℝ} (hs : s ∈ Icc α.lo α.hi) (ht : t ∈ Icc α.lo α.hi) :
    d.fibreOrientation s = d.fibreOrientation t := by
  have e : Module.finrank ℝ ℝ + 1 = Module.finrank ℝ (ℝ × ℝ) := by simp
  obtain ⟨v, hv⟩ := exists_pos_someVector (d.fibreOrientation s) ⟨0, by simp⟩
  refine ((d.fibreOrientation s).eq_or_eq_neg (d.fibreOrientation t) (by simp)).resolve_right
    fun h ↦ not_pos_neg _ ((d.orientation_iff t ht e v).1 ?_) (h ▸ hv)
  rw [← orientation_eq hα d hs ht]
  exact (d.orientation_iff s hs e v).2 hv

instance subsingleton_critOfIndex {a : ℝ} (D : MorseComplexData fC ξC a) (k : ℕ) :
    Subsingleton (D.critOfIndex k) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨hx, hxk⟩ := Finset.mem_filter.1 hx
  obtain ⟨hy, hyk⟩ := Finset.mem_filter.1 hy
  obtain ⟨hxa, hx'⟩ := (D.mem_crit x).1 hx
  obtain ⟨hya, hy'⟩ := (D.mem_crit y).1 hy
  refine T_ext (hxa.trans hya.symm) (snd_eq_of_morseIndex_eq hx' hy' ?_)
  rw [hxa, hya, hxk, hyk]

lemma count_crit {α : PathSegment ℝ} (hα : α.IsBaseFlowLine 𝓘(ℝ) η3) (hlo : α.toFun α.lo = -1)
    (hhi : α.toFun α.hi = 1) {D : MorseComplexData fC ξC (-1)} {D' : MorseComplexData fC ξC 1}
    (d : IISignData fC ξC α) {k : ℕ} (x : D.critOfIndex k) (y : D'.critOfIndex k) :
    ZPath.count 𝓘(ℝ) fC ξC h3 η3 α d x y = 1 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨hx, hxk⟩ := Finset.mem_filter.1 hx
  obtain ⟨hy, hyk⟩ := Finset.mem_filter.1 hy
  obtain ⟨hxa, hx'⟩ := (D.mem_crit x).1 hx
  obtain ⟨hya, hy'⟩ := (D'.mem_crit y).1 hy
  have hxy : x.2 = y.2 := snd_eq_of_morseIndex_eq hx' hy' (by rw [hxa, hya, hxk, hyk])
  obtain ⟨c, hc⟩ : ∃ c : ℝ, x.2 = c := ⟨_, rfl⟩
  obtain rfl : x = ⟨-1, c⟩ := T_ext hxa hc
  obtain rfl : y = ⟨1, c⟩ := T_ext hya hxy.symm
  refine count_cubic ((mem_cs_cubic _).1 hx') d ?_
  rw [← hlo, ← hhi]
  exact intermediate_value_Icc hα.1.le hα.2.1.2.1

/-- The maximum over `a` is the critical point of index `1`, the minimum that of index `0`. -/
lemma mem_critOfIndex {a : ℝ} (D : MorseComplexData fC ξC a) {x : T} {k : ℕ} :
    x ∈ D.critOfIndex k ↔ (k = 1 ∧ x = ⟨a, 0⟩) ∨ (k = 0 ∧ x = ⟨a, 1⟩) := by
  rw [MorseComplexData.critOfIndex, Finset.mem_filter, mem_crit_cubic]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · exact .inl ⟨h.symm.trans morseIndex_cubic_zero, rfl⟩
    · exact .inr ⟨h.symm.trans morseIndex_cubic_one, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.inl rfl, morseIndex_cubic_zero⟩
    · exact ⟨.inr rfl, morseIndex_cubic_one⟩

/-- Parallel transport of the family of cubics that does not change is the identity: it sends the
maximum to the maximum and the minimum to the minimum. -/
theorem parallelTransport_gen {α : PathSegment ℝ} (hα : α.IsBaseFlowLine 𝓘(ℝ) η3)
    {D : MorseComplexData fC ξC (-1)} {D' : MorseComplexData fC ξC 1} {d : IISignData fC ξC α}
    (hD : ComplementaryLemmas.IsRestrictionAt D d α.lo) (hD' : ComplementaryLemmas.IsRestrictionAt D' d α.hi)
    {k : ℕ} (x : D.critOfIndex k) (y : D'.critOfIndex k) :
    D.parallelTransport 𝓘(ℝ) D' h3 η3 α hα d hD hD' k (D.gen x) = D'.gen y := by
  refine Finsupp.ext fun z ↦ ?_
  obtain rfl := Subsingleton.elim z y
  rw [MorseComplexData.parallelTransport, MorseComplexData.gen, Finsupp.linearCombination_single,
    one_smul, MorseComplexData.gen, Finsupp.single_eq_same]
  exact count_crit hα hD.2.1 hD'.2.1 d x z

/-- **Parallel transport is a chain map** for the family of cubics that does not change, whatever
the choices `d` along `α` and their restrictions `D`, `D'` to its ends. -/
theorem boundary_comp_parallelTransport {α : PathSegment ℝ} (hα : α.IsBaseFlowLine 𝓘(ℝ) η3)
    {D : MorseComplexData fC ξC (-1)} {D' : MorseComplexData fC ξC 1} {d : IISignData fC ξC α}
    (hD : ComplementaryLemmas.IsRestrictionAt D d α.lo) (hD' : ComplementaryLemmas.IsRestrictionAt D' d α.hi)
    (k : ℕ) :
    D'.boundary k ∘ₗ D.parallelTransport 𝓘(ℝ) D' h3 η3 α hα d hD hD' (k + 1) =
      D.parallelTransport 𝓘(ℝ) D' h3 η3 α hα d hD hD' k ∘ₗ D.boundary k := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  change D'.boundary k (D.parallelTransport 𝓘(ℝ) D' h3 η3 α hα d hD hD' (k + 1) (D.gen x)) =
    D.parallelTransport 𝓘(ℝ) D' h3 η3 α hα d hD hD' k (D.boundary k (D.gen x))
  obtain ⟨hk, hx⟩ | ⟨hk, -⟩ := (mem_critOfIndex D).1 x.2
  swap
  · exact absurd hk k.succ_ne_zero
  obtain rfl : k = 0 := by omega
  let y : D.critOfIndex 0 := ⟨⟨-1, 1⟩, (mem_critOfIndex D).2 (.inr ⟨rfl, rfl⟩)⟩
  let x' : D'.critOfIndex (0 + 1) := ⟨⟨1, 0⟩, (mem_critOfIndex D').2 (.inl ⟨rfl, rfl⟩)⟩
  let y' : D'.critOfIndex 0 := ⟨⟨1, 1⟩, (mem_critOfIndex D').2 (.inr ⟨rfl, rfl⟩)⟩
  have hb : D.boundary 0 (D.gen x) = D.incidence ⟨-1, 0⟩ ⟨-1, 1⟩ • D.gen y := by
    refine Finsupp.ext fun z ↦ ?_
    obtain rfl := Subsingleton.elim z y
    rw [MorseComplexData.boundary, MorseComplexData.gen, Finsupp.linearCombination_single, one_smul,
      MorseComplexData.gen, Finsupp.smul_single_one, Finsupp.single_eq_same, ← hx]
    rfl
  have hb' : D'.boundary 0 (D'.gen x') = D'.incidence ⟨1, 0⟩ ⟨1, 1⟩ • D'.gen y' := by
    refine Finsupp.ext fun z ↦ ?_
    obtain rfl := Subsingleton.elim z y'
    rw [MorseComplexData.boundary, MorseComplexData.gen, Finsupp.linearCombination_single, one_smul,
      MorseComplexData.gen, Finsupp.smul_single_one, Finsupp.single_eq_same]
    rfl
  rw [parallelTransport_gen hα hD hD' x x', hb, hb', map_smul, parallelTransport_gen hα hD hD' y y',
    incidence_cubic, incidence_cubic, hD.2.2.1, hD'.2.2.1, fibreOrientation_eq hα.1 d hD.1 hD'.1]

lemma isCoorientationAlongPullback_smul {α : PathSegment ℝ} (hα : α.lo < α.hi) {S : Set T} {k : ℕ}
    {φ : (ℝ × ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ} {r : ℝ} (hr : r ≠ 0)
    (h : IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S fun _ ↦ φ) :
    IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S fun _ ↦ r • φ :=
  fun z hz hzS ↦ ⟨⟨smul_ne_zero hr (h z hz hzS).1.1, fun v hv ↦ by
    rw [AlternatingMap.smul_apply, (h z hz hzS).1.2 v hv, smul_zero]⟩, fun v hv ↦
      eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
        rw [fderivWithin_pullbackTransition_T hα _ _ hz'.2]
        exact mul_self_pos.2 hv⟩

/-- The orientation `r dw` of the line. -/
def lineOrientationOf (r : ℝ) (hr : r ≠ 0) : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ)) :=
  rayOfNeZero ℝ (r • lineForm) (smul_ne_zero hr lineForm_ne_zero)

lemma pos_lineOrientationOf_iff {r : ℝ} (hr : r ≠ 0) (v : Fin (Module.finrank ℝ ℝ) → ℝ) :
    0 < (lineOrientationOf r hr).someVector v ↔ 0 < r * v ⟨0, by simp⟩ := by
  rw [← sign_eq_one_iff, lineOrientationOf, sign_someVector, AlternatingMap.smul_apply,
    lineForm_apply, sign_eq_one_iff, smul_eq_mul]

lemma lineOrientation_eq_iff {r : ℝ} (hr : r ≠ 0) :
    lineOrientation = lineOrientationOf r hr ↔ 0 < r := by
  refine ⟨fun h ↦ ?_, fun h ↦ (ray_eq_iff _ _).2 (SameRay.sameRay_pos_smul_right _ h)⟩
  have := (pos_lineOrientation_iff fun _ ↦ 1).2 one_pos
  rwa [h, pos_lineOrientationOf_iff, mul_one] at this

/-- The orientation `r dt ∧ dw` of the plane. -/
def planeOrientationOf (r : ℝ) (hr : r ≠ 0) :
    Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))) :=
  rayOfNeZero ℝ (r • planeForm) (smul_ne_zero hr planeForm_ne_zero)

lemma pos_planeOrientationOf_iff {r : ℝ} (hr : r ≠ 0)
    (e : Module.finrank ℝ ℝ + 1 = Module.finrank ℝ (ℝ × ℝ)) (v : Fin (Module.finrank ℝ ℝ) → ℝ) :
    0 < (planeOrientationOf r hr).someVector (ComplementaryLemmas.parameterFrame v ∘ Fin.cast e.symm) ↔
      0 < (lineOrientationOf r hr).someVector v := by
  rw [← sign_eq_one_iff, planeOrientationOf, sign_someVector, AlternatingMap.smul_apply,
    planeForm_parameterFrame e v ⟨0, by simp⟩, sign_eq_one_iff, pos_lineOrientationOf_iff,
    smul_eq_mul]

/-- Choices over `α` for the family `w²`: the orientation `r dw` of the fibres, and the
coorientations `s dw` of the descending and `u` of the ascending manifold of the minimum. -/
def signDataQ (α : PathSegment ℝ) (hα : α.lo < α.hi) {r s u : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hu : u ≠ 0) (hn : 0 < u → 0 < r * s) : IISignData fSq ξSq α where
  fibreOrientation := fun _ ↦ lineOrientationOf r hr
  orientation := fun _ ↦ planeOrientationOf r hr
  isOrientation := fun _ _ v hv ↦ eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
    rw [fderivWithin_pullbackTransition_T hα _ _ hz']
    exact hv
  orientation_iff := fun _ _ ↦ pos_planeOrientationOf_iff hr
  codimD := fun _ ↦ 1
  codimA := fun _ ↦ 0
  codimD_eq := fun p i hp hi ↦ by
    rw [codim_eq_of_index (fun x _ ↦ morseIndex_of_quad (g := fun _ ↦ 0) (c := fun _ ↦ 0)
      (fun x ↦ by simp [fSq]) x) hp hi]
    simp
  codimA_eq := fun q i hq hi ↦ (codim_eq_of_index (fun x _ ↦ morseIndex_of_quad (g := fun _ ↦ 0)
    (c := fun _ ↦ 0) (fun x ↦ by simp [fSq]) x) hq hi).symm
  coD := fun _ _ ↦ s • slopeForm 0
  coA := fun _ _ ↦ u • one0
  isCoorientationD := fun _ hp ↦ isCoorientationAlongPullback_smul hα hs
    (isCoorientationAlongPullback_graph hα (g := fun _ ↦ 0) (g' := fun _ ↦ 0)
      (fun t _ ↦ hasDerivWithinAt_const ..) continuousOn_const fun _ _ _ hw ↦ mem_D_sq hp hw)
  isCoorientationA := fun _ _ ↦ isCoorientationAlongPullback_smul hα hu
    (isCoorientationAlongPullback_one0 hα _)
  normalised := fun _ _ _ _ _ _ e v _ _ _ hv hu' ↦ (pos_lineOrientationOf_iff hr _).2 (by
    have h1 : 0 < u * 1 := hu'
    have h2 : 0 < s * (v (0 : Fin 1) - 0 * 0) := hv
    have h3 := mul_pos (hn (by simpa using h1)) h2
    show 0 < r * v (0 : Fin 1)
    refine pos_of_mul_pos_left (b := s ^ 2) ?_ (sq_nonneg s)
    nlinarith)
  coorientation := fun _ _ _ _ _ h ↦ (h.2.2.2.2.2.2 ((mem_cs_sq _).2
    (mem_D_sq h.2.1 h.2.2.2.2.2.1.1))).elim
  sign := fun _ ↦ 1
  sign_eq := fun _ _ _ _ _ _ _ _ _ h ↦ (h.2.2.2.2.2.2 ((mem_cs_sq _).2
    (mem_D_sq h.2.1 h.2.2.2.2.2.1.1))).elim
  sign_eq_one := fun _ _ _ ↦ rfl

/-- The choices behind the Morse complex of `w²` over `a` are the restrictions at `t` of choices
over `α` if and only if `α` is at `a` at the time `t` and all signs agree. -/
theorem isRestrictionAt_iff {α : PathSegment ℝ} (hα : α.lo < α.hi) {t a r s u : ℝ} (hr : r ≠ 0)
    (hs : s ≠ 0) (hu : u ≠ 0) (hn : 0 < u → 0 < r * s) :
    ComplementaryLemmas.IsRestrictionAt (DQ a) (signDataQ α hα hr hs hu hn) t ↔
      t ∈ Icc α.lo α.hi ∧ α.toFun t = a ∧ 0 < r ∧ 0 < s ∧ 0 < u := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (lineOrientation_eq_iff hr) ⟨fun h ↦ ?_, ?_⟩
  · have hx : (⟨a, 0⟩ : T) ∈ (DQ a).crit := Finset.mem_singleton_self _
    obtain ⟨⟨e, h1⟩, e', h1'⟩ := h _ hx _ ⟨_, (mem_cs_sq _).2 rfl, rfl⟩
      (mem_connectedComponentIn ((mem_cs_sq (⟨a, 0⟩ : T)).2 rfl))
    have h2 : 0 < s * ((1 : ℝ) - 0 * 0) :=
      sign_eq_one_iff.1 ((h1 fun _ ↦ 1).symm.trans (sign_pos (one_pos (α := ℝ))))
    have h3 : 0 < u * (1 : ℝ) :=
      sign_eq_one_iff.1 ((h1' Fin.elim0).symm.trans (sign_pos (one_pos (α := ℝ))))
    exact ⟨by simpa using h2, by simpa using h3⟩
  · rintro ⟨hs', hu'⟩ x hx p - -
    refine ⟨⟨rfl, fun v ↦ ?_⟩, rfl, fun v ↦ ?_⟩
    · show SignType.sign (v (0 : Fin 1)) = SignType.sign (s * (v (0 : Fin 1) - 0 * 0))
      rw [sign_mul, sign_pos hs', one_mul, zero_mul, sub_zero]
    · show SignType.sign (1 : ℝ) = SignType.sign (u * 1)
      rw [mul_one, sign_pos hu', sign_one]

lemma codimDC_eq {x : T} {p : Set T} (hp : IsCriticalLocus fC p) (hx : x ∈ p) :
    codimDC p = codimC x := by
  obtain ⟨c, hc, rfl⟩ := isCriticalLocus_fC hp
  have hx' : x.2 = c := hx
  rcases hc with rfl | rfl
  · rw [codimDC_zero, codimC, if_pos hx']
  · rw [codimDC_one, codimC, if_neg (hx' ▸ one_ne_zero)]

/-- The standard choices behind the Morse complexes of the cubics are the restrictions of choices
over `α`, so parallel transport between these complexes is defined. -/
theorem isRestrictionAt_iiSignDataC {α : PathSegment ℝ} (hα : α.lo < α.hi) {t : ℝ}
    (ht : t ∈ Icc α.lo α.hi) :
    ComplementaryLemmas.IsRestrictionAt (DC (α.toFun t)) (iiSignDataC α hα) t := by
  exact ⟨ht, rfl, rfl, fun _ _ _ hp hxp ↦ ⟨⟨codimDC_eq hp hxp, fun u ↦
    congrArg SignType.sign (stdForm2_vertical (codimDC_eq hp hxp) u).symm⟩,
    congrArg (1 - ·) (codimDC_eq hp hxp), fun u ↦
    congrArg SignType.sign (stdForm2_vertical (congrArg (1 - ·) (codimDC_eq hp hxp)) u).symm⟩⟩

/-- In codimension zero a coorientation is a function without zeros whose sign does not jump, so on
a connected set it is positive, or negative. -/
theorem isCoorientationAlong_codim_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hS : IsPreconnected S) (θ : V → V [⋀^Fin 0]→ₗ[ℝ] ℝ) :
    IsCoorientationAlong S θ ↔ (∀ z ∈ S, 0 < θ z ![]) ∨ ∀ z ∈ S, θ z ![] < 0 := by
  have hv (v : Fin 0 → V) : v = ![] := Subsingleton.elim _ _
  constructor
  · intro h
    have hr {z : V} (hz : z ∈ S) : θ z ![] ≠ 0 := fun h0 ↦
      (h z hz).1.1 (AlternatingMap.ext fun v ↦ (hv v).symm ▸ h0)
    have key : ∀ x ∈ S, ∀ y ∈ S, 0 < θ x ![] * θ y ![] := fun x hx y hy ↦
      hS.induction₂ (fun x y ↦ 0 < θ x ![] * θ y ![]) (fun x hx ↦ (h x hx).2 _ (hr hx))
        (fun x y z _ _ _ h h' ↦ by nlinarith [mul_pos h h', sq_nonneg (θ y ![])])
        (fun x y _ _ h ↦ by rwa [mul_comm]) hx hy
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact .inl fun _ h ↦ h.elim
    · rcases (hr hx).lt_or_gt with h1 | h1
      · exact .inr fun y hy ↦ neg_of_mul_pos_right (key x hx y hy) h1.le
      · exact .inl fun y hy ↦ (mul_pos_iff_of_pos_left h1).1 (key x hx y hy)
  · refine fun h z hz ↦ ⟨⟨fun h0 ↦ ?_, fun v ⟨j, _⟩ ↦ j.elim0⟩, fun v _ ↦
      eventually_mem_nhdsWithin.mono fun z' hz' ↦ ?_⟩
    · have : θ z ![] = 0 := by rw [h0]; rfl
      rcases h with h | h
      exacts [(h z hz).ne' this, (h z hz).ne this]
    · rw [hv v]
      rcases h with h | h
      exacts [mul_pos (h z hz) (h z' hz'), mul_pos_of_neg_of_neg (h z hz) (h z' hz')]

/-- For the trivial bundle over the line, a coorientation of the preimage of `S` in `α* E` is one in
`[lo, hi] × ℝ`. -/
theorem isCoorientationAlongPullback_iff {α : PathSegment ℝ} (hα : α.lo < α.hi) {S : Set T} {k : ℕ}
    {θ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ} :
    IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S θ ↔
      IsCoorientationAlong {z | (⟨α.toFun z.1, z.2⟩ : T) ∈ S ∧ z.1 ∈ Icc α.lo α.hi} θ := by
  have hS (t : ℝ) : pullbackChart (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α.toFun t ⁻¹' S ∩
      Icc α.lo α.hi ×ˢ univ = {z | (⟨α.toFun z.1, z.2⟩ : T) ∈ S ∧ z.1 ∈ Icc α.lo α.hi} :=
    Set.ext fun _ ↦ and_congr_right fun _ ↦ and_iff_left trivial
  have key {z : ℝ × ℝ} {v : Fin k → ℝ × ℝ} :
      (∀ᶠ z' in 𝓝[{z | (⟨α.toFun z.1, z.2⟩ : T) ∈ S ∧ z.1 ∈ Icc α.lo α.hi}] z,
        0 < θ z v * θ (pullbackTransition (E := Bundle.Trivial ℝ ℝ) α.toFun z.1 z'.1 z')
          (fderivWithin ℝ (pullbackTransition (E := Bundle.Trivial ℝ ℝ) α.toFun z.1 z'.1)
            (Icc α.lo α.hi ×ˢ univ) z' ∘ v)) ↔
      ∀ᶠ z' in 𝓝[{z | (⟨α.toFun z.1, z.2⟩ : T) ∈ S ∧ z.1 ∈ Icc α.lo α.hi}] z,
        0 < θ z v * θ z' v :=
    eventually_congr (eventually_mem_nhdsWithin.mono fun z' hz' ↦ by
      rw [fderivWithin_pullbackTransition_T hα _ _ ⟨hz'.2, trivial⟩]
      rfl)
  simp only [IsCoorientationAlongPullback, IsCoorientationAlong, hS, key]
  exact ⟨fun h z hz ↦ h z hz.2 hz.1, fun h z hz hzS ↦ h z ⟨hzS, hz⟩⟩

/-- The values of a coorientation of `S` off `S` play no role. -/
theorem isCoorientationAlong_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {S : Set V} {θ θ' : V → V [⋀^Fin k]→ₗ[ℝ] ℝ} (h : EqOn θ θ' S)
    (hθ : IsCoorientationAlong S θ) : IsCoorientationAlong S θ' := by
  refine fun z hz ↦ ⟨h hz ▸ (hθ z hz).1, fun v hv ↦ ?_⟩
  filter_upwards [(hθ z hz).2 v ((h hz).symm ▸ hv), self_mem_nhdsWithin] with z' hz' hS
  rwa [h hz, h hS] at hz'

/-- The values of a coorientation of `S` over `α` at points that lie not in `S`, or not over `α`,
play no role. -/
theorem isCoorientationAlongPullback_congr {α : PathSegment ℝ} {S : Set T} {k : ℕ}
    {θ θ' : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ}
    (h : ∀ t ∈ Icc α.lo α.hi, ∀ w, (⟨α.toFun t, w⟩ : T) ∈ S → θ (t, w) = θ' (t, w))
    (hθ : IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S θ) :
    IsCoorientationAlongPullback (F := ℝ) (E := Bundle.Trivial ℝ ℝ) α S θ' := by
  refine fun z hz hzS ↦ ⟨h z.1 hz z.2 hzS ▸ (hθ z hz hzS).1, fun v hv ↦ ?_⟩
  filter_upwards [(hθ z hz hzS).2 v ((h z.1 hz z.2 hzS).symm ▸ hv), self_mem_nhdsWithin]
    with z' hz' hS
  have hz2 : θ z = θ' z := h z.1 hz z.2 hzS
  have hz3 : θ z' = θ' z' := h z'.1 hS.2.1 z'.2 hS.1
  rw [hz2] at hz'
  exact hz3 ▸ hz'

/-- On the trajectory from the maximum to the minimum of the cubic both normal frames are empty, and
a coorientation of the open descending manifold is a number, which has to be positive. -/
theorem nonempty_trajectoryCoorientation_iff (r : ℝ) :
    Nonempty (TrajectoryCoorientation ξC (0 : ℝ) ⟨0, 1 / 2⟩ {⟨0, 0⟩} {⟨0, 1⟩} (r • stdForm 0)
      (stdForm 0)) ↔ 0 < r := by
  constructor
  · rintro ⟨c⟩
    have h : 0 < r * (1 : ℝ) := c.posD
    rwa [mul_one] at h
  · intro hr
    have c : TrajectoryCoorientation ξC (0 : ℝ) ⟨0, 1 / 2⟩ {⟨0, 0⟩} {⟨0, 1⟩} (stdForm 0)
        (stdForm 0) := by
      refine trajectoryCoorientationLine rfl rfl ((S_max_min 0).ge rfl).1 ?_ ?_ (by norm_num [ξC])
      · exact span_tangentCone_top _ (fun w hw ↦ by
          obtain ⟨s, rfl⟩ : w ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hw
          exact sigmoid_mem_D 0 s rfl) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
      · exact span_tangentCone_top _ (fun w hw ↦ by
          obtain ⟨s, rfl⟩ : w ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hw
          exact sigmoid_mem_A 0 s rfl) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    exact ⟨{ c with posD := (mul_pos hr c.posD :) }⟩

/-- The level below a minimum is not attained in its fibre, so no trajectory leaves it. -/
theorem preimage_level_sq {a : ℝ} (D : MorseComplexData fSq ξSq a) :
    fSq ⁻¹' {D.level ⟨a, 0⟩} = ∅ := by
  have h := (D.level_lt ⟨a, 0⟩ ((D.mem_crit _).2 ⟨rfl, (mem_cs_sq _).2 rfl⟩)).1
  refine eq_empty_of_forall_notMem fun x hx ↦ h.not_ge ?_
  rw [← show fSq x = _ from hx, show fSq ⟨a, 0⟩ = 0 from zero_pow two_ne_zero]
  exact sq_nonneg x.2

/-- In the family of cubics that does not change, consider the trajectory over `0` from the line of
maxima to the minimum over `0`. The descending manifold of the line is open, so its normal frame is
empty, and its coorientation is a number, which has to be positive. -/
theorem nonempty_iiCoorientation_iff (r : ℝ) :
    Nonempty (IICoorientation ξC αHS 0 (1 / 2) (lineT 0) {⟨0, 1⟩} (r • one0)
      (form1 (LinearMap.fst ℝ ℝ ℝ))) ↔ 0 < r := by
  constructor
  · rintro ⟨c⟩
    have h : 0 < r * (1 : ℝ) := c.posD
    rwa [mul_one] at h
  intro hr
  have hσ : ∀ w ∈ Ioo (0 : ℝ) 1, w ∈ range Real.sigmoid := fun w hw ↦ by
    rwa [Real.range_sigmoid]
  have hD : Submodule.span ℝ (tangentConeAt ℝ (pullbackChart αHS.toFun 0 ⁻¹'
      descendingManifold ξC (lineT 0) ∩ Icc αHS.lo αHS.hi ×ˢ univ) ((0 : ℝ), (1 / 2 : ℝ))) = ⊤ := by
    rw [tangentConeAt_of_mem_nhds, Submodule.span_univ]
    refine mem_of_superset (prod_mem_nhds (Ioo_mem_nhds (a := -1) (b := 1) ?_ ?_)
      (Ioo_mem_nhds (a := 0) (b := 1) ?_ ?_)) fun z hz ↦ ⟨?_, ⟨hz.1.1.le, hz.1.2.le⟩, trivial⟩
    any_goals norm_num
    obtain ⟨s, hs⟩ := hσ z.2 hz.2
    change (⟨z.1, z.2⟩ : T) ∈ _
    rw [← hs]
    exact sigmoid_mem_D z.1 s (p := lineT 0) rfl
  have hA : Submodule.span ℝ (tangentConeAt ℝ (pullbackChart αHS.toFun 0 ⁻¹'
      ascendingManifold ξC {(⟨0, 1⟩ : T)} ∩ Icc αHS.lo αHS.hi ×ˢ univ) ((0 : ℝ), (1 / 2 : ℝ))) =
      LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by
    set S := pullbackChart αHS.toFun 0 ⁻¹' ascendingManifold ξC {(⟨0, 1⟩ : T)} ∩
      Icc αHS.lo αHS.hi ×ˢ univ
    have hmem : ∀ w ∈ Ioo (0 : ℝ) 1, (0, w) ∈ S := fun w hw ↦ by
      obtain ⟨s, rfl⟩ := hσ w hw
      exact ⟨sigmoid_mem_A 0 s rfl, ⟨by norm_num [αHS], by norm_num [αHS]⟩, trivial⟩
    have hd : ∀ d ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        (0, d) ∈ tangentConeAt ℝ S ((0 : ℝ), (1 / 2 : ℝ)) := by
      refine fun d hd ↦ mem_tangentCone_of_forall fun θ hθ ↦ ?_
      have := hmem (1 / 2 + θ * d) ⟨by nlinarith [hd.1, hd.2, hθ.1, hθ.2],
        by nlinarith [hd.1, hd.2, hθ.1, hθ.2]⟩
      simpa using this
    refine span_tangentCone_eq_ker _ (fun v hv ↦ ?_) (0, 1 / 4) (0, 1 / 4)
      (hd _ ⟨by norm_num, by norm_num⟩) (hd _ ⟨by norm_num, by norm_num⟩) fun v hv ↦
        ⟨4 * v.2, 0, Prod.ext (by simpa using hv) (by simp; ring)⟩
    refine deriv_eq_zero_of_mem_tangentCone univ_mem (hmem _ ⟨by norm_num, by norm_num⟩)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (fun w hw ↦ ?_) hv
    obtain ⟨γ, -, -, y, rfl, hy⟩ := hw.1.1
    exact tendsto_nhds_unique tendsto_const_nhds ((continuous_proj'.tendsto _).comp hy)
  exact ⟨{
    normalD := Fin.elim0
    normalA := fun _ ↦ (1, 0)
    mem := by
      obtain ⟨s, hs⟩ := hσ (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [← hs]
      exact ⟨sigmoid_mem_D 0 s (p := lineT 0) rfl, sigmoid_mem_A 0 s rfl⟩
    complD := by rw [hD, range_eq_empty, Submodule.span_empty]; exact isCompl_bot_top
    complA := by rw [hA, range_const]; exact isCompl_span_ker _ _ (by simp)
    adaptedD := fun j ↦ j.elim0
    adaptedA := fun j ↦ by rw [hD]; exact Submodule.mem_top
    posD := (mul_pos hr one_pos :)
    posA := (one_pos : (0 : ℝ) < 1)
    finrank_eq := by simp
    linearIndependent := linearIndependent_two' _ _ fun a b h ↦ by
      have h1 : a * 1 + b * 0 = 0 := congrArg Prod.fst h
      have h2 : a * 0 + b * -((1 / 2 : ℝ) ^ 2 - 1 / 2) = 0 := congrArg Prod.snd h
      exact ⟨by linarith, by linarith⟩ }⟩

lemma not_isCriticalLocus_lin {p : Set T} (hp : IsCriticalLocus fLin p) : False := by
  obtain ⟨x, hx, -⟩ := hp
  exact not_mem_cs_lin x hx

/-- Choices over `α` for the function `w`, which has no critical points: the orientation `r dw` of
the fibres. -/
def signDataLin (α : PathSegment ℝ) (hα : α.lo < α.hi) {r : ℝ} (hr : r ≠ 0) :
    IISignData fLin ξ1 α where
  fibreOrientation := fun _ ↦ lineOrientationOf r hr
  orientation := fun _ ↦ planeOrientationOf r hr
  isOrientation := fun _ _ v hv ↦ eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
    rw [fderivWithin_pullbackTransition_T hα _ _ hz']
    exact hv
  orientation_iff := fun _ _ ↦ pos_planeOrientationOf_iff hr
  codimD := fun _ ↦ 0
  codimA := fun _ ↦ 0
  codimD_eq := fun _ _ hp ↦ (not_isCriticalLocus_lin hp).elim
  codimA_eq := fun _ _ hp ↦ (not_isCriticalLocus_lin hp).elim
  coD := fun _ _ ↦ 0
  coA := fun _ _ ↦ 0
  isCoorientationD := fun _ hp ↦ (not_isCriticalLocus_lin hp).elim
  isCoorientationA := fun _ hp ↦ (not_isCriticalLocus_lin hp).elim
  normalised := fun _ _ _ hp ↦ (not_isCriticalLocus_lin hp).elim
  coorientation := fun _ _ _ _ _ h ↦ (not_isCriticalLocus_lin h.2.1).elim
  sign := fun _ ↦ 1
  sign_eq := fun _ _ _ _ _ _ _ _ _ h ↦ (not_isCriticalLocus_lin h.2.1).elim
  sign_eq_one := fun _ _ _ ↦ rfl

/-- Without critical points, the choices behind the Morse complex over `0` are the restrictions at
`t` of choices over `α` if and only if `α` is at `0` at the time `t` and the orientations agree. -/
theorem isRestrictionAt_lin_iff {α : PathSegment ℝ} (hα : α.lo < α.hi) {t r : ℝ} (hr : r ≠ 0) :
    ComplementaryLemmas.IsRestrictionAt D0 (signDataLin α hα hr) t ↔
      t ∈ Icc α.lo α.hi ∧ α.toFun t = 0 ∧ 0 < r :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (and_iff_left fun _ hx ↦ absurd hx (Finset.notMem_empty _)).trans (lineOrientation_eq_iff hr)

/-- The ascending manifold of the minimum of `w²` over `b` is its fibre. -/
lemma mem_A_sq {p : Set T} {b : ℝ} (hp : (⟨b, 0⟩ : T) ∈ p) (w : ℝ) :
    (⟨b, w⟩ : T) ∈ ascendingManifold ξSq p := by
  refine ⟨fun t ↦ w * Real.exp (-(2 * t)), fun t ↦ ?_, by simp [trivializationCoord], ⟨b, 0⟩, hp,
    ?_⟩
  · refine ((((hasDerivAt_id' t).const_mul 2).neg.exp).const_mul w).congr_deriv ?_
    show w * (Real.exp (-(2 * t)) * -(2 * 1)) = -(2 * (w * Real.exp (-(2 * t))))
    ring
  · have h : Tendsto (fun t ↦ w * Real.exp (-(2 * t))) atTop (𝓝 (w * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul w
    rw [mul_zero] at h
    exact (continuous_mk'.tendsto (b, 0)).comp (tendsto_const_nhds.prodMk_nhds h)

/-- For the family `w²`, if the vector `∂/∂w` is positive for the coorientation of the descending
manifold of the minimum, and that of the open ascending manifold is a positive number, then `α* E`
has the orientation `dt ∧ dw`. -/
theorem orientation_sq {α : PathSegment ℝ} (d : IISignData fSq ξSq α) {t : ℝ}
    (ht : t ∈ Icc α.lo α.hi) {p : Set T} (hp : IsCriticalLocus fSq p)
    (hx : (⟨α.toFun t, 0⟩ : T) ∈ p) (hD : 0 < d.coD p (t, 0) fun _ ↦ (0, 1))
    (hA : 0 < d.coA p (t, 0) fun _ ↦ (0, 1)) : d.orientation t = planeOrientation := by
  have hi : ∀ x ∈ p, morseIndex 𝓘(ℝ, ℝ) (fiberRep fSq x.proj) (trivializationCoord x) = 0 :=
    fun x _ ↦ morseIndex_of_quad (g := fun _ ↦ 0) (c := fun _ ↦ 0) (fun x ↦ by simp [fSq]) x
  have hkA : d.codimA p = 0 := d.codimA_eq p 0 hp hi
  have e : d.codimD p + d.codimA p = Module.finrank ℝ ℝ := by rw [d.codimD_eq p 0 hp hi, hkA]; rfl
  have h1 (j : Fin (d.codimD p + d.codimA p)) : Fin.append (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) j = 1 := by
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp
  have e' : Module.finrank ℝ ℝ + 1 = Module.finrank ℝ (ℝ × ℝ) := by simp
  refine ((d.orientation t).eq_or_eq_neg planeOrientation (by simp)).resolve_right fun h ↦
    not_pos_neg planeOrientation
      ((pos_planeOrientation_iff e' (Fin.append (fun _ ↦ 1) (fun _ ↦ 1) ∘ Fin.cast e.symm)).2
        ((pos_lineOrientation_iff _).2 (one_pos.trans_eq (h1 _).symm)))
      (h ▸ (d.orientation_iff t ht e' _).2 (d.normalised t ht p hp 0 hx e _ _ (fun _ ↦ ?_)
        (fun j ↦ (Fin.cast hkA j).elim0) hD hA))
  refine (span_tangentCone_top {w | fiberPoint (α.toFun t) w ∈ ascendingManifold ξSq p} (a := -1)
    (b := 1) (fun w _ ↦ mem_A_sq hx w) (by norm_num)).ge trivial

/-- Equivalent Z-paths pass through the same points. -/
lemma image_seg_eq {f ξ : T → ℝ} {h : ℝ → ℝ} {η : (b : ℝ) → TangentSpace 𝓘(ℝ) b} {x y : T}
    {γ γ' : ZPath 𝓘(ℝ) f ξ h η x y} (h : γ.Equivalent γ') :
    ⋃ i, (γ.seg i).toFun '' Icc (γ.seg i).lo (γ.seg i).hi =
      ⋃ i, (γ'.seg i).toFun '' Icc (γ'.seg i).lo (γ'.seg i).hi := by
  obtain ⟨e, h⟩ := h
  refine (iUnion_congr fun i ↦ ?_).trans ((finCongr e).surjective.iUnion_comp
    fun i ↦ (γ'.seg i).toFun '' Icc (γ'.seg i).lo (γ'.seg i).hi)
  obtain ⟨φ, -, hφ, h⟩ := h i
  rw [← hφ, ← image_comp]
  exact (image_congr h).symm

/-- The function `0`, all of whose points are critical. -/
def f0 : T → ℝ := fun _ ↦ 0

lemma mem_cs_f0 (x : T) : x ∈ fiberwiseCriticalSet f0 :=
  (fderiv_const_apply (0 : ℝ) : fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x.2 = 0)

lemma isCriticalLocus_f0 : IsCriticalLocus f0 univ :=
  ⟨⟨0, 0⟩, mem_cs_f0 _, (univ_subset_iff.1 fun x _ ↦ (isPreconnected_range
    continuous_mk').subset_connectedComponentIn ⟨(0, 0), rfl⟩ (fun y _ ↦ mem_cs_f0 y)
      ⟨(x.1, x.2), rfl⟩).symm⟩

/-- The Z-path along the parabola of height `c` between two points of the zero section. -/
def γP (c : ℝ) : ZPath 𝓘(ℝ) f0 0 h3 η3 ⟨-1, 0⟩ ⟨1, 0⟩ :=
  let γ := γG (f := f0) (ξ := 0) (g := fun t ↦ c * (1 - t ^ 2))
    (isHorizontal_σG (by fun_prop) isCriticalLocus_f0 fun _ ↦ trivial)
  { γ with
    start := fun i hi ↦ (γ.start i hi).trans (by norm_num)
    finish := fun i hi ↦ (γ.finish i hi).trans (by norm_num) }

lemma injective_γP : Function.Injective fun c ↦ ⋃ i, ((γP c).seg i).toFun ''
    Icc ((γP c).seg i).lo ((γP c).seg i).hi := by
  intro c c' h
  have h0 : (⟨0, c⟩ : T) ∈ (fun c ↦ ⋃ i, ((γP c).seg i).toFun ''
      Icc ((γP c).seg i).lo ((γP c).seg i).hi) c := by
    refine mem_iUnion.2 ⟨(1 : Fin 3), 0, ⟨?_, ?_⟩, ?_⟩
    · exact neg_nonpos.2 zero_le_one
    · exact zero_le_one (α := ℝ)
    · exact T_ext rfl (show c * (1 - 0 ^ 2) = c by ring)
  rw [h] at h0
  obtain ⟨i, t, -, h1⟩ := mem_iUnion.1 h0
  change Fin 3 at i
  fin_cases i
  · exact absurd (congrArg (fun x : T ↦ x.proj) h1) (show (-1 : ℝ) ≠ 0 by norm_num)
  · obtain rfl : t = 0 := congrArg (fun x : T ↦ x.proj) h1
    have h2 : c' * (1 - 0 ^ 2) = c := congrArg (fun x : T ↦ x.2) h1
    linarith
  · exact absurd (congrArg (fun x : T ↦ x.proj) h1) (show (1 : ℝ) ≠ 0 by norm_num)

lemma hasDerivAt_h3' (b : ℝ) : HasDerivAt (fun b : ℝ ↦ b ^ 2 - 1) (2 * b) b :=
  (hasDerivAt_sq b).sub_const 1

/-- The critical points `-1` and `1` of the base function have indices `1` and `0`. -/
theorem morseIndex_h3 : morseIndex 𝓘(ℝ) h3 (-1) = 1 ∧ morseIndex 𝓘(ℝ) h3 1 = 0 :=
  ⟨morseIndex_eq_one hasDerivAt_h3 (hasDerivAt_h3' (-1)) (by norm_num),
    morseIndex_eq_zero hasDerivAt_h3 (hasDerivAt_h3' 1) (by norm_num)⟩

/-- Non-example: if all points are critical, infinitely many Z-paths run over a flow line in the
base from one point to another, so parallel transport is not the identity. -/
theorem not_graphCounting_zero : ¬ GraphCountingAssumption 𝓘(ℝ) f0 0 h3 η3 := by
  intro h
  have hcrit {b : ℝ} (hb : b ^ 2 - 1 = 0) : mfderiv 𝓘(ℝ) 𝓘(ℝ) h3 b = 0 := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_eq_zero_iff hasDerivAt_h3 b).2 hb
  obtain ⟨-, ⟨d⟩, hc⟩ := h.transport _ isBaseFlowLine_id (hcrit (by norm_num))
    (hcrit (by norm_num)) (morseIndex_h3.1.trans (congrArg (· + 1) morseIndex_h3.2.symm))
  have h1 := hc d ⟨-1, 0⟩ ⟨1, 0⟩ (mem_cs_f0 _) (mem_cs_f0 _) rfl rfl rfl
  rw [if_pos ⟨univ, isCriticalLocus_f0, trivial, trivial⟩] at h1
  unfold ZPath.count at h1
  extract_lets Z cl at h1
  have hinf : (cl '' {γ | γ.1.sign 𝓘(ℝ) d = 1}).Infinite := by
    refine infinite_of_injective_forall_mem (f := fun c : ℝ ↦ cl ⟨γP c, rfl, rfl, fun i t ht ↦ ?_⟩)
      (fun c c' h ↦ ?_) fun c ↦ ⟨_, ?_, rfl⟩
    · change Fin 3 at i
      fin_cases i
      · exact ⟨-1, by norm_num, rfl⟩
      · exact ⟨t, ht, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
    · exact injective_γP (congrArg (Quot.lift (fun γ : Z ↦ ⋃ i, (γ.1.seg i).toFun ''
        Icc (γ.1.seg i).lo (γ.1.seg i).hi) fun _ _ h ↦ image_seg_eq h) h)
    · exact Finset.prod_eq_one fun i _ ↦ ite_eq_right_iff.2 fun hi ↦
        sign_eq_one_of_critical d (((γP c).flowLine i hi).1) fun _ _ ↦ mem_cs_f0 _
  have := hinf.to_subtype
  rw [Nat.card_eq_zero_of_infinite] at h1
  omega

end

section HandleSlide

open ComplementaryLemmas.ZPath.HandleSlide

/-- Non-example: a handle slide. The critical values are constant along the critical loci, and they
tell the loci of the two saddles apart. But over `α` a Z-path runs from one of these loci to the
other, so parallel transport is not the identity. -/
theorem handleSlide_not_graphCounting :
    (∀ p, IsCriticalLocus f p → ∃ c, ∀ x ∈ p, f x = c) ∧
      ¬ GraphCountingAssumption 𝓘(ℝ) f ξ h3 η3 := by
  have value (p) (hp : IsCriticalLocus f p) : ∃ c, ∀ x ∈ p, f x = c := by
    rcases isCriticalLocus_iff_locus.1 hp with rfl | rfl
    · exact ⟨0, fun x hx ↦ by rw [f, show x.2 = _ from hx]; simp⟩
    · exact ⟨1 / 3 - 1 / 2, fun x hx ↦ by rw [f, show x.2 = _ from hx]; simp⟩
  refine ⟨value, fun A ↦ ?_⟩
  have stop (b : ℝ) (hb : b ^ 2 = 1) : mfderiv 𝓘(ℝ) 𝓘(ℝ) h3 b = 0 :=
    mfderiv_eq_fderiv.trans ((fderiv_eq_zero_iff hasDerivAt_h3 b).2 (sub_eq_zero.2 hb))
  obtain ⟨-, ⟨d⟩, count⟩ := A.transport α isBaseFlowLine_id (stop _ (by norm_num [α]))
    (stop _ (by norm_num [α])) (by rw [show α.toFun α.lo = -1 from rfl,
      show α.toFun α.hi = 1 from rfl, morseIndex_h3.1, morseIndex_h3.2])
  have saddle (w : Fin 2 → ℝ) (b : ℝ) (hw : w = ![0, 0] ∨ w = ![1, 0]) :=
    And.intro ((mem_fiberwiseCriticalSet_iff ⟨b, w⟩).2 hw) (morseIndex_fiberRep b hw)
  have one := count_slide d
  obtain ⟨hx, ix⟩ := saddle ![0, 0] (-1) (.inl rfl)
  obtain ⟨hy, iy⟩ := saddle ![1, 0] 1 (.inr rfl)
  have zero := (count d _ _ hx hy rfl rfl (ix.trans iy.symm)).trans (if_neg fun ⟨p, hp, hp'⟩ ↦ by
    obtain ⟨c, hc⟩ := value p hp
    have := (hc _ hp'.1).trans (hc _ hp'.2).symm
    norm_num [f] at this)
  exact absurd ((congrArg Int.natAbs zero).symm.trans one) zero_ne_one

end HandleSlide

section SlideComplex

open ComplementaryLemmas.ZPath.SlideComplex
open ComplementaryLemmas.ZPath.HandleSlide (h η α isBaseFlowLine)

/-- No critical point of this family has an index above one. -/
theorem boundary_comp_boundary_slide {σ : ℝ} (hσ : σ ^ 2 = 1) (k : ℕ) :
    (morseData hσ).boundary k ∘ₗ (morseData hσ).boundary (k + 1) = 0 :=
  Finsupp.lhom_ext' fun x ↦ by
    obtain ⟨i, hi, -⟩ := (ComplementaryLemmas.ZPath.SlideComplex.mem_critOfIndex hσ).1 x.2
    have := (by decide : ∀ i, codimA i ≤ 1) i
    omega

/-- The value of a generator at a critical point. -/
theorem gen_pt_slide {σ : ℝ} (hσ : σ ^ 2 = 1) {k : ℕ} (i j : Fin 4) (hi : codimA i = k)
    (hj : codimA j = k) :
    (morseData hσ).gen (pt hσ i hi) (pt hσ j hj) = if i = j then 1 else 0 := by
  classical
  refine Finsupp.single_apply.trans (if_congr ⟨fun e ↦ ?_, fun e ↦ by subst e; rfl⟩ rfl rfl)
  exact crit_injective (congrArg (fun z : (morseData hσ).critOfIndex k ↦ z.1.2) e)

/-- A handle slide in a family with two saddles and two minima. Parallel transport is a map between
the Morse complexes of the two fibres, whose boundary operators are not zero. It sends the upper
saddle to the sum of both saddles, and every other critical point to itself. -/
theorem exists_hom_slide :
    ∃ Φ : (morseData sq_neg_one).complex (boundary_comp_boundary_slide _) ⟶
        (morseData (one_pow 2)).complex (boundary_comp_boundary_slide _),
      (∃ hα : α.IsBaseFlowLine 𝓘(ℝ) η, ∀ k, Φ.f k = ModuleCat.ofHom
        ((morseData sq_neg_one).parallelTransport 𝓘(ℝ) (morseData (one_pow 2)) h η α hα signData
          (isRestrictionAt _) (isRestrictionAt _) k)) ∧
      (morseData sq_neg_one).boundary 0 ≠ 0 ∧ (morseData (one_pow 2)).boundary 0 ≠ 0 ∧
      transport 1 ((morseData sq_neg_one).gen (pt sq_neg_one (k := 1) 0 rfl)) =
        (morseData (one_pow 2)).gen (pt (one_pow 2) (k := 1) 0 rfl) +
          (morseData (one_pow 2)).gen (pt (one_pow 2) (k := 1) 1 rfl) ∧
      ∀ k i (hi : codimA i = k), i ≠ 0 → transport k ((morseData sq_neg_one).gen
        (pt sq_neg_one i hi)) = (morseData (one_pow 2)).gen (pt (one_pow 2) i hi) := by
  have d {σ : ℝ} (hσ : σ ^ 2 = 1) (k : ℕ) :
      ((morseData hσ).complex (boundary_comp_boundary_slide hσ)).d (k + 1) k =
        ModuleCat.ofHom ((morseData hσ).boundary k) :=
    ChainComplex.of_d (fun k ↦ ModuleCat.of ℤ ((morseData hσ).Chains k))
      (fun k ↦ ModuleCat.ofHom ((morseData hσ).boundary k)) k
  have number {k : ℕ} (z : (morseData (one_pow 2)).critOfIndex k) :
      ∃ j hj, pt (one_pow 2) j hj = z :=
    have ⟨j, hj, e⟩ := (ComplementaryLemmas.ZPath.SlideComplex.mem_critOfIndex (one_pow 2)).1 z.2
    ⟨j, hj, Subtype.ext e⟩
  refine ⟨ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (transport k)) fun k ↦ ?_,
    ⟨isBaseFlowLine le_rfl (show (-1 : ℝ) < 1 by norm_num) le_rfl, fun _ ↦ rfl⟩,
    boundary_ne_zero _, boundary_ne_zero _, Finsupp.ext fun z ↦ ?_,
    fun k i hi h ↦ Finsupp.ext fun z ↦ ?_⟩
  · rw [d, d]
    exact ModuleCat.hom_ext (boundary_comp_transport k)
  · obtain ⟨j, hj, rfl⟩ := number z
    refine (transport_gen 0 rfl j hj).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (gen_pt_slide (one_pow 2) 0 j rfl hj) (gen_pt_slide (one_pow 2) 1 j rfl hj)).symm)
    revert j
    decide
  · obtain ⟨j, hj, rfl⟩ := number z
    rw [transport_gen, gen_pt_slide]
    simp [h]

end SlideComplex

section OddSlide

open ComplementaryLemmas.ZPath.OddSlide

/-- The source writes the coorientation of the level surface, here taken positive on `-ξ`, last. For
a fibre of even dimension this gives the same sign. -/
theorem iiSign_last {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {ξ : TotalSpace F E → F} {α : PathSegment B}
    {t₀ : ℝ} {w₀ : F} {p q : Set (TotalSpace F E)} {k i : ℕ} {ωD : (ℝ × F) [⋀^Fin k]→ₗ[ℝ] ℝ}
    {ωA : (ℝ × F) [⋀^Fin i]→ₗ[ℝ] ℝ} (c : IICoorientation ξ α t₀ w₀ p q ωD ωA)
    (o : Orientation ℝ (ℝ × F) (Fin (Module.finrank ℝ (ℝ × F)))) (hF : Even (Module.finrank ℝ F)) :
    (SignType.sign (o.someVector (Fin.append (Fin.append c.normalD c.normalA)
      (fun _ : Fin 1 ↦ ((0 : ℝ), -ξ (pullbackChart α.toFun t₀ (t₀, w₀)))) ∘
        Fin.cast c.finrank_eq.symm)) : ℤ) = c.sign o := by
  have h := c.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, add_comm 1, Nat.add_right_cancel_iff] at h
  rw [ComplementaryLemmas.ZPath.sign_last, h, hF.neg_one_pow, one_mul]

/-- In a fibre of odd dimension the place of `-ξ` matters. For a family on a space of dimension
three, parallel transport sends a saddle `p` to `p + q` and commutes with the boundary operators.
With `-ξ` in the last place the sign of the trajectory from `p` to `q` would be `-1`, but no map
that sends `p` to `p - q` commutes with them. -/
theorem iiSign_order :
    transport 1 ((morseData (-1)).gen (saddle (-1))) =
      (morseData 1).gen (saddle 1) + (morseData 1).gen (saddle' 1) ∧
    (morseData 1).boundary 0 ∘ₗ transport 1 = transport 0 ∘ₗ (morseData (-1)).boundary 0 ∧
    (∀ t w p q i (h : IsIIPoint f ξ ComplementaryLemmas.ZPath.HandleSlide.α t w p q i),
      let c := signData.coorientation t w p q i h
      (SignType.sign ((signData.orientation t).someVector (Fin.append
        (Fin.append c.normalD c.normalA) (fun _ : Fin 1 ↦ ((0 : ℝ), -ξ ⟨t, w⟩)) ∘
          Fin.cast c.finrank_eq.symm)) : ℤ) = -1) ∧
    ∀ T : (morseData (-1)).Chains 1 →ₗ[ℤ] (morseData 1).Chains 1,
      T ((morseData (-1)).gen (saddle (-1))) =
        (morseData 1).gen (saddle 1) - (morseData 1).gen (saddle' 1) →
      (morseData 1).boundary 0 ∘ₗ T ≠ transport 0 ∘ₗ (morseData (-1)).boundary 0 := by
  refine ⟨transport_saddle, boundary_comp_transport, fun _ _ _ _ _ ↦ sign_eq_neg_one,
    fun T hT h ↦ ?_⟩
  have := eq_one_of_comp_eq (c := -1) (hT.trans (by rw [neg_one_smul, sub_eq_add_neg]; rfl)) h
  norm_num at this

end OddSlide

end ZPathSanity

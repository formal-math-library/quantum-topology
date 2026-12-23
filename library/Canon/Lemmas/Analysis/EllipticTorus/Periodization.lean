/-
Periodisation of functions supported in the open unit cube.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Algebra.Order.Floor
import Canon.Lemmas.Analysis.EllipticTorus.Periodic

/-!
# Periodisation

`periodize f x = f (fract x)`, the fractional part taken in every coordinate.  If the support
of `f` has closure inside the open unit cube, this periodic function is as smooth as `f`, agrees
with `f` on the closed cube, has derivative the periodisation of that of `f`, and its coefficients
are the integrals of `exp (-2 π i n · x) • f x` over the cube.

## Main results

* `EllipticTorus.contDiff_periodize`, `EllipticTorus.fderiv_periodize`.
* `EllipticTorus.coeff_periodize`, `EllipticTorus.coeff_periodize_eq_integral`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace EllipticTorus

variable {ι E : Type*}

/-- The open unit cube. -/
def openCube (ι : Type*) : Set (ι → ℝ) := univ.pi fun _ => Ioo 0 1

/-- The periodic function with the values of `f` on the cube `[0, 1) ^ ι`. -/
def periodize (f : (ι → ℝ) → E) (x : ι → ℝ) : E := f fun i => Int.fract (x i)

/-- A periodisation is periodic. -/
theorem isPeriodic_periodize (f : (ι → ℝ) → E) : IsPeriodic (periodize f) := fun x n =>
  congrArg f (funext fun i => Int.fract_add_intCast (x i) (n i))

/-- On the open cube the fractional part is the identity. -/
theorem periodize_of_mem_openCube (f : (ι → ℝ) → E) {x : ι → ℝ} (hx : x ∈ openCube ι) :
    periodize f x = f x :=
  congrArg f (funext fun i => Int.fract_eq_self.2 ⟨(hx i (mem_univ i)).1.le, (hx i (mem_univ i)).2⟩)

/-- Near a point with no integral coordinate the periodisation is a translate. -/
theorem periodize_eventuallyEq_translate [Finite ι] (f : (ι → ℝ) → E) {x : ι → ℝ}
    (hx : ∀ i, Int.fract (x i) ≠ 0) :
    periodize f =ᶠ[𝓝 x] fun y => f (y - fun i => (⌊x i⌋ : ℝ)) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, ⌊y i⌋ = ⌊x i⌋ := eventually_all.2 fun i => by
    have hI : ∀ᶠ t in 𝓝 (x i), t ∈ Ioo (⌊x i⌋ : ℝ) (⌊x i⌋ + 1) :=
      Ioo_mem_nhds ((Int.floor_le (x i)).lt_of_ne fun e => hx i (by
        rw [Int.fract, e, sub_self])) (Int.lt_floor_add_one _)
    exact ((continuous_apply i).tendsto x).eventually
      (hI.mono fun t ht => Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩)
  exact h.mono fun y hy => congrArg f (funext fun i => by
    show Int.fract (y i) = y i - (⌊x i⌋ : ℝ)
    rw [← hy i, Int.self_sub_floor])

/-- Near a point with an integral coordinate the fractional part stays outside a closed subset
of the open cube. -/
theorem eventually_fract_notMem [Finite ι] {K : Set (ι → ℝ)} (hKc : IsClosed K)
    (hK : K ⊆ openCube ι) {x : ι → ℝ} {i : ι} (hi : Int.fract (x i) = 0) :
    ∀ᶠ y in 𝓝 x, (fun j => Int.fract (y j)) ∉ K := by
  have : Fintype ι := Fintype.ofFinite ι
  have hKcp : IsCompact K := isCompact_Icc.of_isClosed_subset hKc fun y hy =>
    ⟨fun j => (hK hy j (mem_univ j)).1.le, fun j => (hK hy j (mem_univ j)).2.le⟩
  have hJ : IsClosed ((fun y : ι → ℝ => y i) '' K) :=
    (hKcp.image (continuous_apply i)).isClosed
  have hk : x i = (⌊x i⌋ : ℝ) := by rw [Int.fract, sub_eq_zero] at hi; exact hi
  have h1 : ∀ᶠ t in 𝓝 (x i), t - (⌊x i⌋ : ℝ) ∉ (fun y : ι → ℝ => y i) '' K :=
    (continuous_sub_right (⌊x i⌋ : ℝ)).continuousAt.eventually
      (hJ.isOpen_compl.mem_nhds fun ⟨y, hy, he⟩ => by
        have h := (hK hy i (mem_univ i)).1
        simp only [← hk, sub_self] at he
        exact h.ne' he)
  have h2 : ∀ᶠ t in 𝓝 (x i), t - (⌊x i⌋ : ℝ) + 1 ∉ (fun y : ι → ℝ => y i) '' K :=
    (show Continuous fun t : ℝ => t - (⌊x i⌋ : ℝ) + 1 by fun_prop).continuousAt.eventually
      (hJ.isOpen_compl.mem_nhds fun ⟨y, hy, he⟩ => by
        have h := (hK hy i (mem_univ i)).2
        simp only [← hk, sub_self, zero_add] at he
        exact h.ne he)
  have h3 : ∀ᶠ t in 𝓝 (x i), t ∈ Ioo ((⌊x i⌋ : ℝ) - 1) ((⌊x i⌋ : ℝ) + 1) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  refine ((continuous_apply i).tendsto x).eventually ((h1.and h2).and h3) |>.mono ?_
  rintro y ⟨⟨hy1, hy2⟩, hy3, hy4⟩ hmem
  rcases lt_or_ge (y i) (⌊x i⌋ : ℝ) with hlt | hge
  · refine hy2 ⟨_, hmem, ?_⟩
    show Int.fract (y i) = _
    rw [Int.fract, Int.floor_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
      ((⌊x i⌋ - 1 : ℤ) : ℝ) ≤ y i ∧ y i < ((⌊x i⌋ - 1 : ℤ) : ℝ) + 1)]
    push_cast
    ring
  · refine hy1 ⟨_, hmem, ?_⟩
    show Int.fract (y i) = _
    rw [Int.fract, Int.floor_eq_iff.2 ⟨hge, hy4⟩]

variable [Zero E]

/-- Near a point with an integral coordinate the periodisation vanishes. -/
theorem periodize_eventuallyEq_zero [Finite ι] {f : (ι → ℝ) → E}
    (hf : tsupport f ⊆ openCube ι) {x : ι → ℝ} {i : ι} (hi : Int.fract (x i) = 0) :
    periodize f =ᶠ[𝓝 x] 0 :=
  (eventually_fract_notMem (isClosed_tsupport f) hf hi).mono fun _ hy =>
    image_eq_zero_of_notMem_tsupport (f := f) hy

/-- On the closed cube the periodisation is the function. -/
theorem periodize_of_mem_Icc {f : (ι → ℝ) → E} (hf : tsupport f ⊆ openCube ι) {x : ι → ℝ}
    (hx : x ∈ Icc 0 1) : periodize f x = f x := by
  by_cases ho : x ∈ openCube ι
  · exact periodize_of_mem_openCube f ho
  · rw [image_eq_zero_of_notMem_tsupport (f := f) fun h => ho (hf h)]
    refine image_eq_zero_of_notMem_tsupport (f := f) fun h => ho fun j _ => ?_
    have h1 := (hf h j (mem_univ j)).1
    have h2 : x j ≠ 1 := fun e => by simp [e] at h1
    refine ⟨(hx.1 j).lt_of_ne fun e => ?_, (hx.2 j).lt_of_ne h2⟩
    simp [← e] at h1

end EllipticTorus

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The periodisation of a function of class `C^k` supported in the open cube is of class
`C^k`. -/
theorem contDiff_periodize {k : WithTop ℕ∞} {f : (ι → ℝ) → E} (hf : tsupport f ⊆ openCube ι)
    (hd : ContDiff ℝ k f) : ContDiff ℝ k (periodize f) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : ∃ i, Int.fract (x i) = 0
  · obtain ⟨i, hi⟩ := hx
    exact contDiffAt_const.congr_of_eventuallyEq (periodize_eventuallyEq_zero hf hi)
  · exact ((hd.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (periodize_eventuallyEq_translate f fun i hi => hx ⟨i, hi⟩)

omit [Fintype ι] in
/-- A directional derivative is supported where the function is. -/
theorem tsupport_fderiv_apply_subset_openCube {f : (ι → ℝ) → E} (hf : tsupport f ⊆ openCube ι)
    (v : ι → ℝ) : tsupport (fun x => fderiv ℝ f x v) ⊆ openCube ι := by
  refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport f)).trans hf
  by_contra hxf
  exact hx (by simp [(notMem_tsupport_iff_eventuallyEq.1 hxf).fderiv_eq])

/-- Differentiation commutes with periodisation. -/
theorem fderiv_periodize {f : (ι → ℝ) → E} (hf : tsupport f ⊆ openCube ι) (v : ι → ℝ) :
    (fun x => fderiv ℝ (periodize f) x v) = periodize fun x => fderiv ℝ f x v := by
  funext x
  by_cases hx : ∃ i, Int.fract (x i) = 0
  · obtain ⟨i, hi⟩ := hx
    rw [(periodize_eventuallyEq_zero (tsupport_fderiv_apply_subset_openCube hf v) hi).eq_of_nhds,
      (periodize_eventuallyEq_zero hf hi).fderiv_eq]
    simp
  · rw [(periodize_eventuallyEq_translate f fun i hi => hx ⟨i, hi⟩).fderiv_eq,
      fderiv_comp_sub]
    rfl

end Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficients of a periodisation are those of the function over the cube. -/
theorem coeff_periodize {f : (ι → ℝ) → E} (hf : tsupport f ⊆ openCube ι) :
    coeff (periodize f) = coeff f :=
  coeff_congr ((ae_restrict_mem measurableSet_unitCube).mono fun _ hx =>
    periodize_of_mem_Icc hf (unitCube_subset_Icc hx))

/-- For a function supported in the open cube the coefficients are integrals over the space. -/
theorem coeff_periodize_eq_integral {f : (ι → ℝ) → E} (hf : tsupport f ⊆ openCube ι)
    (n : ι → ℤ) : coeff (periodize f) n = ∫ x, character (-n) x • f x := by
  rw [coeff_periodize hf]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (f := f) fun h => hx fun i _ =>
    ⟨(hf h i (mem_univ i)).1, (hf h i (mem_univ i)).2.le⟩, smul_zero]

end EllipticTorus

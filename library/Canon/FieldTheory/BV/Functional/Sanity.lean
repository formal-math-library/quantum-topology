import Canon.FieldTheory.BV.Functional
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.Tensor
import Canon.Lemmas.FurtherTheory.BV.LaplacianLaws
import Canon.Lemmas.FurtherNotions.MathlibLinks.FieldDistribution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Canon.Lemmas.FieldTheory.BV.ProperSupport

/-!
# Tests for functionals on fields

Fields on a point with one basis vector of degree `0` and one of degree `1`, where functionals are
polynomials in an even and an odd variable; point evaluations and pairings by integration on
Euclidean space; and the laws of the BV Laplacian on any manifold.

A support is proper exactly if its projections to the single factors are proper maps, and exactly if
the functional is defined on every smooth array with compact support in one of the points.  The
local functionals have this in every degree.  The sum over the triples `(j, j, 0)` has not, although
its projections that forget one point are proper, and its contraction with a smooth kernel is not
defined.
-/

namespace BVTheory.FunctionalTests

open scoped Manifold ContDiff Topology
open MeasureTheory Finset

noncomputable section

/-- Euclidean space as the manifold. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The trivial bundle with basis vectors of the given degrees. -/
abbrev trivialBundle (n : ℕ) {N : ℕ} (deg : Fin N → ℤ) : FieldBundle n (Space n) where
  size := N
  degree := deg
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

theorem isSmoothKernel_iff {n N k : ℕ} {deg : Fin N → ℤ}
    (s : Kernel (trivialBundle n deg) k) : IsSmoothKernel s ↔ ContDiff ℝ ∞ s := by
  have hc : ∀ x : Fin k → Space n, extChartAt (powModel n k) x = PartialEquiv.refl _ := fun x => by
    ext <;> simp [extChartAt, ModelWithCorners.pi, piChartedSpace_chartAt,
      OpenPartialHomeomorph.pi, powModel, PartialEquiv.pi, chartAt_self_eq]
  have hr : Set.range (powModel n k) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨x, ?_⟩
    funext i
    rfl
  constructor
  · intro h
    rw [contDiff_iff_contDiffAt]
    intro x
    have := (contMDiffAt_iff.mp (h x)).2
    rw [hc x, hr] at this
    simpa [contDiffWithinAt_univ, chartAt_self_eq] using this
  · intro h x
    rw [contMDiffAt_iff, hc x, hr]
    refine ⟨h.continuous.continuousAt, ?_⟩
    simpa [contDiffWithinAt_univ, chartAt_self_eq] using h.contDiffAt

open scoped Classical in
/-- The evaluation at `p` with coefficients `c`, zero on arrays that are not smooth. -/
def evalAt {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n) (c : (Fin k → Fin N) → ℝ) :
    Functional (trivialBundle n deg) k :=
  fun s => if IsSmoothKernel s then ∑ α, c α * s p α else 0

theorem evalAt_apply {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n)
    (c : (Fin k → Fin N) → ℝ) {s : Kernel (trivialBundle n deg) k} (hs : IsSmoothKernel s) :
    evalAt p c s = ∑ α, c α * s p α :=
  if_pos hs

theorem projectKernel_trivialBundle {n N k : ℕ} {deg : Fin N → ℤ}
    (s : Kernel (trivialBundle n deg) k) : (trivialBundle n deg).projectKernel s = s := by
  funext x α
  show ∑ β : Fin k → Fin N, (∏ i, (1 : Matrix (Fin N) (Fin N) ℝ) (α i) (β i)) * s x β = s x α
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul]
  · simp

theorem evalAt_eq_zero {n N k : ℕ} {deg : Fin N → ℤ} {p : Fin k → Space n}
    (c : (Fin k → Fin N) → ℝ) {s : Kernel (trivialBundle n deg) k} (hs : p ∉ tsupport s) :
    evalAt p c s = 0 := by
  unfold evalAt
  split
  · rw [image_eq_zero_of_notMem_tsupport hs]
    simp
  · rfl

theorem distSupport_evalAt_subset {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n)
    (c : (Fin k → Fin N) → ℝ) :
    distSupport (evalAt (deg := deg) p c) ⊆ {p} := by
  intro x hx
  by_contra h
  obtain ⟨s, -, hsub, hne⟩ := hx {p}ᶜ isClosed_singleton.isOpen_compl h
  exact hne (evalAt_eq_zero c fun hp => hsub hp rfl)

theorem exists_isTestKernel {n N k : ℕ} (deg : Fin N → ℤ) (α : Fin k → Fin N)
    (p : Fin k → Space n) {W : Set (Fin k → Space n)} (hW : IsOpen W) (hp : p ∈ W) :
    ∃ s : Kernel (trivialBundle n deg) k, IsTestKernel s ∧ tsupport s ⊆ W ∧
      ∀ β, s p β = if β = α then 1 else 0 := by
  obtain ⟨f, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hW.mem_nhds hp)
  have hsup : Function.support (fun x β => f x * if β = α then (1 : ℝ) else 0) ⊆
      Function.support f := fun x hx h => hx (by funext β; simp [show f x = 0 from h])
  refine ⟨fun x β => f x * if β = α then 1 else 0, ⟨(isSmoothKernel_iff _).mpr ?_, ?_⟩, ?_, ?_⟩
  · exact contDiff_pi.mpr fun β => h3.mul contDiff_const
  · exact h2.mono hsup
  · exact (closure_mono hsup).trans h1
  · intro β
    simp [h5]

/-- Evaluation at `p` with a coefficient that is not zero has support `{p}`. -/
theorem distSupport_evalAt {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n)
    (c : (Fin k → Fin N) → ℝ) {α : Fin k → Fin N} (hα : c α ≠ 0) :
    distSupport (evalAt (deg := deg) p c) = {p} := by
  refine (distSupport_evalAt_subset p c).antisymm ?_
  rintro x rfl W hW hp
  obtain ⟨s, hs, hsub, hval⟩ := exists_isTestKernel deg α x hW hp
  refine ⟨s, hs, hsub, ?_⟩
  rw [evalAt_apply _ _ hs.1]
  simp [hval, hα]

open scoped Classical in
/-- One on the arrays on the line that are not smooth, zero on those that are. -/
def rough : Functional (trivialBundle 1 ![0]) 1 := fun s => if IsSmoothKernel s then 0 else 1

/-- Only test kernels count for the support: values on arrays that are not smooth give none. -/
theorem distSupport_rough : distSupport rough = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, hs, -, hne⟩ := hx Set.univ isOpen_univ trivial
  exact hne (if_pos hs.1)

theorem isAdmissible_evalAt {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n)
    (c : (Fin k → Fin N) → ℝ) {s : Kernel (trivialBundle n deg) k} (hs : IsSmoothKernel s) :
    IsAdmissible (evalAt p c) s :=
  ⟨hs, ((Set.finite_singleton p).subset
    (Set.inter_subset_right.trans (distSupport_evalAt_subset p c))).isCompact⟩

/-- A point evaluation is a functional. -/
theorem isDistribution_evalAt {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n)
    (c : (Fin k → Fin N) → ℝ) : IsDistribution (evalAt (deg := deg) p c) where
  map_add s t hs ht := by
    have hst : IsSmoothKernel (s + t) := (isSmoothKernel_iff _).mpr
      (((isSmoothKernel_iff s).mp hs.1).add ((isSmoothKernel_iff t).mp ht.1))
    rw [evalAt_apply _ _ hs.1, evalAt_apply _ _ ht.1, evalAt_apply _ _ hst,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [Pi.add_apply, Pi.add_apply, mul_add]
  map_smul a s hs := by
    have has : IsSmoothKernel (a • s) :=
      (isSmoothKernel_iff _).mpr (((isSmoothKernel_iff s).mp hs.1).const_smul a)
    rw [evalAt_apply _ _ hs.1, evalAt_apply _ _ has, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  apply_of_not_isAdmissible s hs := by
    have : ¬IsSmoothKernel s := fun h => hs (isAdmissible_evalAt p c h)
    simp [evalAt, this]
  apply_of_disjoint s hs hd := by
    by_cases h : ∃ α, c α ≠ 0
    · obtain ⟨α, hα⟩ := h
      rw [distSupport_evalAt p c hα] at hd
      exact evalAt_eq_zero c (Set.disjoint_singleton_right.mp hd)
    · push Not at h
      simp [evalAt, h]
  apply_projectKernel s _ := by rw [projectKernel_trivialBundle]
  contDiff_family m σ hσ _ := by
    have hs : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    have ht : ContMDiff (𝓡 m) 𝓘(ℝ, (Fin k → Fin N) → ℝ) ∞ fun t => σ t p :=
      hσ.comp (contMDiff_id.prodMk contMDiff_const)
    simp only [evalAt, hs, if_true]
    exact ContDiff.sum fun α _ =>
      contDiff_const.mul (contDiff_pi.mp (contMDiff_iff_contDiff.mp ht) α)

/-- A point evaluation is a functional on the fields over exactly the opens that contain it. -/
theorem hasCompactSupportIn_evalAt_iff {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n)
    (c : (Fin k → Fin N) → ℝ) {α : Fin k → Fin N} (hα : c α ≠ 0) (U : Set (Space n)) :
    HasCompactSupportIn (evalAt (deg := deg) p c) U ↔ ∀ i, p i ∈ U := by
  rw [HasCompactSupportIn, distSupport_evalAt p c hα]
  constructor
  · rintro ⟨C, hC, -, h⟩ i
    exact hC (h rfl i trivial)
  · intro h
    exact ⟨Set.range p, Set.range_subset_iff.mpr h, (Set.finite_range p).isCompact,
      fun x hx i _ => by rw [Set.mem_singleton_iff.mp hx]; exact ⟨i, rfl⟩⟩

/-- A point evaluation has proper support. -/
theorem hasProperSupport_evalAt {n N k : ℕ} {deg : Fin N → ℤ} (p : Fin k → Space n)
    (c : (Fin k → Fin N) → ℝ) : HasProperSupport (evalAt (deg := deg) p c) :=
  fun _ _ _ => ((Set.finite_singleton p).subset
    (Set.inter_subset_left.trans (distSupport_evalAt_subset p c))).isCompact

/-- The point of the line with coordinate `a`, alone. -/
def onLine (a : ℝ) : Fin 1 → Space 1 := fun _ => EuclideanSpace.single 0 a

theorem contDiff_onLine : ContDiff ℝ ∞ onLine :=
  contDiff_pi.mpr fun _ => (contDiff_piLp 2).mpr fun i => by
    rw [Subsingleton.elim i 0]
    simp only [onLine, PiLp.single_apply, if_pos]
    exact contDiff_id

open scoped Classical in
/-- A linear form on the Taylor series at the origin of a component, as a functional. -/
def jetDual (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) : Functional (trivialBundle 1 ![0]) 1 :=
  fun s => if IsSmoothKernel s then
    L fun j => iteratedDeriv j (fun a => s (onLine a) fun _ => 0) 0 else 0

/-- Continuity is no consequence of the other laws: some functional is linear, zero outside its
domain, local and sees only the projection, and is no distribution. -/
theorem exists_linear_not_isDistribution :
    ∃ F : Functional (trivialBundle 1 ![0]) 1,
      ((∀ s t, IsAdmissible F s → IsAdmissible F t → F (s + t) = F s + F t) ∧
        (∀ (c : ℝ) s, IsAdmissible F s → F (c • s) = c * F s) ∧
        (∀ s, ¬IsAdmissible F s → F s = 0) ∧
        (∀ s, IsAdmissible F s → Disjoint (tsupport s) (distSupport F) → F s = 0) ∧
        ∀ s, IsAdmissible F s → F ((trivialBundle 1 ![0]).projectKernel s) = F s) ∧
      ¬IsDistribution F := by
  -- a linear form that is `1` on the powers of `0` and `0` on those of every other number
  have hli : LinearIndependent ℝ fun t : ℝ => fun j : ℕ => t ^ j := by
    have h := linearIndependent_monoidHom (Multiplicative ℕ) ℝ
    exact h.comp (powersHom ℝ) (powersHom ℝ).injective
  obtain ⟨L, hL0, hL⟩ : ∃ L : (ℕ → ℝ) →ₗ[ℝ] ℝ,
      L (fun j => (0 : ℝ) ^ j) ≠ 0 ∧ ∀ t ≠ (0 : ℝ), L (fun j => t ^ j) = 0 := by
    obtain ⟨L, h0, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (hli.notMem_span_image (s := {(0 : ℝ)}ᶜ) (x := 0) (by simp)) inferInstance
    exact ⟨L, h0, fun t ht => (Submodule.mem_bot ℝ).1 (hp ▸ Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨t, ht, rfl⟩))⟩
  set F := jetDual L with hF
  -- the family of exponentials, cut off near the origin
  let σ : ContDiffBump (0 : ℝ) → ℝ → Kernel (trivialBundle 1 ![0]) 1 :=
    fun b t y _ => b (y 0 0) * Real.exp (t * y 0 0)
  have hcoord : ∀ a, onLine a 0 0 = a := fun a => by simp [onLine]
  have hsm : ∀ b t, IsSmoothKernel (σ b t) := fun b t => (isSmoothKernel_iff _).mpr <|
    contDiff_pi.mpr fun _ => by
      have hp : ContDiff ℝ ∞ fun y : Fin 1 → Space 1 => y 0 0 :=
        (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp (contDiff_apply ℝ (Space 1) (0 : Fin 1))
      exact (b.contDiff.comp hp).mul (contDiff_const.mul hp).exp
  have hval : ∀ b t, F (σ b t) = L fun j => t ^ j := by
    intro b t
    simp only [hF, jetDual, if_pos (hsm b t)]
    refine congrArg L (funext fun j => ?_)
    have e : (fun a => σ b t (onLine a) fun _ => (0 : Fin 1)) =ᶠ[𝓝 0]
        fun a => Real.exp (t * a) := by
      filter_upwards [b.eventuallyEq_one] with a ha
      simp only [σ, hcoord]
      rw [show b a = 1 from ha, one_mul]
    rw [e.iteratedDeriv_eq j, iteratedDeriv_exp_const_mul]
    simp
  have hsupp : distSupport F ⊆ {onLine 0} := by
    intro x hx
    by_contra h
    obtain ⟨s, -, hsub, hne⟩ := hx {onLine 0}ᶜ isClosed_singleton.isOpen_compl h
    refine hne ?_
    simp only [hF, jetDual]
    split
    · refine (congrArg L (funext fun j => ?_)).trans L.map_zero
      have hz : (fun a => s (onLine a) fun _ => (0 : Fin 1)) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [contDiff_onLine.continuous.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport s).isOpen_compl.mem_nhds fun h' => hsub h' rfl)] with a ha
        rw [image_eq_zero_of_notMem_tsupport ha]
        rfl
      rw [hz.iteratedDeriv_eq j]
      simp
    · rfl
  have hmem : onLine 0 ∈ distSupport F := by
    intro W hW h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ h0
    let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
    have hfun : ∀ y : Fin 1 → Space 1, y = onLine (y 0 0) := fun y => funext fun i => by
      rw [Subsingleton.elim i 0]; ext k; rw [Subsingleton.elim k 0]; simp [onLine]
    have hsub : tsupport (σ b 0) ⊆ onLine '' Metric.closedBall 0 (ε / 2) := by
      refine closure_minimal (fun y hy => ⟨y 0 0, ?_, (hfun y).symm⟩)
        (((isCompact_closedBall _ _).image contDiff_onLine.continuous).isClosed)
      rw [← b.tsupport_eq]
      refine subset_tsupport _ fun h => hy (funext fun _ => ?_)
      simp [σ, show b (y 0 0) = 0 from h]
    refine ⟨σ b 0, ⟨hsm b 0, ((isCompact_closedBall _ _).image
      contDiff_onLine.continuous).of_isClosed_subset (isClosed_tsupport _) hsub⟩,
      fun y hy => hball ?_, (hval b 0).trans_ne hL0⟩
    obtain ⟨a, ha, rfl⟩ := hsub hy
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simp only [onLine, PiLp.dist_single_same]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 ha) (by linarith)
  have hadm : ∀ {s}, IsSmoothKernel s → IsAdmissible F s := fun hs =>
    ⟨hs, ((Set.finite_singleton (onLine 0)).subset (Set.inter_subset_right.trans hsupp)).isCompact⟩
  have hjet : ∀ {s : Kernel (trivialBundle 1 ![0]) 1}, IsSmoothKernel s →
      ∀ j : ℕ, ContDiffAt ℝ j (fun a => s (onLine a) fun _ => (0 : Fin 1)) 0 := fun hs j =>
    ((contDiff_pi.mp ((isSmoothKernel_iff _).mp hs) _).comp contDiff_onLine).contDiffAt.of_le
      (by exact_mod_cast le_top)
  refine ⟨F, ⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => ?_, fun s hs hd => ?_,
    fun s _ => congrArg F (projectKernel_trivialBundle s)⟩, fun h => ?_⟩
  · have hst : IsSmoothKernel (s + t) := (isSmoothKernel_iff _).mpr
      (((isSmoothKernel_iff s).mp hs.1).add ((isSmoothKernel_iff t).mp ht.1))
    simp only [hF, jetDual, if_pos hst, if_pos hs.1, if_pos ht.1, ← map_add]
    exact congrArg L (funext fun j => iteratedDeriv_add (hjet hs.1 j) (hjet ht.1 j))
  · have hcs : IsSmoothKernel (c • s) :=
      (isSmoothKernel_iff _).mpr (((isSmoothKernel_iff s).mp hs.1).const_smul c)
    simp only [hF, jetDual, if_pos hcs, if_pos hs.1, ← smul_eq_mul, ← map_smul]
    exact congrArg L (funext fun j => iteratedDeriv_const_smul (hjet hs.1 j) c)
  · exact if_neg fun hs' => hs (hadm hs')
  · simp only [hF, jetDual, if_pos hs.1]
    refine (congrArg L (funext fun j => ?_)).trans L.map_zero
    have hz : (fun a => s (onLine a) fun _ => (0 : Fin 1)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [contDiff_onLine.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport s).isOpen_compl.mem_nhds
          (Set.disjoint_right.mp hd hmem))] with a ha
      rw [image_eq_zero_of_notMem_tsupport ha]
      rfl
    rw [hz.iteratedDeriv_eq j]
    simp
  · let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    have hc := h.contDiff_family 1 (fun v => σ b (v 0)) ?_ fun v => ⟨Set.univ, Filter.univ_mem,
      {onLine 0}, isCompact_singleton, fun _ _ => Set.inter_subset_right.trans hsupp⟩
    · have h1 : Continuous fun t : ℝ => L fun j : ℕ => t ^ j := by
        refine (hc.continuous.comp (f := fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) ?_).congr
          fun t => ?_
        · exact (continuous_apply (0 : Fin 1)).comp contDiff_onLine.continuous
        · simp [hval]
      have h2 : Filter.Tendsto (fun t : ℝ => L fun j : ℕ => t ^ j) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' <| by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hL t ht).symm
      exact hL0 (tendsto_nhds_unique ((h1.tendsto 0).mono_left nhdsWithin_le_nhds) h2)
    · refine contMDiff_pi_space.2 fun _ => ?_
      have hv : ContMDiff ((𝓡 1).prod (powModel 1 1)) 𝓘(ℝ, ℝ) ∞
          fun p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → Space 1) => p.1 0 :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
          contMDiff_fst
      have hy : ContMDiff ((𝓡 1).prod (powModel 1 1)) 𝓘(ℝ, ℝ) ∞
          fun p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → Space 1) => p.2 0 0 :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
          ((contMDiff_pow_apply 0).comp contMDiff_snd)
      exact (b.contDiff.contMDiff.comp hy).mul (Real.contDiff_exp.contMDiff.comp (hv.mul hy))

/-- The sum of the values at the pairs with a natural number in the place `i` and zero in the
other, on the line. -/
def rowSum (i : Fin 2) : Functional (trivialBundle 1 ![0]) 2 :=
  fun s => ∑ᶠ j : ℕ, s (Pi.single i (EuclideanSpace.single 0 (j : ℝ))) fun _ => 0

/-- The support of the sum along a row or a column is not proper: over the origin in the other
place it is an infinite discrete set. -/
theorem not_hasProperSupport_rowSum (i : Fin 2) : ¬HasProperSupport (rowSum i) := by
  intro h
  let P : ℕ → Fin 2 → Space 1 := fun j => Pi.single i (EuclideanSpace.single 0 (j : ℝ))
  have hmem : ∀ j : ℕ, P j ∈ distSupport (rowSum i) := by
    intro j W hW hp
    obtain ⟨s, hs, hsub, hval⟩ := exists_isTestKernel ![0] (fun _ => (0 : Fin 1)) (P j)
      (hW.inter (Metric.isOpen_ball (x := P j) (ε := 1 / 2)))
      ⟨hp, Metric.mem_ball_self (by norm_num)⟩
    refine ⟨s, hs, hsub.trans Set.inter_subset_left, ?_⟩
    unfold rowSum
    rw [finsum_eq_single _ j]
    · simp [P] at hval
      simp [hval]
    · intro k hk
      have : P k ∉ tsupport s := fun hm => by
        have hb := Metric.mem_ball.mp (hsub hm).2
        have h1 : (1 : ℝ) ≤ dist (k : ℝ) (j : ℝ) := Nat.pairwise_one_le_dist hk
        have hd := dist_le_pi_dist (P k) (P j) i
        simp only [P, Pi.single_eq_same,
          PiLp.dist_single_same 2 (fun _ : Fin 1 => ℝ) 0 (k : ℝ) (j : ℝ)] at hd hb
        linarith
      rw [show s (Pi.single i (EuclideanSpace.single 0 (k : ℝ))) = 0 from
        image_eq_zero_of_notMem_tsupport this]
      rfl
  have hi : i + 1 ≠ i := by fin_cases i <;> decide
  obtain ⟨R, hR⟩ := (h (i + 1) {0} isCompact_singleton).isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := exists_nat_gt R
  have h1 := hR (P j) ⟨hmem j, Pi.single_eq_of_ne hi _⟩
  have h2 := norm_le_pi_norm (P j) i
  simp only [P, Pi.single_eq_same, PiLp.norm_single, Real.norm_natCast] at h1 h2
  linarith

/-- The sum of the values at the pairs `(j, j)`, for natural `j`, on the line. -/
def diagSum : Functional (trivialBundle 1 ![0]) 2 :=
  fun s => ∑ᶠ j : ℕ,
    s ![EuclideanSpace.single 0 (j : ℝ), EuclideanSpace.single 0 (j : ℝ)] fun _ => 0

theorem dist_natPair {i j : ℕ} (h : i ≠ j) :
    1 ≤ dist (![EuclideanSpace.single 0 (i : ℝ), EuclideanSpace.single 0 (i : ℝ)] : Fin 2 → Space 1)
      ![EuclideanSpace.single 0 (j : ℝ), EuclideanSpace.single 0 (j : ℝ)] := by
  have h1 : (1 : ℝ) ≤ dist (i : ℝ) (j : ℝ) := Nat.pairwise_one_le_dist h
  refine h1.trans (le_of_eq_of_le ?_ (dist_le_pi_dist _ _ 0))
  simp

/-- The sum along the diagonal has proper support and no compact one: its support holds every
pair `(j, j)` and nothing else. -/
theorem diagSum_support :
    HasProperSupport diagSum ∧ ¬HasCompactSupportIn diagSum Set.univ := by
  let P : ℝ → Fin 2 → Space 1 := fun a => ![EuclideanSpace.single 0 a, EuclideanSpace.single 0 a]
  have hP : Isometry P := Isometry.of_dist_eq fun a b => by
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
      (le_of_eq_of_le ?_ (dist_le_pi_dist _ _ 0))
    · fin_cases i <;> simp [P]
    · simp [P]
  have hsub : distSupport diagSum ⊆ Set.range fun j : ℕ => P j := by
    intro x hx
    by_contra h
    have hc : IsClosed (Set.range fun j : ℕ => P j) :=
      (hP.isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real).isClosed_range
    obtain ⟨s, -, hsW, hne⟩ := hx _ hc.isOpen_compl h
    refine hne (finsum_eq_zero_of_forall_eq_zero fun j => ?_)
    rw [image_eq_zero_of_notMem_tsupport fun hm => hsW hm ⟨j, rfl⟩]
    rfl
  have hmem : ∀ j : ℕ, P j ∈ distSupport diagSum := by
    intro j W hW hp
    obtain ⟨s, hs, hsW, hval⟩ := exists_isTestKernel ![0] (fun _ => (0 : Fin 1)) (P j)
      (hW.inter (Metric.isOpen_ball (x := P j) (ε := 1 / 2)))
      ⟨hp, Metric.mem_ball_self (by norm_num)⟩
    refine ⟨s, hs, hsW.trans Set.inter_subset_left, ?_⟩
    unfold diagSum
    rw [finsum_eq_single _ j]
    · simp only [P] at hval
      simp [hval]
    · intro i hi
      have : P i ∉ tsupport s := fun hm => by
        have hb : dist (P i) (P j) < 1 / 2 := Metric.mem_ball.mp (hsW hm).2
        have := dist_natPair hi
        simp only [P] at hb
        linarith
      show s (P i) _ = 0
      rw [image_eq_zero_of_notMem_tsupport this]
      rfl
  refine ⟨fun k C hC => ?_, fun ⟨C, _, hC, h⟩ => ?_⟩
  · obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    refine (Set.Finite.subset ((Set.finite_le_nat (Nat.floor R)).image fun j : ℕ => P j)
      ?_).isCompact
    rintro x ⟨hx, hk⟩
    obtain ⟨j, rfl⟩ := hsub hx
    refine ⟨j, Nat.le_floor ?_, rfl⟩
    have := hR _ hk
    fin_cases k <;> simpa [P] using this
  · obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    obtain ⟨j, hj⟩ := exists_nat_gt R
    have := hR _ (h (hmem j) 0 trivial)
    simp [P] at this
    linarith

/-- The support is proper exactly if each of its projections to the manifold is a proper map. -/
theorem hasProperSupport_iff_isProperMap {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] {E : FieldBundle n M} {k : ℕ}
    (F : Functional E k) :
    HasProperSupport F ↔ ∀ j, IsProperMap fun x : distSupport F => x.1 j := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  refine forall_congr' fun j => ?_
  rw [isProperMap_iff_isCompact_preimage]
  have h (C : Set M) : IsCompact ((fun x : distSupport F => x.1 j) ⁻¹' C) ↔
      IsCompact (distSupport F ∩ {x | x j ∈ C}) := by
    rw [Subtype.isCompact_iff]
    exact iff_of_eq (congrArg _ (Set.ext fun x =>
      ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩))
  simp only [h]
  exact ⟨fun h => ⟨(continuous_apply j).comp continuous_subtype_val, fun C => h C⟩,
    fun h C hC => h.2 C hC⟩

/-- The support is proper exactly if the functional is defined on every smooth array whose support
is compact in the direction of one of the points. -/
theorem hasProperSupport_iff_isAdmissible {n N k : ℕ} [NeZero N] {deg : Fin N → ℤ}
    (F : Functional (trivialBundle n deg) k) :
    HasProperSupport F ↔ ∀ (j : Fin k) (C : Set (Space n)), IsCompact C →
      ∀ s : Kernel (trivialBundle n deg) k, IsSmoothKernel s → tsupport s ⊆ {x | x j ∈ C} →
        IsAdmissible F s := by
  refine ⟨fun h j C hC s hs hsC => ⟨hs, ?_⟩, fun h j C hC => ?_⟩
  · exact (h j C hC).of_isClosed_subset ((isClosed_tsupport s).inter (isClosed_distSupport F))
      fun x hx => ⟨hx.2, hsC hx.1⟩
  · obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall 0
    let b : ContDiffBump (0 : Space n) := ⟨max r 1, max r 1 + 1, by positivity, by linarith⟩
    let s : Kernel (trivialBundle n deg) k := fun x _ => b (x j)
    have hs : IsSmoothKernel s := (isSmoothKernel_iff s).mpr
      (contDiff_pi.mpr fun _ => b.contDiff.comp (contDiff_apply ℝ (Space n) j))
    have hsub : tsupport s ⊆ {x | x j ∈ tsupport b} :=
      closure_minimal (fun x hx => subset_tsupport _ fun h0 => hx (funext fun _ => h0))
        ((isClosed_tsupport _).preimage (continuous_apply j))
    refine (h j _ b.hasCompactSupport s hs hsub).2.of_isClosed_subset
      ((isClosed_distSupport F).inter (hC.isClosed.preimage (continuous_apply j)))
      fun x hx => ⟨subset_tsupport _ fun h0 => ?_, hx.1⟩
    have h1 : b (x j) = 1 := b.one_of_mem_closedBall
      (Metric.closedBall_subset_closedBall (le_max_left r 1) (hr hx.2))
    exact zero_ne_one ((congrFun h0 fun _ => 0).symm.trans h1)

/-- A functional with support on the small diagonal, as the local ones have, has proper support,
whatever its polynomial degree. -/
theorem hasProperSupport_of_diagonal {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {k : ℕ} {F : Functional E k}
    (h : distSupport F ⊆ {x | ∀ i j, x i = x j}) : HasProperSupport F := fun j _ hC =>
  (hC.image (f := fun p (_ : Fin k) => p) (continuous_pi fun _ => continuous_id)).of_isClosed_subset
    ((isClosed_distSupport F).inter (hC.isClosed.preimage (continuous_apply j)))
    fun x hx => ⟨x j, hx.2, funext fun i => h hx.1 j i⟩

/-- A point of the line, taken `k + 1` times. -/
def diagPoint (k : ℕ) (p : Space 1) : Fin (k + 1) → Space 1 := fun _ => p

theorem isClosedEmbedding_diagPoint (k : ℕ) : Topology.IsClosedEmbedding (diagPoint k) :=
  Function.LeftInverse.isClosedEmbedding (f := fun x => x 0) (fun _ => rfl) (continuous_apply 0)
    (continuous_pi fun _ => continuous_id)

open scoped Classical in
/-- The local functional `∫ φ ^ (k + 1)` of a field on the line: the integral over the small
diagonal, on the smooth arrays whose support meets it in a compact set. -/
def localIntegral (k : ℕ) : Functional (trivialBundle 1 ![0]) (k + 1) := fun s =>
  if IsSmoothKernel s ∧ IsCompact (tsupport s ∩ Set.range (diagPoint k)) then
    ∫ p, s (diagPoint k p) fun _ => 0 else 0

theorem localIntegral_apply {k : ℕ} {s : Kernel (trivialBundle 1 ![0]) (k + 1)}
    (hs : IsSmoothKernel s) (hc : IsCompact (tsupport s ∩ Set.range (diagPoint k))) :
    localIntegral k s = ∫ p, s (diagPoint k p) fun _ => 0 :=
  if_pos ⟨hs, hc⟩

theorem integrable_localIntegral {k : ℕ} {s : Kernel (trivialBundle 1 ![0]) (k + 1)}
    (hs : IsSmoothKernel s) (hc : IsCompact (tsupport s ∩ Set.range (diagPoint k))) :
    Integrable fun p => s (diagPoint k p) fun _ => (0 : Fin 1) :=
  (((continuous_apply _).comp hs.continuous).comp
      (isClosedEmbedding_diagPoint k).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.intro ((isClosedEmbedding_diagPoint k).isCompact_preimage hc) fun p hp =>
      congrFun (image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, p, rfl⟩) _)

theorem distSupport_localIntegral (k : ℕ) :
    distSupport (localIntegral k) = Set.range (diagPoint k) := by
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · by_contra h
    obtain ⟨s, -, hsub, hne⟩ := hx _ (isClosedEmbedding_diagPoint k).isClosed_range.isOpen_compl h
    refine hne ?_
    unfold localIntegral
    split
    · exact integral_eq_zero_of_ae (.of_forall fun p =>
        congrFun (image_eq_zero_of_notMem_tsupport fun h' => hsub h' ⟨p, rfl⟩) _)
    · rfl
  · rintro _ ⟨p, rfl⟩ W hW hp
    obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hW.mem_nhds hp)
    have hsup : tsupport (fun x _ => g x : Kernel (trivialBundle 1 ![0]) (k + 1)) ⊆ tsupport g :=
      closure_mono fun z hz h => hz (funext fun _ => h)
    have hs : IsTestKernel (fun x _ => g x : Kernel (trivialBundle 1 ![0]) (k + 1)) :=
      ⟨(isSmoothKernel_iff _).2 (contDiff_pi.2 fun _ => h3),
        h2.of_isClosed_subset (isClosed_tsupport _) hsup⟩
    have hc := hs.2.isCompact.inter_right (isClosedEmbedding_diagPoint k).isClosed_range
    refine ⟨_, hs, hsup.trans h1, ?_⟩
    rw [localIntegral_apply hs.1 hc]
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p)
      (h3.continuous.comp (isClosedEmbedding_diagPoint k).continuous)
      (h2.comp_isClosedEmbedding (isClosedEmbedding_diagPoint k)) (fun q => (h4 ⟨_, rfl⟩).1) ?_).ne'
    exact h5.trans_ne one_ne_zero

theorem isDistribution_localIntegral (k : ℕ) : IsDistribution (localIntegral k) where
  map_add s t hs ht := by
    rw [IsAdmissible, distSupport_localIntegral] at hs ht
    have hst : IsSmoothKernel (s + t) :=
      (isSmoothKernel_iff _).2 (((isSmoothKernel_iff s).1 hs.1).add ((isSmoothKernel_iff t).1 ht.1))
    have hc : IsCompact (tsupport (s + t) ∩ Set.range (diagPoint k)) :=
      (hs.2.union ht.2).of_isClosed_subset
        ((isClosed_tsupport _).inter (isClosedEmbedding_diagPoint k).isClosed_range)
        ((Set.inter_subset_inter_left _ (tsupport_add s t)).trans
          (Set.union_inter_distrib_right _ _ _).le)
    rw [localIntegral_apply hs.1 hs.2, localIntegral_apply ht.1 ht.2, localIntegral_apply hst hc,
      ← integral_add (integrable_localIntegral hs.1 hs.2) (integrable_localIntegral ht.1 ht.2)]
    rfl
  map_smul c s hs := by
    rw [IsAdmissible, distSupport_localIntegral] at hs
    have hsm : IsSmoothKernel (c • s) :=
      (isSmoothKernel_iff _).2 (((isSmoothKernel_iff s).1 hs.1).const_smul c)
    have hc : IsCompact (tsupport (c • s) ∩ Set.range (diagPoint k)) :=
      hs.2.of_isClosed_subset
        ((isClosed_tsupport _).inter (isClosedEmbedding_diagPoint k).isClosed_range)
        (Set.inter_subset_inter_left _ (closure_mono (Function.support_const_smul_subset c s)))
    rw [localIntegral_apply hs.1 hs.2, localIntegral_apply hsm hc, ← integral_const_mul]
    rfl
  apply_of_not_isAdmissible s hs := by
    rw [IsAdmissible, distSupport_localIntegral] at hs
    exact if_neg hs
  apply_of_disjoint s hs hd := by
    rw [IsAdmissible, distSupport_localIntegral] at hs
    rw [distSupport_localIntegral] at hd
    rw [localIntegral_apply hs.1 hs.2]
    exact integral_eq_zero_of_ae (.of_forall fun p =>
      congrFun (image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hd h ⟨p, rfl⟩) _)
  apply_projectKernel s _ := by rw [projectKernel_trivialBundle]
  contDiff_family m σ hσ hloc := by
    have hs : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    have hj : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × (Fin (k + 1) → Space 1) =>
        σ q.1 q.2 := contMDiff_family_iff_contDiff.1 hσ
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hsub⟩ := hloc t₀
    rw [distSupport_localIntegral] at hsub
    obtain ⟨R, hR, hb⟩ := hC.isBounded.exists_pos_norm_le
    let χ : ContDiffBump (0 : Space 1) := ⟨R, R + 1, hR, by linarith⟩
    have hχ : ∀ p, diagPoint k p ∈ C → χ p = 1 := fun p hp => χ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 ((norm_le_pi_norm (diagPoint k p) 0).trans (hb _ hp)))
    have hdiag : ContDiff ℝ ∞ (diagPoint k) := contDiff_pi.2 fun _ => contDiff_id
    have hG : ContDiff ℝ ∞ fun t => ∫ p, χ p * σ t (diagPoint k p) fun _ => 0 := by
      have hg : ContDiffOn ℝ ∞ (Function.uncurry fun t (p : Space 1) =>
          χ (-p) * σ t (diagPoint k (-p)) fun _ => 0) (Set.univ ×ˢ Set.univ) :=
        ((χ.contDiff.comp contDiff_snd.neg).mul ((contDiff_pi.1 hj _).comp
          (contDiff_fst.prodMk (hdiag.comp contDiff_snd.neg)))).contDiffOn
      have key := contDiffOn_convolution_right_with_param
        (μ := (volume : Measure (Space 1))) (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ)
        (f := fun _ => (1 : ℝ)) (g := fun t p => χ (-p) * σ t (diagPoint k (-p)) fun _ => 0)
        isOpen_univ (χ.hasCompactSupport.isCompact.image continuous_neg)
        (fun t p _ hp => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨-p, h, neg_neg p⟩]
          simp)
        continuous_const.locallyIntegrable hg
      rw [Set.univ_prod_univ, contDiffOn_univ] at key
      convert key.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Space 1)))) using 2
      rw [Function.comp_apply, convolution_def]
      simp
    refine hG.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    rw [localIntegral_apply (hs t) (hC.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosedEmbedding_diagPoint k).isClosed_range) (hsub t ht))]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : diagPoint k p ∈ C
    · simp [hχ p hp]
    · have h0 : σ t (diagPoint k p) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hp (hsub t ht ⟨h, p, rfl⟩)
      simp [h0]

/-- The local functionals of a field on the line are functionals with proper support in every
degree, and none has compact support; in degree one the support is the whole line. -/
theorem localIntegral_values (k : ℕ) :
    IsDistribution (localIntegral k) ∧ HasProperSupport (localIntegral k) ∧
      ¬IsCompact (distSupport (localIntegral k)) ∧ distSupport (localIntegral 0) = Set.univ := by
  refine ⟨isDistribution_localIntegral k, hasProperSupport_of_diagonal ?_, fun h => ?_, ?_⟩
  · rw [distSupport_localIntegral]
    rintro _ ⟨p, rfl⟩ i j
    rfl
  · rw [distSupport_localIntegral, ← Set.image_univ,
      ← (isClosedEmbedding_diagPoint k).isInducing.isCompact_iff] at h
    exact noncompact_univ (Space 1) h
  · rw [distSupport_localIntegral]
    exact Set.eq_univ_of_forall fun x =>
      ⟨x 0, funext fun i => congrArg x (Fin.fin_one_eq_zero i).symm⟩

/-- The sum of the values at the points of a sequence, on the line. -/
def sumAt {k : ℕ} (f : ℕ → Fin k → Space 1) : Functional (trivialBundle 1 ![0]) k :=
  fun s => ∑ᶠ j : ℕ, s (f j) fun _ => 0

/-- The support of the sum of the values at points at distances of at least one consists of these
points. -/
theorem distSupport_sumAt {k : ℕ} {f : ℕ → Fin k → Space 1}
    (hf : Pairwise fun i j => 1 ≤ dist (f i) (f j)) : distSupport (sumAt f) = Set.range f := by
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · by_contra h
    have hc : IsClosed (Set.range f) := Metric.isClosed_of_pairwise_le_dist one_pos <| by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hf fun h => hij (h ▸ rfl)
    obtain ⟨s, -, hsW, hne⟩ := hx _ hc.isOpen_compl h
    refine hne (finsum_eq_zero_of_forall_eq_zero fun j => ?_)
    rw [image_eq_zero_of_notMem_tsupport fun hm => hsW hm ⟨j, rfl⟩]
    rfl
  · rintro _ ⟨j, rfl⟩ W hW hp
    obtain ⟨s, hs, hsW, hval⟩ := exists_isTestKernel ![0] (fun _ => (0 : Fin 1)) (f j)
      (hW.inter (Metric.isOpen_ball (x := f j) (ε := 1 / 2)))
      ⟨hp, Metric.mem_ball_self (by norm_num)⟩
    refine ⟨s, hs, hsW.trans Set.inter_subset_left, ?_⟩
    unfold sumAt
    rw [finsum_eq_single _ j]
    · simp [hval]
    · intro i hi
      have : f i ∉ tsupport s := fun hm => by
        have hb : dist (f i) (f j) < 1 / 2 := Metric.mem_ball.mp (hsW hm).2
        linarith [hf hi]
      rw [image_eq_zero_of_notMem_tsupport this]
      rfl

/-- The triple of the points of the line with the coordinates `j`, `j` and `0`. -/
def triple (j : ℕ) : Fin (2 + 1) → Space 1 :=
  ![EuclideanSpace.single 0 (j : ℝ), EuclideanSpace.single 0 (j : ℝ), 0]

theorem pairwise_dist_triple : Pairwise fun i j => 1 ≤ dist (triple i) (triple j) := by
  intro i j h
  have h1 : (1 : ℝ) ≤ dist (i : ℝ) (j : ℝ) := Nat.pairwise_one_le_dist h
  refine h1.trans (le_of_eq_of_le ?_ (dist_le_pi_dist _ _ 0))
  simp [triple]

/-- The smooth kernel on the pairs of points of the line that is one near the diagonal and zero on
the pairs at a distance of at least two. -/
def nearDiagonal : Kernel (trivialBundle 1 ![0]) 2 :=
  fun x _ => (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : Space 1)) (x 0 - x 1)

theorem isSmoothKernel_insertKernel_nearDiagonal {w : Kernel (trivialBundle 1 ![0]) 1}
    (hw : IsSmoothKernel w) : IsSmoothKernel (insertKernel nearDiagonal w) := by
  refine (isSmoothKernel_iff _).mpr <| contDiff_pi.mpr fun α => ContDiff.mul ?_ ?_
  · exact ContDiffBump.contDiff _ |>.comp ((contDiff_apply ℝ (Space 1) (0 : Fin (2 + 1))).sub
      (contDiff_apply ℝ (Space 1) (1 : Fin (2 + 1))))
  · exact (contDiff_pi.mp ((isSmoothKernel_iff w).mp hw) _).comp
      (contDiff_pi.mpr fun i => contDiff_apply ℝ (Space 1) (Fin.natAdd 2 i))

/-- Of the support of the sum over the triples `(j, j, 0)` only a compact part lies over a compact
set of any two of the three points. Yet it is not proper, and the contraction of the first two
points with the smooth kernel near the diagonal is not defined: its value on `w` would be the
infinite sum of the terms `w 0`. -/
theorem not_hasProperSupport_triple :
    (∀ (i : Fin 3) (C : Set (Space 1)), IsCompact C →
      IsCompact (distSupport (sumAt triple) ∩ {x | ∀ j ≠ i, x j ∈ C})) ∧
    ¬HasProperSupport (sumAt triple) ∧
    ∀ w : Kernel (trivialBundle 1 ![0]) 1, IsSmoothKernel w → w 0 ≠ 0 →
      IsSmoothKernel (insertKernel nearDiagonal w) ∧
        ¬IsAdmissible (sumAt triple) (insertKernel nearDiagonal w) := by
  rw [distSupport_sumAt pairwise_dist_triple]
  have hunb : ∀ S : Set (Fin (2 + 1) → Space 1), Set.range triple ⊆ S → ¬IsCompact S := by
    intro S hS hc
    obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
    obtain ⟨j, hj⟩ := exists_nat_gt R
    have h1 := (norm_le_pi_norm (triple j) 0).trans (hR _ (hS ⟨j, rfl⟩))
    simp [triple] at h1
    linarith
  refine ⟨fun i C hC => ?_, fun h => ?_, fun w hs hw =>
    ⟨isSmoothKernel_insertKernel_nearDiagonal hs, fun h => ?_⟩⟩
  · obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    refine (Set.Finite.subset ((Set.finite_le_nat (Nat.floor R)).image triple) ?_).isCompact
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    refine ⟨j, Nat.le_floor ?_, rfl⟩
    by_cases hi : i = 0
    · simpa [triple] using hR _ (hj 1 (by simp [hi]))
    · simpa [triple] using hR _ (hj 0 (Ne.symm hi))
  · refine hunb _ ?_ (h 2 {0} isCompact_singleton)
    rw [distSupport_sumAt pairwise_dist_triple]
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j, rfl⟩, rfl⟩
  · refine hunb _ ?_ h.2
    rw [distSupport_sumAt pairwise_dist_triple]
    rintro _ ⟨j, rfl⟩
    refine ⟨subset_tsupport _ fun h0 => hw (funext fun α => ?_), j, rfl⟩
    have h1 : nearDiagonal (triple j ∘ Fin.castAdd 1) (fun _ => 0) *
        w (triple j ∘ Fin.natAdd 2) α = 0 := by
      rw [Subsingleton.elim α fun _ => 0]
      exact congrFun h0 fun _ => 0
    have h2 : nearDiagonal (triple j ∘ Fin.castAdd 1) (fun _ => 0) = 1 := by
      have h : (triple j ∘ Fin.castAdd 1) 0 - (triple j ∘ Fin.castAdd 1) 1 = 0 := sub_self _
      unfold nearDiagonal
      rw [h]
      exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self zero_le_one)
    have h3 : triple j ∘ Fin.natAdd 2 = 0 := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    rwa [h2, one_mul, h3] at h1

/-- Fields on a point: an even and an odd variable. -/
abbrev pointBundle : FieldBundle 0 (Space 0) := trivialBundle 0 ![0, 1]

/-- The only tuple of points. -/
def origin (k : ℕ) : Fin k → Space 0 := fun _ => 0

/-- The basis array of a word. -/
def basis {k : ℕ} (α : Fin k → Fin 2) : Kernel pointBundle k :=
  fun _ β => if β = α then 1 else 0

/-- The functional with the given values on the basis arrays. -/
def poly {k : ℕ} (c : (Fin k → Fin 2) → ℝ) : Functional pointBundle k :=
  evalAt (origin k) c

theorem isSmoothKernel_point {k : ℕ} (s : Kernel pointBundle k) : IsSmoothKernel s :=
  (isSmoothKernel_iff s).mpr (by
    rw [show s = fun _ => s (origin k) from funext fun x => congrArg s (Subsingleton.elim _ _)]
    exact contDiff_const)

theorem poly_apply {k : ℕ} (c : (Fin k → Fin 2) → ℝ) (s : Kernel pointBundle k) :
    poly c s = ∑ α, c α * s (origin k) α :=
  evalAt_apply _ _ (isSmoothKernel_point s)

theorem isTestKernel_point {k : ℕ} (s : Kernel pointBundle k) : IsTestKernel s :=
  ⟨isSmoothKernel_point s,
    ((Set.toFinite (Set.univ : Set (Fin k → Space 0))).isCompact).of_isClosed_subset
      (isClosed_tsupport _) (Set.subset_univ _)⟩

/-- The square of the even coordinate of a point is no functional: it is not linear. -/
theorem not_isDistribution_sq :
    ¬IsDistribution (fun s => s (origin 1) ![0] * s (origin 1) ![0] :
      Functional pointBundle 1) := by
  intro h
  have := h.map_smul 2 (basis ![0]) ⟨isSmoothKernel_point _, (Set.toFinite _).isCompact⟩
  norm_num [basis] at this

/-- The bundle of rank zero inside the trivial line on a point. -/
abbrev zeroBundle : FieldBundle 0 (Space 0) where
  size := 1
  degree _ := 0
  proj _ := 0
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_zero 0
  proj_transpose _ := Matrix.transpose_zero
  proj_eq_zero _ _ _ _ := rfl

/-- The coordinate of the trivial line around it. -/
def normalCoord : Functional zeroBundle 1 := fun s => s (fun _ => 0) fun _ => 0

/-- A functional sees the fields alone: the coordinate normal to a bundle of rank zero is
none. -/
theorem not_isDistribution_normalCoord : ¬IsDistribution normalCoord := by
  intro h
  have hs : IsAdmissible normalCoord (fun _ _ => 1 : Kernel zeroBundle 1) :=
    ⟨contMDiff_const, (Set.toFinite _).isCompact⟩
  have h1 := h.apply_projectKernel _ hs
  simp [normalCoord, FieldBundle.projectKernel] at h1

/-- Swapping two odd vectors gives a sign, two even ones none. -/
theorem reindex_swap :
    reindex (Equiv.swap 0 1) (basis ![1, 1]) (origin 2) ![1, 1] = -1 ∧
      reindex (Equiv.swap 0 1) (basis ![0, 0]) (origin 2) ![0, 0] = 1 ∧
      reindex (Equiv.swap 0 1) (basis ![0, 1]) (origin 2) ![1, 0] = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [reindex, koszulSign, basis, Fin.prod_univ_two, Equiv.swap_apply_def,
      Function.comp_def, funext_iff, Fin.forall_fin_two]

/-- The identity permutation does nothing. -/
theorem reindex_one {n N k : ℕ} {deg : Fin N → ℤ} (s : Kernel (trivialBundle n deg) k) :
    reindex 1 s = s := by
  funext x α
  have : koszulSign (E := trivialBundle n deg) (1 : Equiv.Perm (Fin k)) α = 1 :=
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by
      rw [if_neg]
      simp only [Equiv.Perm.one_apply]
      exact fun h => lt_asymm h.1 h.2
  simp [reindex, this]

/-- A cyclic permutation moves the last factor to the front: past an odd one it gives a sign. -/
theorem reindex_cycle :
    reindex (finRotate 3) (basis ![0, 1, 1]) (origin 3) ![1, 0, 1] = -1 ∧
      reindex (finRotate 3) (basis ![0, 1, 1]) (origin 3) ![1, 1, 0] = 0 := by
  constructor <;>
    simp [reindex, koszulSign, basis, Fin.prod_univ_three, funext_iff,
      Fin.forall_fin_succ, Function.comp_def]

/-- Permutations act from the left. -/
theorem reindex_action {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {k : ℕ}
    (π ρ : Equiv.Perm (Fin k)) (s : Kernel E k) :
    reindex π (reindex ρ s) = reindex (π * ρ) s :=
  reindex_reindex π ρ s

theorem perm_two (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π
  decide

theorem sum_word_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ α, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem sum_word_one (f : (Fin 1 → Fin 2) → ℝ) : ∑ α, f α = f ![0] + f ![1] := by
  rw [show (Finset.univ : Finset (Fin 1 → Fin 2)) = {![0], ![1]} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- The indicator of a word. -/
def delta {k : ℕ} (α : Fin k → Fin 2) : (Fin k → Fin 2) → ℝ := fun β => if β = α then 1 else 0

theorem poly_delta {k : ℕ} (α : Fin k → Fin 2) (s : Kernel pointBundle k) :
    poly (delta α) s = s (origin k) α := by
  rw [poly_apply]
  simp [delta]

/-- The product of two even coordinates is symmetric, of two odd ones is not. -/
theorem isSymmetric_values :
    IsSymmetric (poly (delta ![0, 0])) ∧ ¬IsSymmetric (poly (delta ![1, 1])) := by
  constructor
  · intro π s _
    rcases perm_two π with rfl | rfl
    · rw [reindex_one]
    · rw [poly_delta, poly_delta]
      simp [reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def, Function.comp_def]
      congr 1
      funext i
      fin_cases i <;> rfl
  · intro h
    have := h (Equiv.swap 0 1) (basis ![1, 1]) (isTestKernel_point _)
    simp [poly_delta, reindex, koszulSign, basis, Fin.prod_univ_two, Equiv.swap_apply_def,
      Function.comp_def, funext_iff, Fin.forall_fin_two] at this
    norm_num at this

/-- The odd coordinate has degree `-1` and not `0`. -/
theorem isOfDegree_values :
    IsOfDegree (poly (delta ![1])) (-1) ∧ ¬IsOfDegree (poly (delta ![1])) 0 ∧
      ¬IsOfDegree (poly (delta ![1])) 1 := by
  refine ⟨fun s _ h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [poly_delta]
    exact h _ _ (by simp [FieldBundle.wordDegree])
  all_goals
    have := h (basis ![1]) (isTestKernel_point _) fun x α hα => by
      simp only [basis]
      rw [if_neg]
      rintro rfl
      simp [FieldBundle.wordDegree] at hα
    simp [poly_delta, basis] at this

theorem shuffles_one_one : shuffles 1 1 = Finset.univ := by
  refine Finset.filter_true_of_mem fun π _ => ⟨?_, ?_⟩ <;> exact Subsingleton.strictMono _

theorem tensor_delta (a b : Fin 2) (s : Kernel pointBundle 2) :
    tensor (poly (delta ![a])) (poly (delta ![b])) s =
      (-1 : ℝ) ^ ((![0, 1] : Fin 2 → ℤ) a * (![0, 1] : Fin 2 → ℤ) b) * s (origin 2) ![a, b] := by
  simp only [tensor, poly_delta]
  rw [show Fin.append (origin 1) (origin 1) = origin 2 from Subsingleton.elim _ _,
    show Fin.append ![a] ![b] = ![a, b] by funext i; fin_cases i <;> rfl]
  simp [FieldBundle.wordDegree]

theorem shuffleProduct_delta (a b : Fin 2) (s : Kernel pointBundle 2) :
    shuffleProduct (poly (delta ![a])) (poly (delta ![b])) s =
      (-1 : ℝ) ^ ((![0, 1] : Fin 2 → ℤ) a * (![0, 1] : Fin 2 → ℤ) b) * s (origin 2) ![a, b] +
        s (origin 2) ![b, a] := by
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [shuffleProduct]
  simp only [shuffles_one_one, he]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, tensor_delta, tensor_delta,
    reindex_one]
  congr 1
  have hx : origin 2 ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = origin 2 := rfl
  have hw : (![a, b] : Fin 2 → Fin 2) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
    funext i; fin_cases i <;> rfl
  simp only [reindex, hx, hw]
  fin_cases a <;> fin_cases b <;>
    simp [koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def]

/-- The Taylor coefficient of a square of the even variable is two, the odd one squares to zero,
and an even and an odd variable commute. -/
theorem shuffleProduct_values :
    shuffleProduct (poly (delta ![0])) (poly (delta ![0])) (basis ![0, 0]) = 2 ∧
      (∀ s, shuffleProduct (poly (delta ![1])) (poly (delta ![1])) s = 0) ∧
      ∀ s, shuffleProduct (poly (delta ![0])) (poly (delta ![1])) s =
        shuffleProduct (poly (delta ![1])) (poly (delta ![0])) s := by
  refine ⟨?_, fun s => ?_, fun s => ?_⟩
  · rw [shuffleProduct_delta]; norm_num [basis]
  · rw [shuffleProduct_delta]; norm_num
  · rw [shuffleProduct_delta, shuffleProduct_delta]; norm_num [add_comm]

/-- Fields on a point with two odd basis vectors. -/
abbrev oddBundle : FieldBundle 0 (Space 0) := trivialBundle 0 ![1, 1]

/-- The product of two different odd coordinates, on the two vectors in the same order, is `-1`:
the second coordinate passes the first vector. -/
theorem shuffleProduct_odd_pair :
    shuffleProduct (evalAt (deg := ![1, 1]) (origin 1) (delta ![0]))
        (evalAt (deg := ![1, 1]) (origin 1) (delta ![1]))
        (fun _ β => if β = ![0, 1] then 1 else 0 : Kernel oddBundle 2) = -1 := by
  have hs : ∀ {k : ℕ} (s : Kernel oddBundle k), IsSmoothKernel s := fun {k} s =>
    (isSmoothKernel_iff s).mpr (by
      rw [show s = fun _ => s (origin k) from funext fun x => congrArg s (Subsingleton.elim _ _)]
      exact contDiff_const)
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  simp only [shuffleProduct, shuffles_one_one, he]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, reindex_one]
  simp [tensor, evalAt_apply, hs, sum_word_one, delta, reindex, koszulSign, FieldBundle.wordDegree,
    Fin.prod_univ_two, Equiv.swap_apply_def, funext_iff, Fin.forall_fin_two, Fin.append,
    Fin.addCases]

theorem shuffles_two_one :
    shuffles 2 1 = {1, Equiv.swap 1 2, (finRotate 3).symm} := by
  decide

/-- In arities two and one: the product of `xξ` with `x` has coefficient two on each word. -/
theorem shuffleProduct_two_one :
    shuffleProduct (poly (delta ![0, 1] + delta ![1, 0])) (poly (delta ![0]))
        (basis ![0, 1, 0]) = 2 ∧
      shuffleProduct (poly (delta ![0, 1] + delta ![1, 0])) (poly (delta ![0]))
        (basis ![1, 0, 0]) = 2 := by
  have ht : ∀ t : Kernel pointBundle 3,
      tensor (poly (delta ![0, 1] + delta ![1, 0])) (poly (delta ![0])) t =
        t (origin 3) ![0, 1, 0] + t (origin 3) ![1, 0, 0] := fun t => by
    simp only [tensor, poly_delta]
    rw [poly_apply, sum_word_two]
    simp [delta, FieldBundle.wordDegree,
      show Fin.append (origin 2) (origin 1) = origin 3 from Subsingleton.elim _ _,
      show Fin.append ![(0 : Fin 2), 1] ![0] = ![0, 1, 0] by funext i; fin_cases i <;> rfl,
      show Fin.append ![(1 : Fin 2), 0] ![0] = ![1, 0, 0] by funext i; fin_cases i <;> rfl]
  constructor <;>
  · rw [shuffleProduct, shuffles_two_one, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [ht, basis, reindex, koszulSign, Fin.prod_univ_three, Equiv.swap_apply_def,
      funext_iff, Fin.forall_fin_succ]
    norm_num

/-- The product is associative. -/
theorem shuffleProduct_associative {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {k l m : ℕ} {F : Functional E k} {G : Functional E l}
    {H : Functional E m} (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G)) (hH : IsDistribution H)
    (hHc : IsCompact (distSupport H)) (hFs : IsSymmetric F) (hGs : IsSymmetric G)
    (hHs : IsSymmetric H) {s : Kernel E (k + l + m)} (hs : IsSmoothKernel s) :
    shuffleProduct (shuffleProduct F G) H s =
      shuffleProduct F (shuffleProduct G H) (castKernel (Nat.add_assoc k l m) s) :=
  shuffleProduct_assoc hF hFc hG hGc hH hHc hFs hGs hHs hs

/-- The even variable alone as a Taylor sequence. -/
def evenJet : Jet pointBundle
  | 1 => poly (delta ![0])
  | _ => 0

/-- The square of a linear form is in degree two, with value `2`. -/
theorem jetMul_evenJet :
    jetMul evenJet evenJet 2 (basis ![0, 0]) = 2 ∧
      ∀ s, jetMul evenJet evenJet 1 s = 0 := by
  have h0 : ∀ (k : ℕ) (G : Functional pointBundle k) (s : Kernel pointBundle (0 + k)),
      shuffleProduct (0 : Functional pointBundle 0) G s = 0 := fun k G s =>
    Finset.sum_eq_zero fun _ _ => rfl
  have h00 : ∀ {l : ℕ} (F : Functional pointBundle 1) (s : Kernel pointBundle (1 + l)),
      IsDistribution F → shuffleProduct F (0 : Functional pointBundle l) s = 0 := by
    intro l F s hF
    refine Finset.sum_eq_zero fun _ _ => ?_
    show F (0 : Kernel pointBundle 1) = 0
    have hz : IsAdmissible F (0 : Kernel pointBundle 1) :=
      ⟨isSmoothKernel_point _, (Set.toFinite _).isCompact⟩
    simpa using hF.map_smul 0 0 hz
  have hd := isDistribution_evalAt (deg := ![0, 1]) (origin 1) (delta ![(0 : Fin 2)])
  constructor
  · simp only [jetMul, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
    · exact shuffleProduct_values.1
    · rintro ⟨⟨a, b⟩, hp⟩ _ hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases a with _ | _ | _ | a
      · exact h0 _ _ _
      · obtain rfl : b = 1 := by simp at hp; omega
        exact absurd rfl hne
      · exact Finset.sum_eq_zero fun _ _ => rfl
      · simp at hp; omega
    · simp
  · intro s
    simp only [jetMul, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨⟨a, b⟩, hp⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases a with _ | _ | a
    · exact h0 _ _ _
    · obtain rfl : b = 0 := by simp at hp; omega
      exact h00 _ _ hd
    · simp at hp; omega

theorem insertKernel_basis_zero (α : Fin 2 → Fin 2) (w : Kernel pointBundle 0) :
    insertKernel (basis α) w (origin 2) α = w (origin 0) Fin.elim0 := by
  simp only [insertKernel, basis]
  rw [if_pos (by rfl), one_mul]
  congr 1
  exact Subsingleton.elim _ _

/-- Half the second derivative: the square of the even variable gives one. -/
theorem contract_values :
    contract (basis ![0, 0]) (m := 0)
        (shuffleProduct (k := 1) (l := 1) (poly (delta ![0])) (poly (delta ![0])))
        (fun _ _ => 1) = 1 ∧
      contract (basis ![0, 0]) (m := 1) (poly (k := 3) fun α => if α = ![0, 0, 0] then 6 else 0)
        (basis ![0]) = 3 := by
  constructor
  · simp only [contract]
    rw [shuffleProduct_delta, insertKernel_basis_zero]
    norm_num
  · simp only [contract]
    rw [poly_apply]
    rw [Finset.sum_eq_single ![0, 0, 0]]
    · have e1 : (![0, 0, 0] : Fin 3 → Fin 2) ∘ Fin.castAdd (n := 2) 1 = ![0, 0] := by decide
      have e2 : (![0, 0, 0] : Fin 3 → Fin 2) ∘ Fin.natAdd (m := 1) 2 = ![0] := by decide
      simp only [insertKernel, basis]
      simp [e1, e2]
      norm_num
    · intro β _ hβ
      simp [hβ]
    · simp

/-- Minus the mixed derivative, with a sign on an odd remaining variable. -/
theorem bvLaplacian_values :
    bvLaplacian (basis ![0, 1] + basis ![1, 0]) (m := 0)
        (shuffleProduct (k := 1) (l := 1) (poly (delta ![0])) (poly (delta ![1])))
        (fun _ _ => 1) = -1 ∧
      bvLaplacian (basis ![0, 0]) (m := 1) (poly (delta ![0, 0, 1])) (basis ![1]) = 1 / 2 ∧
      bvLaplacian (basis ![0, 0]) (m := 1) (poly (delta ![0, 0, 0])) (basis ![0]) = -1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bvLaplacian, contract]
    rw [shuffleProduct_delta]
    simp only [insertKernel, Pi.add_apply, basis, parity]
    rw [show ((![0, 1] : Fin 2 → Fin 2) ∘ Fin.castAdd 0) = ![0, 1] from rfl,
      show ((![1, 0] : Fin 2 → Fin 2) ∘ Fin.castAdd 0) = ![1, 0] from rfl]
    norm_num [FieldBundle.wordDegree]
  all_goals
    simp only [bvLaplacian, contract]
    rw [poly_delta]
    simp only [insertKernel, basis, parity]
    rw [if_pos (by decide), if_pos (by decide)]
    norm_num [FieldBundle.wordDegree, show Fin.natAdd 2 (0 : Fin 1) = (2 : Fin 3) from rfl,
      show (![(0 : Fin 2), 0, 1]) 2 = 1 from rfl, show (![(0 : Fin 2), 0, 0]) 2 = 0 from rfl]

theorem castKernel_rfl {k : ℕ} (h : k = k) (s : Kernel pointBundle k) : castKernel h s = s := rfl

theorem crossContract_delta (a b : Fin 2) (K : Kernel pointBundle 2) :
    crossContract K (k := 0) (l := 0) (poly (delta ![a])) (poly (delta ![b])) (fun _ _ => 1) =
      1 / 2 * ((-1 : ℝ) ^ ((![0, 1] : Fin 2 → ℤ) a * (![0, 1] : Fin 2 → ℤ) b) *
          K (origin 2) ![a, b] + K (origin 2) ![b, a]) := by
  have key := shuffleProduct_delta a b
    (show Kernel pointBundle (2 + 0) from insertKernel K fun _ _ => (1 : ℝ))
  rw [shuffleProduct] at key
  simp only [crossContract]
  rw [Finset.filter_true_of_mem]
  · refine congrArg _ (key.trans ?_)
    simp only [insertKernel, mul_one]
    rfl
  · intro π _
    rcases perm_two π with rfl | rfl <;> simp

/-- The cross terms of two linear forms: the value of the kernel on them. -/
theorem crossContract_values :
    crossContract (basis ![0, 0]) (k := 0) (l := 0) (poly (delta ![0])) (poly (delta ![0]))
        (fun _ _ => 1) = 1 ∧
      crossContract (basis ![0, 1] + basis ![1, 0]) (k := 0) (l := 0) (poly (delta ![1]))
        (poly (delta ![0])) (fun _ _ => 1) = 1 ∧
      crossContract (basis ![1, 1]) (k := 0) (l := 0) (poly (delta ![1])) (poly (delta ![1]))
        (fun _ _ => 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [crossContract_delta] <;> norm_num [basis]

/-- Words on two letters of length four. -/
theorem sum_word_four (f : (Fin 4 → Fin 2) → ℝ) :
    ∑ α, f α = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- With free arguments on both sides all their orders are kept, with their signs: the cross
terms of two copies of `x² / 2` are `x²`, those of two copies of `xξ` are `ξ² = 0`. -/
theorem crossContract_higher_values :
    crossContract (basis ![0, 0]) (k := 1) (l := 1) (poly (delta ![0, 0])) (poly (delta ![0, 0]))
        (basis ![0, 0]) = 2 ∧
      crossContract (basis ![0, 0]) (k := 1) (l := 1) (poly (delta ![0, 1] + delta ![1, 0]))
        (poly (delta ![0, 1] + delta ![1, 0])) (basis ![1, 1]) = 0 := by
  classical
  have hf : (shuffles (1 + 1) (1 + 1)).filter (fun π : Equiv.Perm (Fin (1 + 1 + (1 + 1))) =>
      ¬((π ⟨0, by omega⟩ : ℕ) < 1 + 1 ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + 1)) =
      {Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3} := by
    decide
  have ht : ∀ t : Kernel pointBundle 4,
      tensor (poly (delta ![0, 0])) (poly (delta ![0, 0])) t = t (origin 4) ![0, 0, 0, 0] := by
    intro t
    simp only [tensor, poly_delta]
    rw [show Fin.append (origin 2) (origin 2) = origin 4 from Subsingleton.elim _ _,
      show Fin.append ![(0 : Fin 2), 0] ![0, 0] = ![0, 0, 0, 0] by decide]
    simp [FieldBundle.wordDegree]
  have hu : ∀ t : Kernel pointBundle 4,
      tensor (poly (delta ![0, 1] + delta ![1, 0])) (poly (delta ![0, 1] + delta ![1, 0])) t =
        -(t (origin 4) ![0, 1, 0, 1] + t (origin 4) ![0, 1, 1, 0] + t (origin 4) ![1, 0, 0, 1] +
          t (origin 4) ![1, 0, 1, 0]) := fun t => by
    have ha : ∀ {k : ℕ} (a b : (Fin k → Fin 2) → ℝ) (s : Kernel pointBundle k),
        poly (a + b) s = poly a s + poly b s := fun a b s => by
      simp only [poly_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [tensor, ha, poly_delta]
    rw [show Fin.append (origin 2) (origin 2) = origin 4 from Subsingleton.elim _ _,
      show Fin.append ![(0 : Fin 2), 1] ![0, 1] = ![0, 1, 0, 1] by decide,
      show Fin.append ![(0 : Fin 2), 1] ![1, 0] = ![0, 1, 1, 0] by decide,
      show Fin.append ![(1 : Fin 2), 0] ![0, 1] = ![1, 0, 0, 1] by decide,
      show Fin.append ![(1 : Fin 2), 0] ![1, 0] = ![1, 0, 1, 0] by decide]
    simp [FieldBundle.wordDegree]
    ring
  constructor <;>
  · simp only [crossContract, hf]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [ht, hu, castKernel, insertKernel, basis, reindex, koszulSign, Fin.prod_univ_four,
      Equiv.swap_apply_def, funext_iff, Fin.forall_fin_two]
    try norm_num

/-- The sequences of functionals have a unit, the constant function `1` on the fields. -/
theorem exists_unit {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} :
    ∃ u : Jet E, ∀ A : Jet E, jetMul u A = A := by
  refine ⟨observableOne E, fun A => funext fun m => funext fun s => ?_⟩
  rw [jetMul, Finset.sum_eq_single ⟨(0, m), by simp⟩, castFunctional, shuffleProduct]
  · have h : shuffles 0 m = {1} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Subsingleton.strictMono _, fun _ _ hij => Nat.add_lt_add_left hij 0⟩, fun π hπ => ?_⟩
      have hm : StrictMono π.symm := fun i j hij => by
        simpa using (Finset.mem_filter.1 hπ).2.2
          (show Fin.cast (Nat.zero_add m) i < Fin.cast (Nat.zero_add m) j from hij)
      have h' := hm.range_inj (g := id) strictMono_id |>.1 (by simp [π.symm.surjective.range_eq])
      exact Equiv.ext fun i => (π.symm_apply_eq.1 (congrFun h' i)).symm
    rw [h, Finset.sum_singleton, BVTheory.reindex_one, tensor_apply]
    refine congrArg (A m) (funext fun y => funext fun β => ?_)
    simp [tensorSlice, castKernel, FieldBundle.wordDegree, Fin.elim0_append, Function.comp_def]
  · rintro ⟨⟨k, l⟩, hp⟩ - hne
    rcases k with _ | k
    · obtain rfl : l = m := by simpa using hp
      exact absurd rfl hne
    · exact funext fun s => Finset.sum_eq_zero fun π _ => rfl
  · simp

/-- An even variable on a point. -/
abbrev evenBundle : FieldBundle 0 (Space 0) := trivialBundle 0 ![0]

theorem isSmoothKernel_even {k : ℕ} (s : Kernel evenBundle k) : IsSmoothKernel s :=
  (isSmoothKernel_iff s).mpr (by
    rw [show s = fun _ => s (origin k) from funext fun x => congrArg s (Subsingleton.elim _ _)]
    exact contDiff_const)

/-- A power series in the variable as its sequence of derivatives at zero. -/
def taylorJet (a : PowerSeries ℝ) : Jet evenBundle :=
  fun k => evalAt (origin k) fun _ => (k.factorial : ℝ) * PowerSeries.coeff k a

theorem taylorJet_apply (a : PowerSeries ℝ) (k : ℕ) (s : Kernel evenBundle k) :
    taylorJet a k s = (k.factorial : ℝ) * PowerSeries.coeff k a * s (origin k) fun _ => 0 := by
  rw [taylorJet, evalAt_apply _ _ (isSmoothKernel_even s), Fintype.sum_unique]
  exact congrArg (_ * s _ ·) (Subsingleton.elim _ _)

theorem isSymmetric_taylorJet (a : PowerSeries ℝ) (k : ℕ) : IsSymmetric (taylorJet a k) := by
  intro π s _
  rw [taylorJet_apply, taylorJet_apply]
  simp [reindex, koszulSign, Function.comp_def]
  exact Or.inl rfl

/-- The sequences of symmetric distributions of an even variable on a point are the power series;
others, that of a sequence with a square in it, are no functionals. -/
theorem jet_formal_values :
    (∀ J : Jet evenBundle, (∀ k, IsDistribution (J k) ∧ IsSymmetric (J k)) ↔
        ∃ a, J = taylorJet a) ∧
      ∃ J : Jet evenBundle, ¬∃ a, J = taylorJet a := by
  constructor
  · refine fun J => ⟨fun h => ⟨PowerSeries.mk fun k => J k (fun _ _ => 1) / k.factorial, ?_⟩, ?_⟩
    · funext k s
      have hs : s = s (origin k) (fun _ => 0) • (fun _ _ => 1 : Kernel evenBundle k) := by
        funext x α
        obtain rfl := Subsingleton.elim x (origin k)
        obtain rfl := Subsingleton.elim α fun _ => 0
        simp
      rw [taylorJet_apply, PowerSeries.coeff_mk, mul_div_cancel₀ _ (by positivity)]
      conv_lhs => rw [hs]
      rw [(h k).1.map_smul _ _ ⟨isSmoothKernel_even _, (Set.toFinite _).isCompact⟩, mul_comm]
    · rintro ⟨a, rfl⟩ k
      exact ⟨isDistribution_evalAt _ _, isSymmetric_taylorJet a k⟩
  · refine ⟨fun k s => s (origin k) (fun _ => 0) * s (origin k) (fun _ => 0), fun ⟨a, ha⟩ => ?_⟩
    have e1 := congrFun (congrFun ha 1) (fun _ _ => 1)
    have e2 := congrFun (congrFun ha 1) (fun _ _ => 2)
    simp [taylorJet_apply] at e1 e2
    linarith

/-- On these the product is that of power series. -/
theorem jetMul_taylorJet (a b : PowerSeries ℝ) :
    jetMul (taylorJet a) (taylorJet b) = taylorJet (a * b) := by
  funext m s
  rw [taylorJet_apply, PowerSeries.coeff_mul]
  simp only [jetMul, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_coe_sort (antidiagonal m)]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨i, j⟩, hp⟩ := p
  obtain rfl : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hc : ((i + j).factorial : ℝ) =
      i.factorial * j.factorial * (shuffles i j).card := by
    have h := sum_perm_eq_smul_sum_shuffles (k := i) (l := j) (fun _ => (1 : ℕ)) fun _ _ _ => rfl
    exact_mod_cast (by simpa [Fintype.card_perm] using h)
  have ht : ∀ π, tensor (taylorJet a i) (taylorJet b j) (reindex π s) =
      i.factorial * PowerSeries.coeff i a * (j.factorial * PowerSeries.coeff j b) *
        s (origin (i + j)) fun _ => 0 := fun π => by
    simp only [tensor, taylorJet_apply]
    rw [show Fin.append (origin i) (origin j) = origin (i + j) from Subsingleton.elim _ _]
    simp [reindex, koszulSign, FieldBundle.wordDegree, Function.comp_def, origin]
    rw [← mul_assoc]
    exact congrArg _ (congrArg (s _) (Subsingleton.elim _ _))
  show shuffleProduct (taylorJet a i) (taylorJet b j) s = _
  rw [shuffleProduct, Finset.sum_congr rfl fun π _ => ht π,
    Finset.sum_const, nsmul_eq_mul, hc]
  ring

/-- The operator that takes the even basis vector to the odd one. -/
def raise : FieldOp pointBundle :=
  fun u x a => if a = (1 : Fin 2) then u x (0 : Fin 2) else 0

/-- The induced derivation takes the odd variable to the even one and kills the even one; on a
product it carries the Koszul signs. -/
theorem opDerivation_values :
    opDerivation raise (poly (delta ![1])) (basis ![0]) = 1 ∧
      (∀ s, opDerivation raise (poly (delta ![0])) s = 0) ∧
      opDerivation raise (poly (delta ![1, 1])) (basis ![0, 1]) = -1 ∧
      opDerivation raise (poly (delta ![1, 1])) (basis ![1, 0]) = 1 := by
  have h0 : ∀ (k : ℕ) (i : Fin k), Finset.univ.filter (· < i) = (Finset.Iio i : Finset (Fin k)) :=
    fun k i => by ext j; simp
  refine ⟨?_, fun s => ?_, ?_, ?_⟩
  · simp [opDerivation, poly_delta, applyAt, raise, parity, basis, FieldBundle.wordDegree,
      Function.update, funext_iff, Fin.forall_fin_one]
  · simp [opDerivation, poly_delta, applyAt, raise]
  · simp [opDerivation, poly_delta, applyAt, raise, parity, basis, FieldBundle.wordDegree,
      Function.update, funext_iff, Fin.sum_univ_two, Fin.forall_fin_two, Finset.sum_filter]
  · simp [opDerivation, poly_delta, applyAt, raise, parity, basis, FieldBundle.wordDegree,
      Function.update, funext_iff, Fin.sum_univ_two, Fin.forall_fin_two, Finset.sum_filter]

theorem opDerivation_raise_coord (a : Fin 2) :
    opDerivation raise (poly (delta ![a])) = if a = 1 then poly (delta ![0]) else 0 := by
  funext s
  fin_cases a <;>
    simp [opDerivation, poly_delta, applyAt, raise, parity, FieldBundle.wordDegree]
  all_goals exact congrArg₂ s (Subsingleton.elim _ _) (funext fun i => by fin_cases i; rfl)

/-- It is a derivation of the product, odd: it passes the first factor with its parity. -/
theorem opDerivation_product (a b : Fin 2) (s : Kernel pointBundle 2) :
    opDerivation raise (shuffleProduct (poly (delta ![a])) (poly (delta ![b]))) s =
      shuffleProduct (opDerivation raise (poly (delta ![a]))) (poly (delta ![b])) s +
        (-1 : ℝ) ^ (a : ℕ) *
          shuffleProduct (poly (delta ![a])) (opDerivation raise (poly (delta ![b]))) s := by
  have hl : ∀ (F : Functional pointBundle 1) (t : Kernel pointBundle 2),
      shuffleProduct (0 : Functional pointBundle 1) F t = 0 := fun F t =>
    Finset.sum_eq_zero fun π _ => rfl
  have hr : ∀ (c : Fin 2) (t : Kernel pointBundle 2),
      shuffleProduct (poly (delta ![c])) (0 : Functional pointBundle 1) t = 0 := fun c t =>
    Finset.sum_eq_zero fun π _ => by simp [tensor, poly_delta]
  have hw : Function.update ![(1 : Fin 2), 0] 0 0 = ![0, 0] ∧
      Function.update ![(0 : Fin 2), 1] 1 0 = ![0, 0] :=
    ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩
  simp only [opDerivation_raise_coord, opDerivation]
  fin_cases a <;> fin_cases b <;>
    simp [hl, hr, shuffleProduct_delta, applyAt, raise, parity, FieldBundle.wordDegree,
      Fin.sum_univ_two, Finset.sum_filter, hw]
  all_goals ring

open scoped Classical in
/-- The pairing by integration with a section `f`, on the smooth arrays whose support meets that
of `f` in a compact set. -/
def pairing {n N k : ℕ} {deg : Fin N → ℤ} (f : (Fin k → Space n) → (Fin k → Fin N) → ℝ) :
    Functional (trivialBundle n deg) k :=
  fun s => if IsSmoothKernel s ∧ IsCompact (tsupport s ∩ tsupport f) then
    ∫ x, ∑ α, f x α * s x α else 0

theorem pairing_apply {n N k : ℕ} {deg : Fin N → ℤ}
    (f : (Fin k → Space n) → (Fin k → Fin N) → ℝ) {s : Kernel (trivialBundle n deg) k}
    (hs : IsSmoothKernel s) (hc : IsCompact (tsupport s ∩ tsupport f)) :
    pairing f s = ∫ x, ∑ α, f x α * s x α :=
  if_pos ⟨hs, hc⟩

theorem pairing_integrand_eq_zero {n N k : ℕ} {deg : Fin N → ℤ}
    (f : (Fin k → Space n) → (Fin k → Fin N) → ℝ) (s : Kernel (trivialBundle n deg) k)
    {x : Fin k → Space n} (hx : x ∉ tsupport s ∩ tsupport f) : ∑ α, f x α * s x α = 0 := by
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases h : x ∈ tsupport s
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hx ⟨h, h'⟩]
    simp
  · rw [image_eq_zero_of_notMem_tsupport h]
    simp

theorem integrable_pairing {n N k : ℕ} {deg : Fin N → ℤ}
    {f : (Fin k → Space n) → (Fin k → Fin N) → ℝ} (hf : Continuous f)
    {s : Kernel (trivialBundle n deg) k} (hs : IsSmoothKernel s)
    (hc : IsCompact (tsupport s ∩ tsupport f)) :
    Integrable fun x => ∑ α, f x α * s x α := by
  have hs' : Continuous s := hs.continuous
  exact (continuous_finsetSum _ fun α _ => ((continuous_apply α).comp hf).mul
      ((continuous_apply α).comp hs')).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc fun x hx => pairing_integrand_eq_zero f s hx)

/-- The pairing with a continuous section has the support of the section. -/
theorem distSupport_pairing {n N k : ℕ} {deg : Fin N → ℤ}
    {f : (Fin k → Space n) → (Fin k → Fin N) → ℝ} (hf : Continuous f) :
    distSupport (pairing (deg := deg) f) = tsupport f := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx W hW hxW => ?_
  · by_contra h
    obtain ⟨s, hs, hsub, hne⟩ := hx _ (isClosed_tsupport f).isOpen_compl h
    refine hne ?_
    have he : tsupport s ∩ tsupport f = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => hsub hy.1 hy.2
    rw [pairing_apply f hs.1 (by rw [he]; exact isCompact_empty)]
    exact integral_eq_zero_of_ae (.of_forall fun y => pairing_integrand_eq_zero f s (by simp [he]))
  · obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 hx W hW hxW
    obtain ⟨α, hα⟩ : ∃ α, f y α ≠ 0 := Function.ne_iff.1 hy
    have hW' : IsOpen (W ∩ {z | 0 < f z α * f y α}) := hW.inter
      (isOpen_lt continuous_const (((continuous_apply α).comp hf).mul continuous_const))
    obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (hW'.mem_nhds ⟨hyW, mul_self_pos.2 hα⟩)
    let s : Kernel (trivialBundle n deg) k := fun z β => g z * if β = α then f y α else 0
    have hsup : tsupport s ⊆ tsupport g := closure_mono fun z hz h =>
      hz (funext fun β => by simp [s, show g z = 0 from h])
    have hs : IsTestKernel s :=
      ⟨(isSmoothKernel_iff _).2 (contDiff_pi.2 fun β => h3.mul contDiff_const),
        h2.of_isClosed_subset (isClosed_tsupport _) hsup⟩
    have hc : IsCompact (tsupport s ∩ tsupport f) := hs.2.inter_right (isClosed_tsupport f)
    refine ⟨s, hs, hsup.trans (h1.trans Set.inter_subset_left), ?_⟩
    rw [pairing_apply f hs.1 hc]
    have hsum : ∀ z, ∑ β, f z β * s z β = g z * (f z α * f y α) := fun z => by
      simp [s]
      ring
    refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y) ?_ ?_
      (fun z => ?_) ?_).ne'
    · exact continuous_finsetSum _ fun β _ => ((continuous_apply β).comp hf).mul
        ((continuous_apply β).comp hs.1.continuous)
    · exact HasCompactSupport.intro hc fun z hz => pairing_integrand_eq_zero f s hz
    · simp only [hsum, Pi.zero_apply]
      by_cases hz : g z = 0
      · simp [hz]
      · exact mul_nonneg (h4 ⟨z, rfl⟩).1 (h1 (subset_tsupport _ hz)).2.le
    · simp only [hsum, h5, one_mul]
      exact (mul_self_pos.2 hα).ne'

/-- A smooth section, or only a continuous one, paired by integration is a functional: with
support that of the section, so also without compact support. -/
theorem isDistribution_pairing {n N k : ℕ} {deg : Fin N → ℤ}
    {f : (Fin k → Space n) → (Fin k → Fin N) → ℝ} (hf : Continuous f) :
    IsDistribution (pairing (deg := deg) f) where
  map_add s t hs ht := by
    rw [IsAdmissible, distSupport_pairing hf] at hs ht
    have hst : IsSmoothKernel (s + t) :=
      (isSmoothKernel_iff _).2 (((isSmoothKernel_iff s).1 hs.1).add ((isSmoothKernel_iff t).1 ht.1))
    have hc : IsCompact (tsupport (s + t) ∩ tsupport f) :=
      (hs.2.union ht.2).of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_tsupport _))
        ((Set.inter_subset_inter_left _ (tsupport_add s t)).trans
          (Set.union_inter_distrib_right _ _ _).le)
    rw [pairing_apply f hs.1 hs.2, pairing_apply f ht.1 ht.2, pairing_apply f hst hc,
      ← integral_add (integrable_pairing hf hs.1 hs.2) (integrable_pairing hf ht.1 ht.2)]
    simp [mul_add, Finset.sum_add_distrib]
  map_smul c s hs := by
    rw [IsAdmissible, distSupport_pairing hf] at hs
    have hsm : IsSmoothKernel (c • s) :=
      (isSmoothKernel_iff _).2 (((isSmoothKernel_iff s).1 hs.1).const_smul c)
    have hc : IsCompact (tsupport (c • s) ∩ tsupport f) :=
      hs.2.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_tsupport _))
        (Set.inter_subset_inter_left _ (closure_mono (Function.support_const_smul_subset c s)))
    rw [pairing_apply f hs.1 hs.2, pairing_apply f hsm hc, ← integral_const_mul]
    simp [Finset.mul_sum, mul_left_comm]
  apply_of_not_isAdmissible s hs := by
    rw [IsAdmissible, distSupport_pairing hf] at hs
    exact if_neg hs
  apply_of_disjoint s hs hd := by
    rw [IsAdmissible, distSupport_pairing hf] at hs
    rw [distSupport_pairing hf] at hd
    rw [pairing_apply f hs.1 hs.2]
    exact integral_eq_zero_of_ae (.of_forall fun x =>
      pairing_integrand_eq_zero f s (by simp [Set.disjoint_iff_inter_eq_empty.1 hd]))
  apply_projectKernel s _ := by rw [projectKernel_trivialBundle]
  contDiff_family m σ hσ hloc := by
    have hs : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    have hj : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × (Fin k → Space n) => σ q.1 q.2 :=
      contMDiff_family_iff_contDiff.1 hσ
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hsub⟩ := hloc t₀
    rw [distSupport_pairing hf] at hsub
    obtain ⟨R, hR, hb⟩ := hC.isBounded.exists_pos_norm_le
    let χ : ContDiffBump (0 : Fin k → Space n) := ⟨R, R + 1, hR, by linarith⟩
    have hχ : ∀ x ∈ C, χ x = 1 := fun x hx => χ.one_of_mem_closedBall (by simpa using hb x hx)
    have hG : ∀ α, ContDiff ℝ ∞
        fun t => ∫ x, f x α * (χ x * σ t x α) := fun α => by
      have hg : ContDiffOn ℝ ∞ (Function.uncurry fun t (x : Fin k → Space n) =>
          χ (-x) * σ t (-x) α) (Set.univ ×ˢ Set.univ) :=
        (((χ.contDiff.comp contDiff_snd).mul (contDiff_pi.1 hj α)).comp
          (contDiff_fst.prodMk contDiff_snd.neg)).contDiffOn
      have key := contDiffOn_convolution_right_with_param
        (μ := (volume : Measure (Fin k → Space n))) (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ)
        (g := fun t x => χ (-x) * σ t (-x) α) isOpen_univ
        (χ.hasCompactSupport.isCompact.image continuous_neg)
        (fun t x _ hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx ⟨-x, h, neg_neg x⟩]
          simp)
        ((continuous_apply α).comp hf).locallyIntegrable hg
      rw [Set.univ_prod_univ, contDiffOn_univ] at key
      convert key.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Fin k → Space n)))) using 2
      rw [Function.comp_apply, convolution_def]
      simp
    refine (ContDiff.sum fun α (_ : α ∈ Finset.univ) => hG α).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    rw [pairing_apply f (hs t) (hC.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_tsupport _)) (hsub t ht))]
    have hint : ∀ α, Integrable fun x => f x α * (χ x * σ t x α) := fun α =>
      (((continuous_apply α).comp hf).mul (χ.continuous.mul ((continuous_apply α).comp
        (hs t).continuous))).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right.mul_left
    rw [← integral_finsetSum _ fun α _ => hint α]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ C
    · simp [hχ x hx]
    · have h0 := pairing_integrand_eq_zero f (σ t) fun h => hx (hsub t ht h)
      simp only
      rw [h0]
      calc (0 : ℝ) = χ x * ∑ α, f x α * σ t x α := by rw [h0, mul_zero]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring

/-- Lebesgue measure on the line is a functional, with support everywhere: it is none with compact
support, and on a test function its value is the integral. -/
theorem pairing_one :
    IsDistribution (pairing (deg := ![0]) fun (_ : Fin 1 → Space 1) _ => 1) ∧
      distSupport (pairing (deg := ![0]) fun (_ : Fin 1 → Space 1) _ => 1) = Set.univ ∧
      ¬HasCompactSupportIn (pairing (deg := ![0]) fun (_ : Fin 1 → Space 1) _ => 1) Set.univ ∧
      ∀ s : Kernel (trivialBundle 1 ![0]) 1, IsTestKernel s →
        pairing (fun _ _ => 1) s = ∫ x, s x fun _ => 0 := by
  have hsup : tsupport (fun (_ : Fin 1 → Space 1) (_ : Fin 1 → Fin 1) => (1 : ℝ)) = Set.univ :=
    Set.eq_univ_of_forall fun x => subset_tsupport _ fun h =>
      one_ne_zero (congrFun h fun _ => (0 : Fin 1))
  have hd := (distSupport_pairing (deg := ![0]) continuous_const).trans hsup
  refine ⟨isDistribution_pairing continuous_const, hd, fun ⟨C, _, hC, h⟩ => ?_, fun s hs => ?_⟩
  · rw [hd] at h
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    have := hR (EuclideanSpace.single 0 (|R| + 1)) (h (Set.mem_univ fun _ => _) 0 trivial)
    simp at this
    linarith [le_abs_self R, abs_nonneg R, le_abs_self (|R| + 1)]
  · rw [pairing_apply _ hs.1 (hs.2.inter_right (isClosed_tsupport _))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [Fintype.sum_unique, one_mul]
    exact congrArg (s x) (Subsingleton.elim _ _)

/-- In the terms of the source: on the support each projection `X^k → X` is proper. -/
theorem hasProperSupport_iff_domRestrict {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Space n) X] {E : FieldBundle n X} {F : Functional E k} :
    HasProperSupport F ↔ ∀ i, IsProperMap ((distSupport F).domRestrict (Function.eval i)) :=
  hasProperSupport_iff_isProperMap F

/-- The integral over the line has proper support and no compact one: a function of one point is
asked nothing.  In particular the condition does not say that the support is compact where all
points but one are held in a compact set, as here no other points are. -/
theorem hasProperSupport_integral :
    HasProperSupport (pairing (deg := ![0]) fun (_ : Fin 1 → Space 1) _ => 1) ∧
      ¬IsCompact (distSupport (pairing (deg := ![0]) fun (_ : Fin 1 → Space 1) _ => 1)) := by
  rw [HasProperSupport, pairing_one.2.1]
  refine ⟨fun j C hC => ?_, noncompact_univ _⟩
  rw [Set.univ_inter, Subsingleton.elim j 0]
  exact (Homeomorph.funUnique (Fin 1) (Space 1)).isCompact_preimage.2 hC

/-- Local functionals, integrals of differential expressions along the diagonal, have proper support
on any manifold. -/
theorem hasProperSupport_local {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Space n) X] [IsManifold (𝓡 n) ∞ X] [MeasurableSpace X] {μ : Measure X}
    {E : FieldBundle n X} {F : Functional E k} (hF : IsLocalFunctional μ F) :
    HasProperSupport F :=
  hasProperSupport_of_isLocalFunctional hF

/-- A point of the line that stands alone carries a functional: delta functions exist. -/
theorem exists_isDistribution_support_singleton (p : Fin 1 → Space 1) :
    ∃ F : Functional (trivialBundle 1 ![0]) 1, IsDistribution F ∧ distSupport F = {p} :=
  ⟨evalAt p fun _ => 1, isDistribution_evalAt p _,
    distSupport_evalAt p _ (α := fun _ => 0) one_ne_zero⟩

/-- A functional is a function on all arrays that need not be linear there: a delta function
takes two arrays to zero and their sum to one, as one of them is not smooth. -/
theorem evalAt_not_additive :
    ∃ s t : Kernel (trivialBundle 1 ![0]) 1,
      evalAt (onLine 0) (fun _ => 1) s = 0 ∧ evalAt (onLine 0) (fun _ => 1) t = 0 ∧
        evalAt (onLine 0) (fun _ => 1) (s + t) = 1 := by
  classical
  have hsm : IsSmoothKernel (fun _ _ => 1 : Kernel (trivialBundle 1 ![0]) 1) :=
    (isSmoothKernel_iff _).2 contDiff_const
  let u : Kernel (trivialBundle 1 ![0]) 1 := fun x _ => if x = onLine 0 then 1 else 0
  have hu : ¬IsSmoothKernel u := by
    intro h
    have hl : Continuous fun a : ℝ => if a = 0 then (1 : ℝ) else 0 := by
      refine (((continuous_apply fun _ => (0 : Fin 1)).comp h.continuous).comp
        contDiff_onLine.continuous).congr fun a => ?_
      have : onLine a = onLine 0 ↔ a = 0 :=
        ⟨fun e => by simpa [onLine] using congrArg (fun x : Space 1 => x 0) (congrFun e 0),
          fun e => e ▸ rfl⟩
      simp [u, this]
    have h1 : Filter.Tendsto (fun a : ℝ => if a = 0 then (1 : ℝ) else 0) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with a ha
        exact (if_neg ha).symm
    have := tendsto_nhds_unique ((hl.tendsto 0).mono_left nhdsWithin_le_nhds) h1
    simp at this
  have hv : ¬IsSmoothKernel ((fun _ _ => 1 : Kernel (trivialBundle 1 ![0]) 1) - u) := fun h =>
    hu <| (isSmoothKernel_iff u).2 <| by
      simpa using ((isSmoothKernel_iff _).1 hsm).sub ((isSmoothKernel_iff _).1 h)
  refine ⟨u, _, if_neg hu, if_neg hv, ?_⟩
  rw [add_sub_cancel, evalAt_apply _ _ hsm]
  simp

/-- The extension by zero loses and adds nothing: a functional is determined by its values on
test kernels. -/
theorem functional_ext {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    {E : FieldBundle n M} {k : ℕ} {F G : Functional E k} (hF : IsDistribution F)
    (hG : IsDistribution G) (h : ∀ t, IsTestKernel t → F t = G t) : F = G :=
  hF.ext_of_testKernel hG h

open TopologicalSpace FurtherNotions.MathlibLinks Distributions in
/-- On Euclidean space the functionals on a real function are Mathlib's distributions, each with
its support: the extension to further arrays adds nothing, and continuity on smooth families is
continuity for the topology of test functions. -/
theorem exists_bijective_distribution (n k : ℕ) :
    ∃ Φ : {F : Functional (trivialBundle n ![0]) k // IsDistribution F} →
        𝓓'((⊤ : Opens (Fin k → Space n)), ℝ),
      Function.Bijective Φ ∧ ∀ F,
        (∀ φ, Φ F φ = F.1 fun x _ => φ x) ∧ Distribution.dsupport (Φ F) = distSupport F.1 := by
  obtain ⟨Ψ, hΨ, hval⟩ := exists_bijective_testFunction (E := trivialBundle n ![0]) (k := k)
  let e : ((Fin k → Fin 1) → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique _ ℝ ℝ
  let up := TestFunction.postcompCLM (Ω := (⊤ : Opens (Fin k → Space n))) (n := ⊤)
    (e.symm : ℝ →L[ℝ] (Fin k → Fin 1) → ℝ)
  let down := TestFunction.postcompCLM (Ω := (⊤ : Opens (Fin k → Space n))) (n := ⊤)
    (e : ((Fin k → Fin 1) → ℝ) →L[ℝ] ℝ)
  have hud φ : up (down φ) = φ := TestFunction.ext fun x => e.symm_apply_apply (φ x)
  have hdu φ : down (up φ) = φ := TestFunction.ext fun x => e.apply_symm_apply (φ x)
  let Φ (F : {F : Functional (trivialBundle n ![0]) k // IsDistribution F}) :
      𝓓'((⊤ : Opens (Fin k → Space n)), ℝ) := (Ψ F).1.comp up
  have hΦ F φ : Φ F φ = F.1 fun x _ => φ x := hval F _
  have hsup (φ : 𝓓((⊤ : Opens (Fin k → Space n)), ℝ)) : tsupport (up φ) = tsupport φ :=
    congrArg closure <| Set.ext fun x => not_congr (e.symm.map_eq_zero_iff (x := φ x))
  refine ⟨Φ, ⟨fun F G h => hΨ.1 (Subtype.ext (ContinuousLinearMap.ext fun φ => ?_)), fun T => ?_⟩,
    fun F => ⟨hΦ F, Set.ext fun x => ?_⟩⟩
  · rw [← hud φ]
    exact DFunLike.congr_fun h (down φ)
  · obtain ⟨F, hF⟩ := hΨ.2 ⟨ContinuousLinearMap.comp T down, fun φ ψ h => by
      rw [projectKernel_trivialBundle] at h
      rw [DFunLike.coe_injective h]⟩
    refine ⟨F, ContinuousLinearMap.ext fun φ => ?_⟩
    change (Ψ F).1 (up φ) = T φ
    rw [hF]
    exact congrArg T (hdu φ)
  · rw [Distribution.mem_dsupport_iff_forall_exists_ne]
    refine ⟨fun h W hW hx => ?_, fun h W hx hW => ?_⟩
    · obtain ⟨φ, hφ, hne⟩ := h W hx hW
      exact ⟨up φ, isTestKernel_testFunction (E := trivialBundle n ![0]) (up φ),
        (hsup φ).trans_subset hφ, fun h0 => hne ((hΦ F φ).trans h0)⟩
    · obtain ⟨s, hs, hsW, hne⟩ := h W hW hx
      obtain ⟨φ, rfl⟩ := exists_testFunction hs
      refine ⟨down φ, ?_, ?_⟩
      · rwa [← hsup, hud]
      · rw [← hval F, ← hud φ] at hne
        exact hne

/-- On an even variable the linear functionals form a real line: each is a multiple of any
other with a support. -/
theorem linear_functionals_line :
    ∀ F G : Functional evenBundle 1, IsDistribution F → IsDistribution G →
      (distSupport F).Nonempty → ∃ c : Functional evenBundle 0, shuffleProduct F c = G := by
  intro F G hF hG ⟨x, hx⟩
  let one : Kernel evenBundle 1 := fun _ _ => 1
  have hs : ∀ {H : Functional evenBundle 1}, IsDistribution H → ∀ t : Kernel evenBundle 1,
      H t = t (origin 1) (fun _ => 0) * H one := by
    intro H hH t
    have ht : t = t (origin 1) (fun _ => 0) • one := by
      funext y α
      obtain rfl := Subsingleton.elim y (origin 1)
      obtain rfl := Subsingleton.elim α fun _ => 0
      simp [one]
    conv_lhs => rw [ht]
    exact hH.map_smul _ _ ⟨isSmoothKernel_even _, (Set.toFinite _).isCompact⟩
  obtain ⟨t, -, -, hne⟩ := hx Set.univ isOpen_univ trivial
  have h1 : F one ≠ 0 := fun h => hne (by rw [hs hF t, h, mul_zero])
  refine ⟨evalAt (origin 0) fun _ => G one / F one, funext fun t => ?_⟩
  have he : shuffles 1 0 = ({1} : Finset (Equiv.Perm (Fin 1))) := by decide
  rw [shuffleProduct, he, Finset.sum_singleton, reindex_one, tensor, hs hF, hs hG]
  simp only [evalAt_apply _ _ (isSmoothKernel_even _)]
  rw [Fintype.sum_unique,
    show Fin.append (origin 1) (origin 0) = origin 1 from Subsingleton.elim _ _,
    show ∀ w : Fin 1 → Fin 1, t (origin 1) w = t (origin 1) fun _ => 0 from fun w =>
      congrArg _ (Subsingleton.elim _ _)]
  simp [FieldBundle.wordDegree]
  field_simp
  rw [hs hG t]
  simp only [one]
  ring

/-- The constants are real numbers: two of them agree if the square of one is the negative of the
square of the other. -/
theorem constant_sq_eq_neg_sq (A B : Series evenBundle) (hA : IsDistribution (A 0 0))
    (hB : IsDistribution (B 0 0))
    (h : seriesMul A A 0 0 = seriesSMul (-1) (seriesMul B B) 0 0) : A 0 0 = B 0 0 := by
  have hs : ∀ {c : Functional evenBundle 0}, IsDistribution c → ∀ r : ℝ,
      c (fun _ _ => r) = r * c fun _ _ => 1 := fun {c} hc r => by
    have hr : (fun _ _ => r : Kernel evenBundle 0) = r • fun _ _ => 1 := by
      funext x α
      simp
    rw [hr]
    exact hc.map_smul _ _ ⟨isSmoothKernel_even _, (Set.toFinite _).isCompact⟩
  have he : shuffles 0 0 = ({1} : Finset (Equiv.Perm (Fin 0))) := by decide
  have hj : ∀ {C : Jet evenBundle}, IsDistribution (C 0) →
      jetMul C C 0 (fun _ _ => 1) = C 0 (fun _ _ => 1) * C 0 fun _ _ => 1 := fun {C} hC => by
    rw [jetMul, Finset.sum_eq_single ⟨(0, 0), by simp⟩ (fun p _ hp => absurd
      (Subtype.ext (by simpa using p.2)) hp) (fun h => absurd (Finset.mem_univ _) h),
      castFunctional, shuffleProduct, he, Finset.sum_singleton]
    simp only [castKernel, reindex_one, tensor, FieldBundle.wordDegree, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, zpow_zero, mul_one]
    exact hs hC _
  have h0 : antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  have h1 := congrFun h fun _ _ => 1
  simp only [seriesMul, seriesSMul, h0, Finset.sum_singleton, Pi.smul_apply, hj hA, hj hB] at h1
  rw [show PowerSeries.coeff 0 (-1 : PowerSeries ℝ) = -1 by simp, neg_one_smul] at h1
  have hn := mul_self_nonneg (A 0 0 fun _ _ => 1)
  have hm := mul_self_nonneg (B 0 0 fun _ _ => 1)
  funext s
  rw [show s = fun _ _ => s (fun _ => 0) fun _ => 0 from funext fun x => funext fun α =>
    congrArg₂ s (Subsingleton.elim _ _) (Subsingleton.elim _ _), hs hA, hs hB,
    mul_self_eq_zero.1 (by linarith : (A 0 0 fun _ _ => 1) * (A 0 0 fun _ _ => 1) = 0),
    mul_self_eq_zero.1 (by linarith : (B 0 0 fun _ _ => 1) * (B 0 0 fun _ _ => 1) = 0)]

/-- The constants are real numbers: none of them has square `-1`. -/
theorem constant_sq_ne_neg_one :
    ∀ c : Functional evenBundle 0, IsDistribution c →
      shuffleProduct c c (fun _ _ => 1) ≠ -1 := by
  intro c hc
  have hs : ∀ r : ℝ, c (fun _ _ => r) = r * c fun _ _ => 1 := fun r => by
    have hr : (fun _ _ => r : Kernel evenBundle 0) = r • fun _ _ => 1 := by
      funext x α
      simp
    rw [hr]
    exact hc.map_smul _ _ ⟨isSmoothKernel_even _, (Set.toFinite _).isCompact⟩
  have he : shuffles 0 0 = ({1} : Finset (Equiv.Perm (Fin 0))) := by decide
  have hm : shuffleProduct c c (fun _ _ => 1) = c (fun _ _ => 1) * c fun _ _ => 1 := by
    rw [shuffleProduct, he, Finset.sum_singleton]
    simp only [reindex_one, tensor, FieldBundle.wordDegree, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, zpow_zero, mul_one]
    exact hs _
  intro h
  have h1 := hm.symm.trans h
  linarith [mul_self_nonneg (c fun _ _ => 1)]

/-- The constants are real and not complex numbers: not each of them is a square. -/
theorem exists_constant_not_square :
    ∃ c : Functional evenBundle (0 + 0), IsDistribution c ∧
      ∀ d : Functional evenBundle 0, IsDistribution d → shuffleProduct d d ≠ c := by
  refine ⟨evalAt (origin 0) fun _ => -1, isDistribution_evalAt _ _, fun d hd h => ?_⟩
  refine constant_sq_ne_neg_one d hd ((congrFun h fun _ _ => 1).trans ?_)
  rw [evalAt_apply _ _ (isSmoothKernel_even _)]
  simp

/-- The completed algebra is not reduced: it has an idempotent beside zero, the unit. -/
theorem exists_two_idempotents :
    ∃ e o : Jet evenBundle, e ≠ o ∧ jetMul e e = e ∧ jetMul o o = o := by
  refine ⟨taylorJet 1, taylorJet 0, fun h => ?_, ?_, ?_⟩
  · have := congrFun (congrFun h 0) fun _ _ => 1
    simp [taylorJet_apply] at this
  · rw [jetMul_taylorJet, one_mul]
  · rw [jetMul_taylorJet, mul_zero]


/-- The Laplacian on sequences of functionals, degree by degree. -/
def laplacianJet {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} (K : Kernel E 2)
    (A : Jet E) : Jet E :=
  fun m => onSmooth (bvLaplacian K (A (2 + m)))

/-- How far the Laplacian is from an odd derivation on a product whose first factor has degree
`d`: the bracket. -/
def laplacianDefect {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} (K : Kernel E 2) (d : ℤ)
    (A B : Jet E) : Jet E :=
  laplacianJet K (observableMul A B) - observableMul (laplacianJet K A) B -
    (-1 : ℝ) ^ d • observableMul A (laplacianJet K B)

/-- The Laplacian of a kernel of degree one squares to zero. -/
theorem bvLaplacian_sq {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U : Set M} {f : ℤ} {K : Kernel E 2} {A : Jet E}
    (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)
    (hA : IsClassicalObservable U f A) : laplacianJet K (laplacianJet K A) = 0 :=
  FurtherTheory.bvLaplacian_bvLaplacian hK hKe hA

/-- Its failure to be a derivation is the bracket of the kernel: the cross terms, with sign. -/
theorem bvLaplacian_product_rule {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U : Set M} {f g : ℤ} {K : Kernel E 2} {A B : Jet E}
    (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)
    (hA : IsClassicalObservable U f A) (hB : IsClassicalObservable U g B) :
    laplacianDefect K f A B = (-1 : ℝ) ^ (f + g) • fun m => onSmooth (jetCross K A B m) := by
  show laplacianJet K _ - _ - _ = _
  rw [show laplacianJet K (observableMul A B) = _ from
    FurtherTheory.bvLaplacian_observableMul hK hKe hA hB]
  show observableMul (laplacianJet K A) B + _ + _ - _ - _ = _
  unfold laplacianJet observableCross
  abel

/-- It is of second order: the bracket is a derivation in its first argument, with the sign of
an odd bracket. -/
theorem bvLaplacian_second_order {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U : Set M} {f g g' : ℤ} {K : Kernel E 2} {A B C : Jet E}
    (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)
    (hA : IsClassicalObservable U f A) (hB : IsClassicalObservable U g B)
    (hC : IsClassicalObservable U g' C) :
    laplacianDefect K (f + g) (observableMul A B) C =
      (-1 : ℝ) ^ f • observableMul A (laplacianDefect K g B C) +
        (-1 : ℝ) ^ (f * g + g) • observableMul B (laplacianDefect K f A C) :=
  FurtherTheory.bvLaplacian_defect_observableMul hK hKe hA hB hC

section Points

/-- The coordinate of the component `c` at the point `p`. -/
def coordAt {n N : ℕ} {deg : Fin N → ℤ} (p : Space n) (c : Fin N) :
    Functional (trivialBundle n deg) 1 :=
  fun s => s (fun _ => p) fun _ => c

/-- Degrees add over the slots. -/
theorem isOfDegree_two_slots :
    IsOfDegree (poly (delta ![1, 1])) (-2) ∧ ¬IsOfDegree (poly (delta ![1, 1])) (-1) ∧
      IsOfDegree (poly (delta ![0, 1])) (-1) ∧ ¬IsOfDegree (poly (delta ![0, 1])) 0 := by
  refine ⟨fun s _ h => ?_, fun h => ?_, fun s _ h => ?_, fun h => ?_⟩
  · rw [poly_delta]
    exact h _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two])
  · have := h (basis ![1, 1]) (isTestKernel_point _) fun x α hα => by
      simp only [basis]
      rw [if_neg]
      rintro rfl
      simp [FieldBundle.wordDegree, Fin.sum_univ_two] at hα
    simp [poly_delta, basis] at this
  · rw [poly_delta]
    exact h _ _ (by simp [FieldBundle.wordDegree, Fin.sum_univ_two])
  · have := h (basis ![0, 1]) (isTestKernel_point _) fun x α hα => by
      simp only [basis]
      rw [if_neg]
      rintro rfl
      simp [FieldBundle.wordDegree, Fin.sum_univ_two] at hα
    simp [poly_delta, basis] at this

/-- A transposition exchanges the two points. -/
theorem reindex_points {n : ℕ} (p q : Space n) (s : Kernel (trivialBundle n ![0]) 2) :
    reindex (Equiv.swap 0 1) s ![p, q] ![0, 0] = s ![q, p] ![0, 0] := by
  have hx : (![p, q] : Fin 2 → Space n) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![q, p] := by
    funext i; fin_cases i <;> rfl
  have hw : (![0, 0] : Fin 2 → Fin 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![0, 0] :=
    Subsingleton.elim _ _
  simp [reindex, koszulSign, hx, hw]

/-- The product of the values at two points is evaluated at both orders of the points. -/
theorem shuffleProduct_points {n : ℕ} (p q : Space n) (s : Kernel (trivialBundle n ![0]) 2) :
    shuffleProduct (coordAt (deg := ![0]) p 0) (coordAt (deg := ![0]) q 0) s =
      s ![p, q] ![0, 0] + s ![q, p] ![0, 0] := by
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hp : Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q) = ![p, q] := by
    funext i; fin_cases i <;> rfl
  have ha : Fin.append (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) = ![0, 0] :=
    Subsingleton.elim _ _
  simp only [shuffleProduct, shuffles_one_one, he]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, reindex_one]
  simp [tensor, coordAt, hp, ha, FieldBundle.wordDegree]
  exact reindex_points p q s

/-- The contraction of the value at three points takes the kernel at the first two, in their order,
and leaves the argument at the third. -/
theorem contract_points {n : ℕ} (p q r : Space n) (K : Kernel (trivialBundle n ![0]) 2)
    (w : Kernel (trivialBundle n ![0]) 1) :
    contract K (fun s : Kernel (trivialBundle n ![0]) (2 + 1) => s ![p, q, r] ![0, 0, 0]) w =
      1 / 2 * (K ![p, q] ![0, 0] * w ![r] ![0]) := by
  have h1 : (![p, q, r] : Fin 3 → Space n) ∘ Fin.castAdd 1 = ![p, q] := by
    funext i; fin_cases i <;> rfl
  have h2 : (![p, q, r] : Fin 3 → Space n) ∘ Fin.natAdd 2 = ![r] := by
    funext i; fin_cases i; rfl
  simp only [contract, insertKernel]
  exact congrArg _ (congrArg₂ _ (congrArg₂ K h1 (Subsingleton.elim _ _))
    (congrArg₂ w h2 (Subsingleton.elim _ _)))

/-- One of two odd variables as a Taylor sequence. -/
def oddJet (i : Fin 2) : Jet oddBundle
  | 1 => coordAt (deg := ![1, 1]) 0 i
  | _ => 0

/-- The product of two different odd variables depends on their order: on the two vectors it is
`-1` for the variables in the order of the vectors, and `1` for the other order. -/
theorem jetMul_oddJet :
    jetMul (oddJet 0) (oddJet 1) 2 (fun _ β => if β = ![0, 1] then 1 else 0) = -1 ∧
      jetMul (oddJet 1) (oddJet 0) 2 (fun _ β => if β = ![0, 1] then 1 else 0) = 1 := by
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h (i j : Fin 2) (s : Kernel oddBundle 2) : jetMul (oddJet i) (oddJet j) 2 s =
      shuffleProduct (coordAt (deg := ![1, 1]) 0 i) (coordAt (deg := ![1, 1]) 0 j) s := by
    simp only [jetMul, Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
    · rfl
    · rintro ⟨⟨a, b⟩, hp⟩ _ hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases a with _ | _ | a
      · exact Finset.sum_eq_zero fun _ _ => rfl
      · obtain rfl : b = 1 := by simp at hp; omega
        exact absurd rfl hne
      · exact Finset.sum_eq_zero fun _ _ => rfl
    · simp
  simp only [h, shuffleProduct, shuffles_one_one, he]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  simp [tensor, coordAt, reindex, koszulSign, FieldBundle.wordDegree, Fin.prod_univ_two,
    funext_iff, Fin.forall_fin_two, Fin.append, Fin.addCases]

/-- Two fields on the line, one even and one odd. -/
abbrev lineBundle : FieldBundle 1 (Space 1) := trivialBundle 1 ![0, 1]

/-- The derivative of the even field, as the odd one. -/
def oddDeriv : FieldOp lineBundle :=
  fun u x a => if a = (1 : Fin 2) then
    deriv (fun t : ℝ => u (x + EuclideanSpace.single 0 t) (0 : Fin 2)) 0 else 0

/-- On the product of the odd coordinates at two points the derivation differentiates in either
point, with the Koszul sign. -/
theorem opDerivation_points (p q : Space 1) (w : Kernel lineBundle 2) :
    opDerivation oddDeriv (fun s : Kernel lineBundle 2 => s ![p, q] ![1, 1]) w =
      -deriv (fun t : ℝ => w ![p + EuclideanSpace.single 0 t, q] ![0, 1]) 0 +
        deriv (fun t : ℝ => w ![p, q + EuclideanSpace.single 0 t] ![1, 0]) 0 := by
  have hu : ∀ t : Space 1, Function.update ![p, q] 0 t = ![t, q] ∧
      Function.update ![p, q] 1 t = ![p, t] := fun t =>
    ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩
  have hc : Function.update ![(1 : Fin 2), 1] 0 0 = ![0, 1] ∧
      Function.update ![(1 : Fin 2), 1] 1 0 = ![1, 0] :=
    ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩
  simp [opDerivation, applyAt, oddDeriv, parity, Fin.sum_univ_two, Finset.sum_filter,
    hu, hc, FieldBundle.wordDegree]

/-- The product is graded commutative: passing `F` and `G` costs the sign of their degrees. -/
theorem shuffleProduct_graded_comm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {k l : ℕ} {F : Functional E k} {G : Functional E l} {d e : ℤ}
    (hFd : IsOfDegree F d) (hGe : IsOfDegree G e) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    shuffleProduct G F (castKernel (Nat.add_comm k l) s) =
      (-1 : ℝ) ^ (d * e) * shuffleProduct F G s :=
  shuffleProduct_comm hFd hGe hF hFc hG hGc hs

/-- The operator `raise` squares to zero and so does the derivation it induces, on the product of
two odd variables: the two orders of differentiation cancel. -/
theorem opDerivation_sq (s : Kernel pointBundle 2) :
    opDerivation raise (opDerivation raise (poly (delta ![1, 1]))) s = 0 := by
  have hu : Function.update ![(1 : Fin 2), 1] 0 0 = ![0, 1] ∧
      Function.update ![(1 : Fin 2), 1] 1 0 = ![1, 0] ∧
      Function.update ![(0 : Fin 2), 1] 1 0 = ![0, 0] ∧
      Function.update ![(1 : Fin 2), 0] 0 0 = ![0, 0] := by decide
  simp [opDerivation, poly_delta, applyAt, raise, parity, FieldBundle.wordDegree,
    Fin.sum_univ_two, Finset.sum_filter, hu]

/-- The induced derivation takes the odd variable, of degree `-1`, to one of degree `0`. -/
theorem opDerivation_degree :
    IsOfDegree (opDerivation raise (poly (delta ![1]))) 0 ∧
      ¬IsOfDegree (opDerivation raise (poly (delta ![1]))) (-1) := by
  rw [opDerivation_raise_coord, if_pos rfl]
  refine ⟨fun s _ h => ?_, fun h => ?_⟩
  · rw [poly_delta]
    exact h _ _ (by simp [FieldBundle.wordDegree])
  · have := h (basis ![0]) (isTestKernel_point _) fun x α hα => by
      simp only [basis]
      rw [if_neg]
      rintro rfl
      simp [FieldBundle.wordDegree] at hα
    simp [poly_delta, basis] at this

end Points

end

end BVTheory.FunctionalTests

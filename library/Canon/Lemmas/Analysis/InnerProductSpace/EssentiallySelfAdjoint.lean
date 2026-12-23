/-
Restrictions of bounded operators to dense subspaces, and self-adjoint extensions.
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# Restrictions to dense subspaces

* `ContinuousLinearMap.closure_toPMap_of_dense`: the closure of a bounded operator on a dense
  subspace is the operator.
* `LinearPMap.adjoint_le_adjoint`: taking adjoints reverses inclusions.
* `lp.finitelySupported`: the square summable sequences of finite support.
* `lp.diagonal`: multiplication of these sequences by a real sequence, a symmetric operator whose
  closure is its adjoint.
* `lp.differences`: the dense span of the differences of successive basis vectors; on it the
  operator `lp.diagonal fun n => n` has a smaller closure.
-/

open scoped LinearPMap ENNReal InnerProductSpace
open Filter Topology

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace ContinuousLinearMap

variable (T : E →L[𝕜] E) {p : Submodule 𝕜 E}

/-- A bounded operator on all of the space is closed. -/
theorem isClosed_toPMap_top : ((T : E →ₗ[𝕜] E).toPMap ⊤).IsClosed := by
  have h : (((T : E →ₗ[𝕜] E).toPMap ⊤).graph : Set (E × E)) = {x | T x.1 = x.2} := by
    ext x
    simp [LinearPMap.mem_graph_iff]
  unfold LinearPMap.IsClosed
  rw [h]
  exact isClosed_eq (T.continuous.comp continuous_fst) continuous_snd

/-- The closure of a bounded operator on a dense subspace is the operator. -/
theorem closure_toPMap_of_dense (hp : Dense (p : Set E)) :
    ((T : E →ₗ[𝕜] E).toPMap p).IsClosable ∧
      ((T : E →ₗ[𝕜] E).toPMap p).closure = (T : E →ₗ[𝕜] E).toPMap ⊤ := by
  have hle : (T : E →ₗ[𝕜] E).toPMap p ≤ (T : E →ₗ[𝕜] E).toPMap ⊤ :=
    ⟨fun _ _ => trivial, fun x y e => congrArg T e⟩
  have hc := (isClosed_toPMap_top T).isClosable.leIsClosable hle
  refine ⟨hc, LinearPMap.eq_of_eq_graph (le_antisymm ?_ fun x hx => ?_)⟩
  · rw [← hc.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle)
      (isClosed_toPMap_top T)
  · rw [← hc.graph_closure_eq_closure_graph]
    have hx' : T x.1 = x.2 := by simpa [LinearPMap.mem_graph_iff] using hx
    have hcont : Continuous fun z : E => (z, T z) := continuous_id.prodMk T.continuous
    refine closure_mono ?_ ((image_closure_subset_closure_image hcont)
      ⟨x.1, hp.closure_eq ▸ Set.mem_univ _, Prod.ext rfl hx'⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact LinearPMap.mem_graph ((T : E →ₗ[𝕜] E).toPMap p) ⟨z, hz⟩

end ContinuousLinearMap

namespace LinearPMap

variable [CompleteSpace E] {A B : E →ₗ.[𝕜] E}

/-- Taking adjoints reverses inclusions of densely defined operators. -/
theorem adjoint_le_adjoint (hA : Dense (A.domain : Set E)) (h : A ≤ B) : B† ≤ A† := by
  refine IsFormalAdjoint.le_adjoint hA fun x y => ?_
  rw [h.2 (x := x) (y := ⟨x, h.1 x.2⟩) rfl]
  exact ((B.adjoint_isFormalAdjoint (hA.mono h.1)).symm ⟨x, h.1 x.2⟩ y)

end LinearPMap

namespace lp

/-- The square summable sequences with only finitely many terms that are not zero. -/
def finitelySupported : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) where
  carrier := {f | (Function.support (f : ℕ → ℂ)).Finite}
  zero_mem' := Set.finite_empty.subset fun _ hn => hn rfl
  add_mem' hf hg := (hf.union hg).subset (Function.support_add _ _)
  smul_mem' c _ hf := hf.subset (Function.support_const_smul_subset c _)

/-- A sequence with one term has finite support. -/
theorem single_mem_finitelySupported (n : ℕ) (c : ℂ) : lp.single 2 n c ∈ finitelySupported := by
  refine (Set.finite_singleton n).subset fun k hk => ?_
  by_contra hne
  exact hk (lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 n c hne)

/-- The sequences of finite support are dense. -/
theorem dense_finitelySupported : Dense (finitelySupported : Set (lp (fun _ : ℕ => ℂ) 2)) :=
  fun f => mem_closure_of_tendsto (lp.hasSum_single (by norm_num) f)
    (Eventually.of_forall fun _ => Submodule.sum_mem _ fun n _ =>
      single_mem_finitelySupported n (f n))

/-- Not every square summable sequence has finite support. -/
theorem finitelySupported_ne_top : finitelySupported ≠ ⊤ := by
  intro h
  have hm : Memℓp (fun n : ℕ => ((1 / 2 : ℝ) ^ n : ℂ)) 2 := by
    refine memℓp_gen (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      summable_geometric_two)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have := (Submodule.eq_top_iff'.1 h) ⟨_, hm⟩
  refine Set.infinite_univ (α := ℕ) (this.subset fun n _ => ?_)
  simp [Function.mem_support]

/-- Multiplication of the sequences of finite support by a real sequence. -/
def diagonal (a : ℕ → ℝ) : lp (fun _ : ℕ => ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ => ℂ) 2 where
  domain := finitelySupported
  toFun :=
    { toFun f := ⟨fun n => a n * f.1 n, memℓp_gen (summable_of_hasFiniteSupport
        (f.2.subset fun n hn h => hn (by simp [h])))⟩
      map_add' f g := Subtype.ext (funext fun n => mul_add (a n : ℂ) (f.1 n) (g.1 n))
      map_smul' c f := Subtype.ext (funext fun n => mul_left_comm (a n : ℂ) c (f.1 n)) }

theorem diagonal_apply (a : ℕ → ℝ) (f : (diagonal a).domain) (n : ℕ) :
    diagonal a f n = a n * f.1 n := rfl

theorem diagonal_single (a : ℕ → ℝ) (n : ℕ) (c : ℂ) :
    diagonal a ⟨lp.single 2 n c, single_mem_finitelySupported n c⟩ = lp.single 2 n (a n * c) := by
  ext k
  rw [diagonal_apply]
  rcases eq_or_ne k n with rfl | h
  · simp
  · simp [lp.single_apply, h]

/-- Multiplication by a real sequence is symmetric. -/
theorem isFormalAdjoint_diagonal (a : ℕ → ℝ) : (diagonal a).IsFormalAdjoint (diagonal a) :=
  fun f g => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [diagonal_apply, diagonal_apply]
    simp
    ring

/-- The adjoint multiplies by the same sequence. -/
theorem adjoint_diagonal_apply (a : ℕ → ℝ) (f : (diagonal a)†.domain) (n : ℕ) :
    (diagonal a)† f n = a n * f.1 n := by
  have h := (diagonal a).adjoint_isFormalAdjoint dense_finitelySupported f
    ⟨_, single_mem_finitelySupported n 1⟩
  rw [diagonal_single, lp.inner_single_right, lp.inner_single_right] at h
  simpa [mul_comm] using congrArg (starRingEnd ℂ) h

/-- Multiplication by a real sequence is closable, and its closure is its adjoint. -/
theorem closure_diagonal (a : ℕ → ℝ) :
    (diagonal a).IsClosable ∧ (diagonal a).closure = (diagonal a)† := by
  have hle := (isFormalAdjoint_diagonal a).le_adjoint dense_finitelySupported
  have hcl := (diagonal a).adjoint_isClosed dense_finitelySupported
  have hc : (diagonal a).IsClosable := hcl.isClosable.leIsClosable hle
  refine ⟨hc, LinearPMap.eq_of_eq_graph ?_⟩
  rw [← hc.graph_closure_eq_closure_graph]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle) hcl) ?_
  rintro ⟨f, g⟩ hfg
  obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hfg
  refine mem_closure_of_tendsto ((lp.hasSum_single (by norm_num) x.1).prodMk
    (lp.hasSum_single (by norm_num) ((diagonal a)† x)))
    (Eventually.of_forall fun s => Submodule.sum_mem _ fun n _ => ?_)
  rw [adjoint_diagonal_apply, ← diagonal_single]
  exact LinearPMap.mem_graph (diagonal a) ⟨_, single_mem_finitelySupported n _⟩

/-- Multiplication of the `n`-th term by `n` is not continuous. -/
theorem not_continuous_diagonal : ¬ Continuous (diagonal fun n => n) := by
  intro h
  let A : (diagonal fun n => n).domain →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
    ⟨(diagonal fun n => n).toFun, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖A‖
  have hA := A.le_opNorm ⟨_, single_mem_finitelySupported n 1⟩
  have e : ‖A ⟨_, single_mem_finitelySupported n 1⟩‖ = n := by
    change ‖diagonal (fun n => n) ⟨_, single_mem_finitelySupported n 1⟩‖ = n
    rw [diagonal_single, lp.norm_single (by norm_num)]
    simp
  rw [e, Submodule.coe_norm, lp.norm_single (by norm_num), norm_one, mul_one] at hA
  exact absurd hA (not_le.2 hn)

/-- The span of the differences of successive basis vectors. -/
def differences : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  Submodule.span ℂ (Set.range fun n => lp.single 2 (n + 1) 1 - lp.single 2 n 1)

theorem differences_le_finitelySupported : differences ≤ finitelySupported :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun n => Submodule.sub_mem _
    (single_mem_finitelySupported (n + 1) 1) (single_mem_finitelySupported n 1))

/-- The differences of successive basis vectors have dense span: a sequence orthogonal to them is
constant. -/
theorem dense_differences : Dense (differences : Set (lp (fun _ : ℕ => ℂ) 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have h (n : ℕ) : f n = f 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := hf _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [inner_sub_left, lp.inner_single_left, lp.inner_single_left] at h
      simpa [sub_eq_zero, ih] using h
  have hs := (lp.memℓp f).summable (by norm_num)
  simp only [h] at hs
  have h0 : f 0 = 0 := by simpa using (summable_const_iff _).1 hs
  ext n
  rw [h, h0]
  rfl

/-- On the span of the differences of successive basis vectors, the closure of multiplication of
the `n`-th term by `n` does not reach the basis vectors. -/
theorem closure_domRestrict_differences_ne
    (hc : ((diagonal fun n => n).domRestrict differences).IsClosable) :
    ((diagonal fun n => n).domRestrict differences).closure ≠ (diagonal fun n => n).closure := by
  intro he
  have hm : Memℓp (fun n : ℕ => (n : ℂ)⁻¹) 2 := memℓp_gen (by simp)
  let φ : lp (fun _ : ℕ => ℂ) 2 × lp (fun _ : ℕ => ℂ) 2 →L[ℂ] ℂ :=
    (innerSL ℂ (lp.single 2 0 1)).coprod (innerSL ℂ ⟨_, hm⟩)
  let L : (diagonal fun n => n).domain →ₗ[ℂ] ℂ :=
    φ.toLinearMap ∘ₗ (Submodule.subtype _).prod (diagonal fun n => n).toFun
  have hL (n : ℕ) : L ⟨lp.single 2 n 1, single_mem_finitelySupported n 1⟩ = 1 := by
    change φ (lp.single 2 n 1, diagonal (fun n => n) ⟨lp.single 2 n 1, _⟩) = 1
    rw [diagonal_single]
    rcases eq_or_ne n 0 with rfl | h
    · simp [φ]
    · simp [φ, lp.inner_single_right, h]
  have hd : differences ≤ (LinearMap.ker L).map (diagonal fun n => n).domain.subtype :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun n =>
      ⟨⟨_, single_mem_finitelySupported (n + 1) 1⟩ - ⟨_, single_mem_finitelySupported n 1⟩,
        by simp [hL], rfl⟩)
  have hle : ((diagonal fun n => n).domRestrict differences).closure.graph ≤
      LinearMap.ker φ.toLinearMap := by
    rw [← hc.graph_closure_eq_closure_graph]
    refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
    rintro ⟨f, g⟩ hfg
    obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hfg
    obtain ⟨y, hy, hxy⟩ := hd x.2.1
    rw [LinearPMap.domRestrict_apply hxy.symm, ← hxy]
    exact hy
  rw [he] at hle
  exact one_ne_zero ((hL 0).symm.trans (hle (LinearPMap.le_graph_of_le (LinearPMap.le_closure _)
    (LinearPMap.mem_graph (diagonal fun n => n) ⟨_, single_mem_finitelySupported 0 1⟩))))

end lp

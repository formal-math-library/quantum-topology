import Canon.Geometry.Manifold.Transversality
import Canon.Geometry.Manifold.RegularValueOn
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set
open scoped Manifold

namespace Manifold.TransversalitySanity

noncomputable def sumSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => v 0 ^ 2 + v 1 ^ 2

noncomputable def xAxis : ℝ → ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ

noncomputable def yAxis : ℝ → ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ

def lineOne : ℝ → ℝ × ℝ := fun t => (t, 1)

theorem sumSq_eq : sumSq = fun v => ‖v‖ ^ 2 := by
  funext v
  simp [sumSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem mdifferentiableAt_sumSq (v : EuclideanSpace ℝ (Fin 2)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) sumSq v := by
  rw [mdifferentiableAt_iff_differentiableAt, sumSq_eq]
  exact (hasStrictFDerivAt_norm_sq v).differentiableAt

theorem mfderiv_sumSq (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) sumSq v = 2 • innerSL ℝ v := by
  rw [mfderiv_eq_fderiv, sumSq_eq, fderiv_norm_sq_apply]
  rfl

theorem surjective_two_innerSL {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Function.Surjective ⇑(2 • innerSL ℝ v) := by
  intro t
  have hn0 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hv)
  refine ⟨(t / (2 * ‖v‖ ^ 2)) • v, ?_⟩
  change 2 • (inner ℝ v ((t / (2 * ‖v‖ ^ 2)) • v)) = t
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, nsmul_eq_mul]
  field_simp
  push_cast
  ring

theorem isRegularValue_sumSq_of_pos (c : ℝ) (hc : 0 < c) :
    IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) sumSq c := by
  intro v hv
  refine ⟨mdifferentiableAt_sumSq v, ?_⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [sumSq] at hv
    exact hc.ne hv
  rw [mfderiv_sumSq]
  exact surjective_two_innerSL hv0

theorem not_isRegularValue_sumSq_zero :
    ¬ IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) sumSq 0 := by
  intro h
  obtain ⟨-, hs⟩ := h 0 (by simp [sumSq])
  rw [mfderiv_sumSq] at hs
  have hs' : Function.Surjective ⇑(2 • innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))) := hs
  obtain ⟨w, hw⟩ := hs' 1
  simp at hw

theorem isRegularValue_sumSq_neg_one :
    IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) sumSq (-1) := by
  intro v hv
  exfalso
  have h0 : 0 ≤ sumSq v := by unfold sumSq; positivity
  linarith

section Point

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem isTransverse_point_iff_isRegularValue (f : M → N) (y : N) :
    IsTransverse I J 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f (fun _ : EuclideanSpace ℝ (Fin 0) => y) ↔
      IsRegularValue I J f y := by
  constructor
  · intro h x hx
    obtain ⟨h1, -, h3⟩ := h x (mem_univ x) 0 hx
    refine ⟨h1, fun z => ?_⟩
    obtain ⟨a, ⟨b, rfl⟩, w, ⟨q, rfl⟩, hz⟩ := Submodule.mem_sup.1 (Submodule.eq_top_iff'.1 h3 z)
    refine ⟨b, ?_⟩
    subst hz
    rw [mfderiv_const]
    exact (add_zero _).symm
  · intro h x _ p hx
    obtain ⟨h1, h3⟩ := h x hx
    exact ⟨h1, mdifferentiableAt_const, eq_top_iff.2 fun z _ => Submodule.mem_sup_left (h3 z)⟩

theorem isTransverse_id {f : M → N} (hf : MDifferentiable I J f) :
    IsTransverse I J J f (id : N → N) := by
  intro x _ p _
  refine ⟨hf x, mdifferentiableAt_id, ?_⟩
  rw [mfderiv_id, eq_top_iff]
  intro z _
  exact Submodule.mem_sup_right ⟨z, rfl⟩

end Point

theorem isTransverse_xAxis_yAxis :
    IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) xAxis yAxis := by
  intro x _ p _
  refine ⟨mdifferentiableAt_iff_differentiableAt.2 (ContinuousLinearMap.differentiableAt _),
    mdifferentiableAt_iff_differentiableAt.2 (ContinuousLinearMap.differentiableAt _), ?_⟩
  simp only [xAxis, yAxis, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have hab : ((a, b) : ℝ × ℝ) = (a, 0) + (0, b) := by simp
  rw [hab]
  exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩

theorem not_isTransverse_xAxis_xAxis :
    ¬ IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) xAxis xAxis := by
  intro h
  obtain ⟨-, -, h⟩ := h 0 (mem_univ _) 0 rfl
  simp only [xAxis, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, sup_idem] at h
  obtain ⟨t, ht⟩ := Submodule.eq_top_iff'.1 h ((0 : ℝ), (1 : ℝ))
  have h2 : (t, (0 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := ht
  exact absurd (congrArg Prod.snd h2) (zero_ne_one : (0 : ℝ) ≠ 1)

theorem isTransverse_xAxis_lineOne :
    IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) xAxis lineOne := by
  intro x _ p hxp
  simp [xAxis, lineOne] at hxp

theorem isRegularValue_const_zero_one :
    IsRegularValue 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 1 := by
  intro x hx
  exact absurd hx zero_ne_one

theorem isTransverseOn_const_zero_const_one :
    IsTransverseOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (1 : ℝ))
      univ := by
  intro x _ p hxp
  exact absurd hxp zero_ne_one

theorem isTransverseOn_const_zero_id :
    IsTransverseOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) (id : ℝ → ℝ) univ := by
  intro x _ p _
  refine ⟨mdifferentiableAt_const, mdifferentiableAt_id, ?_⟩
  rw [mfderiv_id, eq_top_iff]
  intro z _
  exact Submodule.mem_sup_right ⟨z, rfl⟩

theorem not_isTransverse_const_zero_const_zero :
    ¬ IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) := by
  intro h
  obtain ⟨-, -, h⟩ := h 0 (mem_univ _) 0 rfl
  simp only [mfderiv_const, sup_idem] at h
  obtain ⟨w, hw⟩ := Submodule.eq_top_iff'.1 h (1 : ℝ)
  exact zero_ne_one (α := ℝ) hw

section General

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]

/-- Transversality unfolded: at every pair of points with the same image both maps are
differentiable and the images of the two differentials together span the tangent space of the
target. -/
theorem isTransverse_iff_forall (f : M → N) (ι : Y → N) :
    IsTransverse I J K f ι ↔ ∀ x p, f x = ι p →
      MDifferentiableAt I J f x ∧ MDifferentiableAt K J ι p ∧
        (LinearMap.range (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) :
            Submodule ℝ E') ⊔
          LinearMap.range (mfderiv K J ι p : TangentSpace K p →ₗ[ℝ] TangentSpace J (ι p)) = ⊤ :=
  ⟨fun h x p hxp => h x (mem_univ x) p hxp, fun h x _ p hxp => h x p hxp⟩

/-- Transversality is transversality on every subset of the source. -/
theorem isTransverse_iff_forall_isTransverseOn (f : M → N) (ι : Y → N) :
    IsTransverse I J K f ι ↔ ∀ A : Set M, IsTransverseOn I J K f ι A :=
  ⟨fun h _ x _ p hxp => h x (mem_univ x) p hxp, fun h => h univ⟩

/-- The relation is symmetric in the two maps. -/
theorem isTransverse_comm (f : M → N) (ι : Y → N) :
    IsTransverse I J K f ι ↔ IsTransverse K J I ι f := by
  constructor
  · intro h p _ x hpx
    obtain ⟨h1, h2, h3⟩ := h x (mem_univ x) p hpx.symm
    exact ⟨h2, h1, (sup_comm _ _).trans h3⟩
  · intro h x _ p hxp
    obtain ⟨h1, h2, h3⟩ := h p (mem_univ p) x hxp.symm
    exact ⟨h2, h1, (sup_comm _ _).trans h3⟩

/-- A map whose differential is onto at every point is transverse to every differentiable
map into its target. -/
theorem isTransverse_of_surjective_mfderiv {f : M → N} {ι : Y → N}
    (hf : ∀ x, MDifferentiableAt I J f x ∧ Function.Surjective (mfderiv I J f x))
    (hι : MDifferentiable K J ι) : IsTransverse I J K f ι := by
  intro x _ p _
  refine ⟨(hf x).1, hι p, eq_top_iff.2 fun z _ => Submodule.mem_sup_left ?_⟩
  obtain ⟨v, hv⟩ := (hf x).2 z
  exact ⟨v, hv⟩

/-- Two differentiable maps whose images do not meet are transverse. -/
theorem isTransverse_of_disjoint_range {f : M → N} {ι : Y → N}
    (h : Disjoint (range f) (range ι)) : IsTransverse I J K f ι := by
  intro x _ p hxp
  exact absurd ⟨p, hxp.symm⟩ (Set.disjoint_left.1 h ⟨x, rfl⟩)

/-- For a differentiable map `f` and a smooth embedding `ι` with image `W`, the map `f` is
transverse to `ι` exactly when at every point `x` either `f x` lies outside `W`, or `f x = ι p`
and the tangent space of the target at `f x` is the sum of the image of the differential of `f`
at `x` and the tangent space of `W`, the image of the differential of `ι` at `p`. -/
theorem isTransverse_iff_of_isSmoothEmbedding {f : M → N} {ι : Y → N}
    (hf : MDifferentiable I J f) (hι : IsSmoothEmbedding K J ∞ ι) :
    IsTransverse I J K f ι ↔ ∀ x, f x ∉ range ι ∨ ∃ p, ι p = f x ∧
      (LinearMap.range (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) :
          Submodule ℝ E') ⊔
        LinearMap.range (mfderiv K J ι p : TangentSpace K p →ₗ[ℝ] TangentSpace J (ι p)) = ⊤ := by
  constructor
  · intro h x
    by_cases hr : f x ∈ range ι
    · obtain ⟨p, hp⟩ := hr
      exact Or.inr ⟨p, hp, (h x (mem_univ x) p hp.symm).2.2⟩
    · exact Or.inl hr
  · intro h x _ p hxp
    have hιd : MDifferentiable K J ι := hι.contMDiff.mdifferentiable (by simp)
    refine ⟨hf x, hιd p, ?_⟩
    rcases h x with hn | ⟨q, hq, hs⟩
    · exact absurd ⟨p, hxp.symm⟩ hn
    · obtain rfl : q = p := hι.isEmbedding.injective (hq.trans hxp)
      exact hs

/-- Transversality on a subset is transversality at each of its points. -/
theorem isTransverseOn_iff_forall_singleton (f : M → N) (ι : Y → N) (A : Set M) :
    IsTransverseOn I J K f ι A ↔ ∀ x ∈ A, IsTransverseOn I J K f ι {x} :=
  ⟨fun h _ hx z hz p hzp => h z (mem_singleton_iff.1 hz ▸ hx) p hzp,
    fun h x hx p hxp => h x hx x (mem_singleton x) p hxp⟩

/-- Transversality on a subset passes to smaller subsets. -/
theorem isTransverseOn_mono {f : M → N} {ι : Y → N} {A B : Set M} (hAB : A ⊆ B)
    (h : IsTransverseOn I J K f ι B) : IsTransverseOn I J K f ι A :=
  fun x hx p hxp => h x (hAB hx) p hxp

/-- Every map is transverse to every map on the empty subset. -/
theorem isTransverseOn_empty (f : M → N) (ι : Y → N) : IsTransverseOn I J K f ι ∅ :=
  fun _ hx => absurd hx (notMem_empty _)

/-- Transversality on a union is transversality on both parts. -/
theorem isTransverseOn_union (f : M → N) (ι : Y → N) (A B : Set M) :
    IsTransverseOn I J K f ι (A ∪ B) ↔
      IsTransverseOn I J K f ι A ∧ IsTransverseOn I J K f ι B :=
  ⟨fun h => ⟨isTransverseOn_mono subset_union_left h, isTransverseOn_mono subset_union_right h⟩,
    fun h x hx p hxp => hx.elim (fun hA => h.1 x hA p hxp) (fun hB => h.2 x hB p hxp)⟩

/-- A map is transverse on `A` to every map whose image does not meet the image of `A`. -/
theorem isTransverseOn_of_disjoint_image {f : M → N} {ι : Y → N} {A : Set M}
    (h : Disjoint (f '' A) (range ι)) : IsTransverseOn I J K f ι A := by
  intro x hx p hxp
  exact absurd ⟨p, hxp.symm⟩ (Set.disjoint_left.1 h ⟨x, hx, rfl⟩)

/-- For a differentiable map `f` and a smooth embedding `ι` with image `W`, the map `f` is
transverse to `ι` on a subset `A` exactly when at every point `x` of `A` either `f x` lies outside
`W`, or `f x = ι p` and the tangent space of the target at `f x` is the sum of the image of the
differential of `f` at `x` and the tangent space of `W`, the image of the differential of `ι` at
`p`. -/
theorem isTransverseOn_iff_of_isSmoothEmbedding {f : M → N} {ι : Y → N}
    (hf : MDifferentiable I J f) (hι : IsSmoothEmbedding K J ∞ ι) (A : Set M) :
    IsTransverseOn I J K f ι A ↔ ∀ x ∈ A, f x ∉ range ι ∨ ∃ p, ι p = f x ∧
      (LinearMap.range (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) :
          Submodule ℝ E') ⊔
        LinearMap.range (mfderiv K J ι p : TangentSpace K p →ₗ[ℝ] TangentSpace J (ι p)) = ⊤ := by
  constructor
  · intro h x hx
    by_cases hr : f x ∈ range ι
    · obtain ⟨p, hp⟩ := hr
      exact Or.inr ⟨p, hp, (h x hx p hp.symm).2.2⟩
    · exact Or.inl hr
  · intro h x hx p hxp
    have hιd : MDifferentiable K J ι := hι.contMDiff.mdifferentiable (by simp)
    refine ⟨hf x, hιd p, ?_⟩
    rcases h x hx with hn | ⟨q, hq, hs⟩
    · exact absurd ⟨p, hxp.symm⟩ hn
    · obtain rfl : q = p := hι.isEmbedding.injective (hq.trans hxp)
      exact hs

/-- Under the hypotheses of the source, a smooth map `f` and a submanifold `W`, the image of a
smooth embedding `ι`: the map `f` is transverse to `ι` on `A` exactly when `f` meets `W`
transversally at every point `x` of `A`, that is, `f x` lies outside `W`, or `f x = ι p` and the
tangent space of the target at `f x` is the sum of the image of the differential of `f` at `x`
and the tangent space of `W` there. -/
theorem isTransverseOn_iff_of_contMDiff_of_isSmoothEmbedding {f : M → N} {ι : Y → N}
    (hf : ContMDiff I J ∞ f) (hι : IsSmoothEmbedding K J ∞ ι) (A : Set M) :
    IsTransverseOn I J K f ι A ↔ ∀ x ∈ A, f x ∉ range ι ∨ ∃ p, f x = ι p ∧
      (LinearMap.range (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) :
          Submodule ℝ E') ⊔
        LinearMap.range (mfderiv K J ι p : TangentSpace K p →ₗ[ℝ] TangentSpace J (ι p)) = ⊤ := by
  rw [isTransverseOn_iff_of_isSmoothEmbedding (hf.mdifferentiable (by simp)) hι A]
  simp only [eq_comm (a := f _)]

end General

/-- The parabola `s ↦ (s, s ^ 2)` in the plane. -/
def parabola : ℝ → ℝ × ℝ := fun s => (s, s ^ 2)

/-- The diagonal `t ↦ (t, t)` in the plane. -/
def diagonal : ℝ → ℝ × ℝ := fun t => (t, t)

theorem hasFDerivAt_parabola (s : ℝ) :
    HasFDerivAt parabola (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), 2 * s)) s := by
  have h := ((hasDerivAt_id' s).prodMk (hasDerivAt_pow 2 s)).hasFDerivAt
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  exact h

theorem hasFDerivAt_diagonal (t : ℝ) :
    HasFDerivAt diagonal (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (1 : ℝ))) t := by
  exact ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t)).hasFDerivAt

/-- The diagonal meets the parabola at `(0, 0)` and at `(1, 1)`, with the tangent directions
`(1, 1)` against `(1, 0)` and `(1, 1)` against `(1, 2)`: the two curves are transverse. -/
theorem isTransverse_diagonal_parabola :
    IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) diagonal parabola := by
  intro t _ s hts
  refine ⟨mdifferentiableAt_iff_differentiableAt.2 (hasFDerivAt_diagonal t).differentiableAt,
    mdifferentiableAt_iff_differentiableAt.2 (hasFDerivAt_parabola s).differentiableAt, ?_⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, (hasFDerivAt_diagonal t).fderiv,
    (hasFDerivAt_parabola s).fderiv, eq_top_iff]
  have h1 : t = s := congrArg Prod.fst hts
  have h2 : t = s ^ 2 := congrArg Prod.snd hts
  have hs : 2 * s - 1 ≠ 0 := by
    intro h0
    have : s = 1 / 2 := by linarith
    subst this
    subst h1
    norm_num at h2
  rintro ⟨a, b⟩ -
  have hab : ((a, b) : ℝ × ℝ) =
      ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (1 : ℝ))
          ((2 * s * a - b) / (2 * s - 1)) +
        ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), 2 * s)
          ((b - a) / (2 * s - 1)) := by
    ext
    · simp
      field_simp
      ring
    · simp
      field_simp
      ring
  rw [hab]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The `x`-axis is tangent to the parabola at the origin: both tangent lines there are spanned
by `(1, 0)`, so the two curves are not transverse. -/
theorem not_isTransverse_xAxis_parabola :
    ¬ IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) xAxis parabola := by
  intro h
  obtain ⟨-, -, h⟩ := h 0 (mem_univ _) 0 (by simp [xAxis, parabola])
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, (hasFDerivAt_parabola 0).fderiv] at h
  simp only [xAxis, ContinuousLinearMap.fderiv] at h
  obtain ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, huv⟩ :=
    Submodule.mem_sup.1 (Submodule.eq_top_iff'.1 h ((0 : ℝ), (1 : ℝ)))
  have key : ∀ a b : ℝ, ((a, (0 : ℝ)) + b • ((1 : ℝ), (2 * 0 : ℝ)) : ℝ × ℝ) ≠ (0, 1) := by
    intro a b hab
    have h2 := congrArg Prod.snd hab
    simp at h2
  exact key a b huv

/-- The first projection of the plane onto the line has an onto differential at every point, so
it is transverse to every differentiable map into the line. -/
theorem isTransverse_fst_of_mdifferentiable {ι : ℝ → ℝ} (hι : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ι) :
    IsTransverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) ι := by
  refine isTransverse_of_surjective_mfderiv (fun x => ⟨?_, ?_⟩) hι
  · exact mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst
  · rw [mfderiv_eq_fderiv]
    intro z
    refine ⟨(z, 0), ?_⟩
    have : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hasFDerivAt_fst).fderiv
    rw [this]
    rfl

/-- The `x`-axis meets the parabola at the origin alone, and is tangent to it there: it is
transverse to the parabola on a subset `A` of the line exactly when `A` does not contain `0`. -/
theorem isTransverseOn_xAxis_parabola_iff (A : Set ℝ) :
    IsTransverseOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) xAxis parabola A ↔ (0 : ℝ) ∉ A := by
  constructor
  · intro h h0
    refine not_isTransverse_xAxis_parabola fun x _ p hxp => ?_
    have h1 : x = p := by simpa [xAxis, parabola] using congrArg Prod.fst hxp
    have h2 : (0 : ℝ) = p ^ 2 := by simpa [xAxis, parabola] using congrArg Prod.snd hxp
    have hp : p = 0 := by simpa using h2.symm
    subst hp
    subst h1
    exact h 0 h0 0 hxp
  · intro h0 x hx p hxp
    have h1 : x = p := by simpa [xAxis, parabola] using congrArg Prod.fst hxp
    have h2 : (0 : ℝ) = p ^ 2 := by simpa [xAxis, parabola] using congrArg Prod.snd hxp
    have hp : p = 0 := by simpa using h2.symm
    subst hp
    subst h1
    exact absurd hx h0

/-- Away from the origin the `x`-axis is transverse to the parabola, although it is not
transverse to it on the whole line. -/
theorem isTransverseOn_xAxis_parabola_compl_zero :
    IsTransverseOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) xAxis parabola {0}ᶜ :=
  (isTransverseOn_xAxis_parabola_iff _).2 fun h => h rfl

/-- The `x`-axis is transverse to itself on no nonempty subset of the line: at each point the
two tangent lines coincide. -/
theorem isTransverseOn_xAxis_xAxis_iff (A : Set ℝ) :
    IsTransverseOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) xAxis xAxis A ↔ A = ∅ := by
  constructor
  · intro h
    by_contra hA
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hA
    obtain ⟨-, -, h⟩ := h x hx x rfl
    simp only [xAxis, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, sup_idem] at h
    obtain ⟨t, ht⟩ := Submodule.eq_top_iff'.1 h ((0 : ℝ), (1 : ℝ))
    have h2 : (t, (0 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := ht
    exact absurd (congrArg Prod.snd h2) (zero_ne_one : (0 : ℝ) ≠ 1)
  · rintro rfl
    exact isTransverseOn_empty _ _

section Relative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The relative notion: a regular value of `f` is a regular value of `f` throughout the whole
source, and conversely. -/
theorem isRegularValue_iff_isRegularValueOn_univ (f : M → N) (y : N) :
    IsRegularValue I J f y ↔ IsRegularValueOn I J f y univ :=
  ⟨fun h x _ hx => h x hx, fun h x hx => h x (mem_univ x) hx⟩

/-- A regular value of `f` is a regular value throughout every subset of the source, and it is
enough to test a subset and its complement. -/
theorem isRegularValue_iff_isRegularValueOn_and_compl (f : M → N) (y : N) (X : Set M) :
    IsRegularValue I J f y ↔ IsRegularValueOn I J f y X ∧ IsRegularValueOn I J f y Xᶜ :=
  ⟨fun h => ⟨fun x _ hx => h x hx, fun x _ hx => h x hx⟩,
    fun h x hx => (em (x ∈ X)).elim (fun hX => h.1 x hX hx) fun hX => h.2 x hX hx⟩

/-- Value. `0` is not a regular value of `x² + y²`, and it is a regular value of it throughout
every subset of the plane that misses the origin: there the fibre over `0` is empty. -/
theorem isRegularValueOn_sumSq_zero_of_notMem {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : (0 : EuclideanSpace ℝ (Fin 2)) ∉ X) :
    ¬ IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) sumSq 0 ∧
      IsRegularValueOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) sumSq 0 X := by
  refine ⟨not_isRegularValue_sumSq_zero, fun v hv h0 => ?_⟩
  have : v = 0 := by
    rw [sumSq_eq] at h0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact (hX (this ▸ hv)).elim

end Relative

end Manifold.TransversalitySanity

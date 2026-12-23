import Canon.AlgebraicTopology.TQFT.Extended.BoundaryCondition
import Canon.Lemmas.Manifold.HalfSpaceCollar
import Canon.Lemmas.Manifold.EmbeddedHalfSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Tests for smooth collars and manifolds with collared boundary

The half-spaces, standing alone or embedded in `V × ℝⁿ`, have straight collars of every positive
speed.  On the half-line neither `t ↦ t²` nor `t ↦ √t` is a smooth collar, though both are
topological ones, and the former is no collar of the embedded half-line either, whatever smooth
structure making the inclusion a smooth embedding is used.
-/

noncomputable section

open Set Topology Manifold
open scoped ContDiff

universe u

namespace BoundaryConditionSanity

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A collar is an open embedding. -/
theorem isOpenEmbedding (c : Manifold.BoundaryCollar I M) : IsOpenEmbedding c.toFun := by
  obtain ⟨f, hf, hf'⟩ := c.exists_smooth_toFun
  obtain ⟨hU, g, hg, hg'⟩ := c.exists_smooth_inverse
  have hc : Continuous c.toFun := (hf.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
      continuous_snd)) fun p => ⟨p.1.2, p.2.2⟩).congr hf'
  have h : IsEmbedding (rangeFactorization c.toFun) :=
    .of_comp (g := (range c.toFun).domRestrict g) (hc.subtype_mk _)
      (continuousOn_iff_continuous_domRestrict.1 hg.continuousOn) (by
        convert IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal using 1
        funext p
        exact hg' p)
  exact ⟨IsEmbedding.subtypeVal.comp h, hU⟩

theorem collar_ext {c c' : Manifold.BoundaryCollar I M} (h : c.toFun = c'.toFun) : c = c' := by
  cases c
  cases c'
  cases h
  rfl

/-- A collar covers a neighbourhood of the boundary. -/
theorem range_mem_nhdsSet (c : Manifold.BoundaryCollar I M) : range c.toFun ∈ 𝓝ˢ (I.boundary M) :=
  c.exists_smooth_inverse.1.mem_nhdsSet.2 fun x hx =>
    ⟨(⟨x, hx⟩, ⟨0, left_mem_Ico.2 zero_lt_one⟩), c.apply_zero ⟨x, hx⟩⟩

theorem mem_boundary_iff (c : Manifold.BoundaryCollar I M) (p : I.boundary M × Ico (0 : ℝ) 1) :
    c.toFun p ∈ I.boundary M ↔ (p.2 : ℝ) = 0 := by
  constructor
  · intro h
    rw [← (isOpenEmbedding c).injective (c.apply_zero ⟨c.toFun p, h⟩)]
  · intro h
    obtain ⟨x, t⟩ := p
    obtain rfl : t = ⟨0, left_mem_Ico.2 zero_lt_one⟩ := Subtype.ext h
    rw [c.apply_zero]
    exact x.2

theorem nonempty_unique_of_boundaryless [BoundarylessManifold I M] :
    Nonempty (Unique (Manifold.BoundaryCollar I M)) := by
  have h : IsEmpty (I.boundary M) := ⟨fun x =>
    eq_empty_iff_forall_notMem.1 ModelWithCorners.Boundaryless.boundary_eq_empty _ x.2⟩
  refine ⟨⟨⟨fun p => isEmptyElim p.1, isEmptyElim,
    ⟨Prod.fst, contMDiffOn_fst, fun p => isEmptyElim p.1⟩,
    ⟨(IsOpenEmbedding.of_isEmpty _).isOpen_range,
      fun x => (x, 0), contMDiffOn_id.prodMk contMDiffOn_const, fun p => isEmptyElim p.1⟩⟩,
    fun c => collar_ext (funext fun p => isEmptyElim p.1)⟩⟩

/-- A collar pulled back along a diffeomorphism which respects the boundaries. -/
def pullback {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    (e : M ≃ₜ M') (he : ContMDiff I I ∞ e) (he' : ContMDiff I I ∞ e.symm)
    (hb : ∀ x, x ∈ I.boundary M ↔ e x ∈ I.boundary M') (c : Manifold.BoundaryCollar I M') :
    Manifold.BoundaryCollar I M where
  toFun q := e.symm (c.toFun (⟨e q.1, (hb _).1 q.1.2⟩, q.2))
  apply_zero x := by rw [c.apply_zero]; exact e.symm_apply_apply _
  exists_smooth_toFun := by
    obtain ⟨f, hf, hf'⟩ := c.exists_smooth_toFun
    exact ⟨fun q => e.symm (f (e q.1, q.2)), he'.comp_contMDiffOn (hf.comp
      ((he.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun q hq => ⟨(hb _).1 hq.1, hq.2⟩),
      fun p => congrArg e.symm (hf' (⟨e p.1, (hb _).1 p.1.2⟩, p.2))⟩
  exists_smooth_inverse := by
    obtain ⟨-, g, hg, hg'⟩ := c.exists_smooth_inverse
    refine ⟨(e.symm.isOpenEmbedding.comp ((isOpenEmbedding c).comp
      ((e.subtype hb).isOpenEmbedding.prodMap IsOpenEmbedding.id))).isOpen_range,
      fun y => (e.symm (g (e y)).1, (g (e y)).2), ?_, fun p => ?_⟩
    · have h := hg.comp he.contMDiffOn (s := range fun q : I.boundary M × Ico (0 : ℝ) 1 =>
          e.symm (c.toFun (⟨e q.1, (hb _).1 q.1.2⟩, q.2))) (by
        rintro _ ⟨q, rfl⟩
        exact ⟨_, (e.apply_symm_apply _).symm⟩)
      exact (he'.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn h)).prodMk
        (contMDiff_snd.comp_contMDiffOn h)
    · simp only [e.apply_symm_apply, hg', e.symm_apply_apply]

end General

section HalfSpace

open Manifold.HalfSpaceCollar

variable (n : ℕ) [NeZero n]

/-- A map into the half-space is smooth when its vector of coordinates is. -/
theorem contMDiffOn_halfSpace {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → EuclideanHalfSpace n} {s : Set X}
    (h : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun x => (f x).val) s) :
    ContMDiffOn J (𝓡∂ n) ∞ f s :=
  ((𝓡∂ n).contMDiffOn_symm.comp h fun x _ => mem_range_self (f x)).congr
    fun x _ => ((𝓡∂ n).left_inv (f x)).symm

/-- The straight collar `(x, t) ↦ x + a t e₀` of the half-space, for `a > 0`. -/
def halfSpaceCollar (a : ℝ) (ha : 0 < a) :
    Manifold.BoundaryCollar (𝓡∂ n) (EuclideanHalfSpace n) where
  toFun := push 0 zero_coord a ha.le
  apply_zero := push_zero a ha.le
  exists_smooth_toFun := by
    refine ⟨fun q => (𝓡∂ n).symm (q.1.val + (a * q.2) • EuclideanSpace.single 0 1), ?_,
      fun p => ?_⟩
    · refine (𝓡∂ n).contMDiffOn_symm.comp
        ((((𝓡∂ n).contMDiff).comp contMDiff_fst).add
          (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd).smul
            contMDiff_const)).contMDiffOn fun q hq => ?_
      rw [range_modelWithCornersEuclideanHalfSpace]
      have h0 := (mem_boundary_euclideanHalfSpace_iff q.1).1 hq.1
      simp [h0, mul_nonneg ha.le hq.2.1]
    · rw [← (𝓡∂ n).left_inv (push 0 zero_coord a ha.le p)]
      exact congrArg _ (by rw [modelWithCornersEuclideanHalfSpace_toFun, push_val, add_zero])
  exists_smooth_inverse := by
    refine ⟨(isOpenEmbedding_push 0 zero_coord a ha.le ha).isOpen_range,
      fun y => ((𝓡∂ n).symm (y.val - y.val 0 • EuclideanSpace.single 0 1), y.val 0 / a),
      ?_, fun p => ?_⟩
    · have h0 : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ fun y : EuclideanHalfSpace n => y.val 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contMDiff.comp (𝓡∂ n).contMDiff
      refine ContMDiffOn.prodMk ?_
        ((contDiff_id.div_const a).contMDiff.comp h0).contMDiffOn
      refine (𝓡∂ n).contMDiffOn_symm.comp
        ((𝓡∂ n).contMDiff.sub (h0.smul contMDiff_const)).contMDiffOn fun y _ => ?_
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp
    · refine Prod.ext ?_ ?_
      · have h := congrArg Prod.fst (retract_push 0 zero_coord a ha.le ha p)
        simp only [retract, sub_zero] at h
        change (𝓡∂ n).symm ((push 0 zero_coord a ha.le p).val -
          (push 0 zero_coord a ha.le p).val 0 • EuclideanSpace.single 0 1) = p.1.1
        rw [h]
        exact (𝓡∂ n).left_inv p.1.1
      · have h := congrArg Prod.snd (retract_push 0 zero_coord a ha.le ha p)
        exact h

theorem halfSpaceCollar_coord (a : ℝ) (ha : 0 < a)
    (p : (𝓡∂ n).boundary (EuclideanHalfSpace n) × Ico (0 : ℝ) 1) :
    ((halfSpaceCollar n a ha).toFun p).val 0 = a * p.2 :=
  push_coord 0 zero_coord a ha.le p

theorem range_halfSpaceCollar (a : ℝ) (ha : 0 < a) :
    range (halfSpaceCollar n a ha).toFun = {y | y.val 0 < a} :=
  range_push 0 zero_coord a ha.le ha

theorem halfSpaceCollar_injective {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : halfSpaceCollar n a ha = halfSpaceCollar n b hb) : a = b := by
  have h1 := halfSpaceCollar_coord n a ha
    (⟨0, zero_mem_boundary⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
  rw [h, halfSpaceCollar_coord] at h1
  exact (mul_right_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1).symm

theorem exists_collar_halfLine :
    ∃ c : Manifold.BoundaryCollar (𝓡∂ 1) (EuclideanHalfSpace 1), ∀ p, (c.toFun p).val 0 = p.2 :=
  ⟨halfSpaceCollar 1 1 one_pos, fun p => by rw [halfSpaceCollar_coord, one_mul]⟩

theorem not_exists_collar_proj :
    ¬ ∃ c : Manifold.BoundaryCollar (𝓡∂ n) (EuclideanHalfSpace n), ∀ p, c.toFun p = p.1 := by
  rintro ⟨c, hc⟩
  have h1 := (mem_boundary_iff c (⟨0, zero_mem_boundary⟩, ⟨1 / 2, by norm_num, by norm_num⟩)).1
    (by rw [hc]; exact zero_mem_boundary)
  norm_num at h1

theorem not_exists_collar_translate :
    ¬ ∃ c : Manifold.BoundaryCollar (𝓡∂ 2) (EuclideanHalfSpace 2), ∀ p,
      (c.toFun p).val = p.1.1.val + EuclideanSpace.single 1 1 +
        (p.2 : ℝ) • EuclideanSpace.single 0 1 := by
  rintro ⟨c, hc⟩
  have h1 := hc (⟨0, zero_mem_boundary⟩, ⟨0, left_mem_Ico.2 zero_lt_one⟩)
  rw [c.apply_zero] at h1
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h1

/-- A function on `[0, 1)` which inverts squaring is not smooth at `0`. -/
theorem not_contDiffOn_sqrt {k : ℝ → ℝ} (hk : ∀ t ∈ Ico (0 : ℝ) 1, k (t ^ 2) = t) :
    ¬ ContDiffOn ℝ ∞ k (Ico 0 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 zero_lt_one
  have hm : MapsTo (fun t : ℝ => t ^ 2) (Ico 0 1) (Ico 0 1) := fun t ht =>
    ⟨sq_nonneg t, pow_lt_one₀ ht.1 ht.2 two_ne_zero⟩
  have h1 : HasDerivWithinAt (fun t : ℝ => k (t ^ 2)) 0 (Ico 0 1) 0 :=
    (((h 0 h0).differentiableWithinAt (by simp)).hasDerivWithinAt.comp_of_eq 0
      (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt hm (zero_pow two_ne_zero).symm).congr_deriv
        (by simp)
  exact zero_ne_one ((uniqueDiffOn_Ico (0 : ℝ) 1 0 h0).eq_deriv _
    (h1.congr (fun t ht => (hk t ht).symm) (hk 0 h0).symm) (hasDerivWithinAt_id 0 _))

/-- The point `s` of the half-line depends smoothly on `s ≥ 0`. -/
theorem contMDiffOn_symm_smul :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ (fun s : ℝ => (𝓡∂ 1).symm (s • EuclideanSpace.single 0 1))
      (Ico 0 1) :=
  (𝓡∂ 1).contMDiffOn_symm.comp (contMDiff_id.smul contMDiff_const).contMDiffOn fun s hs => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [hs.1]

theorem symm_smul_coord {s : ℝ} (hs : 0 ≤ s) :
    ((𝓡∂ 1).symm (s • EuclideanSpace.single 0 1)).val 0 = s := by
  simp [modelWithCornersEuclideanHalfSpace_symm_apply, hs]

/-- The reparametrisation `t ↦ t²` of the straight collar is no smooth collar: its inverse is
not smooth. -/
theorem not_exists_collar_halfLine_sq :
    ¬ ∃ c : Manifold.BoundaryCollar (𝓡∂ 1) (EuclideanHalfSpace 1),
      ∀ p, (c.toFun p).val 0 = (p.2 : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  obtain ⟨-, g, hg, hg'⟩ := c.exists_smooth_inverse
  let x₀ : (𝓡∂ 1).boundary (EuclideanHalfSpace 1) := ⟨0, zero_mem_boundary⟩
  have hpt : ∀ t : Ico (0 : ℝ) 1,
      (𝓡∂ 1).symm ((t : ℝ) ^ 2 • EuclideanSpace.single 0 1) = c.toFun (x₀, t) :=
    fun t => halfLine_ext (by rw [symm_smul_coord (sq_nonneg _), hc])
  refine not_contDiffOn_sqrt
    (k := fun s => (g ((𝓡∂ 1).symm (s • EuclideanSpace.single 0 1))).2)
    (fun t ht => by rw [hpt ⟨t, ht⟩, hg']) (contMDiffOn_iff_contDiffOn.1
      (contMDiff_snd.comp_contMDiffOn (hg.comp contMDiffOn_symm_smul fun s hs => ?_)))
  refine ⟨(x₀, ⟨√s, Real.sqrt_nonneg s, (Real.sqrt_lt' one_pos).2 (by simpa using hs.2)⟩), ?_⟩
  rw [← hpt]
  simp [Real.sq_sqrt hs.1]

/-- The reparametrisation `t ↦ √t` of the straight collar is no smooth collar: the map itself is
not smooth. -/
theorem not_exists_collar_halfLine_sqrt :
    ¬ ∃ c : Manifold.BoundaryCollar (𝓡∂ 1) (EuclideanHalfSpace 1),
      ∀ p, (c.toFun p).val 0 = √(p.2 : ℝ) := by
  rintro ⟨c, hc⟩
  obtain ⟨f, hf, hf'⟩ := c.exists_smooth_toFun
  refine not_contDiffOn_sqrt (k := fun s => (f (0, s)).val 0) (fun t ht => ?_)
    (contMDiffOn_iff_contDiffOn.1 (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp
      (𝓡∂ 1).contMDiff).comp_contMDiffOn (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        fun s hs => ⟨zero_mem_boundary, hs⟩)))
  rw [hf' (⟨0, zero_mem_boundary⟩,
    ⟨t ^ 2, sq_nonneg t, pow_lt_one₀ ht.1 ht.2 two_ne_zero⟩), hc, Real.sqrt_sq ht.1]

end HalfSpace

section Point

open Manifold.EmbeddedHalfSpace

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Submodule ℝ W} {n : ℕ}
  [NeZero n]

/-- For every smooth structure making the inclusion of the half-space a smooth embedding, its
coordinates are smooth in both directions. -/
theorem contMDiff_coord [ChartedSpace (EuclideanHalfSpace n) (carrier V n)]
    [IsManifold (𝓡∂ n) ∞ (carrier V n)]
    (h : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, V × (Fin n → ℝ)) ∞ (Subtype.val : carrier V n → _)) :
    ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (coord V n) ∧ ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (coord V n).symm := by
  refine ⟨contMDiffOn_univ.1 (contMDiffOn_halfSpace n
    (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ V (Fin n → ℝ))).contMDiff.comp
        h.isImmersion.contMDiff).contMDiffOn), ?_⟩
  exact (ContMDiff.iff_comp_isImmersion h.isImmersion).2 ⟨(coord V n).symm.continuous,
    ((ContinuousLinearMap.inr ℝ V (Fin n → ℝ)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contMDiff.comp (𝓡∂ n).contMDiff⟩

/-- The straight collar of speed `a` of the half-space `{0} × ℝⁿ₊` of `V × ℝⁿ`. -/
def halfSpacePoint (V : Submodule ℝ W) (n : ℕ) [NeZero n] (a : ℝ) (ha : 0 < a) :
    Bordism.CollaredBoundaryPoint n W V where
  carrier := carrier V n
  boundary := edge V n
  collar := push 0 rfl a ha.le
  isClosed_carrier := isClosed_carrier V n
  exists_smooth_collar := by
    let _ := chartedSpace V n
    have := isManifold V n
    have h := contMDiff_coord (isSmoothEmbedding_val V n)
    have hb : ∀ x, x ∈ (𝓡∂ n).boundary (carrier V n) ↔
        coord V n x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) := fun x =>
      (EmbeddedHalfSpace.mem_boundary_iff V n x).trans
        (mem_boundary_euclideanHalfSpace_iff (coord V n x)).symm
    refine ⟨_, ‹_›, isSmoothEmbedding_val V n, image_boundary V n,
      pullback (coord V n) h.1 h.2 hb (halfSpaceCollar n a ha), fun x t hx => ?_⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    ext i
    simp [pullback, halfSpaceCollar, coord, HalfSpaceCollar.push, EmbeddedHalfSpace.push]

theorem halfSpacePoint_collar_coord (a : ℝ) (ha : 0 < a)
    (q : (halfSpacePoint V n a ha).boundary × Ico (0 : ℝ) 1) :
    ((halfSpacePoint V n a ha).collar q).1.2 0 = a * q.2 :=
  push_coord 0 rfl a ha.le q

theorem exists_point_halfLine (V : Submodule ℝ W) :
    ∃ p : Bordism.CollaredBoundaryPoint 1 W V, p.carrier = {q | q.1 = 0 ∧ 0 ≤ q.2 0} ∧
      p.boundary = {0} ∧ ∀ q, (p.collar q).1.2 0 = q.2 :=
  ⟨halfSpacePoint V 1 1 one_pos, rfl, edge_one V, fun q => by
    rw [halfSpacePoint_collar_coord, one_mul]⟩

theorem boundary_subset_carrier (p : Bordism.CollaredBoundaryPoint n W V) :
    p.boundary ⊆ p.carrier := by
  obtain ⟨_, _, -, hb, -⟩ := p.exists_smooth_collar
  rw [← hb]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- The collar of a point starts at the inclusion of the boundary. -/
theorem collar_zero (p : Bordism.CollaredBoundaryPoint n W V) (x : p.boundary) :
    (p.collar (x, ⟨0, left_mem_Ico.2 zero_lt_one⟩) : V × (Fin n → ℝ)) = x := by
  obtain ⟨_, _, -, hb, c, hc⟩ := p.exists_smooth_collar
  obtain ⟨y, hy, hyx⟩ := hb.symm.subset x.2
  obtain ⟨x, hx⟩ := x
  obtain rfl : (y : V × (Fin n → ℝ)) = x := hyx
  rw [← hc ⟨y, hy⟩, c.apply_zero]

/-- The collar of a point is an open embedding. -/
theorem isOpenEmbedding_collar (p : Bordism.CollaredBoundaryPoint n W V) :
    IsOpenEmbedding p.collar := by
  obtain ⟨_, _, -, hb, c, hc⟩ := p.exists_smooth_collar
  let e : (𝓡∂ n).boundary p.carrier ≃ₜ p.boundary :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hb)
  convert (BoundaryConditionSanity.isOpenEmbedding c).comp 
    (e.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id) using 1
  funext q
  have hq : e.symm q.1 |>.1.1 = q.1.1 := congrArg Subtype.val (e.apply_symm_apply q.1)
  refine ((hc (e.symm q.1) q.2 (hq ▸ q.1.2)).trans (congrArg p.collar ?_)).symm
  exact Prod.ext (Subtype.ext hq) rfl

theorem collar_mem_boundary_iff (p : Bordism.CollaredBoundaryPoint n W V)
    (q : p.boundary × Ico (0 : ℝ) 1) :
    (p.collar q : V × (Fin n → ℝ)) ∈ p.boundary ↔ (q.2 : ℝ) = 0 := by
  constructor
  · intro h
    have e : p.collar (⟨p.collar q, h⟩, ⟨0, left_mem_Ico.2 zero_lt_one⟩) = p.collar q :=
      Subtype.ext (collar_zero p ⟨p.collar q, h⟩)
    rw [← (isOpenEmbedding_collar p).injective e]
  · intro h
    obtain ⟨x, t⟩ := q
    obtain rfl : t = ⟨0, left_mem_Ico.2 zero_lt_one⟩ := Subtype.ext h
    rw [collar_zero]
    exact x.2

theorem not_exists_point_interior (V : Submodule ℝ W) (n : ℕ) [NeZero n] :
    ¬ ∃ p : Bordism.CollaredBoundaryPoint n W V, p.carrier = {q | q.1 = 0 ∧ 0 < q.2 0} := by
  rintro ⟨p, hp⟩
  exact not_isClosed_interior V n (hp ▸ p.isClosed_carrier)

theorem not_exists_point_translate (V : Submodule ℝ W) :
    ¬ ∃ p : Bordism.CollaredBoundaryPoint 2 W V, p.boundary = {q | q.1 = 0 ∧ q.2 0 = 0} ∧
      ∀ q, (p.collar q).1.2 = q.1.1.2 + Pi.single 1 1 + (q.2 : ℝ) • Pi.single 0 1 := by
  rintro ⟨p, hb, hp⟩
  have h1 := hp (⟨0, hb ▸ zero_mem_edge V 2⟩, ⟨0, left_mem_Ico.2 zero_lt_one⟩)
  rw [collar_zero] at h1
  simpa using congrFun h1 1

theorem not_exists_point_singleton (V : Submodule ℝ W) (n : ℕ) [NeZero n]
    (x : V × (Fin n → ℝ)) :
    ¬ ∃ p : Bordism.CollaredBoundaryPoint n W V, p.carrier = {x} := by
  rintro ⟨p, hp⟩
  obtain ⟨cs, -, -⟩ := p.exists_smooth_collar
  have : Subsingleton p.carrier := by
    rw [hp]
    infer_instance
  let a : p.carrier := ⟨x, hp ▸ rfl⟩
  refine Manifold.HalfSpaceCollar.not_isOpenEmbedding_of_compactSpace
    (X := Unit) (fun _ => (@chartAt (EuclideanHalfSpace n) _ p.carrier _ cs a) a) ?_
  refine ⟨.of_subsingleton _, ?_⟩
  convert (@chartAt (EuclideanHalfSpace n) _ p.carrier _ cs a).open_target
  ext y
  constructor
  · rintro ⟨_, rfl⟩
    exact OpenPartialHomeomorph.map_source _ (mem_chart_source _ a)
  · intro hy
    refine ⟨(), ?_⟩
    rw [← OpenPartialHomeomorph.right_inv _ hy]
    exact congrArg _ (Subsingleton.elim _ _)

/-- The reparametrisation `t ↦ t²` is no collar of the embedded half-line. -/
theorem not_exists_point_halfLine_sq (V : Submodule ℝ W) :
    ¬ ∃ p : Bordism.CollaredBoundaryPoint 1 W V, p.carrier = {q | q.1 = 0 ∧ 0 ≤ q.2 0} ∧
      p.boundary = {0} ∧ ∀ q, (p.collar q).1.2 0 = (q.2 : ℝ) ^ 2 := by
  rintro ⟨p, hC, hB, hq⟩
  obtain ⟨C, B, col, hcl, hp⟩ := p
  dsimp only at hC hB hq
  obtain rfl : C = carrier V 1 := hC
  obtain rfl : B = edge V 1 := hB.trans (edge_one V).symm
  obtain ⟨_, _, he, hb, c, hc⟩ := hp
  have hbd : ∀ x : carrier V 1, x ∈ (𝓡∂ 1).boundary (carrier V 1) ↔ x.1.2 0 = 0 := fun x => by
    rw [← Subtype.val_injective.mem_set_image, hb]
    exact ⟨fun h => h.2, fun h => ⟨x.2.1, h⟩⟩
  have hbd' : ∀ y : EuclideanHalfSpace 1, y ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔
      (coord V 1).symm y ∈ (𝓡∂ 1).boundary (carrier V 1) := fun y =>
    (mem_boundary_euclideanHalfSpace_iff y).trans (hbd ((coord V 1).symm y)).symm
  obtain ⟨h1, h2⟩ := contMDiff_coord he
  refine not_exists_collar_halfLine_sq ⟨pullback (coord V 1).symm h2 h1 hbd' c, fun p => ?_⟩
  let x : (𝓡∂ 1).boundary (carrier V 1) := ⟨(coord V 1).symm p.1, (hbd' _).1 p.1.2⟩
  change (c.toFun (x, p.2)).1.2 0 = _
  rw [hc x p.2 ⟨x.1.2.1, (hbd x.1).1 x.2⟩, hq]

end Point

end BoundaryConditionSanity

end

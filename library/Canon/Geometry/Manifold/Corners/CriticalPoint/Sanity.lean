import Canon.Geometry.Manifold.Corners.CriticalPoint
import Canon.Lemmas.Manifold.CornerWall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set Manifold
open scoped ContDiff

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace CriticalPointSanity

/-- A map agreeing with the identity on `S` is smooth on `S` (extended by the identity). -/
theorem smoothOnSubset_of_eq_self {m : ℕ} {S : Set (EuclideanQuadrant m)}
    {f : EuclideanQuadrant m → EuclideanQuadrant m} (h : ∀ y ∈ S, f y = y) :
    EuclideanQuadrant.SmoothOnSubset S f :=
  ⟨univ, id, isOpen_univ, subset_univ _, contDiffOn_id, fun y hy => by rw [h y hy]; rfl⟩

/-- The atlas of `ℝ^k_+` consisting of the identity chart. -/
def reflAtlas (k : ℕ) : CornerAtlas (EuclideanQuadrant k) k where
  charts := {OpenPartialHomeomorph.refl _}
  compatible φ hφ ψ hψ := by
    rw [mem_singleton_iff] at hφ hψ
    subst hφ hψ
    exact ⟨smoothOnSubset_of_eq_self fun y _ => by simp,
      smoothOnSubset_of_eq_self fun y _ => by simp⟩
  exists_mem_source x := ⟨_, rfl, mem_univ x⟩

/-- The atlas of `ℝ^k_+` consisting of the identity charts of all its open subsets. -/
def openAtlas (k : ℕ) : CornerAtlas (EuclideanQuadrant k) k where
  charts := {φ | ∃ (U : Set (EuclideanQuadrant k)) (hU : IsOpen U),
    φ = OpenPartialHomeomorph.ofSet U hU}
  compatible := by
    rintro φ ⟨U, hU, rfl⟩ ψ ⟨V, hV, rfl⟩
    exact ⟨smoothOnSubset_of_eq_self fun y _ => by simp,
      smoothOnSubset_of_eq_self fun y _ => by simp⟩
  exists_mem_source x := ⟨_, ⟨univ, isOpen_univ, rfl⟩, mem_univ x⟩

/-- `ℝ^k_+` with its identity chart is a `k`-dimensional manifold with corners. -/
theorem exists_manifoldWithCorners_quadrant (k : ℕ) :
    ∃ M : ManifoldWithCorners.{0} k, M.carrier = EuclideanQuadrant k :=
  ⟨{ carrier := EuclideanQuadrant k
     t2Space := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
     secondCountableTopology :=
       inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
     smoothStructure := (reflAtlas k).smoothStructure }, rfl⟩

/-- Two distinct atlases of `ℝ^k_+` (the identity chart; all open restrictions of it) whose
union is an atlas define the same smooth structure with corners. -/
theorem smoothStructure_reflAtlas_eq_openAtlas (k : ℕ) :
    (reflAtlas k).smoothStructure = (openAtlas k).smoothStructure := by
  refine Quot.sound fun φ hφ ψ hψ => ?_
  change φ = OpenPartialHomeomorph.refl _ at hφ
  obtain ⟨V, hV, rfl⟩ := hψ
  subst hφ
  exact ⟨smoothOnSubset_of_eq_self fun y _ => by simp,
    smoothOnSubset_of_eq_self fun y _ => by simp⟩

/-- The identity of `X` is smooth for any corner atlas `A` of `X` on both sides: this is the
compatibility of the charts of `A`. -/
theorem isSmoothMap_id {X : Type*} [TopologicalSpace X] {m : ℕ} (A : CornerAtlas X m) :
    A.IsSmoothMap A id := by
  refine ⟨continuous_id, fun φ hφ ψ hψ => ?_⟩
  obtain ⟨W, g, hW, hS, hg, hfg⟩ := (A.compatible φ hφ ψ hψ).1
  exact ⟨W, g, hW, hS, hg, hfg⟩

/-- The vector `t e₁` of `ℝ^1`, a point of `ℝ^1_+` for `t ≥ 0`. -/
def quadrantPt (t : ℝ) (ht : 0 ≤ t) : EuclideanQuadrant 1 :=
  ⟨t • EuclideanSpace.single 0 1, fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa using ht⟩

theorem quadrantPt_apply (t : ℝ) (ht : 0 ≤ t) : (quadrantPt t ht).1 0 = t := by
  simp [quadrantPt]

theorem eq_quadrantPt (x : EuclideanQuadrant 1) : x = quadrantPt (x.1 0) (x.2 0) := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [quadrantPt_apply]

theorem continuous_quadrantPt {f : EuclideanQuadrant 1 → ℝ} (hf : Continuous f)
    (h : ∀ x, 0 ≤ f x) : Continuous fun x => quadrantPt (f x) (h x) :=
  Continuous.subtype_mk (hf.smul continuous_const) _

/-- No map `ℝ^1 → ℝ^1` that is `C^∞` on an open neighbourhood of `0` restricts to `√` on
`ℝ^1_+`: the square `h²` of its first coordinate along `t ↦ t e₁` would have derivative
`2 h(0) h'(0) = 0` at `0` and equal `t` on `[0, ∞)`, whose right derivative is `1`. -/
theorem not_smooth_extension_sqrt {W : Set (EuclideanSpace ℝ (Fin 1))}
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hW : IsOpen W) (h0 : 0 ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (hsq : ∀ y : EuclideanQuadrant 1, g y.1 0 = √(y.1 0)) : False := by
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hgd : DifferentiableAt ℝ g 0 :=
    (hg.differentiableOn (by simp)).differentiableAt (hW.mem_nhds h0)
  have hline : HasFDerivAt (fun t : ℝ => t • e₁) (ContinuousLinearMap.toSpanSingleton ℝ e₁) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ e₁).hasFDerivAt
  have hcomp : DifferentiableAt ℝ (fun t : ℝ => g (t • e₁) 0) 0 := by
    have h1 : DifferentiableAt ℝ g ((0 : ℝ) • e₁) := by simpa using hgd
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp _
      (h1.comp (0 : ℝ) hline.differentiableAt))
  set h : ℝ → ℝ := fun t => g (t • e₁) 0
  have hval : ∀ t, 0 ≤ t → h t = √t := fun t ht => by
    have := hsq (quadrantPt t ht)
    rwa [quadrantPt_apply] at this
  have hsq' : HasDerivAt (fun t => h t ^ 2) ((2 : ℕ) * h 0 ^ (2 - 1) * deriv h 0) 0 :=
    hcomp.hasDerivAt.pow 2
  rw [hval 0 le_rfl, Real.sqrt_zero] at hsq'
  have hid : HasDerivWithinAt (fun t : ℝ => t) 0 (Ici 0) 0 := by
    refine (hsq'.hasDerivWithinAt (s := Ici 0)).congr_of_mem (fun t ht => ?_) Set.self_mem_Ici
      |>.congr_deriv (by simp)
    rw [hval t ht, Real.sq_sqrt ht]
  exact zero_ne_one ((uniqueDiffWithinAt_Ici 0).eq_deriv _ hid (hasDerivWithinAt_id 0 _))

/-- `x ↦ √x` on `ℝ^1_+`. -/
def sqrtMap (x : EuclideanQuadrant 1) : EuclideanQuadrant 1 :=
  quadrantPt √(x.1 0) (Real.sqrt_nonneg _)

/-- `x ↦ x²` on `ℝ^1_+`. -/
def sqMap (x : EuclideanQuadrant 1) : EuclideanQuadrant 1 :=
  quadrantPt ((x.1 0) ^ 2) (sq_nonneg _)

theorem continuous_coord₁ : Continuous fun x : EuclideanQuadrant 1 => x.1 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- `x ↦ √x` is a continuous self-map of `ℝ^1_+`. -/
theorem continuous_sqrtMap : Continuous sqrtMap :=
  continuous_quadrantPt (Real.continuous_sqrt.comp continuous_coord₁) _

/-- Non-instance: the continuous map `x ↦ √x` of `ℝ^1_+` is not smooth for the identity atlas on
both sides. The chart condition rejects it: `√` has no `C^∞` extension to an open set around `0`
(`continuous_sqrtMap` shows the first conjunct holds). -/
theorem not_isSmoothMap_sqrtMap : ¬(reflAtlas 1).IsSmoothMap (reflAtlas 1) sqrtMap := fun h => by
  obtain ⟨W, g, hW, hS, hg, hfg⟩ := h.2 _ rfl _ rfl
  refine not_smooth_extension_sqrt hW (hS ⟨(0 : EuclideanQuadrant 1), by simp, rfl⟩) hg
    fun y => ?_
  rw [hfg y (by simp)]
  exact quadrantPt_apply _ (Real.sqrt_nonneg _)

/-- `x ↦ x²` is a continuous self-map of `ℝ^1_+`. -/
theorem continuous_sqMap : Continuous sqMap :=
  continuous_quadrantPt (continuous_coord₁.pow 2) _

/-- Instance: `x ↦ x²` is a smooth self-map of `ℝ^1_+` for the identity atlas; its coordinate
expression is the restriction of the polynomial map `v ↦ v₀² e₁` of `ℝ^1`. -/
theorem isSmoothMap_sqMap_reflAtlas : (reflAtlas 1).IsSmoothMap (reflAtlas 1) sqMap := by
  refine ⟨continuous_sqMap, fun φ hφ ψ hψ => ?_⟩
  rw [show φ = OpenPartialHomeomorph.refl _ from hφ, show ψ = OpenPartialHomeomorph.refl _ from hψ]
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact ⟨univ, fun v => (v 0) ^ 2 • EuclideanSpace.single 0 1, isOpen_univ, subset_univ _,
    ((h0.pow 2).smul contDiff_const).contDiffOn, fun y _ => rfl⟩

/-- The homeomorphism `x ↦ x²` of `ℝ^1_+ = [0, ∞)`, with inverse `√`. -/
def sqHomeomorph : EuclideanQuadrant 1 ≃ₜ EuclideanQuadrant 1 where
  toFun := sqMap
  invFun := sqrtMap
  left_inv x := by
    rw [sqrtMap, sqMap, eq_quadrantPt x]
    simp only [quadrantPt_apply, Real.sqrt_sq (x.2 0)]
  right_inv x := by
    rw [sqrtMap, sqMap, eq_quadrantPt x]
    simp only [quadrantPt_apply, Real.sq_sqrt (x.2 0)]
  continuous_toFun := continuous_quadrantPt (continuous_coord₁.pow 2) _
  continuous_invFun := continuous_sqrtMap

/-- The atlas of `ℝ^1_+` whose single chart is `x ↦ x²`. -/
def sqAtlas : CornerAtlas (EuclideanQuadrant 1) 1 where
  charts := {sqHomeomorph.toOpenPartialHomeomorph}
  compatible φ hφ ψ hψ := by
    rw [mem_singleton_iff] at hφ hψ
    subst hφ hψ
    exact ⟨smoothOnSubset_of_eq_self fun y _ => sqHomeomorph.apply_symm_apply y,
      smoothOnSubset_of_eq_self fun y _ => sqHomeomorph.apply_symm_apply y⟩
  exists_mem_source x := ⟨_, rfl, mem_univ x⟩

/-- Non-instance: the atlas `{x ↦ x²}` of `ℝ^1_+` is not equivalent to the identity atlas: the
transition `√` has no `C^∞` extension to an open set around `0`. So `IsEquivalent` is not the
total relation on atlases of one space. -/
theorem not_isEquivalent_sqAtlas_reflAtlas : ¬sqAtlas.IsEquivalent (reflAtlas 1) := fun h => by
  obtain ⟨W, g, hW, hS, hg, hfg⟩ := (h _ rfl _ rfl).1
  refine not_smooth_extension_sqrt hW (hS ⟨(0 : EuclideanQuadrant 1), by simp, rfl⟩) hg
    fun y => ?_
  rw [hfg y (by simp)]
  exact quadrantPt_apply _ (Real.sqrt_nonneg _)

/-- Characterisation (the source's words): two corner atlases of `X` are equivalent if and only
if their union is again a corner atlas, i.e. there is a `CornerAtlas` whose charts are those of
`A` together with those of `B`. -/
theorem isEquivalent_iff_exists_union {X : Type*} [TopologicalSpace X] {m : ℕ}
    {A B : CornerAtlas X m} :
    A.IsEquivalent B ↔ ∃ C : CornerAtlas X m, C.charts = A.charts ∪ B.charts := by
  constructor
  · intro h
    refine ⟨{ charts := A.charts ∪ B.charts
              compatible := ?_
              exists_mem_source := fun x => ?_ }, rfl⟩
    · rintro φ (hφ | hφ) ψ (hψ | hψ)
      · exact A.compatible φ hφ ψ hψ
      · exact h φ hφ ψ hψ
      · exact And.symm (h ψ hψ φ hφ)
      · exact B.compatible φ hφ ψ hψ
    · obtain ⟨φ, hφ, hx⟩ := A.exists_mem_source x
      exact ⟨φ, Or.inl hφ, hx⟩
  · rintro ⟨C, hC⟩ φ hφ ψ hψ
    exact C.compatible φ (hC ▸ Or.inl hφ) ψ (hC ▸ Or.inr hψ)

/-- Inside the printed domain: on `ℝ^k_+`, the identity chart together with the identity charts
of all open subsets is again a corner atlas; the identity chart is itself among the open
restrictions, so this union is openAtlas's own chart set. -/
theorem exists_cornerAtlas_charts_eq_union_reflAtlas_openAtlas (k : ℕ) :
    ∃ C : CornerAtlas (EuclideanQuadrant k) k,
      C.charts = (reflAtlas k).charts ∪ (openAtlas k).charts := by
  refine isEquivalent_iff_exists_union.1 fun φ hφ ψ hψ => ?_
  change φ = OpenPartialHomeomorph.refl _ at hφ
  obtain ⟨V, hV, rfl⟩ := hψ
  subst hφ
  exact ⟨smoothOnSubset_of_eq_self fun y _ => rfl, smoothOnSubset_of_eq_self fun y _ => rfl⟩

/-- Non-instance: on `ℝ^1_+`, the chart `x ↦ x²` together with the identity chart is no corner
atlas (the transition `√` has no `C^∞` extension around `0`). -/
theorem not_exists_cornerAtlas_charts_eq_union_sqAtlas_reflAtlas :
    ¬∃ C : CornerAtlas (EuclideanQuadrant 1) 1,
      C.charts = sqAtlas.charts ∪ (reflAtlas 1).charts := fun h =>
  not_isEquivalent_sqAtlas_reflAtlas (isEquivalent_iff_exists_union.2 h)

/-- At the edge, the empty space: in every dimension `Empty` has exactly one smooth structure
with corners (the empty atlas is one, and any two atlases of `Empty` are equivalent). -/
theorem empty_smoothStructure_unique (m : ℕ) :
    Subsingleton (SmoothCornerStructure Empty m) ∧ Nonempty (SmoothCornerStructure Empty m) := by
  refine ⟨⟨fun s t => ?_⟩, ⟨CornerAtlas.smoothStructure
    { charts := ∅
      compatible := fun φ hφ => hφ.elim
      exists_mem_source := fun x => x.elim }⟩⟩
  induction s using Quot.ind with
  | mk A =>
    induction t using Quot.ind with
    | mk B =>
      refine Quot.sound fun φ _ ψ _ => ⟨?_, ?_⟩
      · exact ⟨univ, id, isOpen_univ, subset_univ _, contDiffOn_id,
          fun y _ => (φ.symm y).elim⟩
      · exact ⟨univ, id, isOpen_univ, subset_univ _, contDiffOn_id,
          fun y _ => (ψ.symm y).elim⟩

section Janich

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant m) Y]

/-- The identity of an `⟨n⟩`-manifold is a diffeomorphism of `⟨n⟩`-manifolds. -/
theorem nonempty_diffeomorph_refl (S : ChartedSpace.JanichStructure (m := m) X n) :
    Nonempty (S.Diffeomorph S) :=
  ⟨{ toDiffeomorph := Diffeomorph.refl (I := 𝓠 m) (M := X) (n := ∞)
     image_face := fun j => by simp [Diffeomorph.coe_refl] }⟩

/-- The inverse of a diffeomorphism of `⟨n⟩`-manifolds is one (faces correspond exactly, not
only by inclusion). -/
theorem nonempty_diffeomorph_symm {SX : ChartedSpace.JanichStructure (m := m) X n}
    {SY : ChartedSpace.JanichStructure (m := m) Y n} (e : SX.Diffeomorph SY) :
    Nonempty (SY.Diffeomorph SX) :=
  ⟨{ toDiffeomorph := e.toDiffeomorph.symm
     image_face := fun j => by rw [← e.image_face j, Diffeomorph.symm_image_image] }⟩

end Janich

/-- At an interior point the inward cone is the tangent space; on `ℝ`, `C_p ℝ = T_p ℝ`. -/
theorem inwardTangentCone_real (p : ℝ) : inwardTangentCone 𝓘(ℝ, ℝ) p = univ := by
  refine eq_univ_of_forall fun (v : ℝ) => ⟨1, one_pos, fun t => p + t * v, by simp, ?_, ?_⟩
  · exact (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
  · have hd : HasDerivAt (fun t : ℝ => p + t * v) v 0 := by
      simpa using HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) v
    rw [mfderivWithin_eq_fderivWithin, HasFDerivWithinAt.fderivWithin
      (HasFDerivAt.hasFDerivWithinAt (HasDerivAt.hasFDerivAt hd))
      (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)]
    exact one_smul ℝ v

/-- The first coordinate of a vector of `ℝ^1`. -/
def c₁ (v : EuclideanSpace ℝ (Fin 1)) : ℝ := v 0

/-- At the corner `0` of `ℝ^1_+` every inward tangent vector has `v₁ ≥ 0`. -/
theorem inwardTangentCone_quadrant_subset :
    ∀ v ∈ inwardTangentCone (𝓠 1) (0 : EuclideanQuadrant 1), 0 ≤ c₁ v := by
  rintro v ⟨ε, hε, γ, hγ0, hγ, rfl⟩
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓠 1) γ (Icc 0 ε) 0 :=
    hγ.mdifferentiableOn (by simp) 0 ⟨le_rfl, hε.le⟩
  have h : HasFDerivWithinAt (fun t => (𝓠 1) (γ t))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓠 1) γ (Icc 0 ε) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (Icc 0 ε) 0 :=
    HasFDerivWithinAt.mono hd.hasMFDerivWithinAt.2 (fun t ht => ⟨ht, mem_range_self t⟩)
  have h2 := HasFDerivWithinAt.hasDerivWithinAt
    (HasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt h)
  have hmin : IsLocalMinOn ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘ fun t => (𝓠 1) (γ t))
      (Icc 0 ε) 0 := by
    refine IsMinOn.localize (isMinOn_iff.2 fun t _ => ?_)
    show c₁ ((𝓠 1) (γ 0)) ≤ c₁ ((𝓠 1) (γ t))
    rw [hγ0]
    exact (γ t).2 0
  have hy : ε ∈ posTangentConeAt (Icc 0 ε) (0 : ℝ) :=
    mem_posTangentConeAt_of_segment_subset (by simp only [zero_add, segment_eq_Icc hε.le,
      subset_refl])
  have key : 0 ≤ ε * c₁ (mfderivWithin 𝓘(ℝ, ℝ) (𝓠 1) γ (Icc 0 ε) 0 (1 : ℝ)) :=
    IsLocalMinOn.hasFDerivWithinAt_nonneg hmin (HasDerivWithinAt.hasFDerivWithinAt h2) hy
  nlinarith

/-- Non-instance: the outward vector `-e₁` is not in the inward cone at the corner of `ℝ^1_+`
(so `C_p M ≠ T_p M` at boundary points). -/
theorem neg_single_not_mem_inwardTangentCone_quadrant :
    (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∉
      inwardTangentCone (𝓠 1) (0 : EuclideanQuadrant 1) := fun h => by
  have := inwardTangentCone_quadrant_subset _ h
  simp [c₁] at this
  linarith

/-- A path in `ℝ^1_+` whose coordinate path has right derivative `f'` at `0` has manifold
derivative `f'` there. -/
theorem hasMFDerivWithinAt_quadrant {γ : ℝ → EuclideanQuadrant 1} {ε : ℝ}
    {f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)} (hc : ContinuousWithinAt γ (Icc 0 ε) 0)
    (h : HasFDerivWithinAt (fun t => (𝓠 1) (γ t)) f' (Icc 0 ε) 0) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓠 1) γ (Icc 0 ε) 0 f' :=
  ⟨hc, HasFDerivWithinAt.mono h fun _ ht => ht.1⟩

/-- The inward vector `e₁` is in the inward cone at the corner of `ℝ^1_+` (one-sided paths). -/
theorem single_mem_inwardTangentCone_quadrant :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∈
      inwardTangentCone (𝓠 1) (0 : EuclideanQuadrant 1) := by
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, t • e₁ ∈ range (𝓠 1) := fun t ht =>
    ⟨⟨t • e₁, fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [e₁, ht.1]⟩, rfl⟩
  refine ⟨1, one_pos, fun t => (𝓠 1).symm (t • e₁), ?_, ?_, ?_⟩
  · simp only [zero_smul]
    rw [show (0 : EuclideanSpace ℝ (Fin 1)) = (𝓠 1) 0 from rfl, ModelWithCorners.left_inv]
  · have hs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓠 1) ∞ ((𝓠 1).symm ∘ fun t : ℝ => t • e₁) (Icc 0 1) :=
      ContMDiffOn.comp (t := range (𝓠 1)) (𝓠 1).contMDiffOn_symm
        (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => t • e₁)).contMDiffOn
        (fun t ht => hrange t ht)
    exact hs
  · have h1 : HasFDerivWithinAt (fun t : ℝ => (𝓠 1) ((𝓠 1).symm (t • e₁)))
        (ContinuousLinearMap.toSpanSingleton ℝ e₁) (Icc 0 1) 0 :=
      HasFDerivWithinAt.congr'
        (HasFDerivAt.hasFDerivWithinAt (ContinuousLinearMap.toSpanSingleton ℝ e₁).hasFDerivAt)
        (fun t ht => (𝓠 1).right_inv (hrange t ht)) ⟨le_rfl, zero_le_one⟩
    have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓠 1) (fun t : ℝ => (𝓠 1).symm (t • e₁)) (Icc 0 1) 0
        (ContinuousLinearMap.toSpanSingleton ℝ e₁) :=
      hasMFDerivWithinAt_quadrant (γ := fun t : ℝ => (𝓠 1).symm (t • e₁))
        ((𝓠 1).continuous_symm.comp (continuous_id.smul continuous_const)).continuousWithinAt h1
    rw [HasMFDerivWithinAt.mfderivWithin hD ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2
      (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩))]
    exact one_smul ℝ e₁

/-- The first coordinate `x ↦ x₁` of `ℝ^1_+`. -/
def coord (x : EuclideanQuadrant 1) : ℝ := x.1 0

/-- `d(x₁)` at the corner `0` of `ℝ^1_+` is the coordinate projection (not zero). -/
theorem mfderiv_coord :
    mfderiv (𝓠 1) 𝓘(ℝ, ℝ) coord 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousAt, ?_⟩
  refine HasFDerivWithinAt.congr'
    (HasFDerivAt.hasFDerivWithinAt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt)
    (fun y hy => ?_) (mem_range_self (0 : EuclideanQuadrant 1))
  show c₁ ((𝓠 1) ((𝓠 1).symm y)) = c₁ y
  rw [(𝓠 1).right_inv hy]

theorem mfderiv_coord_apply (v : EuclideanSpace ℝ (Fin 1)) :
    @Eq ℝ (mfderiv (𝓠 1) 𝓘(ℝ, ℝ) coord 0 v) (c₁ v) := by
  rw [mfderiv_coord]
  rfl

/-- `x ↦ x₁` is `(+)`-critical at the corner `0` of `ℝ^1_+`: `df_0(C_0) = [0, ∞)`. -/
theorem isPlusCriticalPoint_coord : IsPlusCriticalPoint (𝓠 1) coord 0 := by
  intro v hv
  exact le_of_le_of_eq (inwardTangentCone_quadrant_subset v hv) (mfderiv_coord_apply v).symm

/-- `x ↦ x₁` is critical at the corner `0` of `ℝ^1_+` although `d(x₁) ≠ 0` there. -/
theorem isConeCriticalPoint_coord : IsConeCriticalPoint (𝓠 1) coord 0 := fun h => by
  obtain ⟨v, hv, hv'⟩ := h (-1)
  have := isPlusCriticalPoint_coord v hv
  rw [hv'] at this
  norm_num at this

/-- `x ↦ x₁` is not `(-)`-critical at the corner `0` of `ℝ^1_+` (it increases inwards). -/
theorem not_isMinusCriticalPoint_coord : ¬IsMinusCriticalPoint (𝓠 1) coord 0 := fun h => by
  have := (mfderiv_coord_apply _).symm.trans_le (h _ single_mem_inwardTangentCone_quadrant)
  simp [c₁] at this
  linarith

theorem mfderiv_real_apply (f : ℝ → ℝ) (p v : ℝ) :
    @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p v) (deriv f p * v) := by
  rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
  show v • deriv f p = deriv f p * v
  rw [smul_eq_mul, mul_comm]

/-- On `ℝ` (no boundary) a point is cone-critical iff the derivative vanishes there. -/
theorem isConeCriticalPoint_real_iff {f : ℝ → ℝ} {p : ℝ} :
    IsConeCriticalPoint 𝓘(ℝ, ℝ) f p ↔ deriv f p = 0 := by
  unfold IsConeCriticalPoint
  rw [inwardTangentCone_real]
  constructor
  · intro h
    by_contra hd
    exact h fun r => ⟨(r / deriv f p : ℝ), trivial,
      (mfderiv_real_apply f p _).trans (by field_simp)⟩
  · intro hd h
    obtain ⟨v, -, hv⟩ := h 1
    have key : ∀ u : ℝ, deriv f p * u = 0 := fun u => by rw [hd, zero_mul]
    exact zero_ne_one ((key v).symm.trans ((mfderiv_real_apply f p v).symm.trans hv))

/-- `id : ℝ → ℝ` has no critical point. -/
theorem not_isConeCriticalPoint_id (p : ℝ) : ¬IsConeCriticalPoint 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p := by
  rw [isConeCriticalPoint_real_iff]
  simp

theorem hessian_real (f : ℝ → ℝ) (p : ℝ) : hessian 𝓘(ℝ, ℝ) f p = fderiv ℝ (fderiv ℝ f) p := by
  have h1 : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p f = f := rfl
  have h2 : range 𝓘(ℝ, ℝ) = univ := eq_univ_of_forall fun x => ⟨x, rfl⟩
  have h3 : extChartAt 𝓘(ℝ, ℝ) p p = p := rfl
  rw [hessian, h1, h2, h3, fderivWithin_univ, fderivWithin_univ]

theorem deriv_sq (x : ℝ) : deriv (fun x : ℝ => x ^ 2) x = 2 * x := by
  simp

theorem deriv_cube (x : ℝ) : deriv (fun x : ℝ => x ^ 3) x = 3 * x ^ 2 := by
  simp

theorem fderiv_sq :
    fderiv ℝ (fun x : ℝ => x ^ 2) = fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
  funext x
  refine ContinuousLinearMap.ext_ring ?_
  rw [fderiv_apply_one_eq_deriv, deriv_sq]
  simp

theorem fderiv_cube :
    fderiv ℝ (fun x : ℝ => x ^ 3) = fun x => (3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
  funext x
  refine ContinuousLinearMap.ext_ring ?_
  rw [fderiv_apply_one_eq_deriv, deriv_cube]
  simp

theorem hessian_sq (p v w : ℝ) : hessian 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) p v w = 2 * v * w := by
  rw [hessian_real, fderiv_sq]
  have h : HasDerivAt (fun x : ℝ => (2 * x) • ContinuousLinearMap.id ℝ ℝ) _ p :=
    HasDerivAt.smul_const (HasDerivAt.const_mul 2 (hasDerivAt_id p)) (ContinuousLinearMap.id ℝ ℝ)
  rw [HasFDerivAt.fderiv (HasDerivAt.hasFDerivAt h)]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

theorem hessian_cube_zero (v w : ℝ) : hessian 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 v w = 0 := by
  rw [hessian_real, fderiv_cube]
  have h : HasDerivAt (fun x : ℝ => (3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ) _ 0 :=
    HasDerivAt.smul_const (HasDerivAt.const_mul 3 (hasDerivAt_pow 2 (0 : ℝ)))
      (ContinuousLinearMap.id ℝ ℝ)
  rw [HasFDerivAt.fderiv (HasDerivAt.hasFDerivAt h)]
  simp

/-- `x ↦ x₁` is a non-degenerate critical point at the corner of `ℝ^1_+`: `ker d(x₁) = 0`, so
the restricted Hessian is the (full-rank) form on the zero space. -/
theorem isNondegenerate_coord : HasNondegenerateKernelHessianAt (𝓠 1) coord 0 := by
  refine ⟨isConeCriticalPoint_coord, fun v hv _ => ?_⟩
  have hv' : c₁ v = 0 := (mfderiv_coord_apply v).symm.trans hv
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simpa [c₁] using hv'

/-- `0` is a non-degenerate critical point of `x²` on `ℝ` (Hessian `2`). -/
theorem isNondegenerate_sq_zero :
    HasNondegenerateKernelHessianAt 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) 0 := by
  have h0 : @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) 0 (1 : ℝ)) 0 := by
    rw [mfderiv_real_apply, deriv_sq]
    simp
  refine ⟨isConeCriticalPoint_real_iff.2 (by simp), fun v _ hv => ?_⟩
  have := hv 1 h0
  rw [hessian_sq] at this
  simpa using this

/-- `0` is a degenerate critical point of `x³` on `ℝ` (Hessian `0`). -/
theorem not_isNondegenerate_cube_zero :
    ¬HasNondegenerateKernelHessianAt 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 := fun h => by
  have h0 : @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 (1 : ℝ)) 0 := by
    rw [mfderiv_real_apply, deriv_cube]
    simp
  exact one_ne_zero (h.2 1 h0 (fun w _ => hessian_cube_zero 1 w))

theorem mem_criticalSet_real_iff {f : ℝ → ℝ} {p : ℝ} :
    p ∈ criticalSet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f ↔ deriv f p = 0 := by
  change ¬Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p) ↔ _
  constructor
  · intro h
    by_contra hd
    exact h fun (r : ℝ) => ⟨(r / deriv f p : ℝ), (mfderiv_real_apply f p _).trans (by field_simp)⟩
  · intro hd hs
    obtain ⟨v, hv⟩ := hs (1 : ℝ)
    have key : ∀ u : ℝ, deriv f p * u = 0 := fun u => by rw [hd, zero_mul]
    exact zero_ne_one ((key v).symm.trans ((mfderiv_real_apply f p v).symm.trans hv))

/-- `x²` on `ℝ` has the single critical value `0`. -/
theorem criticalValues_sq : criticalValues 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) = {0} := by
  ext c
  simp only [criticalValues, mem_image, mem_criticalSet_real_iff, deriv_sq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain rfl : x = 0 := by simpa using hx
    simp
  · rintro rfl
    exact ⟨0, by simp, by simp⟩

/-- A point where the first derivative is nonzero is not critical; `id` on `ℝ` has no
critical value. -/
theorem criticalValues_id : criticalValues 𝓘(ℝ, ℝ) (id : ℝ → ℝ) = ∅ := by
  ext c
  simp [criticalValues, mem_criticalSet_real_iff]

/-- `ℝ^k_+ = [0, ∞)^k` with its identity chart as a `k`-dimensional manifold with corners: the
source's local model (Lauda–Pfeiffer (3.1)) is itself one. `exists_manifoldWithCorners_quadrant`
states this as an existential; here the term is named. -/
def quadrantManifoldWithCorners (k : ℕ) : ManifoldWithCorners.{0} k where
  carrier := EuclideanQuadrant k
  t2Space := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
  smoothStructure := (reflAtlas k).smoothStructure

/-- Inhabitant: the quadrant `ℝ²₊ = [0, ∞)²`, the local model of Lauda–Pfeiffer's 2-dimensional
manifolds with corners (§3.1.1, (3.1) with `k = 2`), as a 2-dimensional manifold with corners. -/
def quadrantTwo : ManifoldWithCorners.{0} 2 :=
  quadrantManifoldWithCorners 2

/-- Inhabitant: `[0, ∞)`, the half-line `ℝ₊`, as a manifold with corners of dimension 1.
Lauda–Pfeiffer §3.1.3 treats it as a manifold with boundary, also of dimension 1. -/
def halfLine : ManifoldWithCorners.{0} 1 :=
  quadrantManifoldWithCorners 1

/-- The underlying space of the inhabitant `quadrantTwo` is `ℝ²₊`, with the smooth structure of
the identity atlas (equivalently, by `smoothStructure_reflAtlas_eq_openAtlas`, of all open
restrictions of it). -/
theorem quadrantTwo_carrier :
    quadrantTwo.carrier = EuclideanQuadrant 2 ∧
      quadrantTwo.smoothStructure = (openAtlas 2).smoothStructure :=
  ⟨rfl, smoothStructure_reflAtlas_eq_openAtlas 2⟩

namespace HalfLinePrep

open Topology ChartedSpace

/-- `ℝ₊` is Hausdorff (a subspace of `ℝ¹`). -/
instance t2Space_halfLine_prepWitness : T2Space (EuclideanQuadrant 1) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // ∀ i, 0 ≤ x i})

/-- In `ℝ₊`, `x = 0` iff its coordinate vanishes. -/
theorem halfLine_eq_zero_iff (x : EuclideanQuadrant 1) : x = 0 ↔ x.1 0 = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    exact h

/-- The index of a point of `ℝ₊` is `1` if its coordinate vanishes and `0` otherwise. -/
theorem cornerIndex_halfLine (x : EuclideanQuadrant 1) :
    cornerIndex (m := 1) x = if x.1 0 = 0 then 1 else 0 := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp
  · rw [Finset.filter_false_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp

/-- `c(0) = 1` in `ℝ₊`. -/
theorem cornerIndex_halfLine_zero : cornerIndex (m := 1) (0 : EuclideanQuadrant 1) = 1 := by
  rw [cornerIndex_halfLine, if_pos ((halfLine_eq_zero_iff 0).1 rfl)]

/-- `c(x) = 0` in `ℝ₊` for `x ≠ 0`. -/
theorem cornerIndex_halfLine_of_ne {x : EuclideanQuadrant 1} (h : x ≠ 0) :
    cornerIndex (m := 1) x = 0 := by
  rw [cornerIndex_halfLine, if_neg ((halfLine_eq_zero_iff x).not.1 h)]

/-- The stratum `{c = 1}` of `ℝ₊` is `{0}`. -/
theorem cornerIndex_eq_one_halfLine :
    {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} = {0} := by
  ext y
  show cornerIndex (m := 1) y = 1 ↔ y = 0
  by_cases h : y = 0
  · subst h
    exact ⟨fun _ => rfl, fun _ => cornerIndex_halfLine_zero⟩
  · rw [cornerIndex_halfLine_of_ne h]
    exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩

/-- The connected faces of `ℝ₊` are the single face `{0}`. -/
theorem connectedFaces_halfLine :
    connectedFaces (m := 1) (EuclideanQuadrant 1) = {{0}} := by
  have hC : connectedComponentIn ({0} : Set (EuclideanQuadrant 1)) 0 = {0} :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (singleton_subset_iff.2 (mem_connectedComponentIn rfl))
  ext F
  show (∃ x : EuclideanQuadrant 1, cornerIndex (m := 1) x = 1 ∧
    F = closure (connectedComponentIn {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} x)) ↔
      F = {0}
  rw [cornerIndex_eq_one_halfLine]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ∈ ({0} : Set (EuclideanQuadrant 1)) := cornerIndex_eq_one_halfLine ▸ hx
    rw [mem_singleton_iff.1 hx0, hC, closure_singleton]
  · rintro rfl
    exact ⟨0, cornerIndex_halfLine_zero, by rw [hC, closure_singleton]⟩

/-- The boundary of `ℝ₊` (Mathlib's `ModelWithCorners.boundary`) is `{0}`. -/
theorem boundary_halfLine : (𝓠 1).boundary (EuclideanQuadrant 1) = {0} := by
  ext x
  have hI : (𝓠 1).IsInteriorPoint x ↔ 0 < x.1 0 := by
    rw [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply]
    change x.1 ∈ interior (range (Subtype.val : EuclideanQuadrant 1 → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    simp [Fin.forall_fin_one]
  change (𝓠 1).IsBoundaryPoint x ↔ x = 0
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI,
    halfLine_eq_zero_iff]
  exact ⟨fun h h' => h.ne' h', fun h => lt_of_le_of_ne (x.2 0) (Ne.symm h)⟩

/-- The half-line `ℝ₊` with the face `∂₀ = {0}` as an `⟨1⟩`-manifold (Lauda–Pfeiffer §3.1.3,
p. 13; Schommer-Pries Example 3.6 with `m = 1`). -/
def janichStructureHalfLine_prepWitness : JanichStructure (m := 1) (EuclideanQuadrant 1) 1 :=
  JanichStructure.ofNotSubsetInter
    (face := fun _ => {0})
    (encard_connectedFaces := fun x => by
      rw [connectedFaces_halfLine]
      by_cases h : x = 0
      · subst h
        have hs : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | (0 : EuclideanQuadrant 1) ∈ F} =
            {{0}} := by
          ext F
          exact ⟨fun hF => hF.1, fun hF => ⟨hF, by rw [mem_singleton_iff.1 hF]; rfl⟩⟩
        rw [hs, encard_singleton, cornerIndex_halfLine_zero, Nat.cast_one]
      · have hs : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | x ∈ F} = ∅ := by
          ext F
          refine ⟨fun hF => ?_, fun hF => hF.elim⟩
          have hx := hF.2
          rw [mem_singleton_iff.1 hF.1] at hx
          exact h hx
        rw [hs, encard_empty, cornerIndex_halfLine_of_ne h, Nat.cast_zero])
    (isFace := fun _ => ⟨{{0}}, by rw [connectedFaces_halfLine], pairwiseDisjoint_singleton _ _,
      sUnion_singleton _ |>.symm⟩)
    (iUnion_face := by rw [iUnion_const, boundary_halfLine])
    (not_subset_inter := fun i j h => absurd (Subsingleton.elim i j) h)

/-- The dilation `x ↦ c x` (`c ≥ 0`) of the quadrant `ℝ^m_+`. -/
def scale (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (x : EuclideanQuadrant m) : EuclideanQuadrant m :=
  ⟨c • x.1, fun i => by
    show 0 ≤ (c • x.1) i
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (x.2 i)⟩

theorem scale_val (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (x : EuclideanQuadrant m) :
    (scale m c hc x).1 = c • x.1 :=
  rfl

/-- Dilating by `c⁻¹` and then by `c` (`c > 0`) is the identity of `ℝ^m_+`. -/
theorem scale_scale_inv (m : ℕ) (c : ℝ) (hc : 0 < c) (x : EuclideanQuadrant m) :
    scale m c hc.le (scale m c⁻¹ (inv_nonneg.2 hc.le) x) = x :=
  EuclideanQuadrant.ext _ _ (by rw [scale_val, scale_val, smul_inv_smul₀ hc.ne'])

/-- Dilating by `c` and then by `c⁻¹` (`c > 0`) is the identity of `ℝ^m_+`. -/
theorem scale_inv_scale (m : ℕ) (c : ℝ) (hc : 0 < c) (x : EuclideanQuadrant m) :
    scale m c⁻¹ (inv_nonneg.2 hc.le) (scale m c hc.le x) = x :=
  EuclideanQuadrant.ext _ _ (by rw [scale_val, scale_val, inv_smul_smul₀ hc.ne'])

/-- The dilation is `(𝓠 m).symm ∘ (c • ·) ∘ 𝓠 m`: in the preferred chart it is the restriction of
the linear map `c • ·` of `ℝ^m`. -/
theorem scale_eq_comp (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    scale m c hc = (𝓠 m).symm ∘ (fun v : EuclideanSpace ℝ (Fin m) => c • v) ∘ (𝓠 m) := by
  funext x
  exact ((𝓠 m).left_inv (scale m c hc x)).symm

/-- The dilation `x ↦ c x` of `ℝ^m_+` is `C^∞` for the model with corners `𝓠 m`. -/
theorem contMDiff_scale (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ContMDiff (𝓠 m) (𝓠 m) ∞ (scale m c hc) := by
  rw [scale_eq_comp]
  exact (𝓠 m).contMDiffOn_symm.comp_contMDiff
    ((contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp (𝓠 m).contMDiff)
    fun x => ⟨scale m c hc x, rfl⟩

/-- The dilation `x ↦ c x` (`c > 0`) of `ℝ^m_+` as a diffeomorphism of manifolds with corners,
with inverse `x ↦ c⁻¹ x`. -/
def scaleDiffeomorph (m : ℕ) (c : ℝ) (hc : 0 < c) :
    _root_.Diffeomorph (𝓠 m) (𝓠 m) (EuclideanQuadrant m) (EuclideanQuadrant m) ∞ where
  toFun := scale m c hc.le
  invFun := scale m c⁻¹ (inv_nonneg.2 hc.le)
  left_inv := scale_inv_scale m c hc
  right_inv := scale_scale_inv m c hc
  contMDiff_toFun := contMDiff_scale m c hc.le
  contMDiff_invFun := contMDiff_scale m c⁻¹ (inv_nonneg.2 hc.le)

theorem scaleDiffeomorph_apply (m : ℕ) (c : ℝ) (hc : 0 < c) (x : EuclideanQuadrant m) :
    scaleDiffeomorph m c hc x = scale m c hc.le x :=
  rfl

end HalfLinePrep

open HalfLinePrep

/-- Inhabitant: the dilation `x ↦ 2x` of the half-line `ℝ₊` is a diffeomorphism of
`⟨1⟩`-manifolds `(ℝ₊, {0}) → (ℝ₊, {0})`: a diffeomorphism of the underlying manifolds with
corners that maps the face `∂₀ = {0}` onto `∂₀ = {0}` (Lauda–Pfeiffer §3.1.3, p. 13). It is not
the identity (`janichDiffeomorphDouble_prepWitness_ne_id`), and the face is a genuine boundary
face.
Catalogue: qt-def-diffeomorphism-of-n-manifolds. -/
def janichDiffeomorphDouble_prepWitness :
    janichStructureHalfLine_prepWitness.Diffeomorph janichStructureHalfLine_prepWitness where
  toDiffeomorph := scaleDiffeomorph 1 2 two_pos
  image_face _ := by
    show ⇑(scaleDiffeomorph 1 2 two_pos) '' ({0} : Set (EuclideanQuadrant 1)) = {0}
    rw [image_singleton]
    congr 1
    refine EuclideanQuadrant.ext _ _ ?_
    rw [scaleDiffeomorph_apply, scale_val]
    exact smul_zero (2 : ℝ)

/-- The `⟨1⟩`-diffeomorphism `x ↦ 2x` is not the identity: it moves `1 ∈ ℝ₊` to `2`. -/
theorem janichDiffeomorphDouble_prepWitness_ne_id :
    ⇑janichDiffeomorphDouble_prepWitness.toDiffeomorph ≠ id := fun h => by
  have h1 := congrFun h (quadrantPt 1 zero_le_one)
  have h2 := congrArg (fun y : EuclideanQuadrant 1 => y.1 0) h1
  simp only [id, janichDiffeomorphDouble_prepWitness, scaleDiffeomorph_apply, scale_val,
    PiLp.smul_apply, smul_eq_mul, quadrantPt_apply] at h2
  norm_num at h2

/-- Agreement (`Manifold.hessian`): on a model vector space `E` (the preferred chart is
the identity), the Hessian of `f` at `p` is the second derivative `D²f(p) : E → E → ℝ`, and for
`f` of class `C²` at `p` it is a symmetric bilinear form on `T_p E = E`, as in the source.
Catalogue: qt-def-hessian-of-a-function-at-a-critical-point. -/
theorem hessian_self_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) :
    hessian 𝓘(ℝ, E) f p = fderiv ℝ (fderiv ℝ f) p ∧
      ∀ v w : E, hessian 𝓘(ℝ, E) f p v w = hessian 𝓘(ℝ, E) f p w v := by
  have h : hessian 𝓘(ℝ, E) f p = fderiv ℝ (fderiv ℝ f) p := by
    have h1 : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) p f = f := rfl
    have h2 : range 𝓘(ℝ, E) = univ := eq_univ_of_forall fun x => ⟨x, rfl⟩
    have h3 : extChartAt 𝓘(ℝ, E) p p = p := rfl
    rw [hessian, h1, h2, h3, fderivWithin_univ, fderivWithin_univ]
  refine ⟨h, fun v w => ?_⟩
  rw [h]
  exact hf.isSymmSndFDerivAt (by simp) v w

/-- Agreement (`TangentSpace`): for a manifold with corners `M` modelled on `ℝ^n_+`, the
tangent space `T_p M` is `ℝ^n = T_{φ(p)} ℝ^n`, where `φ` is the preferred chart at `p`; the
derivative `dφ_p : T_p M → T_{φ(p)} ℝ^n` is the identity under this identification, and `dφ_y`
is an isomorphism at every `y` in the chart domain (so `T_p M = dφ_p⁻¹(T_{φ(p)} ℝ^n)`).
Catalogue: qt-def-tangent-space. -/
theorem tangentSpace_quadrant_mfderiv_extChartAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (𝓠 n) 1 M] (p : M) :
    TangentSpace (𝓠 n) p = EuclideanSpace ℝ (Fin n) ∧
      mfderiv (𝓠 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓠 n) p) p =
        ContinuousLinearMap.id ℝ _ ∧
      ∀ y ∈ (extChartAt (𝓠 n) p).source,
        (mfderiv (𝓠 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓠 n) p) y).IsInvertible :=
  ⟨rfl, mfderiv_extChartAt_self, fun _ hy => isInvertible_mfderiv_extChartAt hy⟩

end CriticalPointSanity

namespace CriticalPointSanity

/-- Local `C^∞` extensions glue: if every point of `S` has an open neighbourhood carrying a map,
`C^∞` there, that agrees with `F` on `S`, then one map, `C^∞` on an open set containing `S`,
agrees with `F` on `S` (a smooth partition of unity on that open set). -/
theorem exists_contDiffOn_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {F : E → E}
    (H : ∀ z ∈ S, ∃ V : Set E, IsOpen V ∧ z ∈ V ∧ ∃ g : E → E,
      ContDiffOn ℝ ∞ g V ∧ ∀ y ∈ V ∩ S, g y = F y) :
    ∃ (W : Set E) (g : E → E), IsOpen W ∧ S ⊆ W ∧ ContDiffOn ℝ ∞ g W ∧ ∀ y ∈ S, g y = F y := by
  classical
  choose! V hVo hzV g hg hgF using H
  have hWo : IsOpen (⋃ z ∈ S, V z) := isOpen_biUnion fun z hz => hVo z hz
  let U : TopologicalSpace.Opens E := ⟨⋃ z ∈ S, V z, hWo⟩
  have : LocallyCompactSpace U := hWo.locallyCompactSpace
  have ht : ∀ w : U, Convex ℝ (if (w : E) ∈ S then ({F w} : Set E) else univ) := by
    intro w
    split_ifs
    exacts [convex_singleton _, convex_univ]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, E)) (n := ⊤) ht fun w => by
      obtain ⟨z, hz, hwz⟩ : ∃ z ∈ S, (w : E) ∈ V z := by
        have hw : (w : E) ∈ ⋃ z ∈ S, V z := w.2
        simpa only [mem_iUnion, exists_prop] using hw
      refine ⟨Subtype.val ⁻¹' V z,
        ((hVo z hz).preimage continuous_subtype_val).mem_nhds hwz,
        fun w' => g z w', ?_, fun w' hw' => ?_⟩
      · exact (hg z hz).contMDiffOn.comp contMDiff_subtype_val.contMDiffOn fun _ h => h
      · split_ifs with hS
        · exact hgF z hz w' ⟨hw', hS⟩
        · trivial
  refine ⟨⋃ z ∈ S, V z, fun y => if h : y ∈ U then G ⟨y, h⟩ else 0, hWo,
    fun z hz => mem_biUnion hz (hzV z hz), ?_, ?_⟩
  · intro y hy
    have hfun : (fun w : U => (fun y => if h : y ∈ U then G ⟨y, h⟩ else 0) (w : E)) = G :=
      funext fun w => dif_pos w.2
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (fun w : U => (fun y => if h : y ∈ U then G ⟨y, h⟩ else 0) (w : E)) ⟨y, hy⟩ := by
      rw [hfun]
      exact G.contMDiff _
    exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (U := U)
      (f := fun y => if h : y ∈ U then G ⟨y, h⟩ else 0) (x := ⟨y, hy⟩)).1 h1)).contDiffWithinAt
  · intro y hy
    have hyU : y ∈ U := mem_biUnion hy (hzV y hy)
    have h2 := hG ⟨y, hyU⟩
    simp only [dif_pos hyU]
    simpa [hy] using h2

/-- Through the charts of a middle atlas: if `A ~ B` and `B ~ C`, the transition from a chart of
`A` to a chart of `C` is smooth in the extension sense (local extensions `g₂ ∘ g₁` through the
charts of `B`, glued). -/
theorem smoothOnSubset_trans_of_isEquivalent {X : Type*} [TopologicalSpace X] {m : ℕ}
    {A B C : CornerAtlas X m} (hAB : A.IsEquivalent B) (hBC : B.IsEquivalent C)
    {φ χ : OpenPartialHomeomorph X (EuclideanQuadrant m)} (hφ : φ ∈ A.charts)
    (hχ : χ ∈ C.charts) :
    EuclideanQuadrant.SmoothOnSubset (φ.symm.trans χ).source (φ.symm.trans χ) := by
  classical
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y =>
    if h : ∀ i, 0 ≤ y i then ((φ.symm.trans χ) ⟨y, h⟩).1 else 0
  have hF : ∀ q : EuclideanQuadrant m, F q.1 = ((φ.symm.trans χ) q).1 := fun q => by
    simp only [F, dif_pos q.2]
    rfl
  suffices H : ∀ z ∈ Subtype.val '' (φ.symm.trans χ).source,
      ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ z ∈ V ∧
        ∃ g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ ∞ g V ∧
          ∀ y ∈ V ∩ Subtype.val '' (φ.symm.trans χ).source, g y = F y by
    obtain ⟨W, g, hW, hSW, hg, hgF⟩ := exists_contDiffOn_of_local H
    exact ⟨W, g, hW, hSW, hg, fun q hq => (hgF _ ⟨q, hq, rfl⟩).trans (hF q)⟩
  rintro _ ⟨q, hq, rfl⟩
  have hq' := hq
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq'
  obtain ⟨ψ, hψ, hxψ⟩ := B.exists_mem_source (φ.symm q)
  obtain ⟨W₁, g₁, hW₁, hS₁, hg₁, hgf₁⟩ := (hAB φ hφ ψ hψ).1
  obtain ⟨W₂, g₂, hW₂, hS₂, hg₂, hgf₂⟩ := (hBC ψ hψ χ hχ).1
  obtain ⟨T, hT, hTO⟩ := isOpen_induced_iff.1 (φ.symm.trans ψ).open_source
  have key : ∀ p ∈ (φ.symm.trans ψ).source, p ∈ (φ.symm.trans χ).source →
      p.1 ∈ W₁ ∧ g₁ p.1 ∈ W₂ ∧ g₂ (g₁ p.1) = F p.1 := by
    intro p hp hpχ
    have hp' := hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp' hpχ
    have hψp : ψ (φ.symm p) ∈ (ψ.symm.trans χ).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨ψ.map_source hp'.2, ?_⟩
      rw [mem_preimage, ψ.left_inv hp'.2]
      exact hpχ.2
    have h1 : g₁ p.1 = (ψ (φ.symm p)).1 := hgf₁ p hp
    refine ⟨hS₁ ⟨p, hp, rfl⟩, h1 ▸ hS₂ ⟨_, hψp, rfl⟩, ?_⟩
    rw [h1, hgf₂ _ hψp, hF]
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ψ.left_inv hp'.2]
  have hqO : q ∈ (φ.symm.trans ψ).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hq'.1, hxψ⟩
  obtain ⟨k1, k2, -⟩ := key q hqO hq
  refine ⟨W₁ ∩ g₁ ⁻¹' W₂ ∩ T, (hg₁.continuousOn.isOpen_inter_preimage hW₁ hW₂).inter hT,
    ⟨⟨k1, k2⟩, ?_⟩, g₂ ∘ g₁, ?_, ?_⟩
  · have h' : q ∈ Subtype.val ⁻¹' T := by rw [hTO]; exact hqO
    exact h'
  · exact hg₂.comp (hg₁.mono fun y hy => hy.1.1) fun y hy => hy.1.2
  · rintro y ⟨⟨-, hyT⟩, p, hp, rfl⟩
    have hpO : p ∈ (φ.symm.trans ψ).source := by
      rw [← hTO]
      exact hyT
    exact (key p hpO hp).2.2

/-- Lauda–Pfeiffer's diffeomorphism form of compatibility implies ours: if `G`, `C^∞` with a
`C^∞` inverse between open subsets of `ℝ^m`, restricts on `ℝ^m_+` to the transition `ψ ∘ φ⁻¹`
(its domain cut out exactly), then `φ` and `ψ` are compatible.
Catalogue: qt-def-manifold-with-corners. -/
theorem cornerCompatible_of_exists_diffeo {X : Type*} [TopologicalSpace X] {m : ℕ}
    {φ ψ : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (h : ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        Subtype.val ⁻¹' G.source = (φ.symm.trans ψ).source ∧
        ∀ y ∈ (φ.symm.trans ψ).source, G y.1 = (φ.symm.trans ψ y).1) :
    φ.CornerCompatible ψ := by
  obtain ⟨G, hG, hGs, hsrc, hval⟩ := h
  have hes : (φ.symm.trans ψ).symm = ψ.symm.trans φ := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have key : ∀ z ∈ (ψ.symm.trans φ).source,
      z.1 ∈ G.target ∧ G.symm z.1 = ((ψ.symm.trans φ) z).1 := by
    intro z hz
    rw [← hes] at hz ⊢
    rw [OpenPartialHomeomorph.symm_source] at hz
    have hy : (φ.symm.trans ψ).symm z ∈ (φ.symm.trans ψ).source :=
      (φ.symm.trans ψ).map_target hz
    have hGy : G ((φ.symm.trans ψ).symm z).1 = z.1 := by
      rw [hval _ hy, (φ.symm.trans ψ).right_inv hz]
    have hyG : ((φ.symm.trans ψ).symm z).1 ∈ G.source := by
      have h' : (φ.symm.trans ψ).symm z ∈ Subtype.val ⁻¹' G.source := hsrc ▸ hy
      exact h'
    refine ⟨hGy ▸ G.map_source hyG, ?_⟩
    rw [← hGy, G.left_inv hyG]
  refine ⟨⟨G.source, ⇑G, G.open_source, ?_, hG, hval⟩,
    ⟨G.target, ⇑G.symm, G.open_target, ?_, hGs, fun z hz => (key z hz).2⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hsrc] at hy
    exact hy
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).1

/-- `CornerAtlas.IsEquivalent` is an equivalence relation on the corner atlases of any space `X`
(reflexive: the compatibility of an atlas; symmetric: both transitions are asked; transitive:
local extensions through a middle atlas glued by a smooth partition of unity).
Catalogue: qt-def-manifold-with-corners. -/
theorem isEquivalent_equivalence (X : Type*) [TopologicalSpace X] (m : ℕ) :
    Equivalence (CornerAtlas.IsEquivalent (X := X) (m := m)) :=
  ⟨fun A => A.compatible, fun h φ hφ ψ hψ => (h ψ hψ φ hφ).symm, fun hAB hBC _ hφ _ hχ =>
    ⟨smoothOnSubset_trans_of_isEquivalent hAB hBC hφ hχ,
      smoothOnSubset_trans_of_isEquivalent (fun _ hψ _ hχ => (hBC _ hχ _ hψ).symm)
        (fun _ hφ _ hψ => (hAB _ hψ _ hφ).symm) hχ hφ⟩⟩

/-- Two corner atlases define the same smooth structure with corners if and only if they are
equivalent: the `Quot` of `SmoothCornerStructure` identifies no atlases beyond the source's
classes.
Catalogue: qt-def-manifold-with-corners. -/
theorem smoothStructure_eq_iff {X : Type*} [TopologicalSpace X] {m : ℕ}
    {A B : CornerAtlas X m} : A.smoothStructure = B.smoothStructure ↔ A.IsEquivalent B :=
  ⟨fun h => (isEquivalent_equivalence X m).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- Non-instance: the atlases `{x ↦ x²}` and `{id}` of `ℝ^1_+` define different smooth structures
with corners, so `SmoothCornerStructure (EuclideanQuadrant 1) 1` has two distinct classes.
Catalogue: qt-def-manifold-with-corners. -/
theorem sqAtlas_smoothStructure_ne : sqAtlas.smoothStructure ≠ (reflAtlas 1).smoothStructure :=
  fun h => not_isEquivalent_sqAtlas_reflAtlas (smoothStructure_eq_iff.1 h)

/-- A map smooth for corner atlases holding exactly the charts of Mathlib charted spaces on the
quadrant is `C^∞` in Mathlib's sense (within the quadrant): the extension of each chart
representative is `C^∞` on an open set of `ℝ^m` around the point.
Catalogue: qt-def-diffeomorphism-of-n-manifolds. -/
theorem contMDiff_of_isSmoothMap {m : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanQuadrant m) Y] (A : CornerAtlas X m) (B : CornerAtlas Y m)
    (hA : A.charts = atlas _ X) (hB : B.charts = atlas _ Y) {f : X → Y}
    (h : A.IsSmoothMap B f) : ContMDiff (𝓠 m) (𝓠 m) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨h.1.continuousAt, ?_⟩
  obtain ⟨W, g, hW, hS, hg, hfg⟩ :=
    h.2 (chartAt (EuclideanQuadrant m) x) (hA ▸ chart_mem_atlas _ x)
      (chartAt (EuclideanQuadrant m) (f x)) (hB ▸ chart_mem_atlas _ (f x))
  have hmem : ∀ z ∈ (extChartAt (𝓠 m) x).target ∩
      (extChartAt (𝓠 m) x).symm ⁻¹' (f ⁻¹' (chartAt (EuclideanQuadrant m) (f x)).source),
      (extChartAt (𝓠 m) (f x) ∘ f ∘ (extChartAt (𝓠 m) x).symm) z = g z ∧ z ∈ W := by
    rintro z ⟨hz, hz'⟩
    rw [extChartAt_target] at hz
    obtain ⟨q, rfl⟩ := hz.2
    have hq : q ∈ (chartAt (EuclideanQuadrant m) x).target ∩
        (chartAt (EuclideanQuadrant m) x).symm ⁻¹'
          (f ⁻¹' (chartAt (EuclideanQuadrant m) (f x)).source) :=
      ⟨by simpa using hz.1, by simpa [extChartAt_coe_symm] using hz'⟩
    refine ⟨?_, hS ⟨q, hq, rfl⟩⟩
    simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      ModelWithCorners.left_inv]
    exact (hfg q hq).symm
  have hz0 : extChartAt (𝓠 m) x x ∈ (extChartAt (𝓠 m) x).target ∩
      (extChartAt (𝓠 m) x).symm ⁻¹' (f ⁻¹' (chartAt (EuclideanQuadrant m) (f x)).source) := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    simp only [mem_preimage, extChartAt_to_inv x]
    exact mem_chart_source _ (f x)
  have hev : (extChartAt (𝓠 m) x).target ∩
      (extChartAt (𝓠 m) x).symm ⁻¹' (f ⁻¹' (chartAt (EuclideanQuadrant m) (f x)).source) ∈
      nhdsWithin (extChartAt (𝓠 m) x x) (range (𝓠 m)) :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin x)
      (nhdsWithin_le_nhds (extChartAt_preimage_mem_nhds
        (h.1.continuousAt.preimage_mem_nhds
          ((chartAt (EuclideanQuadrant m) (f x)).open_source.mem_nhds
            (mem_chart_source _ (f x))))))
  have hgW : ContDiffAt ℝ ∞ g (extChartAt (𝓠 m) x x) :=
    hg.contDiffAt (hW.mem_nhds (hmem _ hz0).2)
  exact hgW.contDiffWithinAt.congr_of_eventuallyEq
    (Filter.mem_of_superset hev fun z hz => (hmem z hz).1) (hmem _ hz0).1

/-- Non-instance: faces are matched label by label. On the half-line `ℝ₊` take the two
`⟨2⟩`-manifold structures `S₁ = ({0}, ∅)` and `S₂ = (∅, {0})` (one face, under the other label).
The identity of `ℝ₊` is a diffeomorphism of manifolds with corners, yet there is no
diffeomorphism of `⟨2⟩`-manifolds `S₁ → S₂`: it would carry `∂₀X = {0}` onto `∂₀Y = ∅`.
Catalogue: qt-def-diffeomorphism-of-n-manifolds. -/
theorem isEmpty_diffeomorph_halfLine_relabelledFaces :
    ∃ S₁ S₂ : ChartedSpace.JanichStructure (m := 1) (EuclideanQuadrant 1) 2,
      S₁.face 0 = {0} ∧ S₁.face 1 = ∅ ∧ S₂.face 0 = ∅ ∧ S₂.face 1 = {0} ∧
        Nonempty (_root_.Diffeomorph (𝓠 1) (𝓠 1) (EuclideanQuadrant 1) (EuclideanQuadrant 1) ∞) ∧
        IsEmpty (S₁.Diffeomorph S₂) := by
  have hF0 :
      ChartedSpace.IsFace (m := 1) (EuclideanQuadrant 1) ({0} : Set (EuclideanQuadrant 1)) :=
    ⟨{{0}}, by rw [HalfLinePrep.connectedFaces_halfLine], pairwiseDisjoint_singleton _ _,
      (sUnion_singleton _).symm⟩
  have hFe : ChartedSpace.IsFace (m := 1) (EuclideanQuadrant 1) (∅ : Set (EuclideanQuadrant 1)) :=
    ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩
  have mk : ∀ f : Fin 2 → Set (EuclideanQuadrant 1),
      (∀ i, ChartedSpace.IsFace (m := 1) (EuclideanQuadrant 1) (f i)) →
      f 0 ∪ f 1 = {0} → f 0 ∩ f 1 = ∅ →
      ∃ S : ChartedSpace.JanichStructure (m := 1) (EuclideanQuadrant 1) 2, S.face = f := by
    intro f hf hu hi
    refine ⟨ChartedSpace.JanichStructure.ofNotSubsetInter f
      HalfLinePrep.janichStructureHalfLine_prepWitness.encard_connectedFaces hf ?_ ?_, rfl⟩
    · rw [HalfLinePrep.boundary_halfLine, ← hu]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
    · intro i j hij F hF hsub
      rw [HalfLinePrep.connectedFaces_halfLine, mem_singleton_iff] at hF
      subst hF
      have h0 := hsub (mem_singleton (0 : EuclideanQuadrant 1))
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · have h' : (0 : EuclideanQuadrant 1) ∈ f 0 ∩ f 1 := h0
        rw [hi] at h'
        simp only [mem_empty_iff_false] at h'
      · have h' : (0 : EuclideanQuadrant 1) ∈ f 0 ∩ f 1 := ⟨h0.2, h0.1⟩
        rw [hi] at h'
        simp only [mem_empty_iff_false] at h'
      · exact hij rfl
  obtain ⟨S₁, hS₁⟩ :=
    mk ![{0}, ∅] (Fin.forall_fin_two.2 ⟨hF0, hFe⟩) (union_empty _) (inter_empty _)
  obtain ⟨S₂, hS₂⟩ :=
    mk ![∅, {0}] (Fin.forall_fin_two.2 ⟨hFe, hF0⟩) (empty_union _) (empty_inter _)
  refine ⟨S₁, S₂, by rw [hS₁]; rfl, by rw [hS₁]; rfl, by rw [hS₂]; rfl, by rw [hS₂]; rfl,
    ⟨Diffeomorph.refl (I := 𝓠 1) (M := EuclideanQuadrant 1) (n := ∞)⟩, ⟨fun e => ?_⟩⟩
  have h : ⇑e.toDiffeomorph '' ({0} : Set (EuclideanQuadrant 1)) = ∅ := by
    have h0 := e.image_face 0
    rw [hS₁, hS₂] at h0
    exact h0
  have h' : e.toDiffeomorph 0 ∈ ⇑e.toDiffeomorph '' ({0} : Set (EuclideanQuadrant 1)) :=
    mem_image_of_mem _ (mem_singleton 0)
  rw [h] at h'
  simp only [mem_empty_iff_false] at h'

/-- At the corner `0` of `ℝ^1_+` the tangent space is all of `ℝ^1`, not the inward half-line: the
inward tangent cone `C_0` is a proper subset of `T_0` (the outward vector `-e₁` lies in `T_0` and
not in `C_0`), and `C_0` spans `T_0` as a real vector space. Read as the inward half-space at a
boundary point, the tangent space would equal the cone.
Catalogue: qt-def-tangent-space. -/
theorem inwardTangentCone_ne_univ_span_eq_top_quadrant :
    inwardTangentCone (𝓠 1) (0 : EuclideanQuadrant 1) ≠
        (univ : Set (TangentSpace (𝓠 1) (0 : EuclideanQuadrant 1))) ∧
      Submodule.span ℝ (inwardTangentCone (𝓠 1) (0 : EuclideanQuadrant 1)) = ⊤ := by
  refine ⟨fun h => neg_single_not_mem_inwardTangentCone_quadrant (by rw [h]; exact mem_univ _),
    Submodule.eq_top_iff'.2 fun (v : EuclideanSpace ℝ (Fin 1)) => ?_⟩
  have hv : v = v 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span single_mem_inwardTangentCone_quadrant)

/-- At the corner `0` of `ℝ^n_+`, where all `n` coordinates vanish (a point of depth `n`), the
tangent space has real dimension `n`. The tangent space of the stratum through the point (a
point, of dimension `0`) or of a boundary face (dimension `n - 1`) would not.
Catalogue: qt-def-tangent-space. -/
theorem finrank_tangentSpace_quadrant_zero (n : ℕ) :
    Module.finrank ℝ (TangentSpace (𝓠 n) (0 : EuclideanQuadrant n)) = n :=
  finrank_euclideanSpace_fin

/-- A `(+)`-critical point is critical: the image of the inward cone misses `-1`. -/
theorem isConeCriticalPoint_of_isPlusCriticalPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {p : M}
    (h : IsPlusCriticalPoint I f p) : IsConeCriticalPoint I f p := fun hs => by
  obtain ⟨v, hv, hv'⟩ := hs (-1)
  have := h v hv
  rw [hv'] at this
  norm_num at this

/-- A `(-)`-critical point is critical: the image of the inward cone misses `1`. -/
theorem isConeCriticalPoint_of_isMinusCriticalPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {p : M}
    (h : IsMinusCriticalPoint I f p) : IsConeCriticalPoint I f p := fun hs => by
  obtain ⟨v, hv, hv'⟩ := hs 1
  have := h v hv
  rw [hv'] at this
  norm_num at this

/-- On `ℝ`, which has no boundary, a point is `(+)`-critical iff the derivative vanishes there. -/
theorem isPlusCriticalPoint_real_iff {f : ℝ → ℝ} {p : ℝ} :
    IsPlusCriticalPoint 𝓘(ℝ, ℝ) f p ↔ deriv f p = 0 := by
  unfold IsPlusCriticalPoint
  rw [inwardTangentCone_real]
  constructor
  · intro h
    have h1 := h (1 : ℝ) trivial
    have h2 := h (-1 : ℝ) trivial
    rw [mfderiv_real_apply] at h1 h2
    have h1' : (0 : ℝ) ≤ deriv f p * 1 := h1
    have h2' : (0 : ℝ) ≤ deriv f p * (-1) := h2
    linarith
  · intro hd v _
    have h0 : deriv f p * (show ℝ from v) = 0 := by rw [hd]; exact zero_mul (M₀ := ℝ) _
    exact le_of_eq (h0.symm.trans (mfderiv_real_apply f p v).symm)

/-- On `ℝ` a point is `(-)`-critical iff the derivative vanishes there. -/
theorem isMinusCriticalPoint_real_iff {f : ℝ → ℝ} {p : ℝ} :
    IsMinusCriticalPoint 𝓘(ℝ, ℝ) f p ↔ deriv f p = 0 := by
  unfold IsMinusCriticalPoint
  rw [inwardTangentCone_real]
  constructor
  · intro h
    have h1 := h (1 : ℝ) trivial
    have h2 := h (-1 : ℝ) trivial
    rw [mfderiv_real_apply] at h1 h2
    have h1' : deriv f p * 1 ≤ (0 : ℝ) := h1
    have h2' : deriv f p * (-1) ≤ (0 : ℝ) := h2
    linarith
  · intro hd v _
    have h0 : deriv f p * (show ℝ from v) = 0 := by rw [hd]; exact zero_mul (M₀ := ℝ) _
    exact le_of_eq ((mfderiv_real_apply f p v).trans h0)

/-- The identity of `ℝ` is neither `(+)`-critical nor `(-)`-critical anywhere. -/
theorem not_isPlusCriticalPoint_id (p : ℝ) :
    ¬IsPlusCriticalPoint 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p ∧ ¬IsMinusCriticalPoint 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p := by
  rw [isPlusCriticalPoint_real_iff, isMinusCriticalPoint_real_iff]
  simp

/-- The function `x ↦ x²` on `ℝ` is critical, `(+)`-critical and `(-)`-critical exactly at `0`. -/
theorem critical_sq_iff (p : ℝ) :
    (IsConeCriticalPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) p ↔ p = 0) ∧
      (IsPlusCriticalPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) p ↔ p = 0) ∧
      (IsMinusCriticalPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) p ↔ p = 0) := by
  rw [isConeCriticalPoint_real_iff, isPlusCriticalPoint_real_iff, isMinusCriticalPoint_real_iff,
    deriv_sq]
  simp

/-- The function `x ↦ -x₁` of `ℝ^1_+`. -/
def negCoord (x : EuclideanQuadrant 1) : ℝ := -x.1 0

/-- `d(-x₁)` at the corner `0` of `ℝ^1_+` is minus the coordinate projection. -/
theorem mfderiv_negCoord_apply (v : EuclideanSpace ℝ (Fin 1)) :
    @Eq ℝ (mfderiv (𝓠 1) 𝓘(ℝ, ℝ) negCoord 0 v) (-c₁ v) := by
  have h : mfderiv (𝓠 1) 𝓘(ℝ, ℝ) negCoord 0 = -EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    apply HasMFDerivAt.mfderiv
    refine ⟨(((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).neg).continuousAt, ?_⟩
    refine HasFDerivWithinAt.congr'
      (HasFDerivAt.hasFDerivWithinAt (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt)
      (fun y hy => ?_) (mem_range_self (0 : EuclideanQuadrant 1))
    show -c₁ ((𝓠 1) ((𝓠 1).symm y)) = -c₁ y
    rw [(𝓠 1).right_inv hy]
  rw [h]
  rfl

/-- `x ↦ -x₁` is `(-)`-critical at the corner `0` of `ℝ^1_+`: it decreases inwards, and
`df_0(C_0) = (-∞, 0]`. -/
theorem isMinusCriticalPoint_negCoord : IsMinusCriticalPoint (𝓠 1) negCoord 0 := by
  intro v hv
  have h := inwardTangentCone_quadrant_subset v hv
  exact le_of_eq_of_le (mfderiv_negCoord_apply v) (by linarith)

/-- `x ↦ -x₁` is not `(+)`-critical at the corner `0` of `ℝ^1_+`. -/
theorem not_isPlusCriticalPoint_negCoord : ¬IsPlusCriticalPoint (𝓠 1) negCoord 0 := fun h => by
  have h1 := (h _ single_mem_inwardTangentCone_quadrant).trans_eq (mfderiv_negCoord_apply _)
  simp [c₁] at h1
  linarith

end CriticalPointSanity

namespace CriticalPointSanity

/-- A continuous linear functional on a real topological vector space is either onto or zero. -/
theorem not_surjective_iff_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : E →L[ℝ] ℝ) : ¬Function.Surjective L ↔ L = 0 := by
  constructor
  · intro h
    by_contra hL
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra hv
      exact hL (ContinuousLinearMap.ext fun v => not_not.1 fun hv' => hv ⟨v, hv'⟩)
    exact h fun r => ⟨(r / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  · rintro rfl hs
    obtain ⟨v, hv⟩ := hs 1
    exact zero_ne_one hv

/-- The source's form: `c` is a critical value of `f` exactly when `c = f b` for a point `b` at
which the differential `df_b : T_b M → ℝ` is the zero map. -/
theorem mem_criticalValues_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (f : M → ℝ) (c : ℝ) :
    c ∈ criticalValues I f ↔ ∃ b, mfderiv I 𝓘(ℝ, ℝ) f b = 0 ∧ f b = c := by
  unfold criticalValues criticalSet
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, (not_surjective_iff_eq_zero (E := E) (mfderiv I 𝓘(ℝ, ℝ) f b)).1 hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, (not_surjective_iff_eq_zero (E := E) (mfderiv I 𝓘(ℝ, ℝ) f b)).2 hb, rfl⟩

/-- On a normed space the notion is the usual one: the critical values of `f : E → ℝ` are the
values at the points where the Fréchet derivative vanishes. -/
theorem criticalValues_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : criticalValues 𝓘(ℝ, E) f = {c | ∃ x, fderiv ℝ f x = 0 ∧ f x = c} := by
  ext c
  rw [mem_criticalValues_iff]
  simp only [mfderiv_eq_fderiv]
  rfl

/-- Adding a constant to the function shifts its critical values by that constant. -/
theorem criticalValues_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a : ℝ) :
    criticalValues 𝓘(ℝ, E) (fun x => f x + a) = (fun c => c + a) '' criticalValues 𝓘(ℝ, E) f := by
  ext c
  simp only [criticalValues_normedSpace, mem_image, mem_ofPred_eq, fderiv_add_const]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- On any manifold, the critical values of `-f` are the negatives of those of `f`. -/
theorem criticalValues_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (f : M → ℝ) :
    criticalValues I (fun x => -f x) = Neg.neg '' criticalValues I f := by
  have key : ∀ A B : E →L[ℝ] ℝ, A = -B → (A = 0 ↔ B = 0) := fun A B hAB => by
    rw [hAB, neg_eq_zero]
  have h : ∀ b, mfderiv I 𝓘(ℝ, ℝ) (fun x => -f x) b = 0 ↔ mfderiv I 𝓘(ℝ, ℝ) f b = 0 :=
    fun b => key _ _ mfderiv_neg
  ext c
  constructor
  · intro hc
    obtain ⟨b, hb, rfl⟩ := (mem_criticalValues_iff I _ c).1 hc
    exact ⟨f b, (mem_criticalValues_iff I f (f b)).2 ⟨b, (h b).1 hb, rfl⟩, rfl⟩
  · rintro ⟨_, hc, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (mem_criticalValues_iff I f _).1 hc
    exact (mem_criticalValues_iff I _ _).2 ⟨b, (h b).2 hb, rfl⟩

/-- The value at a local extremum of a function on a normed space is a critical value. -/
theorem mem_criticalValues_of_isLocalExtr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : IsLocalExtr f x) : f x ∈ criticalValues 𝓘(ℝ, E) f := by
  rw [criticalValues_normedSpace]
  exact ⟨x, h.fderiv_eq_zero, rfl⟩

/-- `x³ - 3x` on `ℝ` has the two critical values `2` (at `-1`) and `-2` (at `1`). -/
theorem criticalValues_cubic :
    criticalValues 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3 - 3 * x) = {2, -2} := by
  have hd : ∀ x : ℝ, deriv (fun x : ℝ => x ^ 3 - 3 * x) x = 3 * x ^ 2 - 3 := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3 - 3 * x) (3 * x ^ 2 - 3 * 1) x :=
      (hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul 3)
    rw [h1.deriv, mul_one]
  ext c
  simp only [criticalValues, mem_image, mem_criticalSet_real_iff, hd, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x - 1) * (x + 1) = 0 := by linear_combination hx / 3
    rcases mul_eq_zero.1 hx' with h | h
    · right
      rw [sub_eq_zero.1 h]
      norm_num
    · left
      rw [eq_neg_of_add_eq_zero_left h]
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨-1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩

/-- The first coordinate of the plane `ℝ × ℝ` has no critical value: its differential is the
first projection at every point, which is not zero. It is nowhere injective, the plane having
dimension two, so the critical points are not the points where the differential fails to be
injective. -/
theorem criticalValues_fst :
    criticalValues 𝓘(ℝ, ℝ × ℝ) (Prod.fst : ℝ × ℝ → ℝ) = ∅ := by
  rw [criticalValues_normedSpace]
  refine eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨x, hx, -⟩ := hc
  rw [fderiv_fst] at hx
  have h10 : (ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 0) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hx
  exact one_ne_zero (α := ℝ) h10

/-- The boundary case: on the half line `ℝ^1_+` the coordinate has its minimum `0` at the
boundary point, where its differential is not zero; so `0` is not a critical value, although
the boundary point is critical for the inward tangent cone (`isConeCriticalPoint_coord`). -/
theorem zero_notMem_criticalValues_coord : (0 : ℝ) ∉ criticalValues (𝓠 1) coord := by
  rw [mem_criticalValues_iff]
  rintro ⟨b, hb, hb0⟩
  obtain rfl : b = 0 := (HalfLinePrep.halfLine_eq_zero_iff b).2 hb0
  have h : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (EuclideanSpace.single 0 1) =
      c₁ (EuclideanSpace.single 0 1) := hb ▸ mfderiv_coord_apply (EuclideanSpace.single 0 1)
  have h1 : c₁ (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp [c₁]
  exact zero_ne_one (α := ℝ) (h.trans h1)

/-- At the boundary point of the half line `ℝ^1_+` the differential of the squared coordinate
is zero, so its value `0` there is a critical value. -/
theorem zero_mem_criticalValues_coord_sq :
    (0 : ℝ) ∈ criticalValues (𝓠 1) (fun x : EuclideanQuadrant 1 => coord x ^ 2) := by
  rw [mem_criticalValues_iff]
  have h0 : coord 0 = 0 := rfl
  refine ⟨0, ?_, by rw [h0]; norm_num⟩
  apply HasMFDerivAt.mfderiv
  refine ⟨(((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2).continuousAt, ?_⟩
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => c₁ y ^ 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ((𝓠 1) (0 : EuclideanQuadrant 1)) := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      (x := (𝓠 1) (0 : EuclideanQuadrant 1))).pow 2
    have hp : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ((𝓠 1) (0 : EuclideanQuadrant 1)) = 0 := rfl
    refine h.congr_fderiv ?_
    rw [hp]
    simp
  refine HasFDerivWithinAt.congr' hg.hasFDerivWithinAt (fun y hy => ?_)
    (mem_range_self (0 : EuclideanQuadrant 1))
  show c₁ ((𝓠 1) ((𝓠 1).symm y)) ^ 2 = c₁ y ^ 2
  rw [(𝓠 1).right_inv hy]

end CriticalPointSanity

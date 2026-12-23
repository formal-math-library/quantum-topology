import Canon.Geometry.Manifold.Bordism.Embedded
import Canon.Geometry.Manifold.Bordism.Embedded.Widening.ExampleRegimeColim
import Canon.Lemmas.Manifold.CodimensionZero
import Canon.Lemmas.Manifold.ProperSubmanifoldEnds
import Canon.Lemmas.FurtherNotions.EmbeddedCut.Pieces
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Separation.Connected

universe u

open CategoryTheory Manifold Set Topology Simplicial
open scoped ContDiff

noncomputable section

namespace Manifold.EmbeddedBordismSanity

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} [NeZero n]

/-- The empty manifold lies in `Sub₀(V)` (degenerate case). -/
theorem empty_mem_closedSubmanifolds : (∅ : Set V) ∈ closedSubmanifolds V n := by
  have : IsEmpty (∅ : Set V) := ⟨fun x => notMem_empty _ x.2⟩
  let cs := ChartedSpace.empty (EuclideanSpace ℝ (Fin (n - 1))) (∅ : Set V)
  exact ⟨⟨isClosed_empty, empty_disjoint _, cs, IsManifold.empty _,
    ⟨V, inferInstance, inferInstance, fun x => isEmptyElim x⟩, IsEmbedding.subtypeVal⟩,
    isCompact_empty⟩

/-- For `n = 1` the point `ℝ⁰` is a closed `0`-submanifold of `ℝ⁰` (`pt ∈ Sub₀(ℝ⁰)`). -/
theorem univ_mem_closedSubmanifolds_zero :
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ∈ closedSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 := by
  let s : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 0)) := ⟨univ, isOpen_univ⟩
  exact ⟨⟨isClosed_univ, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
    (inferInstance : ChartedSpace _ s), (inferInstance : IsManifold (𝓡 0) ∞ s),
    IsSmoothEmbedding.of_opens s⟩,
    Set.Subsingleton.isCompact fun x _ y _ => PiLp.ext fun i => i.elim0⟩

/-- `ℝ` is a closed `1`-submanifold of itself but not compact, so `ℝ ∉ Sub₀(ℝ)` for `n = 2`. -/
theorem univ_not_mem_closedSubmanifolds : (univ : Set ℝ) ∉ closedSubmanifolds ℝ 2 :=
  fun h => noncompact_univ ℝ h.2

/-- The line `ℝ¹` is a smooth `1`-submanifold of itself without boundary, but it is not compact,
so it is not a closed manifold: `ℝ¹ ∉ Sub₀(ℝ¹)` for `n = 2`. -/
theorem univ_not_mem_closedSubmanifolds_euclidean :
    (univ : Set (EuclideanSpace ℝ (Fin 1))) ∉ closedSubmanifolds (EuclideanSpace ℝ (Fin 1)) 2 :=
  fun h => noncompact_univ (EuclideanSpace ℝ (Fin 1)) h.2

/-- `{∅}` is open and closed in `Sub₀(V)`: an ambient isotopy never creates or destroys points. -/
theorem isClopen_singleton_empty :
    IsClopen {(⟨∅, empty_mem_closedSubmanifolds⟩ : closedSubmanifolds V n)} := by
  have key : ∀ U : Set (closedSubmanifolds V n), (∀ A B : closedSubmanifolds V n,
      ((A : Set V) = ∅ ↔ (B : Set V) = ∅) → A ∈ U → B ∈ U) → IsOpen U := by
    intro U hU
    refine (isOpen_imageTopology_iff _ _).2 fun M _ _ _ _ => ?_
    rcases isEmpty_or_nonempty M with hM | hM
    all_goals
      refine isOpen_iff_forall_mem_open.2 fun f hf => ⟨univ, fun g _ => hU _ _ ?_ hf, isOpen_univ,
        mem_univ _⟩
      simp [range_eq_empty_iff]
  refine ⟨isOpen_compl_iff.1 (key _ fun A B hAB hA hB => hA ?_), key _ fun A B hAB hA => ?_⟩
  · rw [mem_singleton_iff] at hB ⊢; exact Subtype.ext (hAB.2 (congrArg Subtype.val hB))
  · rw [mem_singleton_iff] at hA ⊢; exact Subtype.ext (hAB.1 (congrArg Subtype.val hA))

/-- The empty cobordism lies in `Sub(V)` (degenerate case). -/
theorem empty_mem_properSubmanifolds : (∅ : Set (V × ℝ)) ∈ properSubmanifolds V n := by
  have : IsEmpty (∅ : Set (V × ℝ)) := ⟨fun x => notMem_empty _ x.2⟩
  let cs := ChartedSpace.empty (EuclideanHalfSpace n) (∅ : Set (V × ℝ))
  exact ⟨isCompact_empty, empty_subset _, cs, IsManifold.empty _,
    ⟨⟨V × ℝ, inferInstance, inferInstance, fun x => isEmptyElim x⟩, IsEmbedding.subtypeVal⟩,
    by rw [eq_empty_of_isEmpty ((𝓡∂ n).boundary _), image_empty, empty_inter]⟩

/-- For `V ≠ 0` the slab `V × [0, 1]` is not in `Sub(V)`: it is not compact (non-instance). -/
theorem slab_not_mem_properSubmanifolds [Nontrivial V] :
    slab V 0 1 ∉ properSubmanifolds V n := by
  intro h
  have e : Prod.fst '' slab V 0 1 = univ :=
    eq_univ_of_forall fun v => ⟨(v, 0), by simp [slab], rfl⟩
  exact noncompact_univ V (e ▸ h.1.image continuous_fst)

/-- The point cylinder `ℝ⁰ × [0, 1] ⊆ ℝ⁰ × ℝ` (`univ = {0}` in `ℝ⁰`). -/
abbrev pointCylinder : Set (EuclideanSpace ℝ (Fin 0) × ℝ) := univ ×ˢ Icc 0 1

/-- `ℝ⁰ × [0, 1] ≃ₜ [0, 1]`, `(0, s) ↦ s`. -/
def pointCylinderHomeomorph : pointCylinder ≃ₜ Icc (0 : ℝ) 1 where
  toFun p := ⟨p.1.2, p.2.2⟩
  invFun s := ⟨(0, s.1), mem_univ _, s.2⟩
  left_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The charts of Mathlib's `[0, 1]` (`EuclideanHalfSpace 1`), moved to `ℝ⁰ × [0, 1]`. -/
@[instance_reducible]
def pointCylinderChartedSpace : ChartedSpace (EuclideanHalfSpace 1) pointCylinder :=
  @ChartedSpace.comp _ _ (Icc (0 : ℝ) 1) _ pointCylinder _ _
    (pointCylinderHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp))

attribute [local instance] pointCylinderChartedSpace

/-- The chart of `ℝ⁰ × [0, 1]` at `z` is the chart of `[0, 1]` at its height. -/
theorem chartAt_pointCylinder (z : pointCylinder) : chartAt (EuclideanHalfSpace 1) z =
    pointCylinderHomeomorph.toOpenPartialHomeomorph ≫ₕ chartAt _ (pointCylinderHomeomorph z) :=
  rfl

/-- A chart of `ℝ⁰ × [0, 1]` is a chart of `[0, 1]` after the homeomorphism. -/
theorem exists_eq_of_mem_atlas_pointCylinder
    {e : OpenPartialHomeomorph pointCylinder (EuclideanHalfSpace 1)}
    (he : e ∈ atlas (EuclideanHalfSpace 1) pointCylinder) :
    ∃ c ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1),
      e = pointCylinderHomeomorph.toOpenPartialHomeomorph ≫ₕ c := by
  obtain ⟨e₀, he₀, c, hc, rfl⟩ := he
  exact ⟨c, hc, by rw [show e₀ = pointCylinderHomeomorph.toOpenPartialHomeomorph from he₀]⟩

/-- Transition maps of `ℝ⁰ × [0, 1]` are those of `[0, 1]`. -/
theorem symm_trans_pointCylinder
    (c c' : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (EuclideanHalfSpace 1)) :
    (pointCylinderHomeomorph.toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ
      (pointCylinderHomeomorph.toOpenPartialHomeomorph ≫ₕ c') = c.symm ≫ₕ c' := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc pointCylinderHomeomorph.toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

/-- `ℝ⁰ × [0, 1]` is a smooth manifold with boundary, like `[0, 1]`. -/
theorem isManifold_pointCylinder : IsManifold (𝓡∂ 1) ∞ pointCylinder := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨c, hc, rfl⟩ := exists_eq_of_mem_atlas_pointCylinder he
  obtain ⟨c', hc', rfl⟩ := exists_eq_of_mem_atlas_pointCylinder he'
  rw [symm_trans_pointCylinder]
  exact (mem_groupoid_of_pregroupoid.mp
    (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ 1)) hc hc')).1

attribute [local instance] isManifold_pointCylinder

/-- The reflection `(v, s) ↦ (-v, 1 - s)` of `ℝ⁰ × ℝ`, a chart at the top of the cylinder. -/
def pointCylinderReflection :
    (EuclideanSpace ℝ (Fin 0) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 0) × ℝ) where
  toFun p := (-p.1, 1 - p.2)
  invFun p := (-p.1, 1 - p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem pointCylinderReflection_mem_maximalAtlas :
    pointCylinderReflection.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ℝ) ∞
        (EuclideanSpace ℝ (Fin 0) × ℝ) := by
  have : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 0) × ℝ => (-p.1, 1 - p.2) := by fun_prop
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ this.contMDiff.contMDiffOn
    this.contMDiff.contMDiffOn

/-- `ℝ¹ × Unit ≃L ℝ⁰ × ℝ`, `(u, ∗) ↦ (0, u₀)`. -/
def pointCylinderEquiv :
    (EuclideanSpace ℝ (Fin 1) × Unit) ≃L[ℝ] (EuclideanSpace ℝ (Fin 0) × ℝ) :=
  ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) Unit).trans
    (PiLp.equivOfUnique 2 ℝ (fun (_ : Fin 1) ↦ ℝ))).trans
    (ContinuousLinearEquiv.uniqueProd ℝ ℝ (EuclideanSpace ℝ (Fin 0))).symm

/-- The inclusion `ℝ⁰ × [0, 1] → ℝ⁰ × ℝ` is an immersion (the charts of Mathlib's
`isImmersionOfComplement_subtypeVal_Icc`, moved along `ℝ⁰ × [0, 1] ≃ₜ [0, 1]`). -/
theorem isImmersionOfComplement_pointCylinder : IsImmersionOfComplement Unit (𝓡∂ 1)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ℝ) ∞
      (Subtype.val : pointCylinder → EuclideanSpace ℝ (Fin 0) × ℝ) := by
  intro z
  by_cases hz : (z.1.2 : ℝ) < 1
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
      pointCylinderEquiv (chartAt (EuclideanHalfSpace 1) z) (OpenPartialHomeomorph.refl _)
      (mem_chart_source _ z) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas (H := EuclideanSpace ℝ (Fin 0) × ℝ) 0) ?_
    intro z' hz'
    rw [chartAt_pointCylinder,
      Icc_chartedSpaceChartAt_of_le_top (show (pointCylinderHomeomorph z).val < 1 from hz)]
      at hz' ⊢
    obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
        (𝓡∂ 1).symm z' ∈ (IccLeftChart (0 : ℝ) 1).target := by
      simpa using! hz'
    replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
      apply le_of_lt
      simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
        IccLeftChart] using! hu
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp [pointCylinderEquiv, pointCylinderHomeomorph, IccLeftChart_symm_apply_of_le hu,
      modelWithCornersEuclideanHalfSpace_symm_apply, u.property]
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
      pointCylinderEquiv (chartAt (EuclideanHalfSpace 1) z)
      pointCylinderReflection.toOpenPartialHomeomorph (mem_chart_source _ z) (mem_univ _)
      (IsManifold.chart_mem_maximalAtlas _) pointCylinderReflection_mem_maximalAtlas ?_
    intro z' hz'
    rw [chartAt_pointCylinder, Icc_chartedSpaceChartAt_of_top_le
      (show 1 ≤ (pointCylinderHomeomorph z).val from not_lt.1 hz)] at hz' ⊢
    obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
        (𝓡∂ 1).symm z' ∈ (IccRightChart (0 : ℝ) 1).target := by
      simpa using! hz'
    replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
      apply le_of_lt
      simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
        IccRightChart] using! hu
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp [pointCylinderEquiv, pointCylinderHomeomorph, pointCylinderReflection,
      IccRightChart_symm_apply_of_le hu, modelWithCornersEuclideanHalfSpace_symm_apply, u.property]

/-- A nonempty member of `Sub(V)`: for `n = 1` the point cylinder `ℝ⁰ × [0, 1]` lies in
`Sub(ℝ⁰)`, with manifold boundary the two ends `ℝ⁰ × {0, 1}` (Mathlib's `Icc` half-space
manifold, `boundary_Icc`). -/
theorem pointCylinder_mem_properSubmanifolds :
    pointCylinder ∈ properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 := by
  refine ⟨isCompact_univ.prod isCompact_Icc, fun p hp => hp.2, pointCylinderChartedSpace,
    isManifold_pointCylinder,
    ⟨isImmersionOfComplement_pointCylinder.isImmersion, IsEmbedding.subtypeVal⟩, ?_⟩
  rw [show (𝓡∂ 1).boundary pointCylinder =
    pointCylinderHomeomorph ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) from rfl, boundary_Icc]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.2, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl (congrArg Subtype.val hp)
    · exact Or.inr (congrArg Subtype.val hp)
  · rintro ⟨hS, h⟩
    refine ⟨⟨q, hS⟩, ?_, rfl⟩
    rcases h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- The empty chain `(t; ∅)`, `t` strictly increasing, is a simplex of `SemiCob(n)^V`. -/
theorem isSemiCob_empty {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : StrictMono t) :
    IsSemiCob V n t ∅ :=
  ⟨ht, empty_subset _, fun _ => by simpa using empty_mem_closedSubmanifolds, fun _ _ _ =>
    ⟨by simpa [rescale] using empty_mem_properSubmanifolds,
      fun _ _ _ _ hx => (notMem_empty _ hx.1).elim⟩⟩

/-- A repeated level is not allowed: `(c, c; M) ∉ SemiCob(n)^V_1` (non-instance). -/
theorem not_isSemiCob_of_eq (c : ℝ) (M : Set (V × ℝ)) : ¬ IsSemiCob V n ![c, c] M :=
  fun h => lt_irrefl c (h.1 (show (0 : Fin 2) < 1 by decide))

/-- `SemiCob(n)^V_0 ≅ ℝ × Sub₀(V)`: a `0`-simplex is `N × {t₀}` with `N ∈ Sub₀(V)`. -/
theorem isSemiCob_zero_iff (t : Fin 1 → ℝ) (M : Set (V × ℝ)) :
    IsSemiCob V n t M ↔
      M = {v | (v, t 0) ∈ M} ×ˢ {t 0} ∧ {v | (v, t 0) ∈ M} ∈ closedSubmanifolds V n := by
  constructor
  · rintro ⟨-, hsub, hs, -⟩
    refine ⟨?_, hs 0⟩
    ext ⟨a, b⟩
    constructor
    · intro hp
      have h2 : b = t 0 := le_antisymm (hsub hp).2 (hsub hp).1
      subst h2; exact ⟨hp, rfl⟩
    · rintro ⟨hp, h2⟩
      rw [mem_singleton_iff] at h2; subst h2; exact hp
  · rintro ⟨hM, hs⟩
    refine ⟨fun i j h => absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl j),
      fun p hp => ?_, fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0],
      fun i j h => absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl j)⟩
    rw [hM] at hp
    have h2 : p.2 = t 0 := hp.2
    exact mem_Icc.2 ⟨h2.ge, h2.le⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The slice of `N × {c}` at height `c` is `N`. -/
theorem slice_prod_singleton (N : Set V) (c : ℝ) : {v | (v, c) ∈ N ×ˢ ({c} : Set ℝ)} = N :=
  ext fun _ => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- A subbasic open set of slice type depends only on the slice. -/
theorem exists_mem_congr {α : Type*} {S : Set α} {G : Set S} {A B : α} (e : A = B) :
    (∃ h : A ∈ S, (⟨A, h⟩ : S) ∈ G) ↔ ∃ h : B ∈ S, (⟨B, h⟩ : S) ∈ G := by
  subst e; rfl

/-- The homeomorphism `SemiCob(n)^V_0 ≃ₜ ℝ × Sub₀(V)`, `(t₀; M) ↦ (t₀, M ∩ V × {t₀})`, with
inverse `(t₀, N) ↦ (t₀; N × {t₀})`. -/
def semiCobZeroHomeomorph : SemiCob V n 0 ≃ₜ ℝ × closedSubmanifolds V n where
  toFun x := (x.1.1 0, ⟨_, x.2.2.2.1 0⟩)
  invFun p := ⟨(fun _ => p.1, (p.2 : Set V) ×ˢ {p.1}), (isSemiCob_zero_iff _ _).2
    ⟨by rw [slice_prod_singleton], by rw [slice_prod_singleton]; exact p.2.2⟩⟩
  left_inv x := Subtype.ext (Prod.ext (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0])
    ((isSemiCob_zero_iff _ _).1 x.2).1.symm)
  right_inv p := Prod.ext rfl (Subtype.ext (slice_prod_singleton _ _))
  continuous_toFun := by
    let _ : TopologicalSpace ((Fin 1 → ℝ) × Set (V × ℝ)) :=
      TopologicalSpace.generateFrom (slabGenerators V n 0)
    have hv : Continuous fun x : SemiCob V n 0 => x.1 := continuous_induced_dom
    refine Continuous.prodMk ((continuous_apply 0).comp (continuous_def.2 fun O hO =>
      (TopologicalSpace.isOpen_generateFrom_of_mem (g := slabGenerators V n 0)
        (Or.inl (Or.inl ⟨O, hO, rfl⟩))).preimage hv)) (continuous_def.2 fun G hG => ?_)
    convert (TopologicalSpace.isOpen_generateFrom_of_mem (g := slabGenerators V n 0)
      (Or.inl (Or.inr ⟨0, G, hG, rfl⟩))).preimage hv using 1
    ext x
    exact ⟨fun h => ⟨x.2.2.2.1 0, h⟩, fun ⟨_, h⟩ => h⟩
  continuous_invFun := by
    let _ : TopologicalSpace ((Fin 1 → ℝ) × Set (V × ℝ)) :=
      TopologicalSpace.generateFrom (slabGenerators V n 0)
    refine continuous_induced_rng.2 (continuous_generateFrom_iff.2 ?_)
    rintro U ((⟨O, hO, rfl⟩ | ⟨i, G, hG, rfl⟩) | ⟨i, j, G, hG, rfl⟩)
    · exact hO.preimage (continuous_pi fun _ => continuous_fst)
    · convert continuous_snd.isOpen_preimage G hG using 1
      ext p
      exact (exists_mem_congr (slice_prod_singleton _ _)).trans
        ⟨fun ⟨_, h⟩ => h, fun h => ⟨p.2.2, h⟩⟩
    · convert isOpen_empty using 1
      ext p
      simp [Subsingleton.elim (α := Fin 1) i j]

/-- Test (Definition 2.2.3): `SemiCob(n)^V_0 ≅ ℝ × Sub₀(V)` as spaces, through
`(t₀; M) ↦ (t₀, M ∩ V × {t₀})`. -/
theorem exists_homeomorph_semiCob_zero :
    ∃ e : (semiCob V n).obj (Opposite.op ⦋0⦌ₛ) ≃ₜ ℝ × closedSubmanifolds V n, ∀ x,
      (e x).1 = (Subtype.val x).1 0 ∧
        ((e x).2 : Set V) = {v | (v, (Subtype.val x).1 0) ∈ (Subtype.val x).2} :=
  ⟨semiCobZeroHomeomorph, fun _ => ⟨rfl, rfl⟩⟩

/-- The arc `{(x, x²) : x ∈ [0, 1]}` is not a `1`-simplex `(0 < 1; M)` of `SemiCob(1)^ℝ`: it is
tangent to `ℝ × {0}` at the origin, so it is not transverse to the end level `t₀ = 0`
(non-instance; every other clause of Definition 2.2.3 holds for it). -/
theorem not_isSemiCob_parabola :
    ¬ IsSemiCob ℝ 1 ![0, 1] ({p | p.1 ∈ Icc 0 1 ∧ p.2 = p.1 ^ 2} : Set (ℝ × ℝ)) := by
  intro h
  obtain ⟨γ, hγ, h0, hev, hne⟩ := (h.2.2.2 0 1 (by decide)).2 0 le_rfl (by decide) (0, 0)
    ⟨⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩, by simp [slab]⟩ rfl
  have hd : HasDerivAt γ (deriv γ 0) 0 := ((hγ.differentiable (by simp)) 0).hasDerivAt
  have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0 hd
  have hsnd := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0 hd
  have hsq := ((hfst.pow 2).hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq
    (hev.mono fun s hs => hs.1.2) (by simp [h0])
  have e := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hsnd.hasDerivWithinAt hsq
  exact hne (by simpa [h0] using e)

/-- Test (p. 36, the cylinder `N × [0, 1]` on `N ∈ Sub₀(V)`): for `n = 1` the point cylinder
`ℝ⁰ × [0, 1]` is a nonempty `1`-simplex `(0 < 1; ℝ⁰ × [0, 1])` of `SemiCob(1)^{ℝ⁰}`, transverse to
both end levels through the curves `s ↦ (0, s)` and `s ↦ (0, 1 - s)`. -/
theorem isSemiCob_pointCylinder :
    IsSemiCob (EuclideanSpace ℝ (Fin 0)) 1 ![0, 1] pointCylinder := by
  have hcut : pointCylinder ∩ slab (EuclideanSpace ℝ (Fin 0)) 0 1 = pointCylinder :=
    inter_eq_left.2 fun p hp => hp.2
  refine ⟨fun i j h => ?_, fun p hp => hp.2, fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have e : {v | (v, (![0, 1] : Fin 2 → ℝ) i) ∈ pointCylinder} = univ := by
      fin_cases i <;> simp [pointCylinder]
    rw [e]; exact univ_mem_closedSubmanifolds_zero
  fin_cases i <;> fin_cases j <;> simp at h
  refine ⟨?_, fun l _ _ => ?_⟩
  · convert pointCylinder_mem_properSubmanifolds using 1
    ext ⟨v, s⟩; simp [rescale, slab, pointCylinder]
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hcut]
  fin_cases l
  · rintro x - hx
    have hd : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) (hasDerivAt_id (0 : ℝ))
    refine ⟨fun s => (x.1, s), by fun_prop, Prod.ext rfl hx.symm, ?_, by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    exact ⟨mem_univ _, hs.1, hs.2.le⟩
  · rintro x - hx
    have hd : HasDerivAt (fun s : ℝ => (x.1, 1 - s)) ((0 : EuclideanSpace ℝ (Fin 0)), (-1 : ℝ))
        0 := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    refine ⟨fun s => (x.1, 1 - s), by fun_prop, Prod.ext rfl (by simp [hx]), ?_,
      by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    exact ⟨mem_univ _, by linarith [hs.2], by linarith [hs.1]⟩

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The empty chain lies in `SemiCob(n)_k` (through `V = 0`). -/
theorem exists_semiCobColim_empty {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : StrictMono t) :
    ∃ p : SemiCobColim W n k, p.1 = (t, ∅) :=
  ⟨⟨(t, ∅), ⊥, inferInstance, ⟨(t, ∅), isSemiCob_empty ht⟩, Prod.ext rfl (image_empty _)⟩, rfl⟩

/-- The times `t` of a simplex of `SemiCob(n)_k` depend continuously on it: the colimit topology
is the final one of the inclusions, each of which has continuous `t`. -/
theorem continuous_semiCobColim_time {k : ℕ} : Continuous fun p : SemiCobColim W n k => p.1.1 :=
  continuous_iSup_dom.2 fun V => continuous_coinduced_dom.2 <| continuous_def.2 fun O hO => by
    have : @IsOpen _ (TopologicalSpace.generateFrom (slabGenerators V.1 n k))
        (Prod.fst ⁻¹' O : Set ((Fin (k + 1) → ℝ) × Set (V.1 × ℝ))) :=
      TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl (Or.inl ⟨O, hO, rfl⟩))
    exact isOpen_induced (t := TopologicalSpace.generateFrom (slabGenerators V.1 n k)) this

instance : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty

/-- `BDiff(∅)` is a point: the only submanifold diffeomorphic to `∅` is `∅` (degenerate case). -/
theorem classifyingSpaceDiff_empty (hW : ¬ FiniteDimensional ℝ W) :
    classifyingSpaceDiff W 𝓘(ℝ, ℝ) Empty hW = {∅} := by
  ext N
  constructor
  · rintro ⟨V, -, N', ⟨e, -, rfl⟩, rfl⟩
    simp [range_eq_empty]
  · rintro rfl
    exact ⟨⊥, inferInstance, ∅, ⟨isEmptyElim, ⟨⟨(⊥ : Submodule ℝ W), inferInstance, inferInstance,
      fun x => isEmptyElim x⟩, IsEmbedding.of_subsingleton _⟩, (range_eq_empty _).symm⟩,
      (image_empty _).symm⟩

/-- `∅ ∉ BDiff(M)` for `M ≠ ∅`: each point of `BDiff(M)` is a copy of `M` (non-instance). -/
theorem empty_not_mem_classifyingSpaceDiff {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    (hW : ¬ FiniteDimensional ℝ W) : ∅ ∉ classifyingSpaceDiff W I M hW := by
  rintro ⟨V, -, N', ⟨e, -, rfl⟩, h⟩
  obtain ⟨m⟩ := ‹Nonempty M›
  exact notMem_empty _ (h ▸ ⟨e m, mem_range_self m, rfl⟩ : ((e m : V) : W) ∈ (∅ : Set W))


end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} [NeZero n]

/-- Every simplex `(t; M)` of `SemiCob(n)^V_k` with `k ≥ 1` has the printed form: the levels
increase strictly, the whole of `M`, rescaled from `V × [t₀, t_k]` to `V × [0, 1]`, lies in
`Sub(V)`, and `M` is transverse to every level `V × {tᵢ}`. The piece from the first level to the
last is `M` itself, since `M` lies in that slab. For `k = 0` the printed form is
`isSemiCob_zero_iff`.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem IsSemiCob.printed {m : ℕ} {t : Fin (m + 1 + 1) → ℝ} {M : Set (V × ℝ)}
    (h : IsSemiCob V n t M) :
    StrictMono t ∧ rescale V (t 0) (t (Fin.last _)) M ∈ properSubmanifolds V n ∧
      ∀ i, IsTransverseAt V M (t i) := by
  have hp := h.2.2.2 0 (Fin.last _) Fin.last_pos
  rw [inter_eq_left.2 h.2.1] at hp
  exact ⟨h.1, hp.1, fun i => hp.2 i (Fin.zero_le i) (Fin.le_last i)⟩

/-- The point cylinder `ℝ⁰ × [0, 1]` at the levels `t = (0, 1)` has the printed form of a
`1`-simplex of `SemiCob(1)^{ℝ⁰}`: the levels increase, the cylinder (already in `V × [0, 1]`, so
unchanged by the rescaling) lies in `Sub(ℝ⁰)`, and it is transverse to both of its end levels.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem printed_pointCylinder :
    StrictMono (![0, 1] : Fin 2 → ℝ) ∧
      rescale (EuclideanSpace ℝ (Fin 0)) 0 1 pointCylinder ∈
        properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 ∧
      ∀ i, IsTransverseAt (EuclideanSpace ℝ (Fin 0)) pointCylinder ((![0, 1] : Fin 2 → ℝ) i) :=
  IsSemiCob.printed isSemiCob_pointCylinder

/-- The level topology of `SemiCob(n)^V_{m+1}` is at least as fine as the one induced by the times
and the whole piece: `(t; M) ↦ (t, M rescaled to V × [0, 1])` is continuous into
`(Fin (m + 2) → ℝ) × Sub(V)`.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem continuous_semiCob_whole (m : ℕ) :
    Continuous fun x : SemiCob V n (m + 1) =>
      (x.1.1, (⟨_, (x.2.2.2.2 0 (Fin.last _) Fin.last_pos).1⟩ : properSubmanifolds V n)) := by
  let _ : TopologicalSpace ((Fin (m + 1 + 1) → ℝ) × Set (V × ℝ)) :=
    TopologicalSpace.generateFrom (slabGenerators V n (m + 1))
  have hv : Continuous fun x : SemiCob V n (m + 1) => x.1 := continuous_induced_dom
  refine Continuous.prodMk (continuous_def.2 fun O hO =>
    (TopologicalSpace.isOpen_generateFrom_of_mem (g := slabGenerators V n (m + 1))
      (Or.inl (Or.inl ⟨O, hO, rfl⟩))).preimage hv) (continuous_def.2 fun G hG => ?_)
  convert (TopologicalSpace.isOpen_generateFrom_of_mem (g := slabGenerators V n (m + 1))
    (Or.inr ⟨0, Fin.last _, G, hG, rfl⟩)).preimage hv using 1
  ext x
  exact ⟨fun h => ⟨x.2.1 Fin.last_pos, _, h⟩, fun ⟨_, _, h⟩ => h⟩

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The push `(t, M ⊆ V × ℝ) ↦ (t, M ⊆ W × ℝ)` along a subspace `V ⊆ W` is injective: the
inclusion of `V` is, and so is the image along it.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem pushPair_injective {V : Submodule ℝ W} {k : ℕ} :
    Function.Injective (pushPair W (V := V) (k := k)) := by
  intro p q h
  have h1 : (pushPair W p).1 = (pushPair W q).1 := congrArg Prod.fst h
  have h2 : (pushPair W p).2 = (pushPair W q).2 := congrArg Prod.snd h
  exact Prod.ext h1
    (image_injective.2 (Subtype.val_injective.prodMap Function.injective_id) h2)

/-- For `V ≤ V'` the push along `V` factors through the push to `V'`: pushing `(t, M)` first into
`V' × ℝ` and then into `W × ℝ` gives the push of `(t, M)` into `W × ℝ`.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem pushPair_factor {V V' : Submodule ℝ W} (h : V ≤ V') {k : ℕ}
    (p : (Fin (k + 1) → ℝ) × Set (V × ℝ)) :
    pushPair W (p.1, Prod.map (Submodule.inclusion h) id '' p.2) = pushPair W p := by
  refine Prod.ext rfl ?_
  show Prod.map Subtype.val id '' (Prod.map (Submodule.inclusion h) id '' p.2) =
    Prod.map Subtype.val id '' p.2
  rw [← image_comp]
  rfl

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

/-- The bottom face of the point cylinder `(0 < 1; ℝ⁰ × [0, 1])`, along `[0] ↪ [1]`, `0 ↦ 0`, is
the point `(0; ℝ⁰ × {0})`: the face map keeps the time `t₀ = 0` and cuts the cylinder at it.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem face_pointCylinder_bottom :
    (SemiCob.face (EuclideanSpace ℝ (Fin 0)) 1 (Fin.castSuccOrderEmb (n := 1))
      ⟨(![0, 1], pointCylinder), isSemiCob_pointCylinder⟩).1 =
        (fun _ => 0, univ ×ˢ {0}) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
  · show pointCylinder ∩ slab (EuclideanSpace ℝ (Fin 0)) 0 0 = univ ×ˢ {0}
    ext ⟨v, s⟩
    simp only [pointCylinder, slab, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Icc,
      mem_preimage, mem_singleton_iff]
    exact ⟨fun h => le_antisymm h.2.2 h.2.1,
      fun h => ⟨⟨h.ge, h.le.trans zero_le_one⟩, h.ge, h.le⟩⟩

/-- The open cylinder `ℝ⁰ × (0, 1)` is not in `Sub(ℝ⁰)` for `n = 1`, though it is a smooth
`1`-manifold inside `ℝ⁰ × [0, 1]` that misses both end levels: it is not compact (its heights
`(0, 1)` are not), so it is no compact bordism (non-instance).
Catalogue: qt-def-sub-v-compact-n-manifolds-properly-embedded-in-v-0-1. -/
theorem openCylinder_not_mem_properSubmanifolds :
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (0 : ℝ) 1 ∉
      properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 := by
  intro h
  have hc : IsCompact (Ioo (0 : ℝ) 1) := by
    have := h.1.image continuous_snd
    rwa [snd_image_prod univ_nonempty] at this
  have h1 := hc.sSup_mem (nonempty_Ioo.2 zero_lt_one)
  rw [csSup_Ioo zero_lt_one] at h1
  exact lt_irrefl _ h1.2

/-- Test for `Sub₀(V)`, for `n = 1` in the line `V = ℝ`: the point `{0}` is a compact closed
`0`-submanifold of `ℝ` (one chart onto `ℝ⁰`, immersed with complement `ℝ`), so it lies in
`Sub₀(ℝ)`; the integers `ℤ ⊆ ℝ` form a closed `0`-submanifold of `ℝ` (a closed discrete set) but
are not compact (not bounded above), so they do not. The empty family fails the first clause,
the family of all subsets the second, and so does a definition without the compactness clause,
which accepts `ℤ`.
Catalogue: qt-def-sub-0-v-closed-n-1-submanifolds-of-a-vector-space. -/
theorem closedSubmanifolds_line_point :
    ({0} : Set ℝ) ∈ closedSubmanifolds ℝ 1 ∧
      range ((↑) : ℤ → ℝ) ∉ closedSubmanifolds ℝ 1 := by
  refine ⟨?_, fun h => ?_⟩
  swap
  · obtain ⟨b, hb⟩ := h.2.bddAbove
    have h1 := hb ⟨⌈b⌉ + 1, rfl⟩
    push_cast at h1
    linarith [Int.le_ceil b]
  let e : ({0} : Set ℝ) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := fun x => Subtype.ext x.2.symm
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ({0} : Set ℝ) :=
    e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  have hM : IsManifold (𝓡 0) ∞ ({0} : Set ℝ) :=
    e.toOpenPartialHomeomorph.isManifold_singleton (by simp)
  refine ⟨⟨isClosed_singleton, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
    inferInstance, hM, ⟨?_, IsEmbedding.subtypeVal⟩⟩, isCompact_singleton⟩
  refine IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.uniqueProd ℝ ℝ (EuclideanSpace ℝ (Fin 0)))
    (chartAt (EuclideanSpace ℝ (Fin 0)) x) (OpenPartialHomeomorph.refl _)
    (mem_chart_source _ x) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas (H := ℝ) 0) ?_
  intro z _
  simp
  exact (e.symm z).2

/-- Test for `Sub(V)`, for `n = 1` over `V = ℝ⁰`: the cylinder `ℝ⁰ × [0, 1]` (an interval, with
manifold boundary its two ends) lies in `Sub(ℝ⁰)`; the taller cylinder `ℝ⁰ × [0, 2]` does not, since
it leaves `ℝ⁰ × [0, 1]`; the open cylinder `ℝ⁰ × (0, 1)` does not, since it is not compact. The
empty family fails the first clause, the family of all subsets the other two, a definition
without compactness accepts the open cylinder; the height copy is open.
Catalogue: qt-def-sub-v-compact-n-manifolds-properly-embedded-in-v-0-1. -/
theorem properSubmanifolds_pointCylinder :
    pointCylinder ∈ properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 ∧
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0 : ℝ) 2 ∉
        properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 ∧
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (0 : ℝ) 1 ∉
        properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 := by
  refine ⟨pointCylinder_mem_properSubmanifolds, fun h => ?_,
    openCylinder_not_mem_properSubmanifolds⟩
  have h2 := h.2.1 (show ((0 : EuclideanSpace ℝ (Fin 0)), (2 : ℝ)) ∈
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0 : ℝ) 2 from ⟨mem_univ _, by norm_num⟩)
  norm_num at h2

/-- Test for `M ⋔ V × {c}`, in the plane `V × ℝ = ℝ × ℝ` at the level `c = 0`: the vertical line
`{0} × ℝ` is transverse to it (the curve `s ↦ (0, s)` stays in the line and has vertical velocity
`1`); the horizontal line `ℝ × {0}` is not (a curve that stays in it for `s ≥ 0` has height `0`
there, so its one-sided vertical velocity at `0` vanishes). The always-true predicate fails the
second clause, the always-false one the first.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem isTransverseAt_vertical_horizontal :
    IsTransverseAt ℝ (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) 0 ∧
      ¬ IsTransverseAt ℝ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro x hx hx2
    have hd : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) (hasDerivAt_id (0 : ℝ))
    exact ⟨fun s => (x.1, s), by fun_prop, Prod.ext rfl hx2.symm,
      Filter.Eventually.of_forall fun _ => ⟨hx.1, mem_univ _⟩, by simp [hd.deriv]⟩
  · obtain ⟨γ, hγ, h0, hev, hne⟩ := h ((0 : ℝ), (0 : ℝ)) ⟨mem_univ _, rfl⟩ rfl
    have hd : HasDerivAt γ (deriv γ 0) 0 := ((hγ.differentiable (by simp)) 0).hasDerivAt
    have hsnd := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ 0)).comp_hasDerivAt 0 hd
    have hc : HasDerivWithinAt (Prod.snd ∘ γ) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun s hs => hs.2) (by simp [h0])
    exact hne (by simpa using (uniqueDiffWithinAt_Ici 0).eq_deriv _ hsnd.hasDerivWithinAt hc)

/-- Test for the slab `V × [a, b]`, in the plane at `[a, b] = [0, 1]`: the points `(3, 1/2)` and
`(3, 0)` lie in `ℝ × [0, 1]` (the end level included), the point `(3, 2)` does not. The empty set
fails the first clause, the whole plane the last.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem slab_line_unit :
    ((3 : ℝ), (1 / 2 : ℝ)) ∈ slab ℝ 0 1 ∧ ((3 : ℝ), (0 : ℝ)) ∈ slab ℝ 0 1 ∧
      ((3 : ℝ), (2 : ℝ)) ∉ slab ℝ 0 1 := by
  simp only [slab, mem_preimage, mem_Icc]
  norm_num

/-- Test for the rescaling `s ↦ a + (b - a) s`, at `[a, b] = [2, 4]` in the plane: the slab
`ℝ × [2, 4]` is moved onto `ℝ × [0, 1]` (a point `(v, s)` lies in the rescaled set iff
`2 + 2 s ∈ [2, 4]`, iff `s ∈ [0, 1]`). The identity would leave `ℝ × [2, 4]`, which is not
`ℝ × [0, 1]`; so would the empty set or the whole plane.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem rescale_slab_two_four : rescale ℝ 2 4 (slab ℝ 2 4) = slab ℝ 0 1 := by
  ext ⟨v, s⟩
  simp only [rescale, slab, mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Test for `SemiCob(n)^V_k` (Definition 2.2.3), for `n = 1`: the point `(0, 3)` of the plane
with the single level `t₀ = 3` is a `0`-simplex over `V = ℝ` (its slice is the point `{0}` of
`Sub₀(ℝ)`); the cylinder `ℝ⁰ × [0, 1]` with levels `0 < 1` is a `1`-simplex over `V = ℝ⁰`; the
arc `{(x, x²) : x ∈ [0, 1]}` with levels `0 < 1` is not a `1`-simplex over `ℝ`, being tangent to
the bottom level. The always-false predicate fails the first two clauses, the always-true one the
third, and so does a definition that asks no transversality at the end levels.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem isSemiCob_point_cylinder_parabola :
    IsSemiCob ℝ 1 ![3] {((0 : ℝ), (3 : ℝ))} ∧
      IsSemiCob (EuclideanSpace ℝ (Fin 0)) 1 ![0, 1] pointCylinder ∧
      ¬ IsSemiCob ℝ 1 ![0, 1] ({p | p.1 ∈ Icc 0 1 ∧ p.2 = p.1 ^ 2} : Set (ℝ × ℝ)) := by
  have e : {v | (v, (![3] : Fin 1 → ℝ) 0) ∈ (singleton ((0 : ℝ), (3 : ℝ)) : Set (ℝ × ℝ))} =
      {0} := by
    ext v; simp
  refine ⟨(isSemiCob_zero_iff _ _).2 ⟨?_, ?_⟩, isSemiCob_pointCylinder, not_isSemiCob_parabola⟩
  · rw [e]; simp
  · rw [e]; exact closedSubmanifolds_line_point.1

/-- Test for the subbasic open sets of `SemiCob(n)^V_0`, for `n = 1` over `V = ℝ`: the pairs
`(t₀; M)` with `t₀ > 0` form a generator (of time type); the pairs with `M = ∅` do not, since every
generator of level `0` is cut out by `t₀` and the slice at `t₀` alone, and `(0; ∅)` and
`(0; {(0, 1)})` have the same time and the same (empty) slice. The empty family fails the first
clause, the family of all sets the second.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem slabGenerators_line_time_not_empty :
    Prod.fst ⁻¹' ({t | 0 < t 0} : Set (Fin 1 → ℝ)) ∈ slabGenerators ℝ 1 0 ∧
      ({p | p.2 = ∅} : Set ((Fin 1 → ℝ) × Set (ℝ × ℝ))) ∉ slabGenerators ℝ 1 0 := by
  refine ⟨Or.inl (Or.inl ⟨_, isOpen_lt continuous_const (continuous_apply 0), rfl⟩), ?_⟩
  have ha : ((fun _ => 0, ∅) : (Fin 1 → ℝ) × Set (ℝ × ℝ)) ∈
      ({p | p.2 = ∅} : Set ((Fin 1 → ℝ) × Set (ℝ × ℝ))) := rfl
  have hb : ((fun _ => 0, singleton ((0 : ℝ), (1 : ℝ))) : (Fin 1 → ℝ) × Set (ℝ × ℝ)) ∉
      ({p | p.2 = ∅} : Set ((Fin 1 → ℝ) × Set (ℝ × ℝ))) := singleton_ne_empty _
  rintro ((⟨O, -, hU⟩ | ⟨i, G, -, hU⟩) | ⟨i, j, G, -, hU⟩)
  · rw [hU] at ha hb
    exact hb ha
  · rw [hU] at ha hb
    have e : {v | (v, (fun _ => (0 : ℝ)) i) ∈ (∅ : Set (ℝ × ℝ))} =
        {v | (v, (fun _ => (0 : ℝ)) i) ∈ (singleton ((0 : ℝ), (1 : ℝ)) : Set (ℝ × ℝ))} := by
      ext v; simp
    exact hb ((exists_mem_congr e).1 ha)
  · rw [hU] at ha
    exact lt_irrefl _ ha.1

/-- Test for the level `SemiCob(n)^V_k` (Definition 2.2.3), for `n = 1`, `k = 1`. Over `V = ℝ⁰`
the point cylinder `ℝ⁰ × [0, 1]` and the empty manifold, both with levels `0 < 1`, are two
`1`-simplices, and they differ: the point `(0, 0)` lies in the first and not in the second. Over
`V = ℝ` the arc `{(x, x²) : x ∈ [0, 1]}` with levels `0 < 1` is no `1`-simplex (it is tangent to
the bottom level). An empty level fails the first clause, a level with one point the third, and
the level of all pairs `(t; M)` the last.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem semiCobLevel_cylinder_ne_empty_not_parabola :
    (∃ x y : SemiCob (EuclideanSpace ℝ (Fin 0)) 1 1, x.1 = (![0, 1], pointCylinder) ∧
      y.1 = (![0, 1], ∅) ∧ x ≠ y) ∧
    ¬ ∃ z : SemiCob ℝ 1 1, z.1 = (![0, 1], {p | p.1 ∈ Icc 0 1 ∧ p.2 = p.1 ^ 2}) := by
  have hs : StrictMono (![0, 1] : Fin 2 → ℝ) := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨⟨⟨_, isSemiCob_pointCylinder⟩, ⟨_, isSemiCob_empty hs⟩, rfl, rfl, fun h => ?_⟩, ?_⟩
  · have h2 := congrArg (fun x : SemiCob (EuclideanSpace ℝ (Fin 0)) 1 1 => x.1.2) h
    have h0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈ pointCylinder :=
      ⟨mem_univ _, le_rfl, zero_le_one⟩
    simp only at h2
    rw [h2] at h0
    exact notMem_empty _ h0
  · rintro ⟨⟨⟨t, M⟩, h⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    exact not_isSemiCob_parabola h

/-- Test for the face `f^*(t; M) = (t ∘ f; M ∩ V × [t_{f 0}, t_{f k}])` of `SemiCob(n)^V`, for
`n = 1` over `V = ℝ⁰`: the face of the point cylinder `(0 < 1; ℝ⁰ × [0, 1])` along the top vertex
`[0] ↪ [1]`, `0 ↦ 1`, is the point `(1; ℝ⁰ × {1})`: its time is `t₁ = 1` and its manifold is the
cylinder cut at `[1, 1]`, which is `ℝ⁰ × [0, 1] ∩ ℝ⁰ × {1} = ℝ⁰ × {1}`. A face that
does not cut keeps the whole cylinder; a face that ignores `f` gives the bottom end `ℝ⁰ × {0}`.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem semiCobFace_pointCylinder_top :
    (SemiCob.face (EuclideanSpace ℝ (Fin 0)) 1 (Fin.succOrderEmb 1)
      ⟨(![0, 1], pointCylinder), isSemiCob_pointCylinder⟩).1 =
        (fun _ => 1, univ ×ˢ {1}) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
  · show pointCylinder ∩ slab (EuclideanSpace ℝ (Fin 0)) 1 1 = univ ×ˢ {1}
    ext ⟨v, s⟩
    simp only [pointCylinder, slab, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Icc,
      mem_preimage, mem_singleton_iff]
    exact ⟨fun h => le_antisymm h.2.2 h.2.1,
      fun h => ⟨⟨zero_le_one.trans h.ge, h.le⟩, h.ge, h.le⟩⟩

/-- Test for the semisimplicial space `SemiCob(n)^V_•`, for `n = 1` over `V = ℝ⁰`: its structure
map along the morphism `[0] → [1]` of the semisimplex category that picks the top vertex sends the
point cylinder `(0 < 1; ℝ⁰ × [0, 1])` to its top end `(1; ℝ⁰ × {1})`, the
face at the top vertex. A structure map that is not the restriction (no cut, or the bottom face
in place of the top one) gives `ℝ⁰ × [0, 1]` or `ℝ⁰ × {0}`.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
theorem semiCobMap_pointCylinder_top :
    ((semiCob (EuclideanSpace ℝ (Fin 0)) 1).map
      (SemiSimplexCategory.homEquiv.symm (Fin.succOrderEmb 1) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ).op
      (⟨(![0, 1], pointCylinder), isSemiCob_pointCylinder⟩ :
        SemiCob (EuclideanSpace ℝ (Fin 0)) 1 1)).1 =
        (fun _ => 1, univ ×ˢ {1}) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
  · show pointCylinder ∩ slab (EuclideanSpace ℝ (Fin 0)) 1 1 = univ ×ˢ {1}
    ext ⟨v, s⟩
    simp only [pointCylinder, slab, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Icc,
      mem_preimage, mem_singleton_iff]
    exact ⟨fun h => le_antisymm h.2.2 h.2.1,
      fun h => ⟨⟨zero_le_one.trans h.ge, h.le⟩, h.ge, h.le⟩⟩

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

/-- Over the first axis `V = ℝ × {0}` of the plane (the kernel of the second projection), for
`n = 1`, the point `((2, 0), 3)` of `V × ℝ` at the single time `3` is a `0`-simplex of
`SemiCob(1)^V`: its slice at the time `3` is the point `(2, 0)`, a compact `0`-submanifold of the
line `V` (one chart onto `ℝ⁰`, immersed with complement `V` through the translation by
`-(2, 0)`). -/
theorem exists_semiCob_axis_point :
    ∃ x : SemiCob (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) 1 0,
      x.1 = (![3], {q | (q.1 : ℝ × ℝ) = (2, 0) ∧ q.2 = 3}) := by
  have hv₀ : ((2 : ℝ), (0 : ℝ)) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := LinearMap.mem_ker.2 rfl
  let v₀ : LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := ⟨(2, 0), hv₀⟩
  have hN : ({v₀} : Set (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) ∈
      closedSubmanifolds (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) 1 := by
    let e : ({v₀} : Set (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨v₀, rfl⟩
        left_inv := fun x => Subtype.ext x.2.symm
        right_inv := fun _ => Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0))
        ({v₀} : Set (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) :=
      e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    have hM : IsManifold (𝓡 0) ∞ ({v₀} : Set (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) :=
      e.toOpenPartialHomeomorph.isManifold_singleton (by simp)
    refine ⟨⟨isClosed_singleton, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
      inferInstance, hM, ⟨?_, IsEmbedding.subtypeVal⟩⟩, isCompact_singleton⟩
    refine IsImmersionOfComplement.isImmersion (F := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))
      fun x => ?_
    refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
      (ContinuousLinearEquiv.uniqueProd ℝ (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))
        (EuclideanSpace ℝ (Fin 0)))
      (chartAt (EuclideanSpace ℝ (Fin 0)) x) (Homeomorph.addLeft (-v₀)).toOpenPartialHomeomorph
      (mem_chart_source _ x) (by simp [Homeomorph.addLeft]) (IsManifold.chart_mem_maximalAtlas _)
      ?_ ?_
    · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · have : ContDiff ℝ ∞ (fun y : LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) ↦ -v₀ + y) := by
          fun_prop
        simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ]
      · have : ContDiff ℝ ∞ (fun y : LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) ↦ v₀ + y) := by
          fun_prop
        simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ, Homeomorph.addLeft]
    intro z _
    have hz : ((e.symm z : ({v₀} : Set (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)))) :
        LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) = v₀ := (e.symm z).2
    simp [Homeomorph.addLeft]
    rw [hz, neg_add_cancel]
  have hslice : {v | (v, (![3] : Fin 1 → ℝ) 0) ∈
      ({q | (q.1 : ℝ × ℝ) = (2, 0) ∧ q.2 = 3} :
        Set (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) × ℝ))} = {v₀} := by
    ext v
    simp [v₀, Subtype.ext_iff]
  refine ⟨⟨(![3], {q | (q.1 : ℝ × ℝ) = (2, 0) ∧ q.2 = 3}),
    (isSemiCob_zero_iff _ _).2 ⟨?_, ?_⟩⟩, rfl⟩
  · rw [hslice]
    ext ⟨v, s⟩
    simp [v₀, Subtype.ext_iff]
  · rw [hslice]
    exact hN

/-- Over the first axis `V = ℝ × {0}` of the plane, for `n = 1`, the cylinder
`{(2, 0)} × [0, 1] ⊆ V × ℝ` with the times `0 < 1` is a `1`-simplex of `SemiCob(1)^V`: it is a
compact smooth `1`-manifold with boundary its two ends (the charts of `[0, 1]`, moved along
`((2, 0), s) ↦ s`), immersed with complement `V` (through the translation by `-((2, 0), 0)` at the
bottom and the reflection `(v, s) ↦ ((2, 0) - v, 1 - s)` at the top); its two slices are the point
`(2, 0)` of `V`, and it meets both end levels transversely along `s ↦ ((2, 0), s)` and
`s ↦ ((2, 0), 1 - s)`. -/
theorem exists_semiCob_axis_cylinder :
    ∃ x : SemiCob (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) 1 1,
      x.1 = (![0, 1], {q | (q.1 : ℝ × ℝ) = (2, 0) ∧ q.2 ∈ Icc 0 1}) := by
  obtain ⟨x₀, hx₀⟩ := exists_semiCob_axis_point
  have hN' := x₀.2.2.2.1 0
  rw [hx₀] at hN'
  set V := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) with hV
  have hv₀ : ((2 : ℝ), (0 : ℝ)) ∈ V := LinearMap.mem_ker.2 rfl
  let v₀ : V := ⟨(2, 0), hv₀⟩
  set A : Set (V × ℝ) := {q | (q.1 : ℝ × ℝ) = (2, 0) ∧ q.2 ∈ Icc 0 1} with hA
  have hN : ({v₀} : Set V) ∈ closedSubmanifolds V 1 := by
    convert hN' using 1
    ext v
    simp [v₀, Subtype.ext_iff]
  let hom : A ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := fun q => ⟨q.1.2, q.2.2⟩
      invFun := fun s => ⟨(v₀, s.1), rfl, s.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (Subtype.ext q.2.1.symm) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  let cs : ChartedSpace (EuclideanHalfSpace 1) A :=
    @ChartedSpace.comp _ _ (Icc (0 : ℝ) 1) _ A _ _
      (hom.toOpenPartialHomeomorph.singletonChartedSpace (by simp))
  have hM : IsManifold (𝓡∂ 1) ∞ A := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    obtain ⟨e₀, he₀, c, hc, rfl⟩ := he
    obtain ⟨e₀', he₀', c', hc', rfl⟩ := he'
    rw [show e₀ = hom.toOpenPartialHomeomorph from he₀,
      show e₀' = hom.toOpenPartialHomeomorph from he₀',
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc hom.toOpenPartialHomeomorph.symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.refl_trans]
    exact (mem_groupoid_of_pregroupoid.mp
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ 1)) hc hc')).1
  let eq : (EuclideanSpace ℝ (Fin 1) × V) ≃L[ℝ] V × ℝ :=
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) V).trans
      ((ContinuousLinearEquiv.refl ℝ V).prodCongr (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))
  let R : (V × ℝ) ≃ₜ (V × ℝ) :=
    { toFun := fun p => (v₀ - p.1, 1 - p.2)
      invFun := fun p => (v₀ - p.1, 1 - p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hRat : R.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, V × ℝ) ∞ (V × ℝ) := by
    have : ContDiff ℝ ∞ fun p : V × ℝ => (v₀ - p.1, 1 - p.2) := by fun_prop
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ this.contMDiff.contMDiffOn
      this.contMDiff.contMDiffOn
  have hTat : (Homeomorph.addLeft (-(v₀, (0 : ℝ)))).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, V × ℝ) ∞ (V × ℝ) := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have : ContDiff ℝ ∞ (fun y : V × ℝ ↦ -(v₀, (0 : ℝ)) + y) := by fun_prop
      simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ]
    · have : ContDiff ℝ ∞ (fun y : V × ℝ ↦ (v₀, (0 : ℝ)) + y) := by fun_prop
      simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ, Homeomorph.addLeft]
  have hI : IsImmersionOfComplement V (𝓡∂ 1) 𝓘(ℝ, V × ℝ) ∞ (Subtype.val : A → V × ℝ) := by
    intro z
    have hchart : chartAt (EuclideanHalfSpace 1) z =
        hom.toOpenPartialHomeomorph ≫ₕ chartAt _ (hom z) := rfl
    by_cases hz : (z.1.2 : ℝ) < 1
    · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
        eq (chartAt (EuclideanHalfSpace 1) z)
        (Homeomorph.addLeft (-(v₀, (0 : ℝ)))).toOpenPartialHomeomorph
        (mem_chart_source _ z) (by simp [Homeomorph.addLeft])
        (IsManifold.chart_mem_maximalAtlas _) hTat ?_
      intro z' hz'
      rw [hchart, Icc_chartedSpaceChartAt_of_le_top
        (show (hom z).val < 1 from hz)] at hz' ⊢
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccLeftChart (0 : ℝ) 1).target := by
        simpa using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
          IccLeftChart] using! hu
      refine Prod.ext ?_ ?_
      · simp [Homeomorph.addLeft, eq, hom, v₀]
      · simp [Homeomorph.addLeft, eq, hom, IccLeftChart_symm_apply_of_le hu,
          modelWithCornersEuclideanHalfSpace_symm_apply, u.property]
    · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
        eq (chartAt (EuclideanHalfSpace 1) z) R.toOpenPartialHomeomorph
        (mem_chart_source _ z) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _) hRat ?_
      intro z' hz'
      rw [hchart, Icc_chartedSpaceChartAt_of_top_le
        (show 1 ≤ (hom z).val from not_lt.1 hz)] at hz' ⊢
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccRightChart (0 : ℝ) 1).target := by
        simpa using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
          IccRightChart] using! hu
      refine Prod.ext ?_ ?_
      · simp [R, eq, hom, v₀]
      · simp [R, eq, hom, IccRightChart_symm_apply_of_le hu,
          modelWithCornersEuclideanHalfSpace_symm_apply, u.property]
  have hP : A ∈ properSubmanifolds V 1 := by
    refine ⟨isCompact_iff_compactSpace.2 hom.symm.compactSpace,
      fun p hp => hp.2, cs, hM, ⟨hI.isImmersion, IsEmbedding.subtypeVal⟩, ?_⟩
    rw [show (𝓡∂ 1).boundary A =
      hom ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) from rfl, boundary_Icc]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p.2, ?_⟩
      rcases hp with hp | hp
      · exact Or.inl (congrArg Subtype.val hp)
      · exact Or.inr (congrArg Subtype.val hp)
    · rintro ⟨hS, h⟩
      refine ⟨⟨q, hS⟩, ?_, rfl⟩
      rcases h with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  refine ⟨⟨(![0, 1], A), fun i j h => ?_, fun p hp => hp.2, fun i => ?_,
    fun i j h => ?_⟩, rfl⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have e : {v | (v, (![0, 1] : Fin 2 → ℝ) i) ∈ A} = {v₀} := by
      fin_cases i <;> ext v <;> simp [hA, v₀, Subtype.ext_iff]
    rw [e]
    exact hN
  fin_cases i <;> fin_cases j <;> simp at h
  refine ⟨?_, fun l _ _ => ?_⟩
  · convert hP using 1
    ext ⟨v, s⟩
    simp [rescale, slab, hA]
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  fin_cases l
  · rintro x hx hx2
    have hd : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : V), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) (hasDerivAt_id (0 : ℝ))
    refine ⟨fun s => (x.1, s), by fun_prop, Prod.ext rfl hx2.symm, ?_, by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    exact ⟨⟨hx.1.1, hs.1, hs.2.le⟩, hs.1, hs.2.le⟩
  · rintro x hx hx2
    have hd : HasDerivAt (fun s : ℝ => (x.1, 1 - s)) ((0 : V), (-1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    refine ⟨fun s => (x.1, 1 - s), by fun_prop, Prod.ext rfl (by simp [hx2]), ?_,
      by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have h2 : 1 - s ≤ 1 := by linarith [hs.1]
    exact ⟨⟨hx.1.1, h1, h2⟩, h1, h2⟩

/-- Test for `pushPair`, the push of a pair `(t, M ⊆ V × ℝ)` into `W × ℝ` along a subspace
`V ⊆ W`: in the plane `W = ℝ × ℝ`, with `V` the first axis `ℝ × {0}` (the kernel of the second
projection), the pair `(0 < 1; V × [0, 1])` goes to `(0 < 1; S)`, where `S` is the strip of the
points `((a, 0), s)` with `s ∈ [0, 1]`: a point of `V` is a point `(a, 0)` of
the plane. The times are kept; the empty set misses `((0, 0), 0)`; the whole of `W × ℝ`, or a push
along the second axis, holds `((0, 1), 0)`, which is not in `S`.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem pushPair_axis_strip :
    pushPair (ℝ × ℝ) (V := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))
        ((![0, 1], univ ×ˢ Icc 0 1) :
          (Fin 2 → ℝ) × Set (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) × ℝ)) =
      (![0, 1], ({q | q.1.2 = 0 ∧ q.2 ∈ Icc 0 1} : Set ((ℝ × ℝ) × ℝ))) := by
  refine Prod.ext rfl ?_
  ext ⟨⟨a, b⟩, s⟩
  constructor
  · rintro ⟨⟨v, r⟩, ⟨-, hr⟩, he⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hv : ((v : ℝ × ℝ)).2 = 0 := LinearMap.mem_ker.1 v.2
    rw [h1] at hv
    exact ⟨hv, h2 ▸ hr⟩
  · rintro ⟨hb, hs⟩
    exact ⟨(⟨(a, b), LinearMap.mem_ker.2 hb⟩, s), ⟨mem_univ _, hs⟩, rfl⟩

/-- Test for the cocone map `SemiCob(n)^V_k → SemiCob(n)_k` of a finite-dimensional `V ⊆ W`,
for `n = 1`, `k = 0`, in the plane `W = ℝ × ℝ` over its first axis `V = ℝ × {0}`: the `0`-simplex
at the time `3` whose manifold is the point `((2, 0), 3)` of `V × ℝ` goes to the `0`-simplex
`(3; {((2, 0), 3)})` of `SemiCob(1)_0`, since the point `(2, 0)` of `V` is the point
`(2, 0)` of the plane. A map to the empty simplex gives no point; a map along the second axis
gives `((0, 2), 3)`; a map that forgets the time gives another time.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem semiCobColimιFun_axis_point :
    ∃ x : SemiCob (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) 1 0,
      x.1 = (![3], {q | (q.1 : ℝ × ℝ) = (2, 0) ∧ q.2 = 3}) ∧
      (SemiCob.toColim (ℝ × ℝ) 1 (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) x).1 =
        (![3], singleton (((2 : ℝ), (0 : ℝ)), (3 : ℝ))) := by
  obtain ⟨x, hx⟩ := exists_semiCob_axis_point
  refine ⟨x, hx, ?_⟩
  show pushPair (ℝ × ℝ) x.1 = _
  rw [hx]
  refine Prod.ext rfl ?_
  ext ⟨w, s⟩
  constructor
  · rintro ⟨⟨v, r⟩, ⟨hv, hr⟩, he⟩
    rw [← he]
    exact Prod.ext hv hr
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.1 h)
    exact ⟨(⟨(2, 0), LinearMap.mem_ker.2 rfl⟩, 3), ⟨rfl, rfl⟩, rfl⟩

/-- Test for the cocone map `SemiCob(n)^V_• → SemiCob(n)_•` of a finite-dimensional `V ⊆ W`, a
map of semisimplicial spaces, for `n = 1` in the plane `W = ℝ × ℝ` over its first axis
`V = ℝ × {0}`: its component at `[0]` sends the `0`-simplex at the time `3` whose manifold is the
point `((2, 0), 3)` of `V × ℝ` to `(3; {((2, 0), 3)})` in `W × ℝ`, that is, the
point `(2, 0)` of `V` seen in the plane. A zero or constant component gives the empty manifold; a
component along the second axis gives `((0, 2), 3)`.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem semiCobColimιApp_axis_point :
    ∃ x : SemiCob (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)) 1 0,
      x.1 = (![3], {q | (q.1 : ℝ × ℝ) = (2, 0) ∧ q.2 = 3}) ∧
      ((semiCobColimι (ℝ × ℝ) 1 (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))).app
        (Opposite.op ⦋0⦌ₛ) x).1 = (![3], singleton (((2 : ℝ), (0 : ℝ)), (3 : ℝ))) := by
  obtain ⟨x, hx, h⟩ := semiCobColimιFun_axis_point
  exact ⟨x, hx, h⟩

/-- Test for the level `SemiCob(n)_k` of the colimit over finite-dimensional `V ⊆ W`, for
`n = 1`, `k = 0`, in the plane `W = ℝ × ℝ`. The point `((2, 0), 3)` of `W × ℝ` at the time `3` is
a `0`-simplex (it comes from the first axis `V = ℝ × {0}`, where its slice is a compact
`0`-submanifold); the empty manifold at the time `3` is a second one, and the two differ. The
point `((2, 0), 4)` at the time `3` is no `0`-simplex: every simplex `(t₀; M)` of a
`SemiCob(1)^V_0` has `M ⊆ V × {t₀}`. An empty level fails the first clause, a level with one
point the third, and the level of all pairs the last.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem semiCobColimLevel_axis_point_not_high :
    (∃ p q : SemiCobColim (ℝ × ℝ) 1 0, p.1 = (![3], singleton (((2 : ℝ), (0 : ℝ)), (3 : ℝ))) ∧
      q.1 = (![3], ∅) ∧ p ≠ q) ∧
    ¬ ∃ p : SemiCobColim (ℝ × ℝ) 1 0, p.1 = (![3], singleton (((2 : ℝ), (0 : ℝ)), (4 : ℝ))) := by
  obtain ⟨x, -, hx⟩ := semiCobColimιFun_axis_point
  have hs : StrictMono (![3] : Fin 1 → ℝ) := fun i j h =>
    absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl j)
  obtain ⟨q, hq⟩ := exists_semiCobColim_empty (W := ℝ × ℝ) (n := 1) hs
  refine ⟨⟨SemiCob.toColim (ℝ × ℝ) 1 _ x, q, hx, hq, fun h => ?_⟩, ?_⟩
  · have h2 : (SemiCob.toColim (ℝ × ℝ) 1 _ x).1.2 = q.1.2 := by rw [h]
    rw [hx, hq] at h2
    exact singleton_ne_empty _ h2
  · rintro ⟨⟨p, V, hV, y, hy⟩, hp⟩
    have hp' : p = (![3], singleton (((2 : ℝ), (0 : ℝ)), (4 : ℝ))) := hp
    subst hp'
    have hmem : (((2 : ℝ), (0 : ℝ)), (4 : ℝ)) ∈ (pushPair (ℝ × ℝ) y.1).2 := by
      rw [hy]; exact mem_singleton _
    obtain ⟨r, hr, hr4⟩ := hmem
    have h4 : r.2 = 4 := congrArg Prod.snd hr4
    have ht : y.1.1 0 = 3 := by
      simpa [pushPair] using congrArg (fun p : (Fin 1 → ℝ) × Set ((ℝ × ℝ) × ℝ) => p.1 0) hy
    have hle : r.2 ≤ y.1.1 0 := (y.2.2.1 hr).2
    rw [h4, ht] at hle
    norm_num at hle

/-- Test for the semisimplicial space `SemiCob(n)_•` of the colimit over finite-dimensional
`V ⊆ W`, for `n = 1` in the plane `W = ℝ × ℝ`: the cylinder `{(2, 0)} × [0, 1]` of `W × ℝ` with the
times `0 < 1` is a `1`-simplex (it comes from the first axis `V = ℝ × {0}`), and the structure map
along the morphism `[0] → [1]` of the semisimplex category that picks the top vertex sends it to
`(1; {((2, 0), 1)})`, its top end, namely the time `t₁ = 1` and the cut
`{(2, 0)} × [0, 1] ∩ W × {1}`. A structure map that does not cut keeps the whole cylinder; one that
takes the bottom face gives `((2, 0), 0)` at the time `0`; a constant one gives the empty simplex.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem semiCobColimMap_axis_cylinder_top :
    ∃ p : SemiCobColim (ℝ × ℝ) 1 1,
      p.1 = (![0, 1], {q | q.1 = ((2 : ℝ), (0 : ℝ)) ∧ q.2 ∈ Icc 0 1}) ∧
      ((semiCobColim (ℝ × ℝ) 1).map
        (SemiSimplexCategory.homEquiv.symm (Fin.succOrderEmb 1) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ).op p).1 =
        (fun _ => 1, {q | q.1 = ((2 : ℝ), (0 : ℝ)) ∧ q.2 = 1}) := by
  obtain ⟨x, hx⟩ := exists_semiCob_axis_cylinder
  have hpush : pushPair (ℝ × ℝ) x.1 =
      (![0, 1], {q | q.1 = ((2 : ℝ), (0 : ℝ)) ∧ q.2 ∈ Icc 0 1}) := by
    rw [hx]
    refine Prod.ext rfl ?_
    ext ⟨w, s⟩
    constructor
    · rintro ⟨⟨v, r⟩, hv, he⟩
      rw [← he]
      exact hv
    · rintro ⟨hw, hs⟩
      obtain rfl : w = ((2 : ℝ), (0 : ℝ)) := hw
      exact ⟨(⟨(2, 0), LinearMap.mem_ker.2 rfl⟩, s), ⟨rfl, hs⟩, rfl⟩
  refine ⟨⟨_, _, inferInstance, x, hpush⟩, rfl, Prod.ext (funext fun i => ?_) ?_⟩
  · rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  · show {q | q.1 = ((2 : ℝ), (0 : ℝ)) ∧ q.2 ∈ Icc 0 1} ∩ slab (ℝ × ℝ) 1 1 =
      {q | q.1 = ((2 : ℝ), (0 : ℝ)) ∧ q.2 = 1}
    ext ⟨w, s⟩
    simp only [slab, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨⟨hw, -, -⟩, h1, h2⟩
      exact ⟨hw, le_antisymm h2 h1⟩
    · rintro ⟨hw, rfl⟩
      exact ⟨⟨hw, zero_le_one, le_rfl⟩, le_rfl, le_rfl⟩

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

/-- Test for `Emb(M, V)/Diff(M)`, the images of smooth embeddings `M ↪ V`, for the segment
`M = [0, 1]` (a compact manifold with boundary, Mathlib's charts of `Icc`) in the line `V = ℝ`: the
segment `[0, 1] ⊆ ℝ` itself is such an image (of the inclusion); the point `{0}` is not, since an
embedding is injective and `[0, 1]` has the two points `0 ≠ 1`; the whole line is not, since the
image of a compact segment is compact. The empty family fails the first clause, the family of all
subsets the other two.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
theorem embeddingImages_segment_not_point_not_line :
    Icc (0 : ℝ) 1 ∈ embeddingImages ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) ∧
      ({0} : Set ℝ) ∉ embeddingImages ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) ∧
      (univ : Set ℝ) ∉ embeddingImages ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) := by
  refine ⟨⟨fun z => (z : ℝ), isSmoothEmbedding_subtypeVal_Icc, Subtype.range_coe.symm⟩, ?_, ?_⟩
  · rintro ⟨e, he, h⟩
    have h0 : e ⟨0, left_mem_Icc.2 zero_le_one⟩ ∈ ({0} : Set ℝ) := by
      rw [h]; exact mem_range_self _
    have h1 : e ⟨1, right_mem_Icc.2 zero_le_one⟩ ∈ ({0} : Set ℝ) := by
      rw [h]; exact mem_range_self _
    have h01 := he.isEmbedding.injective
      ((mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm)
    exact zero_ne_one (congrArg Subtype.val h01)
  · rintro ⟨e, he, h⟩
    have hc : IsCompact (range e) := isCompact_range he.isEmbedding.continuous
    rw [← h] at hc
    exact noncompact_univ ℝ hc

/-- Test for `BDiff(M)`, the submanifolds of an infinite-dimensional `W` diffeomorphic to `M`
that lie in a finite-dimensional subspace, for the segment `M = [0, 1]` in the sequence space
`W = ℓ²` (infinite-dimensional: the unit sequences `eᵢ` are linearly independent, and there are
infinitely many of them): the segment `{s • e₀ : s ∈ [0, 1]}` from `0` to the first unit sequence
`e₀` is a point of `BDiff([0, 1])` (the image of `s ↦ s • e₀`, a smooth embedding of `[0, 1]` into
the line `ℝ e₀`, worked out with the charts of `[0, 1]`: the identity chart of the line at
the bottom and the reflection `v ↦ e₀ - v` at the top); the point `{0}` is not, since an
embedding is injective and `[0, 1]` has the two points `0 ≠ 1`. The empty family fails the first
clause, the family of all subsets of `W` the second, and a definition that drops the range
condition as well.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
theorem classifyingSpaceDiff_segment_not_point :
    ∃ hW : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2),
      (fun s : ℝ => s • (lp.single 2 0 1 : lp (fun _ : ℕ => ℝ) 2)) '' Icc 0 1 ∈
          classifyingSpaceDiff (lp (fun _ : ℕ => ℝ) 2) (𝓡∂ 1) (Icc (0 : ℝ) 1) hW ∧
        ({0} : Set (lp (fun _ : ℕ => ℝ) 2)) ∉
          classifyingSpaceDiff (lp (fun _ : ℕ => ℝ) 2) (𝓡∂ 1) (Icc (0 : ℝ) 1) hW := by
  have hW : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := by
    intro h
    refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
      (fun i : ℕ => lp.single 2 i (1 : ℝ)) ?_
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => (f : ∀ _ : ℕ, ℝ) i) hg
    simp [lp.coeFn_single] at h1
    have h2 : (∑ j ∈ s, g j • (Pi.single j 1 : ℕ → ℝ)) i = g i := by
      simp [Finset.sum_apply, Pi.single_apply, hi]
    exact h2.symm.trans h1
  refine ⟨hW, ?_, ?_⟩
  swap
  · rintro ⟨V, -, N', ⟨e, he, rfl⟩, h⟩
    have h0 : ((e ⟨0, left_mem_Icc.2 zero_le_one⟩ : V) : lp (fun _ : ℕ => ℝ) 2) ∈
        ({0} : Set (lp (fun _ : ℕ => ℝ) 2)) := by
      rw [h]; exact ⟨_, mem_range_self _, rfl⟩
    have h1 : ((e ⟨1, right_mem_Icc.2 zero_le_one⟩ : V) : lp (fun _ : ℕ => ℝ) 2) ∈
        ({0} : Set (lp (fun _ : ℕ => ℝ) 2)) := by
      rw [h]; exact ⟨_, mem_range_self _, rfl⟩
    have h01 := he.isEmbedding.injective
      (Subtype.ext ((mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm))
    exact zero_ne_one (congrArg Subtype.val h01)
  have he₀ : lp.single 2 0 (1 : ℝ) ≠ (0 : lp (fun _ : ℕ => ℝ) 2) := fun h0 => by
    have := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => (f : ∀ _ : ℕ, ℝ) 0) h0
    simp at this
  set V := ℝ ∙ (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) with hV
  let L : ℝ ≃L[ℝ] V := ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ _ he₀
  let φ : (EuclideanSpace ℝ (Fin 1) × Unit) ≃L[ℝ] V :=
    ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) Unit).trans
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ))).trans L
  let R : V ≃ₜ V :=
    { toFun := fun v => L 1 - v
      invFun := fun v => L 1 - v
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hRat : R.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ V := by
    have : ContDiff ℝ ∞ fun v : V => L 1 - v := by fun_prop
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ this.contMDiff.contMDiffOn
      this.contMDiff.contMDiffOn
  have hI : IsImmersionOfComplement Unit (𝓡∂ 1) 𝓘(ℝ, V) ∞
      (fun z : Icc (0 : ℝ) 1 => L z) := by
    intro z
    by_cases hz : (z : ℝ) < 1
    · refine IsImmersionAtOfComplement.mk_of_continuousAt
        (L.continuous.comp continuous_subtype_val).continuousAt φ
        (chartAt (EuclideanHalfSpace 1) z) (OpenPartialHomeomorph.refl _)
        (mem_chart_source _ z) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas (H := V) 0) ?_
      intro z' hz'
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccLeftChart (0 : ℝ) 1).target := by
        simpa [hz] using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
          IccLeftChart] using! hu
      simp [hz, φ, modelWithCornersEuclideanHalfSpace_symm_apply, u.property,
        IccLeftChart_symm_apply_of_le hu]
    · refine IsImmersionAtOfComplement.mk_of_continuousAt
        (L.continuous.comp continuous_subtype_val).continuousAt φ
        (chartAt (EuclideanHalfSpace 1) z) R.toOpenPartialHomeomorph
        (mem_chart_source _ z) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _) hRat ?_
      intro z' hz'
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccRightChart (0 : ℝ) 1).target := by
        simpa [hz] using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
          IccRightChart] using! hu
      simp [hz, φ, R, modelWithCornersEuclideanHalfSpace_symm_apply, u.property,
        IccRightChart_symm_apply_of_le hu]
  refine ⟨V, inferInstance, range fun z : Icc (0 : ℝ) 1 => L z,
    ⟨fun z => L z, ⟨hI.isImmersion, L.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal⟩,
      rfl⟩, ?_⟩
  ext f
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨L s, ⟨⟨s, hs⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, z.2, rfl⟩

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

open Metric
open scoped RealInnerProductSpace

/-! ### A closed submanifold of positive dimension: the unit sphere -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)]

omit [Fact (Module.finrank ℝ E = m + 1)] in
/-- A point whose inner product with `v` is smaller than its norm is not zero. -/
theorem ne_zero_of_inner_lt_norm {v y : E} (hy : ⟪v, y⟫ < ‖y‖) : y ≠ 0 := by
  rintro rfl
  simp at hy

omit [Fact (Module.finrank ℝ E = m + 1)] in
/-- The radial projection `y / ‖y‖` of a point `y` off the ray through the unit vector `v` has
inner product smaller than `1` with `v`. -/
theorem inner_normalize_lt_one {v y : E} (hy : ⟪v, y⟫ < ‖y‖) : ⟪v, ‖y‖⁻¹ • y⟫ < 1 := by
  have h0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_inner_lt_norm hy)
  rw [real_inner_smul_right, inv_mul_lt_iff₀ h0]
  simpa using hy

/-- The forward map of the polar chart is smooth off the ray through `v`. -/
theorem contDiffOn_spherePolar (v : sphere (0 : E) 1) :
    ContDiffOn ℝ ∞ (fun y : E => ((OrthonormalBasis.fromOrthogonalSpanSingleton m
      (ne_zero_of_mem_unit_sphere v)).repr (stereoToFun (v : E) (‖y‖⁻¹ • y)), ‖y‖ - 1))
      {y | ⟪(v : E), y⟫ < ‖y‖} := by
  have hn : ContDiffOn ℝ ∞ (fun y : E => ‖y‖) {y | ⟪(v : E), y⟫ < ‖y‖} := fun y hy =>
    (contDiffAt_norm ℝ (ne_zero_of_inner_lt_norm hy)).contDiffWithinAt
  have hr : ContDiffOn ℝ ∞ (fun y : E => ‖y‖⁻¹ • y) {y | ⟪(v : E), y⟫ < ‖y‖} :=
    (hn.inv fun y hy => (norm_pos_iff.2 (ne_zero_of_inner_lt_norm hy)).ne').smul contDiffOn_id
  have hs : ContDiffOn ℝ ∞ (fun y : E => stereoToFun (v : E) (‖y‖⁻¹ • y))
      {y | ⟪(v : E), y⟫ < ‖y‖} :=
    contDiffOn_stereoToFun.comp hr fun y hy => (inner_normalize_lt_one hy).ne
  exact ((LinearIsometryEquiv.contDiff _).comp_contDiffOn hs).prodMk (hn.sub contDiffOn_const)

/-- The inverse map of the polar chart is smooth. -/
theorem contDiff_spherePolar_symm (v : sphere (0 : E) 1) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin m) × ℝ =>
      (p.2 + 1) • ((stereographic' m v).symm p.1 : E)) := by
  have h1 := ((contDiff_stereoInvFunAux (m := ∞) (v := (v : E))).comp
    (ℝ ∙ (v : E))ᗮ.subtypeL.contDiff).comp (OrthonormalBasis.fromOrthogonalSpanSingleton m
      (ne_zero_of_mem_unit_sphere v)).repr.symm.contDiff
  have h : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin m) => ((stereographic' m v).symm w : E)) :=
    h1
  exact (contDiff_snd.add contDiff_const).smul (h.comp contDiff_fst)

/-- The polar chart of `E` off the ray through the unit vector `v`: a point `y` goes to the
stereographic projection from `v` of its radial projection `y / ‖y‖`, and to `‖y‖ - 1`. The unit
sphere is the slice where the last coordinate vanishes. -/
def spherePolarChart (v : sphere (0 : E) 1) :
    OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun y := ((OrthonormalBasis.fromOrthogonalSpanSingleton m
    (ne_zero_of_mem_unit_sphere v)).repr (stereoToFun (v : E) (‖y‖⁻¹ • y)), ‖y‖ - 1)
  invFun p := (p.2 + 1) • ((stereographic' m v).symm p.1 : E)
  source := {y | ⟪(v : E), y⟫ < ‖y‖}
  target := {p | -1 < p.2}
  map_source' y hy := by
    have h0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_inner_lt_norm hy)
    simpa using h0
  map_target' p hp := by
    have hp' : 0 < p.2 + 1 := by linarith [show -1 < p.2 from hp]
    have hx : (stereographic' m v).symm p.1 ≠ v := by
      simpa using (stereographic' m v).map_target (x := p.1) (by simp)
    have h1 : ⟪(v : E), ((stereographic' m v).symm p.1 : E)⟫ < 1 :=
      (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere v)
        (norm_eq_of_mem_sphere _)).2 fun h => hx (Subtype.ext h.symm)
    show ⟪(v : E), (p.2 + 1) • ((stereographic' m v).symm p.1 : E)⟫ <
      ‖(p.2 + 1) • ((stereographic' m v).symm p.1 : E)‖
    rw [real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg hp'.le]
    nlinarith
  left_inv' y hy := by
    have h0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_inner_lt_norm hy)
    let x : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by simp [norm_smul, h0.ne']⟩
    have hx : x ≠ v := fun h => by
      have h1 := inner_normalize_lt_one hy
      rw [show ‖y‖⁻¹ • y = (v : E) from congrArg Subtype.val h, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere] at h1
      norm_num at h1
    have h2 : (stereographic' m v).symm ((stereographic' m v) x) = x :=
      (stereographic' m v).left_inv (by simpa using hx)
    show (‖y‖ - 1 + 1) • ((stereographic' m v).symm ((stereographic' m v) x) : E) = y
    rw [h2, sub_add_cancel, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  right_inv' p hp := by
    have hp' : 0 < p.2 + 1 := by linarith [show -1 < p.2 from hp]
    have hn : ‖(p.2 + 1) • ((stereographic' m v).symm p.1 : E)‖ = p.2 + 1 := by
      rw [norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg hp'.le, mul_one]
    have h2 : (stereographic' m v) ((stereographic' m v).symm p.1) = p.1 :=
      (stereographic' m v).right_inv (by simp)
    refine Prod.ext ?_ ?_
    · show (OrthonormalBasis.fromOrthogonalSpanSingleton m (ne_zero_of_mem_unit_sphere v)).repr
        (stereoToFun (v : E) (‖(p.2 + 1) • ((stereographic' m v).symm p.1 : E)‖⁻¹ •
          (p.2 + 1) • ((stereographic' m v).symm p.1 : E))) = p.1
      rw [hn, smul_smul, inv_mul_cancel₀ hp'.ne', one_smul]
      exact h2
    · show ‖(p.2 + 1) • ((stereographic' m v).symm p.1 : E)‖ - 1 = p.2
      rw [hn, add_sub_cancel_right]
  open_source := isOpen_lt (by fun_prop) continuous_norm
  open_target := isOpen_lt continuous_const continuous_snd
  continuousOn_toFun := (contDiffOn_spherePolar v).continuousOn
  continuousOn_invFun := (contDiff_spherePolar_symm v).continuous.continuousOn

/-- The inclusion of the unit sphere of `E` is an immersion: in the stereographic chart of the
sphere from `-x` and the polar chart of `E` off the ray through `-x` it reads `w ↦ (w, 0)`. -/
theorem isImmersionOfComplement_sphere :
    IsImmersionOfComplement ℝ (𝓡 m) 𝓘(ℝ, E) ∞ (Subtype.val : sphere (0 : E) 1 → E) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ m
  let L : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      (Fact.out : Module.finrank ℝ E = m + 1)])
  intro x
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt L
    (chartAt (EuclideanSpace ℝ (Fin m)) x)
    ((spherePolarChart (-x)).trans L.toHomeomorph.toOpenPartialHomeomorph)
    (mem_chart_source _ x) ?_ (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
  · refine ⟨?_, mem_univ _⟩
    show ⟪((-x : sphere (0 : E) 1) : E), (x : E)⟫ < ‖(x : E)‖
    simp
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      exact (L.contDiff.comp_contDiffOn (contDiffOn_spherePolar (-x))).mono fun y hy => hy.1
    · rw [contMDiffOn_iff_contDiffOn]
      exact ((contDiff_spherePolar_symm (-x)).comp L.symm.contDiff).contDiffOn
  · intro w hw
    have h := (spherePolarChart (m := m) (-x)).right_inv (x := (w, 0))
      (show (-1 : ℝ) < 0 by norm_num)
    have e : (spherePolarChart (m := m) (-x)).symm (w, 0) =
        (((chartAt (EuclideanSpace ℝ (Fin m)) x).symm w : sphere (0 : E) 1) : E) :=
      (congrArg (· • (((chartAt (EuclideanSpace ℝ (Fin m)) x).symm w : sphere (0 : E) 1) : E))
        (zero_add (1 : ℝ))).trans (one_smul ℝ _)
    rw [e] at h
    show L (spherePolarChart (-x)
      (((chartAt (EuclideanSpace ℝ (Fin m)) x).symm w : sphere (0 : E) 1) : E)) = L (w, 0)
    rw [h]

/-- The inclusion of the unit sphere of `E` is a smooth embedding. -/
theorem isSmoothEmbedding_sphere :
    IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, E) ∞ (Subtype.val : sphere (0 : E) 1 → E) :=
  ⟨isImmersionOfComplement_sphere.isImmersion, Topology.IsEmbedding.subtypeVal⟩

/-- The unit sphere of `ℝ^(k+1)` is a closed `k`-dimensional submanifold: it lies in
`Sub₀(ℝ^(k+1))` for `n = k + 1`. -/
theorem sphere_mem_closedSubmanifolds (k : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ∈
      closedSubmanifolds (EuclideanSpace ℝ (Fin (k + 1))) (k + 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  show sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ∈
    embeddedSubmanifolds 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (EuclideanSpace ℝ (Fin (k + 1))) k ∧
      IsCompact (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  exact ⟨⟨isClosed_sphere, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
    inferInstance, inferInstance, isSmoothEmbedding_sphere⟩, isCompact_sphere 0 1⟩

/-- The unit circle of the plane is a closed `1`-dimensional submanifold: it lies in `Sub₀(ℝ²)`
for `n = 2`. -/
theorem circle_mem_closedSubmanifolds :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∈ closedSubmanifolds (EuclideanSpace ℝ (Fin 2)) 2 :=
  sphere_mem_closedSubmanifolds 1

end Sphere

/-- A member of `Sub₀(V)` for `n = 1` is a compact `0`-dimensional manifold, hence finite. -/
theorem finite_of_mem_closedSubmanifolds_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {M : Set V} (h : M ∈ closedSubmanifolds V 1) : M.Finite := by
  obtain ⟨⟨-, -, cs, -, -⟩, hc⟩ := h
  have hs : Subsingleton (EuclideanSpace ℝ (Fin (1 - 1))) :=
    (inferInstance : Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have hd : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have e : (chartAt (EuclideanSpace ℝ (Fin (1 - 1))) x).source = {x} := by
      ext y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · exact (chartAt (EuclideanSpace ℝ (Fin (1 - 1))) x).injOn hy (mem_chart_source _ x)
          (Subsingleton.elim _ _)
      · rw [mem_singleton_iff.1 hy]
        exact mem_chart_source _ x
    rw [← e]
    exact (chartAt (EuclideanSpace ℝ (Fin (1 - 1))) x).open_source
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  exact Set.finite_coe_iff.1 finite_of_compact_of_discrete

/-- The dimension is `n - 1`: the unit circle of the plane, which lies in `Sub₀(ℝ²)` for `n = 2`,
does not for `n = 1`, where the members are finite sets of points. -/
theorem circle_not_mem_closedSubmanifolds_one :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∉ closedSubmanifolds (EuclideanSpace ℝ (Fin 2)) 1 :=
  fun h => by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    apply Module.lt_rank_of_lt_finrank
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠
      -EuclideanSpace.single 0 1 := fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp at h0
    linarith
  have hinf : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Infinite :=
    IsPreconnected.infinite_of_nontrivial
      (isPreconnected_sphere hr (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ⟨EuclideanSpace.single 0 1, by simp, -EuclideanSpace.single 0 1, by simp, hne⟩
  exact hinf (finite_of_mem_closedSubmanifolds_one h)

/-! ### Closed submanifolds have empty boundary -/

/-- A smooth embedded `1`-dimensional submanifold of the line is open: around each of its points
the inclusion is, in charts, a linear isomorphism. -/
theorem isOpen_of_mem_embeddedSubmanifolds_line {M : Set ℝ}
    (h : M ∈ embeddedSubmanifolds 𝓘(ℝ, ℝ) ℝ 1) : IsOpen M := by
  obtain ⟨-, -, cs, hM, himm, -⟩ := h
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨F, _, _, hF⟩ := himm.isImmersionAt ⟨a, ha⟩
  set φ := hF.domChart
  set ψ := hF.codChart
  let g : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (hF.equiv : (EuclideanSpace ℝ (Fin 1) × F) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) F)
  have hg : IsOpenMap g := by
    apply ContinuousLinearMap.isOpenMap
    have hinj : Function.Injective (g : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) := fun u w huw => by
      have := hF.equiv.injective huw
      exact (Prod.mk.inj this).1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  have key : ∀ p ∈ φ.source, ψ p.1 = g (φ p) := fun p hp => by
    have h0 : φ p ∈ (hF.domChart.extend (𝓡 1)).target := by
      simp only [mfld_simps]
      exact φ.map_source hp
    have h1 := hF.writtenInCharts h0
    simp only [mfld_simps] at h1
    rw [show hF.domChart.symm (φ p) = p from φ.left_inv hp] at h1
    exact h1
  have hsub : g '' φ.target ⊆ ψ.target := by
    rintro _ ⟨u, hu, rfl⟩
    have hp := φ.map_target hu
    rw [← φ.right_inv hu, ← key _ hp]
    exact ψ.map_source (hF.source_subset_preimage_source hp)
  refine mem_nhds_iff.2 ⟨ψ.symm '' (g '' φ.target), ?_,
    ψ.isOpen_image_symm_of_subset_target (hg _ φ.open_target) hsub, ?_⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hp := φ.map_target hu
    rw [← φ.right_inv hu, ← key _ hp, ψ.left_inv (hF.source_subset_preimage_source hp)]
    exact (φ.symm u).2
  · have hx := hF.mem_domChart_source
    refine ⟨g (φ ⟨a, ha⟩), ⟨_, φ.map_source hx, rfl⟩, ?_⟩
    rw [← key _ hx, ψ.left_inv (hF.source_subset_preimage_source hx)]

/-- The members of `Sub₀(ℝ)` for `n = 2` have empty boundary: a closed `1`-dimensional
submanifold of the line is open, closed and compact, so it is empty. -/
theorem closedSubmanifolds_line_two : closedSubmanifolds ℝ 2 = {∅} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨empty_mem_closedSubmanifolds, fun M hM => ?_⟩
  have hopen : IsOpen M := isOpen_of_mem_embeddedSubmanifolds_line hM.1
  rcases isClopen_iff.1 ⟨hM.1.1, hopen⟩ with h | h
  · exact h
  · exact absurd (h ▸ hM.2) (noncompact_univ ℝ)

/-- The interval `[0, 1]` is a compact `1`-dimensional submanifold of the line whose boundary
`{0, 1}` is not empty, so it is not closed: `[0, 1] ∉ Sub₀(ℝ)` for `n = 2`. -/
theorem Icc_not_mem_closedSubmanifolds : Icc (0 : ℝ) 1 ∉ closedSubmanifolds ℝ 2 := fun h => by
  rw [closedSubmanifolds_line_two, mem_singleton_iff] at h
  exact (nonempty_Icc.2 zero_le_one).ne_empty h

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} [NeZero n]

/-! ### The two ends of a bordism -/

/-- The point cylinder `ℝ⁰ × [0, 1]`, written out, lies in `Sub(ℝ⁰)` for `n = 1`. -/
theorem univ_prod_Icc_mem_properSubmanifolds :
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0 : ℝ) 1 ∈
      properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 :=
  pointCylinder_mem_properSubmanifolds

/-- The boundary of a member of `Sub(V)` is all of its intersection with the two ends: when
`dim V + 1 = n`, so that the bordism has codimension zero in `V × [0, 1]`, it is a neighbourhood
in `V × ℝ` of each of its points off the two ends `V × {0}` and `V × {1}`, since these are
interior points of the manifold. -/
theorem mem_nhds_of_mem_properSubmanifolds [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V + 1 = n) {M : Set (V × ℝ)} (h : M ∈ properSubmanifolds V n)
    {p : V × ℝ} (hp : p ∈ M) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) : M ∈ 𝓝 p := by
  obtain ⟨-, -, cs, hM, hemb, hb⟩ := h
  have hx : (𝓡∂ n).IsInteriorPoint (⟨p, hp⟩ : M) := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    have h2 : p ∈ M ∩ {p | p.2 = 0 ∨ p.2 = 1} := hb ▸ ⟨⟨p, hp⟩, hbd, rfl⟩
    rcases h2.2 with h | h
    · exact h0 h
    · exact h1 h
  exact mem_nhds_of_isImmersion_of_isInteriorPoint
    (by rw [Module.finrank_prod, Module.finrank_self, hV]) hemb.isImmersion hx

/-- A cylinder `ℝ⁰ × [a, b]` is not a neighbourhood of its upper end point. -/
theorem univ_prod_Icc_notMem_nhds (a b : ℝ) :
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc a b ∉
      𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), b) := by
  rw [prod_mem_nhds_iff, Icc_mem_nhds_iff]
  simp

/-- The embedding is proper: the half cylinder `ℝ⁰ × [0, 1/2]`, a compact interval in
`ℝ⁰ × [0, 1]` whose upper end point lies on neither end `ℝ⁰ × {0}`, `ℝ⁰ × {1}`, is not in
`Sub(ℝ⁰)` for `n = 1`. -/
theorem halfCylinder_not_mem_properSubmanifolds :
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0 : ℝ) (1 / 2) ∉
      properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 := fun h =>
  univ_prod_Icc_notMem_nhds 0 (1 / 2) (mem_nhds_of_mem_properSubmanifolds (by simp) h
    (p := (0, 1 / 2)) ⟨mem_univ _, by norm_num, le_rfl⟩ (by norm_num) (by norm_num))

/-- The embedding is proper: the short cylinder `ℝ⁰ × [1/4, 3/4]`, a compact interval in
`ℝ⁰ × [0, 1]` that misses both ends, is not in `Sub(ℝ⁰)` for `n = 1`: its boundary is not
empty. -/
theorem shortCylinder_not_mem_properSubmanifolds :
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (1 / 4 : ℝ) (3 / 4) ∉
      properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 1 := fun h =>
  univ_prod_Icc_notMem_nhds (1 / 4) (3 / 4) (mem_nhds_of_mem_properSubmanifolds (by simp) h
    (p := (0, 3 / 4)) ⟨mem_univ _, by norm_num, le_rfl⟩ (by norm_num) (by norm_num))

/-- The manifolds of `Sub(V)` have dimension `n`: a nonempty one is immersed in `V × ℝ`, so
`n ≤ dim V + 1`. -/
theorem le_finrank_of_mem_properSubmanifolds [FiniteDimensional ℝ V] {M : Set (V × ℝ)}
    (h : M ∈ properSubmanifolds V n) (hne : M.Nonempty) : n ≤ Module.finrank ℝ V + 1 := by
  obtain ⟨-, -, cs, hM, hemb, -⟩ := h
  obtain ⟨p, hp⟩ := hne
  obtain ⟨F, _, _, hF⟩ := hemb.isImmersion.isImmersionAt ⟨p, hp⟩
  let g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V × ℝ :=
    (hF.equiv : (EuclideanSpace ℝ (Fin n) × F) →ₗ[ℝ] V × ℝ).comp
      (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) F)
  have hinj : Function.Injective g := fun u w huw =>
    (Prod.mk.inj (hF.equiv.injective huw)).1
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

/-- The dimension is `n`: the point cylinder `ℝ⁰ × [0, 1]`, an interval, is not in `Sub(ℝ⁰)` for
`n = 2`. -/
theorem univ_prod_Icc_not_mem_properSubmanifolds_two :
    (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0 : ℝ) 1 ∉
      properSubmanifolds (EuclideanSpace ℝ (Fin 0)) 2 := fun h => by
  have h2 := le_finrank_of_mem_properSubmanifolds h ⟨(0, 0), mem_univ _, le_rfl, zero_le_one⟩
  simp at h2

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

/-! ### A bordism of positive codimension: the vertical segment over a point -/

section Segment

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V)

/-- The vertical segment `{v} × [0, 1] ⊆ V × ℝ` over the point `v` of `V`. -/
abbrev segment : Set (V × ℝ) := {v} ×ˢ Icc 0 1

/-- `{v} × [0, 1] ≃ₜ [0, 1]`, `(v, s) ↦ s`. -/
def segmentHomeomorph : segment v ≃ₜ Icc (0 : ℝ) 1 where
  toFun p := ⟨p.1.2, p.2.2⟩
  invFun s := ⟨(v, s.1), rfl, s.2⟩
  left_inv p := Subtype.ext (Prod.ext p.2.1.symm rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The charts of Mathlib's `[0, 1]` (`EuclideanHalfSpace 1`), moved to `{v} × [0, 1]`. -/
@[instance_reducible]
def segmentChartedSpace : ChartedSpace (EuclideanHalfSpace 1) (segment v) :=
  @ChartedSpace.comp _ _ (Icc (0 : ℝ) 1) _ (segment v) _ _
    ((segmentHomeomorph v).toOpenPartialHomeomorph.singletonChartedSpace (by simp))

attribute [local instance] segmentChartedSpace

omit [NormedSpace ℝ V] in
/-- The chart of `{v} × [0, 1]` at `z` is the chart of `[0, 1]` at its height. -/
theorem chartAt_segment (z : segment v) : chartAt (EuclideanHalfSpace 1) z =
    (segmentHomeomorph v).toOpenPartialHomeomorph ≫ₕ chartAt _ (segmentHomeomorph v z) :=
  rfl

omit [NormedSpace ℝ V] in
/-- A chart of `{v} × [0, 1]` is a chart of `[0, 1]` after the homeomorphism. -/
theorem exists_eq_of_mem_atlas_segment
    {e : OpenPartialHomeomorph (segment v) (EuclideanHalfSpace 1)}
    (he : e ∈ atlas (EuclideanHalfSpace 1) (segment v)) :
    ∃ c ∈ atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1),
      e = (segmentHomeomorph v).toOpenPartialHomeomorph ≫ₕ c := by
  obtain ⟨e₀, he₀, c, hc, rfl⟩ := he
  exact ⟨c, hc, by rw [show e₀ = (segmentHomeomorph v).toOpenPartialHomeomorph from he₀]⟩

omit [NormedSpace ℝ V] in
/-- Transition maps of `{v} × [0, 1]` are those of `[0, 1]`. -/
theorem symm_trans_segment
    (c c' : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (EuclideanHalfSpace 1)) :
    ((segmentHomeomorph v).toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ
      ((segmentHomeomorph v).toOpenPartialHomeomorph ≫ₕ c') = c.symm ≫ₕ c' := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc (segmentHomeomorph v).toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

omit [NormedSpace ℝ V] in
/-- `{v} × [0, 1]` is a smooth manifold with boundary, like `[0, 1]`. -/
theorem isManifold_segment : IsManifold (𝓡∂ 1) ∞ (segment v) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨c, hc, rfl⟩ := exists_eq_of_mem_atlas_segment v he
  obtain ⟨c', hc', rfl⟩ := exists_eq_of_mem_atlas_segment v he'
  rw [symm_trans_segment]
  exact (mem_groupoid_of_pregroupoid.mp
    (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ 1)) hc hc')).1

attribute [local instance] isManifold_segment

/-- The translation `(w, s) ↦ (w - v, s)` of `V × ℝ`, a chart around the lower points of the
segment. -/
def segmentShift : (V × ℝ) ≃ₜ (V × ℝ) where
  toFun p := (p.1 - v, p.2)
  invFun p := (p.1 + v, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem segmentShift_mem_maximalAtlas :
    (segmentShift v).toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, V × ℝ) ∞ (V × ℝ) := by
  have h1 : ContDiff ℝ ∞ fun p : V × ℝ => (p.1 - v, p.2) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : V × ℝ => (p.1 + v, p.2) := by fun_prop
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ h1.contMDiff.contMDiffOn
    h2.contMDiff.contMDiffOn

/-- The reflection `(w, s) ↦ (w - v, 1 - s)` of `V × ℝ`, a chart at the top of the segment. -/
def segmentReflection : (V × ℝ) ≃ₜ (V × ℝ) where
  toFun p := (p.1 - v, 1 - p.2)
  invFun p := (p.1 + v, 1 - p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem segmentReflection_mem_maximalAtlas :
    (segmentReflection v).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, V × ℝ) ∞ (V × ℝ) := by
  have h1 : ContDiff ℝ ∞ fun p : V × ℝ => (p.1 - v, 1 - p.2) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : V × ℝ => (p.1 + v, 1 - p.2) := by fun_prop
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ h1.contMDiff.contMDiffOn
    h2.contMDiff.contMDiffOn

variable (V) in
/-- `ℝ¹ × V ≃L V × ℝ`, `(u, w) ↦ (w, u₀)`. -/
def segmentEquiv : (EuclideanSpace ℝ (Fin 1) × V) ≃L[ℝ] (V × ℝ) :=
  (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) V).trans
    ((ContinuousLinearEquiv.refl ℝ V).prodCongr (PiLp.equivOfUnique 2 ℝ (fun (_ : Fin 1) ↦ ℝ)))

/-- The inclusion `{v} × [0, 1] → V × ℝ` is an immersion with complement `V`: in the charts of
`[0, 1]` and a translation or a reflection of `V × ℝ` it reads `u ↦ (0, u)`. -/
theorem isImmersionOfComplement_segment : IsImmersionOfComplement V (𝓡∂ 1) 𝓘(ℝ, V × ℝ) ∞
    (Subtype.val : segment v → V × ℝ) := by
  intro z
  by_cases hz : (z.1.2 : ℝ) < 1
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
      (segmentEquiv V) (chartAt (EuclideanHalfSpace 1) z) (segmentShift v).toOpenPartialHomeomorph
      (mem_chart_source _ z) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _)
      (segmentShift_mem_maximalAtlas v) ?_
    intro z' hz'
    rw [chartAt_segment,
      Icc_chartedSpaceChartAt_of_le_top (show (segmentHomeomorph v z).val < 1 from hz)]
      at hz' ⊢
    obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
        (𝓡∂ 1).symm z' ∈ (IccLeftChart (0 : ℝ) 1).target := by
      simpa using! hz'
    replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
      apply le_of_lt
      simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
        IccLeftChart] using! hu
    refine Prod.ext ?_ ?_
    · simp [segmentEquiv, segmentHomeomorph, segmentShift]
    · simp [segmentEquiv, segmentHomeomorph, segmentShift, IccLeftChart_symm_apply_of_le hu,
        modelWithCornersEuclideanHalfSpace_symm_apply, u.property]
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
      (segmentEquiv V) (chartAt (EuclideanHalfSpace 1) z)
      (segmentReflection v).toOpenPartialHomeomorph (mem_chart_source _ z) (mem_univ _)
      (IsManifold.chart_mem_maximalAtlas _) (segmentReflection_mem_maximalAtlas v) ?_
    intro z' hz'
    rw [chartAt_segment, Icc_chartedSpaceChartAt_of_top_le
      (show 1 ≤ (segmentHomeomorph v z).val from not_lt.1 hz)] at hz' ⊢
    obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
        (𝓡∂ 1).symm z' ∈ (IccRightChart (0 : ℝ) 1).target := by
      simpa using! hz'
    replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
      apply le_of_lt
      simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
        IccRightChart] using! hu
    refine Prod.ext ?_ ?_
    · simp [segmentEquiv, segmentHomeomorph, segmentReflection]
    · simp [segmentEquiv, segmentHomeomorph, segmentReflection,
        IccRightChart_symm_apply_of_le hu, modelWithCornersEuclideanHalfSpace_symm_apply,
        u.property]

/-- A bordism of positive codimension: for every point `v` of every `V` the vertical segment
`{v} × [0, 1]` lies in `Sub(V)` for `n = 1`, with boundary its two end points `(v, 0)` and
`(v, 1)`. -/
theorem segment_mem_properSubmanifolds : segment v ∈ properSubmanifolds V 1 := by
  refine ⟨isCompact_singleton.prod isCompact_Icc, fun p hp => hp.2, segmentChartedSpace v,
    isManifold_segment v,
    ⟨(isImmersionOfComplement_segment v).isImmersion, IsEmbedding.subtypeVal⟩, ?_⟩
  rw [show (𝓡∂ 1).boundary (segment v) =
    segmentHomeomorph v ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) from rfl, boundary_Icc]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.2, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl (congrArg Subtype.val hp)
    · exact Or.inr (congrArg Subtype.val hp)
  · rintro ⟨hS, h⟩
    refine ⟨⟨q, hS⟩, ?_, rfl⟩
    rcases h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

end Segment

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

section Topologies

universe v w z

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type v} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type z} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Each derivative in each preferred chart depends continuously on the map. -/
theorem continuous_chartDerivative (x : M) (k : ℕ) :
    Continuous[smoothMapTopology E I M, _] fun f : C^∞⟮I, M; 𝓘(ℝ, E), E⟯ =>
      chartDerivative E I M f x k :=
  continuous_iInf_dom (i := (x, k)) continuous_induced_dom

/-- The value at a point depends continuously on the map and the point. -/
theorem continuous_eval [FiniteDimensional ℝ F] :
    Continuous fun p : Emb E I M × M => (p.1.1 : M → E) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨f, x⟩ => ?_
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have : LocallyCompactSpace (extChartAt I x).target := by
    refine IsLocallyClosed.locallyCompactSpace ?_
    rw [extChartAt_target]
    exact ⟨_, _, (chartAt H x).open_target.preimage I.continuous_symm, I.isClosed_range, rfl⟩
  let s := (extChartAt I x).source
  have hs : s ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have h1 : Continuous fun f : Emb E I M => chartDerivative E I M f.1 x 0 :=
    @Continuous.comp _ _ _ _ (smoothMapTopology E I M) _ _ _ (continuous_chartDerivative x 0)
      continuous_induced_dom
  have h2 : Continuous fun p : Emb E I M × s =>
      chartDerivative E I M p.1.1 x 0 ⟨extChartAt I x p.2, (extChartAt I x).map_source p.2.2⟩ :=
    ContinuousEval.continuous_eval.comp ((h1.comp continuous_fst).prodMk
      (((continuousOn_extChartAt x).comp_continuous (continuous_subtype_val.comp continuous_snd)
        fun p => p.2.2).subtype_mk _))
  have h3 : Continuous fun p : Emb E I M × s => (p.1.1 : M → E) p.2 := by
    refine ((continuous_eval_const (fun _ : Fin 0 => (0 : F))).comp h2).congr fun p => ?_
    change iteratedFDerivWithin ℝ 0 (⇑p.1.1 ∘ (extChartAt I x).symm) (extChartAt I x).target
      (extChartAt I x p.2) (fun _ => (0 : F)) = _
    rw [iteratedFDerivWithin_zero_apply, Function.comp_apply, (extChartAt I x).left_inv p.2.2]
  have h4 : ContinuousOn (fun p : Emb E I M × M => (p.1.1 : M → E) p.2) (univ ×ˢ s) :=
    continuousOn_iff_continuous_domRestrict.2 (h3.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)))
  exact h4.continuousAt (prod_mem_nhds Filter.univ_mem hs)

/-- The submanifolds that miss a closed set form an open set of the image topology. -/
theorem isOpen_imageTopology_inter_eq_empty [FiniteDimensional ℝ F] (S : Set (Set E)) {K : Set E}
    (hK : IsClosed K) : IsOpen[imageTopology E I S] {N | ((N : S) : Set E) ∩ K = ∅} := by
  refine (isOpen_imageTopology_iff _ _).2 fun N _ _ _ _ => ?_
  have hc : IsClosed (Prod.fst '' ((fun p : {f : Emb E I N // range f.1 ∈ S} × N =>
      (p.1.1.1 : N → E) p.2) ⁻¹' K)) :=
    isClosedMap_fst_of_compactSpace _ (hK.preimage (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  convert hc.isOpen_compl using 1
  ext f
  simp [eq_empty_iff_forall_notMem]

/-- The submanifolds of `Sub₀(V)` that miss a closed set form an open set. -/
theorem isOpen_closedSubmanifolds_inter_eq_empty (V : Type u) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) [NeZero n] {K : Set V} (hK : IsClosed K) :
    IsOpen[(subTopologies V n).1] {N | (N : Set V) ∩ K = ∅} :=
  isOpen_imageTopology_inter_eq_empty _ hK

/-- The submanifolds of `Sub(V)` that miss a closed set form an open set. -/
theorem isOpen_properSubmanifolds_inter_eq_empty (V : Type u) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) [NeZero n] {K : Set (V × ℝ)} (hK : IsClosed K) :
    IsOpen[(subTopologies V n).2] {N | (N : Set (V × ℝ)) ∩ K = ∅} :=
  isOpen_imageTopology_inter_eq_empty _ hK

omit [IsManifold I ∞ M] in
/-- A translate of a smooth embedding is a smooth embedding. -/
theorem isSmoothEmbedding_add_const {f : M → E} (hf : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ f) (v : E) :
    IsSmoothEmbedding I 𝓘(ℝ, E) ∞ fun x => f x + v := by
  obtain ⟨C, _, _, hC⟩ := hf.isImmersion
  refine ⟨IsImmersionOfComplement.isImmersion (F := C) fun x => ?_,
    (Homeomorph.addRight v).isEmbedding.comp hf.isEmbedding⟩
  have h := hC x
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (hf.contMDiff.continuous.add continuous_const).continuousAt h.equiv h.domChart
    ((Homeomorph.addRight (-v)).toOpenPartialHomeomorph ≫ₕ h.codChart) h.mem_domChart_source
    (by simpa [mfld_simps] using h.mem_codChart_source) h.domChart_mem_maximalAtlas ?_ ?_
  · have hψ := h.codChart_mem_maximalAtlas
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      have h1 := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hψ)
      have h3 := h1.comp (contDiff_id.add (contDiff_const (c := -v))).contDiffOn
        (s := (fun y : E => y + -v) ⁻¹' h.codChart.source) fun y hy => hy
      simpa [mfld_simps, Function.comp_def] using! h3
    · rw [contMDiffOn_iff_contDiffOn]
      have h2 := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hψ)
      have h3 := h2.add (contDiffOn_const (c := v))
      simpa [mfld_simps, Function.comp_def, Homeomorph.addRight_symm, sub_eq_add_neg] using! h3
  · intro u hu
    have hw := h.writtenInCharts hu
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    simpa [add_assoc] using hw

/-- The translates of an embedded compact manifold form a continuous curve of the image
topology. -/
theorem continuous_imageTopology_translate (S : Set (Set E)) (N : Type u) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N] {f : N → E} (hf : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ f) (v : E)
    (hS : ∀ s : ℝ, range (fun x => f x + s • v) ∈ S) :
    Continuous[_, imageTopology E I S] fun s : ℝ => (⟨_, hS s⟩ : S) := by
  let g : ℝ → C^∞⟮I, N; 𝓘(ℝ, E), E⟯ := fun s =>
    ⟨fun x => f x + s • v, (isSmoothEmbedding_add_const hf (s • v)).contMDiff⟩
  have hg : Continuous[_, smoothMapTopology E I N] g := by
    refine continuous_iInf_rng.2 fun p => continuous_induced_rng.2
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    obtain ⟨x, k⟩ := p
    let φ := f ∘ (extChartAt I x).symm
    let T := (extChartAt I x).target
    have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target x
    have hφ : ContDiffOn ℝ ∞ φ T := contMDiffOn_iff_contDiffOn.1
      (hf.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
    have hadd : ∀ (s : ℝ) (z : T), iteratedFDerivWithin ℝ k (fun y => φ y + s • v) T z =
        iteratedFDerivWithin ℝ k φ T z + iteratedFDerivWithin ℝ k (fun _ => s • v) T z :=
      fun s z => iteratedFDerivWithin_add_apply ((hφ z z.2).of_le (mod_cast le_top))
        contDiffWithinAt_const hT z.2
    have hc : Continuous fun q : ℝ × T =>
        iteratedFDerivWithin ℝ k φ T q.2 + iteratedFDerivWithin ℝ k (fun _ => q.1 • v) T q.2 := by
      refine Continuous.add ((continuousOn_iff_continuous_domRestrict.1
        (hφ.continuousOn_iteratedFDerivWithin (mod_cast le_top) hT)).comp continuous_snd) ?_
      cases k with
      | zero =>
        simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def]
        exact (continuousMultilinearCurryFin0 ℝ F E).symm.continuous.comp
          (continuous_fst.smul continuous_const)
      | succ k =>
        simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply]
        exact continuous_const
    exact hc.congr fun q => (hadd q.1 q.2).symm
  let e : ℝ → Emb E I N := fun s => ⟨g s, isSmoothEmbedding_add_const hf (s • v)⟩
  have he : Continuous e := continuous_induced_rng.2 hg
  have hE : Continuous fun s => (⟨e s, hS s⟩ : {e : Emb E I N // range e.1 ∈ S}) :=
    he.subtype_mk _
  exact @Continuous.comp _ _ _ _ _ (imageTopology E I S) _ _
    (continuous_iSup_rng (i := N) <| continuous_iSup_rng (i := ‹_›) <| continuous_iSup_rng (i := ‹_›) <|
      continuous_iSup_rng (i := ‹_›) <| continuous_iSup_rng (i := ‹_›) continuous_coinduced_rng) hE

/-- A closed submanifold moves continuously under translation. -/
theorem continuous_closedSubmanifolds_translate (V : Type u) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) [NeZero n] {N : Set V} (hN : N ∈ closedSubmanifolds V n) (v : V)
    (h : ∀ s : ℝ, (· + s • v) '' N ∈ closedSubmanifolds V n) :
    Continuous[_, (subTopologies V n).1] fun s : ℝ =>
      (⟨_, h s⟩ : closedSubmanifolds V n) := by
  obtain ⟨⟨-, -, cs, hm, hemb⟩, hK⟩ := hN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hK
  have e : ∀ s : ℝ, range (fun x : N => (x : V) + s • v) = (· + s • v) '' N := fun s => by
    rw [image_eq_range]
  have hc := continuous_imageTopology_translate (closedSubmanifolds V n) N hemb v
    fun s => by rw [e]; exact h s
  refine Continuous.congr (Y := closedSubmanifolds V n) hc fun s => Subtype.ext (e s)

/-- A bordism moves continuously under horizontal translation. -/
theorem continuous_properSubmanifolds_translate (V : Type u) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) [NeZero n] {N : Set (V × ℝ)} (hN : N ∈ properSubmanifolds V n)
    (v : V) (h : ∀ s : ℝ, (· + s • (v, (0 : ℝ))) '' N ∈ properSubmanifolds V n) :
    Continuous[_, (subTopologies V n).2] fun s : ℝ =>
      (⟨_, h s⟩ : properSubmanifolds V n) := by
  obtain ⟨hK, -, cs, hm, hemb, -⟩ := hN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hK
  have e : ∀ s : ℝ, range (fun x : N => (x : V × ℝ) + s • (v, (0 : ℝ))) =
      (· + s • (v, (0 : ℝ))) '' N := fun s => by
    rw [image_eq_range]
  have hc := continuous_imageTopology_translate (properSubmanifolds V n) N hemb (v, (0 : ℝ))
    fun s => by rw [e]; exact h s
  refine Continuous.congr (Y := properSubmanifolds V n) hc fun s => Subtype.ext (e s)

/-- The segments `{s} × [0, 1]` form a continuous curve in `Sub(ℝ)` for `n = 1`. -/
theorem continuous_properSubmanifolds_segment :
    Continuous[_, (subTopologies ℝ 1).2] fun s : ℝ =>
      (⟨({s} : Set ℝ) ×ˢ Icc (0 : ℝ) 1, segment_mem_properSubmanifolds s⟩ :
        properSubmanifolds ℝ 1) := by
  have e : ∀ s : ℝ, (· + s • ((1 : ℝ), (0 : ℝ))) '' (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) =
      ({s} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := fun s => by
    ext ⟨a, b⟩
    simp [← sub_eq_add_neg, sub_eq_zero]
  have h := continuous_properSubmanifolds_translate ℝ 1 (segment_mem_properSubmanifolds (0 : ℝ))
    (1 : ℝ) fun s => by rw [e]; exact segment_mem_properSubmanifolds s
  exact Continuous.congr (Y := properSubmanifolds ℝ 1) h fun s => Subtype.ext (e s)

/-- The segments over `0` and `1` differ, so the curve of segments is not constant. -/
theorem segment_zero_ne_one :
    (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ≠ ({1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := fun h => by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by simp
  rw [h] at h0
  simp at h0

/-- In an image topology the homeomorphism type of a submanifold is locally constant. -/
theorem isOpen_imageTopology_homeomorph (S : Set (Set E)) (p : Prop → Prop) (P : Type u)
    [TopologicalSpace P] :
    IsOpen[imageTopology E I S] {N | p (Nonempty (((N : S) : Set E) ≃ₜ P))} := by
  refine (isOpen_imageTopology_iff _ _).2 fun M _ _ _ _ => ?_
  convert (isOpen_const (p := p (Nonempty (M ≃ₜ P)))) using 1
  ext f
  have e := f.1.2.isEmbedding.toHomeomorph
  exact Iff.of_eq (congrArg p (propext ⟨fun ⟨g⟩ => ⟨e.trans g⟩, fun ⟨g⟩ => ⟨e.symm.trans g⟩⟩))

/-- Both topologies of `subTopologies` keep the homeomorphism type locally constant, so they
are finer than the Hausdorff distance on compact sets. -/
theorem isOpen_subTopologies_homeomorph (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) [NeZero n] (P : Type u) [TopologicalSpace P] :
    IsOpen[(subTopologies V n).1] {N | Nonempty ((N : Set V) ≃ₜ P)} ∧
      IsOpen[(subTopologies V n).1] {N | ¬ Nonempty ((N : Set V) ≃ₜ P)} ∧
      IsOpen[(subTopologies V n).2] {N | Nonempty ((N : Set (V × ℝ)) ≃ₜ P)} ∧
      IsOpen[(subTopologies V n).2] {N | ¬ Nonempty ((N : Set (V × ℝ)) ≃ₜ P)} :=
  ⟨isOpen_imageTopology_homeomorph _ id P, isOpen_imageTopology_homeomorph _ Not P,
    isOpen_imageTopology_homeomorph _ id P, isOpen_imageTopology_homeomorph _ Not P⟩

/-- In `Sub₀(V)` for `n = 1`, the number of points is locally constant. -/
theorem isOpen_closedSubmanifolds_ncard (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) : IsOpen[(subTopologies V 1).1] {N | (N : Set V).ncard = k} := by
  refine (isOpen_imageTopology_iff _ _).2 fun M _ _ _ _ => ?_
  convert (isOpen_const (p := Nat.card M = k)) using 1
  ext f
  exact Iff.of_eq (congrArg (· = k) (by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective f.1.2.isEmbedding.injective]))

/-- The quotient criterion: a set is open in `Sub₀(V)` exactly when, for every compact manifold,
the smooth embeddings with image in it are open in the weak `C^∞` topology. -/
theorem isOpen_subTopologies_fst_iff (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) [NeZero n] (U : Set (closedSubmanifolds V n)) :
    IsOpen[(subTopologies V n).1] U ↔ ∀ (M : Type u) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) M) (_ : IsManifold (𝓡 (n - 1)) ∞ M)
      (_ : CompactSpace M),
      IsOpen ((fun f : {f : Emb V (𝓡 (n - 1)) M // range f.1 ∈ closedSubmanifolds V n} =>
        (⟨range f.1.1, f.2⟩ : closedSubmanifolds V n)) ⁻¹' U) :=
  isOpen_imageTopology_iff _ _

/-- For smooth functions on the line, the derivative at `0` is continuous: the topology is not
that of uniform convergence on compact sets alone. -/
theorem continuous_deriv_zero :
    Continuous[smoothMapTopology ℝ 𝓘(ℝ) ℝ, _] fun f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ => deriv f 0 := by
  let _ := smoothMapTopology ℝ 𝓘(ℝ) ℝ
  have h : Continuous fun f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ =>
      chartDerivative ℝ 𝓘(ℝ) ℝ f 0 1 ⟨0, by simp [chartAt_self_eq]⟩ (fun _ => 1) :=
    (continuous_eval_const _).comp ((continuous_eval_const _).comp (continuous_chartDerivative 0 1))
  refine h.congr fun f => ?_
  change iteratedFDerivWithin ℝ 1 _ _ _ (fun _ => (1 : ℝ)) = _
  simp [chartAt_self_eq, iteratedFDerivWithin_univ, iteratedFDeriv_one_apply]

end Topologies

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [NeZero n]

/-- Each `SemiCob(n)^V_•` maps injectively into `semiCobColim`. -/
theorem semiCobColim_ι_injective (V : Submodule ℝ W) [FiniteDimensional ℝ V]
    (k : SemiSimplexCategoryᵒᵖ) :
    Function.Injective (fun x : (semiCob V n).obj k =>
      ((semiCobColimι W n V).app k x : (semiCobColim W n).obj k)) :=
  fun _ _ h => Subtype.ext (pushPair_injective (congrArg Subtype.val h))

/-- Every simplex of `semiCobColim` comes from a finite-dimensional subspace. -/
theorem semiCobColim_exists_eq {k : SemiSimplexCategoryᵒᵖ} (p : (semiCobColim W n).obj k) :
    ∃ (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V) (x : (semiCob V n).obj k),
      (semiCobColimι W n V).app k x = p := by
  obtain ⟨p, V, hV, x, hx⟩ := p
  exact ⟨V, hV, x, Subtype.ext hx⟩

/-- A simplex of `semiCobColim` lies in `V × ℝ` for some finite-dimensional `V ⊆ W`, also when
`W` is infinite-dimensional. -/
theorem semiCobColim_subset_prod {k : SemiSimplexCategoryᵒᵖ} (p : (semiCobColim W n).obj k) :
    ∃ V : Submodule ℝ W, FiniteDimensional ℝ V ∧
      (Subtype.val p).2 ⊆ (V : Set W) ×ˢ (univ : Set ℝ) := by
  obtain ⟨p, V, hV, x, hx⟩ := p
  refine ⟨V, hV, fun q hq => ?_⟩
  have hq' : q ∈ p.2 := hq
  rw [← hx] at hq'
  obtain ⟨r, -, rfl⟩ := hq'
  exact ⟨r.1.2, mem_univ _⟩

/-- The universal property of `semiCobColim` in each degree: continuous maps on all
`SemiCob(n)^V_k` that agree on simplices with the same manifold in `W × ℝ` come from exactly one
continuous map on `SemiCob(n)_k`. -/
theorem semiCobColim_desc {X : TopCat.{u}} (k : SemiSimplexCategoryᵒᵖ)
    (h : ∀ (V : Submodule ℝ W) [FiniteDimensional ℝ V], C((semiCob V n).obj k, X))
    (hh : ∀ (V V' : Submodule ℝ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
      (x : (semiCob V n).obj k) (x' : (semiCob V' n).obj k),
      (semiCobColimι W n V).app k x = (semiCobColimι W n V').app k x' → h V x = h V' x') :
    ∃! g : C((semiCobColim W n).obj k, X), ∀ (V : Submodule ℝ W) [FiniteDimensional ℝ V]
      (x : (semiCob V n).obj k), g ((semiCobColimι W n V).app k x) = h V x := by
  choose V hV x hx using semiCobColim_exists_eq (W := W) (n := n) (k := k)
  have key : ∀ (U : Submodule ℝ W) (hU : FiniteDimensional ℝ U) (y : (semiCob U n).obj k),
      @h _ (hV ((semiCobColimι W n U).app k y)) (x ((semiCobColimι W n U).app k y)) = h U y :=
    fun U hU y => @hh _ U (hV _) hU _ y (hx _)
  refine ⟨⟨fun p => @h (V p) (hV p) (x p), ?_⟩, fun U hU y => key U hU y, fun g hg => ?_⟩
  · refine continuous_iSup_dom.2 fun U => continuous_coinduced_dom.2 ?_
    have := U.2
    exact (h U.1).continuous.congr fun y => (key U.1 U.2 y).symm
  · ext p
    have := hV p
    conv_lhs => rw [← hx p]
    exact hg (V p) (x p)

/-- The times of a simplex are continuous on `semiCobColim`, and in each degree it has the empty
bordism at all strictly increasing times. -/
theorem semiCobColim_time_empty (k : SemiSimplexCategoryᵒᵖ) :
    Continuous (fun p : (semiCobColim W n).obj k => (Subtype.val p).1) ∧
      ∀ t : Fin (k.unop.len + 1) → ℝ, StrictMono t →
        ∃ p : (semiCobColim W n).obj k, Subtype.val p = (t, ∅) :=
  ⟨continuous_semiCobColim_time, fun _ ht => exists_semiCobColim_empty ht⟩

/-- In `semiCobColim` over the plane the point `((2, 0), 3)` at time `3` and the empty manifold are
two vertices, and no vertex at time `3` has the point `((2, 0), 4)`. -/
theorem semiCobColim_vertices_plane :
    (∃ p q : (semiCobColim (ℝ × ℝ) 1).obj (Opposite.op ⦋0⦌ₛ),
      Subtype.val p = (![3], singleton (((2 : ℝ), (0 : ℝ)), (3 : ℝ))) ∧
        Subtype.val q = (![3], ∅) ∧ p ≠ q) ∧
    ¬ ∃ p : (semiCobColim (ℝ × ℝ) 1).obj (Opposite.op ⦋0⦌ₛ),
      Subtype.val p = (![3], singleton (((2 : ℝ), (0 : ℝ)), (4 : ℝ))) :=
  semiCobColimLevel_axis_point_not_high

/-- Over the infinite-dimensional `ℓ²` the segment `{0} × [0, 1]` at the times `0 < 1` is an edge
of `semiCobColim`, coming from the line through the first unit sequence. -/
theorem semiCobColim_segment_sequences :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) ∧
      ∃ p : (semiCobColim (lp (fun _ : ℕ => ℝ) 2) 1).obj (Opposite.op ⦋1⦌ₛ),
        Subtype.val p = (![0, 1], {q | q.1 = 0 ∧ q.2 ∈ Icc 0 1}) := by
  refine ⟨EmbeddedBordismRegimeColim.not_finiteDimensional_lp_two, ?_⟩
  let V := ℝ ∙ (lp.single 2 0 1 : lp (fun _ : ℕ => ℝ) 2)
  refine ⟨⟨(![0, 1], {q | q.1 = 0 ∧ q.2 ∈ Icc 0 1}), V, inferInstance,
    ⟨(![0, 1], {q | q.1 = 0 ∧ q.2 ∈ Icc 0 1}),
      (EmbeddedBordismRegimeColim.segment_mem_semiCob V).2⟩, Prod.ext rfl ?_⟩, rfl⟩
  ext ⟨w, s⟩
  constructor
  · rintro ⟨⟨v, r⟩, ⟨hv, hr⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨congrArg Subtype.val hv, hr⟩
  · rintro ⟨hw, hs⟩
    exact ⟨(0, s), ⟨rfl, hs⟩, Prod.ext hw.symm rfl⟩

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [NeZero n]

/-- In degree `0` of `semiCobColim` the empty manifolds form an open and closed set: the topology
sees the manifold, not only its time. -/
theorem semiCobColim_isClopen_empty :
    IsClopen ((fun p : (semiCobColim W n).obj (Opposite.op ⦋0⦌ₛ) => (Subtype.val p).2) ⁻¹'
      {∅}) := by
  have key : ∀ V : {V : Submodule ℝ W // FiniteDimensional ℝ V},
      IsClopen ((fun x : SemiCob V.1 n 0 => (pushPair W x.1).2) ⁻¹' {∅}) := by
    intro V
    have h := isClopen_singleton_empty.preimage
      (continuous_snd.comp (semiCobZeroHomeomorph (V := V.1) (n := n)).continuous)
    convert h using 1
    ext x
    have hx : x.1.2 = {v | (v, x.1.1 0) ∈ x.1.2} ×ˢ {x.1.1 0} := ((isSemiCob_zero_iff _ _).1 x.2).1
    constructor
    · intro h0
      have h1 : x.1.2 = ∅ := image_eq_empty.1 h0
      refine mem_singleton_iff.2 (Subtype.ext (?_ : {v | (v, x.1.1 0) ∈ x.1.2} = ∅))
      rw [h1]
      rfl
    · intro h0
      have h1 : {v | (v, x.1.1 0) ∈ x.1.2} = ∅ := congrArg Subtype.val h0
      show _ '' x.1.2 = ∅
      rw [hx, h1, empty_prod, image_empty]
  refine ⟨⟨isOpen_iSup_iff.2 fun V => isOpen_coinduced.2 ?_⟩,
    isOpen_iSup_iff.2 fun V => isOpen_coinduced.2 (key V).isOpen⟩
  exact (key V).isClosed.isOpen_compl

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} [NeZero n]

/-- A point `c` of the line is a closed `0`-submanifold of the line. -/
theorem singleton_mem_closedSubmanifolds (c : ℝ) : ({c} : Set ℝ) ∈ closedSubmanifolds ℝ 1 := by
  let e : ({c} : Set ℝ) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨c, rfl⟩
      left_inv := fun x => Subtype.ext x.2.symm
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ({c} : Set ℝ) :=
    e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  have hM : IsManifold (𝓡 0) ∞ ({c} : Set ℝ) :=
    e.toOpenPartialHomeomorph.isManifold_singleton (by simp)
  have hshift : (Homeomorph.addRight (-c)).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ => p + -c := by fun_prop
    have h2 : ContDiff ℝ ∞ fun p : ℝ => p + - -c := by fun_prop
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ h1.contMDiff.contMDiffOn
      h2.contMDiff.contMDiffOn
  refine ⟨⟨isClosed_singleton, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
    inferInstance, hM, ⟨?_, IsEmbedding.subtypeVal⟩⟩, isCompact_singleton⟩
  refine IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.uniqueProd ℝ ℝ (EuclideanSpace ℝ (Fin 0)))
    (chartAt (EuclideanSpace ℝ (Fin 0)) x) (Homeomorph.addRight (-c)).toOpenPartialHomeomorph
    (mem_chart_source _ x) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _) hshift ?_
  intro z _
  have hz : ((e.symm z : ({c} : Set ℝ)) : ℝ) = c := (e.symm z).2
  simp
  rw [hz, add_neg_cancel]

/-- Horizontal translation moves a simplex of `semiCob` continuously, in every degree. -/
theorem continuous_semiCob_translate {k : SemiSimplexCategoryᵒᵖ} (x : (semiCob V n).obj k) (v : V)
    (h : ∀ s : ℝ, IsSemiCob V n (Subtype.val x).1
      ((· + s • (v, (0 : ℝ))) '' (Subtype.val x).2)) :
    Continuous (fun s : ℝ => (⟨((Subtype.val x).1, (· + s • (v, (0 : ℝ))) '' (Subtype.val x).2),
      h s⟩ : (semiCob V n).obj k)) := by
  obtain ⟨⟨t, M⟩, ht, hsub, hs, hp⟩ := x
  have hslice : ∀ (s : ℝ) i, {w | (w, t i) ∈ (· + s • (v, (0 : ℝ))) '' M} =
      (· + s • v) '' {w | (w, t i) ∈ M} := fun s i => by
    ext w
    constructor
    · rintro ⟨⟨a, b⟩, hab, he⟩
      have h1 : a + s • v = w := congrArg Prod.fst he
      have h2 : b = t i := by simpa using congrArg Prod.snd he
      exact ⟨a, by show (a, t i) ∈ M; rwa [← h2], h1⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(a, t i), ha, Prod.ext rfl (by simp)⟩
  have hpiece : ∀ (s : ℝ) i j, rescale V (t i) (t j)
      ((· + s • (v, (0 : ℝ))) '' M ∩ slab V (t i) (t j)) =
        (· + s • (v, (0 : ℝ))) '' rescale V (t i) (t j) (M ∩ slab V (t i) (t j)) := fun s i j => by
    ext ⟨w, r⟩
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, he⟩, hr⟩
      have h1 : a + s • v = w := congrArg Prod.fst he
      have h2 : b = t i + (t j - t i) * r := by simpa using congrArg Prod.snd he
      refine ⟨(a, r), ⟨?_, ?_⟩, Prod.ext h1 (by simp)⟩
      · show (a, t i + (t j - t i) * r) ∈ M
        rwa [← h2]
      · exact hr
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩
      have h1 : a + s • v = w := congrArg Prod.fst he
      have h2 : b = r := by simpa using congrArg Prod.snd he
      subst h2
      exact ⟨⟨(a, t i + (t j - t i) * b), ha, Prod.ext h1 (by simp)⟩, hb⟩
  let _ : TopologicalSpace ((Fin (k.unop.len + 1) → ℝ) × Set (V × ℝ)) :=
    TopologicalSpace.generateFrom (slabGenerators V n k.unop.len)
  refine continuous_induced_rng.2 (continuous_generateFrom_iff.2 ?_)
  rintro U ((⟨O, hO, rfl⟩ | ⟨i, G, hG, rfl⟩) | ⟨i, j, G, hG, rfl⟩)
  · by_cases hO' : t ∈ O
    · convert isOpen_univ using 1
      exact eq_univ_of_forall fun _ => hO'
    · convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun _ => hO'
  · have hm : ∀ s : ℝ, (· + s • v) '' {w | (w, t i) ∈ M} ∈ closedSubmanifolds V n := fun s => by
      rw [← hslice]
      exact (h s).2.2.1 i
    convert (continuous_closedSubmanifolds_translate V n (hs i) v hm).isOpen_preimage G hG using 1
    ext s
    exact exists_mem_congr (hslice s i) |>.trans ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hm s, hx⟩⟩
  · by_cases hij : i < j
    · have hm : ∀ s : ℝ, (· + s • (v, (0 : ℝ))) '' rescale V (t i) (t j) (M ∩ slab V (t i) (t j)) ∈
          properSubmanifolds V n := fun s => by
        rw [← hpiece]
        exact ((h s).2.2.2 i j hij).1
      convert (continuous_properSubmanifolds_translate V n (hp i j hij).1 v hm).isOpen_preimage G hG
        using 1
      ext s
      exact ⟨fun ⟨_, hx⟩ => ((exists_mem_congr (hpiece s i j)).1 hx).2,
        fun hx => ⟨ht hij, (exists_mem_congr (hpiece s i j)).2 ⟨hm s, hx⟩⟩⟩
    · convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun _ hx => hij (ht.lt_iff_lt.1 hx.1)

/-- The segment over `a` with the times `0 < 1` is an edge of `semiCob` over the line. -/
theorem isSemiCob_segment (a : ℝ) : IsSemiCob ℝ 1 ![0, 1] (({a} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  have hcut : ({a} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ∩ slab ℝ 0 1 = ({a} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    inter_eq_left.2 fun p hp => hp.2
  refine ⟨fun i j h => ?_, fun p hp => hp.2, fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have e : {v | (v, (![0, 1] : Fin 2 → ℝ) i) ∈ ({a} : Set ℝ) ×ˢ Icc (0 : ℝ) 1} = {a} := by
      fin_cases i <;> simp
    rw [e]
    exact singleton_mem_closedSubmanifolds a
  fin_cases i <;> fin_cases j <;> simp at h
  refine ⟨?_, fun l _ _ => ?_⟩
  · convert segment_mem_properSubmanifolds a using 1
    ext ⟨v, s⟩
    simp [rescale, slab]
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hcut]
  fin_cases l
  · rintro x ⟨hx0, -⟩ hx
    have hd : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) (hasDerivAt_id (0 : ℝ))
    refine ⟨fun s => (x.1, s), by fun_prop, Prod.ext rfl hx.symm, ?_, by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    exact ⟨hx0, hs.1, hs.2.le⟩
  · rintro x ⟨hx0, -⟩ hx
    have hd : HasDerivAt (fun s : ℝ => (x.1, 1 - s)) ((0 : ℝ), (-1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    refine ⟨fun s => (x.1, 1 - s), by fun_prop, Prod.ext rfl (by simp [hx]), ?_,
      by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    exact ⟨hx0, by linarith [hs.2], by linarith [hs.1]⟩

/-- In `semiCob` over the line the segments `{s} × [0, 1]` form a continuous curve of edges, so the
levels above `0` are not discrete. -/
theorem exists_semiCob_moving_segment :
    ∃ c : ℝ → (semiCob ℝ 1).obj (Opposite.op ⦋1⦌ₛ), Continuous c ∧
      ∀ s, Subtype.val (c s) = (![0, 1], ({s} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  have e : ∀ s : ℝ, (· + s • ((1 : ℝ), (0 : ℝ))) '' (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) =
      ({s} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := fun s => by
    ext ⟨a, b⟩
    simp [← sub_eq_add_neg, sub_eq_zero]
  exact ⟨_, continuous_semiCob_translate (k := Opposite.op ⦋1⦌ₛ)
    (⟨(![0, 1], ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1), isSemiCob_segment 0⟩ : SemiCob ℝ 1 1) (1 : ℝ)
    (fun s => (e s).symm ▸ isSemiCob_segment s), fun s => Prod.ext rfl (e s)⟩

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

/-- The horizontal segment `[0, 1] × {0}` has its two end points on an end level, but its interior
points lie there too, so it is not proper. -/
theorem horizontalSegment_not_mem_properSubmanifolds :
    Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∉ properSubmanifolds ℝ 1 := by
  rintro ⟨-, -, cs, hM, -, hb⟩
  let x : (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) : Set (ℝ × ℝ)) :=
    ⟨(1 / 2, 0), ⟨by norm_num, rfl⟩⟩
  set e := chartAt (EuclideanHalfSpace 1) x
  have h0 : ∀ y ∈ e.source, ((𝓡∂ 1) (e y)) 0 = 0 := fun y hy => by
    have hbd : (𝓡∂ 1).IsBoundaryPoint y := by
      obtain ⟨z, hz, hzy⟩ := hb.symm.subset ⟨y.2, Or.inl y.2.2⟩
      rwa [Subtype.ext hzy] at hz
    have h1 : (𝓡∂ 1) (e y) ∈ range (𝓡∂ 1) := mem_range_self _
    have h2 : (𝓡∂ 1) (e y) ∉ interior (range (𝓡∂ 1)) := fun h =>
      ((𝓡∂ 1).isBoundaryPoint_iff_not_isInteriorPoint y).1 hbd
        (((𝓡∂ 1).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hy).2
          (e.mem_interior_extend_target (e.map_source hy) h))
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h2
    exact le_antisymm (le_of_not_gt h2) h1
  have hs : e.source = {x} := by
    refine Subset.antisymm (fun y hy => e.injOn hy (mem_chart_source _ x) ?_)
      (singleton_subset_iff.2 (mem_chart_source _ x))
    refine (𝓡∂ 1).injective ?_
    ext i
    rw [Subsingleton.elim i 0, h0 y hy, h0 x (mem_chart_source _ x)]
  have ho : IsOpen {x} := hs ▸ e.open_source
  have : PreconnectedSpace (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) : Set (ℝ × ℝ)) :=
    Subtype.preconnectedSpace (isPreconnected_Icc.prod isPreconnected_singleton)
  have hu := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty x)
  have h := hu.symm.subset (mem_univ
    (⟨(0, 0), ⟨by norm_num, rfl⟩⟩ : (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) : Set (ℝ × ℝ))))
  have h' := congrArg (fun q : ℝ × ℝ => q.1) (congrArg Subtype.val (mem_singleton_iff.1 h))
  norm_num [x] at h'

/-- For every `k` the segment over a point is a simplex of `semiCob` at all strictly increasing
times. -/
theorem isSemiCob_segment_times {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : StrictMono t) (a : ℝ) :
    IsSemiCob ℝ 1 t (({a} : Set ℝ) ×ˢ Icc (t 0) (t (Fin.last k))) := by
  refine ⟨ht, fun p hp => hp.2, fun i => ?_, fun i j hij => ?_⟩
  · have e : {v | (v, t i) ∈ ({a} : Set ℝ) ×ˢ Icc (t 0) (t (Fin.last k))} = {a} := by
      ext v
      simp [ht.monotone (Fin.zero_le i), ht.monotone (Fin.le_last i)]
    rw [e]
    exact singleton_mem_closedSubmanifolds a
  have h0 := ht.monotone (Fin.zero_le i)
  have h1 := ht.monotone (Fin.le_last j)
  have hd := ht hij
  have hcut : ({a} : Set ℝ) ×ˢ Icc (t 0) (t (Fin.last k)) ∩ slab ℝ (t i) (t j) =
      ({a} : Set ℝ) ×ˢ Icc (t i) (t j) := by
    ext ⟨v, r⟩
    simp only [slab, mem_inter_iff, mem_prod, mem_preimage, mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h0.trans h.2.1, h.2.2.trans h1⟩, h.2⟩⟩
  rw [hcut]
  refine ⟨?_, fun l hil hlj => ?_⟩
  · convert segment_mem_properSubmanifolds a using 1
    ext ⟨v, r⟩
    simp only [rescale, mem_preimage, mem_prod, mem_Icc]
    constructor <;> rintro ⟨hv, ha, hb⟩ <;> refine ⟨hv, ?_, ?_⟩ <;> nlinarith
  rintro x ⟨hx0, -⟩ hx
  have hl0 := ht.monotone hil
  rcases hlj.lt_or_eq with hlt | rfl
  · have hd' : HasDerivAt (fun s : ℝ => (x.1, t l + s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) ((hasDerivAt_id (0 : ℝ)).const_add _)
    refine ⟨fun s => (x.1, t l + s), by fun_prop, Prod.ext rfl (by simp [hx]), ?_,
      by simp [hd'.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (sub_pos.2 (ht hlt))] with s hs
    exact ⟨hx0, by linarith [hs.1], by linarith [hs.2]⟩
  · have hd' : HasDerivAt (fun s : ℝ => (x.1, t l - s)) ((0 : ℝ), (-1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) ((hasDerivAt_id (0 : ℝ)).const_sub _)
    refine ⟨fun s => (x.1, t l - s), by fun_prop, Prod.ext rfl (by simp [hx]), ?_,
      by simp [hd'.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (sub_pos.2 hd)] with s hs
    exact ⟨hx0, by linarith [hs.2], by linarith [hs.1]⟩

/-- In `semiCob` over the line the segment over `a` is a simplex of every degree, and each face,
inner ones too, is the segment between the first and last time kept. -/
theorem exists_semiCob_segment_face {a b : SemiSimplexCategoryᵒᵖ} (θ : a ⟶ b) (c : ℝ)
    {t : Fin (a.unop.len + 1) → ℝ} (ht : StrictMono t) :
    ∃ x : (semiCob ℝ 1).obj a,
      Subtype.val x = (t, ({c} : Set ℝ) ×ˢ Icc (t 0) (t (Fin.last _))) ∧
      Subtype.val ((semiCob ℝ 1).map θ x) = (t ∘ SemiSimplexCategory.homEquiv θ.unop,
        ({c} : Set ℝ) ×ˢ Icc (t (SemiSimplexCategory.homEquiv θ.unop 0))
          (t (SemiSimplexCategory.homEquiv θ.unop (Fin.last _)))) := by
  refine ⟨(⟨(t, _), isSemiCob_segment_times ht c⟩ : SemiCob ℝ 1 a.unop.len), rfl,
    Prod.ext rfl ?_⟩
  ext ⟨v, r⟩
  change (_ ∧ _) ↔ _
  simp only [slab, mem_preimage, mem_prod, mem_Icc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (ht.monotone (Fin.zero_le _)).trans h.2.1,
    h.2.2.trans (ht.monotone (Fin.le_last _))⟩, h.2⟩⟩

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

/-- The bent arc `{(|s - 1/2|, s) | s ∈ [0, 1]}` joins the two ends and is topologically a proper
interval, but at its corner it is not smoothly embedded. -/
theorem cornerArc_not_mem_properSubmanifolds :
    (fun s : ℝ => (abs (s - 1 / 2), s)) '' Icc (0 : ℝ) 1 ∉ properSubmanifolds ℝ 1 := by
  rintro ⟨-, -, cs, hM, hemb, hb⟩
  let x : ((fun s : ℝ => (abs (s - 1 / 2), s)) '' Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ⟨(0, 1 / 2), 1 / 2, by norm_num, by simp⟩
  have hxi : (𝓡∂ 1).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    have h2 := (hb.subset ⟨x, hbd, rfl⟩).2
    norm_num [x] at h2
  obtain ⟨F, _, _, hF⟩ := hemb.isImmersion.isImmersionAt x
  set φ := hF.domChart
  set ψ := hF.codChart
  have hxφ : x ∈ φ.source := hF.mem_domChart_source
  have h0 : φ.extend (𝓡∂ 1) x ∈ interior (φ.extend (𝓡∂ 1)).target :=
    mem_interior_extend_target_of_mem_maximalAtlas (by simp)
      (IsManifold.chart_mem_maximalAtlas x) hF.domChart_mem_maximalAtlas (mem_chart_source _ x)
      hxφ (ModelWithCorners.isInteriorPoint_iff.1 hxi)
  let g : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    (hF.equiv : (EuclideanSpace ℝ (Fin 1) × F) →L[ℝ] ℝ × ℝ).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) F)
  let u₀ := φ.extend (𝓡∂ 1) x
  have key : ∀ u ∈ (φ.extend (𝓡∂ 1)).target, g u ∈ ψ.target ∧
      ψ.symm (g u) = ((φ.extend (𝓡∂ 1)).symm u : ℝ × ℝ) := fun u hu => by
    have hp : (φ.extend (𝓡∂ 1)).symm u ∈ φ.source := by
      have := (φ.extend (𝓡∂ 1)).map_target hu
      rwa [φ.extend_source] at this
    have hs := hF.source_subset_preimage_source hp
    have h1 := hF.writtenInCharts hu
    have h2 : ψ ((φ.extend (𝓡∂ 1)).symm u : ℝ × ℝ) = g u := by
      rw [show g u = hF.equiv (u, 0) from rfl]
      simpa using h1
    rw [← h2]
    exact ⟨ψ.map_source hs, ψ.left_inv hs⟩
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => u₀ + t • v
  have hL : HasDerivAt L v 0 := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u₀
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), L t ∈ (φ.extend (𝓡∂ 1)).target :=
    hL.continuousAt.preimage_mem_nhds (by
      rw [show L 0 = u₀ by simp [L]]
      exact mem_interior_iff_mem_nhds.1 h0)
  let γ : ℝ → ℝ × ℝ := fun t => ψ.symm (g (L t))
  have hL0 : L 0 = u₀ := by simp [L]
  have hγ0 : γ 0 = (0, 1 / 2) := by
    show ψ.symm (g (L 0)) = _
    rw [hL0, (key u₀ (interior_subset h0)).2,
      (φ.extend (𝓡∂ 1)).left_inv (by rwa [φ.extend_source])]
  have hgt : g (L 0) ∈ ψ.target := by rw [hL0]; exact (key u₀ (interior_subset h0)).1
  have hsymm : DifferentiableAt ℝ ψ.symm (g (L 0)) :=
    ((contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_symm_of_mem_maximalAtlas hF.codChart_mem_maximalAtlas)).differentiableOn
        (by simp)).differentiableAt (ψ.open_target.mem_nhds hgt)
  have hψ : DifferentiableAt ℝ ψ (γ 0) :=
    ((contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_of_mem_maximalAtlas hF.codChart_mem_maximalAtlas)).differentiableOn
        (by simp)).differentiableAt (ψ.open_source.mem_nhds (ψ.map_target hgt))
  have hγ : HasDerivAt γ (deriv γ 0) 0 :=
    (hsymm.comp 0 ((g.differentiableAt).comp 0 hL.differentiableAt)).hasDerivAt
  have hcorner : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = abs ((γ t).2 - 1 / 2) := hnear.mono fun t ht => by
    obtain ⟨s, -, hs⟩ := ((φ.extend (𝓡∂ 1)).symm (L t)).2
    show (ψ.symm (g (L t))).1 = abs ((ψ.symm (g (L t))).2 - 1 / 2)
    rw [(key _ ht).2, ← hs]
  have ha : HasDerivAt (fun t => (γ t).1) (deriv γ 0).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hb' : HasDerivAt (fun t => (γ t).2) (deriv γ 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have ha0 : (deriv γ 0).1 = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (hcorner.mono fun t ht => by
      show (γ 0).1 ≤ (γ t).1
      rw [hγ0, ht]
      exact abs_nonneg _) ha
  have hb0 : (deriv γ 0).2 = 0 := by
    refine hb'.unique (hasDerivAt_iff_isLittleO.2 ?_)
    have hl := hasDerivAt_iff_isLittleO.1 (ha0 ▸ ha)
    refine (Asymptotics.IsBigO.of_bound 1 (hcorner.mono fun t ht => ?_)).trans_isLittleO hl
    simp only [smul_zero, sub_zero, one_mul, Real.norm_eq_abs, ht, hγ0, abs_abs]
    exact le_rfl
  have hγ' : HasDerivAt γ 0 0 := by
    rw [← show deriv γ 0 = 0 from Prod.ext ha0 hb0]
    exact hγ
  have h1 : HasDerivAt (fun t => g (L t)) 0 0 := by
    have h := hψ.hasFDerivAt.comp_hasDerivAt 0 hγ'
    rw [map_zero] at h
    exact h.congr_of_eventuallyEq (hnear.mono fun t ht => (ψ.right_inv (key _ ht).1).symm)
  have h2 : g v = 0 := (g.hasFDerivAt.comp_hasDerivAt 0 hL).unique h1
  have h3 := congrArg (fun q : EuclideanSpace ℝ (Fin 1) × F => q.1 0)
    (hF.equiv.injective (h2.trans (map_zero hF.equiv).symm))
  simp [v] at h3

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity
open FurtherNotions.EmbeddedCut (continuous_piece isSemiCob_iff)
open scoped Manifold

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} [NeZero n]

/-- A derivative at an end is a derivative of the map, restricted to the boundary hyperplane and
followed by the projection to `V`, so it depends continuously on the map. -/
theorem continuous_endPoints_smoothMap {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (U : TopologicalSpace.Opens ((𝓡∂ n).boundary M)) :
    letI := BoundaryChart.boundaryChartedSpace n M
    haveI := BoundaryChart.isManifold_boundary n M
    ∀ (O : Set (Emb (V × ℝ) (𝓡∂ n) M))
      (G : O → Emb V (𝓡 (n - 1)) U), (∀ f x, (G f).1 x = (f.1.1 x.1.1).1) → Continuous G := by
  let _ := BoundaryChart.boundaryChartedSpace n M
  have := BoundaryChart.isManifold_boundary n M
  intro O G hG
  refine continuous_induced_rng.2 (continuous_iInf_rng.2 fun p => continuous_induced_rng.2 ?_)
  obtain ⟨x, k⟩ := p
  let y : M := x.1.1
  let ι := BoundaryChartChange.insertZeroL n
  let T := (extChartAt (𝓡∂ n) y).target
  let T' := (extChartAt (𝓡 (n - 1)) x).target
  have hT' : ∀ w ∈ T', w ∈ (BoundaryChart.boundaryChart y x.1).target ∧
      ((extChartAt (𝓡 (n - 1)) x).symm w).1.1 = (extChartAt (𝓡∂ n) y).symm (ι w) := by
    intro w hw
    have hw' : w ∈ ((chartAt (EuclideanSpace ℝ (Fin (n - 1))) x.1).subtypeRestr (s := U) ⟨x⟩).target := by
      simpa [T', TopologicalSpace.Opens.chartAt_eq] using hw
    have h1 := OpenPartialHomeomorph.subtypeRestr_target_subset _ _ hw'
    refine ⟨h1, ?_⟩
    have h2 := (chartAt (EuclideanSpace ℝ (Fin (n - 1))) x.1).subtypeRestr_symm_eqOn ⟨x⟩ hw'
    have h3 := BoundaryChart.coe_boundaryChart_symm_apply x.1 h1
    exact (congrArg Subtype.val h2.symm).trans h3
  have hTo : IsOpen T' := isOpen_extChartAt_target x
  have hιT : IsOpen (ι ⁻¹' T) := (BoundaryChart.boundaryChart y x.1).open_target
  let Φ : (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] (V × ℝ)) →
      (EuclideanSpace ℝ (Fin (n - 1)) [×k]→L[ℝ] V) := fun A =>
    (ContinuousLinearMap.fst ℝ V ℝ).compContinuousMultilinearMap
      (A.compContinuousLinearMap fun _ => ι)
  have hΦ : Continuous Φ :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _
      (ContinuousLinearMap.fst ℝ V ℝ)).continuous.comp
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin k => ι)).continuous
  let r : C(T', T) := ⟨fun w => ⟨ι w, (hT' w w.2).1⟩,
    (ι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have key : ∀ f : O, chartDerivative V (𝓡 (n - 1)) U (G f).1 x k =
      (ContinuousMap.mk Φ hΦ).comp ((chartDerivative (V × ℝ) (𝓡∂ n) M f.1.1 y k).comp r) := by
    intro f
    ext1 ⟨w, hw⟩
    have hF : ContDiffOn ℝ ∞ (⇑f.1.1 ∘ (extChartAt (𝓡∂ n) y).symm) T := contMDiffOn_iff_contDiffOn.1
      (f.1.1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm y))
    change iteratedFDerivWithin ℝ k (⇑(G f).1 ∘ (extChartAt (𝓡 (n - 1)) x).symm) T' w =
      Φ (iteratedFDerivWithin ℝ k (⇑f.1.1 ∘ (extChartAt (𝓡∂ n) y).symm) T (ι w))
    rw [iteratedFDerivWithin_congr (f := (ContinuousLinearMap.fst ℝ V ℝ) ∘
        ((⇑f.1.1 ∘ (extChartAt (𝓡∂ n) y).symm) ∘ ι))
        (fun z hz => by simp only [Function.comp_apply]; rw [hG, (hT' z hz).2]; rfl) hw,
      iteratedFDerivWithin_congr_set (s := (extChartAt (𝓡 (n - 1)) x).target) (t := ι ⁻¹' T) (Filter.eventuallyEq_of_mem
        (Filter.inter_mem (hTo.mem_nhds hw) (hιT.mem_nhds (hT' w hw).1))
        fun z hz => eq_true hz.1 |>.trans (eq_true hz.2).symm),
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _
        (((hF.comp (ι.contDiff.contDiffOn (s := ι ⁻¹' T)) fun z hz => hz) w (hT' w hw).1).of_le
          (m := k) (mod_cast le_top)) hιT.uniqueDiffOn (hT' w hw).1 le_rfl,
      ι.iteratedFDerivWithin_comp_right (hF.of_le (m := k) (mod_cast le_top))
        (uniqueDiffOn_extChartAt_target y) hιT.uniqueDiffOn (hT' w hw).1 le_rfl]
  refine Continuous.congr ?_ fun f => (key f).symm
  exact (ContinuousMap.continuous_postcomp _).comp ((ContinuousMap.continuous_precomp r).comp
    ((@Continuous.comp _ _ _ _ (smoothMapTopology (V × ℝ) (𝓡∂ n) M) _ _ _
      (continuous_chartDerivative y k) continuous_induced_dom).comp continuous_subtype_val))

variable [FiniteDimensional ℝ V]

/-- The end slice depends continuously on the member of `Sub(V)`. -/
theorem continuous_endSlice {c : ℝ} (hc : c = 0 ∨ c = 1) :
    Continuous[(subTopologies V n).2, (subTopologies V n).1] fun P : properSubmanifolds V n =>
      (⟨_, endSlice_mem_closedSubmanifolds P.2 hc⟩ : closedSubmanifolds V n) := by
  refine continuous_iSup_dom.2 fun M => continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2
    fun _ => continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
      continuous_coinduced_dom.2 ?_
  let _ := BoundaryChart.boundaryChartedSpace n M
  have := BoundaryChart.isManifold_boundary n M
  let F := {f : Emb (V × ℝ) (𝓡∂ n) M // range f.1 ∈ properSubmanifolds V n}
  refine continuous_iff_continuousAt.2 fun (f₀ : F) => ?_
  let K : Set ((𝓡∂ n).boundary M) := endPoints (n := n) f₀.1.1 c
  have hKo : IsOpen K := isOpen_endPoints f₀.1.2 f₀.2 hc
  have : CompactSpace ((𝓡∂ n).boundary M) :=
    isCompact_iff_compactSpace.1 (((𝓡∂ n).isClosed_boundary (n := ∞) (by simp)).isCompact)
  have hev : Continuous fun p : F × (𝓡∂ n).boundary M => |(p.1.1.1 p.2.1).2 - c| :=
    ((continuous_snd.comp (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))).sub continuous_const).abs
  have hKc : IsClosed K := isClosed_eq
    (continuous_snd.comp (f₀.1.2.contMDiff.continuous.comp continuous_subtype_val)) continuous_const
  let O : Set F := {f | endPoints (n := n) f.1.1 c = K}
  have hO : IsOpen O := by
    have hbad : IsClosed (Prod.fst '' ((univ ×ˢ K ∩
        (fun p : F × (𝓡∂ n).boundary M => |(p.1.1.1 p.2.1).2 - c|) ⁻¹' Ici (1 / 2)) ∪
        (univ ×ˢ Kᶜ ∩ (fun p : F × (𝓡∂ n).boundary M => |(p.1.1.1 p.2.1).2 - c|) ⁻¹' Iic (1 / 2)))) :=
      isClosedMap_fst_of_compactSpace _ (((isClosed_univ.prod hKc).inter
        (isClosed_Ici.preimage hev)).union ((isClosed_univ.prod hKo.isClosed_compl).inter
          (isClosed_Iic.preimage hev)))
    convert hbad.isOpen_compl using 1
    ext f
    have hends : ∀ x : (𝓡∂ n).boundary M, x ∈ endPoints (n := n) f.1.1 c ↔
        |(f.1.1 x.1).2 - c| < 1 / 2 := fun x => by
      constructor
      · intro hx
        rw [show (f.1.1 x.1).2 = c from hx, sub_self, abs_zero]
        norm_num
      · intro hx
        have h01 : (f.1.1 x.1).2 = 0 ∨ (f.1.1 x.1).2 = 1 :=
          (preimage_ends_eq_boundary f.1.2 f.2).symm.subset x.2
        show (f.1.1 x.1).2 = c
        rw [abs_lt] at hx
        rcases hc with rfl | rfl <;> rcases h01 with h | h <;> linarith [hx.1, hx.2]
    constructor
    · rintro (hf : _ = K) ⟨⟨g, x⟩, (⟨⟨-, hx⟩, hge⟩ | ⟨⟨-, hx⟩, hle⟩), rfl⟩
      · exact (not_le.2 ((hends x).1 (hf.symm ▸ hx))) hge
      · by_contra
        rw [← hf] at hx
        have hle' : |(g.1.1 x.1).2 - c| ≤ 1 / 2 := hle
        rcases lt_or_eq_of_le hle' with h | h
        · exact hx ((hends x).2 h)
        · have h01 : (g.1.1 x.1).2 = 0 ∨ (g.1.1 x.1).2 = 1 :=
            (preimage_ends_eq_boundary g.1.2 g.2).symm.subset x.2
          rcases hc with rfl | rfl <;> rcases h01 with e | e <;> simp [e] at h
    · intro hf
      ext x
      rw [hends]
      by_contra hne
      apply hf
      refine ⟨(f, x), ?_, rfl⟩
      by_cases hx : x ∈ K
      · exact Or.inl ⟨⟨trivial, hx⟩, not_lt.1 fun hlt => hne ⟨fun _ => hx, fun _ => hlt⟩⟩
      · exact Or.inr ⟨⟨trivial, hx⟩, le_of_lt (lt_of_not_ge fun hge =>
          hne ⟨fun hlt => absurd hge (not_le.2 hlt), fun h => absurd h hx⟩)⟩
  refine ContinuousOn.continuousAt ?_ (hO.mem_nhds (rfl : endPoints (n := n) f₀.1.1 c = K))
  rw [continuousOn_iff_continuous_domRestrict]
  let U : TopologicalSpace.Opens ((𝓡∂ n).boundary M) := ⟨K, hKo⟩
  have hU (f : O) : IsSmoothEmbedding (𝓡 (n - 1)) 𝓘(ℝ, V) ∞ (fun x : U => (f.1.1.1 x.1.1).1) ∧
      CompactSpace U ∧
      range (fun x : U => (f.1.1.1 x.1.1).1) = {v | (v, c) ∈ range f.1.1.1} := by
    have := isSmoothEmbedding_endPoints f.1.1.2 f.1.2 hc
    have e : (⟨_, isOpen_endPoints f.1.1.2 f.1.2 hc⟩ :
        TopologicalSpace.Opens ((𝓡∂ n).boundary M)) = U := TopologicalSpace.Opens.ext f.2
    rwa [e] at this
  have : CompactSpace U := (hU ⟨f₀, rfl⟩).2.1
  let G : O → Emb V (𝓡 (n - 1)) U := fun f => ⟨⟨_, (hU f).1.contMDiff⟩, (hU f).1⟩
  have hG : Continuous G := by
    let O' : Set (Emb (V × ℝ) (𝓡∂ n) M) := Subtype.val '' O
    have hmem : ∀ f : O', ∃ g : O, g.1.1 = f.1 := fun ⟨_, g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩
    choose g hg using hmem
    have := continuous_endPoints_smoothMap U O' (fun f => G (g f)) fun f x => by
      change ((g f).1.1.1 x.1.1).1 = _
      rw [hg]
    refine (this.comp (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk
      fun f : O => ⟨f.1, f.2, rfl⟩)).congr fun f => ?_
    exact congrArg G (Subtype.ext (Subtype.ext (hg _)))
  have hr : ∀ f : O, range (G f).1 ∈ closedSubmanifolds V n := fun f =>
    range_mem_closedSubmanifolds (G f).2
  refine Continuous.congr (@Continuous.comp _ _ _ _ _ (closedSubmanifoldsTopology V n) _ _
    (continuous_iSup_rng (i := U) <| continuous_iSup_rng (i := inferInstance) <|
      continuous_iSup_rng (i := inferInstance) <| continuous_iSup_rng (i := inferInstance) <|
      continuous_iSup_rng (i := inferInstance) continuous_coinduced_rng)
    (hG.subtype_mk hr)) fun f => Subtype.ext (hU f).2.2

/-- **The simplices of `semiCob`.** For `k > 0` a `k`-simplex is a sequence `t₀ < ⋯ < t_k` and a
manifold in `V × [t₀, t_k]` that, rescaled, lies in `Sub(V)` and is transverse to all levels
`V × {tᵢ}`: nothing else is asked for. -/
theorem exists_semiCob_iff {m : ℕ} {t : Fin (m + 1 + 1) → ℝ} {M : Set (V × ℝ)} :
    (∃ x : (semiCob V n).obj (Opposite.op ⦋m + 1⦌ₛ), Subtype.val x = (t, M)) ↔
      StrictMono t ∧ M ⊆ slab V (t 0) (t (Fin.last _)) ∧
        rescale V (t 0) (t (Fin.last _)) M ∈ properSubmanifolds V n ∧
        ∀ i, IsTransverseAt V M (t i) := by
  refine Iff.trans ⟨?_, fun h => ⟨⟨(t, M), h⟩, rfl⟩⟩ isSemiCob_iff
  rintro ⟨⟨_, h⟩, rfl⟩
  exact h

/-- **The topology of `semiCob`.** For `k > 0` the space of `k`-simplices is a subspace of
`ℝ^{k+1} × Sub(V)`, through the times and the rescaled manifold: the slices and the pieces between
two levels add no open set. -/
theorem exists_isEmbedding_semiCob (m : ℕ) :
    ∃ p : (semiCob V n).obj (Opposite.op ⦋m + 1⦌ₛ) →
        (Fin (m + 1 + 1) → ℝ) × properSubmanifolds V n,
      IsEmbedding p ∧ ∀ x, (p x).1 = (Subtype.val x).1 ∧ ((p x).2 : Set (V × ℝ)) =
        rescale V ((Subtype.val x).1 0) ((Subtype.val x).1 (Fin.last _)) (Subtype.val x).2 := by
  let p : SemiCob V n (m + 1) → (Fin (m + 1 + 1) → ℝ) × properSubmanifolds V n := fun x =>
    (x.1.1, ⟨_, (x.2.2.2.2 0 (Fin.last _) Fin.last_pos).1⟩)
  have hcut : ∀ x : SemiCob V n (m + 1),
      x.1.2 ∩ slab V (x.1.1 0) (x.1.1 (Fin.last _)) = x.1.2 := fun x => inter_eq_left.2 x.2.2.1
  refine ⟨p, ⟨⟨le_antisymm (continuous_semiCob_whole m).le_induced ?_⟩,
    fun (x y : SemiCob V n (m + 1)) h => ?_⟩, fun x => ⟨rfl, congrArg (rescale V _ _) (hcut x)⟩⟩
  · let _ : TopologicalSpace ((Fin (m + 1 + 1) → ℝ) × Set (V × ℝ)) :=
      TopologicalSpace.generateFrom (slabGenerators V n (m + 1))
    refine continuous_id_iff_le.1 (@continuous_induced_rng _ _ _ _ _ _ (.induced p inferInstance)
      |>.2 (continuous_generateFrom_iff.2 ?_))
    let _ : TopologicalSpace (SemiCob V n (m + 1)) := .induced p inferInstance
    have hp : Continuous p := continuous_induced_dom
    have hpiece {i j} (hij : i < j) : Continuous fun x : SemiCob V n (m + 1) =>
        (⟨_, (x.2.2.2.2 i j hij).1⟩ : properSubmanifolds V n) :=
      continuous_piece (f := id) (continuous_fst.comp hp :) (continuous_snd.comp hp :) hij
    rintro U ((⟨O, hO, rfl⟩ | ⟨i, G, hG, rfl⟩) | ⟨i, j, G, hG, rfl⟩)
    · exact hO.preimage (continuous_fst.comp hp)
    · have hslice : Continuous fun x : SemiCob V n (m + 1) =>
          (⟨_, x.2.2.2.1 i⟩ : closedSubmanifolds V n) := by
        rcases (Fin.zero_le i).eq_or_lt with rfl | hi
        · refine ((continuous_endSlice (.inl rfl)).comp (continuous_snd.comp hp)).congr
            fun x => Subtype.ext ?_
          simp [p, rescale, hcut]
        · refine ((continuous_endSlice (.inr rfl)).comp (hpiece hi)).congr fun x => Subtype.ext ?_
          simp [rescale, slab, (x.2.1 hi).le]
      convert hG.preimage hslice using 1
      ext x
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩
    · by_cases hij : i < j
      · convert hG.preimage (hpiece hij) using 1
        ext x
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2.1 hij, _, h⟩⟩
      · convert isOpen_empty using 1
        exact eq_empty_of_forall_notMem fun x hx => hij (x.2.1.lt_iff_lt.1 hx.1)
  · have h1 : x.1.1 = y.1.1 := (congrArg Prod.fst h :)
    have h2 : ((p x).2 : Set (V × ℝ)) = (p y).2 := congrArg (fun q => (q.2 : Set (V × ℝ))) h
    refine Subtype.ext (Prod.ext h1 (ext fun ⟨v, r⟩ => ?_))
    have hd : x.1.1 0 < x.1.1 (Fin.last _) := x.2.1 Fin.last_pos
    have h3 := Set.ext_iff.1 h2 (v, (r - x.1.1 0) / (x.1.1 (Fin.last _) - x.1.1 0))
    simp only [p, hcut, rescale, mem_preimage] at h3
    rw [← h1] at h3
    rwa [mul_div_cancel₀ _ (by linarith), add_sub_cancel] at h3

end Manifold.EmbeddedBordismSanity

namespace Manifold.EmbeddedBordismSanity

open Filter

/-! ### `Sub₀(V)` sees tangent lines -/

section Tangents

attribute [local instance] finrank_real_complex_fact'

/-- The circle raised by `a sin(x / a²)`, as a map `S¹ → ℂ × ℝ`. -/
def wiggleMap (a : ℝ) : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, ℂ × ℝ), ℂ × ℝ⟯ :=
  ⟨fun z => ((z : ℂ), a * Real.sin ((z : ℂ).re / a ^ 2)),
    (show ContDiff ℝ ∞ fun w : ℂ => (w, a * Real.sin (w.re / a ^ 2)) from
      contDiff_id.prodMk (contDiff_const.mul
        ((Real.contDiff_sin).comp (Complex.reCLM.contDiff.div_const _)))).contMDiff.comp (contMDiff_coe_sphere (E := ℂ))⟩

theorem isSmoothEmbedding_wiggleMap (a : ℝ) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ (wiggleMap a) := by
  refine isSmoothEmbedding_of_injective_mfderiv (by simp) (wiggleMap a).contMDiff
    (fun z w h => Subtype.ext ?_) fun z => ?_
  · exact congrArg (fun p : ℂ × ℝ => p.1) h
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ × ℝ) (wiggleMap a) z :=
    (wiggleMap a).contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) Prod.fst (wiggleMap a z) :=
    contDiff_fst.contMDiff.mdifferentiableAt (n := 1) one_ne_zero
  have h3 : Function.Injective
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Prod.fst ∘ (wiggleMap a : Circle → ℂ × ℝ)) z) :=
    mfderiv_coe_sphere_injective (E := ℂ) z
  rw [mfderiv_comp z h2 h1] at h3
  exact Function.Injective.of_comp h3

/-- The raised circle as a member of `Sub₀(ℂ × ℝ)`. -/
def wiggleLoop (a : ℝ) : closedSubmanifolds (ℂ × ℝ) 2 :=
  ⟨range (wiggleMap a), @range_mem_closedSubmanifolds (ℂ × ℝ) _ _ 2 _ Circle _ _
    (inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle))
    (inferInstanceAs (IsManifold (𝓡 1) ∞ Circle)) (wiggleMap a) (isSmoothEmbedding_wiggleMap a)⟩

/-- `N` is flat at `p`: near `p` it lies in a cone around the horizontal of slope less than `1`. -/
def IsFlatAt (N : Set (ℂ × ℝ)) (p : ℂ × ℝ) : Prop :=
  ∃ L < (1 : ℝ), ∀ᶠ q in 𝓝[N] p, (abs (q.2 - p.2)) ≤ L * ‖q.1 - p.1‖

/-- A curve in a set flat at its initial point has velocity in the cone. -/
theorem IsFlatAt.abs_deriv_le {N : Set (ℂ × ℝ)} {p v : ℂ × ℝ} (h : IsFlatAt N p) {γ : ℝ → ℂ × ℝ}
    (h0 : γ 0 = p) (hN : ∀ᶠ s in 𝓝 0, γ s ∈ N) (hd : HasDerivAt γ v 0) :
    ∃ L < (1 : ℝ), abs v.2 ≤ L * ‖v.1‖ := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨L, hL, ?_⟩
  have ht : Tendsto γ (𝓝 0) (𝓝[N] p) :=
    tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hd.continuousAt.tendsto, hN⟩
  have hs : Tendsto (slope γ 0) (𝓝[≠] 0) (𝓝 v) := hasDerivAt_iff_tendsto_slope.1 hd
  refine le_of_tendsto_of_tendsto (((continuous_abs.comp continuous_snd).tendsto v).comp hs)
    ((((continuous_const (y := L)).mul (continuous_norm.comp continuous_fst)).tendsto v).comp hs) ?_
  filter_upwards [(ht.eventually h).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs' (hne : s ≠ 0)
  have e : slope γ 0 s = s⁻¹ • (γ s - p) := by
    rw [slope_def_module, sub_zero, h0]
  simp only [Function.comp_apply, Pi.mul_apply, e, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs]
  calc abs s⁻¹ * (abs ((γ s).2 - p.2)) ≤ abs s⁻¹ * (L * ‖(γ s).1 - p.1‖) :=
        mul_le_mul_of_nonneg_left hs' (abs_nonneg _)
    _ = L * (abs s⁻¹ * ‖(γ s).1 - p.1‖) := by ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  [IsManifold (𝓡 1) ∞ M]

/-- For an embedded curve, flatness at a point is an inequality for the derivative in any chart
around it. -/
theorem isFlatAt_range_iff (f : Emb (ℂ × ℝ) (𝓡 1) M) {x₀ x : M}
    (hx : x ∈ (extChartAt (𝓡 1) x₀).source) :
    IsFlatAt (range f.1) (f.1 x) ↔
      abs (fderiv ℝ (⇑f.1 ∘ (extChartAt (𝓡 1) x₀).symm) (extChartAt (𝓡 1) x₀ x)
        (EuclideanSpace.single 0 1)).2 <
      ‖(fderiv ℝ (⇑f.1 ∘ (extChartAt (𝓡 1) x₀).symm) (extChartAt (𝓡 1) x₀ x)
        (EuclideanSpace.single 0 1)).1‖ := by
  set φ := extChartAt (𝓡 1) x₀ with hφ
  set y := φ x
  set F := ⇑f.1 ∘ φ.symm with hF
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set A := fderiv ℝ F y
  have hy : φ.target ∈ 𝓝 y := (isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hx)
  have hd : HasFDerivAt F A y := by
    refine DifferentiableAt.hasFDerivAt ?_
    exact ((contMDiffOn_iff_contDiffOn.1 (f.1.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x₀))).differentiableOn (by simp)).differentiableAt hy
  have hFy : F y = f.1 x := congrArg _ (φ.left_inv hx)
  constructor
  · intro h
    have hγ : HasDerivAt (fun s : ℝ => F (y + s • e)) (A e) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => y + s • e) e 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y)
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y + s • e) 0
        (by simpa using hd) h1
    obtain ⟨L, hL, hv⟩ := h.abs_deriv_le (γ := fun s => F (y + s • e)) (by simp [hFy])
      (.of_forall fun s => mem_range_self _) hγ
    rcases (norm_nonneg (A e).1).lt_or_eq with h1 | h1
    · exact lt_of_le_of_lt hv (by nlinarith)
    · exfalso
      rw [← h1, mul_zero, abs_nonpos_iff] at hv
      have h0 : A e = 0 := Prod.ext (norm_eq_zero.1 h1.symm) hv
      have hi : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ × ℝ) F y) := by
        have hs : MDifferentiableAt (𝓡 1) (𝓡 1) φ.symm y :=
          ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt hy).mdifferentiableAt (by simp)
        rw [hF, mfderiv_comp y (f.1.contMDiff.mdifferentiableAt (by simp)) hs]
        refine (f.2.isImmersion.injective_mfderiv (by simp) _).comp ?_
        have hleft : (φ ∘ φ.symm) =ᶠ[𝓝 y] id := by
          filter_upwards [hy] with z hz using φ.right_inv hz
        have hd' : MDifferentiableAt (𝓡 1) (𝓡 1) φ (φ.symm y) := by
          rw [φ.left_inv hx]
          exact mdifferentiableAt_extChartAt (by simpa [hφ] using hx)
        intro u w huw
        have := congrArg (mfderiv (𝓡 1) (𝓡 1) φ (φ.symm y)) huw
        have key := (mfderiv_comp y hd' hs).symm.trans (hleft.mfderiv_eq.trans mfderiv_id)
        exact (DFunLike.congr_fun key u).symm.trans (this.trans (DFunLike.congr_fun key w))
      rw [mfderiv_eq_fderiv] at hi
      have he0 : e = (0 : EuclideanSpace ℝ (Fin 1)) := hi (h0.trans (map_zero A).symm)
      simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) he0
  · intro h
    have hb : 0 < ‖(A e).1‖ := (abs_nonneg _).trans_lt h
    set a := abs (A e).2
    set b := ‖(A e).1‖
    refine ⟨(1 + a / b) / 2, by have := (div_lt_one hb).2 h; linarith, ?_⟩
    have hε : 0 < (b - a) / 4 := by linarith
    have hev : ∀ᶠ z in 𝓝 x, (abs ((f.1 z).2 - (f.1 x).2)) ≤
        (1 + a / b) / 2 * ‖(f.1 z).1 - (f.1 x).1‖ := by
      have h1 : ∀ᶠ w in 𝓝 y, (abs ((F w).2 - (F y).2)) ≤
          (1 + a / b) / 2 * ‖(F w).1 - (F y).1‖ := by
        filter_upwards [(hasFDerivAt_iff_isLittleO.1 hd).def hε] with w hw
        obtain ⟨c, hc⟩ : ∃ c : ℝ, w - y = c • e :=
          ⟨(w - y) 0, by ext i; fin_cases i; simp [e]⟩
        have hn : ‖w - y‖ = abs c := by rw [hc, norm_smul]; simp [e]
        have hA : A (w - y) = c • A e := by rw [hc, map_smul]
        rw [hA, hn, Prod.norm_def, max_le_iff] at hw
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Real.norm_eq_abs,
          smul_eq_mul] at hw
        have h2 : (abs ((F w).2 - (F y).2)) ≤ abs c * a + (b - a) / 4 * abs c := by
          have := abs_sub_abs_le_abs_sub ((F w).2 - (F y).2) (c * (A e).2)
          rw [abs_mul] at this
          linarith [hw.2]
        have h3 : abs c * b - (b - a) / 4 * abs c ≤ ‖(F w).1 - (F y).1‖ := by
          have := norm_sub_norm_le (c • (A e).1) ((F w).1 - (F y).1)
          rw [norm_smul, Real.norm_eq_abs] at this
          rw [norm_sub_rev] at hw
          linarith [hw.1]
        have hL : 0 ≤ (1 + a / b) / 2 := by positivity
        refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 hL))
        have hab : a / b * b = a := div_mul_cancel₀ a hb.ne'
        have hab1 : a / b ≤ 1 := ((div_lt_one hb).2 h).le
        have hba : 0 ≤ abs c * (b - a) := mul_nonneg (abs_nonneg c) (by linarith)
        nlinarith [mul_nonneg (sub_nonneg.2 hab1) hba]
      have hc : ContinuousAt φ x := by
        rw [hφ]; exact (continuousOn_extChartAt x₀).continuousAt
          ((isOpen_extChartAt_source x₀).mem_nhds hx)
      filter_upwards [hc.tendsto.eventually h1,
        (isOpen_extChartAt_source x₀).mem_nhds hx] with z hz hzs
      simpa [hF, y, φ.left_inv hzs, φ.left_inv hx] using hz
    rw [← f.2.isEmbedding.isInducing.map_nhds_eq x]
    exact hev

/-- Flatness everywhere is an open condition on embedded curves. -/
theorem isOpen_forall_isFlatAt [CompactSpace M] :
    IsOpen {f | ∀ x, IsFlatAt (range (f : Emb (ℂ × ℝ) (𝓡 1) M).1) (f.1 x)} := by
  have h : IsOpen {p | IsFlatAt (range (p : Emb (ℂ × ℝ) (𝓡 1) M × M).1.1) (p.1.1 p.2)} := by
    refine isOpen_iff_mem_nhds.2 fun ⟨f, x₀⟩ hp => ?_
    set φ := extChartAt (𝓡 1) x₀
    have : LocallyCompactSpace φ.target := (isOpen_extChartAt_target x₀).locallyCompactSpace
    let D : Emb (ℂ × ℝ) (𝓡 1) M × φ.source → ℂ × ℝ := fun p =>
      chartDerivative (ℂ × ℝ) (𝓡 1) M p.1.1 x₀ 1 ⟨φ p.2, φ.map_source p.2.2⟩
        fun _ => EuclideanSpace.single 0 1
    have hD : Continuous D :=
      (continuous_eval_const _).comp (ContinuousEval.continuous_eval.comp
        (((@Continuous.comp _ _ _ _ (smoothMapTopology (ℂ × ℝ) (𝓡 1) M) _ _ _
          (continuous_chartDerivative x₀ 1) continuous_induced_dom).comp continuous_fst).prodMk
          (((continuousOn_extChartAt x₀).comp_continuous
            (continuous_subtype_val.comp continuous_snd) fun p => p.2.2).subtype_mk _)))
    have hiff : ∀ p : Emb (ℂ × ℝ) (𝓡 1) M × φ.source,
        IsFlatAt (range p.1.1) (p.1.1 p.2) ↔ abs (D p).2 < ‖(D p).1‖ := fun p => by
      rw [isFlatAt_range_iff p.1 p.2.2]
      have e : D p = fderiv ℝ (⇑p.1.1 ∘ φ.symm) (φ p.2) (EuclideanSpace.single 0 1) := by
        change iteratedFDerivWithin ℝ 1 _ _ _ _ = _
        rw [iteratedFDerivWithin_of_isOpen 1 (isOpen_extChartAt_target x₀) (φ.map_source p.2.2),
          iteratedFDeriv_one_apply]
      rw [e]
    have ho : IsOpen {p | abs (D p).2 < ‖(D p).1‖} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.comp hD))
        (continuous_norm.comp (continuous_fst.comp hD))
    have hi : IsOpenEmbedding fun p : Emb (ℂ × ℝ) (𝓡 1) M × φ.source => (p.1, (p.2 : M)) :=
      IsOpenEmbedding.id.prodMap (isOpen_extChartAt_source x₀).isOpenEmbedding_subtypeVal
    exact mem_of_superset ((hi.isOpenMap _ ho).mem_nhds
      ⟨(f, ⟨x₀, mem_extChartAt_source x₀⟩), (hiff _).1 hp, rfl⟩)
      (by rintro _ ⟨p, hp', rfl⟩; exact (hiff p).2 hp')
  have hc := (isClosedMap_fst_of_compactSpace _ h.isClosed_compl).isOpen_compl
  convert hc using 1
  ext f
  simp

/-- The topology of `Sub₀(V)` controls tangent lines: the circles raised by `a sin(x / a²)` tend
uniformly to the flat circle as `a → 0`, with slopes `1 / a`, and do not tend to it in
`Sub₀(ℂ × ℝ)`. -/
theorem not_continuousAt_subTopologies_wiggleLoop :
    ¬ @ContinuousAt _ _ _ (subTopologies (ℂ × ℝ) 2).1 wiggleLoop 0 := by
  intro hc
  let U : Set (closedSubmanifolds (ℂ × ℝ) 2) := {N | ∀ p ∈ (N : Set (ℂ × ℝ)), IsFlatAt N p}
  have hU : IsOpen U := by
    refine (isOpen_imageTopology_iff _ _).2 fun M _ _ _ _ => ?_
    convert (isOpen_forall_isFlatAt (M := M)).preimage continuous_subtype_val using 1
    ext f
    exact forall_mem_range
  have h0 : wiggleLoop 0 ∈ U := by
    rintro _ ⟨z, rfl⟩
    refine ⟨0, one_pos, eventually_mem_nhdsWithin.mono ?_⟩
    rintro _ ⟨w, rfl⟩
    simp [wiggleMap]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (hU.mem_nhds h0))
  set a := min (ε / 2) (1 / 2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have haU : wiggleLoop a ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ha.le]
    exact (min_le_left _ _).trans_lt (by linarith))
  let z : Circle := Circle.exp (Real.pi / 2)
  let γ : ℝ → ℂ × ℝ := fun s => wiggleMap a (Circle.exp (Real.pi / 2 - s))
  have hz : (z : ℂ) = Complex.I := by simp [z, Complex.exp_mul_I]
  have hexp : HasDerivAt (fun s : ℝ => (Circle.exp (Real.pi / 2 - s) : ℂ)) 1 0 := by
    have h : HasDerivAt (fun s : ℝ => Complex.exp (((Real.pi / 2 - s : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((Real.pi / 2 - 0 : ℝ) : ℂ) * Complex.I) *
          (((-1 : ℝ) : ℂ) * Complex.I)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub (Real.pi / 2)).ofReal_comp.mul_const Complex.I).cexp
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => rfl)
    simp [Complex.exp_mul_I]
  have hre : HasDerivAt (fun s : ℝ => (Circle.exp (Real.pi / 2 - s) : ℂ).re) 1 0 := by
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).congr_deriv (by simp)
  have hγ : HasDerivAt γ (1, a⁻¹) 0 := by
    refine (hexp.prodMk (((hre.div_const (a ^ 2)).sin).const_mul a)).congr_deriv ?_
    ext <;> simp [Complex.exp_mul_I]
    field_simp
  obtain ⟨L, hL, h⟩ := (haU (wiggleMap a z) (mem_range_self _)).abs_deriv_le (γ := γ)
    (by simp [γ, z]) (.of_forall fun s => mem_range_self _) hγ
  rw [norm_one, mul_one, abs_of_pos (inv_pos.2 ha)] at h
  have : (2 : ℝ) ≤ a⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) ha]
    exact (min_le_right _ _).trans (by norm_num)
  linarith

end Tangents

end Manifold.EmbeddedBordismSanity

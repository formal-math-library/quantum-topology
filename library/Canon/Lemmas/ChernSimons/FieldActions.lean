/-
The exponentiated actions of fields on three-manifolds.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.Lemmas.ChernSimons.ActionGluing
import Canon.Lemmas.ChernSimons.ActionMap
import Canon.Lemmas.ChernSimons.ActionSum
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# Laws of the actions of fields

For any universal data a field on a three-manifold has one action, a unit vector of the line of
its boundary.  It is carried along isomorphisms, is conjugated by the reversal of orientation,
goes to the trace under cutting and to the product under disjoint union.

## Main results

* `Supplements.ChernSimons.boundary_eq_empty_iff`
* `ChernSimons.exists_isActionOf`, `ChernSimons.isActionOf_unique`
* `ChernSimons.isActionOf_natural`, `ChernSimons.isExponentiatedAction_reverse`
* `ChernSimons.isGluingTrace_apply_action`, `ChernSimons.isUnionProduct_apply_action`
-/

open Bundle MulOpposite Manifold ComplexConjugate
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

open UniversalData Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The manifold of a field has no boundary points exactly if the field on the boundary lives on
the empty surface. -/
theorem _root_.Supplements.ChernSimons.boundary_eq_empty_iff {W : ThreeManifoldField I G} :
    (𝓡∂ 3).boundary W.carrier = ∅ ↔ IsEmpty W.boundary.surface.carrier := by
  rw [← W.isBoundary.2.2.1, Set.range_eq_empty_iff]

variable (D) in
/-- A field on a three-manifold has one action, a unit vector of the line of its boundary. -/
theorem exists_isActionOf (W : ThreeManifoldField I G) :
    ∃ s, IsActionOf D W s ∧ (∀ s', IsActionOf D W s' → s' = s) ∧ IsUnitVector D s := by
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold W.isSmooth F
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  obtain ⟨x, hx⟩ := y.exists_chainBoundary_eq_push W.contMDiff_incl W.isBoundary
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D W.boundary
  let F' : PrincipalBundle.connectionMaps D.connection W.boundary.connection :=
    ⟨F.1 ∘ W.restriction, PrincipalBundle.comp_mem_connectionMaps F.2 W.mem_connectionMaps⟩
  have h0 : u.1 F' y ≠ 0 := fun e => by simpa [e] using hu F' y
  let s : D.line W.boundary.surface.orientation W.boundary.connection := (D.cochainPhase
      (pushChain hf 3 x.chain) / u.1 F' y) • u
  refine ⟨s, D.action_eq_of_eq W.isConnection W.contMDiff_incl W.isBoundary W.mem_connectionMaps
      W.proj_restriction hx hf hfF (div_mul_cancel₀ _ h0),
    fun s' hs' => lineOf_ext_apply (F := F') (y := y)
      ((hs' F F' x y f hf rfl hx hfF).trans (div_mul_cancel₀ _ h0).symm),
    fun F₁ y₁ => ?_⟩
  show ‖D.cochainPhase (pushChain hf 3 x.chain) / u.1 F' y * u.1 F₁ y₁‖ = 1
  rw [norm_mul, norm_div, hu, hu, D.norm_cochainPhase, div_one, one_mul]

/-- The action of a field is unique. -/
theorem isActionOf_unique {W : ThreeManifoldField I G} {s s' :
    D.line W.boundary.surface.orientation W.boundary.connection}
    (hs : IsActionOf D W s) (hs' : IsActionOf D W s') : s = s' := by
  obtain ⟨t, -, ht, -⟩ := exists_isActionOf D W
  rw [ht s hs, ht s' hs']

/-- With both orientations reversed the action is conjugated: the section with the values
`conj (s(F, y))` at `(F, -y)` is the action on `-X`. -/
theorem isExponentiatedAction_reverse {W : ThreeManifoldField I G} {s :
    D.line W.boundary.surface.orientation W.boundary.connection}
    (hs : IsActionOf D W s) {t :
        D.line W.boundary.reverse.surface.orientation W.boundary.reverse.connection}
    (ht : ∀ F y y', y'.chain = -y.chain → t.1 F y' = conj (s.1 F y)) :
    D.IsExponentiatedAction (-W.orientation) W.contMDiff_incl W.restriction W.connection
      (oY := W.boundary.reverse.surface.orientation) W.isBoundary.neg W.mem_connectionMaps
      W.proj_restriction t := by
  intro F F' x y f hf hFF' hx hfF
  let x' : SmoothFundamentalCycle W.orientation 3 := ⟨-x.chain, by
    have h := x.isFundamentalCycle.neg_orientation
    rwa [Orientation.neg_neg, ← map_neg] at h⟩
  let y' : SmoothFundamentalCycle W.boundary.surface.orientation 2 := ⟨-y.chain, by
    have h := y.isFundamentalCycle.neg_orientation
    rwa [Orientation.neg_neg, ← map_neg] at h⟩
  rw [ht F' y' y (neg_neg _).symm, hs F F' x' y' f hf hFF'
    (by show chainBoundary 2 (-x.chain) = pushChain _ 2 (-y.chain); rw [map_neg, map_neg, hx]) hfF]
  show conj (D.cochainPhase (pushChain hf 3 (-x.chain))) = _
  rw [map_neg, cochainPhase_eq, cochainPhase_eq, map_neg, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- The maps of lines carry actions to actions. -/
theorem isActionOf_natural {W' W : ThreeManifoldField I G} {φ : W'.Iso W}
    {Ψ : D.line W'.boundary.surface.orientation W'.boundary.connection →ₗ[ℂ]
        D.line W.boundary.surface.orientation W.boundary.connection} {s' :
            D.line W'.boundary.surface.orientation W'.boundary.connection}
    {s : D.line W.boundary.surface.orientation W.boundary.connection} (hΨ :
        IsPushforwardOf D φ.boundary Ψ) (hs' : IsActionOf D W' s')
    (hs : IsActionOf D W s) : Ψ s' = s :=
  isActionOf_unique (hs'.map φ.preserves φ.mem_connectionMaps φ.proj_map φ.boundary.preserves
    φ.boundary.mem_connectionMaps (congrFun φ.incl_boundary) (congrFun φ.restriction_boundary) hΨ)
    hs


/-- The trace of a cut carries the action of the cut manifold to the action. -/
theorem isGluingTrace_apply_action {W : ThreeManifoldField I G} {S : SurfaceField I G}
    {C : W.Cut S} {Tr : D.line C.cut.boundary.surface.orientation C.cut.boundary.connection →ₗ[ℂ]
        D.line W.boundary.surface.orientation W.boundary.connection}
    {s : D.line W.boundary.surface.orientation W.boundary.connection} {sc :
        D.line C.cut.boundary.surface.orientation C.cut.boundary.connection} (hTr :
            IsGluingTrace D C Tr)
    (hs : IsActionOf D W s) (hsc : IsActionOf D C.cut sc) : Tr sc = s := by
  obtain ⟨u₀, hu₀, -⟩ := exists_isUnitVector D W.boundary
  obtain ⟨v, hv, -⟩ := exists_isUnitVector D S
  obtain ⟨s₀, hs₀⟩ := exists_cut_section C u₀ v v
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
  obtain ⟨-, ⟨y₀⟩⟩ := exists_classifying_cycle D W.boundary
  obtain ⟨-, ⟨y₁⟩⟩ := exists_classifying_cycle D S
  obtain ⟨yc, hyc⟩ := exists_cut_cycle_join C y₀ y₁ y₁
  obtain ⟨-, ⟨he, -, -, -⟩, -, -, -, ⟨hπ, -, -, -⟩, ⟨hp, hm, -, -⟩, -⟩ := C.isCutAlong
  let F₀ : PrincipalBundle.connectionMaps D.connection W.boundary.connection :=
    ⟨F.1 ∘ W.restriction, PrincipalBundle.comp_mem_connectionMaps F.2 W.mem_connectionMaps⟩
  let F₁ : PrincipalBundle.connectionMaps D.connection S.connection :=
    ⟨F.1 ∘ C.embeddingMap, PrincipalBundle.comp_mem_connectionMaps F.2 C.embeddingMap_mem⟩
  let Fc : PrincipalBundle.connectionMaps D.connection C.cut.boundary.connection :=
    ⟨F.1 ∘ C.glueMap ∘ C.cut.restriction, PrincipalBundle.comp_mem_connectionMaps F.2
      (PrincipalBundle.comp_mem_connectionMaps C.glueMap_mem C.cut.mem_connectionMaps)⟩
  have h₀ : F₀.1 = Fc.1 ∘ C.old.map := congrArg (F.1 ∘ ·) C.glueMap_old.symm
  have h₁ : F₁.1 = Fc.1 ∘ C.plus.map := congrArg (F.1 ∘ ·) C.glueMap_plus.symm
  have h₂ : F₁.1 = Fc.1 ∘ C.minus.map := congrArg (F.1 ∘ ·) C.glueMap_minus.symm
  have hy : pushChain (hπ.comp C.cut.contMDiff_incl) 2 yc.chain =
      pushChain W.contMDiff_incl 2 y₀.chain := by
    rw [hyc, map_sub, map_add, pushChain_pushChain, pushChain_pushChain, pushChain_pushChain,
      pushChain_congr _ W.contMDiff_incl (congrFun C.glue_old),
      pushChain_congr _ he (congrFun hp), pushChain_congr _ he (congrFun hm),
      add_sub_cancel_right]
  have hval : s.1 F₀ y₀ = sc.1 Fc yc := IsExponentiatedAction.eq_cut (D := D) W.isSmooth
    W.isBoundary C.cut.isBoundary hπ he C.exists_unique_preimage hs hsc C.glueMap_mem
    C.proj_glueMap F rfl rfl y₀ yc hy
  have e : s₀.1 Fc yc = u₀.1 F₀ y₀ := by
    rw [hs₀ Fc F₀ F₁ F₁ yc y₀ y₁ y₁ ((eq_cutBoundary_iff C).2 ⟨h₀, h₁, h₂⟩) hyc, mul_assoc,
      mul_conj_eq_one (hv F₁ y₁), mul_one]
  have h0 : u₀.1 F₀ y₀ ≠ 0 := fun h => by simpa [h] using hu₀ F₀ y₀
  have hk : sc = (sc.1 Fc yc / u₀.1 F₀ y₀) • s₀ := lineOf_ext_apply (F := Fc) (y := yc)
    (show _ = _ * s₀.1 Fc yc by rw [e, div_mul_cancel₀ _ h0])
  refine lineOf_ext_apply (F := F₀) (y := y₀) ?_
  rw [hk, map_smul]
  show sc.1 Fc yc / u₀.1 F₀ y₀ * (Tr s₀).1 F₀ y₀ = _
  rw [hTr u₀ v v s₀ hs₀ F₀ y₀ F₁ y₁, mul_conj_eq_one (hv F₁ y₁), one_mul,
    div_mul_cancel₀ _ h0, hval]

/-- The product of a disjoint union carries the actions of the parts to the action. -/
theorem isUnionProduct_apply_action {W₁ W₂ W : ThreeManifoldField I G} {h₁ : W₁.Hom W}
    {h₂ : W₂.Hom W} (h : ThreeManifoldField.IsUnion h₁ h₂)
    {μ : D.line W₁.boundary.surface.orientation W₁.boundary.connection →ₗ[ℂ]
        D.line W₂.boundary.surface.orientation W₂.boundary.connection →ₗ[ℂ]
            D.line W.boundary.surface.orientation W.boundary.connection}
    {s₁ : D.line W₁.boundary.surface.orientation W₁.boundary.connection} {s₂ :
        D.line W₂.boundary.surface.orientation W₂.boundary.connection} {s :
            D.line W.boundary.surface.orientation W.boundary.connection}
    (hμ : IsUnionProduct D h₁.boundary h₂.boundary μ) (hs₁ : IsActionOf D W₁ s₁)
    (hs₂ : IsActionOf D W₂ s₂) (hs : IsActionOf D W s) : μ s₁ s₂ = s := by
  obtain ⟨ΦX, hΦX, hΦXo⟩ := h.exists_diffeomorph
  obtain ⟨ΦY, hΦY, hΦYo⟩ := SurfaceField.IsUnion.exists_diffeomorph h.2.1
  exact isActionOf_unique (IsExponentiatedAction.of_mul hΦX hΦXo h₁.contMDiff_base
    h₂.contMDiff_base hΦY hΦYo h₁.boundary.contMDiff_base h₂.boundary.contMDiff_base
    h₁.incl_boundary h₂.incl_boundary hs₁ hs₂ h₁.mem_connectionMaps h₂.mem_connectionMaps
    h₁.proj_map h₂.proj_map h₁.boundary.mem_connectionMaps h₂.boundary.mem_connectionMaps
    h₁.restriction_boundary h₂.restriction_boundary (hμ.2 s₁ s₂)) hs

end ChernSimons

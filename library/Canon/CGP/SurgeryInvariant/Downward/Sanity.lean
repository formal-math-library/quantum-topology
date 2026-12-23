/-
Tests for `Canon.CGP.SurgeryInvariant.Downward`.
-/
import Canon.CGP.SurgeryInvariant.Sanity

/-!
# Tests for the surgery invariant with the directions of its source

* The directions: an expression whose drawing is a ribbon graph presents the graph with all its
  bands directed the other way.
* The renormalised invariant: for `r ≥ 2` and an expression `T` with both ends coloured `V_α`, `α`
  an integer multiple of `r`, and `F(T) = a id`, the closure of `T` has the value `d(α) a`; so the
  unknot coloured by `V_α` has the value `d(α)`, the modified dimension, and the same value with
  Kirby colours on none of its bands.
* Compatible triples: a graph is compatible with a class `ω` exactly when the graph with all its
  bands directed the other way is compatible with `-ω` in the sense of `CGP.IsCompatible`.
* Computable presentations: the empty link is none for a graph without a projective colour.
* The surgery invariant: for odd `r ≥ 3` and the zero class, the unknot of the 3-sphere coloured by
  `V_0` with one coupon coloured by `a id` has the value `a`; on the surgery on the unknot with
  framing `0`, for `r = 2`, with the empty graph and a class of value `1/2` on the meridian, `4` is
  a value; there is no value for `r` divisible by `4`.  That the values are those of
  `CGP.IsSurgeryValue` on the graphs with all their bands directed the other way is tested beside
  that notion.
-/

namespace RefinedNotions.DownwardTest

open CategoryTheory Set RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology CGP
open scoped Manifold ContDiff

/-- Property: the strands that stand for their colours run downwards. An expression `E` presents the
ribbon graph `Λ` if `Λ` has the coupons of the drawing of `E`, and its bands, where the strands that
stand for their colours run upwards, directed the other way. -/
theorem isDownwardPresentation_of_figure_eq {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {Λ : DownwardDiagram C}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : Λ.figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' E.figure.1, E.figure.2)) :
    IsDownwardPresentation Λ E :=
  ⟨Λ, h, .refl Λ⟩

/-- Property: cutting an edge. For `r ≥ 2` let `T` be an expression in elementary graphs with both
ends coloured `V_α`, `α` an integer multiple of `r`, and `F(T) = a id`. A ribbon graph with the
coupons of the drawing of its closure, and the bands directed the other way, has the value
`d(α) a`. -/
theorem isDownwardRenormalizedValue_closure {r : ℕ} [NeZero r] (hr : 2 ≤ r) {α : ℂ}
    (hα : ∃ n : ℤ, α = n * r)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} {a : ℂ}
    (ha : RibbonDiagramB.eval (WeightModuleB.twist r) T = a • 𝟙 (typicalModule r α))
    (Λ : DownwardDiagram (WeightModuleB r))
    (hΛ : Λ.figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' T.closure.figure.1, T.closure.figure.2)) :
    IsDownwardRenormalizedValue r Λ (modifiedDim r α * a) := by
  refine isDownwardRenormalizedValue_iff.2
    (isRenormalizedValue_of_figure_eq_closure_typical hr (Or.inr hα) ?_ ha)
  rw [Λ.figure_reversed, hΛ]
  refine Prod.ext ((image_image _ _ _).trans ?_) rfl
  simp only [neg_neg, Prod.mk.eta, image_id']

/-- Real example, for `r ≥ 2`: the unknot coloured by `V_α`, `α` an integer multiple of `r`, has the
value `d(α)`. -/
theorem exists_isDownwardRenormalizedValue_unknot {r : ℕ} [NeZero r] (hr : 2 ≤ r) {α : ℂ}
    (hα : ∃ n : ℤ, α = n * r) :
    ∃ Λ : DownwardDiagram (WeightModuleB r),
      Λ.figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))).figure.1, ∅) ∧
      IsDownwardRenormalizedValue r Λ (modifiedDim r α) := by
  obtain ⟨D, hD⟩ : ∃ D : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      D.figure = _ := RibbonDiagramB.isDrawn_closure_id (typicalModule r α)
  have hΛ := DownwardDiagram.figure_ofReversed D
  rw [hD] at hΛ
  have hv := isDownwardRenormalizedValue_closure hr hα (a := 1) (by rw [one_smul]; rfl) _ hΛ
  rw [mul_one] at hv
  exact ⟨_, hΛ.trans (Prod.ext rfl
    (RibbonDiagramB.figure_closure_snd _ (RibbonDiagramB.figure_id_snd _))), hv⟩

/-- Real example, for `r ≥ 2`: with Kirby colours on no band, the unknot coloured by `V_α`, `α` an
integer multiple of `r`, has the value `d(α)`. -/
theorem exists_isDownwardKirbyColouredValue_unknot {r : ℕ} [NeZero r] (hr : 2 ≤ r) {α : ℂ}
    (hα : ∃ n : ℤ, α = n * r) :
    ∃ Λ : DownwardDiagram (WeightModuleB r),
      Λ.figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' (RibbonDiagramB.closure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))).figure.1, ∅) ∧
      ∀ (κ : Fin 0 → Fin Λ.shape.graph.ribbons) (β : Fin 0 → ℂ),
        IsDownwardKirbyColouredValue r Λ κ β (modifiedDim r α) := by
  obtain ⟨Λ, hΛ, h⟩ := exists_isDownwardRenormalizedValue_unknot hr hα
  refine ⟨Λ, hΛ, fun κ β => ⟨hr, fun _ => modifiedDim r α, fun V _ => ⟨Λ, ⟨rfl, ?_⟩, h⟩, by simp⟩⟩
  simp

section Reversed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {r : ℕ} [NeZero r]
  {T : InManifold (WeightModuleB r) o}

variable (T) in
/-- A graph and the graph with all its bands directed the other way have the same complement. -/
theorem exists_inclusion :
    ∃ ι : C(↥((DownwardGraph.ofReversed T).shape.support)ᶜ, ↥(T.support)ᶜ), ∀ y, (ι y : M) = y :=
  have h : T.support = (DownwardGraph.ofReversed T).shape.support :=
    T.support_eq_carrier.trans (DownwardGraph.ofReversed T).shape.support_eq_carrier.symm
  ⟨⟨fun y => ⟨y, fun hy => y.2 (h.le hy)⟩, by fun_prop⟩, fun _ => rfl⟩

/-- Property: a graph is compatible with a class `ω` exactly when the graph with all its bands
directed the other way is compatible with `-ω` in the sense of `CGP.IsCompatible`. -/
theorem isDownwardCompatible_iff_isCompatible [T2Space M] {S : DownwardGraph (WeightModuleB r) o}
    (hs : T.strands = (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' S.strands) (hc : T.coupons = S.coupons)
    {ι : C(↥(T.support)ᶜ, ↥(S.shape.support)ᶜ)} (hι : ∀ y, (ι y : M) = y)
    (w : singularCohomologyB ℤ ↥(S.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsDownwardCompatible r S w ↔ CGP.IsCompatible r T
      (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) := by
  obtain rfl : S.reversed = T := InManifold.ext_figure (Prod.ext hs.symm hc.symm)
  exact isDownwardCompatible_iff (ReversedRibbons.areOpposite_neg_map hι)

/-- Failing example: the empty link is no computable presentation of a triple whose graph has no
band of a projective colour, so of no triple with the empty graph. -/
theorem not_isDownwardComputablePresentation {S : DownwardGraph (WeightModuleB r) o}
    (hS : ∀ z ∈ S.strands, ¬ Projective z.2.2.2)
    {w : singularCohomologyB ℤ ↥(S.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {Λ : DownwardDiagram (WeightModuleB r)}
    {κ : Fin 0 → Fin Λ.shape.graph.ribbons}
    {g : Fin Λ.shape.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    ¬ IsDownwardComputablePresentation S w Tb φ Λ κ g := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨-, z, hz, h⟩⟩
  · exact h rfl
  · exact hS z hz h

/-- Property: a value of `CGP.IsSurgeryValue` on a graph is a value on the graph with all its bands
directed the other way, for the opposite class. -/
theorem isDownwardSurgeryValue_ofReversed
    {ι : C(↥((DownwardGraph.ofReversed T).shape.support)ᶜ, ↥(T.support)ᶜ)}
    (hι : ∀ y, (ι y : M) = y)
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : CGP.IsSurgeryValue r T w x) : IsDownwardSurgeryValue r (.ofReversed T)
      (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x := by
  have hs : (DownwardGraph.ofReversed T).shape.support = T.support :=
    (DownwardGraph.ofReversed T).shape.support_eq_carrier.trans T.support_eq_carrier.symm
  let j : C(↥(T.support)ᶜ, ↥((DownwardGraph.ofReversed T).shape.support)ᶜ) :=
    ⟨fun y => ⟨y, fun hy => y.2 (hs.le hy)⟩, by fun_prop⟩
  have hj : ι.comp j = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hι _)
  have e := singularCohomologyB.map_comp ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι j
  rw [hj, singularCohomologyB.map_id] at e
  refine (isDownwardSurgeryValue_iff
    (congrArg (·.strands) (DownwardGraph.reversed_ofReversed T)).symm rfl (ι := j) (fun _ => rfl)
    _ x).2 ?_
  rwa [map_neg, neg_neg, ← LinearMap.comp_apply, ← e]

end Reversed

/-- Real example with a coupon, for odd `r ≥ 3` and the zero class: the unknot of the 3-sphere
coloured by `V_0` with one coupon coloured by `a id` has the value `a`. -/
theorem exists_isDownwardSurgeryValue_coupon {r : ℕ} [NeZero r] (hr2 : 2 ≤ r) (hr : Odd r)
    (a : ℂ) :
    ∃ S : DownwardGraph (WeightModuleB r) (Manifold.sphereOrientation 3),
      (∃ s, (s, Arrow.mk (a • 𝟙 (typicalModule r 0))) ∈ S.coupons) ∧
      IsDownwardSurgeryValue r S 0 a := by
  let V := typicalModule r 0
  let X := FreeMonoidalCategory.of (V, true)
  let T : RibbonDiagramB (WeightModuleB r) X X := RibbonDiagramB.coupon X X (a • 𝟙 V)
  have hT : T.figure = RibbonDiagramB.legFigure false Block.one (V, true) ⊔
      RibbonDiagramB.legFigure true Block.one (V, true) ⊔
        (∅, {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk (a • 𝟙 V))}) := by
    change (⨆ z ∈ ([Block.one].zip [(V, true)]), RibbonDiagramB.legFigure false z.1 z.2) ⊔
      (⨆ z ∈ ([Block.one].zip [(V, true)]), RibbonDiagramB.legFigure true z.1 z.2) ⊔
      (∅, {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk (𝟙 V ≫ (a • 𝟙 V) ≫ 𝟙 V))}) = _
    simp
  have hV : ∀ z ∈ T.figure.1, z.2.2.2 = V := by
    rw [hT]
    rintro z ((⟨s, -, x, -, b, -, c, rfl⟩ | ⟨s, -, x, -, b, -, c, rfl⟩) | h)
    · rfl
    · rfl
    · exact absurd h (notMem_empty z)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = T.closure.figure := RibbonDiagramB.isDrawn T.closure
  -- all ribbons have the colour `V_0`, of degree zero
  have hcol := Λ.colouring_ribbon_eq_of_figure_eq_paint (V := V)
    (hΛ.trans (RibbonDiagramB.paint_figure_closure _ T (Prod.ext (Set.ext fun z =>
      ⟨fun h => ⟨_, h, hV z h⟩, fun ⟨Y, h, hz⟩ => by
        obtain rfl : Y = V := hV _ h
        have e : z = (z.1, z.2.1, z.2.2.1, V) := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hz))
        exact mem_of_eq_of_mem e h⟩) rfl)))
  have hv := CGP.isSurgeryValue_cut hr2 (fun h => hr.not_two_dvd_nat (dvd_trans (by norm_num) h))
    (α := 0) ⟨0, by simp⟩ (T := T) (a := a) rfl Λ hΛ
    fun ρ => (hcol ρ).symm ▸ hasDegree_zero_typicalModule_zero hr
  have h1 : modifiedDim r 0 = 1 := by
    obtain ⟨k, rfl⟩ := hr
    rw [show modifiedDim (2 * k + 1) 0 = (-1) ^ (2 * k + 1 - 1) from ModifiedDim.zero _,
      Nat.add_sub_cancel, pow_mul]
    norm_num
  rw [h1, one_mul] at hv
  obtain ⟨k, hk⟩ : ∃ k, (k, Arrow.mk (a • 𝟙 V)) ∈ Λ.figure.2 := by
    have h : (unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk (a • 𝟙 V)) ∈ T.figure.2 := by
      rw [hT]
      exact Or.inr rfl
    rw [hΛ, RibbonDiagramB.figure_closure]
    exact ⟨_, Or.inr ⟨_, Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨_, h, rfl⟩, rfl⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ι, hι⟩ := exists_inclusion (sphereGraph Λ)
  have h := isDownwardSurgeryValue_ofReversed hι hv
  rw [map_zero, neg_zero] at h
  exact ⟨.ofReversed (sphereGraph Λ), ⟨_, _, hk, rfl, IsSameCoupon.refl _⟩, h⟩

/-- Real example: on the surgery on the unknot with framing `0`, for `r = 2`, with the empty graph
and a class of value `1/2` on the meridian, `4` is a value. -/
theorem exists_isDownwardSurgeryValue_four :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (S : DownwardGraph (WeightModuleB 2) o)
      (w : singularCohomologyB ℤ ↥(S.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      S.carrier = ∅ ∧ ¬ SimplyConnectedSpace M ∧ IsDownwardSurgeryValue 2 S w 4 := by
  obtain ⟨⟨M, _, _, _, o, T, w, hT, hM, h⟩, -⟩ :=
    exists_isSurgeryValue_four_and_eight (typicalModule 2 0)
  obtain ⟨ι, hι⟩ := exists_inclusion T
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, .ofReversed T, _,
    T.support_eq_carrier.symm.trans hT, hM, isDownwardSurgeryValue_ofReversed hι h⟩

/-- There is no value for `r` divisible by `4`. -/
theorem not_isDownwardSurgeryValue_of_four_dvd {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {r : ℕ} [NeZero r] (h4 : 4 ∣ r)
    (S : DownwardGraph (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(S.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (x : ℂ) : ¬ IsDownwardSurgeryValue r S w x := fun h => h.1 h4

end RefinedNotions.DownwardTest

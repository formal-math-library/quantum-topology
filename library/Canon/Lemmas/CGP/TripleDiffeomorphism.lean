/-
Diffeomorphisms of triples: inverses, meridians, compatibility, surgery presentations and the
values of the invariant `N`.
-/
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Diffeomorphisms of triples and the invariant `N`

Let `f` be an orientation-preserving diffeomorphism of triples from `(M, T, ω)` to
`(M', T', ω')` (`CGP.IsTripleDiffeomorphism`).

* `CGP.IsTripleDiffeomorphism.symm`: the inverse of `f` is a diffeomorphism of triples from
  `(M', T', ω')` to `(M, T, ω)`.
* `CGP.IsTripleDiffeomorphism.evalLoop_eq`: the class `ω'` takes on the image under `f` of a
  closed curve in the complement of `T` the value of `ω` on the curve.
* `CGP.IsTripleDiffeomorphism.isEdge`: the image under `f` of an edge of `T` is an edge of `T'` of
  the same colour.
* `CGP.IsTripleDiffeomorphism.isMeridian`: the image under `f` of a meridian of a ribbon of `T`
  is a meridian of a ribbon of `T'` of the same colour.
* `CGP.IsTripleDiffeomorphism.isCompatible_iff`: the two triples are compatible together.
* `CGP.IsTripleDiffeomorphism.isPresentationColouring_iff`,
  `CGP.IsTripleDiffeomorphism.isComputablePresentation_iff`: a surgery presentation of the
  first triple through the surgery map `φ` is one of the second through `f ∘ φ`, with the same
  link, diagram and induced colouring, and conversely.
* `CGP.IsTripleDiffeomorphism.isSurgeryValue_iff`: the two triples have the same values of
  `N`.
-/

namespace CGP

universe u

open CategoryTheory MonoidalCategory Set QuantumGroup UnrolledSl2 AlgebraicTopology Metric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

namespace IsTripleDiffeomorphism

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G] {f : M ≃ₘ^∞⟮I, I'⟯ M'}
  {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
  {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}

/-- The inverse of a diffeomorphism of triples maps the complement of the second graph into the
complement of the first. -/
theorem mapsTo_symm (h : IsTripleDiffeomorphism f T w T' w') :
    MapsTo f.symm (T'.support)ᶜ (T.support)ᶜ := by
  intro y hy hx
  exact hy (h.2.1.image_support ▸ ⟨f.symm y, hx, f.apply_symm_apply y⟩)

/-- **Diffeomorphisms of triples have inverses.**  If `f` is a diffeomorphism of triples from
`(M, T, ω)` to `(M', T', ω')`, its inverse is a diffeomorphism of triples from `(M', T', ω')` to
`(M, T, ω)`. -/
theorem symm (h : IsTripleDiffeomorphism f T w T' w') :
    IsTripleDiffeomorphism f.symm T' w' T w := by
  have hm' := h.mapsTo_symm
  obtain ⟨hp, hC, hm, hw⟩ := h
  refine ⟨Manifold.Orientation.Preserves.diffeomorph_symm hp, hC.symm, hm', ?_⟩
  set Fm : C(↥(T.support)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨hm.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hF
  set K : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ) :=
    ⟨hm'.restrict f.symm _ _, (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    with hK
  have hFK : Fm.comp K = ContinuousMap.id _ := by
    ext y
    exact f.apply_symm_apply y
  have h := congrArg (fun g => g w') (singularCohomologyB.map_comp ℤ G 1 Fm K)
  simp only [hFK, singularCohomologyB.map_id, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
    Function.comp_apply] at h
  rw [← hw]
  exact h.symm

/-- **The classes take the same values on corresponding closed curves.**  If `f` is a
diffeomorphism of triples from `(M, T, ω)` to `(M', T', ω')`, the class `ω'` takes on the image
under `f` of a closed curve in the complement of `T` the value of `ω` on the curve. -/
theorem evalLoop_eq (h : IsTripleDiffeomorphism f T w T' w') (μ : C(Circle, ↥(T.support)ᶜ))
    (μ' : C(Circle, ↥(T'.support)ᶜ)) (hμ : ∀ z, (μ' z : M') = f (μ z)) :
    singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ') w' =
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w := by
  obtain ⟨-, -, hm, hpull⟩ := h
  set F : C(↥(T.support)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨hm.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hF
  have e : μ' = F.comp μ := ContinuousMap.ext fun z => Subtype.ext (hμ z)
  subst e
  rw [← hpull, singularCohomologyB.evalLoop_map]
  rfl

/-- **Edges go to edges.**  The image under a diffeomorphism of triples of an edge of the first
graph is an edge of the second graph of the same colour. -/
theorem isEdge (h : IsTripleDiffeomorphism f T w T' w') {e : Set M} {X : C}
    (he : T.IsEdge e X) : T'.IsEdge (f '' e) X :=
  he.image h.1 h.2.1

/-- **Meridians go to meridians.**  The image under a diffeomorphism of triples of a meridian of
an edge of the first graph is a meridian of the image of the edge in the second graph. -/
theorem isMeridian (h : IsTripleDiffeomorphism f T w T' w') {e : Set M}
    {μ : C(Circle, ↥(T.support)ᶜ)} (hX : T.IsMeridian e μ) (μ' : C(Circle, ↥(T'.support)ᶜ))
    (hμ : ∀ z, (μ' z : M') = f (μ z)) : T'.IsMeridian (f '' e) μ' :=
  hX.of_carries h.1 h.2.1 μ' hμ

/-- Every closed curve in the complement of the second graph of a diffeomorphism of triples is
the image of a closed curve in the complement of the first. -/
theorem exists_comp_eq (h : IsTripleDiffeomorphism f T w T' w')
    (μ' : C(Circle, ↥(T'.support)ᶜ)) :
    ∃ μ : C(Circle, ↥(T.support)ᶜ), (∀ z, (μ z : M) = f.symm (μ' z)) ∧
      ∀ z, (μ' z : M') = f (μ z) := by
  have hm' := h.mapsTo_symm
  refine ⟨⟨fun z => ⟨f.symm (μ' z), hm' (μ' z).2⟩,
    ((f.symm.continuous.comp continuous_subtype_val).comp μ'.continuous).subtype_mk _⟩,
    fun z => rfl, fun z => (f.apply_symm_apply _).symm⟩

/-- **Surgery presentations are carried along.**  If `f` is a diffeomorphism of triples from
`(M, T, ω)` to `(M', T', ω')` and the diagram `Λ` is a surgery presentation of `T` through the
surgery map `φ` with the colouring `g` induced by `ω`, then `Λ` is a surgery presentation of
`T'` through `f ∘ φ` with the colouring `g` induced by `ω'`. -/
theorem isPresentationColouring (h : IsTripleDiffeomorphism f T w T' w') {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {g : Fin Λ.graph.ribbons → G}
    (hP : IsPresentationColouring Tb φ Λ κ T w g) :
    IsPresentationColouring Tb (fun y => f (φ y)) Λ κ T' w' g := by
  obtain ⟨⟨hmap, hinj, hann, hfig⟩, hlaw⟩ := hP
  refine ⟨⟨hmap.comp_diffeomorph f h.1, hinj, hann, h.2.1.figure_eq_image hfig⟩, ?_⟩
  intro ρ p a b hd μ' hμ'
  obtain ⟨μ, hμ, hμf⟩ := h.exists_comp_eq μ'
  rw [h.evalLoop_eq μ μ' hμf]
  refine hlaw ρ p a b hd μ fun z => ?_
  rw [hμ z, hμ' z]
  exact f.symm_apply_apply _

/-- **A triple and its image have the same surgery presentations.**  If `f` is a diffeomorphism
of triples from `(M, T, ω)` to `(M', T', ω')`, the diagram `Λ` is a surgery presentation of `T'`
through `f ∘ φ` with the colouring `g` induced by `ω'` exactly when it is one of `T` through
`φ` with the colouring `g` induced by `ω`. -/
theorem isPresentationColouring_iff (h : IsTripleDiffeomorphism f T w T' w') {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} {g : Fin Λ.graph.ribbons → G} :
    IsPresentationColouring Tb (fun y => f (φ y)) Λ κ T' w' g ↔
      IsPresentationColouring Tb φ Λ κ T w g := by
  refine ⟨fun hP => ?_, h.isPresentationColouring⟩
  have h2 := h.symm.isPresentationColouring hP
  have e : (fun y => f.symm (f (φ y))) = φ := funext fun y => f.symm_apply_apply _
  rwa [e] at h2

end General

section Value

variable {r : ℕ} [NeZero r] {f : M ≃ₘ^∞⟮I, I'⟯ M'}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {T' : RibbonGraphB.InManifold (WeightModuleB r) o'}
  {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **A diffeomorphism of triples keeps compatibility.**  If `f` is a diffeomorphism of triples
from `(M, T, ω)` to `(M', T', ω')`, then `(M', T', ω')` is compatible exactly when `(M, T, ω)`
is: `f` carries the meridians of the ribbons of `T` onto those of `T'`, and the two classes take
the same values on them. -/
theorem isCompatible_iff (h : IsTripleDiffeomorphism f T w T' w') :
    IsCompatible r T' w' ↔ IsCompatible r T w := by
  constructor
  · intro hc e X he μ hX
    obtain ⟨μ', -, hμ'⟩ := h.symm.exists_comp_eq μ
    have hμf : ∀ z, (μ' z : M') = f (μ z) := fun z => by
      rw [hμ' z]
      exact (f.apply_symm_apply _).symm
    rw [← h.evalLoop_eq μ μ' hμf]
    exact hc _ X (h.isEdge he) μ' (h.isMeridian hX μ' hμf)
  · intro hc e X he μ' hX
    obtain ⟨μ, hμ, hμf⟩ := h.exists_comp_eq μ'
    rw [h.evalLoop_eq μ μ' hμf]
    exact hc _ X (h.symm.isEdge he) μ (h.symm.isMeridian hX μ hμ)

/-- **A triple and its image have the same computable surgery presentations.**  If `f` is a
diffeomorphism of triples from `(M, T, ω)` to `(M', T', ω')`, a computable surgery presentation
of the first triple through the surgery map `φ` is one of the second through `f ∘ φ`, with the
same link, diagram and induced colouring, and conversely. -/
theorem isComputablePresentation_iff (h : IsTripleDiffeomorphism f T w T' w') {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    IsComputablePresentation T' w' Tb (fun y => f (φ y)) Λ κ g ↔
      IsComputablePresentation T w Tb φ Λ κ g :=
  and_congr_left fun _ => h.isPresentationColouring_iff

/-- **A triple and its image under a diffeomorphism of triples have the same values of `N`.**
If `f` is a diffeomorphism of triples from `(M, T, ω)` to `(M', T', ω')`, the values of
`N(M', T', ω')` are the values of `N(M, T, ω)`: the two triples are compatible together, and a
computable surgery presentation of the first through the surgery map `φ` is one of the second
through `f ∘ φ`, with the same link, diagram, induced colouring and Kirby colours, and
conversely through `f⁻¹ ∘ φ`. -/
theorem isSurgeryValue_iff (h : IsTripleDiffeomorphism f T w T' w') (x : ℂ) :
    IsSurgeryValue r T' w' x ↔ IsSurgeryValue r T w x := by
  constructor
  · rintro ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩
    exact ⟨h4, h.isCompatible_iff.1 hc, n, L, Tb, fun y => f.symm (φ y), Λ, κ, g, α, v,
      h.symm.isComputablePresentation_iff.2 hP, hα, hv, rfl⟩
  · rintro ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩
    exact ⟨h4, h.isCompatible_iff.2 hc, n, L, Tb, fun y => f (φ y), Λ, κ, g, α, v,
      h.isComputablePresentation_iff.2 hP, hα, hv, rfl⟩

end Value

end IsTripleDiffeomorphism

end CGP

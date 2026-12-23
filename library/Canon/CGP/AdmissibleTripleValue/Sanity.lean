/-
Tests for the renormalised invariant `Z` of admissible triples.
-/
import Canon.CGP.AdmissibleTripleValue
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.FigurePart
import Canon.Lemmas.CGP.HalfSpaceSphere
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.SphereCobordism
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# Tests for `CGP.IsAdmissibleTripleValue`

* A triple with a value is admissible, and the level is not divisible by `4`.
* The manifold without points has the one value `1`: `b₀ = b₁ = 0` and the product is empty.
* A connected manifold is its one component: with the zero class, a value `v` of `N` on the
  triple, read in the manifold as an open subset of itself, gives the value `η λ ^ b₁ v`; and
  every value is `η λ ^ b₁ v` for a value `v` of `N` on the whole manifold.
* In the 3-sphere charted over the half-space, with the zero class, the closure of a graph with
  colours of degree `0`, one of them projective, has the value `η x` for every value `x` of the
  renormalised invariant `F'` of the graph; for odd `r ≥ 3` the unknot coloured `V_0` has the
  value `η`, which is `1 / (3 √3)` at `r = 3`.  The unknot coloured `V_a`, `a` an integer not
  divisible by `r`, has no value: the triple is not admissible.
* On a closed decorated cobordism given by a drawing with the zero class, the values of
  `CGP.DecoratedCobordism.IsValue` are `δ ^ n` times the values of the triple, `n` the weight.
* The number of components: for a triple with a value the pieces of the decomposition are the
  connected components of the manifold, so the exponent of `η` is their number `b₀`; with two
  components the value is `η ^ 2 λ ^ b₁ v₁ v₂`.
* Below the range of the source: for `r = 1` only the manifold without points has a value.
* The scalars: the formula for a connected manifold at the levels `2` (`η = 1 / 2`,
  `λ = 1 / 4`) and `3` (`η = 1 / (3 √3)`, `λ = √3 / 9`); `δ = λ Δ₊ = (λ Δ₋)⁻¹` is
  `q^{-3/2} e^{-i(s+1)π/4}`, and the values on a closed decorated cobordism of weight `n` are
  `δ ^ n` times the values of the triple.
-/

namespace CGP.AdmissibleTripleValueSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-! ### Admissibility and the level -/

/-- A triple with a value of `Z` is admissible. -/
theorem isAdmissible_of_isAdmissibleTripleValue {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsAdmissibleTripleValue T w z) : IsAdmissible r T w :=
  h.2.1

/-- Outside the range of the source: for `4 ∣ r` no triple has a value of `Z`. -/
theorem not_isAdmissibleTripleValue_of_four_dvd (h4 : 4 ∣ r) (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (z : ℂ) :
    ¬ IsAdmissibleTripleValue T w z :=
  fun h => h.1 h4

/-! ### The manifold without points -/

/-- Value. For `r` not divisible by `4`, a triple of the manifold without points has the value
`1` and no other: there is no component, `b₀ = b₁ = 0` and the product is empty. -/
theorem isAdmissibleTripleValue_iff_of_isEmpty [IsEmpty X] (h4 : ¬ 4 ∣ r)
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (z : ℂ) :
    IsAdmissibleTripleValue T w z ↔ z = 1 := by
  constructor
  · rintro ⟨-, -, n, U, v, hconn, -, -, -, rfl⟩
    obtain rfl : n = 0 := by
      by_contra hn
      obtain ⟨x, -⟩ := (hconn ⟨0, Nat.pos_of_ne_zero hn⟩).nonempty
      exact isEmptyElim x
    rw [bettiNumber_of_isEmpty, map_zero, pow_zero, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, mul_one]
  · rintro rfl
    refine ⟨h4, ⟨fun _ _ _ μ => isEmptyElim (μ 1 : X), fun x => isEmptyElim x⟩, 0, Fin.elim0,
      Fin.elim0, fun i => i.elim0, fun i => i.elim0, Subsingleton.elim _ _, fun i => i.elim0, ?_⟩
    rw [bettiNumber_of_isEmpty, map_zero, pow_zero, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, mul_one]

/-! ### Connected manifolds -/

/-- Formula of the source for a connected manifold, where `b₀ = 1`, with the zero class: if the
triple is admissible and `v` is a value of the invariant `N` on it, read in the manifold as an
open subset of itself, then `η · λ ^ b₁ · v` is a value of `Z`. -/
theorem isAdmissibleTripleValue_of_connectedSpace (h4 : ¬ 4 ∣ r) [ConnectedSpace X]
    {T : InManifold (WeightModuleB r) o} (hT : IsAdmissible r T 0) {v : ℂ}
    (hv : IsTripleValue (T.mapDiffeomorph (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) X ∞)
      o.preserves_diffeomorphOpensTop) 0 v) :
    IsAdmissibleTripleValue T 0 (eta r * lambda r ^ (bettiNumber 1 X).toNat * v) := by
  have hfig : ManifoldFigure.map Subtype.val
      (ManifoldFigure.map (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) X ∞) T.figure) =
        T.figure :=
    (ManifoldFigure.map_map _ _ _
      (fun z _ => (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) X ∞).mdifferentiable
        (by simp) _)
      (fun z _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).trans
      (ManifoldFigure.map_id _)
  refine ⟨h4, hT, 1, fun _ => ⊤, fun _ => v, fun _ => isConnected_univ (α := X),
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _, fun _ =>
      ⟨o.restrictOpens ⊤, T.mapDiffeomorph _ o.preserves_diffeomorphOpensTop, 0,
        o.restrictOpens_preserves ⊤, ?_, ⟨⟨fun y => ⟨y.1.1, fun hy => y.2 ?_⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun y => rfl, ?_⟩,
        hv⟩, ?_⟩
  · refine (ManifoldFigure.IsSame.of_eq hfig).trans ?_
    rw [TopologicalSpace.Opens.coe_top, ManifoldFigure.part_univ]
    exact ManifoldFigure.IsSame.refl _
  · exact (Set.ext_iff.1 (InManifold.mapDiffeomorph_support T _ _) _).2 ⟨_, hy, rfl⟩
  · rw [map_zero]
  · rw [pow_one, Fin.prod_univ_one]

/-- Formula of the source for a connected manifold, where `b₀ = 1`: every value of `Z` is
`η · λ ^ b₁ · v`, where `v` is a value of the invariant `N` on the one component, the whole
manifold, with the graph of the triple. -/
theorem exists_eq_of_isAdmissibleTripleValue_of_connectedSpace [ConnectedSpace X]
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsAdmissibleTripleValue T w z) :
    ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (⊤ : TopologicalSpace.Opens X))
      (T₀ : InManifold (WeightModuleB r) oU)
      (w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (v : ℂ),
      oU.Preserves o Subtype.val ∧ (ManifoldFigure.map Subtype.val T₀.figure).IsSame T.figure ∧
      IsTripleValue T₀ w₀ v ∧ z = eta r * lambda r ^ (bettiNumber 1 X).toNat * v := by
  obtain ⟨-, -, n, U, v, hconn, hdisj, hcover, hcomp, rfl⟩ := h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x₀)
  -- the component `U i₀` is open and closed, so it is the whole manifold
  have hclosed : IsClosed (U i₀ : Set X) := by
    have hc : (U i₀ : Set X)ᶜ = ⋃ j ∈ {j | j ≠ i₀}, (U j : Set X) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hy
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ y)
        exact ⟨j, fun hji => hy (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hy
        exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj j i₀ hji)).le_bot ⟨hj, hy⟩
    rw [← isOpen_compl_iff, hc]
    exact isOpen_biUnion fun j _ => (U j).isOpen
  have htop : U i₀ = ⊤ := TopologicalSpace.Opens.ext
    (IsClopen.eq_univ ⟨hclosed, (U i₀).isOpen⟩ ⟨x₀, hi₀⟩)
  have hall : ∀ j, j = i₀ := by
    intro j
    by_contra hji
    obtain ⟨y, hy⟩ := (hconn j).1
    exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj j i₀ hji)).le_bot
      ⟨hy, htop ▸ Set.mem_univ y⟩
  have hn : n = 1 := by
    have h1 : Fintype.card (Fin n) = 1 := Fintype.card_eq_one_iff.2 ⟨i₀, hall⟩
    rwa [Fintype.card_fin] at h1
  subst hn
  have hi : i₀ = 0 := Subsingleton.elim _ _
  subst hi
  have key : ∀ V : TopologicalSpace.Opens X, V = ⊤ →
      (∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) V) (T₀ : InManifold (WeightModuleB r) oU)
        (w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        oU.Preserves o Subtype.val ∧
        (ManifoldFigure.map Subtype.val T₀.figure).IsSame (ManifoldFigure.part T.figure V) ∧
          IsTripleValue T₀ w₀ (v 0)) →
      ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (⊤ : TopologicalSpace.Opens X))
        (T₀ : InManifold (WeightModuleB r) oU)
        (w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        oU.Preserves o Subtype.val ∧
        (ManifoldFigure.map Subtype.val T₀.figure).IsSame T.figure ∧
        IsTripleValue T₀ w₀ (v 0) := by
    rintro V rfl ⟨oU, T₀, w₀, ho, hfig, hv⟩
    refine ⟨oU, T₀, w₀, ho, ?_, hv⟩
    rwa [TopologicalSpace.Opens.coe_top, ManifoldFigure.part_univ] at hfig
  obtain ⟨oU, T₀, w₀, ho, hfig, -, hv⟩ := hcomp 0
  obtain ⟨oU', T', w', ho', hfig', hv'⟩ := key (U 0) htop ⟨oU, T₀, w₀, ho, hfig, hv⟩
  exact ⟨oU', T', w', v 0, ho', hfig', hv', by rw [pow_one, Fin.prod_univ_one]⟩

/-! ### The 3-sphere -/

/-- In the 3-sphere charted over the half-space, the graph drawn by a closed ribbon diagram with
colours homogeneous of degree `0`, one of them projective, with the zero class, is an admissible
triple. -/
theorem isAdmissible_halfSpaceSphereGraph
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) :
    IsAdmissible r (halfSpaceSphereGraph Λ) 0 := by
  refine ⟨isCompatible_zero (halfSpaceSphereDrawing Λ) hdeg, fun x => Or.inr ?_⟩
  obtain ⟨ρ, hρ⟩ := hΛ
  have he := (halfSpaceSphereDrawing Λ).isEdge ρ
  obtain ⟨z, hz, -, hzX⟩ := he.exists_mem_strands he.nonempty.some_mem
  refine ⟨z, hz, ?_, hzX ▸ hρ⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ _

/-- Value, the 3-sphere with a graph: for `r` not divisible by `4`, let `Λ` be a closed ribbon
diagram of the cube with colours homogeneous of degree `0`, one of them projective, and `x` a
value of the renormalised invariant `F'` on it.  The graph drawn by `Λ` in the 3-sphere, with
the zero class, has the value `η · x`: the 3-sphere is connected, `b₁ = 0` and `N = x`. -/
theorem isAdmissibleTripleValue_sphere (h4 : ¬ 4 ∣ r)
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) {x : ℂ}
    (hx : IsRenormalizedValue r Λ x) :
    IsAdmissibleTripleValue (halfSpaceSphereGraph Λ) 0 (eta r * x) := by
  have hc : IsCompatible r ((halfSpaceSphereGraph Λ).mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) _ ∞)
      (Manifold.Orientation.preserves_diffeomorphOpensTop _)) 0 :=
    isCompatible_zero_mapDiffeomorph (halfSpaceSphereDrawing Λ) hdeg _ _
  have hv : IsTripleValue ((halfSpaceSphereGraph Λ).mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) _ ∞)
      (Manifold.Orientation.preserves_diffeomorphOpensTop _)) 0 x :=
    Or.inl (isSurgeryValue_zero_of_emptyTube h4 hc
      ((isSurgeryPresentation_halfSpaceSphereGraph Λ (fun i : Fin 0 => i.elim0)).comp_diffeomorph _ _) hΛ hx)
  have h := isAdmissibleTripleValue_of_connectedSpace h4
    (isAdmissible_halfSpaceSphereGraph Λ hdeg hΛ) hv
  rwa [bettiNumber_one_of_simplyConnectedSpace, map_zero, pow_zero, mul_one] at h

/-- Real example.  For odd `r ≥ 3` the module `V_0` is projective and homogeneous of degree
`0`.  The unknot of framing `0` of the 3-sphere, coloured by `V_0`, with the zero class, is an
admissible triple, and `η` is a value of `Z` on it: the 3-sphere is connected, `b₁ = 0` and
`N = d(0) = 1`. -/
theorem isAdmissibleTripleValue_sphere_unknot_zero (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r 0, true))).closure.figure ∧
        IsAdmissibleTripleValue (halfSpaceSphereGraph Λ) 0 (eta r) := by
  have hα : ∃ k : ℤ, (0 : ℂ) = k * r := ⟨0, by simp⟩
  have h4 : ¬ 4 ∣ r := fun h => hr.not_two_dvd_nat (dvd_trans (by norm_num) h)
  have hd : WeightModuleB.hasDegree r 0 (typicalModule r 0) := hasDegree_zero_typicalModule_zero hr
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.isDrawn_id
    (FreeMonoidalCategory.of (typicalModule r 0, true))).closure
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r 0 :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r 0) (typicalModule r 0) true)))
  obtain ⟨ρ₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hx := isRenormalizedValue_of_figure_eq_closure_typical hr2 (Or.inr hα)
    (T := RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r 0, true))) (a := 1) hΛ
    (by rw [one_smul]; rfl)
  have h1 : modifiedDim r 0 = 1 := by
    have h : modifiedDim r 0 = (-1) ^ (r - 1) := ModifiedDim.zero r
    obtain ⟨k, hk⟩ := hr
    rw [h, hk, Nat.add_sub_cancel, pow_mul]
    norm_num
  have h := isAdmissibleTripleValue_sphere h4 Λ (fun ρ => (hcol ρ).symm ▸ hd)
    ⟨ρ₀, hcol ρ₀ ▸ WeightModuleB.projective_typicalModule (Or.inr hα)⟩ hx
  exact ⟨Λ, hΛ, by rwa [h1, mul_one, mul_one] at h⟩

/-- Numeric value.  At `r = 3`, where `r' = 3` and `η = 1 / (3 √3)`, the unknot of framing `0` of
the 3-sphere coloured by `V_0`, with the zero class, has the value `1 / (3 √3)` of `Z`. -/
theorem isAdmissibleTripleValue_sphere_unknot_zero_three :
    ∃ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB 3)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule 3 0, true))).closure.figure ∧
        IsAdmissibleTripleValue (halfSpaceSphereGraph Λ) 0 (1 / (3 * (Real.sqrt 3 : ℂ))) := by
  obtain ⟨Λ, hΛ, h⟩ := isAdmissibleTripleValue_sphere_unknot_zero (r := 3) (by norm_num) ⟨1, rfl⟩
  refine ⟨Λ, hΛ, ?_⟩
  have he : eta 3 = 1 / (3 * (Real.sqrt 3 : ℂ)) := by
    unfold eta
    rw [if_neg (by decide)]
    norm_num
  rwa [he] at h

/-- Failing example in the 3-sphere.  The unknot coloured by the module `V_a`, for an integer `a`
that is not a multiple of `r`, with the zero class, has no value of `Z`: the class is integral
and the module is not projective, so the triple is not admissible.  The unknot is drawn by some
diagram, and this holds for every diagram that draws it. -/
theorem not_isAdmissibleTripleValue_unknot_of_not_dvd {a : ℤ} (ha : ¬ (r : ℤ) ∣ a) :
    (∃ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r (a : ℂ), true))).closure.figure) ∧
    ∀ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r (a : ℂ), true))).closure.figure →
      ∀ z : ℂ, ¬ IsAdmissibleTripleValue (halfSpaceSphereGraph Λ) 0 z := by
  refine ⟨(RibbonDiagramB.isDrawn_id _).closure, fun Λ hΛ z h => ?_⟩
  obtain ⟨x⟩ : Nonempty (Manifold.OverHalfSpace 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := inferInstance
  rcases (isAdmissible_of_isAdmissibleTripleValue h).2 x with ⟨y, γ, -, hγ⟩ | ⟨z', hz', -, hρ⟩
  · refine hγ 0 ?_
    rw [map_zero, Int.cast_zero, QuotientAddGroup.mk_zero]
  · obtain ⟨ρ, s, -, -, hzρ⟩ := (halfSpaceSphereDrawing Λ).exists_strand_of_mem_strands hz'
    have hcol : Λ.colouring.ribbon ρ = typicalModule r (a : ℂ) :=
      Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
        (RibbonDiagramB.paint_figure_id (typicalModule r (a : ℂ)) (typicalModule r (a : ℂ))
          true))) ρ
    exact not_isProjective_typicalModule ha (hcol ▸ hzρ ▸ hρ)

/-! ### Closed decorated cobordisms -/

/-- Link with the invariant of closed decorated cobordisms.  Let `P` draw a closed ribbon graph
in a bordism `W` between surfaces without points, with colours homogeneous of degree `0` and a
ribbon of projective colour in every component.  With the zero class and the weight `n` this is
a closed decorated cobordism, and its values of `CGP.DecoratedCobordism.IsValue` are the
numbers `δ ^ n · z₀`, for the values `z₀` of `Z` on the triple of `W`, the graph and the zero
class.  At `r = 1` neither has a value: the bordism has a point, a point of the drawing. -/
theorem isValue_ofClosed_iff {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ))
    (hadm : ∀ x : W.carrier, ∃ (ρ : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      P.chart (P.diagram.strand ρ s) ∈ connectedComponent x ∧
      Projective (P.diagram.colouring.ribbon ρ)) (n : ℤ) (z : ℂ) :
    (DecoratedCobordism.ofClosed (E := E) (E' := E') W P hdeg hadm n).IsValue z ↔
      ∃ z₀ : ℂ, IsAdmissibleTripleValue P.graph 0 z₀ ∧ z = (lambda r * deltaPlus r) ^ n * z₀ := by
  have hAdm : IsAdmissible r P.graph 0 := by
    refine ⟨isCompatible_zero P hdeg, fun x => Or.inr ?_⟩
    obtain ⟨ρ, s, hs, hmem, hproj⟩ := hadm x
    exact ⟨_, P.mem_strands_graph_iff.2 ⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, 1, one_pos, 1, one_pos, 0, rfl⟩,
      hmem, hproj⟩
  have hne : ∀ U : TopologicalSpace.Opens W.carrier, (U : Set W.carrier).Nonempty →
      P.nhd.Nonempty := by
    rintro U ⟨x, -⟩
    obtain ⟨ρ, s, hs, -, -⟩ := hadm x
    exact ⟨_, P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, rfl⟩))⟩
  have h0 : (DecoratedCobordism.ofClosed (E := E) (E' := E') W P hdeg hadm n).cohomologyClass =
      0 := rfl
  constructor
  · rintro ⟨-, h4, k, U, v, hconn, hdisj, hcover, hcomp, rfl⟩
    refine ⟨_, ⟨h4, hAdm, k, U, v, hconn, hdisj, hcover, fun i => ?_, rfl⟩, rfl⟩
    obtain ⟨oU, Tᵢ, wᵢ, hpres, hsame, ⟨ι, hι, hcls⟩, hval⟩ := hcomp i
    have hS := CobordismGraph.figure_ofDrawing_isSame (E := E) (E' := E') W P
      (hne (U i) (hconn i).nonempty)
    refine ⟨oU, Tᵢ, wᵢ, hpres, hsame.trans (hS.part _),
      ⟨⟨fun y => ⟨(ι y).1, fun hy => (ι y).2
          ((CobordismGraph.support_ofDrawing (E := E) (E' := E') W P).symm.subset hy)⟩,
        (continuous_subtype_val.comp ι.continuous).subtype_mk _⟩, hι, ?_⟩, hval⟩
    rw [h0, map_zero, map_zero] at hcls
    rw [map_zero, neg_eq_zero.1 hcls.symm]
    rfl
  · rintro ⟨z₀, ⟨h4, -, k, U, v, hconn, hdisj, hcover, hcomp, rfl⟩, rfl⟩
    -- the bordism has a point, which lies in a piece with a value of `N`: so `r ≥ 2`
    have hr : 2 ≤ r := by
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ (P.chart 0))
      obtain ⟨oU, Tᵢ, wᵢ, -, -, -, hv⟩ := hcomp i
      rcases hv with hv | ⟨-, T', w', -, hv⟩
      · obtain ⟨-, -, m, L, Tb, φ, Λ, κ, g, α, x, -, -, hv, -⟩ := hv
        exact hv.1
      · obtain ⟨-, -, m, L, Tb, φ, Λ, κ, g, α, x, -, -, hv, -⟩ := hv
        exact hv.1
    refine ⟨hr, h4, k, U, v, hconn, hdisj, hcover, fun i => ?_, rfl⟩
    obtain ⟨oU, Tᵢ, wᵢ, hpres, hsame, ⟨ι, hι, hcls⟩, hval⟩ := hcomp i
    have hS := CobordismGraph.figure_ofDrawing_isSame (E := E) (E' := E') W P
      (hne (U i) (hconn i).nonempty)
    refine ⟨oU, Tᵢ, wᵢ, hpres, hsame.trans (hS.symm.part _),
      ⟨⟨fun y => ⟨(ι y).1, fun hy => (ι y).2
          ((CobordismGraph.support_ofDrawing (E := E) (E' := E') W P).subset hy)⟩,
        (continuous_subtype_val.comp ι.continuous).subtype_mk _⟩, hι, ?_⟩, hval⟩
    rw [map_zero] at hcls
    rw [h0, map_zero, map_zero, ← hcls]
    exact neg_zero.symm

/-! ### The number of components -/

/-- The exponent of `η` is `b₀(M)`, the number of connected components of the manifold, for
every number of components: if a triple has a value `z` of `Z`, the manifold has finitely many
connected components, each of them is open and has a value of `N` with the part of the graph in
it and the restriction of the class to it, and `z` is `η ^ b₀(M) · λ ^ b₁(M)` times the product
of these values. -/
theorem exists_eq_pow_card_connectedComponents {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsAdmissibleTripleValue T w z) :
    ∃ (n : ℕ) (U : Fin n → TopologicalSpace.Opens X) (v : Fin n → ℂ),
      n = Nat.card (ConnectedComponents X) ∧
      (∀ i, ∃ x, (U i : Set X) = connectedComponent x) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (U i))
          (Tᵢ : InManifold (WeightModuleB r) oU)
          (wᵢ : singularCohomologyB ℤ ↥(Tᵢ.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        oU.Preserves o Subtype.val ∧
        (ManifoldFigure.map Subtype.val Tᵢ.figure).IsSame (ManifoldFigure.part T.figure (U i)) ∧
        (∃ ι : C(↥(Tᵢ.support)ᶜ, ↥(T.support)ᶜ),
          (∀ y, (ι y : X) = ((y : U i) : X)) ∧
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w = wᵢ) ∧
        IsTripleValue Tᵢ wᵢ (v i)) ∧
      z = eta r ^ Nat.card (ConnectedComponents X) * lambda r ^ (bettiNumber 1 X).toNat *
        ∏ i, v i := by
  obtain ⟨-, -, n, U, v, hconn, hdisj, hcover, hcomp, rfl⟩ := h
  -- every piece is open and closed, hence the connected component of each of its points
  have hclosed : ∀ i, IsClosed (U i : Set X) := by
    intro i
    have hc : (U i : Set X)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set X) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hy
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ y)
        exact ⟨j, fun hji => hy (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hy
        exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj j i hji)).le_bot ⟨hj, hy⟩
    rw [← isOpen_compl_iff, hc]
    exact isOpen_biUnion fun j _ => (U j).isOpen
  have hcc : ∀ i, ∀ x ∈ (U i : Set X), (U i : Set X) = connectedComponent x := fun i x hx =>
    Subset.antisymm ((hconn i).isPreconnected.subset_connectedComponent hx)
      ((IsClopen.connectedComponent_subset ⟨hclosed i, (U i).isOpen⟩) hx)
  choose p hp using fun i => (hconn i).nonempty
  have hbij : Function.Bijective
      fun i : Fin n => (ConnectedComponents.mk (p i) : ConnectedComponents X) := by
    constructor
    · intro i j hij
      by_contra hne
      have h2 : p i ∈ (U j : Set X) := by
        rw [hcc j (p j) (hp j)]
        exact ConnectedComponents.coe_eq_coe'.1 hij
      exact (TopologicalSpace.Opens.coe_disjoint.2 (hdisj i j hne)).le_bot ⟨hp i, h2⟩
    · intro c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ y)
      refine ⟨i, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      rw [← hcc i y hi]
      exact hp i
  have hn : n = Nat.card (ConnectedComponents X) := by
    rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]
  exact ⟨n, U, v, hn, fun i => ⟨p i, hcc i (p i) (hp i)⟩, hdisj, hcomp, by rw [← hn]⟩

/-- Two components.  If the manifold has exactly two connected components and the triple has a
value `z` of `Z`, then the two components are disjoint open subsets, each with a value of `N` on
the part of the graph in it and the restriction of the class to it, and
`z = η ^ 2 · λ ^ b₁(M) · v₁ · v₂` for such values `v₁`, `v₂`:
the factor `η` is taken once for each component and the values of `N` are multiplied. -/
theorem exists_eq_of_card_connectedComponents_eq_two {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (hX : Nat.card (ConnectedComponents X) = 2) (h : IsAdmissibleTripleValue T w z) :
    ∃ (U₁ U₂ : TopologicalSpace.Opens X) (v₁ v₂ : ℂ),
      (∃ x, (U₁ : Set X) = connectedComponent x) ∧ (∃ x, (U₂ : Set X) = connectedComponent x) ∧
      Disjoint U₁ U₂ ∧
      (∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) U₁) (T₁ : InManifold (WeightModuleB r) oU)
          (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        oU.Preserves o Subtype.val ∧
        (ManifoldFigure.map Subtype.val T₁.figure).IsSame (ManifoldFigure.part T.figure U₁) ∧
        (∃ ι : C(↥(T₁.support)ᶜ, ↥(T.support)ᶜ),
          (∀ y, (ι y : X) = ((y : U₁) : X)) ∧
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w = w₁) ∧
        IsTripleValue T₁ w₁ v₁) ∧
      (∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) U₂) (T₂ : InManifold (WeightModuleB r) oU)
          (w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        oU.Preserves o Subtype.val ∧
        (ManifoldFigure.map Subtype.val T₂.figure).IsSame (ManifoldFigure.part T.figure U₂) ∧
        (∃ ι : C(↥(T₂.support)ᶜ, ↥(T.support)ᶜ),
          (∀ y, (ι y : X) = ((y : U₂) : X)) ∧
          singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w = w₂) ∧
        IsTripleValue T₂ w₂ v₂) ∧
      z = eta r ^ 2 * lambda r ^ (bettiNumber 1 X).toNat * (v₁ * v₂) := by
  obtain ⟨n, U, v, hn, hU, hdisj, hcomp, rfl⟩ := exists_eq_pow_card_connectedComponents h
  rw [hX] at hn
  subst hn
  exact ⟨U 0, U 1, v 0, v 1, hU 0, hU 1, hdisj 0 1 (by decide), hcomp 0, hcomp 1,
    by rw [hX, Fin.prod_univ_two]⟩

/-! ### Below the range of the source -/

/-- Below the range `r ≥ 2` of the source.  For `r = 1`, where `q - q⁻¹ = 0` and the invariant
`N` has no value, only the manifold without points has a value of `Z`, the value `1` of the
empty product: on a manifold with a point the formula is read for `r ≥ 2` only. -/
theorem isEmpty_of_isAdmissibleTripleValue_of_lt_two (hr : r < 2)
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsAdmissibleTripleValue T w z) : IsEmpty X ∧ z = 1 := by
  have hX : IsEmpty X := by
    obtain ⟨-, -, n, U, v, -, -, hcover, hcomp, -⟩ := h
    refine ⟨fun y => ?_⟩
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ y)
    obtain ⟨oU, Tᵢ, wᵢ, -, -, -, hv⟩ := hcomp i
    rcases hv with hv | ⟨-, T', w', -, hv⟩
    · obtain ⟨-, -, m, L, Tb, φ, Λ, κ, g, α, x, -, -, hv, -⟩ := hv
      exact absurd hv.1 (not_le.2 hr)
    · obtain ⟨-, -, m, L, Tb, φ, Λ, κ, g, α, x, -, -, hv, -⟩ := hv
      exact absurd hv.1 (not_le.2 hr)
  exact ⟨hX, (isAdmissibleTripleValue_iff_of_isEmpty h.1 T w z).1 h⟩

/-! ### The scalars `η`, `λ` and `δ` -/

/-- The formula at the level `2`, where `r' = 1`, `η = 1 / 2` and `λ = 1 / 4`: on a connected
manifold every value of `Z` is `1 / 2 · (1 / 4) ^ b₁ · v`, where `v` is a value of the invariant
`N` on the whole manifold with the graph of the triple. -/
theorem exists_eq_of_isAdmissibleTripleValue_two [ConnectedSpace X]
    {T : InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsAdmissibleTripleValue T w z) :
    ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (⊤ : TopologicalSpace.Opens X))
      (T₀ : InManifold (WeightModuleB 2) oU)
      (w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (v : ℂ),
      oU.Preserves o Subtype.val ∧ (ManifoldFigure.map Subtype.val T₀.figure).IsSame T.figure ∧
      IsTripleValue T₀ w₀ v ∧ z = 1 / 2 * (1 / 4) ^ (bettiNumber 1 X).toNat * v := by
  obtain ⟨oU, T₀, w₀, v, ho, hfig, hv, rfl⟩ :=
    exists_eq_of_isAdmissibleTripleValue_of_connectedSpace h
  have he : eta 2 = 1 / 2 := by simp [eta]
  have hl : lambda 2 = 1 / 4 := by
    simp [lambda]
    norm_num
  exact ⟨oU, T₀, w₀, v, ho, hfig, hv, by rw [he, hl]⟩

/-- The formula at the level `3`, where `r' = 3`, `η = 1 / (3 √3)` and `λ = √3 / 9`: on a
connected manifold every value of `Z` is `1 / (3 √3) · (√3 / 9) ^ b₁ · v`, where `v` is a value
of the invariant `N` on the whole manifold with the graph of the triple. -/
theorem exists_eq_of_isAdmissibleTripleValue_three [ConnectedSpace X]
    {T : InManifold (WeightModuleB 3) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (h : IsAdmissibleTripleValue T w z) :
    ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (⊤ : TopologicalSpace.Opens X))
      (T₀ : InManifold (WeightModuleB 3) oU)
      (w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (v : ℂ),
      oU.Preserves o Subtype.val ∧ (ManifoldFigure.map Subtype.val T₀.figure).IsSame T.figure ∧
      IsTripleValue T₀ w₀ v ∧
      z = 1 / (3 * (Real.sqrt 3 : ℂ)) * ((Real.sqrt 3 : ℂ) / 9) ^ (bettiNumber 1 X).toNat * v := by
  obtain ⟨oU, T₀, w₀, v, ho, hfig, hv, rfl⟩ :=
    exists_eq_of_isAdmissibleTripleValue_of_connectedSpace h
  have h3 : ¬ Even 3 := by decide
  have he : eta 3 = 1 / (3 * (Real.sqrt 3 : ℂ)) := by
    unfold eta
    rw [if_neg h3]
    norm_num
  have hl : lambda 3 = (Real.sqrt 3 : ℂ) / 9 := by
    simp [lambda, h3]
    norm_num
  exact ⟨oU, T₀, w₀, v, ho, hfig, hv, by rw [he, hl]⟩

/-- The scalar `δ` of the source: for `r` not divisible by `4`,
`δ = λ Δ₊ = (λ Δ₋)⁻¹ = q^{-3/2} e^{-i(s+1)π/4}`, where `s` is the remainder of `r` modulo `4`;
and on a closed decorated cobordism of weight `n` given by a drawing with the zero class, the
values of `Z` are `δ ^ n · z₀`, for the values `z₀` of `Z` on the triple. -/
theorem isValue_ofClosed_iff_delta (h4 : ¬ 4 ∣ r) {E E' : DecoratedSurface r}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (W : BordismB E.surface E'.surface)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ))
    (hadm : ∀ x : W.carrier, ∃ (ρ : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      P.chart (P.diagram.strand ρ s) ∈ connectedComponent x ∧
      Projective (P.diagram.colouring.ribbon ρ)) (n : ℤ) (z : ℂ) :
    lambda r * deltaPlus r = (lambda r * deltaMinus r)⁻¹ ∧
    (lambda r * deltaMinus r)⁻¹ =
      qPow r (-3 / 2) * Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)) ∧
    ((DecoratedCobordism.ofClosed (E := E) (E' := E') W P hdeg hadm n).IsValue z ↔
      ∃ z₀ : ℂ, IsAdmissibleTripleValue P.graph 0 z₀ ∧
        z = (qPow r (-3 / 2) *
          Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4))) ^ n * z₀) := by
  have hp := lambda_mul_deltaPlus h4
  have hm : lambda r * deltaMinus r =
      qPow r (3 / 2) * Complex.exp (Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4) := by
    have hs := sqrt_level_ne_zero (NeZero.ne r)
    have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    unfold lambda deltaMinus
    rw [if_neg h4]
    field_simp
  have hinv : (lambda r * deltaMinus r)⁻¹ =
      qPow r (-3 / 2) * Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)) := by
    have hq : (qPow r (3 / 2))⁻¹ = qPow r (-3 / 2) := by
      unfold qPow
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [hm, mul_inv, ← Complex.exp_neg, hq]
  refine ⟨hp.trans hinv.symm, hinv, ?_⟩
  rw [isValue_ofClosed_iff, hp]

end CGP.AdmissibleTripleValueSanity

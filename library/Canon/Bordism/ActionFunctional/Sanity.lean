/-
Tests of action functionals.
-/
import Canon.Bordism.ActionFunctional
import Canon.Bordism.PushPull.Sanity
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Tests of action functionals

* Boundary terms: the difference of a function of the fields on the two ends is an action
  (`isActionFunctional_boundary`), with a value on the interval
  (`exists_isActionFunctional_univ_evaluationInterval`).
* Maps to a finite set with a potential: the action of the interval depends on the map, and the
  total measure is a sum over the set (`exists_isActionFunctional_sigmaModel`).
* Particles, each with the same energy: their energy is an action functional
  (`isActionFunctional_particles`) and no boundary term (`particleNumber_ne_boundary`).
* The measures determine the weight (`IsActionFunctional.ae_exp_eq`); a weight never vanishes
  (`IsActionFunctional.measure_eq_zero`), and unit mass at one field gives its weight
  (`IsActionFunctional.apply_univ_of_dirac`).
* Fields glue under an action functional (`IsActionFunctional.exists_glue_field`).
* A constant nonzero action is none (`not_isActionFunctional_const`), and a system of fields that
  is not local has none (`not_isActionFunctional_globalParameter`).
-/

noncomputable section

namespace Unoriented

namespace BordismB

universe v u

open CategoryTheory MeasureTheory Opposite

variable {m : ℕ} (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
  [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]

/-- **Boundary terms.**  For any function `h` of the fields on the closed manifolds, the action
`h (t Φ) - h (s Φ)` is an action functional of a local system of fields, for every reference
measure that makes its weight integrable. -/
theorem isActionFunctional_boundary
    (hF : ∀ ⦃Y₀ Y₁ Y₂ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂),
      IsFibreProductOfFields F X X')
    (h : ∀ Y : ClosedManifold m, FieldClass F Y.toRestriction → ℂ)
    (μref : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
      Measure (FieldClass F X.toRestriction))
    (hint : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
      Integrable (fun Φ => Complex.exp (-(h Y₁ (FieldClass.restrict F X.outEndHom Φ) -
        h Y₀ (FieldClass.restrict F X.inEndHom Φ)))) (μref X)) :
    IsActionFunctional F
      (fun Y₀ Y₁ X => (μref X).withDensityᵥ fun Φ =>
        Complex.exp (-(h Y₁ (FieldClass.restrict F X.outEndHom Φ) -
          h Y₀ (FieldClass.restrict F X.inEndHom Φ))))
      μref
      fun Y₀ Y₁ X Φ => h Y₁ (FieldClass.restrict F X.outEndHom Φ) -
        h Y₀ (FieldClass.restrict F X.inEndHom Φ) where
  isFibreProductOfFields := hF
  integrable := hint
  factor _ _ _ := rfl
  map_glue _ _ _ X X' Φ := by
    simp only [inEndHom_glue, outEndHom_glue, FieldClass.restrict_comp]
    rw [← FieldClass.restrict_comp F X.outEndHom, outEndHom_comp_glueLeftHom,
      FieldClass.restrict_comp]
    ring

variable {F}
  {μ : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
    ComplexMeasure (FieldClass F X.toRestriction)}
  {μref : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
    Measure (FieldClass F X.toRestriction)}
  {S S' : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
    FieldClass F X.toRestriction → ℂ}

/-- **The weight is determined** almost everywhere by the two measures. -/
theorem IsActionFunctional.ae_exp_eq (hS : IsActionFunctional F μ μref S)
    (hS' : IsActionFunctional F μ μref S') {Y₀ Y₁ : ClosedManifold m} (X : BordismB Y₀ Y₁) :
    (fun Φ => Complex.exp (-S X Φ)) =ᵐ[μref X] fun Φ => Complex.exp (-S' X Φ) :=
  (hS.integrable X).ae_eq_of_withDensityᵥ_eq (hS'.integrable X)
    ((hS.factor X).symm.trans (hS'.factor X))

/-- **A weight never vanishes**: where the measure of the theory is zero, so is the reference
measure. -/
theorem IsActionFunctional.measure_eq_zero (hS : IsActionFunctional F μ μref S)
    {Y₀ Y₁ : ClosedManifold m} (X : BordismB Y₀ Y₁) (h0 : μ X = 0) : μref X = 0 := by
  have h : (fun Φ => Complex.exp (-S X Φ)) =ᵐ[μref X] 0 :=
    (hS.integrable X).ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
      (by rw [← hS.factor X, h0, withDensityᵥ_zero])
  rw [← Measure.measure_univ_eq_zero]
  have hu : {Φ | ¬ Complex.exp (-S X Φ) = (0 : FieldClass F X.toRestriction → ℂ) Φ} = Set.univ :=
    Set.eq_univ_of_forall fun Φ => Complex.exp_ne_zero _
  rw [← hu]
  exact h

/-- **Fields glue**: under an action functional two fields whose restrictions to the common end
are joined by a symmetry are the restrictions of a field on the glued bordism. -/
theorem IsActionFunctional.exists_glue_field (hS : IsActionFunctional F μ μref S)
    {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)
    (a : F.obj (op X.toRestriction)) (b : F.obj (op X'.toRestriction))
    (φ : (restrictFields F X.outEndHom).obj a ≅ (restrictFields F X'.inEndHom).obj b) :
    ∃ w : F.obj (op (glue X X').toRestriction),
      Nonempty ((restrictFields F (glueLeftHom X X')).obj w ≅ a) ∧
        Nonempty ((restrictFields F (glueRightHom X X')).obj w ≅ b) := by
  obtain ⟨w, α, β, -⟩ :=
    ((isFibreProductOfFields_iff F X X').1 (hS.isFibreProductOfFields X X')).1 a b φ
  exact ⟨w, ⟨α⟩, ⟨β⟩⟩

/-- **Unit mass at one field**: the total measure of the theory is the weight of that field. -/
theorem IsActionFunctional.apply_univ_of_dirac (hS : IsActionFunctional F μ μref S)
    {Y₀ Y₁ : ClosedManifold m} (X : BordismB Y₀ Y₁)
    [MeasurableSingletonClass (FieldClass F X.toRestriction)] (Φ : FieldClass F X.toRestriction)
    (hX : μref X = Measure.dirac Φ) : μ X Set.univ = Complex.exp (-S X Φ) := by
  rw [hS.factor X, withDensityᵥ_apply (hS.integrable X) MeasurableSet.univ,
    Measure.restrict_univ, hX, integral_dirac]

/-- **A constant is no action**: a constant other than zero does not add at a gluing that carries
a field. -/
theorem not_isActionFunctional_const {c : ℂ} (hc : c ≠ 0) {Y₀ Y₁ Y₂ : ClosedManifold m}
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)
    (Φ : FieldClass F (glue X X').toRestriction) :
    ¬ IsActionFunctional F μ μref fun _ _ _ _ => c :=
  fun h => hc (by simpa using h.map_glue X X' Φ)

/-- **Without locality there is no action functional**: a global parameter has none, whatever
the measures and the functions. -/
theorem not_isActionFunctional_globalParameter
    [∀ A : Restriction 0, MeasurableSpace (FieldClass (globalParameter ⋙ typeToCat) A)]
    (μ : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
      ComplexMeasure (FieldClass (globalParameter ⋙ typeToCat) X.toRestriction))
    (μref : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
      Measure (FieldClass (globalParameter ⋙ typeToCat) X.toRestriction))
    (S : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
      FieldClass (globalParameter ⋙ typeToCat) X.toRestriction → ℂ) :
    ¬ IsActionFunctional (globalParameter ⋙ typeToCat) μ μref S :=
  fun h => not_isFibreProductOfFields_globalParameter_intervals (h.isFibreProductOfFields _ _)

/-- The one field of the trivial system of fields. -/
abbrev oneField : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})

/-- In the test of the trivial system every set of classes of fields is measurable. -/
local instance oneFieldMeasurableSpace (A : Restriction 0) :
    MeasurableSpace (FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj oneField) A) :=
  ⊤

/-- **A family of values.**  One field on every manifold, with unit mass, and the action which is
`c` times the number of outgoing points minus the number of incoming ones: the interval with both
end points incoming has the action `-2 c`, so its total measure is `e^{2c}`, complex in general. -/
theorem exists_isActionFunctional_univ_evaluationInterval_mul (c : ℂ) :
    ∃ (μ : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        ComplexMeasure (FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj oneField)
          X.toRestriction))
      (μref : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        Measure (FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj oneField) X.toRestriction))
      (S : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj oneField) X.toRestriction → ℂ),
      IsActionFunctional _ μ μref S ∧
        μref _root_.BordismB.evaluationInterval.forget Set.univ = 1 ∧
        (∀ Φ, S _root_.BordismB.evaluationInterval.forget Φ = -(2 * c)) ∧
        μ _root_.BordismB.evaluationInterval.forget Set.univ = Complex.exp (2 * c) := by
  let F : (Restriction 0)ᵒᵖ ⥤ Cat.{0, 0} := (Functor.const (Restriction 0)ᵒᵖ).obj oneField
  let pt : ∀ A : Restriction 0, FieldClass F A := fun A => Quotient.mk _ ⟨PUnit.unit⟩
  let μref : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
      Measure (FieldClass F X.toRestriction) := fun _ _ X => Measure.dirac (pt X.toRestriction)
  have hint : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
      Integrable (fun _ : FieldClass F X.toRestriction =>
        Complex.exp (-((Nat.card Y₁.carrier : ℂ) * c - (Nat.card Y₀.carrier : ℂ) * c))) (μref X) :=
    fun _ _ X => integrable_const _
  have h₀ : Nat.card (_root_.BordismB.positivePoint.sum
      _root_.BordismB.negativePoint).forget.carrier = 2 := by
    change Nat.card (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) = 2
    rw [Nat.card_sum, Nat.card_unique]
  have h₁ : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.carrier := by
    change IsEmpty Empty
    infer_instance
  refine ⟨_, μref, _, isActionFunctional_boundary F
    (fun _ _ _ X X' => isFibreProductOfFields_const oneField X X')
    (fun Y _ => (Nat.card Y.carrier : ℂ) * c) μref hint, by simp [μref], ?_, ?_⟩
  · intro Φ
    simp [h₀, Nat.card_of_isEmpty]
  · simp only [withDensityᵥ_apply (hint _) MeasurableSet.univ]
    simp [μref, h₀, Nat.card_of_isEmpty]

/-- **A value.**  One field on every manifold, with unit mass, and the action which subtracts the
number of incoming points from the number of outgoing ones: the interval with both end points
incoming has the action `-2`, so its total measure is `e²`. -/
theorem exists_isActionFunctional_univ_evaluationInterval :
    ∃ (μ : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        ComplexMeasure (FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj oneField)
          X.toRestriction))
      (μref : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        Measure (FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj oneField) X.toRestriction))
      (S : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj oneField) X.toRestriction → ℂ),
      IsActionFunctional _ μ μref S ∧
        μref _root_.BordismB.evaluationInterval.forget Set.univ = 1 ∧
        μ _root_.BordismB.evaluationInterval.forget Set.univ = Complex.exp 2 := by
  obtain ⟨μ, μref, S, h, h₁, -, h₂⟩ := exists_isActionFunctional_univ_evaluationInterval_mul 1
  exact ⟨μ, μref, S, h, h₁, by simpa using h₂⟩

/-! ### Maps to a finite set -/

/-- **Maps to a finite set.**  The fields on points and on one-dimensional bordisms are the
continuous maps to a finite discrete space `T`, which are counted, and the action of a map is the
sum of a potential `V` over the outgoing points minus that over the incoming ones.  On the
interval with both end points incoming, the map with the one value `t` has the action `-2 V t`, so
the total measure is the sum of `e^{2 V t}` over the points of `T`. -/
theorem exists_isActionFunctional_sigmaModel (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    [Fintype T] [∀ A : Restriction 0, MeasurableSpace (FieldClass (sigmaModel T ⋙ typeToCat) A)]
    [∀ A : Restriction 0, DiscreteMeasurableSpace (FieldClass (sigmaModel T ⋙ typeToCat) A)]
    (V : T → ℂ) :
    ∃ (μ : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        ComplexMeasure (FieldClass (sigmaModel T ⋙ typeToCat) X.toRestriction))
      (S : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄ (X : BordismB Y₀ Y₁),
        FieldClass (sigmaModel T ⋙ typeToCat) X.toRestriction → ℂ),
      IsActionFunctional _ μ (fun _ _ _ => Measure.count) S ∧
        (∀ t, S _root_.BordismB.evaluationInterval.forget
          (fieldClassEquiv (sigmaModel T) _ (ContinuousMap.const _ t)) = -(2 * V t)) ∧
        μ _root_.BordismB.evaluationInterval.forget Set.univ = ∑ t, Complex.exp (2 * V t) := by
  let I := _root_.BordismB.evaluationInterval.forget
  let h : ∀ Y : ClosedManifold 0, FieldClass (sigmaModel T ⋙ typeToCat) Y.toRestriction → ℂ :=
    fun Y Φ =>
      let φ : C(Y.carrier, T) := (fieldClassEquiv (sigmaModel T) _).symm Φ
      ∑ᶠ y, V (φ y)
  have hI : ∀ t, h _ (FieldClass.restrict _ I.outEndHom
        (fieldClassEquiv (sigmaModel T) I.toRestriction (ContinuousMap.const _ t))) -
      h _ (FieldClass.restrict _ I.inEndHom
        (fieldClassEquiv (sigmaModel T) I.toRestriction (ContinuousMap.const _ t))) =
      -(2 * V t) := by
    intro t
    change (∑ᶠ _ : Empty, V t) - ∑ᶠ _ : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0), V t =
      -(2 * V t)
    have := Fintype.ofFinite (EuclideanSpace ℝ (Fin 0))
    rw [finsum_of_isEmpty, finsum_eq_sum_of_fintype]
    simp [two_mul]
  refine ⟨_, _, isActionFunctional_boundary (sigmaModel T ⋙ typeToCat)
    (fun _ _ _ X X' => isFibreProductOfFields_sigmaModel T X X') h (fun _ _ _ => Measure.count)
    fun _ _ _ => Integrable.of_finite, hI, ?_⟩
  have hpt : ConnectedSpace _root_.BordismB.positivePoint.carrier :=
    inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have hconn : ConnectedSpace I.carrier :=
    _root_.BordismB.connectedSpace_cylinder _root_.BordismB.positivePoint
  let e : T ≃ FieldClass (sigmaModel T ⋙ typeToCat) I.toRestriction :=
    (Equiv.ofBijective (fun t => ContinuousMap.const I.carrier t) ⟨fun s t h => by
      obtain ⟨x⟩ := (inferInstance : Nonempty I.carrier)
      exact DFunLike.congr_fun h x, fun f => by
      obtain ⟨x⟩ := (inferInstance : Nonempty I.carrier)
      exact ⟨f x, ContinuousMap.ext fun y =>
        PreconnectedSpace.constant inferInstance f.continuous⟩⟩).trans
      (fieldClassEquiv (sigmaModel T) I.toRestriction)
  let _ := Fintype.ofEquiv T e
  rw [withDensityᵥ_apply Integrable.of_finite MeasurableSet.univ, Measure.restrict_univ,
    integral_count, ← e.sum_comp]
  exact Finset.sum_congr rfl fun t _ => congrArg Complex.exp (by rw [neg_eq_iff_eq_neg]; exact hI t)

/-! ### Particles -/

section Particles

/-- Positions of particles: a field on a manifold is a finite set of its points, and its
restriction consists of the points that lie on the smaller manifold. -/
def particles : (Restriction m)ᵒᵖ ⥤ Type where
  obj A := {s : Set A.unop.obj.carrier // s.Finite}
  map f := ↾fun s => ⟨f.unop.hom ⁻¹' s.1, s.2.preimage (injective_restriction f.unop).injOn⟩

variable {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)

/-- **Particles are local.**  Particles on the two pieces of a glued bordism, with the same
positions on the common boundary, are the particles of exactly one field. -/
theorem isFibreProductOfFields_particles :
    IsFibreProductOfFields (particles ⋙ typeToCat) X X' := by
  rw [isFibreProductOfFields_typeToCat_iff]
  rintro ⟨(a : Set X.carrier), ha⟩ ⟨(b : Set X'.carrier), hb⟩ hab
  have hab' : ∀ y : Y₁.carrier, X.outEnd y ∈ a ↔ X'.inEnd y ∈ b := fun y =>
    Set.ext_iff.1 (congrArg Subtype.val hab) y
  refine ⟨⟨glueLeft X X' '' a ∪ glueRight X X' '' b, (ha.image _).union (hb.image _)⟩,
    ⟨Subtype.ext (Set.ext fun x => ?_), Subtype.ext (Set.ext fun x' => ?_)⟩, ?_⟩
  · change glueLeft X X' x ∈ glueLeft X X' '' a ∪ glueRight X X' '' b ↔ x ∈ a
    refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
    rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    · exact injective_glueInl X X' h ▸ hz
    · obtain ⟨y, rfl, rfl⟩ := (glueInl_eq_glueInr_iff X X' x z).1 h.symm
      exact (hab' y).2 hz
  · change glueRight X X' x' ∈ glueLeft X X' '' a ∪ glueRight X X' '' b ↔ x' ∈ b
    refine ⟨?_, fun h => Or.inr ⟨x', h, rfl⟩⟩
    rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    · obtain ⟨y, rfl, rfl⟩ := (glueInl_eq_glueInr_iff X X' z x').1 h
      exact (hab' y).1 hz
    · exact injective_glueInr X X' h ▸ hz
  · rintro ⟨(w : Set (glue X X').carrier), hw⟩ ⟨h₁, h₂⟩
    have h₁' : glueLeft X X' ⁻¹' w = a := congrArg Subtype.val h₁
    have h₂' : glueRight X X' ⁻¹' w = b := congrArg Subtype.val h₂
    have hw' : w = glueLeft X X' '' a ∪ glueRight X X' '' b := by
      rw [← h₁', ← h₂', Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range,
        ← Set.inter_union_distrib_left]
      exact ((congrArg (w ∩ ·) (range_glueInl_union_range_glueInr X X')).trans
        (Set.inter_univ w)).symm
    exact Subtype.ext hw'

/-- The number of particles on a bordism away from its outgoing end. -/
def particleNumber ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁)
    (Φ : FieldClass (particles ⋙ typeToCat) X.toRestriction) : ℕ :=
  (((fieldClassEquiv particles X.toRestriction).symm Φ).1 \ Set.range X.outEnd :
    Set X.carrier).ncard

/-- The particles of a glued bordism away from its outgoing end are those of the two pieces, each
away from its own outgoing end: a particle on the common boundary is counted on the second
piece. -/
theorem particleNumber_glue
    (Φ : FieldClass (particles ⋙ typeToCat) (glue X X').toRestriction) :
    particleNumber (glue X X') Φ =
      particleNumber X (FieldClass.restrict _ (glueLeftHom X X') Φ) +
        particleNumber X' (FieldClass.restrict _ (glueRightHom X X') Φ) := by
  obtain ⟨⟨(w : Set (glue X X').carrier), hw⟩, rfl⟩ := (fieldClassEquiv particles _).surjective Φ
  change (w \ Set.range (glue X X').outEnd).ncard =
    (glueLeft X X' ⁻¹' w \ Set.range X.outEnd).ncard +
      (glueRight X X' ⁻¹' w \ Set.range X'.outEnd).ncard
  have hl : Function.Injective (glueLeft X X') := injective_glueInl X X'
  have hr : Function.Injective (glueRight X X') := injective_glueInr X X'
  have hlr : ∀ x x', glueLeft X X' x = glueRight X X' x' ↔
    ∃ y : Y₁.carrier, x = X.outEnd y ∧ x' = X'.inEnd y := glueInl_eq_glueInr_iff X X'
  have hout : ∀ y, (glue X X').outEnd y = glueRight X X' (X'.outEnd y) := fun _ => rfl
  rw [← Set.ncard_image_of_injective _ hl, ← Set.ncard_image_of_injective _ hr,
    ← Set.ncard_union_eq ?_ ((hw.preimage hl.injOn).sdiff.image _)
      ((hw.preimage hr.injOn).sdiff.image _)]
  · congr 1
    ext p
    constructor
    · rintro ⟨hp, hp'⟩
      by_cases h : p ∈ Set.range (glueRight X X')
      · obtain ⟨x', rfl⟩ := h
        exact Or.inr ⟨x', ⟨hp, fun ⟨y, hy⟩ => hp' ⟨y, (hout y).trans (congrArg _ hy)⟩⟩, rfl⟩
      · obtain ⟨x, rfl⟩ := (exists_glueLeft_or_glueRight X X' p).resolve_right h
        exact Or.inl ⟨x, ⟨hp, fun ⟨y, hy⟩ => h ⟨X'.inEnd y, ((hlr _ _).2 ⟨y, hy.symm, rfl⟩).symm⟩⟩,
          rfl⟩
    · rintro (⟨x, ⟨hx, hx'⟩, rfl⟩ | ⟨x', ⟨hx, hx'⟩, rfl⟩)
      · exact ⟨hx, fun ⟨y, hy⟩ => hx' (((hlr x _).1 hy.symm).imp fun _ h => h.1.symm)⟩
      · exact ⟨hx, fun ⟨y, hy⟩ => hx' ⟨y, hr hy⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ ⟨x', -, h⟩
    exact hx (((hlr x x').1 h.symm).imp fun _ h => h.1.symm)

/-- **Particles with an energy.**  Give every particle the energy `c`, whose real part is not
negative, and count a particle on the common boundary of two pieces once.  For all finite
reference measures this is an action functional. -/
theorem isActionFunctional_particles {c : ℂ} (hc : 0 ≤ c.re)
    [∀ A : Restriction m, MeasurableSpace (FieldClass (particles ⋙ typeToCat) A)]
    [∀ A : Restriction m, DiscreteMeasurableSpace (FieldClass (particles ⋙ typeToCat) A)]
    (μref : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
      Measure (FieldClass (particles ⋙ typeToCat) X.toRestriction))
    [∀ (Y₀ Y₁ : ClosedManifold m) (X : BordismB Y₀ Y₁), IsFiniteMeasure (μref X)] :
    IsActionFunctional (particles ⋙ typeToCat)
      (fun _ _ X => (μref X).withDensityᵥ fun Φ => Complex.exp (-(particleNumber X Φ * c))) μref
      fun _ _ X Φ => particleNumber X Φ * c where
  isFibreProductOfFields _ _ _ X X' := isFibreProductOfFields_particles X X'
  integrable _ _ X := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (.of_forall fun Φ => ?_)
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonneg (Nat.cast_nonneg (particleNumber X Φ)) hc
  factor _ _ _ := rfl
  map_glue _ _ _ X X' Φ := by rw [particleNumber_glue, Nat.cast_add, add_mul]

/-- **The energy of particles is no boundary term.**  On a bordism with a point on neither end, no
function of the fields on the ends gives the energy: with one particle at this point and with no
particle the fields on the ends are the same. -/
theorem particleNumber_ne_boundary {c : ℂ} (hc : c ≠ 0) {x : X.carrier}
    (hx₀ : x ∉ Set.range X.inEnd) (hx₁ : x ∉ Set.range X.outEnd)
    (b : FieldClass (particles ⋙ typeToCat) Y₀.toRestriction →
      FieldClass (particles ⋙ typeToCat) Y₁.toRestriction → ℂ) :
    ∃ Φ, particleNumber X Φ * c ≠
      b (FieldClass.restrict _ X.inEndHom Φ) (FieldClass.restrict _ X.outEndHom Φ) := by
  by_contra! h
  let Φ₀ : FieldClass (particles ⋙ typeToCat) X.toRestriction :=
    fieldClassEquiv particles _ ⟨(∅ : Set X.carrier), Set.finite_empty⟩
  let Φ₁ : FieldClass (particles ⋙ typeToCat) X.toRestriction :=
    fieldClassEquiv particles _ ⟨({x} : Set X.carrier), Set.finite_singleton x⟩
  have h₀ : particleNumber X Φ₀ = 0 := by
    change (∅ \ Set.range X.outEnd).ncard = 0
    rw [Set.empty_sdiff, Set.ncard_empty]
  have h₁ : particleNumber X Φ₁ = 1 := by
    change ({x} \ Set.range X.outEnd).ncard = 1
    rw [sdiff_eq_left.2 (Set.disjoint_singleton_left.2 hx₁), Set.ncard_singleton]
  have hin : FieldClass.restrict _ X.inEndHom Φ₁ = FieldClass.restrict _ X.inEndHom Φ₀ :=
    congrArg (fieldClassEquiv particles _)
      (Subtype.ext (Set.eq_empty_of_forall_notMem fun y hy => hx₀ ⟨y, hy⟩))
  have hout : FieldClass.restrict _ X.outEndHom Φ₁ = FieldClass.restrict _ X.outEndHom Φ₀ :=
    congrArg (fieldClassEquiv particles _)
      (Subtype.ext (Set.eq_empty_of_forall_notMem fun y hy => hx₁ ⟨y, hy⟩))
  have := (h Φ₁).trans ((congrArg₂ b hin hout).trans (h Φ₀).symm)
  simp [h₀, h₁, hc] at this

end Particles

end BordismB

end Unoriented

end

/-
Tests for the evaluation and coevaluation maps of a one-dimensional oriented theory.
-/
import Canon.Bordism.OneDim.Duality
import Canon.Bordism.TQFT.Sanity
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Lemmas.Bordism.BentCylinderReverse
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.IdentityTheory
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.OfBraided
import Canon.Lemmas.CategoryTheory.ModuleCatDual
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for `Canon.Bordism.OneDim.Duality`

The two oriented points: they are the points of the lemma library, their signs are `1` and `-1`,
and no bordism joins them.

The two readings of the interval: each is an interval; their classes are the evaluation and the
coevaluation of the duality between the positive point and its reverse, composed with the
symmetry; the two other readings of the interval are identity morphisms, so every theory sends
them to identities.

The evaluation and the coevaluation of a theory `Z`: the two zigzag identities, so that the two
maps are the evaluation and the coevaluation of an exact pairing; the coevaluation, the
symmetry and the evaluation compose to the value of `Z` on the circle.  With values in abelian
groups the evaluation identifies `Z(pt⁺)` with the dual of `Z(pt⁻)`, the values are finitely
generated, and `ℤ / 2` is the value of no theory on the positive point.

The coevaluation and evaluation bordisms: neither the positive point alone nor two positive
points bound a bordism, so the two end points of an interval with both ends outgoing carry
opposite signs; every bordism that represents one of the two morphisms is an interval; each is
the time reversal of the other; they are the coevaluation and, through the symmetry, the
evaluation of the duality of the bordism category, so the two S-diagrams are identities; the
coevaluation followed by the evaluation is the circle, which the colouring theory sends to the
number of colours, it is not the empty bordism, and adding it to the coevaluation changes the
coevaluation; the maps of a theory are its values on the two bordisms.

Examples: the trivial theory, where both maps are unitors; the identity theory of the bordism
category, where they are the classes of the two intervals, the evaluation starting from
`pt⁺ ⊔ pt⁻` and the coevaluation ending at `pt⁻ ⊔ pt⁺`, in these orders; the colouring theory
with values in abelian groups, where the evaluation is `f ⊗ g ↦ ∑ f(a) g(a)`, the
coevaluation sends `1` to `∑ δ_a ⊗ δ_a`, their composite through the symmetry is the number of
colours, and the evaluation is not zero.
-/

namespace BordismB.OneDimDualitySanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold TensorProduct

universe v u

/-! ### The two oriented points -/

/-- The positive point is the positive point of the lemma library. -/
theorem positivePoint_eq_point : positivePoint = point :=
  rfl

/-- The negative point is the negative point of the lemma library. -/
theorem negativePoint_eq_negPoint : negativePoint = negPoint :=
  rfl

/-- The negative point is the positive point with the opposite orientation. -/
theorem negativePoint_eq_reverse : negativePoint = positivePoint.reverse :=
  rfl

/-- The positive point has signed count `1`. -/
theorem signedCount_positivePoint : signedCount positivePoint = 1 :=
  signedCount_point

/-- The negative point has signed count `-1`. -/
theorem signedCount_negativePoint : signedCount negativePoint = -1 :=
  signedCount_negPoint

/-- The point of the positive point has sign `1`. -/
theorem pointSign_positivePoint (x : positivePoint.carrier) : pointSign positivePoint x = 1 :=
  pointSign_point x

/-- The point of the negative point has sign `-1`. -/
theorem pointSign_negativePoint (x : negativePoint.carrier) : pointSign negativePoint x = -1 :=
  pointSign_negPoint x

/-- No bordism joins the positive point to the negative point: the bordism category has no
morphism between them. -/
theorem isEmpty_hom_positivePoint_negativePoint : IsEmpty (positivePoint ⟶ negativePoint) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨W, -⟩ := Hom.exists_rep f
  have h := signedCount_eq_of_bordism W
  rw [signedCount_positivePoint, signedCount_negativePoint] at h
  exact absurd h (by decide)

/-- The two points together bound: their disjoint union has signed count zero. -/
theorem signedCount_sum_positivePoint_negativePoint :
    signedCount (positivePoint.sum negativePoint) = 0 := by
  refine (signedCount_sum positivePoint negativePoint).trans ?_
  rw [signedCount_positivePoint, signedCount_negativePoint]
  rfl

/-! ### The readings of the interval -/

/-- The interval with both end points incoming is an interval. -/
theorem nonempty_homeomorph_evaluationInterval :
    Nonempty (evaluationInterval.carrier ≃ₜ Set.Icc (0 : ℝ) 1) :=
  ⟨(cylinderDiffeomorph positivePoint).toHomeomorph.trans
    (Homeomorph.prodUnique (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 0)))⟩

/-- The interval with both end points outgoing is an interval. -/
theorem nonempty_homeomorph_coevaluationInterval :
    Nonempty (coevaluationInterval.carrier ≃ₜ Set.Icc (0 : ℝ) 1) :=
  ⟨(cylinderDiffeomorph positivePoint).toHomeomorph.trans
    (Homeomorph.prodUnique (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 0)))⟩

/-- The class of the interval with both end points incoming is the symmetry followed by the
evaluation of the duality of the bordism category between the positive point and its
reverse. -/
theorem mk_evaluationInterval :
    (Hom.mk evaluationInterval :
        positivePoint ⊗ negativePoint ⟶ 𝟙_ (ClosedOrientedManifold 0)) =
      (β_ positivePoint negativePoint).hom ≫ ε_ positivePoint negativePoint :=
  Hom.mk_bendOut_relabelIn_sumComm positivePoint

/-- The class of the interval with both end points outgoing is the coevaluation of the duality
of the bordism category between the positive point and its reverse, followed by the
symmetry. -/
theorem mk_coevaluationInterval :
    (Hom.mk coevaluationInterval :
        𝟙_ (ClosedOrientedManifold 0) ⟶ negativePoint ⊗ positivePoint) =
      η_ positivePoint negativePoint ≫ (β_ positivePoint negativePoint).hom :=
  Hom.mk_bendIn_relabelOut_sumComm positivePoint

/-- The interval read from the positive point to the positive point is the identity of the
bordism category. -/
theorem mk_cylinder_positivePoint :
    (Hom.mk (cylinder positivePoint) : positivePoint ⟶ positivePoint) = 𝟙 positivePoint :=
  rfl

/-- The interval read from the negative point to the negative point is the identity of the
bordism category. -/
theorem mk_mate_cylinder_positivePoint :
    (Hom.mk (cylinder positivePoint).mate : negativePoint ⟶ negativePoint) = 𝟙 negativePoint :=
  Hom.mk_eq_mk (mate_cylinder_equiv positivePoint)

section General

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- Every theory sends the interval read from the negative point to the negative point to an
identity: the source's assumption on the readings with one end point on each side holds. -/
theorem map_mk_mate_cylinder_positivePoint (Z : TQFT 0 D) :
    Z.map (Hom.mk (cylinder positivePoint).mate : negativePoint ⟶ negativePoint) =
      𝟙 (Z.obj negativePoint) := by
  rw [mk_mate_cylinder_positivePoint, Z.map_id]

/-- Every theory sends the interval read from the positive point to the positive point to an
identity. -/
theorem map_mk_cylinder_positivePoint (Z : TQFT 0 D) :
    Z.map (Hom.mk (cylinder positivePoint) : positivePoint ⟶ positivePoint) =
      𝟙 (Z.obj positivePoint) :=
  Z.map_id positivePoint

/-! ### The zigzag identities -/

/-- The evaluation and the coevaluation of a theory are the evaluation and the coevaluation of
an exact pairing: they exhibit the value on the negative point as a dual of the value on the
positive point. -/
theorem exists_exactPairing (Z : TQFT 0 D) :
    ∃ e : ExactPairing (Z.obj negativePoint) (Z.obj positivePoint),
      e.evaluation' = Z.evaluationCoevaluation.1 ∧
        e.coevaluation' = Z.evaluationCoevaluation.2 :=
  TQFT.exists_exactPairing_swap positivePoint Z

/-- The first zigzag identity: `(B ⊗ id) ∘ (id ⊗ B∨)` is the identity of the value on the
positive point, up to the unitors and the associator. -/
theorem zigzag_positivePoint (Z : TQFT 0 D) :
    Z.obj positivePoint ◁ Z.evaluationCoevaluation.2 ≫
        (α_ (Z.obj positivePoint) (Z.obj negativePoint) (Z.obj positivePoint)).inv ≫
        Z.evaluationCoevaluation.1 ▷ Z.obj positivePoint =
      (ρ_ (Z.obj positivePoint)).hom ≫ (λ_ (Z.obj positivePoint)).inv := by
  obtain ⟨e, h1, h2⟩ := exists_exactPairing Z
  rw [← h1, ← h2]
  exact e.coevaluation_evaluation'

/-- The second zigzag identity: `(id ⊗ B) ∘ (B∨ ⊗ id)` is the identity of the value on the
negative point, up to the unitors and the associator. -/
theorem zigzag_negativePoint (Z : TQFT 0 D) :
    Z.evaluationCoevaluation.2 ▷ Z.obj negativePoint ≫
        (α_ (Z.obj negativePoint) (Z.obj positivePoint) (Z.obj negativePoint)).hom ≫
        Z.obj negativePoint ◁ Z.evaluationCoevaluation.1 =
      (λ_ (Z.obj negativePoint)).hom ≫ (ρ_ (Z.obj negativePoint)).inv := by
  obtain ⟨e, h1, h2⟩ := exists_exactPairing Z
  rw [← h1, ← h2]
  exact e.evaluation_coevaluation'

/-- The coevaluation, the symmetry and the evaluation compose to the value of the theory on
the circle, the closed bordism class made of the two bent intervals. -/
theorem coevaluation_braiding_evaluation (Z : TQFT 0 D) :
    Z.evaluationCoevaluation.2 ≫ (β_ (Z.obj negativePoint) (Z.obj positivePoint)).hom ≫
        Z.evaluationCoevaluation.1 =
      ε Z.toFunctor ≫
        Z.map (η_ positivePoint negativePoint ≫
          (β_ positivePoint negativePoint).hom ≫
          ε_ positivePoint negativePoint) ≫
        η Z.toFunctor := by
  refine (TQFT.coev_braiding_ev Z _ _).trans ?_
  rw [mk_evaluationInterval, mk_coevaluationInterval]
  congr 3
  exact (Category.assoc _ _ _).trans (congrArg _
    (SymmetricCategory.symmetry_assoc positivePoint negativePoint _))

/-- The evaluation does not depend on the side on which the interval is bent: it is also the
symmetry of the target followed by the value of the theory on the interval read from
`pt⁻ ⊔ pt⁺`, the evaluation of the duality of the bordism category. -/
theorem evaluation_eq_braiding_comp (Z : TQFT 0 D) :
    Z.evaluationCoevaluation.1 =
      (β_ (Z.obj positivePoint) (Z.obj negativePoint)).hom ≫
        μ Z.toFunctor negativePoint positivePoint ≫
        Z.map (ε_ positivePoint negativePoint) ≫ η Z.toFunctor := by
  change μ Z.toFunctor positivePoint negativePoint ≫ Z.map (Hom.mk evaluationInterval :
    positivePoint ⊗ negativePoint ⟶ 𝟙_ (ClosedOrientedManifold 0)) ≫ η Z.toFunctor = _
  rw [mk_evaluationInterval, Functor.map_comp, Functor.map_braiding, Category.assoc,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc]

/-- The coevaluation does not depend on the side on which the interval is bent: it is also the
value of the theory on the interval read to `pt⁺ ⊔ pt⁻`, the coevaluation of the duality of
the bordism category, followed by the symmetry of the target. -/
theorem coevaluation_eq_comp_braiding (Z : TQFT 0 D) :
    Z.evaluationCoevaluation.2 =
      ε Z.toFunctor ≫ Z.map (η_ positivePoint negativePoint) ≫
        δ Z.toFunctor positivePoint negativePoint ≫
        (β_ (Z.obj positivePoint) (Z.obj negativePoint)).hom := by
  change ε Z.toFunctor ≫ Z.map (Hom.mk coevaluationInterval :
    𝟙_ (ClosedOrientedManifold 0) ⟶ negativePoint ⊗ positivePoint) ≫
      δ Z.toFunctor negativePoint positivePoint = _
  rw [mk_coevaluationInterval, Functor.map_comp, Functor.map_braiding, Category.assoc,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

end General

/-! ### Examples -/

/-- In the trivial theory the evaluation and the coevaluation are the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙` of
the unit object and its inverse. -/
theorem evaluationCoevaluation_trivial (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] :
    (TQFTSanity.trivial 0 D).evaluationCoevaluation = ((λ_ (𝟙_ D)).hom, (λ_ (𝟙_ D)).inv) := by
  have hη : η (TQFTSanity.trivial 0 D).toFunctor = 𝟙 (𝟙_ D) := TQFT.η_ofBraided _ _
  have hδ : δ (TQFTSanity.trivial 0 D).toFunctor negativePoint positivePoint =
      (λ_ (𝟙_ D)).inv := TQFT.δ_ofBraided _ _ _ _
  unfold TQFT.evaluationCoevaluation
  rw [hη, hδ]
  exact Prod.ext ((congrArg _ (Category.comp_id _)).trans (Category.comp_id _))
    ((Category.id_comp _).trans (Category.id_comp _))

/-- The source's example: in the bordism category of dimension one, the evaluation and the
coevaluation of the identity theory are the classes of the interval read from `pt⁺ ⊔ pt⁻` to
the empty manifold and from the empty manifold to `pt⁻ ⊔ pt⁺`. -/
theorem evaluationCoevaluation_identity :
    (TQFT.identity 0).evaluationCoevaluation =
      ((β_ positivePoint negativePoint).hom ≫ ε_ positivePoint negativePoint,
        η_ positivePoint negativePoint ≫ (β_ positivePoint negativePoint).hom) := by
  have hη : η (TQFT.identity 0).toFunctor = 𝟙 (𝟙_ (ClosedOrientedManifold 0)) :=
    TQFT.η_ofBraided _ _
  have hδ : δ (TQFT.identity 0).toFunctor negativePoint positivePoint =
      𝟙 (negativePoint ⊗ positivePoint) := TQFT.δ_ofBraided _ _ _ _
  unfold TQFT.evaluationCoevaluation
  rw [hη, hδ]
  exact Prod.ext
    (((Category.id_comp _).trans (Category.comp_id _)).trans mk_evaluationInterval)
    (((Category.id_comp _).trans (Category.comp_id _)).trans mk_coevaluationInterval)

/-- The positive point is connected. -/
instance connectedSpace_positivePoint : ConnectedSpace positivePoint.carrier :=
  inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 0)))

/-- The colouring theory with values in abelian groups: the evaluation of two functions on
the colourings of the two points is the sum over the colours of the products of their
values. -/
theorem colouring_evaluation_tmul (κ : Type) [Fintype κ]
    (f : LocallyConstant positivePoint.carrier κ → ℤ)
    (g : LocallyConstant negativePoint.carrier κ → ℤ) :
    (colouringTQFT ℤ κ 0).evaluationCoevaluation.1.hom (f ⊗ₜ[ℤ] g) =
      ∑ a : κ, f (LocallyConstant.const positivePoint.carrier a) *
        g (LocallyConstant.const negativePoint.carrier a) :=
  colouringTQFT_swappedEvaluation_tmul positivePoint ℤ κ f g

/-- The colouring theory with values in abelian groups: the coevaluation sends `1` to the sum
over the colours of the tensors of the two indicator functions of the colour. -/
theorem colouring_coevaluation_one (κ : Type) [Fintype κ]
    [DecidableEq (LocallyConstant positivePoint.carrier κ)]
    [h : DecidableEq (LocallyConstant negativePoint.carrier κ)] :
    (colouringTQFT ℤ κ 0).evaluationCoevaluation.2.hom (1 : ℤ) =
      ∑ a : κ, (Pi.single (LocallyConstant.const negativePoint.carrier a) (1 : ℤ) :
          LocallyConstant negativePoint.carrier κ → ℤ) ⊗ₜ[ℤ]
        (Pi.single (LocallyConstant.const positivePoint.carrier a) (1 : ℤ) :
          LocallyConstant positivePoint.carrier κ → ℤ) :=
  @colouringTQFT_swappedCoevaluation_one 0 positivePoint ℤ _ κ _ _ _ _ h

/-- The colouring theory with values in abelian groups: the coevaluation, the exchange of the
two factors and the evaluation send `1` to the number of colours, the value on the circle. -/
theorem colouring_evaluation_braiding_coevaluation (κ : Type) [Fintype κ] :
    (colouringTQFT ℤ κ 0).evaluationCoevaluation.1.hom
        ((β_ ((colouringTQFT ℤ κ 0).obj negativePoint)
            ((colouringTQFT ℤ κ 0).obj positivePoint)).hom.hom
          ((colouringTQFT ℤ κ 0).evaluationCoevaluation.2.hom (1 : ℤ))) =
      (Fintype.card κ : ℤ) :=
  (TQFT.ev_braiding_coev_apply (colouringTQFT ℤ κ 0) _ _).trans
    (colouringTQFT_loop positivePoint ℤ κ)

/-- The evaluation of the colouring theory with two colours is not the zero map. -/
theorem colouring_evaluation_ne_zero :
    (colouringTQFT ℤ Bool 0).evaluationCoevaluation.1 ≠ 0 := by
  intro h
  have h1 := colouring_evaluation_tmul Bool (fun _ => 1) (fun _ => 1)
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  have h2 : (0 : ℤ) = ∑ _a : Bool, (1 : ℤ) * 1 := h1
  have h3 : ∑ _a : Bool, (1 : ℤ) * 1 = 2 := by decide
  omega

/-! ### Values in abelian groups -/

/-- The source's case, a theory with values in abelian groups: the evaluation is a perfect
pairing, it identifies the value on the positive point with the dual of the value on the
negative point. -/
theorem exists_dualEquiv (Z : TQFT 0 (ModuleCat.{0} ℤ)) :
    ∃ e : Z.obj positivePoint ≃ₗ[ℤ] Module.Dual ℤ (Z.obj negativePoint),
      ∀ (a : Z.obj positivePoint) (b : Z.obj negativePoint),
        e a b = Z.evaluationCoevaluation.1.hom (a ⊗ₜ[ℤ] b) := by
  obtain ⟨p, h1, -⟩ := exists_exactPairing Z
  let _ := p
  refine ⟨ModuleCat.exactPairingDualEquiv (Z.obj negativePoint) (Z.obj positivePoint),
    fun a b => ?_⟩
  rw [← h1]
  rfl

/-- Something that is not a value: no theory with values in abelian groups takes the positive
point to `ℤ / 2`, which has no nonzero map to `ℤ` and so is the dual of no abelian group. -/
theorem not_exists_obj_positivePoint_equiv_zmod_two :
    ¬ ∃ Z : TQFT 0 (ModuleCat.{0} ℤ), Nonempty (Z.obj positivePoint ≃ₗ[ℤ] ZMod 2) := by
  rintro ⟨Z, ⟨φ⟩⟩
  obtain ⟨e, -⟩ := exists_dualEquiv Z
  have h2 : e (φ.symm 1) + e (φ.symm 1) = 0 := by
    rw [← map_add, ← map_add, show (1 : ZMod 2) + 1 = 0 from by decide, map_zero, map_zero]
  have h0 : e (φ.symm 1) = 0 := by
    refine LinearMap.ext fun b => ?_
    have h3 : e (φ.symm 1) b + e (φ.symm 1) b = 0 := LinearMap.congr_fun h2 b
    rw [LinearMap.zero_apply]
    omega
  have h1 : (1 : ZMod 2) = 0 := by
    have := congrArg φ (e.injective (h0.trans (map_zero e).symm))
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  exact absurd h1 (by decide)

/-! ### The coevaluation and evaluation bordisms: the ends -/

/-- Something that fails: no bordism from the empty manifold ends in two positive points, so
the two end points of an interval with both ends outgoing cannot have the same sign. -/
theorem isEmpty_hom_unit_positivePoint_tensor_positivePoint :
    IsEmpty (𝟙_ (ClosedOrientedManifold 0) ⟶ positivePoint ⊗ positivePoint) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨W, -⟩ := Hom.exists_rep f
  have h : signedCount (ClosedOrientedManifold.empty 0) =
      signedCount positivePoint + signedCount positivePoint :=
    (signedCount_eq_of_bordism W).trans (signedCount_sum positivePoint positivePoint)
  rw [signedCount_of_isEmpty, signedCount_positivePoint] at h
  exact absurd h (by decide)

/-- Something that fails: the positive point alone does not bound, there is no bordism from the
empty manifold to it. -/
theorem isEmpty_hom_unit_positivePoint :
    IsEmpty (𝟙_ (ClosedOrientedManifold 0) ⟶ positivePoint) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨W, -⟩ := Hom.exists_rep f
  have h : signedCount (ClosedOrientedManifold.empty 0) = signedCount positivePoint :=
    signedCount_eq_of_bordism W
  rw [signedCount_of_isEmpty, signedCount_positivePoint] at h
  exact absurd h (by decide)

/-! ### The coevaluation and evaluation bordisms are intervals -/

/-- Every bordism that represents the coevaluation is a single compact interval. -/
theorem nonempty_homeomorph_of_mk_eq_coevaluation
    (W : BordismB (ClosedOrientedManifold.empty 0) (positivePoint.sum negativePoint))
    (h : Hom.mk W = coevaluationEvaluation.1) :
    Nonempty (W.carrier ≃ₜ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 h
  exact ⟨ψ.toHomeomorph.trans ((cylinderDiffeomorph positivePoint).toHomeomorph.trans
    (Homeomorph.prodUnique (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 0))))⟩

/-- Every bordism that represents the evaluation is a single compact interval. -/
theorem nonempty_homeomorph_of_mk_eq_evaluation
    (W : BordismB (positivePoint.sum negativePoint) (ClosedOrientedManifold.empty 0))
    (h : Hom.mk W = coevaluationEvaluation.2) :
    Nonempty (W.carrier ≃ₜ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 h
  exact ⟨ψ.toHomeomorph.trans ((cylinderDiffeomorph positivePoint).toHomeomorph.trans
    (Homeomorph.prodUnique (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 0))))⟩

/-! ### Time reversal -/

/-- The evaluation is the time reversal of the coevaluation: the class of the coevaluation
interval with the opposite orientation, its two ends keeping their signs and becoming
incoming. -/
theorem reverse_coevaluation :
    Hom.reverse coevaluationEvaluation.1 = coevaluationEvaluation.2 :=
  Hom.reverse_mk_bendIn_cylinder positivePoint

/-- The coevaluation is the time reversal of the evaluation. -/
theorem reverse_evaluation :
    Hom.reverse coevaluationEvaluation.2 = coevaluationEvaluation.1 := by
  rw [← reverse_coevaluation, Hom.reverse_reverse]

/-! ### Duality: the S-diagrams -/

/-- The coevaluation is the coevaluation of the duality of the bordism category between the
positive point and its reverse. -/
theorem coevaluation_eq :
    coevaluationEvaluation.1 = η_ positivePoint negativePoint :=
  rfl

/-- The evaluation is the symmetry followed by the evaluation of the duality of the bordism
category between the positive point and its reverse. -/
theorem evaluation_eq :
    coevaluationEvaluation.2 =
      (β_ positivePoint negativePoint).hom ≫ ε_ positivePoint negativePoint :=
  Hom.mk_bendOut_relabelIn_sumComm positivePoint

/-- The evaluation read from `pt⁻ ⊔ pt⁺`, through the symmetry, is the evaluation of the
duality of the bordism category. -/
theorem braiding_comp_evaluation :
    (β_ negativePoint positivePoint).hom ≫ coevaluationEvaluation.2 =
      ε_ positivePoint negativePoint := by
  rw [evaluation_eq]
  exact SymmetricCategory.symmetry_assoc negativePoint positivePoint _

/-- The negative point is the dual of the positive point: the coevaluation and the evaluation,
the latter read from `pt⁻ ⊔ pt⁺`, are the two maps of an exact pairing. -/
theorem exists_exactPairing_points :
    ∃ e : ExactPairing positivePoint negativePoint,
      e.coevaluation' = coevaluationEvaluation.1 ∧
        e.evaluation' = (β_ negativePoint positivePoint).hom ≫ coevaluationEvaluation.2 :=
  ⟨ClosedOrientedManifold.exactPairing positivePoint, rfl, braiding_comp_evaluation.symm⟩

/-- The first S-diagram: the positive point goes to the three points `+, -, +` by the
coevaluation and back to the positive point by the evaluation, and the composite is the
identity. -/
theorem sDiagram_positivePoint :
    (λ_ positivePoint).inv ≫ coevaluationEvaluation.1 ▷ positivePoint ≫
        (α_ positivePoint negativePoint positivePoint).hom ≫
        positivePoint ◁ ((β_ negativePoint positivePoint).hom ≫ coevaluationEvaluation.2) ≫
        (ρ_ positivePoint).hom = 𝟙 positivePoint := by
  have h : η_ positivePoint negativePoint ▷ positivePoint ≫
      (α_ positivePoint negativePoint positivePoint).hom ≫
      positivePoint ◁ ε_ positivePoint negativePoint =
      (λ_ positivePoint).hom ≫ (ρ_ positivePoint).inv :=
    ExactPairing.evaluation_coevaluation positivePoint negativePoint
  rw [braiding_comp_evaluation, coevaluation_eq]
  calc (λ_ positivePoint).inv ≫ η_ positivePoint negativePoint ▷ positivePoint ≫
        (α_ positivePoint negativePoint positivePoint).hom ≫
        positivePoint ◁ ε_ positivePoint negativePoint ≫ (ρ_ positivePoint).hom
      = (λ_ positivePoint).inv ≫ (η_ positivePoint negativePoint ▷ positivePoint ≫
        (α_ positivePoint negativePoint positivePoint).hom ≫
        positivePoint ◁ ε_ positivePoint negativePoint) ≫ (ρ_ positivePoint).hom := by
        simp only [Category.assoc]
    _ = 𝟙 positivePoint := by
        rw [h]
        simp

/-- The second S-diagram: the negative point goes to the three points `-, +, -` by the
coevaluation and back to the negative point by the evaluation, and the composite is the
identity. -/
theorem sDiagram_negativePoint :
    (ρ_ negativePoint).inv ≫ negativePoint ◁ coevaluationEvaluation.1 ≫
        (α_ negativePoint positivePoint negativePoint).inv ≫
        ((β_ negativePoint positivePoint).hom ≫ coevaluationEvaluation.2) ▷ negativePoint ≫
        (λ_ negativePoint).hom = 𝟙 negativePoint := by
  have h : negativePoint ◁ η_ positivePoint negativePoint ≫
      (α_ negativePoint positivePoint negativePoint).inv ≫
      ε_ positivePoint negativePoint ▷ negativePoint =
      (ρ_ negativePoint).hom ≫ (λ_ negativePoint).inv :=
    ExactPairing.coevaluation_evaluation positivePoint negativePoint
  rw [braiding_comp_evaluation, coevaluation_eq]
  calc (ρ_ negativePoint).inv ≫ negativePoint ◁ η_ positivePoint negativePoint ≫
        (α_ negativePoint positivePoint negativePoint).inv ≫
        ε_ positivePoint negativePoint ▷ negativePoint ≫ (λ_ negativePoint).hom
      = (ρ_ negativePoint).inv ≫ (negativePoint ◁ η_ positivePoint negativePoint ≫
        (α_ negativePoint positivePoint negativePoint).inv ≫
        ε_ positivePoint negativePoint ▷ negativePoint) ≫ (λ_ negativePoint).hom := by
        simp only [Category.assoc]
    _ = 𝟙 negativePoint := by
        rw [h]
        simp

/-! ### The circle -/

/-- The coevaluation followed by the evaluation is the circle: the colouring theory with values
in abelian groups sends this closed bordism class to the number of colours. -/
theorem colouring_coevaluation_comp_evaluation (κ : Type) [Fintype κ] :
    (η (colouringTQFT ℤ κ 0).toFunctor).hom
        (((colouringTQFT ℤ κ 0).map
          (coevaluationEvaluation.1 ≫ coevaluationEvaluation.2)).hom
          ((ε (colouringTQFT ℤ κ 0).toFunctor).hom (1 : ℤ))) = (Fintype.card κ : ℤ) :=
  colouringTQFT_mk_bendIn_cylinder_comp positivePoint ℤ κ

/-- The circle is not the empty bordism: the coevaluation followed by the evaluation is not the
identity of the empty manifold. -/
theorem coevaluation_comp_evaluation_ne_id :
    coevaluationEvaluation.1 ≫ coevaluationEvaluation.2 ≠
      𝟙 (𝟙_ (ClosedOrientedManifold 0)) := by
  intro h
  have h1 := colouring_coevaluation_comp_evaluation Bool
  rw [h, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    TQFT.η_hom_ε_hom, Fintype.card_bool] at h1
  have h2 : (1 : ℤ) = ((2 : ℕ) : ℤ) := h1
  omega

/-- A closed component matters: the coevaluation together with a circle is not the
coevaluation. -/
theorem coevaluation_comp_evaluation_comp_coevaluation_ne :
    coevaluationEvaluation.1 ≫ coevaluationEvaluation.2 ≫ coevaluationEvaluation.1 ≠
      coevaluationEvaluation.1 := by
  intro h
  have h1 := colouring_coevaluation_comp_evaluation Bool
  have h2 : coevaluationEvaluation.1 ≫ coevaluationEvaluation.2 =
      (coevaluationEvaluation.1 ≫ coevaluationEvaluation.2) ≫
        coevaluationEvaluation.1 ≫ coevaluationEvaluation.2 := by
    conv_lhs => rw [← h]
    simp only [Category.assoc]
  have h3 := h1
  rw [h2, TQFT.η_map_comp_ε, h1, Fintype.card_bool] at h3
  have h4 : ((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) := h3
  omega

/-! ### Links between the bordisms and the maps of a theory -/

/-- The coevaluation followed by the symmetry is the class of the interval with both end
points outgoing read to `pt⁻ ⊔ pt⁺`. -/
theorem coevaluation_comp_braiding :
    coevaluationEvaluation.1 ≫ (β_ positivePoint negativePoint).hom =
      Hom.mk coevaluationInterval :=
  (Hom.mk_bendIn_relabelOut_sumComm positivePoint).symm

/-- The evaluation and coevaluation maps of a one-dimensional theory are its values on the
evaluation and on the coevaluation followed by the symmetry, between the tensor and unit
comparisons. -/
theorem evaluationCoevaluation_eq {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (Z : TQFT 0 D) :
    Z.evaluationCoevaluation =
      (μ Z.toFunctor positivePoint negativePoint ≫ Z.map coevaluationEvaluation.2 ≫
          η Z.toFunctor,
        ε Z.toFunctor ≫
          Z.map (coevaluationEvaluation.1 ≫ (β_ positivePoint negativePoint).hom) ≫
          δ Z.toFunctor negativePoint positivePoint) := by
  rw [coevaluation_comp_braiding]
  rfl

/-! ### The signs of the end points -/

/-- The two end points of the coevaluation, read off its target: the first carries the standard
orientation of the point `ℝ⁰`, the second the opposite one. -/
theorem preserves_inl_right_coevaluation :
    (Manifold.Orientation.euclidean 0).Preserves
        (Arrow.mk coevaluationEvaluation.1).right.orientation Sum.inl ∧
      (Manifold.Orientation.euclidean 0).Reverses
        (Arrow.mk coevaluationEvaluation.1).right.orientation Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _,
    Manifold.Orientation.neg_preserves_iff.1 (Manifold.Orientation.preserves_inr _ _)⟩

/-- The two end points of the coevaluation, read off its target: the first is a point of
sign `1` and the second a point of sign `-1`. -/
theorem pointSign_right_coevaluation :
    pointSign (Arrow.mk coevaluationEvaluation.1).right
        (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))) = 1 ∧
      pointSign (Arrow.mk coevaluationEvaluation.1).right
        (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))) = -1 :=
  ⟨(pointSign_eq_of_preservesAt (Manifold.Orientation.preserves_inl _ _ _)).trans
      (pointSign_positivePoint _),
    (pointSign_eq_of_preservesAt (Manifold.Orientation.preserves_inr _ _ _)).trans
      (pointSign_negativePoint _)⟩

/-- The evaluation map of the identity theory starts from `pt⁺ ⊔ pt⁻`, in this order: the first
point of its source carries the standard orientation of the point `ℝ⁰`, the second the opposite
one. -/
theorem preserves_inl_left_evaluation_identity :
    (Manifold.Orientation.euclidean 0).Preserves
        (Arrow.mk (TQFT.identity 0).evaluationCoevaluation.1).left.orientation Sum.inl ∧
      (Manifold.Orientation.euclidean 0).Reverses
        (Arrow.mk (TQFT.identity 0).evaluationCoevaluation.1).left.orientation Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _,
    Manifold.Orientation.neg_preserves_iff.1 (Manifold.Orientation.preserves_inr _ _)⟩

/-- The coevaluation map of the identity theory ends at `pt⁻ ⊔ pt⁺`, in this order: the first
point of its target carries the opposite of the standard orientation of the point `ℝ⁰`, the
second the standard one. -/
theorem reverses_inl_right_coevaluation_identity :
    (Manifold.Orientation.euclidean 0).Reverses
        (Arrow.mk (TQFT.identity 0).evaluationCoevaluation.2).right.orientation Sum.inl ∧
      (Manifold.Orientation.euclidean 0).Preserves
        (Arrow.mk (TQFT.identity 0).evaluationCoevaluation.2).right.orientation Sum.inr :=
  ⟨Manifold.Orientation.neg_preserves_iff.1 (Manifold.Orientation.preserves_inl _ _),
    Manifold.Orientation.preserves_inr _ _⟩

end BordismB.OneDimDualitySanity

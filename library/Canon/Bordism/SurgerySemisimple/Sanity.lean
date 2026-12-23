/-
Tests for surgery semisimple field theories.
-/
import Canon.Bordism.BallsRemoved
import Canon.Bordism.EulerTheory
import Canon.Bordism.SurgerySemisimple
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.NotSurgerySemisimple
import Canon.Lemmas.Bordism.PuncturedSphereDisc
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.HandleCalculus.Domain.SurgeryVectors
import Canon.Lemmas.HandleCalculus.SurgeryOperators

/-!
# Tests for surgery semisimple field theories

* A theory in which every map out of `Z(S³)` given by a connecting bordism is onto has the
  property; so the Euler characteristic theories, which are invertible, have it for all parameters.
* Connected-sum semisimplicity implies surgery semisimplicity, and is the same when the bordisms
  to `S³` span `Z(S³)`; the Euler characteristic theories have both, and that hypothesis.
* In a surgery semisimple theory `D³ × S¹` and `S² × D²` may have different vectors: the operator
  is needed.
* Quinn's theory of the space `B(ℤ/2)` has neither.
* Thickened circles and punctured `S² × D²`s exist on one `S² × S¹`, so the condition is not
  vacuous; the first contains the circle at the centre, the second misses the centre of the removed
  ball.
-/

namespace BordismB

namespace SurgerySemisimpleSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff

universe u

/-- A theory whose maps from `Z(S³)` are all onto is surgery semisimple. -/
theorem isSurgerySemisimple_of_surjective {k : Type u} [CommRing k]
    (Z : TQFT 3 (ModuleCat.{u} k))
    (h : ∀ (Y : ClosedOrientedManifold 3)
      (P : BordismB (ClosedOrientedManifold.sphere 3) Y),
      Function.Surjective
        (Z.map (Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom) :
    Z.IsSurgerySemisimple := fun Y _ _ _ P _ _ _ _ _ =>
  LinearMap.mem_range.2 (h Y P _)

/-- **Real example.**  The Euler characteristic theory of dimension four is surgery semisimple,
for every pair of parameters. -/
theorem isSurgerySemisimple_eulerTQFT (κ ℓ : ℂ) :
    (eulerTQFT 3 κ ℓ).IsSurgerySemisimple := by
  refine isSurgerySemisimple_of_surjective _ fun Y P => ?_
  show Function.Surjective (eulerMap κ ℓ (Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom
  rw [eulerMap_mk]
  intro z
  refine ⟨(eulerWeight κ ℓ P)⁻¹ * z, ?_⟩
  show eulerWeight κ ℓ P * ((eulerWeight κ ℓ P)⁻¹ * z) = z
  rw [← mul_assoc, mul_inv_cancel₀ (show eulerWeight κ ℓ P ≠ 0 from Complex.exp_ne_zero _),
    one_mul]

/-- **Link of the two forms.**  A connected-sum semisimple theory is surgery semisimple: every
`Z((S² × D²) # X)` is in the image of `Z(P)`. -/
theorem isSurgerySemisimple_of_isConnectedSumSemisimple {k : Type u} [CommRing k]
    {Z : TQFT 3 (ModuleCat.{u} k)} (h : Z.IsConnectedSumSemisimple) : Z.IsSurgerySemisimple := by
  intro Y e W ι P ι' Φ he hW hP
  refine Submodule.span_le.2 ?_ (h Y e W ι P ι' Φ he hW hP)
  rintro _ ⟨X, rfl⟩
  exact LinearMap.mem_range.2 ⟨(ε Z.toFunctor ≫ Z.map X).hom (1 : k), rfl⟩

/-- **Real example.**  The Euler characteristic theory is connected-sum semisimple as soon as
`S³` bounds. -/
theorem isConnectedSumSemisimple_eulerTQFT (κ ℓ : ℂ)
    (X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3) :
    (eulerTQFT 3 κ ℓ).IsConnectedSumSemisimple := by
  intro Y e W ι P ι' Φ he hW hP
  obtain ⟨V, rfl⟩ := Hom.exists_rep X
  let v : ℂ := eulerWeight κ ℓ P * eulerWeight κ ℓ V
  have hv : v ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hm : v ∈ Submodule.span ℂ (Set.range
      fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
        (ε (eulerTQFT 3 κ ℓ).toFunctor ≫ (eulerTQFT 3 κ ℓ).map X ≫
          (eulerTQFT 3 κ ℓ).map
            (Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom (1 : ℂ)) := by
    refine Submodule.subset_span ⟨Hom.mk V, ?_⟩
    show eulerWeight κ ℓ P * (eulerWeight κ ℓ V * 1) = v
    rw [mul_one]
  have e : ((ε (eulerTQFT 3 κ ℓ).toFunctor ≫ (eulerTQFT 3 κ ℓ).map
      (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : ℂ) : ℂ) =
      eulerWeight κ ℓ W / v * v := by
    show eulerWeight κ ℓ W * 1 = _
    rw [mul_one, div_mul_cancel₀ _ hv]
  have hs := Submodule.smul_mem _ (eulerWeight κ ℓ W / v) hm
  exact Eq.subst (motive := fun x : ℂ => x ∈ _) e.symm hs

/-- **Failing example.**  Quinn's theory of `B(ℤ/2)` is neither surgery semisimple nor
connected-sum semisimple. -/
theorem exists_not_isSurgerySemisimple :
    ∃ Z : TQFT 3 (ModuleCat ℂ), ¬ Z.IsSurgerySemisimple ∧ ¬ Z.IsConnectedSumSemisimple := by
  obtain ⟨Z, hZ⟩ := exists_tqft_not_isSurgerySemisimple
  exact ⟨Z, hZ, fun h => hZ (isSurgerySemisimple_of_isConnectedSumSemisimple h)⟩

variable {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- **Real example.**  `D³ × S¹` is a bordism to `S² × S¹`: thickened circles exist. -/
theorem exists_isThickenedCircle :
    ∃ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
      Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e ∧
        IsThickenedCircle W e ι := by
  obtain ⟨W, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_thickenedCircle
  exact ⟨SphereCircle.manifold, SphereCircle.prod, W, ι, SphereCircle.preserves_prod,
    ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩

/-- **Real example.**  The two bordisms of the definitions exist on one identification of `S² × S¹`,
and the three-sphere bounds. -/
theorem exists_pieces :
    ∃ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
      (P : BordismB (ClosedOrientedManifold.sphere 3) Y)
      (ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞),
      Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e ∧
        IsThickenedCircle W e ι ∧ IsPuncturedSphereDisc P e ι' Φ ∧
        Nonempty (𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3) := by
  obtain ⟨W, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_thickenedCircle
  obtain ⟨B, P, ι', Φ, hP⟩ := exists_puncturedSphereDisc
  exact ⟨SphereCircle.manifold, SphereCircle.prod, W, ι, P, ι', Φ, SphereCircle.preserves_prod,
    ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩, hP, ⟨Hom.mk B⟩⟩

/-- **Real example, with nothing assumed.**  The three-sphere bounds a ball, so every Euler
characteristic theory is connected-sum semisimple. -/
theorem isConnectedSumSemisimple_eulerTQFT_all (κ ℓ : ℂ) :
    (eulerTQFT 3 κ ℓ).IsConnectedSumSemisimple := by
  obtain ⟨B, -, -, -, -⟩ := exists_puncturedSphereDisc
  exact isConnectedSumSemisimple_eulerTQFT κ ℓ (Hom.mk B)

/-- **Link, converse.**  When the bordisms to `S³` span `Z(S³)`, surgery semisimplicity is
connected-sum semisimplicity. -/
theorem isSurgerySemisimple_iff_of_span {k : Type u} [CommRing k] {Z : TQFT 3 (ModuleCat.{u} k)}
    (h : Submodule.span k (Set.range
      fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
        (ε Z.toFunctor ≫ Z.map X).hom (1 : k)) = ⊤) :
    Z.IsSurgerySemisimple ↔ Z.IsConnectedSumSemisimple :=
  HandleCalculus.isSurgerySemisimple_iff_isConnectedSumSemisimple h

/-- The hypothesis of the converse holds in the Euler characteristic theories. -/
theorem span_bordisms_eulerTQFT (κ ℓ : ℂ) :
    Submodule.span ℂ (Set.range
      fun X : 𝟙_ (ClosedOrientedManifold 3) ⟶ ClosedOrientedManifold.sphere 3 =>
        (ε (eulerTQFT 3 κ ℓ).toFunctor ≫ (eulerTQFT 3 κ ℓ).map X).hom (1 : ℂ)) = ⊤ := by
  obtain ⟨B, -, -, -, -⟩ := exists_puncturedSphereDisc
  exact HandleCalculus.span_bordisms_eulerTQFT κ ℓ B

/-- A thickened circle contains the whole circle at the centre of the ball. -/
theorem exists_centre {W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (h : IsThickenedCircle W e ι)
    (z : Circle) : ∃ w, ι w = (0, z) := by
  have : ((0 : EuclideanSpace ℝ (Fin 3)), z) ∈ Set.range ι := by
    rw [h.2.1]
    exact ⟨Metric.mem_closedBall_self zero_le_one, Set.mem_univ _⟩
  exact this

/-- The centre of the removed ball is no point of the punctured `S² × D²`, though it is a point
of the interior of `S² × D²`. -/
theorem centre_notMem {P : BordismB (ClosedOrientedManifold.sphere 3) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞}
    (h : IsPuncturedSphereDisc P e ι Φ) :
    Φ 0 ∈ Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ Φ 0 ∉ Set.range ι := by
  refine ⟨h.2.2.1 ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩, ?_⟩
  rw [h.2.2.2.1]
  exact fun hx => hx.2 ⟨0, Metric.mem_ball_self one_pos, rfl⟩

/-- The boundary sphere of the removed ball is the incoming end, and lies off the outgoing one. -/
theorem inEnd_ne_outEnd {P : BordismB (ClosedOrientedManifold.sphere 3) Y}
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (y : Y.carrier) :
    P.inEnd z ≠ P.outEnd y := fun h =>
  Set.disjoint_left.1 P.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- **The surgery costs one point operator.**  A surgery semisimple theory has, on one
`S² × S¹` with its two pieces, an element of `Z(S³)` which the punctured `S² × D²` carries to the
vector of the thickened circle. -/
theorem exists_operator_of_isSurgerySemisimple {k : Type u} [CommRing k]
    {Z : TQFT 3 (ModuleCat.{u} k)} (h : Z.IsSurgerySemisimple) :
    ∃ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
      (P : BordismB (ClosedOrientedManifold.sphere 3) Y)
      (ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞)
      (a : Z.obj (ClosedOrientedManifold.sphere 3)),
      IsThickenedCircle W e ι ∧ IsPuncturedSphereDisc P e ι' Φ ∧
        (Z.map (Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ Y)).hom a =
          (ε Z.toFunctor ≫
            Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k) := by
  obtain ⟨Y, e, W, ι, P, ι', Φ, he, hW, hP, -⟩ := exists_pieces
  obtain ⟨a, ha⟩ := h Y e W ι P ι' Φ he hW hP
  exact ⟨Y, e, W, ι, P, ι', Φ, a, hW, hP, ha⟩

/-- **The operator is needed.**  A surgery semisimple theory, that of the Euler characteristic,
gives different vectors to `D³ × S¹` and to the whole of `S² × D²`. -/
theorem exists_isSurgerySemisimple_and_ne :
    ∃ (Z : TQFT 3 (ModuleCat.{0} ℂ)) (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle)
      (Q : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y)
      (κ : Q.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      Z.IsSurgerySemisimple ∧ IsThickenedCircle W e ι ∧
        IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) Q κ ∧
        Set.range κ = Set.univ ×ˢ Metric.closedBall 0 1 ∧
        (∀ y, κ (Q.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
        (ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : ℂ) ≠
          (ε Z.toFunctor ≫ Z.map (Hom.mk Q : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : ℂ) := by
  obtain ⟨W, ι, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_thickenedCircle
  obtain ⟨Q, κ, hQ, hQr, hQo⟩ := HandleCalculus.exists_sphereDisc
  refine ⟨eulerTQFT 3 1 0, SphereCircle.manifold, SphereCircle.prod, W, ι, Q, κ,
    isSurgerySemisimple_eulerTQFT 1 0, ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩, hQ, hQr, hQo, fun e => ?_⟩
  replace e : eulerWeight 1 0 W * (1 : ℂ) = eulerWeight 1 0 Q * (1 : ℂ) := e
  rw [mul_one, mul_one] at e
  exact HandleCalculus.eulerWeight_ne_of_range_eq 0 h₂.continuous h₁ h₅
    hQ.2.1.continuous hQ.1 hQr e

end SurgerySemisimpleSanity

end BordismB

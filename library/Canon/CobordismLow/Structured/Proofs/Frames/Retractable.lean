import Canon.CobordismLow.Structured.Proofs.Frames.MapPointFamily
import Canon.CobordismLow.Structured.Proofs.Frames.OrbitSection
import Canon.CobordismLow.Structured.Proofs.Frames.Point
import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Spaces of points that retract equivariantly onto one orbit

For a space of points that retracts onto the orbit of one point by an equivariant homotopy, the
map from the orbits of framed bordisms and points to the bordisms with fields of classes is a weak
equivalence at every index, as it is for the orthogonal group.

## Main results

* `CobordismLow.isWeakEquivalence_frameFieldMap_of_retraction`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow

variable {n : ℕ}

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- The orbit of a point, as an equivariant map out of the orthogonal group. -/
def orbitOfPoint (p₀ : P) : C(Matrix.orthogonalGroup (Fin n) ℝ, P) :=
  ⟨fun g ↦ g • p₀, continuous_id.smul continuous_const⟩

/-- The orbit map is equivariant. -/
theorem orbitOfPoint_smul (p₀ : P) (g x : Matrix.orthogonalGroup (Fin n) ℝ) :
    orbitOfPoint p₀ (g • x) = g • orbitOfPoint p₀ x :=
  mul_smul g x p₀

/-- On the framed bordisms at the unit the orbit map is pairing with the point. -/
theorem atUnit_pointOrbitsMap (p₀ : P) (d : Local.Index n) :
    atUnit d ≫ (pointOrbitsMap (orbitOfPoint p₀) (orbitOfPoint_smul p₀)).app d =
      (orbitAtPoint (n := n) p₀).app d := by
  ext L x
  exact congrArg (fun u ↦ Quot.mk _ (x, u)) (ContinuousMap.ext fun s ↦ one_smul _ p₀)

variable {p₀ : P} (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))
    (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p) (h₁ : φ p₀ = 1)
  (L : C(unitInterval × P, P)) (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) p, L (t, g • p) = g
      • L (t, p))
  (hL₀ : ∀ p, L (0, p) = p) (hL₁ : ∀ p, L (1, p) = φ p • p₀)

include hφ h₁ hL hL₀ hL₁ in
/-- The orbit map is a weak equivalence on bordisms with fields of classes. -/
theorem isWeakEquivalence_fieldBordMap_orbitOfPoint (d : Local.Index n) :
    IsWeakEquivalence ((Opens.fieldBordMap (mapPoint (orbitOfPoint p₀) (orbitOfPoint_smul p₀))
      (isAdmissible_mapPoint _ _)).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _
    ((Opens.fieldBordMap (mapPoint φ hφ) (isAdmissible_mapPoint φ hφ)).app d) ?_ ?_
  · have key : ∀ v : (structureClassType n (Matrix.orthogonalGroup (Fin n) ℝ)).Value,
        mapPoint φ hφ (mapPoint (orbitOfPoint p₀) (orbitOfPoint_smul p₀) v) = v := fun v ↦
      Quotient.inductionOn v fun z ↦ congrArg (fun u ↦ Quotient.mk _ (u, z.2))
        ((hφ z.1 p₀).trans (by rw [h₁, mul_one]) : φ (z.1 • p₀) = z.1)
    refine congrArg HomotopyClass.mk ?_
    ext K σ
    exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ key _
  · let v := mapPointFamily (T := unitInterval) L hL
    have hv : ∀ t W x, (structureClassType n P).IsAdmissible W x →
        (structureClassType n P).IsAdmissible W (Opens.atTime v t x) := fun t W x h ↦
      isAdmissible_mapPoint (familyAt L t) (hL t) W x h
    have key₀ : ∀ w : (structureClassType n P).Value, Opens.atTime v 0 w = w := fun w ↦
      Quotient.inductionOn w fun z ↦ congrArg (fun u ↦ Quotient.mk _ (u, z.2)) (hL₀ z.1)
    have key₁ : ∀ w : (structureClassType n P).Value,
        mapPoint (orbitOfPoint p₀) (orbitOfPoint_smul p₀) (mapPoint φ hφ w) =
          Opens.atTime v 1 w := fun w ↦
      Quotient.inductionOn w fun z ↦ congrArg (fun u ↦ Quotient.mk _ (u, z.2)) (hL₁ z.1).symm
    refine Eq.trans ?_ ((Opens.homotopyClass_fieldBordMap_eq v hv d).symm.trans ?_)
    · refine congrArg HomotopyClass.mk ?_
      ext K σ
      exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ key₁ _
    · refine congrArg HomotopyClass.mk ?_
      ext K σ
      exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ key₀ _

include hφ h₁ hL hL₀ hL₁ in
/-- **Over a space that retracts equivariantly onto one orbit**, the orbits of framed bordisms and
points map to the bordisms with fields of classes by weak equivalences. -/
theorem isWeakEquivalence_frameFieldMap_of_retraction (d : Local.Index n) :
    IsWeakEquivalence ((frameFieldMap (n := n) P).app d) := by
  have := isIso_atUnit (n := n) d
  have hu : IsWeakEquivalence
      ((pointOrbitsMap (n := n) (orbitOfPoint p₀) (orbitOfPoint_smul p₀)).app d) := by
    refine (isWeakEquivalence_of_isIso (atUnit d)).of_comp_left ?_
    rw [atUnit_pointOrbitsMap]
    exact isWeakEquivalence_orbitAtPoint_app φ hφ L hL h₁ hL₀ hL₁ d
  refine hu.of_comp_left ?_
  rw [← NatTrans.comp_app, pointOrbitsMap_frameFieldMap, NatTrans.comp_app]
  exact (isWeakEquivalence_frameFieldMap_orthogonal d).comp
    (isWeakEquivalence_fieldBordMap_orbitOfPoint φ hφ h₁ L hL hL₀ hL₁ d)

end CobordismLow

import Canon.CobordismLow.Structured.Proofs.Frames.Retractable
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassOrbits
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPoint
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassRestrict
import Canon.CobordismSingularities.Structured.Proofs.Descent.PointCase

/-!
# Class configurations over frames retracting onto one orbit

Let the frames over a subset `T` of the base retract equivariantly onto the orbit of a point.
Pairing configurations with that point is a weak equivalence onto the class configurations over
`T`: configurations are the class configurations over the group, the orbit map is an equivariant
homotopy equivalence and the frames over `T` give the class configurations over `T`.

## Main results

* `CobordismSingularities.Collar.isWeakEquivalence_restrictMap_of_retraction`.
* `CobordismSingularities.Collar.mapsInto_classOrbitMap`, `mapsInto_classLowerOrbitMap`.
* `CobordismSingularities.Collar.isLocal_overPoint_classOrbitMap`,
  `isLocal_overPoint_classLowerOrbitMap`: the two point cases.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow CobordismSingularities.Descent
open CobordismLow.Opens (fieldBord fieldBordMap atTime mapValue value)
open CobordismSingularities.Excision
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

/-- **Maps of values with a retraction.** A map of values with a left inverse which is, up to a
deformation inside a subdiagram, also a right inverse is a weak equivalence on subdiagrams. -/
theorem isWeakEquivalence_restrictMap_of_retraction {n : ℕ} {D E : FieldType n}
    {S : Local.Sub (fieldBord D)} {T : Local.Sub (fieldBord E)} {v : C(D.Value, E.Value)}
    {hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x)}
    (hS : Local.Sub.MapsInto (fieldBordMap v hv) S T) {w : C(E.Value, D.Value)}
    {hw : ∀ W x, E.IsAdmissible W x → D.IsAdmissible W (w x)}
    (hT : Local.Sub.MapsInto (fieldBordMap w hw) T S) {H : C(I × E.Value, E.Value)}
    {hH : ∀ t W x, E.IsAdmissible W x → E.IsAdmissible W (atTime H t x)}
    (hdef : DeformsInto H hH T T) (hleft : ∀ x, w (v x) = x) (h₀ : ∀ x, atTime H 0 x = x)
    (h₁ : ∀ x, atTime H 1 x = v (w x)) (i : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.restrictMap (fieldBordMap v hv) S T hS).app i) := by
  refine isWeakEquivalence_of_homotopyInverse _
    ((Local.Sub.restrictMap (fieldBordMap w hw) T S hT).app i) (congrArg HomotopyClass.mk ?_) ?_
  · ext l z
    exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ => hleft _)
  · refine Eq.trans (congrArg HomotopyClass.mk ?_)
      ((homotopyClass_restrictMap_eq hdef i).symm.trans (congrArg HomotopyClass.mk ?_))
    · ext l z
      exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ => (h₁ _).symm)
    · ext l z
      exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ => h₀ _)

variable {n k : ℕ} {X : SingularityShape n (k + 1)} (hX : IsRotationStable X)
  {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] {π : C(P, B)}
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)

/-- The map out of the orbits keeps the subsets of the base. -/
theorem mapsInto_classOrbitMap (S : Set B) :
    letI := configModObj hX
    haveI := configIsModHom hX
    Local.Sub.MapsInto (classOrbitMap hX P) (orbitsOver (configSub X).toDiagram π (extSub S))
      (valuesIn (classPointBase π hπ) (classConfigSub X P) S) := by
  let _ := configModObj hX
  have := configIsModHom hX
  rintro i l _ ⟨x, u, rfl, hu⟩
  exact fun p => hu _

/-- The map out of the orbits without wall keeps the subsets of the base. -/
theorem mapsInto_classLowerOrbitMap (S : Set B) :
    letI := lowerModObj hX
    haveI := lowerIsModHom hX
    Local.Sub.MapsInto (classLowerOrbitMap hX P)
      (orbitsOver (lowerSub X).toDiagram π (extSub S))
      (valuesIn (classPointBase π hπ) (classLowerSub X P) S) := by
  let _ := lowerModObj hX
  have := lowerIsModHom hX
  rintro i l _ ⟨x, u, rfl, hu⟩
  exact fun p => hu _

variable {T : Set B} {p₀ : overSet π hπ T}
  {ψ : C(overSet π hπ T, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)}
  {L : C(I × overSet π hπ T, overSet π hπ T)}
  (hψ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) p, ψ (g • p) = g * ψ p)
  (h₁ : ψ p₀ = 1)
  (hL : ∀ t (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) p, L (t, g • p) = g • L (t, p))
  (hL₀ : ∀ p, L (0, p) = p) (hL₁ : ∀ p, L (1, p) = ψ p • p₀)

include hψ h₁ in
/-- The retraction is a left inverse of the orbit map, on classes. -/
theorem mapClass_orbitOfPoint_left_inv
    (x : (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value) :
    mapClass ψ hψ (mapClass (orbitOfPoint p₀) (orbitOfPoint_smul p₀) x) = x := by
  obtain ⟨v, g, rfl⟩ := exists_classMk_eq x
  exact congrArg (classMk v) ((hψ g p₀).trans (by rw [h₁, mul_one]))

/-- Pairing the value of a class over the group with the point is moving the class to the orbit of
the point. -/
theorem classMk_classValueMap_point
    (x : (classType X (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).Value) :
    classMk (classValueMap X x) p₀.1 = mapClass (inclPoint _) (inclPoint_smul (overSet π hπ T))
      (mapClass (orbitOfPoint p₀) (orbitOfPoint_smul p₀) x) := by
  obtain ⟨v, g, rfl⟩ := exists_classMk_eq x
  rw [classValueMap_classMk]
  refine (classMk_pointRotate g _ _).symm.trans ?_
  rw [pointRotate_pointRotate_inv]
  rfl

include hX hψ h₁ hL hL₀ hL₁ in
/-- **The point case.** Pairing with the point is local onto the class configurations over `T`. -/
theorem isLocal_overPoint_classOrbitMap :
    letI := configModObj hX
    haveI := configIsModHom hX
    Local.IsLocal (overPoint (mapsInto_classOrbitMap (P := P) hX hπ) (p₀ := p₀.1) p₀.2) := by
  let _ := configModObj hX
  have := configIsModHom hX
  have := isIso_classPointMap hX
  have := isIso_classIncl X hπ T
  let c := orbitOfPoint (n := n - (k + 1)) p₀
  let m := Local.Sub.restrictMap
    (fieldBordMap (mapClass (X := X) c (orbitOfPoint_smul p₀)) (isAdmissible_mapClass _ _))
    (classConfigSub X _) (classConfigSub X _) (mapsInto_classConfigSub c (orbitOfPoint_smul p₀))
  have hm : Local.IsLocal m := Local.isLocal_of_levelwise fun i =>
    isWeakEquivalence_restrictMap_of_retraction _ (mapsInto_classConfigSub ψ hψ)
      (deformsInto_classConfigSub L hL) (mapClass_orbitOfPoint_left_inv hπ hψ h₁)
      (fun x => by
        obtain ⟨v, u, rfl⟩ := exists_classMk_eq x
        exact congrArg (classMk v) (hL₀ u))
      (fun x => by
        obtain ⟨v, u, rfl⟩ := exists_classMk_eq x
        exact congrArg (classMk v) (hL₁ u)) i
  have e : classPointMap X ≫ overPoint (mapsInto_classOrbitMap (P := P) hX hπ) (p₀ := p₀.1) p₀.2 =
      m ≫ classIncl X hπ T := by
    ext i l z
    exact Subtype.ext (Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ =>
      classMk_classValueMap_point hπ _))
  refine (Local.isLocal_of_isIso (classPointMap X)).of_comp_left ?_
  rw [e]
  exact hm.comp (Local.isLocal_of_isIso _)

include hX hψ h₁ hL hL₀ hL₁ in
/-- **The point case without wall.** Pairing with the point is local onto the class configurations
without wall over `T`. -/
theorem isLocal_overPoint_classLowerOrbitMap :
    letI := lowerModObj hX
    haveI := lowerIsModHom hX
    Local.IsLocal (overPoint (mapsInto_classLowerOrbitMap (P := P) hX hπ) (p₀ := p₀.1) p₀.2) := by
  let _ := lowerModObj hX
  have := lowerIsModHom hX
  have := isIso_classLowerPointMap hX
  have := isIso_classLowerIncl X hπ T
  let c := orbitOfPoint (n := n - (k + 1)) p₀
  let m := Local.Sub.restrictMap
    (fieldBordMap (mapClass (X := X) c (orbitOfPoint_smul p₀)) (isAdmissible_mapClass _ _))
    (classLowerSub X _) (classLowerSub X _) (mapsInto_classLowerSub c (orbitOfPoint_smul p₀))
  have hm : Local.IsLocal m := Local.isLocal_of_levelwise fun i =>
    isWeakEquivalence_restrictMap_of_retraction _ (mapsInto_classLowerSub ψ hψ)
      (deformsInto_classLowerSub L hL) (mapClass_orbitOfPoint_left_inv hπ hψ h₁)
      (fun x => by
        obtain ⟨v, u, rfl⟩ := exists_classMk_eq x
        exact congrArg (classMk v) (hL₀ u))
      (fun x => by
        obtain ⟨v, u, rfl⟩ := exists_classMk_eq x
        exact congrArg (classMk v) (hL₁ u)) i
  have e : classLowerPointMap X ≫
      overPoint (mapsInto_classLowerOrbitMap (P := P) hX hπ) (p₀ := p₀.1) p₀.2 =
        m ≫ classLowerIncl X hπ T := by
    ext i l z
    exact Subtype.ext (Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ =>
      classMk_classValueMap_point hπ _))
  refine (Local.isLocal_of_isIso (classLowerPointMap X)).of_comp_left ?_
  rw [e]
  exact hm.comp (Local.isLocal_of_isIso _)

end CobordismSingularities.Collar

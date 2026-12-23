import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.Unique
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.UnitsDiagram
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# Uniqueness of the diagram of groups of units

A map into a commutative monoid of spaces is the inclusion of the units exactly when composition
with it is a bijection onto the invertible maps. The diagram of groups of units of a diagram of
commutative monoids in spaces is unique up to equivalence.

## Main results

* `ComplementaryLemmas.SpecialFunctor.isUnits_iff_bijOn`: the units in terms of invertible maps.
* `ComplementaryLemmas.SpecialFunctor.nonempty_iso_unitsDiagram`: uniqueness of the groups of units.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

/-- The inclusion of the units is the map that composition with takes the maps into the units
bijectively to the invertible maps. -/
theorem isUnits_iff_bijOn {S : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}}
    {U : hoFunctor.obj kanComplexNerve.{w}} {j : U ⟶ S.obj (fin 1)}
    (hS : ∀ X, IsSpecial (points S X)) :
    IsUnits S j ↔ ∀ X : hoFunctor.obj kanComplexNerve.{w},
      Set.BijOn (fun g : X ⟶ U => g ≫ j) Set.univ
        {f | ∃ (z : X ⟶ S.obj (fin 2)) (e : X ⟶ S.obj (fin 0)),
          z ≫ S.map (FinBasedSet.rho 2 0) = f ∧
            z ≫ S.map (FinBasedSet.fold 2) = e ≫ S.map (FinBasedSet.fold 0)} := by
  refine ⟨fun h X => h.bijOn (hS X), fun h => ⟨⟨fun {X} g g' e =>
    (h X).injOn (Set.mem_univ g) (Set.mem_univ g') e⟩, fun {X} f => ?_⟩⟩
  rw [isInvertible_points_iff (hS X)]
  refine ⟨fun ⟨g, hg⟩ => hg ▸ (h X).mapsTo (Set.mem_univ g), fun hf => ?_⟩
  obtain ⟨g, -, hg⟩ := (h X).surjOn hf
  exact ⟨g, hg⟩

/-- **The diagram of groups of units of a diagram of commutative monoids in spaces is unique.** -/
theorem nonempty_iso_unitsDiagram {T : SSet.{w + 1}}
    {M : T ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}}
    (hM : ∀ t, IsSegalCommMonoid (homOfVertex (M.app _ t)))
    {U U' : ((ihom T).obj (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1})) _⦋0⦌}
    {j : SSet.Edge (((ihom T).map (commGroupObjects kanComplexNerve.{w}).ι).app _ U)
      (diagramVertex M)}
    {j' : SSet.Edge (((ihom T).map (commGroupObjects kanComplexNerve.{w}).ι).app _ U')
      (diagramVertex M)}
    (hj : ∀ t, IsUnits (segalDiagram (homOfVertex ((evalAt _ t).app _ (diagramVertex M))))
      (valueHom (j.map (evalAt _ t)) (fin 1)))
    (hj' : ∀ t, IsUnits (segalDiagram (homOfVertex ((evalAt _ t).app _ (diagramVertex M))))
      (valueHom (j'.map (evalAt _ t)) (fin 1))) : Nonempty (hoObj U ≅ hoObj U') := by
  let M' : T ⟶ (commMonoidObjects kanComplexNerve.{w} : SSet.{w + 1}) :=
    Subcomplex.lift M (by
      rintro n _ ⟨x, rfl⟩ f
      rw [← NatTrans.naturality_apply]
      exact hM _)
  have key {U : ((ihom T).obj (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1})) _⦋0⦌}
      {j : SSet.Edge (((ihom T).map (commGroupObjects kanComplexNerve.{w}).ι).app _ U)
        (diagramVertex M)}
      (hj : ∀ t, IsUnits (segalDiagram (homOfVertex ((evalAt _ t).app _ (diagramVertex M))))
        (valueHom (j.map (evalAt _ t)) (fin 1))) :
      ∃ (h : T ⊗ Δ[1] ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w})
        (h₀ : ι₀ ≫ h = homOfVertex U ≫ (commGroupObjects _).ι)
        (h₁ : ι₁ ≫ h = M' ≫ (commMonoidObjects _).ι), ∀ t : T _⦋0⦌,
          IsUnits (segalDiagram (homOfVertex (M'.app _ t).1))
            (valueHom (MapEdge.component h h₀ h₁ t) (fin 1)) := by
    obtain ⟨h, h₀, h₁, hh⟩ := FurtherNotions.YonedaRigid.exists_homotopyEdge_eq
      (f := homOfVertex U ≫ (commGroupObjects _).ι) (g := M)
      (j.ofEq (by rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq]) rfl)
    exact ⟨h, h₀, h₁, fun t => isUnits_of_edge_eq (e := j.map (evalAt _ t))
      ((congrArg (fun e : SSet.Edge _ _ => (evalAt _ t).app _ e.edge) hh.symm).trans
        (FurtherNotions.YonedaRigid.evalAt_app_homotopyEdge h h₀ h₁ t)) (hj t)⟩
  obtain ⟨h, h₀, h₁, hh⟩ := key hj
  obtain ⟨h', h₀', h₁', hh'⟩ := key hj'
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have : Quasicategory (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  obtain ⟨i⟩ := areNaturallyEquivalent_iff_vertexIso.1
    (areNaturallyEquivalent_unitsFunctor h₀ h₁ hh h₀' h₁' hh')
  have e (x : ((ihom T).obj (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1})) _⦋0⦌) :
      homVertexEquiv _ _ (homOfVertex x) = x := (homVertexEquiv _ _).apply_symm_apply x
  rw [e, e] at i
  exact ⟨i⟩

end ComplementaryLemmas.SpecialFunctor

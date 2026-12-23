import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor
import Canon.Lemmas.FurtherNotions.YonedaRigid.ValueUniversal

/-!
# The group of units of a diagram of commutative monoids in spaces

A map into a commutative monoid `S` of spaces is invertible when it is the first component of a map
into `S⟨2⟩` whose product factors through the unit `S⟨0⟩ ⟶ S⟨1⟩`.  A diagram of commutative monoids
in spaces has a diagram of groups of units, with a map to it that at each vertex is a bijection from
the maps into the group to the invertible maps into the monoid.

## Main results

* `ComplementaryLemmas.SpecialFunctor.IsUnits.bijOn`: the maps into the units.
* `ComplementaryLemmas.SpecialFunctor.exists_unitsDiagram`: the diagram of groups of units.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

/-- The map `⟨n⟩ → ⟨1⟩` to the base point factors through `⟨0⟩`. -/
theorem char_empty_eq {n : ℕ} :
    char (∅ : Finset (Fin n)) = ofPartial (fun _ => none) ≫ FinBasedSet.fold 0 :=
  hom_ext fun i => (if_neg (t := some 0) (Finset.notMem_empty i)).trans
    (partialMap_comp (ofPartial fun _ => none) (FinBasedSet.fold 0) i).symm

/-- A map into a commutative monoid is invertible if it is the first component of a map whose
product is the unit. -/
theorem isInvertible_points_iff {S : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}}
    {X : hoFunctor.obj kanComplexNerve.{w}} (hS : IsSpecial (points S X)) (f : X ⟶ S.obj (fin 1)) :
    IsInvertible (points S X) f ↔ ∃ (z : X ⟶ S.obj (fin 2)) (e : X ⟶ S.obj (fin 0)),
      z ≫ S.map (FinBasedSet.rho 2 0) = f ∧
        z ≫ S.map (FinBasedSet.fold 2) = e ≫ S.map (FinBasedSet.fold 0) := by
  have h (z : X ⟶ S.obj (fin 2)) (e : X ⟶ S.obj (fin 0)) :
      z ≫ S.map (char ∅) = e ≫ S.map (FinBasedSet.fold 0) := by
    rw [char_empty_eq, S.map_comp, ← Category.assoc]
    exact congrArg (· ≫ S.map (FinBasedSet.fold 0)) ((hS 0).1 (funext fun i => i.elim0))
  exact ⟨fun ⟨z, h₁, h₂⟩ => ⟨z, z ≫ S.map (ofPartial fun _ => none), h₁, h₂.trans (h z _)⟩,
    fun ⟨z, e, h₁, h₂⟩ => ⟨z, h₁, h₂.trans (h z e).symm⟩⟩

/-- Composition with the inclusion of the units is a bijection onto the invertible maps. -/
theorem IsUnits.bijOn {S : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}}
    {U X : hoFunctor.obj kanComplexNerve.{w}} {j : U ⟶ S.obj (fin 1)} (hj : IsUnits S j)
    (hS : IsSpecial (points S X)) :
    Set.BijOn (fun g : X ⟶ U => g ≫ j) Set.univ
      {f | ∃ (z : X ⟶ S.obj (fin 2)) (e : X ⟶ S.obj (fin 0)),
        z ≫ S.map (FinBasedSet.rho 2 0) = f ∧
          z ≫ S.map (FinBasedSet.fold 2) = e ≫ S.map (FinBasedSet.fold 0)} := by
  have := hj.1
  refine ⟨fun g _ => (isInvertible_points_iff hS _).1 ((hj.2 _).1 ⟨g, rfl⟩),
    fun g _ g' _ h => (cancel_mono j).1 h, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := (hj.2 f).2 ((isInvertible_points_iff hS f).2 hf)
  exact ⟨g, Set.mem_univ g, hg⟩

/-- **The groups of units of a diagram of commutative monoids in spaces**, with the inclusion of the
units; the second condition says that the values are commutative monoids. -/
theorem exists_unitsDiagram {T : SSet.{w + 1}}
    {M : T ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}}
    (hM : ∀ t, IsSegalCommMonoid (homOfVertex (M.app _ t))) :
    ∃ (U : ((ihom T).obj (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1})) _⦋0⦌)
      (j : SSet.Edge (((ihom T).map (commGroupObjects kanComplexNerve.{w}).ι).app _ U)
        (diagramVertex M)), ∀ t,
      IsUnits (segalDiagram (homOfVertex ((evalAt _ t).app _ (diagramVertex M))))
        (valueHom (j.map (evalAt _ t)) (fin 1)) ∧
      ∀ X, IsSpecial (points (segalDiagram
        (homOfVertex ((evalAt _ t).app _ (diagramVertex M)))) X) := by
  let M' : T ⟶ (commMonoidObjects kanComplexNerve.{w} : SSet.{w + 1}) :=
    Subcomplex.lift M (by
      rintro n _ ⟨x, rfl⟩ f
      rw [← NatTrans.naturality_apply]
      exact hM _)
  obtain ⟨U, j, h₀, h₁, h⟩ := exists_unitsFunctor M'
  refine ⟨diagramVertex U, (FurtherNotions.YonedaRigid.homotopyEdge j h₀ h₁).ofEq
    (ihom_map_app_diagramVertex _ _).symm rfl, fun t => ⟨IsUnits.congr (congrArg
      (fun v => segalDiagram (homOfVertex v)) (evalAt_app_diagramVertex M t).symm) ?_ (h t), ?_⟩⟩
  · exact Truncated.HomotopyCategory.congr_arrowMk_homMk _ _ (congrArg ((evalAt _ _).app _)
      (FurtherNotions.YonedaRigid.evalAt_app_homotopyEdge j h₀ h₁ t).symm)
  · rw [evalAt_app_diagramVertex]
    exact (isSegalCommMonoid_iff _).1 (hM t)

end ComplementaryLemmas.SpecialFunctor

end

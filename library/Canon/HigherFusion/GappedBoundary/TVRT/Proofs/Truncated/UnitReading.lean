/-
The unit of the adjunction of two arcs, read in the double loops at the value at the point.
-/
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.Insertion
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.WhiskerEnd

/-!
# The unit of the arcs in the double loops

The double loops at the value of a theory at the point are the endomorphisms of an arc `a`, and
inserting these endomorphisms at the unit `η` of an adjunction `c ⊣ a` identifies them with the
2-morphisms from the identity to the composite of the arcs.  The identity of `a` is the unit object
and goes to `η`.

## Main statements

* `FurtherProofs.TVRT.exists_unit_reading`: the double loops are read on those 2-morphisms so that
  `η` goes to the unit object.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat HigherFusion FurtherTheory
  HigherFusion.PairingSpan BraidedDualizability.Reading

noncomputable section

namespace FurtherProofs.TVRT

universe v w

section Insertion

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 2)} {s : CompSpan A B D} {a : A.Obj}
  {b : B.Obj} {d : D.Obj}

/-- The composite of two identities is an identity. -/
theorem homMk_comp_idHom (τ : s.Point a b d) :
    hoCat.homMk ((s.comp τ τ).obj (hoCat.mk (A.idHom a), hoCat.mk (B.idHom b))).as =
      𝟙 (hoCat.mk d) := by
  obtain ⟨u, hu, hu', e⟩ := exists_witness_arrowComp s.isPairSpan τ τ (hoCat.mk (A.idHom a))
    (hoCat.mk (B.idHom b))
  rw [← e]
  clear e
  obtain ⟨t, rfl, rfl, rfl⟩ := τ
  rw [homSpaceMapOfEq_rfl, ← hoCat.map_map_homMk] at hu hu' ⊢
  have := s.isPairSpan.isEquivalence
  let F := Functor.prod' (hoCat.map s.first) (hoCat.map s.second)
  have hF : F.map (hoCat.homMk u) = 𝟙 (F.obj (hoCat.mk t)) :=
    Prod.ext (hu.trans (hoCat.homMk_idHom _)) (hu'.trans (hoCat.homMk_idHom _))
  have h : hoCat.homMk u = 𝟙 (hoCat.mk t) :=
    F.map_injective (hF.trans (CategoryTheory.Functor.map_id _ _).symm)
  rw [h]
  exact (hoCat.map s.third).map_id _

/-- The identity inserted at an arrow is that arrow. -/
theorem nonempty_insertion_idHom {X : NUpleSimplicialSpace.{v} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {u p : X.Obj} {c : (X.homSpace u p).Obj}
    {a : (X.homSpace p u).Obj} {w : (X.homSpace u u).Obj} (τ : (arrowSpan hX u p u).Point c a w)
    (η : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)) :
    Nonempty ((insertion hX τ η).obj (hoCat.mk ((X.homSpace p u).idHom a)) ≅ η) := by
  have hU := isCompleteNFoldSegal_homSpace hX u u
  exact BraidedDualizability.Reading.nonempty_iso_of_homMk_eq hU
    ((homMk_compFunctor_obj hU _ _).trans ((congrArg (hoCat.homMk η.as ≫ ·)
      (homMk_comp_idHom τ)).trans (Category.comp_id _)))

end Insertion

/-- The identity of an object is read as the unit of the category of its endomorphisms. -/
theorem nonempty_realize_idHom {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} {y : Y.Obj}
    {B : Type*} [Category* B] [MonoidalCategory B] (d : EndComparisons Y y B) :
    Nonempty (d.realize.obj (hoCat.mk (Y.idHom y)) ≅ 𝟙_ B) :=
  ⟨(d.unitIso.app (hoCat.mk (idChain Y y ⦋0⦌)) ≪≫ d.realize.mapIso (eqToIso
    (congrArg hoCat.mk (objMap_chainEdge_idChain y (SimplexCategory.σ (0 : Fin 1)))))).symm⟩

/-- Two equivalences out of a category give one between their targets. -/
private theorem exists_equivalence_of_span {A D B : Type*} [Category* A] [Category* D] [Category* B]
    (I : A ⥤ D) [I.IsEquivalence] (R : A ⥤ B) [R.IsEquivalence] {x : A} {y : D}
    (i : I.obj x ≅ y) {b : B} (j : R.obj x ≅ b) :
    ∃ G : D ⥤ B, G.IsEquivalence ∧ Nonempty (G.obj y ≅ b) :=
  ⟨I.inv ⋙ R, inferInstance,
    ⟨R.mapIso (I.inv.mapIso i.symm ≪≫ I.asEquivalence.unitIso.symm.app x) ≪≫ j⟩⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The double loops at the object `secondPart T` are read on the 2-morphisms from the identity of
the unit to the composite `w` of the arcs `c` and `a`, the unit `η` of their adjunction being read
as the unit object. -/
theorem exists_unit_reading {T : (A.obj (2 : ℕ)).Obj} {O : (A.obj (0 : ℕ)).Obj}
    {c : ((A.obj (1 : ℕ)).homSpace (unitObj O) (foldObj T)).Obj}
    {a : ((A.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj}
    {w : ((A.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).Obj}
    (τ : (arrowSpan (n := 0) (hA.2 (1 : ℕ)) (unitObj O) (foldObj T) (unitObj O)).Point c a w)
    (η : hoCat (((A.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).homSpace
      ((A.obj (1 : ℕ)).idHom (unitObj O)) w))
    (ha : CobordismLow.DimensionOne.IsUniversalArrow (LevelTheory.baseTheory A)
      (LevelTheory.baseHom T O a))
    (hT : CobordismLow.IsDualizable (LevelTheory.isSymmetricMonoidalComplete_baseTheory A hA).1
      ((hoCat.map ((LevelTheory.baseTheory A).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (LevelTheory.baseObj (A.obj (2 : ℕ)) T))).as)
    (l : GridComparisons (A.obj (1 : ℕ)) (secondPart T) B)
    (hI : (insertion (n := 0) (hA.2 (1 : ℕ)) τ η).IsEquivalence) :
    ∃ G : hoCat (((A.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).homSpace
        ((A.obj (1 : ℕ)).idHom (unitObj O)) w) ⥤ B,
      G.IsEquivalence ∧ Nonempty (G.obj η ≅ 𝟙_ B) := by
  refine (exists_endComparisons_whisker hA a ha hT l.toEndComparisons).elim fun _ q =>
    q.elim fun _ q => q.elim fun _ q => q.elim fun d _ => ?_
  have := d.isEquivalence
  refine (nonempty_insertion_idHom (n := 0) (hA.2 (1 : ℕ)) τ η).elim fun i => ?_
  exact exists_equivalence_of_span _ d.realize i (nonempty_realize_idHom d).some

end FurtherProofs.TVRT

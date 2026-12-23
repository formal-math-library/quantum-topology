import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.LanglandsStatement.Hecke.PointTwist
import Canon.Lemmas.LanglandsStatement.Hecke.RanVersion.Tuples

/-!
# Tests of the projections of the Hecke stack

The Hecke stack of tuples is a base change of the Ran version of the Hecke stack, and the maps to
bundles are those of the Ran version.  On a smooth projective curve a modification at a point can
change the bundle.  The base changes along maps to `X^ι` keep both bundles.
-/

namespace LanglandsStatement.HeckeProjectionsSanity

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

section General

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]
  (ι : Type u) [Fintype ι] (R : CommAlgCat.{u} k) (x : ι → ((algSpec k).obj (op R) ⟶ X))
  (P Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R)))
  (α : P.pullback (graphsComplementι x) ≅ Q.pullback (graphsComplementι x))

/-- `h` takes the first bundle of a modification. -/
theorem heckeSource_obj : (heckeSource X G ι).obj ⟨R, x, P, Q, α⟩ = ⟨R, P⟩ :=
  rfl

/-- The modified bundle of a modification is the second one. -/
theorem heckeModified_obj : (heckeModified X G ι).obj ⟨R, x, P, Q, α⟩ = ⟨R, Q⟩ :=
  rfl

/-- `h'` takes the second bundle and the tuple. -/
theorem heckeTarget_obj :
    ((heckeTarget X G ι).obj ⟨R, x, P, Q, α⟩).fst = ⟨R, Q⟩ ∧
      ((heckeTarget X G ι).obj ⟨R, x, P, Q, α⟩).snd = ⟨R, x⟩ :=
  ⟨rfl, rfl⟩

/-- **The Ran version.**  Its points are a non-empty finite set of points of `X`, two bundles and an
isomorphism of these off the set, and it has two forgetful maps to bundles.  The base change along
`X^ι → Ran(X)` is the Hecke stack of `ι`-tuples with `h` and the modified bundle. -/
theorem exists_ran_baseChange [Nonempty ι] :
    ∃ F : (heckeStack X G ι).toBasedCategory ⥤ᵇ (ClassicalPrestack.fiberProduct
        (ranHeckePoints X G) (pointsToRan X ι)).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp (ClassicalPrestack.fiberProductSnd _ _) = heckePoints X G ι ∧
          (F.comp (ClassicalPrestack.fiberProductFst _ _)).comp (ranHeckeFirst X G) =
              heckeSource X G ι ∧
            (F.comp (ClassicalPrestack.fiberProductFst _ _)).comp (ranHeckeSecond X G) =
              heckeModified X G ι :=
  ⟨heckeToRanTuples X G ι, isEquivalence_heckeToRanTuples X G ι, rfl, rfl, rfl⟩

/-- Over a reduced algebra the forgetful maps of the Ran version have no other values than those on
tuples. -/
theorem exists_tuple_of_ran (A : (ranHeckeStack X G).obj) [IsReduced A.algebra] :
    ∃ (κ : Type u) (_ : Fintype κ) (C : (heckeStack X G κ).obj),
      (heckeSource X G κ).obj C = (ranHeckeFirst X G).obj A ∧
        (heckeModified X G κ).obj C = (ranHeckeSecond X G).obj A := by
  obtain ⟨κ, _, _, C, rfl⟩ := exists_heckeToRan_eq A
  exact ⟨κ, _, C, rfl, rfl⟩

/-- Over a tuple every pair of bundles that agree off the graphs is reached by `h` and `h'`. -/
theorem exists_hecke_point (h : Nonempty (P.pullback (graphsComplementι x) ≅
    Q.pullback (graphsComplementι x))) :
    ∃ A, (heckeSource X G ι).obj A = ⟨R, P⟩ ∧ ((heckeTarget X G ι).obj A).fst = ⟨R, Q⟩ :=
  h.elim fun β => ⟨⟨R, x, P, Q, β⟩, rfl, rfl⟩

/-- **Modifications can be reversed.**  This exchanges `h` and the modified bundle and keeps the
tuple. -/
theorem exists_reverse (A : (heckeStack X G ι).obj) :
    ∃ C, (heckeSource X G ι).obj C = (heckeModified X G ι).obj A ∧
      (heckeModified X G ι).obj C = (heckeSource X G ι).obj A ∧
        (heckePoints X G ι).obj C = (heckePoints X G ι).obj A :=
  ⟨⟨A.algebra, A.points, A.target, A.source, A.modification.symm⟩, rfl, rfl, rfl⟩

variable {κ : Type u} [Fintype κ]

/-- **Modifications compose.**  One at the tuple `x` from `P` to `Q` and one at the tuple `y` from
`Q` to `Q'` give one at both tuples from `P` to `Q'`. -/
theorem exists_composite (y : κ → ((algSpec k).obj (op R) ⟶ X))
    (Q' : SchemeTorsor G (X ⊗ (algSpec k).obj (op R)))
    (β : Q.pullback (graphsComplementι y) ≅ Q'.pullback (graphsComplementι y)) :
    ∃ C, (heckeSource X G (ι ⊕ κ)).obj C = (heckeSource X G ι).obj ⟨R, x, P, Q, α⟩ ∧
      (heckeModified X G (ι ⊕ κ)).obj C = (heckeModified X G κ).obj ⟨R, y, Q, Q', β⟩ ∧
        (heckePoints X G (ι ⊕ κ)).obj C = ⟨R, Sum.elim x y⟩ :=
  have restrict {μ : Type u} [Fintype μ] (φ : μ → ι ⊕ κ)
      {P Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
      (γ : P.pullback (graphsComplementι (Sum.elim x y ∘ φ)) ≅
        Q.pullback (graphsComplementι (Sum.elim x y ∘ φ))) :=
    (SchemeTorsor.MapOver.idMap P (f := 𝟙 _) rfl).pullIso (.idMap Q rfl)
      (graphsComplementRelabel φ (Sum.elim x y))
      (by rw [graphsComplementRelabel_ι, Category.comp_id]) γ
  ⟨⟨R, Sum.elim x y, P, Q', restrict Sum.inl α ≪≫ restrict Sum.inr β⟩, rfl, rfl, rfl⟩

variable (φ : ι → κ) (hφ : Function.Surjective φ)

/-- The diagonal of the Hecke stacks commutes with the maps to bundles and lies over that of the
tuples. -/
theorem heckeDiagonal_comp :
    (heckeDiagonal X G φ hφ).comp (heckeSource X G ι) = heckeSource X G κ ∧
      (heckeDiagonal X G φ hφ).comp (heckeModified X G ι) = heckeModified X G κ ∧
        (heckeDiagonal X G φ hφ).comp (heckePoints X G ι) =
          (heckePoints X G κ).comp (pointsStackMap X φ) :=
  ⟨rfl, rfl, rfl⟩

omit [IsSeparated X.hom] in
/-- The diagonal of the tuples composes with the map of labels. -/
theorem pointsStackMap_obj {μ ν : Type u} (ψ : μ → ν) (S : CommAlgCat.{u} k)
    (y : ν → ((algSpec k).obj (op S) ⟶ X)) :
    (pointsStackMap X ψ).obj ⟨S, y⟩ = ⟨S, y ∘ ψ⟩ :=
  rfl

variable {T T' : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (a : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)

/-- A base-changed point keeps both bundles and the point of `T`. -/
theorem baseChange_obj (A : (heckeBaseChange X G ι g).obj) :
    ((heckeBaseChangeSource X G ι g).obj A).fst = (heckeSource X G ι).obj A.fst ∧
      ((heckeBaseChangeTarget X G ι g).obj A).fst = ((heckeTarget X G ι).obj A.fst).fst ∧
        ((heckeBaseChangeSource X G ι g).obj A).snd = A.snd ∧
          ((heckeBaseChangeTarget X G ι g).obj A).snd = A.snd :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In the base change the tuple of a modification is the image of the point of `T`. -/
theorem baseChange_points (A : (heckeBaseChange X G ι g).obj) :
    Nonempty (g.obj A.snd ≅ (heckePoints X G ι).obj A.fst) :=
  ⟨A.iso.symm⟩

/-- Every point of `T` with a modification at its tuple is a point of the base change. -/
theorem exists_baseChange_point (t : T.obj) (A : (heckeStack X G ι).obj)
    (h : (heckePoints X G ι).obj A = g.obj t) :
    ∃ C : (heckeBaseChange X G ι g).obj, C.fst = A ∧ C.snd = t :=
  ⟨⟨A, t, eqToIso h, IsHomLift.eqToHom_domain_lift_id h rfl⟩, rfl, rfl⟩

/-- The base change of `h'` commutes with a further base change. -/
theorem baseChangeMap_target (A : (heckeBaseChange X G ι (a.comp g)).obj) :
    ((heckeBaseChangeTarget X G ι g).obj ((heckeBaseChangeMap X G ι g a).obj A)).fst =
        ((heckeBaseChangeTarget X G ι (a.comp g)).obj A).fst ∧
      ((heckeBaseChangeTarget X G ι g).obj ((heckeBaseChangeMap X G ι g a).obj A)).snd =
        a.obj ((heckeBaseChangeTarget X G ι (a.comp g)).obj A).snd :=
  ⟨rfl, rfl⟩

end General

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A modification at a point can change the bundle.** On a smooth projective curve the trivial
torsor of the multiplicative group is joined at each point `x` to a torsor that is not trivial. -/
theorem exists_nontrivial_modification
    (x : (algSpec (CommRingCat.of k)).obj (op (.of _ k)) ⟶ X) :
    ∃ A : (heckeStack X (multiplicativeGroup k) PUnit.{u + 1}).obj,
      (heckePoints X _ _).obj A = ⟨.of _ k, fun _ => x⟩ ∧
        (heckeSource X _ _).obj A = ⟨.of _ k, .trivial _ _⟩ ∧
          IsEmpty ((heckeSource X _ _).obj A ≅ (heckeModified X _ _).obj A) :=
  have : IsIso ((algSpec (CommRingCat.of k)).obj (op (.of _ k))).hom :=
    inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  have ⟨P, hP, ⟨α⟩⟩ := exists_pointTwist fun _ => x
  ⟨⟨.of _ k, fun _ => x, .trivial _ _, P, α⟩, rfl, rfl, ⟨fun e => (hP _).false e.hom.torsor⟩⟩

/-- **The two maps differ.** On the projective line there is a modification between line bundles
that are not isomorphic. -/
theorem exists_not_isomorphic :
    ∃ (k : Type) (_ : Field k) (X : Over (Spec (CommRingCat.of k)))
      (_ : IsSmoothProjectiveCurve X.hom)
      (A : (heckeStack X (multiplicativeGroup k) PUnit.{1}).obj),
      IsEmpty ((heckeSource X _ _).obj A ≅ (heckeModified X _ _).obj A) ∧
        IsEmpty ((heckeSource X _ _).obj A ≅ ((heckeTarget X _ _).obj A).fst) := by
  let K := AlgebraicClosure ℚ
  have hX := projectiveLine.isSmoothProjectiveCurve_hom K
  obtain ⟨p, hp⟩ := projectiveLine.nonempty_closedPoints K
  obtain ⟨A, -, -, hA⟩ := exists_nontrivial_modification (X := projectiveLine K)
    (Over.homMk (pointOfClosedPoint _ p hp)
      ((pointOfClosedPoint_comp _ _ _).trans (Spec.map_id _).symm))
  exact ⟨K, _, _, hX, A, hA, hA⟩

end Curve

end LanglandsStatement.HeckeProjectionsSanity

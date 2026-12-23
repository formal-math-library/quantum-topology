/-
Arrows into the value of a fusion category have sections when its centre has simple unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.LabelUnit
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionInPart
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.UnitCentral
import Canon.HigherFusion.GappedBoundary.TheoremA.Proofs.LoopBase
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.DrinfeldCenter.MultifusionCentre

/-!
# Sections of arrows into fusion categories

The double loops at an object of the part over a fusion category `S` are the centre of `S`, the
identity loop being the unit. So an arrow into such an object with non-zero endomorphisms has a
section when the centre of `S` has simple unit.

* `HigherFusion.exists_loops_equivalence`: loops at equivalent objects, identities kept.
* `HigherFusion.FusEmbedding.exists_hasSection_of_isObjValue`: sections.
* `HigherFusion.simple_unit_drinfeldCenter_of_isCentreOf`: centres with simple unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- A map of double loops keeps the identity loop. -/
theorem obj_map_loopMap_idHom {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 3)} (g : X ⟶ X')
    {x : X.Obj} {x' : X'.Obj} (h : objMap g x = x') :
    (hoCat.map (loopMap g h)).obj (hoCat.mk ((X.homSpace x x).idHom (X.idHom x))) =
      hoCat.mk ((X'.homSpace x' x').idHom (X'.idHom x')) :=
  congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom (homSpaceMapOfEq g h h)
    (objMap_homSpaceMapOfEq_idHom g h))

/-- A zigzag of equivalences with corresponding objects gives one equivalence with these
objects corresponding. -/
theorem exists_equivalence_of_zigzag {A B C D E F : Type*} [Category A] [Category B] [Category C]
    [Category D] [Category E] [Category F] (T : A ⥤ B) [T.IsEquivalence] (I : C ⥤ B)
    [I.IsEquivalence] (J : C ⥤ D) [J.IsEquivalence] (T' : D ⥤ E) [T'.IsEquivalence] (R : E ⥤ F)
    [R.IsEquivalence] {a : A} {b : B} {c : C} {d : D} {e : E} {f : F} (t : T.obj a ≅ b)
    (i : I.obj c = b) (j : J.obj c = d) (t' : T'.obj d ≅ e) (r : R.obj e ≅ f) :
    ∃ G : A ⥤ F, G.IsEquivalence ∧ Nonempty (G.obj a ≅ f) := by
  subst i j
  exact ⟨((T ⋙ I.inv) ⋙ J ⋙ T') ⋙ R, inferInstance,
    ⟨R.mapIso (T'.mapIso (J.mapIso (I.inv.mapIso t ≪≫ (I.asEquivalence.unitIso.app c).symm)) ≪≫
      t') ≪≫ r⟩⟩

/-- The double loops at equivalent objects are equivalent, the identity loops corresponding. -/
theorem exists_loops_equivalence {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) {x y : (A.obj (1 : ℕ)).Obj}
    (e : IsEquivalentObj (A.obj (1 : ℕ)) x y) :
    ∃ T : hoCat (((A.obj (1 : ℕ)).homSpace x x).homSpace ((A.obj (1 : ℕ)).idHom x)
        ((A.obj (1 : ℕ)).idHom x)) ⥤
          hoCat (((A.obj (1 : ℕ)).homSpace y y).homSpace ((A.obj (1 : ℕ)).idHom y)
            ((A.obj (1 : ℕ)).idHom y)),
      T.IsEquivalence ∧ Nonempty (T.obj (hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom
        ((A.obj (1 : ℕ)).idHom x))) ≅ hoCat.mk (((A.obj (1 : ℕ)).homSpace y y).idHom
          ((A.obj (1 : ℕ)).idHom y))) := by
  obtain ⟨(γ : ((pathGamma A).obj (1 : ℕ)).Obj), h₀, h₁⟩ :=
    FusionFieldTheory.Core.exists_pathUple_obj (hA.2 (1 : ℕ)) e
  have := isEquivalence_loopMap_ev hA 0 h₀
  have := isEquivalence_loopMap_ev hA 1 h₁
  let F₀ := hoCat.map (loopMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀)
  let F₁ := hoCat.map (loopMap ((pathGamma.ev A 1).app (1 : ℕ)) h₁)
  refine ⟨F₀.inv ⋙ F₁, inferInstance, ⟨?_⟩⟩
  exact F₁.mapIso (F₀.inv.mapIso (eqToIso (obj_map_loopMap_idHom _ h₀).symm) ≪≫
    (F₀.asEquivalence.unitIso.app _).symm) ≪≫ eqToIso (obj_map_loopMap_idHom _ h₁)

/-- The centre of a category of which a fusion category with simple unit is a centre has simple
unit. -/
theorem simple_unit_drinfeldCenter_of_isCentreOf {B : Type 1} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B]
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (h : IsCentreOf B Φ) :
    Simple (𝟙_ (DrinfeldCenter Φ.carrier)) := by
  obtain ⟨F, _, hF, hE⟩ := h
  have := hF.1
  have := (BraidRep.simple_map_iff F (𝟙_ B)).2 (IsFusion.simple_unit ℂ B)
  exact Simple.of_iso (Functor.Monoidal.εIso F)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The double loops at an object of the part over a fusion category are its centre, the
identity loop the unit. -/
theorem exists_loops_equivalence_of_isObjValue {S : FinTensorCat.{0, 0, 1} ℂ}
    {p : (E.part.obj (1 : ℕ)).Obj} (hp : E.IsObjValue S (objMap (E.partι.app (1 : ℕ)) p)) :
    ∃ R : hoCat (((E.part.obj (1 : ℕ)).homSpace p p).homSpace ((E.part.obj (1 : ℕ)).idHom p)
        ((E.part.obj (1 : ℕ)).idHom p)) ⥤ DrinfeldCenter S.carrier,
      R.IsEquivalence ∧ Nonempty (R.obj (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace p p).idHom
        ((E.part.obj (1 : ℕ)).idHom p))) ≅ 𝟙_ _) := by
  obtain ⟨y, hy, hy'⟩ := hp
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  let ι := E.incl.app (1 : ℕ)
  obtain ⟨T, hT, ⟨t⟩⟩ := exists_loops_equivalence E.part_complete
    (E.isEquivalentObj_of_objMap (x := p) (y := objMap ι y) (isEquivalentObj_symm hy'))
  obtain ⟨T', hT', ⟨t'⟩⟩ := exists_loops_equivalence E.pres.monoidal hy
  obtain ⟨R, hR, ⟨r⟩⟩ := exists_loops_equivalence_centre E.pres S
  have := E.isEquivalence_loopMap_toTC y
  have := E.isEquivalence_loopMap_incl y
  exact exists_equivalence_of_zigzag T (hoCat.map (loopMap ι rfl)) (hoCat.map (loopMap τ rfl))
    T' R t (obj_map_loopMap_idHom ι rfl) (obj_map_loopMap_idHom τ rfl) t' r

/-- An arrow with non-zero endomorphisms has a section when the loops at its target are a
multifusion category in which the identity loop is simple. -/
theorem exists_hasSection_of_multifusion {B : Type 1} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [IsMultifusion ℂ B] {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) {a p : (E.part.obj (1 : ℕ)).Obj}
    {r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj} (hr : E.IsEndCategory Φ.carrier r)
    (R : hoCat (((E.part.obj (1 : ℕ)).homSpace p p).homSpace ((E.part.obj (1 : ℕ)).idHom p)
      ((E.part.obj (1 : ℕ)).idHom p)) ⥤ B) [R.IsEquivalence] {o : B} [Simple o]
    (i : R.obj (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace p p).idHom
      ((E.part.obj (1 : ℕ)).idHom p))) ≅ o) :
    ∃ (r' : ((E.part.obj (1 : ℕ)).homSpace p a).Obj) (adj : Bicategory.Adjunction
        ((arrowHom (E.part_complete.2 (1 : ℕ)) a p).obj (hoCat.mk r))
        ((arrowHom (E.part_complete.2 (1 : ℕ)) p a).obj (hoCat.mk r'))),
      HasPartner (E.part_complete.2 (1 : ℕ)) adj.unit ∧
        HasPartner (E.part_complete.2 (1 : ℕ)) adj.counit ∧
          HasSection (E.part_complete.2 (1 : ℕ)) r r' := by
  obtain ⟨hab, heq⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
  subst heq
  have := Simple.of_iso i
  exact E.exists_hasSection_of_simple hΦ hr R

/-- **Sections of arrows into fusion categories**: an arrow into an object over a fusion category
whose centre has simple unit has a section, when its endomorphisms are a fusion category. -/
theorem exists_hasSection_of_isObjValue {S Φ : FinTensorCat.{0, 0, 1} ℂ} (hS : IsFusionCat S)
    [Simple (𝟙_ (DrinfeldCenter S.carrier))] (hΦ : IsFusionCat Φ)
    {a p : (E.part.obj (1 : ℕ)).Obj} {r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj}
    (hr : E.IsEndCategory Φ.carrier r)
    (hp : E.IsObjValue S (objMap (E.partι.app (1 : ℕ)) p)) :
    ∃ (r' : ((E.part.obj (1 : ℕ)).homSpace p a).Obj) (adj : Bicategory.Adjunction
        ((arrowHom (E.part_complete.2 (1 : ℕ)) a p).obj (hoCat.mk r))
        ((arrowHom (E.part_complete.2 (1 : ℕ)) p a).obj (hoCat.mk r'))),
      HasPartner (E.part_complete.2 (1 : ℕ)) adj.unit ∧
        HasPartner (E.part_complete.2 (1 : ℕ)) adj.counit ∧
          HasSection (E.part_complete.2 (1 : ℕ)) r r' := by
  have := hS.1
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := S.carrier)
  obtain ⟨R, hR, ⟨i⟩⟩ := E.exists_loops_equivalence_of_isObjValue hp
  exact E.exists_hasSection_of_multifusion hΦ hr R i

end FusEmbedding

end HigherFusion

end

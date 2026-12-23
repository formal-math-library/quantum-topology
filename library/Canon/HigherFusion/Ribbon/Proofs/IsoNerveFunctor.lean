import Canon.Bridge.Proofs.HigherCat.HoEquivalence.Replacement
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso
import Canon.FusionFieldTheory.Proofs.RotationSphere.PathMorphisms
import Canon.HigherCat.Gamma.Witnesses.IsoNerveHoCat
import Canon.HigherFusion.Ribbon.Proofs.IsoNerveData
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.IsoNerveSegal

/-!
# A functor out of the homotopy category of a presented Segal space

If a simplicial space maps by a levelwise weak equivalence to a Segal space `Y` with Kan levels,
level data on it give a functor out of the homotopy category of `Y` with the given values at the
images of its objects, its arrows and its paths.

## Main results

* `HigherFusion.Ribbon.LevelData.exists_functor`
-/

open CategoryTheory Simplicial Opposite HigherCat SSet
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace HigherFusion.Ribbon

/-- The path of an edge. -/
abbrev edgePath {K : SSet.{0}} {x y : K _⦋0⦌} (g : Edge x y) : Δ[1] ⟶ K :=
  SSet.yonedaEquiv.symm g.edge

/-- The path of an edge starts at its source. -/
theorem edgePath_zero {K : SSet.{0}} {x y : K _⦋0⦌} (g : Edge x y) :
    intervalVertex 0 ≫ edgePath g = SSet.const x := by
  rw [intervalVertex, ← stdSimplex.δ_one_eq_const]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, g.src_eq]

/-- The path of an edge ends at its target. -/
theorem edgePath_one {K : SSet.{0}} {x y : K _⦋0⦌} (g : Edge x y) :
    intervalVertex 1 ≫ edgePath g = SSet.const y := by
  rw [intervalVertex, ← stdSimplex.δ_zero_eq_const]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, g.tgt_eq]

namespace LevelData

variable {X : SimplicialObject SSet.{0}}

/-- The morphism of the homotopy category at an arrow of a simplicial space. -/
abbrev arrowMor {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌) (hs : edgeSource X a = x)
    (ht : edgeTarget X a = y) :
    (hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj X) x) ⟶ hoCat.mk y :=
  hoCat.homOfEdge (X := NUpleSimplicialSpace.ofSimplicial.obj X) (x := x) (y := y) a
    (hs.trans (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm)
    (ht.trans (NUpleSimplicialSpace.ofSimplicial_objZero X y).symm)

/-- The morphism of the homotopy category at an edge of the objects of a simplicial space. -/
abbrev pathMor {x y : (X _⦋0⦌) _⦋0⦌} (g : Edge x y) :
    (hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj X) x) ⟶ hoCat.mk y :=
  hoCat.homOfPath (X := NUpleSimplicialSpace.ofSimplicial.obj X) (x := x) (y := y) (edgePath g)
    ((edgePath_zero g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm))
    ((edgePath_one g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X y).symm))

/-- A map of simplicial spaces carries the morphism at an arrow to that at its image. -/
theorem map_arrowMor {X' : SimplicialObject SSet.{0}} (φ : X ⟶ X') {x y : (X _⦋0⦌) _⦋0⦌}
    (a : (X _⦋1⦌) _⦋0⦌) (hs : edgeSource X a = x) (ht : edgeTarget X a = y)
    {x' y' : (X' _⦋0⦌) _⦋0⦌} (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x')
    (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y') {a' : (X' _⦋1⦌) _⦋0⦌}
    (ha : (φ.app (op ⦋1⦌)).app (op ⦋0⦌) a = a') (hs' : edgeSource X' a' = x')
    (ht' : edgeTarget X' a' = y') :
    (hoCat.map (NUpleSimplicialSpace.ofSimplicial.map φ)).map (arrowMor a hs ht) =
      eqToHom (congrArg (hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj X')) hx) ≫
        arrowMor a' hs' ht' ≫
          eqToHom
            (congrArg (hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj X')) hy.symm) := by
  subst hx hy ha
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨_, _, h⟩ := hoCat.exists_map_homOfEdge_eq (NUpleSimplicialSpace.ofSimplicial.map φ)
    (x := x) (x' := y) a (hs.trans (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm)
    (ht.trans (NUpleSimplicialSpace.ofSimplicial_objZero X y).symm)
  exact h

variable {C : Type} [SmallCategory C]

/-- Between two objects of the classification diagram of a category with at most one morphism
between two objects there is at most one morphism. -/
theorem subsingleton_isoNerveHo_hom [Quiver.IsThin C] (a b : C) :
    Subsingleton ((isoNerveHo C).obj a ⟶ (isoNerveHo C).obj b) :=
  ⟨fun u v => by
    obtain ⟨u, rfl⟩ := (isoNerveHo C).map_surjective u
    obtain ⟨v, rfl⟩ := (isoNerveHo C).map_surjective v
    rw [Subsingleton.elim u v]⟩

/-- Equal paths between equal objects give morphisms that differ by the equalities. -/
theorem homOfPath_congr {Z : NUpleSimplicialSpace.{0} (0 + 1)} {x y x' y' : Z.Obj}
    (hx : x = x') (hy : y = y') {q q' : Δ[1] ⟶ Z.zeroSlice _⦋0⦌} (hq : q = q')
    (h₀ : intervalVertex 0 ≫ q = SSet.const (Z.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (Z.objZero y))
    (h₀' : intervalVertex 0 ≫ q' = SSet.const (Z.objZero x'))
    (h₁' : intervalVertex 1 ≫ q' = SSet.const (Z.objZero y')) :
    hoCat.homOfPath q h₀ h₁ = eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homOfPath q' h₀' h₁' ≫
      eqToHom (congrArg hoCat.mk hy).symm := by
  subst hx hy hq
  simp

/-- Two conjugations by equalities are one. -/
theorem conj_eqToHom {B : Type} [SmallCategory B] {a a' b b' c c' : B} (p : a = a') (q : a' = b)
    (m : b ⟶ c) (r : c = c') (t : c' = b') :
    eqToHom p ≫ (eqToHom q ≫ m ≫ eqToHom r) ≫ eqToHom t =
      eqToHom (p.trans q) ≫ m ≫ eqToHom (r.trans t) := by
  subst p q r t
  simp

variable (D : LevelData X C)

/-- The functor of homotopy categories of the map to the classification diagram. -/
abbrev toIsoNerveHo : hoCat (NUpleSimplicialSpace.ofSimplicial.obj X) ⥤
    hoCat (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve C)) :=
  hoCat.map (NUpleSimplicialSpace.ofSimplicial.map D.toIsoNerve)

/-- An object goes to the point of its object. -/
theorem toIsoNerveHo_obj (x : (X _⦋0⦌) _⦋0⦌) :
    D.toIsoNerveHo.obj (hoCat.mk x) = (isoNerveHo C).obj (D.obj x) :=
  congrArg (fun z => hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj (isoNerve C)) z)
    (D.toIsoNerve_app_point x)

/-- An arrow goes to the class of its morphism. -/
theorem toIsoNerveHo_map_arrowMor {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X a = x) (ht : edgeTarget X a = y) :
    D.toIsoNerveHo.map (arrowMor a hs ht) = eqToHom (D.toIsoNerveHo_obj x) ≫
      (isoNerveHo C).map (D.hom a hs ht) ≫ eqToHom (D.toIsoNerveHo_obj y).symm :=
  map_arrowMor D.toIsoNerve a hs ht (D.toIsoNerve_app_point x) (D.toIsoNerve_app_point y)
    (D.toIsoNerve_app_edge a hs ht) (edgeSource_isoNerveEdge _) (edgeTarget_isoNerveEdge _)

/-- A path of objects goes to the class of its isomorphism. -/
theorem toIsoNerveHo_map_pathMor {x y : (X _⦋0⦌) _⦋0⦌} (g : Edge x y) :
    D.toIsoNerveHo.map (pathMor g) = eqToHom (D.toIsoNerveHo_obj x) ≫
      (isoNerveHo C).map (D.iso g).hom ≫ eqToHom (D.toIsoNerveHo_obj y).symm := by
  let W := NUpleSimplicialSpace.ofSimplicial.obj (isoNerve WalkingIso.{0})
  let Z := NUpleSimplicialSpace.ofSimplicial.obj (isoNerve C)
  let P := WalkingIso.fromIso (D.iso g)
  obtain ⟨g₀, g₁, hg⟩ := FusionFieldTheory.RotationSphere.exists_map_homOfPath_eq
    (X := NUpleSimplicialSpace.ofSimplicial.obj X) (x := x) (y := y)
    (NUpleSimplicialSpace.ofSimplicial.map D.toIsoNerve) (edgePath g)
    ((edgePath_zero g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm))
    ((edgePath_one g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X y).symm))
  refine hg.trans ?_
  let w : (W.zeroSlice _⦋0⦌).Edge (isoNervePoint WalkingIso.zero) (isoNervePoint WalkingIso.one) :=
    Edge.mk walkingPath
      (ComposableArrows.ext₀ (congrArg Core.mk rfl))
      (ComposableArrows.ext₀ (congrArg Core.mk rfl))
  obtain ⟨w₀, w₁, hw⟩ := FusionFieldTheory.RotationSphere.exists_map_homOfPath_eq
    (X := W) (x := isoNervePoint WalkingIso.zero) (y := isoNervePoint WalkingIso.one)
    (NUpleSimplicialSpace.ofSimplicial.map (isoNerveMap P)) (edgePath w)
    ((edgePath_zero w).trans
      (congrArg SSet.const
        (NUpleSimplicialSpace.ofSimplicial_objZero (isoNerve WalkingIso.{0}) _).symm))
    ((edgePath_one w).trans
      (congrArg SSet.const
        (NUpleSimplicialSpace.ofSimplicial_objZero (isoNerve WalkingIso.{0}) _).symm))
  have hx : objMap (NUpleSimplicialSpace.ofSimplicial.map D.toIsoNerve) x =
      objMap (NUpleSimplicialSpace.ofSimplicial.map (isoNerveMap P))
        (isoNervePoint WalkingIso.zero) :=
    (D.toIsoNerve_app_point x).trans (isoNerveMap_app_isoNervePoint P WalkingIso.zero).symm
  have hy : objMap (NUpleSimplicialSpace.ofSimplicial.map D.toIsoNerve) y =
      objMap (NUpleSimplicialSpace.ofSimplicial.map (isoNerveMap P))
        (isoNervePoint WalkingIso.one) :=
    (D.toIsoNerve_app_point y).trans (isoNerveMap_app_isoNervePoint P WalkingIso.one).symm
  refine (homOfPath_congr hx hy ?_ g₀ g₁ w₀ w₁).trans ?_
  · apply SSet.yonedaEquiv.injective
    refine ((SSet.yonedaEquiv_comp _ _).trans ?_).trans (SSet.yonedaEquiv_comp _ _).symm
    simp only [Equiv.apply_symm_apply]
    exact D.toIsoNerve_app_path g
  · refine (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) hw.symm).trans ?_
    have := subsingleton_isoNerveHo_hom (C := WalkingIso.{0}) WalkingIso.zero WalkingIso.one
    have hW : hoCat.homOfPath (X := W) (x := isoNervePoint WalkingIso.zero)
        (y := isoNervePoint WalkingIso.one) (edgePath w)
        ((edgePath_zero w).trans
          (congrArg SSet.const
        (NUpleSimplicialSpace.ofSimplicial_objZero (isoNerve WalkingIso.{0}) _).symm))
        ((edgePath_one w).trans
          (congrArg SSet.const
        (NUpleSimplicialSpace.ofSimplicial_objZero (isoNerve WalkingIso.{0}) _).symm)) =
        (isoNerveHo WalkingIso.{0}).map WalkingIso.iso.hom :=
      @Subsingleton.elim _ this _ _
    rw [hW]
    have hP := Functor.congr_hom (isoNerveHo_comp_map P) WalkingIso.iso.hom
    refine (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) hP).trans ?_
    exact conj_eqToHom _ _ _ _ _

/-- Conjugation by equalities and a unit: a value of a functor read through an equivalence. -/
theorem conj_inverse {A B : Type} [SmallCategory A] [SmallCategory B] (E : A ≌ B) {a a' : A}
    {b b' : B} (h : b = E.functor.obj a) (h' : b' = E.functor.obj a') (m : a ⟶ a') :
    E.inverse.map (eqToHom h ≫ E.functor.map m ≫ eqToHom h'.symm) =
      (E.inverse.mapIso (eqToIso h) ≪≫ E.unitIso.symm.app a).hom ≫ m ≫
        (E.inverse.mapIso (eqToIso h') ≪≫ E.unitIso.symm.app a').inv := by
  subst h h'
  simp

/-- A conjugate through one more isomorphism at each end. -/
theorem conj_trans {C : Type} [SmallCategory C] {A A' B B' M N : C} {g : A ⟶ A'} {g' : B ⟶ B'}
    {m : M ⟶ N} (α : A ≅ B) (α' : A' ≅ B') (β : B ≅ M) (β' : B' ≅ N)
    (h : g ≫ α'.hom = α.hom ≫ g') (h' : g' = β.hom ≫ m ≫ β'.inv) :
    g = (α ≪≫ β).hom ≫ m ≫ (α' ≪≫ β').inv := by
  subst h'
  rw [← cancel_mono α'.hom, h]
  simp

/-- **The functor out of the homotopy category**: along a levelwise weak equivalence to a Segal
space with Kan levels, level data give a functor with their values. -/
theorem exists_functor {Y : NUpleSimplicialSpace.{0} (0 + 1)}
    (i : NUpleSimplicialSpace.ofSimplicial.obj X ⟶ Y)
    (hi : ∀ K, HigherCat.IsWeakEquivalence (i.app K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hY : IsSegalSpace Y.zeroSlice) :
    ∃ (G : hoCat Y ⥤ C) (e : ∀ x : (X _⦋0⦌) _⦋0⦌, G.obj ((hoCat.map i).obj (hoCat.mk x)) ≅ D.obj x),
      (∀ {x y} (a : (X _⦋1⦌) _⦋0⦌) (hs : edgeSource X a = x) (ht : edgeTarget X a = y),
        G.map ((hoCat.map i).map (arrowMor a hs ht)) =
          (e x).hom ≫ D.hom a hs ht ≫ (e y).inv) ∧
      ∀ {x y} (g : Edge x y),
        G.map ((hoCat.map i).map (pathMor g)) = (e x).hom ≫ (D.iso g).hom ≫ (e y).inv := by
  let W := HigherCat.Bridge.kanLevels
  let N := HigherCat.Bridge.kanLevelsUnit
  let Z := NUpleSimplicialSpace.ofSimplicial.obj (isoNerve C)
  let f := NUpleSimplicialSpace.ofSimplicial.map D.toIsoNerve
  have hW : ∀ (V : NUpleSimplicialSpace.{0} (0 + 1)) K, SSet.KanComplex ((W.obj V).obj K) :=
    fun _ _ => kanComplex_kanReplacement_obj _
  have hN : ∀ (V : NUpleSimplicialSpace.{0} (0 + 1)) K,
      HigherCat.IsWeakEquivalence ((N.app V).app K) :=
    fun _ _ => isWeakEquivalence_kanReplacementUnit_app _
  have kZ : ∀ K, SSet.KanComplex (Z.obj K) := fun K => kanComplex_isoNerve_obj C _
  have sZ : IsSegalSpace Z.zeroSlice := isSegalSpace_isoNerve C
  obtain ⟨sY', eY⟩ := isEquivalence_hoCat_map_of_levelwise (N.app Y) kY (hW Y) (hN Y)
  obtain ⟨sZ', eZ⟩ := isEquivalence_hoCat_map_of_levelwise (N.app Z) kZ (hW Z) (hN Z)
  obtain ⟨-, ei⟩ := isEquivalence_hoCat_map_of_levelwise (W.map i) (hW _) (hW Y)
    fun K => isWeakEquivalence_kanReplacement_map (hi K)
  have := eY (sY'.1 hY)
  have := eZ (sZ'.1 sZ)
  have := ei (sY'.1 hY)
  have : (isoNerveHo C).IsEquivalence :=
    { essSurj := ⟨fun p => ⟨(isoNerveHo_obj_surjective p).choose,
        ⟨eqToIso (isoNerveHo_obj_surjective p).choose_spec⟩⟩⟩ }
  let FY := hoCat.map (N.app Y)
  let Fi := hoCat.map (W.map i)
  let Ff := hoCat.map (W.map f)
  let FZ := hoCat.map (N.app Z)
  let FX := hoCat.map (N.app (NUpleSimplicialSpace.ofSimplicial.obj X))
  let K := (isoNerveHo C).asEquivalence
  have h₁ : hoCat.map i ⋙ FY = FX ⋙ Fi :=
    (hoCat.map_comp _ _).symm.trans (Eq.trans (congrArg hoCat.map (N.naturality i))
      (hoCat.map_comp _ _))
  have h₂ : FX ⋙ Ff = hoCat.map f ⋙ FZ :=
    (hoCat.map_comp _ _).symm.trans (Eq.trans (congrArg hoCat.map (N.naturality f).symm)
      (hoCat.map_comp _ _))
  let α : hoCat.map i ⋙ (FY ⋙ Fi.inv ⋙ Ff ⋙ FZ.inv ⋙ K.inverse) ≅ hoCat.map f ⋙ K.inverse :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso h₁) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft FX ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight Fi.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso h₂) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight FZ.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _)
  let e : ∀ x : (X _⦋0⦌) _⦋0⦌, (FY ⋙ Fi.inv ⋙ Ff ⋙ FZ.inv ⋙ K.inverse).obj
      ((hoCat.map i).obj (hoCat.mk x)) ≅ D.obj x := fun x =>
    α.app (hoCat.mk x) ≪≫
      (K.inverse.mapIso (eqToIso (D.toIsoNerveHo_obj x)) ≪≫ K.unitIso.symm.app (D.obj x))
  have key : ∀ {x y : (X _⦋0⦌) _⦋0⦌}
      (u : hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj X) x ⟶ hoCat.mk y)
      (m : D.obj x ⟶ D.obj y), D.toIsoNerveHo.map u = eqToHom (D.toIsoNerveHo_obj x) ≫
        (isoNerveHo C).map m ≫ eqToHom (D.toIsoNerveHo_obj y).symm →
      (FY ⋙ Fi.inv ⋙ Ff ⋙ FZ.inv ⋙ K.inverse).map ((hoCat.map i).map u) =
        (e x).hom ≫ m ≫ (e y).inv := fun {x y} u m hu => by
    have hc := conj_inverse K (D.toIsoNerveHo_obj x) (D.toIsoNerveHo_obj y) m
    exact conj_trans (α.app (hoCat.mk x)) (α.app (hoCat.mk y))
      (K.inverse.mapIso (eqToIso (D.toIsoNerveHo_obj x)) ≪≫ K.unitIso.symm.app (D.obj x))
      (K.inverse.mapIso (eqToIso (D.toIsoNerveHo_obj y)) ≪≫ K.unitIso.symm.app (D.obj y))
      (α.hom.naturality u) ((congrArg K.inverse.map hu).trans hc)
  exact ⟨_, e, fun a hs ht => key _ _ (D.toIsoNerveHo_map_arrowMor a hs ht),
    fun g => key _ _ (D.toIsoNerveHo_map_pathMor g)⟩

end LevelData

end HigherFusion.Ribbon

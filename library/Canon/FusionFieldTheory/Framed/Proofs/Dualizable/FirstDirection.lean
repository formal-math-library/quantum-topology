import Canon.FusionFieldTheory.Framed.Proofs.Converse.Line
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Arrows
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.EdgeClass

/-!
# The homotopy category of the truncation to one direction

The truncation of a 3-fold space to one direction has the levels of its first direction, so its
homotopy category is that of the space: the same objects and, in the complete case, the same
morphisms, naturally in maps of spaces and with the same classes of 1-morphisms.

## Main definitions and results

* `FusionFieldTheory.Dualizable.lineComparison`: the truncation against the first direction.
* `FusionFieldTheory.Dualizable.toSpace`: the functor to the homotopy category of the space,
  with `toSpace_naturality`, `full_toSpace` and `faithful_toSpace`.
* `FusionFieldTheory.Dualizable.truncArrowClass_eq_edgeClassOf`
* `FusionFieldTheory.Dualizable.toLevel`: the functors at the levels of a Γ-space, with the objects
  `levelObj`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink

namespace FusionFieldTheory.Dualizable

/-- An index of the truncation, compared with that in the first direction. -/
def lineIndex (K : Fin 1 → SimplexCategory) :
    (consFunctor 2).obj (K 0, zeroIndex 2) ≅ truncLevel K :=
  Pi.isoMk fun i => match i with
    | ⟨0, _⟩ => Iso.refl _
    | ⟨1, _⟩ => Iso.refl _
    | ⟨2, _⟩ => Iso.refl _

/-- The truncation to one direction, compared with the levels of the first direction. -/
def lineComparison (X : NUpleSimplicialSpace.{0} 3) :
    (truncation 1 1).obj ((truncation 2 1).obj X) ⟶ (lineFunctor 2).obj X where
  app K := X.map (lineIndex K.unop).hom.op
  naturality K L f := by
    refine (X.map_comp _ _).symm.trans (Eq.trans (congrArg X.map ?_) (X.map_comp _ _))
    refine congrArg Quiver.Hom.op ?_
    exact hom_three_ext ((Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The comparison is invertible. -/
theorem isIso_lineComparison (X : NUpleSimplicialSpace.{0} 3) : IsIso (lineComparison X) :=
  have (K : (Fin 1 → SimplexCategory)ᵒᵖ) : IsIso ((lineComparison X).app K) :=
    inferInstanceAs (IsIso (X.map (lineIndex K.unop).hom.op))
  NatIso.isIso_of_isIso_app _

/-- The comparison commutes with maps of spaces. -/
theorem lineComparison_naturality {X Y : NUpleSimplicialSpace.{0} 3} (f : X ⟶ Y) :
    (truncation 1 1).map ((truncation 2 1).map f) ≫ lineComparison Y =
      lineComparison X ≫ (lineFunctor 2).map f := by
  ext K : 2
  exact (f.naturality (lineIndex K.unop).hom.op).symm

/-- The functor from the homotopy category of the truncation to that of the space. -/
noncomputable def toSpace (X : NUpleSimplicialSpace.{0} 3) :
    hoCat ((truncation 1 1).obj ((truncation 2 1).obj X)) ⥤ hoCat X :=
  hoCat.map (lineComparison X) ⋙ fromLine X

/-- The functor commutes with maps of spaces. -/
theorem toSpace_naturality {X Y : NUpleSimplicialSpace.{0} 3} (f : X ⟶ Y) :
    hoCat.map ((truncation 1 1).map ((truncation 2 1).map f)) ⋙ toSpace Y =
      toSpace X ⋙ hoCat.map f := by
  rw [toSpace, toSpace, Functor.assoc, fromLine_naturality, ← Functor.assoc, ← Functor.assoc,
    ← hoCat.map_comp, ← hoCat.map_comp, lineComparison_naturality]

/-- Two restrictions are one. -/
theorem map_map_point (X : NUpleSimplicialSpace.{0} 3) {K L M : Fin 3 → SimplexCategory}
    (v : K ⟶ L) (w : L ⟶ M) (x : (X.obj (op M)) _⦋0⦌) :
    (X.map v.op).app (op ⦋0⦌) ((X.map w.op).app (op ⦋0⦌) x) =
      (X.map (v ≫ w).op).app (op ⦋0⦌) x :=
  (congrArg (fun θ => θ.app (op ⦋0⦌) x) (X.map_comp w.op v.op)).symm

/-- The object read from an object of the truncation, as a restriction. -/
abbrev readVertex : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
  fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i

/-- An object of a space as an object of the truncation. -/
def truncObject (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    hoCat ((truncation 1 1).obj ((truncation 2 1).obj X)) :=
  hoCat.mk ((X.map (toZero (truncLevel (zeroIndex 1))).op).app (op ⦋0⦌) x)

/-- The functor takes the object of the truncation of an object to the object. -/
theorem toSpace_truncObject (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    (toSpace X).obj (truncObject X x) = hoCat.mk x := by
  refine congrArg hoCat.mk ((map_map_point X readVertex (lineIndex (zeroIndex 1)).hom _).trans
    ((map_map_point X _ (toZero (truncLevel (zeroIndex 1))) x).trans ?_))
  rw [hom_zeroIndex_ext ((readVertex ≫ (lineIndex (zeroIndex 1)).hom) ≫
    toZero (truncLevel (zeroIndex 1))) (𝟙 _), op_id, X.map_id]
  rfl

/-- A complete space has the morphisms of the truncation. -/
theorem full_toSpace {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X) :
    (toSpace X).Full := by
  have := isIso_lineComparison X
  have : (hoCat.map (lineComparison X)).IsEquivalence :=
    Functor.IsEquivalence.mk' (hoCat.map (inv (lineComparison X)))
      (eqToIso (by rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]))
      (eqToIso (by rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]))
  have : (fromLine X).Full := ⟨fun {p q} φ => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 φ
    have key : ∀ {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj} (hp : p = X.objZero x)
        (hq : q = X.objZero y) (b : (X.homSpace x y).Obj),
        ∃ c : (mapSpace X.zeroSlice p q) _⦋0⦌, classOf hp hq c = hoCat.homMk b := by
      rintro _ _ x y rfl rfl b
      exact ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := key (line_objZero x) (line_objZero y) b
    exact ⟨hoCat.homMk (X := (lineFunctor 2).obj X) a, (fromLine_map_homMk X _).trans ha⟩⟩
  exact Functor.Full.comp _ _

/-- A complete space distinguishes the morphisms of the truncation. -/
theorem faithful_toSpace {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X) :
    (toSpace X).Faithful := by
  have := isIso_lineComparison X
  have : (hoCat.map (lineComparison X)).IsEquivalence :=
    Functor.IsEquivalence.mk' (hoCat.map (inv (lineComparison X)))
      (eqToIso (by rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]))
      (eqToIso (by rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]))
  have hL : IsSegalSpace ((lineFunctor 2).obj X).zeroSlice :=
    (isCompleteSegalSpace_zeroSlice hX).1
  have : (fromLine X).Faithful := ⟨fun {p q} f g e => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hL f
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hL g
    have key : ∀ {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj} (hp : p = X.objZero x)
        (hq : q = X.objZero y) (a b : (mapSpace X.zeroSlice p q) _⦋0⦌),
        classOf hp hq a = classOf hp hq b → SSet.π₀.mk a = SSet.π₀.mk b := by
      rintro _ _ x y rfl rfl a b h
      exact π₀_mk_eq_of_homMk_eq hX h
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (key (line_objZero x) (line_objZero y) a b
      ((fromLine_map_homMk X a).symm.trans (e.trans (fromLine_map_homMk X b)))))⟩
  exact Functor.Faithful.comp _ _

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The class of an object of the truncation is that of its object of the space. -/
theorem objClass_eq (p : hoCat ((truncOne A).obj (1 : ℕ))) :
    objClass p = SSet.π₀.mk ((toSpace (A.obj (1 : ℕ))).obj p).as := by
  exact congrArg SSet.π₀.mk ((congrArg
    (fun u : zeroIndex 3 ⟶ truncLevel (zeroIndex 1) =>
      ((A.obj (1 : ℕ)).map u.op).app (op ⦋0⦌) p.as)
    (hom_three_ext (f := truncVertex) (g := readVertex ≫ (lineIndex (zeroIndex 1)).hom)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))).trans
    (map_map_point (A.obj (1 : ℕ)) readVertex (lineIndex (zeroIndex 1)).hom p.as).symm)

/-- The class of a morphism of the truncation is that of its morphism of the space. -/
theorem truncArrowClass_eq_edgeClassOf (hA : IsSymmetricMonoidalComplete A)
    {p q : hoCat ((truncOne A).obj (1 : ℕ))} (φ : p ⟶ q) :
    truncArrowClass hA φ = edgeClassOf (hA.2 (1 : ℕ))
      (x := ((toSpace (A.obj (1 : ℕ))).obj p).as) (y := ((toSpace (A.obj (1 : ℕ))).obj q).as)
      ((toSpace (A.obj (1 : ℕ))).map φ) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  let X := A.obj (1 : ℕ)
  let h := isSegalSpace_zeroSlice (isSymmetricMonoidalComplete_truncOne hA).1 (1 : ℕ)
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq h φ
  have key : ∀ {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj} (hp : p = X.objZero x)
      (hq : q = X.objZero y) (c : (mapSpace X.zeroSlice p q) _⦋0⦌),
      arrowClass (hA.2 (1 : ℕ)) (classOf hp hq c) =
        SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) c) := by
    rintro _ _ x y rfl rfl c
    exact arrowClass_homMk _ _
  have hb : (toSpace X).map (hoCat.homMk a) = lineClass (objMap (lineComparison X) x)
      (objMap (lineComparison X) y) (objMap (homSpaceMap (lineComparison X) x y) a) :=
    (congrArg (fromLine X).map (hoCat.map_map_homMk (lineComparison X) a)).trans
      (fromLine_map_homMk X _)
  let e : (X.obj (op truncArrowIndex)) _⦋0⦌ := (hoPullback.fst _ _).app (op ⦋0⦌) a
  refine ((congrArg (fun t => SSet.mapπ₀ (X.map truncEdge.op) (HoArrow.edgeClass t))
    (hoArrow_homMk h a)).trans ((congrArg _ (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ e))).trans ?_
  refine Eq.trans ?_ (congrArg (fun c => SSet.mapπ₀ (edgeLevelMap X) c)
    ((congrArg (arrowClass (hA.2 (1 : ℕ))) hb).trans (key (line_objZero _) (line_objZero _) _))).symm
  refine Eq.trans ?_ ((congrArg (fun c => SSet.mapπ₀ (edgeLevelMap X) (SSet.π₀.mk c))
    (congrArg (fun k => k.app (op ⦋0⦌) a)
      (homSpaceMap_app_comp_fst (lineComparison X) x y (op (zeroIndex 0))))).trans rfl).symm
  refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
  refine congrArg SSet.π₀.mk ?_
  refine Eq.trans ?_ (congrArg (fun θ => θ.app (op ⦋0⦌) e)
    (X.map_comp (lineIndex ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).hom.op
      (columnIndex.hom.app ⦋1⦌).op))
  exact congrArg (fun u : edgeIndex ⟶ truncArrowIndex => (X.map u.op).app (op ⦋0⦌) e)
    (hom_three_ext (Category.comp_id _).symm (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))

section Levels

/-- The functor from the homotopy category of a level of the truncation to that of the level. -/
noncomputable abbrev toLevel (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (m : SegalGamma) :
    hoCat ((truncOne A).obj m) ⥤ hoCat (A.obj m) :=
  toSpace (A.obj m)

/-- An object of a level as an object of the level of the truncation. -/
def levelObj {m : SegalGamma} (t : hoCat (A.obj m)) : hoCat ((truncOne A).obj m) :=
  truncObject (A.obj m) t.as

/-- The object of the truncation of an object goes to the object. -/
noncomputable def levelObjIso {m : SegalGamma} (t : hoCat (A.obj m)) :
    (toLevel A m).obj (levelObj t) ≅ t :=
  eqToIso (toSpace_truncObject (A.obj m) t.as)

/-- The functors commute with the maps of Segal's category. -/
noncomputable def levelMapIso {m l : SegalGamma} (g : m ⟶ l) :
    hoCat.map ((truncOne A).map g) ⋙ toLevel A l ≅ toLevel A m ⋙ hoCat.map (A.map g) :=
  eqToIso (toSpace_naturality (A.map g))

end Levels

end FusionFieldTheory.Dualizable

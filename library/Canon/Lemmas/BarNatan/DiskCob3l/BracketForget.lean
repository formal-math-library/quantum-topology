/-
The Khovanov bracket with embedded cobordisms, modulo the local relations, when the embedding is
forgotten.
-/
import Canon.Lemmas.BarNatan.BracketMapHom
import Canon.Lemmas.BarNatan.ChangeCoefficients
import Canon.Lemmas.BarNatan.DiskCob3.DrawingBracket
import Canon.Lemmas.BarNatan.DiskCob3.NumberedDrawing
import Canon.Lemmas.BarNatan.DiskCob3l.Underlying

/-!
# Forgetting the embedding in the Khovanov bracket, modulo the local relations

## Main definitions and results

* `BarNatan.forgetBracketIso`: the Khovanov bracket of a drawn tangle diagram in `Kob`, with
  embedded cobordisms, becomes the Khovanov bracket with abstract cobordisms.
* `BarNatan.hom_f_eq_cubeMatrix`: the entries of a chain map between brackets with embedded
  cobordisms, from those of the chain map that it becomes.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open DiskCob3l (underlying proj forgetObjIso)

section Coefficients

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] (F : C ⥤ D)
  [F.Additive]

instance : F.mapMat_.Additive where
  map_add {_ _ _ _} := by
    ext i j
    exact F.map_add

instance [F.Faithful] : F.mapMat_.Faithful where
  map_injective h := by
    ext i j
    exact F.map_injective (congrFun (congrFun h i) j)

instance [F.Full] : F.mapMat_.Full where
  map_surjective f := ⟨fun i j => F.preimage (f i j), by
    ext i j
    exact F.map_preimage _⟩

end Coefficients

/-- The cube of a drawn tangle diagram becomes the cube of its record. -/
theorem TangleDiagram.underlying_cubeClass {k : ℕ} (T : TangleDiagram k) (P : T.NumberedDrawing)
    (s s' : T.State) : underlying (T.isReading_smoothingIn P s) (T.isReading_smoothingIn P s')
      (TangleDiagram.Drawing.cubeClass (T := T) P.toDrawing s s') =
        Cob3l.homMk (T.cubeCob s s') := by
  have hC := fun c => DiskCob3.isCobordism_crossing (T.oddOver c) (s c) (s' c)
  have hS (s : T.State) (c : T.Crossing) := DiskCob3.isReading_crossing (T.oddOver c) (s c)
  have h := ArcPicture.isUnderlying_actSurface P.isCollared P.isNumbering.closed_arcs (hS s) (hS s')
    hC (fun c => DiskCob3.isUnderlying_underlying (hS s c) (hS s' c) (hC c)) P.isNumbering.pair
    T.outside.isRegions.1
  simp only [DiskCob3.underlying_crossing] at h
  refine (congrArg (underlying _ _) (congrArg (proj _).map
    (TangleDiagram.Drawing.cubeCob_eq (T := T) P.toDrawing s s'))).trans
      ((DiskCob3l.underlying_homMk _ _ _).trans (congrArg Cob3l.homMk ?_))
  exact (DiskCob3.isUnderlying_underlying _ _ _).unique h

variable {s : List Bool} (X : OrientedTangleDiagram s) (P : X.NumberedDrawing)
  (lo : LinearOrder X.Crossing) (so : LinearOrder X.State)

/-- The bracket of a drawn tangle diagram becomes the formal complex of a cube. -/
theorem mapKom_forget_obj : ((mapKom (DiskCob3l.forget s.length).mapMat_).obj
    ((toDiskKob s.length).obj (diskBracket X P.toDrawing lo so))).obj =
      cubeComplex _ ((TangleDiagram.Drawing.isCommCube_cubeClass (T := X.toTangleDiagram)
        P.toDrawing).map_functor (DiskCob3l.forget s.length)) lo so X.numNegative := by
  rw [toDiskKob_obj_diskBracket]
  exact mapHomologicalComplex_cubeComplex (DiskCob3l.forget s.length) _
    (TangleDiagram.Drawing.isCommCube_cubeClass _) lo so X.numNegative

/-- **The Khovanov bracket with embedded cobordisms**, modulo the local relations, becomes the
Khovanov bracket of the tangle diagram when the embedding is forgotten.  In every state every closed
curve keeps its name. -/
def forgetBracketIso : (mapKom (DiskCob3l.forget s.length).mapMat_).obj
    ((toDiskKob s.length).obj (diskBracket X P.toDrawing lo so)) ≅
      (toKob s.length).obj (khovanovBracket X lo so) :=
  ObjectProperty.isoMk _ (eqToIso (mapKom_forget_obj X P lo so) ≪≫
    cubeComplexMapIso _ (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
      (fun t => forgetObjIso (X.isReading_smoothingIn P t)) (fun t t' _ => by
        have h := X.underlying_cubeClass P t t'
        rw [DiskCob3l.underlying_apply, Iso.inv_comp_eq] at h
        exact h) lo so X.numNegative ≪≫
      eqToIso (toKob_obj_khovanovBracket_obj X lo so).symm)

/-- The components of the comparison. -/
theorem forgetBracketIso_hom_f (j : ℤ) : (forgetBracketIso X P lo so).hom.hom.f j =
    cubeObjMap (fun t => (forgetObjIso (X.isReading_smoothingIn P t)).hom) so X.numNegative j := by
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.eqToHom_f (mapKom_forget_obj X P lo so) j)
    (congrArg₂ (· ≫ ·) rfl
      (HomologicalComplex.eqToHom_f (toKob_obj_khovanovBracket_obj X lo so).symm j))).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {X P so} {Y : OrientedTangleDiagram s} {P' : Y.NumberedDrawing} {so' : LinearOrder Y.State}
  {e : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
  {he : IsChainMap X Y e}
  {f : (toDiskKob s.length).obj (diskBracket X P.toDrawing Fin.instLinearOrder so) ⟶
    (toDiskKob s.length).obj (diskBracket Y P'.toDrawing Fin.instLinearOrder so')}

/-- If a chain map between brackets with embedded cobordisms becomes the chain map with the entries
`e`, then its entries are the combinations of embedded cobordisms with these underlying
combinations. -/
theorem hom_f_eq_cubeMatrix [(DiskCob3l.forget s.length).Faithful]
    (hf : (mapKom (DiskCob3l.forget s.length).mapMat_).map f ≫
      (forgetBracketIso Y P' Fin.instLinearOrder so').hom =
        (forgetBracketIso X P Fin.instLinearOrder so).hom ≫ bracketMap X Y so so' e he)
    {E : ∀ (a : X.State) (a' : Y.State), (proj (circlePoints s.length)).obj (X.smoothingIn P a) ⟶
      (proj (circlePoints s.length)).obj (Y.smoothingIn P' a')}
    (hE : ∀ a a', underlying (X.isReading_smoothingIn P a) (Y.isReading_smoothingIn P' a')
      (E a a') = e a a') (j : ℤ) :
    f.hom.f j = cubeMatrix E so X.numNegative j so' Y.numNegative j := by
  let F := DiskCob3l.forget s.length
  let α (a : X.State) := forgetObjIso (X.isReading_smoothingIn P a)
  let α' (a : Y.State) := forgetObjIso (Y.isReading_smoothingIn P' a)
  have h1 : F.mapMat_.map (f.hom.f j) ≫
      (forgetBracketIso Y P' Fin.instLinearOrder so').hom.hom.f j =
        (forgetBracketIso X P Fin.instLinearOrder so).hom.hom.f j ≫
          (bracketMap X Y so so' e he).hom.f j := congrArg (fun g => g.hom.f j) hf
  have h2 : (bracketMap X Y so so' e he).hom.f j =
      cubeMatrix e so X.numNegative j so' Y.numNegative j :=
    (bracketMap_hom_f _ _ _ _ _ _ j).trans ((Category.id_comp _).trans (Category.comp_id _))
  have h3 : F.mapMat_.map (cubeMatrix E so X.numNegative j so' Y.numNegative j) ≫
      cubeObjMap (fun a => (α' a).hom) so' Y.numNegative j =
        cubeObjMap (fun a => (α a).hom) so X.numNegative j ≫
          cubeMatrix e so X.numNegative j so' Y.numNegative j := by
    refine (cubeMatrix_comp_cubeObjMap (fun a a' => F.map (E a a')) (fun a => (α' a).hom) so _ j so'
      _ j).trans (Eq.trans ?_ (cubeObjMap_comp_cubeMatrix _ _ _ _ _ _ _ _).symm)
    refine congrArg (cubeMatrix · so X.numNegative j so' Y.numNegative j)
      (funext fun a => funext fun a' => ?_)
    have h := hE a a'
    rw [DiskCob3l.underlying_apply, Iso.inv_comp_eq] at h
    exact h
  rw [h2] at h1
  have h4 : IsIso ((forgetBracketIso Y P' Fin.instLinearOrder so').hom.hom.f j) :=
    inferInstanceAs (IsIso (((finiteLength _).ι ⋙ HomologicalComplex.eval _ _ j).map
      (forgetBracketIso Y P' Fin.instLinearOrder so').hom))
  refine F.mapMat_.map_injective
    ((cancel_mono ((forgetBracketIso Y P' Fin.instLinearOrder so').hom.hom.f j)).1 (h1.trans ?_))
  refine (congrArg (· ≫ _) (forgetBracketIso_hom_f X P Fin.instLinearOrder so j)).trans
    (h3.symm.trans (congrArg (_ ≫ ·) (forgetBracketIso_hom_f Y P' Fin.instLinearOrder so' j).symm))

end BarNatan

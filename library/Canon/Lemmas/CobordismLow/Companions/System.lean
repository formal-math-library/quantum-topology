import Canon.Lemmas.Bicategory.Companions.Basic
import Canon.Lemmas.CobordismLow.Companions.Squares

/-!
# The companion system of the framed bordism bicategory

The tight morphisms of framed 0-manifolds are the bijections of the points which keep the bases,
and their companions are the arcs. A core of a square between two bordisms is a map of the points
of the first; it lies over two bijections when it is the map of a relabelling over them, and the
square then gives the cell of that relabelling.

## Main definitions

* `CobordismLow.FramedBordism.SquareCore.comp`, `glue`: composites and gluings of cores.
* `CobordismLow.FramedPoints.companions`: the companion system.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

variable {X X' X'' Y Y' Y'' Z Z' : FramedPoints}

namespace FramedBordism

namespace SquareCore

variable {M : FramedBordism X Y} {N : FramedBordism X' Y'} {P : FramedBordism X'' Y''}
  {A : FramedBordism Y Z} {A' : FramedBordism Y' Z'}

open scoped Classical in
/-- A core as a map of all positions, the identity away from the bordism. -/
def extend (p : SquareCore M N) (q : SurfaceSpace) : SurfaceSpace :=
  if h : q ∈ M.toSurface.carrier then p ⟨q, h⟩ else q

/-- The value of the extension of a core at a point of the bordism. -/
theorem extend_of_mem (p : SquareCore M N) {q : SurfaceSpace} (h : q ∈ M.toSurface.carrier) :
    p.extend q = p ⟨q, h⟩ :=
  dif_pos h

/-- The core of a map agrees with it on the bordism. -/
theorem eqOn_extend_ofMap (F : SurfaceSpace → SurfaceSpace) :
    EqOn (extend (ofMap F : SquareCore M N)) F M.toSurface.carrier :=
  fun _ hq ↦ extend_of_mem _ hq

/-- Maps equal on the bordism have one core. -/
theorem ofMap_congr {F G : SurfaceSpace → SurfaceSpace} (h : EqOn F G M.toSurface.carrier) :
    (ofMap F : SquareCore M N) = ofMap G :=
  funext fun q ↦ h q.2

/-- The composite of two cores. -/
def comp (p : SquareCore M N) (p' : SquareCore N P) : SquareCore M P :=
  fun q ↦ p'.extend (p q)

/-- The composite of the cores of two maps is the core of their composite. -/
theorem comp_ofMap {F G : SurfaceSpace → SurfaceSpace}
    (hF : MapsTo F M.toSurface.carrier N.toSurface.carrier) :
    (ofMap F : SquareCore M N).comp (ofMap G : SquareCore N P) = ofMap (G ∘ F) :=
  funext fun q ↦ eqOn_extend_ofMap G (hF q.2)

/-- The core of glued bordisms from cores of the two. -/
def glue (p : SquareCore M N) (p' : SquareCore A A') : SquareCore (M.comp A) (N.comp A') :=
  fun q ↦ if q.1.2.1 ≤ M.length then p.extend q
    else (q.1.1, (q.1.2.1, (p'.extend (q.1.1, (q.1.2.1 - M.length, q.1.2.2))).2.2))

/-- The core of glued relabellings is glued from their cores. -/
theorem glue_ofMap {φ : X.Bijection X'} {ψ : Y.Bijection Y'} {χ : Z.Bijection Z'}
    (r : Relabelling φ ψ M N) (s : Relabelling ψ χ A A') :
    (ofMap r.toFun : SquareCore M N).glue (ofMap s.toFun : SquareCore A A') =
      ofMap (r.glue s).toFun := by
  funext ⟨q, hq⟩
  simp only [glue, ofMap]
  split_ifs with h
  · rw [extend_of_mem _ ((M.agreeOn_comp_of_le A q h).1.1 hq), r.toFun_glue_left s h]
    rfl
  · have hA : (q.1, (q.2.1 - M.length, q.2.2)) ∈ A.toSurface.carrier := by
      simpa using FramedSurface.mem_translate.1
        ((M.agreeOn_comp_of_gt A q (not_le.1 h)).1.1 hq)
    rw [extend_of_mem _ hA, r.toFun_glue_right s (not_le.1 h)]
    rfl

end SquareCore

end FramedBordism

namespace FramedPoints

open FramedBordism FramedTwoCell

/-- The comparisons of arcs are associative. -/
theorem compCell_assoc {W : FramedPoints} (φ : X.Bijection Y) (ψ : Y.Bijection Z)
    (χ : Z.Bijection W) :
    (α_ (arcsHom φ) (arcsHom ψ) (arcsHom χ)).hom ≫
        arcsHom φ ◁ (compCell ψ χ).hom ≫ (compCell φ (ψ.trans χ)).hom =
      (compCell φ ψ).hom ▷ arcsHom χ ≫ (compCell (φ.trans ψ) χ).hom ≫
        eqToHom (congrArg arcsHom (Bijection.trans_assoc φ ψ χ)) := by
  set a := ((Relabelling.arcs φ).compSheet (Relabelling.arcs ψ)).compSheet (Relabelling.arcs χ)
  set a' := (Relabelling.arcs φ).compSheet ((Relabelling.arcs ψ).compSheet (Relabelling.arcs χ))
  set b := (Relabelling.arcs φ).compSheet (Relabelling.arcs (ψ.trans χ))
  set b' := ((Relabelling.arcs (φ.trans ψ)).compSheet (Relabelling.arcs χ))
  have h := Bijection.trans_assoc φ ψ χ
  rw [show (α_ (arcsHom φ) (arcsHom ψ) (arcsHom χ)).hom =
      eqToHom (FramedBordism.comp_assoc _ _ _) from rfl,
    eqToHom_eq_sheetCell _ (a.cast rfl h) a',
    eqToHom_eq_sheetCell _ ((Relabelling.arcs ((φ.trans ψ).trans χ)).cast rfl h)
      (Relabelling.arcs (φ.trans (ψ.trans χ)))]
  simp only [← whiskerLeftIso_hom, ← whiskerRightIso_hom, ← Iso.trans_hom, compCell_eq]
  rw [whiskerLeft_sheetCell (Relabelling.arcs φ), sheetCell_whiskerRight _ _ (Relabelling.arcs χ)]
  rw [sheetCell_trans (a' := a') (c' := Relabelling.arcs _),
    sheetCell_trans (a' := a.cast rfl h) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := b'.cast rfl h) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := a.cast rfl h) (c' := Relabelling.arcs _)]

/-- The identity is a left unit for the comparisons of arcs. -/
theorem unitCell_compCell_left (φ : X.Bijection Y) :
    (λ_ (arcsHom φ)).hom = (unitCell X).hom ▷ arcsHom φ ≫
      (compCell (Bijection.refl X) φ).hom ≫
        eqToHom (congrArg arcsHom (Bijection.refl_trans φ)) := by
  have h := Bijection.refl_trans φ
  rw [show (λ_ (arcsHom φ)).hom = eqToHom (FramedBordism.id_comp _) from rfl,
    eqToHom_eq_sheetCell _ (((idSheet X).compSheet (Relabelling.arcs φ)).cast rfl h)
      (Relabelling.arcs φ),
    eqToHom_eq_sheetCell _ ((Relabelling.arcs ((Bijection.refl X).trans φ)).cast rfl h)
      (Relabelling.arcs φ)]
  simp only [← whiskerRightIso_hom, ← Iso.trans_hom, unitCell_eq, compCell_eq]
  rw [sheetCell_whiskerRight _ _ (Relabelling.arcs φ), sheetCell_trans
      (a' := (((Relabelling.arcs (Bijection.refl X)).compSheet (Relabelling.arcs φ))).cast rfl h)
      (c' := Relabelling.arcs _),
    sheetCell_trans (a' := ((idSheet X).compSheet (Relabelling.arcs φ)).cast rfl h)
      (c' := Relabelling.arcs _)]

/-- The identity is a right unit for the comparisons of arcs. -/
theorem unitCell_compCell_right (φ : X.Bijection Y) :
    (ρ_ (arcsHom φ)).hom = arcsHom φ ◁ (unitCell Y).hom ≫
      (compCell φ (Bijection.refl Y)).hom ≫
        eqToHom (congrArg arcsHom (Bijection.trans_refl φ)) := by
  have h := Bijection.trans_refl φ
  rw [show (ρ_ (arcsHom φ)).hom = eqToHom (FramedBordism.comp_id _) from rfl,
    eqToHom_eq_sheetCell _ (((Relabelling.arcs φ).compSheet (idSheet Y)).cast rfl h)
      (Relabelling.arcs φ),
    eqToHom_eq_sheetCell _ ((Relabelling.arcs (φ.trans (Bijection.refl Y))).cast rfl h)
      (Relabelling.arcs φ)]
  simp only [← whiskerLeftIso_hom, ← Iso.trans_hom, unitCell_eq, compCell_eq]
  rw [whiskerLeft_sheetCell (Relabelling.arcs φ), sheetCell_trans
      (a' := ((Relabelling.arcs φ).compSheet (Relabelling.arcs (Bijection.refl Y))).cast rfl h)
      (c' := Relabelling.arcs _),
    sheetCell_trans (a' := ((Relabelling.arcs φ).compSheet (idSheet Y)).cast rfl h)
      (c' := Relabelling.arcs _)]

section CellLaws

variable {W : FramedPoints} {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''} {k : Y ⟶ W}
  {k' : Y' ⟶ Z'} {φ : X.Bijection X'} {ψ : Y.Bijection Y'} {φ' : X'.Bijection X''}
  {ψ' : Y'.Bijection Y''} {χ : W.Bijection Z'}

/-- The cell of the identity core is the unitality square. -/
theorem coreCell_id (H : SquareCore.IsOver (Bijection.refl X) (Bijection.refl Y)
    (SquareCore.ofMap id : SquareCore f f)) :
    f ◁ (unitCell Y).hom ≫ (coreCell _ _ _ H).hom = (idNat f).hom ≫ (unitCell X).hom ▷ f :=
  (congrArg (fun c : _ ≅ _ ↦ f ◁ (unitCell Y).hom ≫ c.hom)
    (coreCell_eq H (Relabelling.refl f) rfl)).trans (squareCell_refl f)

/-- The cell of a composite of cores is the pasting of their cells. -/
theorem coreCell_comp {p : SquareCore f g} {q : SquareCore g h} (hp : SquareCore.IsOver φ ψ p)
    (hq : SquareCore.IsOver φ' ψ' q)
    (H : SquareCore.IsOver (φ.trans φ') (ψ.trans ψ') (p.comp q)) :
    f ◁ (compCell ψ ψ').hom ≫ (coreCell _ _ _ H).hom =
      (pasteNat (coreCell φ ψ p hp) (coreCell φ' ψ' q hq)).hom ≫ (compCell φ φ').hom ▷ h := by
  obtain ⟨r, hr⟩ := id hp
  obtain ⟨s, hs⟩ := id hq
  rw [coreCell_eq H (r.trans s) (by rw [hr, hs]; exact SquareCore.comp_ofMap r.isFramedMap.mapsTo),
    coreCell_eq hp r hr, coreCell_eq hq s hs]
  exact squareCell_trans r s

/-- The cell of glued cores is the horizontal pasting of their cells. -/
theorem coreCell_glue {p : SquareCore f g} {q : SquareCore k k'}
    (hp : SquareCore.IsOver φ ψ p) (hq : SquareCore.IsOver ψ χ q)
    (H : SquareCore.IsOver (M := f ≫ k) (N := g ≫ k') φ χ (p.glue q)) :
    (coreCell (f := f ≫ k) (g := g ≫ k') φ χ (p.glue q) H).hom =
      (α_ f k _).hom ≫ f ◁ (coreCell ψ χ q hq).hom ≫ (α_ f _ k').inv ≫
        (coreCell φ ψ p hp).hom ▷ k' ≫ (α_ _ g k').hom := by
  obtain ⟨r, hr⟩ := id hp
  obtain ⟨s, hs⟩ := id hq
  rw [coreCell_eq H (r.glue s) (by rw [hr, hs]; exact SquareCore.glue_ofMap r s),
    coreCell_eq hp r hr, coreCell_eq hq s hs]
  exact squareCell_glue r s

end CellLaws

/-- The companion system of the framed bordism bicategory: bijections of framed points keeping
the bases, the arcs over them, and the cells of relabellings over them. -/
def companions : Companions.{0, 0} FramedPoints where
  Tight := FramedPoints.Bijection
  refl := Bijection.refl
  trans φ ψ := φ.trans ψ
  refl_trans := Bijection.refl_trans
  trans_refl := Bijection.trans_refl
  trans_assoc := Bijection.trans_assoc
  companion φ := arcsHom φ
  unitIso := unitCell
  compIso := compCell
  compIso_assoc := compCell_assoc
  unitIso_left := unitCell_compCell_left
  unitIso_right := unitCell_compCell_right
  Core f g := SquareCore f g
  IsOver φ ψ p := SquareCore.IsOver φ ψ p
  cell φ ψ p h := coreCell φ ψ p h
  idCore f := SquareCore.ofMap id
  isOver_idCore f := ⟨Relabelling.refl f, rfl⟩
  cell_idCore _ := coreCell_id _
  transCore p q := p.comp q
  isOver_transCore := by
    rintro _ _ _ _ _ _ f g h φ ψ φ' ψ' p q ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r.trans s, SquareCore.comp_ofMap r.isFramedMap.mapsTo⟩
  cell_transCore hp hq := coreCell_comp hp hq _
  glueCore p q := p.glue q
  isOver_glueCore := by
    rintro _ _ _ _ _ _ f g f' g' φ ψ χ p q ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r.glue s, SquareCore.glue_ofMap r s⟩
  cell_glueCore hp hq := coreCell_glue hp hq _
  unitCore _ _ φ := SquareCore.ofMap (Relabelling.idPoints φ).toFun
  isOver_unitCore φ := ⟨Relabelling.idPoints φ, rfl⟩
  cell_unitCore φ :=
    (congrArg Iso.hom (coreCell_eq _ (Relabelling.idPoints φ) rfl)).trans (squareCell_idPoints φ)

end FramedPoints

end CobordismLow

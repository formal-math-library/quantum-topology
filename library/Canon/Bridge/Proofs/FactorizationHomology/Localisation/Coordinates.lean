/-
Coordinates of morphisms of functors on disks read at smaller objects.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.Families.Squares
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport

/-!
# Coordinates of morphisms

Let the values of a functor on disks at objects `X'` and `Y'` be identified with categories, and
let functors out of the values at `X` and `Y` be read at morphisms `p : X ⟶ X'` and `q : Y ⟶ Y'`.
A morphism `a : X ⟶ Y` with `a ≫ q = p ≫ b` then acts in these coordinates as `b` does.

* `DiskFunctor.coordinate`, `DiskFunctor.coordinate_app`: the comparison.
* `DiskFunctor.coordinate_comp`: it is compatible with composition.
* `DiskFunctor.coordinateLeg`, `DiskFunctor.coordinateLeg_natural`: a leg of a cocone in these
  coordinates.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe w vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{w, w + 1} hC P)
  {X Y Z X' Y' Z' : {D : C // P D}} {A B T : Type (w + 1)} [Category.{w} A] [Category.{w} B]
  [Category.{w} T] {eX : F.obj X' ⥤ A} {iX : A ⥤ F.obj X'} (hX : eX ⋙ iX = 𝟭 (F.obj X'))
  {eY : F.obj Y' ⥤ B} {iY : B ⥤ F.obj Y'} (hY : eY ⋙ iY = 𝟭 (F.obj Y'))
  {eZ : F.obj Z' ⥤ T} {qX : F.obj X ⥤ A} {qY : F.obj Y ⥤ B} {qZ : F.obj Z ⥤ T}

/-- The functor of a morphism on identified values. -/
abbrev readMap (iX : A ⥤ F.obj X') (eY : F.obj Y' ⥤ B) (b : X'.1 ⟶ Y'.1) : A ⥤ B :=
  (iX ⋙ (F.map X' Y').obj ⟨b⟩) ⋙ eY

/-- The comparison of a composite on identified values. -/
def readComp (b : X'.1 ⟶ Y'.1) (b' : Y'.1 ⟶ Z'.1) (d : X'.1 ⟶ Z'.1) (hd : b ≫ b' = d) :
    F.readMap iX eZ d ≅ F.readMap iX eY b ⋙ F.readMap iY eZ b' :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft iX (F.mapComp b b' d hd)) eZ ≪≫
    eqToIso (congrArg (fun Φ => ((iX ⋙ (F.map X' Y').obj ⟨b⟩) ⋙ Φ) ⋙
      (F.map Y' Z').obj ⟨b'⟩ ⋙ eZ) hY.symm)

variable {p : X.1 ⟶ X'.1} {q : Y.1 ⟶ Y'.1} {r : Z.1 ⟶ Z'.1}
  (πX : (F.map X X').obj ⟨p⟩ ⋙ eX ≅ qX) (πY : (F.map Y Y').obj ⟨q⟩ ⋙ eY ≅ qY)
  (πZ : (F.map Z Z').obj ⟨r⟩ ⋙ eZ ≅ qZ)

/-- A morphism in the coordinates read at the smaller objects. -/
def coordinate (a : X.1 ⟶ Y.1) (b : X'.1 ⟶ Y'.1) (w : a ≫ q = p ≫ b) :
    (F.map X Y).obj ⟨a⟩ ⋙ qY ≅ qX ⋙ F.readMap iX eY b :=
  Functor.isoWhiskerLeft ((F.map X Y).obj ⟨a⟩) πY.symm ≪≫
    Functor.isoWhiskerRight (F.square a q p b w) eY ≪≫
      eqToIso (congrArg (fun Φ => (((F.map X X').obj ⟨p⟩ ⋙ Φ) ⋙ (F.map X' Y').obj ⟨b⟩) ⋙ eY)
        hX.symm) ≪≫
        Functor.isoWhiskerRight πX (F.readMap iX eY b)

theorem coordinate_app (a : X.1 ⟶ Y.1) (b : X'.1 ⟶ Y'.1) (w : a ≫ q = p ≫ b) (x : F.obj X) :
    (F.coordinate hX πX πY a b w).hom.app x =
      πY.inv.app (((F.map X Y).obj ⟨a⟩).obj x) ≫ eY.map ((F.square a q p b w).hom.app x) ≫
        eqToHom (congrArg (fun z => eY.obj (((F.map X' Y').obj ⟨b⟩).obj z))
          (obj_of_comp_eq_id hX (((F.map X X').obj ⟨p⟩).obj x)).symm) ≫
          (F.readMap iX eY b).map (πX.hom.app x) := by
  refine congrArg (fun t => _ ≫ _ ≫ t ≫ _) ?_
  exact PathCocone.app_eqToIso _ x

/-- Coordinates are compatible with composition. -/
theorem coordinate_comp (a : X.1 ⟶ Y.1) (a' : Y.1 ⟶ Z.1) (c : X.1 ⟶ Z.1) (hc : a ≫ a' = c)
    (b : X'.1 ⟶ Y'.1) (b' : Y'.1 ⟶ Z'.1) (d : X'.1 ⟶ Z'.1) (hd : b ≫ b' = d)
    (w : a ≫ q = p ≫ b) (w' : a' ≫ r = q ≫ b') (w'' : c ≫ r = p ≫ d) (x : F.obj X) :
    qZ.map ((F.mapComp a a' c hc).hom.app x) ≫
        (F.coordinate hY πY πZ a' b' w').hom.app (((F.map X Y).obj ⟨a⟩).obj x) ≫
          (F.readMap iY eZ b').map ((F.coordinate hX πX πY a b w).hom.app x) =
      (F.coordinate hX πX πZ c d w'').hom.app x ≫
        (F.readComp (iX := iX) (eZ := eZ) hY b b' d hd).hom.app (qX.obj x) := by
  have h₁ := congrArg eZ.map (F.square_paste a a' c hc b b' d hd p q r w w' w'' x)
  have h₂ := πZ.inv.naturality ((F.mapComp a a' c hc).hom.app x)
  have h₃ := (F.readComp (iX := iX) (eY := eY) (eZ := eZ) hY b b' d hd).hom.naturality
    (πX.hom.app x)
  have h₄ : (F.readComp (iX := iX) (eY := eY) (eZ := eZ) hY b b' d hd).hom.app
      (eX.obj (((F.map X X').obj ⟨p⟩).obj x)) =
        eZ.map ((F.mapComp b b' d hd).hom.app
          (iX.obj (eX.obj (((F.map X X').obj ⟨p⟩).obj x)))) ≫
        eqToHom (congrArg (fun z => eZ.obj (((F.map Y' Z').obj ⟨b'⟩).obj z))
          (obj_of_comp_eq_id hY _).symm) :=
    congrArg (eZ.map _ ≫ ·) (PathCocone.app_eqToIso _ _)
  rw [coordinate_app, coordinate_app, coordinate_app]
  simp only [Functor.comp_map] at h₂ h₃
  simp only [Functor.map_comp, Category.assoc] at h₁ ⊢
  rw [← Functor.map_comp_assoc (F.readMap iY eZ b') (πY.hom.app _), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id]
  erw [reassoc_of% h₂, Category.id_comp, h₃, h₄,
    app_of_eq (F.mapComp b b' d hd).hom (obj_of_comp_eq_id hX (((F.map X X').obj ⟨p⟩).obj x))]
  simp [map_of_comp_eq_id hY, eqToHom_map, reassoc_of% h₁]

variable {M : C} {E : Type (w + 1)} [Category.{w} E] (G : F.SliceCocone M E)
  {σX : A ⥤ E} {σY : B ⥤ E} {fX : X'.1 ⟶ M} {fY : Y'.1 ⟶ M}
  (ιX : G.leg X' fX ≅ eX ⋙ σX) (ιY : G.leg Y' fY ≅ eY ⋙ σY)

/-- A leg in the coordinates read at the smaller object, from the leg there. -/
def coordinateLeg (f : X.1 ⟶ M) (hf : p ≫ fX = f) : G.leg X f ≅ qX ⋙ σX :=
  G.cell p fX f hf ≪≫ Functor.isoWhiskerLeft ((F.map X X').obj ⟨p⟩) ιX ≪≫
    Functor.isoWhiskerRight πX σX

/-- Legs in coordinates are compatible with the cells, when the smaller legs are. -/
theorem coordinateLeg_natural (a : X.1 ⟶ Y.1) (b : X'.1 ⟶ Y'.1) (w : a ≫ q = p ≫ b)
    (f : X.1 ⟶ M) (f' : Y.1 ⟶ M) (hf : p ≫ fX = f) (hf' : q ≫ fY = f') (ha : a ≫ f' = f)
    (hb : b ≫ fY = fX) (ν : σX ⟶ F.readMap iX eY b ⋙ σY)
    (hν : ∀ z, (G.cell b fY fX hb).hom.app z ≫ ιY.hom.app _ ≫
        σY.map (eqToHom (congrArg (fun u => eY.obj (((F.map X' Y').obj ⟨b⟩).obj u))
          (obj_of_comp_eq_id hX z).symm)) = ιX.hom.app z ≫ ν.app (eX.obj z))
    (x : F.obj X) :
    (G.cell a f' f ha).hom.app x ≫
        (F.coordinateLeg πY G ιY f' hf').hom.app (((F.map X Y).obj ⟨a⟩).obj x) ≫
          σY.map ((F.coordinate hX πX πY a b w).hom.app x) =
      (F.coordinateLeg πX G ιX f hf).hom.app x ≫ ν.app (qX.obj x) := by
  have hf'' : (a ≫ q) ≫ fY = f := by rw [Category.assoc, hf', ha]
  have h₁ := G.cell_comp a q (a ≫ q) fY f' f rfl hf' ha hf'' x
  have h₂ := G.cell_comp p b (a ≫ q) fY fX f w.symm hb hf hf'' x
  have h₃ := ιY.hom.naturality ((F.square a q p b w).hom.app x)
  have h₄ := ν.naturality (πX.hom.app x)
  have h₅ := hν (((F.map X X').obj ⟨p⟩).obj x)
  rw [coordinate_app]
  simp only [coordinateLeg, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Category.assoc]
  simp only [Functor.comp_map] at h₃ h₄
  rw [← Functor.map_comp_assoc σY (πY.hom.app _), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp, ← reassoc_of% h₃, reassoc_of% h₁, ← Functor.map_comp_assoc]
  rw [square_app, Iso.hom_inv_id_app_assoc]
  erw [← reassoc_of% h₂, reassoc_of% h₅, h₄]
  rfl

end FactorizationHomology.Bridge.DiskFunctor

end

/-
The extension to all families of surfaces agrees with the data at families of unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.AssembleCells
import Canon.Bridge.Proofs.FactorizationHomology.Families.ExtensionProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlanesComparison

/-!
# Agreement of the extension on families of planes

Between families of unions of planes the values of the extension are those of the data, so an
agreement of the data with data on families of planes is one of the extension.

* `FamPseudo.extension_valAt`, `FamPseudo.extension_compAt`: values and comparisons.
* `FamPseudo.PlanesAgreement.extend`, `exists_isInert_extend`: agreement and identifications at
  projections.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve Surface

universe w

namespace FamPseudo

section General

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}
  {W : FamPseudo k U hC P} {X Y Z : FamIn U hC P} {Φ Ψ Ω : PrOp.Fam.{w} k}

theorem Frame.valAt_obj_heq (hX : W.obj X = Φ) (hY : W.obj Y = Ψ)
    (f : FundamentalGroupoid (X.1 ⟶ Y.1)) :
    HEq ((Frame.valAt hX hY).obj f) ((W.val X Y).obj f) := by
  subst hX hY
  rfl

theorem Frame.valAt_map_heq (hX : W.obj X = Φ) (hY : W.obj Y = Ψ)
    {f g : FundamentalGroupoid (X.1 ⟶ Y.1)} (c : f ⟶ g) :
    HEq ((Frame.valAt hX hY).map c) ((W.val X Y).map c) := by
  subst hX hY
  rfl

theorem Frame.compAt_heq (hX : W.obj X = Φ) (hY : W.obj Y = Ψ) (hZ : W.obj Z = Ω)
    (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) : HEq (Frame.compAt hX hY hZ f g) (W.comp f g) := by
  subst hX hY hZ
  rfl

end General

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)

/-- A family of unions of planes, among all families. -/
abbrev extFam (X : DiskFam.{w}) :
    FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) fun _ => True :=
  ⟨X.1, fun _ => trivial⟩

/-- Between families of unions of planes the values of the extension are those of the data. -/
theorem extension_valAt {X Y : DiskFam.{w}} {Φ Ψ : PrOp.Fam.{w} k}
    (hX : (extension hV).toFamPseudo.obj (extFam X) = Φ)
    (hY : (extension hV).toFamPseudo.obj (extFam Y) = Ψ) (hX' : V.obj X = Φ) (hY' : V.obj Y = Ψ) :
    Frame.valAt hX hY = Frame.valAt hX' hY' := by
  refine _root_.CategoryTheory.Functor.hext (fun f => eq_of_heq ((Frame.valAt_obj_heq hX hY f).trans
    ((FamPseudoOn.step_hom_heq (V := V.toOn) (Large := IsLargeSurface.{w + 1, w})
      (fun {_ _} => isLargeSurface_of_hom) (D := wideOf X) (D' := wideOf Y) _ _
      (pickIndex_extPick hV (wideOf X)) (pickIndex_extPick hV (wideOf Y))
      (f := wideHom f.as) (f' := wideHom f.as) HEq.rfl).trans
        (Frame.valAt_obj_heq hX' hY' f).symm))) fun f g c => ?_
  refine (Frame.valAt_map_heq hX hY c).trans ((FamPseudoOn.classCell_heq (V := V.toOn)
    (Large := IsLargeSurface.{w + 1, w})
    (fun {_ _} => isLargeSurface_of_hom) (D := wideOf X) (D' := wideOf Y) _ _
    (pickIndex_extPick hV (wideOf X)) (pickIndex_extPick hV (wideOf Y))
    (f := wideHom f.as) (g := wideHom g.as) (f' := wideHom f.as) (g' := wideHom g.as)
    (Path.Homotopic.Quotient.map c (inAllClass (extFam X) (extFam Y)))
    (Path.Homotopic.Quotient.map c (inAllClass (extFam X) (extFam Y)))
    HEq.rfl HEq.rfl HEq.rfl).trans (HEq.trans (heq_of_eq ?_)
      (Frame.valAt_map_heq hX' hY' c).symm))
  change (V.val X Y).map _ = _
  exact congrArg (V.val X Y).map (map_val_inAllClass c)
where
  map_val_inAllClass {X Y : DiskFam.{w}} {f g : X.1 ⟶ Y.1} (c : Path.Homotopic.Quotient f g) :
      (c.map (inAllClass (extFam X) (extFam Y))).map
        ⟨Subtype.val, continuous_induced_dom⟩ = c := by
    induction c using Quotient.ind with | _ γ =>
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- Between families of unions of planes the comparisons of the extension are those of the
data. -/
theorem extension_compAt {X Y Z : DiskFam.{w}} {Φ Ψ Ω : PrOp.Fam.{w} k}
    (hX : (extension hV).toFamPseudo.obj (extFam X) = Φ)
    (hY : (extension hV).toFamPseudo.obj (extFam Y) = Ψ)
    (hZ : (extension hV).toFamPseudo.obj (extFam Z) = Ω)
    (hX' : V.obj X = Φ) (hY' : V.obj Y = Ψ) (hZ' : V.obj Z = Ω) (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    HEq (Frame.compAt hX hY hZ f g) (Frame.compAt hX' hY' hZ' f g) :=
  (Frame.compAt_heq hX hY hZ f g).trans ((FamPseudoOn.compCell_heq (V := V.toOn)
    (Large := IsLargeSurface.{w + 1, w})
    (fun {_ _} => isLargeSurface_of_hom) (D := wideOf X) (D' := wideOf Y) (D'' := wideOf Z) _ _ _
    (pickIndex_extPick hV (wideOf X)) (pickIndex_extPick hV (wideOf Y))
    (pickIndex_extPick hV (wideOf Z)) (f := wideHom f) (g := wideHom g) (f' := wideHom f)
    (g' := wideHom g) HEq.rfl HEq.rfl (FamPseudoOn.index_stepHom_comp (fun {_ _} =>
      isLargeSurface_of_hom) (extValue V) (extPick hV) (X := (wideOf X).1) (Y := (wideOf Y).1)
        (Z := (wideOf Z).1) (wideHom f) (wideHom g))).trans (Frame.compAt_heq hX' hY' hZ' f g).symm)

variable {A : Pr.{w, w, w+1} k} {Vp : PlanesPseudo A}
  {hA : V.HasValue (Surface.plane.{w + 1} false) A}

/-- The category of the plane in the extension. -/
theorem hasValue_extension (hA : V.HasValue (Surface.plane.{w + 1} false) A) :
    (extension hV).toFamPseudo.HasValue (Surface.plane.{w + 1} false) A :=
  ⟨trivial, (extension_value hV hA.mem).trans hA.value_eq⟩

theorem val_planesFrame_extension (hA : V.HasValue (Surface.plane.{w + 1} false) A) (m n : ℕ) :
    Frame.val (Frame.planesFrame (hasValue_extension hV hA) m)
        (Frame.planesFrame (hasValue_extension hV hA) n) =
      Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n) :=
  extension_valAt hV (X := ⟨Disk2Op.planes.{w + 1} m, fun _ => hA.mem⟩)
    (Y := ⟨Disk2Op.planes.{w + 1} n, fun _ => hA.mem⟩) _ _ _ _

/-- An agreement of the data on families of planes is one of the extension. -/
def PlanesAgreement.extend (K : V.PlanesAgreement Vp hA) :
    (extension hV).toFamPseudo.PlanesAgreement Vp (hasValue_extension hV hA) where
  cell {m n} f :=
    eqToHom (congrArg (fun F => F.obj ⟨f⟩) (val_planesFrame_extension hV hA m n)) ≫ K.cell f
  cell_natural {m n f f'} c := by
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (K.cell_natural c)).trans (Category.assoc _ _ _).symm)
    exact map_eqToHom (val_planesFrame_extension hV hA m n) (X := ⟨f⟩) (Y := ⟨f'⟩) c (K.cell f')
  cell_comp {l m n} f g := by
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (K.cell_comp f g)).trans (Category.assoc _ _ _).symm)
    exact comp_eqToHom _ _ _ (extension_compAt hV
      (X := ⟨Disk2Op.planes.{w + 1} l, fun _ => hA.mem⟩)
      (Y := ⟨Disk2Op.planes.{w + 1} m, fun _ => hA.mem⟩)
      (Z := ⟨Disk2Op.planes.{w + 1} n, fun _ => hA.mem⟩) _ _ _ _ _ _ f g) (K.cell f) (K.cell g)
where
  map_eqToHom {J T : Type _} [Category J] [Category T] {F G : J ⥤ T} (e : F = G) {X Y : J}
      (c : X ⟶ Y) {b : T} (x : G.obj Y ⟶ b) :
      F.map c ≫ eqToHom (congrArg (fun H => H.obj Y) e) ≫ x =
        eqToHom (congrArg (fun H => H.obj X) e) ≫ G.map c ≫ x := by
    subst e
    simp
  comp_eqToHom {X Y Z : PrOp.Fam.{w} k} {p p' : X ⟶ Z} {a a' r : X ⟶ Y} {b b' s : Y ⟶ Z}
      (hp : p = p') (ha : a = a') (hb : b = b') {u : p ⟶ a ≫ b} {u' : p' ⟶ a' ≫ b'}
      (h : HEq u u') (x : a' ⟶ r) (y : b' ⟶ s) :
      u ≫ hcomp (eqToHom ha ≫ x) (eqToHom hb ≫ y) = eqToHom hp ≫ u' ≫ hcomp x y := by
    subst hp ha hb
    obtain rfl := eq_of_heq h
    simp

variable {hV}

/-- The extension has identifications at all projections that are given ones at the families of
planes. -/
theorem PlanesAgreement.exists_isInert_extend (K : V.PlanesAgreement Vp hA)
    (pick : ∀ (n : ℕ) (j : Fin n), (Vp.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶
      Hom.proj (planesPower A n) j) :
    ∃ ι : (extension hV).toFamPseudo.InertIso, (K.extend hV).IsInert ι pick := by
  have hA' := hasValue_extension hV hA
  obtain ⟨ι, hι⟩ := exists_inertIso hA'.mem hA'.value_eq
    (nonempty_cell_extension_inertHom hV) fun n j =>
      (K.extend hV).cell (inertHom (Disk2Op.planes.{w + 1} n) j) ≫ pick n j
  exact ⟨ι, fun n j => Reading.ext' rfl rfl ((Category.comp_id _).trans
    ((hι n j).trans (Category.id_comp _).symm))⟩

end FamPseudo

end FactorizationHomology.Bridge

end

/-
The dewhiskers and the switch at every composable cell.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.DewhiskerCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchWhiskerRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Dewhiskers and switch on the category of sectors

For the chosen presentations the dewhiskers and the switch are families over composable sectors
and defects. They lie over identities and are natural for whiskers and vertical composition of
morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.Choices.dewhiskerRightIso`,
  `FieldTheoryResults.ConformalNets.Choices.dewhiskerLeftIso`,
  `FieldTheoryResults.ConformalNets.Choices.switchCellIso`: the families.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.dewhiskerRightIso_natural`,
  `FieldTheoryResults.ConformalNets.Choices.dewhiskerLeftIso_natural`,
  `FieldTheoryResults.ConformalNets.Choices.switchCellIso_natural`: they are natural.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets.Choices

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

variable (C : Choices)

/-- **The right dewhisker at two sectors and a defect.** -/
def dewhiskerRightIso : ∀ (h k : SectorObj) (Y : DefectObj)
    (e : lowerFunctor.obj h = upperFunctor.obj k) (eY : h.tgt = Y.src) (eY₂ : k.tgt = Y.src)
    (eV : (C.op.vertObj e).tgt = Y.src)
    (eW : lowerFunctor.obj (C.op.whiskerRightObj h Y eY) =
      upperFunctor.obj (C.op.whiskerRightObj k Y eY₂)),
    C.op.whiskerRightObj (C.op.vertObj e) Y eV ≅ C.op.vertObj eW
  | ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, ⟨_, _, E⟩, rfl, rfl, _, _, _ =>
    Operations.dewhiskerRight H K (C.presentation _ E)

/-- It lies over identities. -/
theorem dewhiskerRightIso_boundary : ∀ (h k : SectorObj) (Y : DefectObj)
    (e : lowerFunctor.obj h = upperFunctor.obj k) (eY : h.tgt = Y.src) (eY₂ : k.tgt = Y.src)
    (eV : (C.op.vertObj e).tgt = Y.src)
    (eW : lowerFunctor.obj (C.op.whiskerRightObj h Y eY) =
      upperFunctor.obj (C.op.whiskerRightObj k Y eY₂)),
    IsEqToHom (upperFunctor.map (C.dewhiskerRightIso h k Y e eY eY₂ eV eW).hom) ∧
      IsEqToHom (lowerFunctor.map (C.dewhiskerRightIso h k Y e eY eY₂ eV eW).hom)
  | ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, ⟨_, _, E⟩, rfl, rfl, _, _, _ =>
    ⟨⟨rfl, (Operations.dewhiskerRight_boundary H K (C.presentation _ E)).1⟩,
      ⟨rfl, (Operations.dewhiskerRight_boundary H K (C.presentation _ E)).2⟩⟩

/-- **The left dewhisker at a defect and two sectors.** -/
def dewhiskerLeftIso : ∀ (Y : DefectObj) (h k : SectorObj)
    (e : lowerFunctor.obj h = upperFunctor.obj k) (eY : Y.tgt = h.src) (eY₂ : Y.tgt = k.src)
    (eV : Y.tgt = (C.op.vertObj e).src)
    (eW : lowerFunctor.obj (C.op.whiskerLeftObj Y h eY) =
      upperFunctor.obj (C.op.whiskerLeftObj Y k eY₂)),
    C.op.whiskerLeftObj Y (C.op.vertObj e) eV ≅ C.op.vertObj eW
  | ⟨_, _, D⟩, ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, rfl, rfl, _, _, _ =>
    Operations.dewhiskerLeft H K (C.presentation D _)

/-- It lies over identities. -/
theorem dewhiskerLeftIso_boundary : ∀ (Y : DefectObj) (h k : SectorObj)
    (e : lowerFunctor.obj h = upperFunctor.obj k) (eY : Y.tgt = h.src) (eY₂ : Y.tgt = k.src)
    (eV : Y.tgt = (C.op.vertObj e).src)
    (eW : lowerFunctor.obj (C.op.whiskerLeftObj Y h eY) =
      upperFunctor.obj (C.op.whiskerLeftObj Y k eY₂)),
    IsEqToHom (upperFunctor.map (C.dewhiskerLeftIso Y h k e eY eY₂ eV eW).hom) ∧
      IsEqToHom (lowerFunctor.map (C.dewhiskerLeftIso Y h k e eY eY₂ eV eW).hom)
  | ⟨_, _, D⟩, ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, rfl, rfl, _, _, _ =>
    ⟨⟨rfl, (Operations.dewhiskerLeft_boundary H K (C.presentation D _)).1⟩,
      ⟨rfl, (Operations.dewhiskerLeft_boundary H K (C.presentation D _)).2⟩⟩

/-- **The switch at two sectors side by side.** -/
def switchCellIso : ∀ (h k : SectorObj) (e : h.tgt = k.src)
    (e₁ : lowerFunctor.obj (C.op.whiskerRightObj h (upperFunctor.obj k) e) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h) k e))
    (e₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h) k e) =
      upperFunctor.obj (C.op.whiskerRightObj h (lowerFunctor.obj k) e)),
    C.op.vertObj e₁ ≅ C.op.vertObj e₂
  | ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, rfl, _, _ =>
    Operations.switchIso H K (C.presentation _ _) (C.presentation _ _)

/-- It lies over identities. -/
theorem switchCellIso_boundary : ∀ (h k : SectorObj) (e : h.tgt = k.src)
    (e₁ : lowerFunctor.obj (C.op.whiskerRightObj h (upperFunctor.obj k) e) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h) k e))
    (e₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h) k e) =
      upperFunctor.obj (C.op.whiskerRightObj h (lowerFunctor.obj k) e)),
    IsEqToHom (upperFunctor.map (C.switchCellIso h k e e₁ e₂).hom) ∧
      IsEqToHom (lowerFunctor.map (C.switchCellIso h k e e₁ e₂).hom)
  | ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, rfl, _, _ =>
    ⟨⟨rfl, (Operations.switchIso_boundary H K (C.presentation _ _) (C.presentation _ _)).1⟩,
      ⟨rfl, (Operations.switchIso_boundary H K (C.presentation _ _) (C.presentation _ _)).2⟩⟩

/-- **The right dewhisker is natural.** -/
theorem dewhiskerRightIso_natural {h k h' k' : SectorObj} {Y Y' : DefectObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (eY : h.tgt = Y.src) (eY' : h'.tgt = Y'.src) (eY₂ : k.tgt = Y.src) (eY₂' : k'.tgt = Y'.src)
    (eV : (C.op.vertObj e).tgt = Y.src) (eV' : (C.op.vertObj e').tgt = Y'.src)
    (eW : lowerFunctor.obj (C.op.whiskerRightObj h Y eY) =
      upperFunctor.obj (C.op.whiskerRightObj k Y eY₂))
    (eW' : lowerFunctor.obj (C.op.whiskerRightObj h' Y' eY') =
      upperFunctor.obj (C.op.whiskerRightObj k' Y' eY₂'))
    (f : h ⟶ h') (g : k ⟶ k') (m : Y ⟶ Y')
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g)
    (wY : f.tgt ≫ eqToHom eY' = eqToHom eY ≫ m.src)
    (wY₂ : g.tgt ≫ eqToHom eY₂' = eqToHom eY₂ ≫ m.src)
    (wV : SectorHom.tgt (C.op.vertMap e e' f g w) ≫ eqToHom eV' = eqToHom eV ≫ m.src)
    (wW : lowerFunctor.map (C.op.whiskerRightMap eY eY' f m wY) ≫ eqToHom eW' =
      eqToHom eW ≫ upperFunctor.map (C.op.whiskerRightMap eY₂ eY₂' g m wY₂)) :
    C.op.whiskerRightMap eV eV' (C.op.vertMap e e' f g w) m wV ≫
        (C.dewhiskerRightIso h' k' Y' e' eY' eY₂' eV' eW').hom =
      (C.dewhiskerRightIso h k Y e eY eY₂ eV eW).hom ≫
        C.op.vertMap eW eW' (C.op.whiskerRightMap eY eY' f m wY)
          (C.op.whiskerRightMap eY₂ eY₂' g m wY₂) wW := by
  obtain ⟨A, B, D, D₂, H⟩ := h
  obtain ⟨A₀, B₀, E₀, D₃, K⟩ := k
  obtain ⟨B₁, N, E⟩ := Y
  obtain ⟨A', B', D', D₂', H'⟩ := h'
  obtain ⟨A₀', B₀', E₀', D₃', K'⟩ := k'
  obtain ⟨B₁', N', E'⟩ := Y'
  cases e
  cases e'
  cases eY
  cases eY'
  obtain ⟨u, l, v⟩ := C.op.vertMap_spec (H := H) (K := K) (H' := H') (K' := K') f g w
  obtain ⟨u', l', v'⟩ := C.op.vertMap_spec (H := C.op.whiskerRight H E)
    (K := C.op.whiskerRight K E) (H' := C.op.whiskerRight H' E') (K' := C.op.whiskerRight K' E')
    _ _ wW
  exact C.dewhiskerRight_whiskerMaps (H := H) (H' := K) (Ht := H') (Ht' := K') (E := E)
    (Et := E') (f := f) (f' := g) ((Category.comp_id _).symm.trans
    (w.trans (Category.id_comp _))) u l v m wY wY₂ wV u' l' v'

/-- **The left dewhisker is natural.** -/
theorem dewhiskerLeftIso_natural {h k h' k' : SectorObj} {Y Y' : DefectObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (eY : Y.tgt = h.src) (eY' : Y'.tgt = h'.src) (eY₂ : Y.tgt = k.src) (eY₂' : Y'.tgt = k'.src)
    (eV : Y.tgt = (C.op.vertObj e).src) (eV' : Y'.tgt = (C.op.vertObj e').src)
    (eW : lowerFunctor.obj (C.op.whiskerLeftObj Y h eY) =
      upperFunctor.obj (C.op.whiskerLeftObj Y k eY₂))
    (eW' : lowerFunctor.obj (C.op.whiskerLeftObj Y' h' eY') =
      upperFunctor.obj (C.op.whiskerLeftObj Y' k' eY₂'))
    (m : Y ⟶ Y') (f : h ⟶ h') (g : k ⟶ k')
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g)
    (wY : m.tgt ≫ eqToHom eY' = eqToHom eY ≫ f.src)
    (wY₂ : m.tgt ≫ eqToHom eY₂' = eqToHom eY₂ ≫ g.src)
    (wV : m.tgt ≫ eqToHom eV' = eqToHom eV ≫ SectorHom.src (C.op.vertMap e e' f g w))
    (wW : lowerFunctor.map (C.op.whiskerLeftMap eY eY' m f wY) ≫ eqToHom eW' =
      eqToHom eW ≫ upperFunctor.map (C.op.whiskerLeftMap eY₂ eY₂' m g wY₂)) :
    C.op.whiskerLeftMap eV eV' m (C.op.vertMap e e' f g w) wV ≫
        (C.dewhiskerLeftIso Y' h' k' e' eY' eY₂' eV' eW').hom =
      (C.dewhiskerLeftIso Y h k e eY eY₂ eV eW).hom ≫
        C.op.vertMap eW eW' (C.op.whiskerLeftMap eY eY' m f wY)
          (C.op.whiskerLeftMap eY₂ eY₂' m g wY₂) wW := by
  obtain ⟨B, N, E, E₂, L⟩ := h
  obtain ⟨B₀, N₀, E₀, E₃, K⟩ := k
  obtain ⟨A, B₁, D⟩ := Y
  obtain ⟨B', N', E', E₂', L'⟩ := h'
  obtain ⟨B₀', N₀', E₀', E₃', K'⟩ := k'
  obtain ⟨A', B₁', D'⟩ := Y'
  cases e
  cases e'
  cases eY
  cases eY'
  obtain ⟨u, l, v⟩ := C.op.vertMap_spec (H := L) (K := K) (H' := L') (K' := K') f g w
  obtain ⟨u', l', v'⟩ := C.op.vertMap_spec (H := C.op.whiskerLeft D L)
    (K := C.op.whiskerLeft D K) (H' := C.op.whiskerLeft D' L') (K' := C.op.whiskerLeft D' K')
    _ _ wW
  exact C.dewhiskerLeft_whiskerMaps (L := L) (L' := K) (Lt := L') (Lt' := K') (D := D)
    (Dt := D') (g := f) (g' := g) ((Category.comp_id _).symm.trans
    (w.trans (Category.id_comp _))) u l v m wY wY₂ wV u' l' v'

/-- **The switch is natural.** -/
theorem switchCellIso_natural {h k h' k' : SectorObj} (e : h.tgt = k.src) (e' : h'.tgt = k'.src)
    (e₁ : lowerFunctor.obj (C.op.whiskerRightObj h (upperFunctor.obj k) e) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h) k e))
    (e₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h) k e) =
      upperFunctor.obj (C.op.whiskerRightObj h (lowerFunctor.obj k) e))
    (e₁' : lowerFunctor.obj (C.op.whiskerRightObj h' (upperFunctor.obj k') e') =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h') k' e'))
    (e₂' : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h') k' e') =
      upperFunctor.obj (C.op.whiskerRightObj h' (lowerFunctor.obj k') e'))
    (f : h ⟶ h') (g : k ⟶ k') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w₁ : lowerFunctor.map (C.op.whiskerRightMap e e' f (upperFunctor.map g) w) ≫ eqToHom e₁' =
      eqToHom e₁ ≫ upperFunctor.map (C.op.whiskerLeftMap e e' (lowerFunctor.map f) g w))
    (w₂ : lowerFunctor.map (C.op.whiskerLeftMap e e' (upperFunctor.map f) g w) ≫ eqToHom e₂' =
      eqToHom e₂ ≫ upperFunctor.map (C.op.whiskerRightMap e e' f (lowerFunctor.map g) w)) :
    C.op.vertMap e₁ e₁' (C.op.whiskerRightMap e e' f (upperFunctor.map g) w)
          (C.op.whiskerLeftMap e e' (lowerFunctor.map f) g w) w₁ ≫
        (C.switchCellIso h' k' e' e₁' e₂').hom =
      (C.switchCellIso h k e e₁ e₂).hom ≫
        C.op.vertMap e₂ e₂' (C.op.whiskerLeftMap e e' (upperFunctor.map f) g w)
          (C.op.whiskerRightMap e e' f (lowerFunctor.map g) w) w₂ := by
  obtain ⟨A, B, D, D₂, H⟩ := h
  obtain ⟨B₀, N, E, E₂, L⟩ := k
  obtain ⟨A', B', D', D₂', H'⟩ := h'
  obtain ⟨B₀', N', E', E₂', L'⟩ := k'
  cases e
  cases e'
  obtain ⟨u, l, v⟩ := C.op.vertMap_spec (H := C.op.whiskerRight H E)
    (K := C.op.whiskerLeft D₂ L) (H' := C.op.whiskerRight H' E')
    (K' := C.op.whiskerLeft D₂' L') _ _ w₁
  obtain ⟨u', l', v'⟩ := C.op.vertMap_spec (H := C.op.whiskerLeft D L)
    (K := C.op.whiskerRight H E₂) (H' := C.op.whiskerLeft D' L')
    (K' := C.op.whiskerRight H' E₂') _ _ w₂
  exact C.switchIso_whiskerMaps f g w u l u' l' v v'

end FieldTheoryResults.ConformalNets.Choices

end

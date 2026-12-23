/-
The halves of a value on image rows, carried back along a section.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowSection

/-!
# Halves at image rows along sections

Let `c` be a section of a map of targets `ψ` and let values on two image rows, at image pins, be
cells `u` and `ε` beside an invertible boundary, as the halves of a cut boundary are. Then `ψ`
carries them to values on the rows themselves which are, in the same way, the images of `u` and
`ε` beside an invertible boundary. At constants and the evaluation at a parameter these are the
halves of a family at the parameter.

## Main results

* `FusionFieldTheory.Extension.targetHom_halves`: halves go to halves under maps of targets.
* `FusionFieldTheory.Extension.exists_halves_section`: **the halves back along a section.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe w

section Images

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} (T : C ⟶ C') {m : SegalGamma}
  {e x y : LabelBicat hC m} {e' x' y' : LabelBicat hC' m}
  (he : (targetMap hC hC' T m).obj e = e') (hx : (targetMap hC hC' T m).obj x = x')
  (hy : (targetMap hC hC' T m).obj y = y')

/-- **Halves under maps of targets.** A cell beside a boundary and a cell closing the second row
go to such cells beside the image, on the named images of the rows. -/
theorem targetHom_halves {f : x ⟶ y} {g : y ⟶ x} {f' : x' ⟶ y'} {g' : y' ⟶ x'}
    (hf : (targetHom T hx hy).obj f = f') (hg : (targetHom T hy hx).obj g = g') {P : e ⟶ x}
    {Q : e ⟶ y} {R : x ⟶ y} (w : P ≫ R ≅ Q) (u : f ⟶ R) (ε : R ≫ g ⟶ 𝟙 x) {Vf : P ≫ f ⟶ Q}
    {Vg : Q ≫ g ⟶ P} (hu : P ◁ u ≫ w.hom = Vf)
    (hε : P ◁ ε ≫ (ρ_ P).hom = (α_ P R g).inv ≫ w.hom ▷ g ≫ Vg) :
    let w' := ((targetHomCompNat T he hx hy).app (P, R)).symm ≪≫ (targetHom T he hy).mapIso w
    (targetHom T he hx).obj P ◁ (eqToHom hf.symm ≫ (targetHom T hx hy).map u) ≫ w'.hom =
        eqToHom (congrArg ((targetHom T he hx).obj P ≫ ·) hf.symm) ≫
          (targetHomCompNat T he hx hy).inv.app (P, f) ≫ (targetHom T he hy).map Vf ∧
      (targetHom T he hx).obj P ◁ ((targetHom T hx hy).obj R ◁ eqToHom hg.symm ≫
          (targetHomCompNat T hx hy hx).inv.app (R, g) ≫ (targetHom T hx hx).map ε ≫
            (targetHomId T hx).hom) ≫ (ρ_ _).hom =
        (α_ _ _ g').inv ≫ w'.hom ▷ g' ≫
          eqToHom (congrArg ((targetHom T he hy).obj Q ≫ ·) hg.symm) ≫
            (targetHomCompNat T he hy hx).inv.app (Q, g) ≫ (targetHom T he hx).map Vg := by
  subst he hx hy hf hg hu
  set Φ := targetMap hC hC' T m
  constructor
  · show Φ.map P ◁ (𝟙 _ ≫ Φ.map₂ u) ≫ (Φ.mapComp P R).inv ≫ Φ.map₂ w.hom =
      𝟙 _ ≫ (Φ.mapComp P f).inv ≫ Φ.map₂ (P ◁ u ≫ w.hom)
    simp
  · show Φ.map P ◁ (Φ.map R ◁ 𝟙 _ ≫ (Φ.mapComp R g).inv ≫ Φ.map₂ ε ≫ (Φ.mapId x).hom) ≫
        (ρ_ (Φ.map P)).hom = (α_ _ _ _).inv ≫ ((Φ.mapComp P R).inv ≫ Φ.map₂ w.hom) ▷ Φ.map g ≫
          𝟙 _ ≫ (Φ.mapComp Q g).inv ≫ Φ.map₂ Vg
    have h := congrArg (fun t ↦ (Φ.mapComp P (R ≫ g)).inv ≫ Φ.map₂ t) hε
    simp at h ⊢
    rw [h, Pseudofunctor.mapComp_assoc_right_inv_assoc, ← Φ.map₂_comp_assoc]
    simp

end Images

section Section

variable {F : Local.Diagram 1} {M M' : Local.Diagram 2} {c : M ⟶ M'} {ψ : M' ⟶ M}
  (h : c ≫ ψ = 𝟙 M) {m : ℕ}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}

include h in
/-- **Halves back along a section.** Halves of values on image rows at image pins give halves of
values on the rows, beside the image of the boundary and with the images of the two cells. -/
theorem exists_halves_section {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M'}
    {q : levelPoint (pinned (labelCells M m)) 0} {κf κg : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    {e a b : LabelBicat hM m} {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    {P : (targetMap hM hM' (Functor.curry.map c) m).obj e ⟶
      (targetMap hM hM' (Functor.curry.map c) m).obj a}
    {Q : (targetMap hM hM' (Functor.curry.map c) m).obj e ⟶
      (targetMap hM hM' (Functor.curry.map c) m).obj b}
    {R : (targetMap hM hM' (Functor.curry.map c) m).obj a ⟶
      (targetMap hM hM' (Functor.curry.map c) m).obj b}
    (hP : IsInvertible P) (w : P ≫ R ≅ Q)
    (u : (targetMap hM hM' (Functor.curry.map c) m).map f₁ ⟶ R)
    (ε : R ≫ (targetMap hM hM' (Functor.curry.map c) m).map f₂ ⟶ 𝟙 _)
    (hVf : IsRowValue W (targetPin c q) κf (P ◁ u ≫ w.hom))
    (hVg : IsRowValue W (targetPin c q) κg
      (w.inv ▷ _ ≫ (α_ P R _).hom ≫ P ◁ ε ≫ (ρ_ P).hom)) :
    let Ψ := targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
      (targetMap_section_obj h a) (targetMap_section_obj h b)
    ∃ (P' : e ⟶ a) (Q' : e ⟶ b) (w' : P' ≫ Ψ.obj R ≅ Q'),
      IsInvertible P' ∧
      IsRowValue (W ≫ Functor.whiskerLeft _ ψ) q κf
        (P' ◁ (eqToHom (targetHom_section_obj h f₁).symm ≫ Ψ.map u) ≫ w'.hom) ∧
      IsRowValue (W ≫ Functor.whiskerLeft _ ψ) q κg
        (w'.inv ▷ f₂ ≫ (α_ P' (Ψ.obj R) f₂).hom ≫
          P' ◁ (Ψ.obj R ◁ eqToHom (targetHom_section_obj h f₂).symm ≫
            (targetHomCompNat (hC := hM') (hC' := hM) (Functor.curry.map ψ)
              (targetMap_section_obj h a) (targetMap_section_obj h b)
                (targetMap_section_obj h a)).inv.app (R, _) ≫
            (targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
              (targetMap_section_obj h a) (targetMap_section_obj h a)).map ε ≫
            (targetHomId (hC := hM') (hC' := hM) (Functor.curry.map ψ)
              (targetMap_section_obj h a)).hom) ≫ (ρ_ P').hom) := by
  intro Ψ
  have halves := targetHom_halves (hC := hM') (hC' := hM) (Functor.curry.map ψ)
    (targetMap_section_obj h e) (targetMap_section_obj h a) (targetMap_section_obj h b)
    (targetHom_section_obj h f₁) (targetHom_section_obj h f₂) w u ε rfl
    (Vg := w.inv ▷ _ ≫ (α_ P R _).hom ≫ P ◁ ε ≫ (ρ_ P).hom) (by simp)
  obtain ⟨hu', hε'⟩ := halves
  refine ⟨(targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
      (targetMap_section_obj h e) (targetMap_section_obj h a)).obj P,
    (targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
      (targetMap_section_obj h e) (targetMap_section_obj h b)).obj Q,
    ((targetHomCompNat (hC := hM') (hC' := hM) (Functor.curry.map ψ) _ _ _).app (P, R)).symm ≪≫
      (targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ) _ _).mapIso w,
    isInvertible_targetHom _ _ _ hP, ?_, ?_⟩
  · exact (congrArg (IsRowValue _ q κf) hu').mpr (hVf.map_section h)
  · refine (congrArg (IsRowValue _ q κg) ((congrArg (fun t ↦ _ ▷ f₂ ≫ (α_ _ _ _).hom ≫ t)
      hε').trans ?_)).mpr (hVg.map_section h)
    refine (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc (α_ _ _ _) _)).trans ?_
    exact Bicategory.inv_hom_whiskerRight_assoc _ _ _

end Section

end FusionFieldTheory.Extension

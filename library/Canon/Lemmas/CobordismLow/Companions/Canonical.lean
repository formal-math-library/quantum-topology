import Canon.Lemmas.Bicategory.Companions.Symmetric
import Canon.Lemmas.CobordismLow.Companions.System
import Canon.Lemmas.CobordismLow.Companions.Tensor

/-!
# Coherence of relabelled sheets

A relabelling between two relabelled sheets commutes with their bijections, and its square is the
isomorphism of relabelled sheets. So a square between bordisms marked by isomorphisms of
relabelled sheets with arcs is canonical.

## Main results

* `CobordismLow.FramedTwoCell.squareCell_eq_sheetCell`: squares between relabelled sheets.
* `CobordismLow.FramedPoints.IsSheetMarked`: markings by relabelled sheets, which identities,
  arcs, composites and disjoint unions have.
* `CobordismLow.FramedPoints.isCanonical_coreCell`: the criterion for canonical squares.
* `CobordismLow.FramedPoints.isCanonical_cell_assoc`, `isCanonical_cell_assocInv`,
  `isCanonical_cell_braid`: squares between disjoint unions of arcs.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

open FramedPoints
open FramedBordism (Relabelling cylinder)

variable {X X' Y Y' : FramedPoints}

/-- A relabelling between relabelled sheets commutes with their bijections. -/
theorem FramedBordism.Relabelling.trans_eq_of_sheets {φ : X.Bijection X'} {ψ : Y.Bijection Y'}
    {α : X.Bijection Y} {β : X'.Bijection Y'} {L L' : ℝ} {hL : 0 ≤ L} {hL' : 0 ≤ L'}
    {f : FramedBordism X Y} {g : FramedBordism X' Y'}
    (a : Relabelling (.refl X) α (cylinder X L hL) f)
    (b : Relabelling (.refl X') β (cylinder X' L' hL') g) (r : Relabelling φ ψ f g) :
    α.trans ψ = φ.trans β := by
  obtain rfl : L = L' := (a.length_eq.trans r.length_eq).trans b.length_eq.symm
  exact ((a.trans r).cast (Bijection.refl_trans φ) rfl).eq_of_cylinder_of_cylinder
    (Relabelling.after φ b)

namespace FramedTwoCell

/-- The trivialisations of two sheets in either order slide a sheet as the shape isomorphism. -/
theorem sheetSlide_cylinder (X : FramedPoints) {L : ℝ} (hL : 0 ≤ L) :
    sheetSlide (X := X) (Y := X) (cylinder X L hL) = shapeIso
      (cylinder X L hL ≫ sheetHom X) (sheetHom X ≫ cylinder X L hL)
      ((FramedBordism.cylinder_comp_toSurface X hL zero_le_one).trans
        (FramedBordism.cylinder_comp_toSurface X zero_le_one hL).symm) := by
  set C : X ⟶ X := cylinder X L hL
  rw [sheetSlide, slideVia, sheetTriv, whiskerLeft_shapeIso,
    show ρ_ C = eqToIso (FramedBordism.comp_id _) from rfl,
    show (λ_ C).symm = eqToIso (FramedBordism.id_comp _).symm from rfl,
    eqToIso_eq_shapeIso, eqToIso_eq_shapeIso,
    show ∀ (A B : X ⟶ X) h, (shapeIso A B h).symm = shapeIso B A h.symm from fun _ _ _ ↦ rfl,
    shapeIso_whiskerRight rfl]
  exact (congrArg (_ ≪≫ ·) ((congrArg (_ ≪≫ ·) (shapeIso_trans _ _)).trans
    (shapeIso_trans _ _))).trans (shapeIso_trans _ _)

/-- Transfer of the shape isomorphism of two bordisms on a sheet is the isomorphism of relabelled
sheets. -/
theorem transfer_shapeIso_eq_sheetCell {χ : X.Bijection Y} {M M' : X ⟶ X} {A B : X ⟶ Y}
    (hM : FramedBordism.toSurface M = X.sheet) (hM' : FramedBordism.toSurface M' = X.sheet)
    (r : Relabelling (.refl X) χ M A) (r' : Relabelling (.refl X) χ M' B) :
    transfer r r' (shapeIso M M' (hM.trans hM'.symm)).hom =
      (sheetCell
        (((Relabelling.ofEq (M := cylinder X (FramedBordism.length M) M.length_nonneg) hM.symm
          rfl).trans r).cast (Bijection.refl_trans _) (Bijection.refl_trans _))
        (((Relabelling.ofEq (M := cylinder X (FramedBordism.length M') M'.length_nonneg) hM'.symm
          rfl).trans r').cast (Bijection.refl_trans _) (Bijection.refl_trans _))).hom := by
  refine Eq.symm ?_
  refine ((transfer_congr
    (s := (Relabelling.ofEq (M := cylinder X _ M.length_nonneg) (N := M) hM.symm rfl).trans r)
    (s' := (Relabelling.ofEq (M := cylinder X _ M'.length_nonneg) (N := M') hM'.symm rfl).trans r')
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
    (transfer_trans _ _ _ _ _)).trans ?_
  exact congrArg _ (transfer_shapeIso _ _ _ _ fun _ _ ↦ rfl)

/-- The cell of a relabelling between relabelled sheets is the isomorphism of relabelled
sheets. -/
theorem squareCell_eq_sheetCell {φ : X.Bijection X'} {ψ : Y.Bijection Y'}
    {α : X.Bijection Y} {β : X'.Bijection Y'} {L L' : ℝ} {hL : 0 ≤ L} {hL' : 0 ≤ L'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (a : Relabelling (.refl X) α (cylinder X L hL) f)
    (b : Relabelling (.refl X') β (cylinder X' L' hL') g) (r : Relabelling φ ψ f g) :
    squareCell r = sheetCell (A := f ≫ arcsHom ψ) (B := arcsHom φ ≫ g)
      (a.compSheet (Relabelling.arcs ψ))
      (((Relabelling.arcs φ).compSheet b).cast rfl (a.trans_eq_of_sheets b r).symm) := by
  refine Iso.ext ?_
  rw [show (squareCell r).hom = transfer _ _ (sheetSlide f).hom from rfl, ← transfer_sheetSlide a,
    ← transfer_trans, sheetSlide_cylinder]
  have hc := Bijection.refl_trans (Bijection.refl X)
  refine ((transfer_congr
    (s := ((a.glue (Relabelling.ofPoints α 1 zero_le_one)).trans
      ((Relabelling.refl f).glue (Relabelling.arcs ψ))).cast hc rfl)
    (s' := (((Relabelling.ofPoints (Bijection.refl X) 1 zero_le_one).glue a).trans
      ((Relabelling.arcs φ).glue r)).cast hc rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans
    (transfer_shapeIso_eq_sheetCell (FramedBordism.cylinder_comp_toSurface X hL zero_le_one)
      (FramedBordism.cylinder_comp_toSurface X zero_le_one hL) _ _)).trans ?_
  exact congrArg Iso.hom (sheetCell_congr _ _ _ _)

end FramedTwoCell

namespace FramedPoints

open FramedBordism FramedTwoCell

variable {Z : FramedPoints}

/-- A marking by an isomorphism of relabelled sheets with arcs. -/
def IsSheetMarked (f : X ⟶ Y) [mf : companions.Marked f] : Prop :=
  ∃ (α : X.Bijection Y) (L : ℝ) (hL : 0 ≤ L)
    (a : Relabelling (.refl X) α (cylinder X L hL) f),
    mf = ⟨α, sheetCell a (Relabelling.arcs α)⟩

/-- An identity is marked by relabelled sheets. -/
theorem isSheetMarked_id (X : FramedPoints) : IsSheetMarked (𝟙 X) :=
  ⟨_, 0, le_rfl, idSheet X, congrArg (Companions.Marked.mk (K := companions) _) (unitCell_eq X)⟩

/-- Arcs are marked by relabelled sheets. -/
theorem isSheetMarked_arcs (φ : X.Bijection Y) :
    IsSheetMarked (mf := companions.markedCompanion φ) (arcsHom φ) :=
  ⟨φ, _, _, Relabelling.arcs φ,
    congrArg (Companions.Marked.mk (K := companions) φ) (sheetCell_self _ _).symm⟩

/-- A composite of bordisms marked by relabelled sheets is. -/
theorem IsSheetMarked.comp {f : X ⟶ Y} {g : Y ⟶ Z} {mf : companions.Marked f}
    {mg : companions.Marked g} (hf : IsSheetMarked (mf := mf) f)
    (hg : IsSheetMarked (mf := mg) g) :
    IsSheetMarked (mf := companions.markedComp f g (mf := mf) (mg := mg)) (f ≫ g) := by
  obtain ⟨α, L, hL, a, rfl⟩ := hf
  obtain ⟨β, L', hL', b, rfl⟩ := hg
  refine ⟨α.trans β, _, _, a.compSheet b, congrArg (Companions.Marked.mk (K := companions) _) ?_⟩
  change whiskerRightIso (sheetCell a (Relabelling.arcs α)) g ≪≫
    whiskerLeftIso (arcsHom α) (sheetCell b (Relabelling.arcs β)) ≪≫ compCell α β = _
  rw [sheetCell_whiskerRight a _ b, whiskerLeft_sheetCell (Relabelling.arcs α), compCell_eq,
    sheetCell_trans (a' := (Relabelling.arcs α).compSheet b) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := a.compSheet b) (c' := Relabelling.arcs _)]
  rfl

/-- A disjoint union of bordisms marked by relabelled sheets is. -/
theorem IsSheetMarked.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} {mf : companions.Marked f}
    {mg : companions.Marked g} (hf : IsSheetMarked (mf := mf) f)
    (hg : IsSheetMarked (mf := mg) g) :
    IsSheetMarked (mf := TensorCompanions.markedTensor tensorCompanions f g (mf := mf) (mg := mg))
      (sumHom f g) := by
  obtain ⟨α, L, hL, a, rfl⟩ := hf
  obtain ⟨β, L', hL', b, rfl⟩ := hg
  refine ⟨α.disjUnion β, _, _, a.sumSheet b,
    congrArg (Companions.Marked.mk (K := companions) (α.disjUnion β)) ?_⟩
  exact (congrArg (· ≪≫ sumArcsCell α β) (sumIso_sheetCell _ _ _ _)).trans
    (sheetCell_trans _ _ _ _ (a.sumSheet b) (Relabelling.arcs (α.disjUnion β)))

/-- The square of a core between bordisms marked by isomorphisms of relabelled sheets with arcs
is canonical. -/
theorem isCanonical_coreCell {f : X ⟶ Y} {g : X' ⟶ Y'} [mf : companions.Marked f]
    [mg : companions.Marked g] (hf : IsSheetMarked f) (hg : IsSheetMarked g)
    {φ : companions.Tight X X'} {ψ : companions.Tight Y Y'} {p : companions.Core f g}
    (h : companions.IsOver φ ψ p) : companions.IsCanonical (companions.cell φ ψ p h).hom := by
  obtain ⟨α, L, hL, a, hf⟩ := hf
  obtain ⟨β, L', hL', b, hg⟩ := hg
  obtain ⟨r, hr⟩ := id h
  refine ⟨⟨?_, ?_⟩⟩
  · subst hf hg
    exact a.trans_eq_of_sheets b r
  subst hf hg
  have e : α.trans ψ = φ.trans β := a.trans_eq_of_sheets b r
  change X.Bijection X' at φ
  change Y.Bijection Y' at ψ
  change SquareCore f g at p
  change SquareCore.IsOver φ ψ p at h
  change (coreCell φ ψ p h).hom ≫ (𝟙 (arcsHom φ) ▷ g ≫ arcsHom φ ◁ (sheetCell b _).hom ≫
      (compCell φ β).hom) =
    ((sheetCell a _).hom ▷ arcsHom ψ ≫ arcsHom α ◁ 𝟙 (arcsHom ψ) ≫ (compCell α ψ).hom) ≫
      eqToHom (congrArg arcsHom e)
  rw [Bicategory.id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.id_comp,
    coreCell_eq h r hr, squareCell_eq_sheetCell a b r, ← whiskerLeftIso_hom, ← whiskerRightIso_hom,
    whiskerLeft_sheetCell (Relabelling.arcs φ), sheetCell_whiskerRight a _ (Relabelling.arcs ψ),
    compCell_eq, compCell_eq,
    eqToHom_eq_sheetCell _ ((Relabelling.arcs (α.trans ψ)).cast rfl e)
      (Relabelling.arcs (φ.trans β))]
  simp only [← Iso.trans_hom]
  rw [sheetCell_trans (a' := (Relabelling.arcs φ).compSheet b) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := (a.compSheet (Relabelling.arcs ψ)).cast rfl e)
      (c' := Relabelling.arcs (φ.trans β)),
    sheetCell_trans (a' := a.compSheet (Relabelling.arcs ψ)) (c' := Relabelling.arcs _),
    sheetCell_trans (a' := (a.compSheet (Relabelling.arcs ψ)).cast rfl e)
      (c' := Relabelling.arcs (φ.trans β))]

variable {A A' B B' C C' : FramedPoints} (φ : A.Bijection A') (ψ : B.Bijection B')
  (χ : C.Bijection C')

/-- A square from three arcs bracketed to the left to three bracketed to the right is
canonical. -/
theorem isCanonical_cell_assoc
    {P : companions.Tight ((A.disjUnion B).disjUnion C) (A.disjUnion (B.disjUnion C))}
    {Q : companions.Tight ((A'.disjUnion B').disjUnion C') (A'.disjUnion (B'.disjUnion C'))}
    {p : companions.Core (sumHom (sumHom (arcsHom φ) (arcsHom ψ)) (arcsHom χ))
      (sumHom (arcsHom φ) (sumHom (arcsHom ψ) (arcsHom χ)))} (h : companions.IsOver P Q p) :
    letI : companions.Marked (sumHom (sumHom (arcsHom φ) (arcsHom ψ)) (arcsHom χ)) :=
      TensorCompanions.markedLeftAssoc tensorCompanions (arcsHom φ) (arcsHom ψ) (arcsHom χ)
        (mf := companions.markedCompanion φ) (mg := companions.markedCompanion ψ)
        (mh := companions.markedCompanion χ)
    letI : companions.Marked (sumHom (arcsHom φ) (sumHom (arcsHom ψ) (arcsHom χ))) :=
      TensorCompanions.markedRightAssoc tensorCompanions (arcsHom φ) (arcsHom ψ) (arcsHom χ)
        (mf := companions.markedCompanion φ) (mg := companions.markedCompanion ψ)
        (mh := companions.markedCompanion χ)
    companions.IsCanonical (companions.cell P Q p h).hom := by
  exact isCanonical_coreCell (mf := _) (mg := _)
    (((isSheetMarked_arcs φ).tensor (isSheetMarked_arcs ψ)).tensor (isSheetMarked_arcs χ))
    ((isSheetMarked_arcs φ).tensor ((isSheetMarked_arcs ψ).tensor (isSheetMarked_arcs χ))) h

/-- A square from three arcs bracketed to the right to three bracketed to the left is
canonical. -/
theorem isCanonical_cell_assocInv
    {P : companions.Tight (A.disjUnion (B.disjUnion C)) ((A.disjUnion B).disjUnion C)}
    {Q : companions.Tight (A'.disjUnion (B'.disjUnion C')) ((A'.disjUnion B').disjUnion C')}
    {p : companions.Core (sumHom (arcsHom φ) (sumHom (arcsHom ψ) (arcsHom χ)))
      (sumHom (sumHom (arcsHom φ) (arcsHom ψ)) (arcsHom χ))} (h : companions.IsOver P Q p) :
    letI : companions.Marked (sumHom (arcsHom φ) (sumHom (arcsHom ψ) (arcsHom χ))) :=
      TensorCompanions.markedRightAssoc tensorCompanions (arcsHom φ) (arcsHom ψ) (arcsHom χ)
        (mf := companions.markedCompanion φ) (mg := companions.markedCompanion ψ)
        (mh := companions.markedCompanion χ)
    letI : companions.Marked (sumHom (sumHom (arcsHom φ) (arcsHom ψ)) (arcsHom χ)) :=
      TensorCompanions.markedLeftAssoc tensorCompanions (arcsHom φ) (arcsHom ψ) (arcsHom χ)
        (mf := companions.markedCompanion φ) (mg := companions.markedCompanion ψ)
        (mh := companions.markedCompanion χ)
    companions.IsCanonical (companions.cell P Q p h).hom := by
  exact isCanonical_coreCell (mf := _) (mg := _)
    ((isSheetMarked_arcs φ).tensor ((isSheetMarked_arcs ψ).tensor (isSheetMarked_arcs χ)))
    (((isSheetMarked_arcs φ).tensor (isSheetMarked_arcs ψ)).tensor (isSheetMarked_arcs χ)) h

/-- A square exchanging two arcs is canonical. -/
theorem isCanonical_cell_braid {P : companions.Tight (A.disjUnion B) (B.disjUnion A)}
    {Q : companions.Tight (A'.disjUnion B') (B'.disjUnion A')}
    {p : companions.Core (sumHom (arcsHom φ) (arcsHom ψ)) (sumHom (arcsHom ψ) (arcsHom φ))}
    (h : companions.IsOver P Q p) :
    letI : companions.Marked (sumHom (arcsHom φ) (arcsHom ψ)) :=
      TensorCompanions.markedTensor tensorCompanions (arcsHom φ) (arcsHom ψ)
        (mf := companions.markedCompanion φ) (mg := companions.markedCompanion ψ)
    letI : companions.Marked (sumHom (arcsHom ψ) (arcsHom φ)) :=
      TensorCompanions.markedSwap tensorCompanions (arcsHom φ) (arcsHom ψ)
        (mf := companions.markedCompanion φ) (mg := companions.markedCompanion ψ)
    companions.IsCanonical (companions.cell P Q p h).hom := by
  exact isCanonical_coreCell (mf := _) (mg := _)
    ((isSheetMarked_arcs φ).tensor (isSheetMarked_arcs ψ))
    ((isSheetMarked_arcs ψ).tensor (isSheetMarked_arcs φ)) h

end FramedPoints

end CobordismLow

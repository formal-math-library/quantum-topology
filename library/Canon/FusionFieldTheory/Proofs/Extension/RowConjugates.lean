/-
Cells through values on two rows, carried to conjugates.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ConjugateSquares

/-!
# Cells through values on a row cut in two

Let `ι` identify the identity of `a` with a boundary `F : a ⟶ a`, and let two values at `F` be
carried by a pseudofunctor and strong arrows to two composable triangles with a cell `K` over
their pasting. Then every cell read from the pasted value through `ι` is, after the bracket of
the short rows, a cell which the pseudofunctor carries to the conjugate of `K`, by conjugations
which carry factorisations of the values to those of the triangles.

* `FusionFieldTheory.Extension.exists_conjugates_of_squares`: **cells as conjugates.**
* `FusionFieldTheory.Extension.exists_conjugates_of_rowValues`: the same for values on rows.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.BicatCoslice (IsStrong homMk)
open Bicategory (whisker_exchange_assoc id_whiskerLeft id_whiskerRight whiskerLeft_id
  whiskerRightIso whiskerLeftIso)
open scoped Bicategory

universe w₂ v₂ u₂

noncomputable section

namespace FusionFieldTheory.Extension

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
  {P : levelPoint W 2} {f : a ⟶ b} {g : b ⟶ a} {l Fa : a ⟶ a} {F₁ : a ⟶ b}
  {B : Type u₂} [Bicategory.{w₂, v₂} B] (Φ : MarkedBicat h ⥤ᵖ B) {p q : B}
  {G : Φ.obj a ⟶ p} {G₁ : Φ.obj a ⟶ q} {c : p ⟶ q} {c' : q ⟶ p}

/-- **Cells as conjugates.** The cells read from the pasting of `Vf` and `Vg` through `ι` are
brackets followed by cells over the conjugate of `K`. -/
theorem exists_conjugates_of_squares (hf : edgeOf W P 0 1 = f.edge)
    (hg : edgeOf W P 1 2 = g.edge) (hl : edgeOf W P 0 2 = l.edge) (ι : 𝟙 a ≅ Fa)
    (Vf : Fa ≫ f ⟶ F₁) (Vg : F₁ ≫ g ⟶ Fa) (β : G ≫ c ⟶ G₁) (ε : G₁ ≫ c' ⟶ G)
    {k₀ k₂ : (BicatCoslice.map Φ rfl).obj ⟨a, Fa⟩ ⟶ ⟨p, G⟩} (hk₀ : IsStrong k₀)
    (hk₂ : IsStrong k₂) {k₁ : (BicatCoslice.map Φ rfl).obj ⟨b, F₁⟩ ⟶ ⟨q, G₁⟩}
    (hk₁ : IsStrong k₁)
    (h₁ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨a, Fa⟩) (Y := ⟨b, F₁⟩) f Vf) ≫ k₁ =
      k₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨q, G₁⟩) c β)
    (h₂ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨b, F₁⟩) (Y := ⟨a, Fa⟩) g Vg) ≫ k₂ =
      k₁ ≫ homMk (X := ⟨q, G₁⟩) (Y := ⟨p, G⟩) c' ε)
    (K : c ≫ c' ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ c' ≫ ε) :
    ∃ (e₀ : Bicategory.Equivalence (Φ.obj a) p) (e₁ : Bicategory.Equivalence (Φ.obj b) q)
      (j₁ : Φ.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : Φ.map g ≅ e₁.hom ≫ c' ≫ e₀.inv),
      (∀ {d : levelPoint W 1} (hd : Fa.edge = d) (v : h.isPinned.Cell (edgeOf W P 0 2) d),
        v = eqToHom (congrArg HoPoint.mk hl) ≫
            (show l.point ⟶ Fa.point from (λ_ l).inv ≫ ι.hom ▷ l ≫ Fa ◁
              (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ Fa f g).inv ≫ Vf ▷ g ≫ Vg) ≫
            eqToHom (congrArg HoPoint.mk hd) →
        ∃ (g' : a ⟶ a) (ψ : f ≫ g ⟶ g') (o : g'.point ⟶ (⟨d⟩ : HoPoint (h.isPinned.segal 1)))
          (t : Φ.map g' ≅ e₀.hom ≫ 𝟙 p ≫ e₀.inv),
          IsIso o ∧
          v = bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
              (eqToHom (congrArg HoPoint.mk hf)) (eqToHom (congrArg HoPoint.mk hg)) ≫
            (show (f ≫ g).point ⟶ g'.point from ψ) ≫ o ∧
          Φ.map₂ ψ ≫ t.hom =
            (conjugateMapCompIso Φ e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (K ▷ e₀.inv)) ∧
      ∀ {X : p ⟶ q} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X} {δ₀ : X ≫ c' ⟶ 𝟙 p},
        G ◁ β₀ ≫ γ.hom = β → G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ c' ≫ ε →
        BicatCoslice.HasConjugateHalves Φ e₀ e₁ j₁ j₂ Vf Vg β₀ δ₀ := by
  let Q : Fa ≫ f ≫ g ⟶ Fa := (α_ Fa f g).inv ≫ Vf ▷ g ≫ Vg
  let ψ : f ≫ g ⟶ 𝟙 a := (λ_ (f ≫ g)).inv ≫ ι.hom ▷ (f ≫ g) ≫ Q ≫ ι.inv
  have hψ : Fa ◁ ψ ≫ (ρ_ Fa).hom = Q := by
    rw [← cancel_epi (ι.hom ▷ (f ≫ g)), Bicategory.whiskerLeft_comp_assoc]
    simp only [← whisker_exchange_assoc, id_whiskerLeft]
    simp [Q]
  obtain ⟨e₀, e₁, j₁, j₂, t, ht, hhalf⟩ := BicatCoslice.exists_conjugateMap_of_squares Φ (F := Fa)
    ⟨𝟙 a, ⟨ι ≪≫ (ρ_ Fa).symm⟩, ⟨λ_ Fa ≪≫ ι.symm⟩⟩
    Vf Vg β ε hk₀ hk₂ hk₁ h₁ h₂ ψ hψ K hK
  refine ⟨e₀, e₁, j₁, j₂, fun hd v hv ↦ ⟨𝟙 a, ψ,
    (show (idArr a).point ⟶ Fa.point from ι.hom) ≫ eqToHom (congrArg HoPoint.mk hd), t,
    ?_, ?_, ht⟩, hhalf⟩
  · have : IsIso (show (idArr a).point ⟶ Fa.point from ι.hom) :=
      ⟨ι.inv, ι.hom_inv_id, ι.inv_hom_id⟩
    infer_instance
  · have hc : bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk hf)) (eqToHom (congrArg HoPoint.mk hg)) =
        eqToHom (congrArg HoPoint.mk hl) ≫ (rowComp hf hg hl).hom := by
      rw [rowComp, Iso.trans_hom, eqToIso.hom, asIso_hom, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    have key : (isoOfCell (rowComp hf hg hl)).hom ≫ ψ ≫ ι.hom = (λ_ l).inv ≫ ι.hom ▷ l ≫
        Fa ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ Fa f g).inv ≫ Vf ▷ g ≫ Vg := by
      rw [← whisker_exchange_assoc, id_whiskerLeft]
      simp only [ψ, Q, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
      rfl
    rw [hv, hc]
    refine Eq.trans (congrArg (fun k : l.point ⟶ Fa.point ↦ eqToHom (congrArg HoPoint.mk hl) ≫ k ≫
      eqToHom (congrArg HoPoint.mk hd)) key.symm) ?_
    simp only [Category.assoc]
    refine congrArg (eqToHom (congrArg HoPoint.mk hl) ≫ ·) ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end Marked

section Rows

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {a b : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}
  {B : Type u₂} [Bicategory.{w₂, v₂} B] (Φ : LabelBicat hM m ⥤ᵖ B) {p q : B}
  {G : Φ.obj a ⟶ p} {G₁ : Φ.obj a ⟶ q} {c : p ⟶ q} {c' : q ⟶ p}

open SimplexCategory (δ) in
/-- **Cells read from the value on a row cut in two**, through an identification of the identity
with the boundary at its ends, as conjugates. -/
theorem exists_conjugates_of_rowValues (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}
    {P : levelPoint (pinned (labelCells M m)) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ m 2 0).app (op ⦋0⦌) κ)
    {f : a ⟶ b} {g : b ⟶ a} {l : a ⟶ a} (hf : edgeOf _ P 0 1 = f.edge)
    (hg : edgeOf _ P 1 2 = g.edge) (hl : edgeOf _ P 0 2 = l.edge) {Fa : a ⟶ a} {F₁ : a ⟶ b}
    (ι : 𝟙 a ≅ Fa) {Vf : Fa ≫ f ⟶ F₁} {Vg : F₁ ≫ g ⟶ Fa}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg)
    (β : G ≫ c ⟶ G₁) (ε : G₁ ≫ c' ⟶ G)
    {k₀ k₂ : (BicatCoslice.map Φ rfl).obj ⟨a, Fa⟩ ⟶ ⟨p, G⟩} (hk₀ : IsStrong k₀)
    (hk₂ : IsStrong k₂) {k₁ : (BicatCoslice.map Φ rfl).obj ⟨b, F₁⟩ ⟶ ⟨q, G₁⟩}
    (hk₁ : IsStrong k₁)
    (h₁ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨a, Fa⟩) (Y := ⟨b, F₁⟩) f Vf) ≫ k₁ =
      k₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨q, G₁⟩) c β)
    (h₂ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨b, F₁⟩) (Y := ⟨a, Fa⟩) g Vg) ≫ k₂ =
      k₁ ≫ homMk (X := ⟨q, G₁⟩) (Y := ⟨p, G⟩) c' ε)
    (K : c ≫ c' ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ c' ≫ ε) :
    ∃ (e₀ : Bicategory.Equivalence (Φ.obj a) p) (e₁ : Bicategory.Equivalence (Φ.obj b) q)
      (j₁ : Φ.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : Φ.map g ≅ e₁.hom ≫ c' ≫ e₀.inv),
      (∀ {Vl : Fa ≫ l ⟶ Fa}, IsRowValue W u (cutsAt (δ (1 : Fin 3)) κ) Vl →
      ∀ {d : levelPoint (pinned (labelCells M m)) 1} (hd : Fa.edge = d)
        (v : (isMarked_label hM m).isPinned.Cell (edgeOf _ P 0 2) d),
        v = eqToHom (congrArg HoPoint.mk hl) ≫
            (show l.point ⟶ Fa.point from (λ_ l).inv ≫ ι.hom ▷ l ≫ Vl) ≫
            eqToHom (congrArg HoPoint.mk hd) →
        ∃ (g' : a ⟶ a) (ψ : f ≫ g ⟶ g')
          (o : g'.point ⟶ (⟨d⟩ : HoPoint ((isMarked_label hM m).isPinned.segal 1)))
          (t : Φ.map g' ≅ e₀.hom ≫ 𝟙 p ≫ e₀.inv),
          IsIso o ∧
          v = bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
              (eqToHom (congrArg HoPoint.mk hf)) (eqToHom (congrArg HoPoint.mk hg)) ≫
            (show (f ≫ g).point ⟶ g'.point from ψ) ≫ o ∧
          Φ.map₂ ψ ≫ t.hom =
            (conjugateMapCompIso Φ e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (K ▷ e₀.inv)) ∧
      ∀ {X : p ⟶ q} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X} {δ₀ : X ≫ c' ⟶ 𝟙 p},
        G ◁ β₀ ≫ γ.hom = β → G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ c' ≫ ε →
        BicatCoslice.HasConjugateHalves Φ e₀ e₁ j₁ j₂ Vf Vg β₀ δ₀ := by
  obtain ⟨e₀, e₁, j₁, j₂, hv, hhalf⟩ :=
    exists_conjugates_of_squares Φ hf hg hl ι Vf Vg β ε hk₀ hk₂ hk₁ h₁ h₂ K hK
  refine ⟨e₀, e₁, j₁, j₂, ?_, hhalf⟩
  intro Vl hVl d hd v h
  refine hv hd v ?_
  obtain rfl := IsRowValue.comp hW hu hP hf hg hl hVf hVg hVl
  exact h

end Rows

end FusionFieldTheory.Extension

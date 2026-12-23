/-
Squares over the image of a retract from their pastings with squares at the points.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Transformation

/-!
# Squares from their pastings at the points

Let `X` be a retract of `R` and let `F` be a pseudofunctor. A 2-isomorphism between 1-morphisms out
of `F X` is given by its whiskerings with the images of the points of `X`, if these are natural and
compatible with the endomorphisms of `R`. The same holds for a square over a 1-morphism out of
`F X`, given by its pastings with squares at the points.

## Main results

* `CategoryTheory.Bicategory.exists_iso_of_points`: 2-isomorphisms.
* `CategoryTheory.Bicategory.exists_pasteNat_eq_of_points`: squares.
* `CategoryTheory.Bicategory.PointTrans.ofSquares`: a transformation on the endomorphisms of an
  object from its squares.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : M ⥤ᵖ D} {R X : M} {T : D}

/-- **A 2-isomorphism from its whiskerings with the points.** -/
theorem exists_iso_of_points (r : PointRetraction R X) {m m' : F.obj X ⟶ T}
    (z : ∀ g : R ⟶ X, F.map g ≫ m ≅ F.map g ≫ m')
    (h₂ : ∀ {g g' : R ⟶ X} (ζ : g ⟶ g'), F.map₂ ζ ▷ m ≫ (z g').hom = (z g).hom ≫ F.map₂ ζ ▷ m')
    (h₁ : ∀ (c : R ⟶ R) (g : R ⟶ X), F.map c ◁ (z g).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp c g).inv ▷ m' =
      ((α_ _ _ _).inv ≫ (F.mapComp c g).inv ▷ m) ≫ (z (c ≫ g)).hom) :
    ∃ N : m ≅ m', ∀ g : R ⟶ X, F.map g ◁ N.hom = (z g).hom := by
  have := (Realisation.image F r).restrict_full (T := T)
  have := (Realisation.image F r).restrict_faithful (T := T)
  let i : (PointFamily.image F R X).postcomp m ≅ (PointFamily.image F R X).postcomp m' :=
    PointFamily.isoMk (NatIso.ofComponents z h₂) h₁
  exact ⟨((Realisation.image F r).restrict T).preimageIso i, fun g => congrArg
    (fun Φ : (PointFamily.image F R X).postcomp m ⟶ (PointFamily.image F R X).postcomp m' =>
      Φ.nat.app g) (((Realisation.image F r).restrict T).map_preimage i.hom)⟩

/-- **A square from its pastings with squares at the points.** The squares `n g` at the points and
the squares `n' g` over their composites with `t` are natural, and at the composite of a point with
an endomorphism `c` of `R` both are pasted with the same square `s c`. -/
theorem exists_pasteNat_eq_of_points (r : PointRetraction R X) {u : F.obj R ⟶ F.obj R}
    {v : F.obj X ⟶ F.obj X} {w : T ⟶ T} {t : F.obj X ⟶ T}
    (s : ∀ c : R ⟶ R, u ≫ F.map c ≅ F.map c ≫ u) (n : ∀ g : R ⟶ X, u ≫ F.map g ≅ F.map g ≫ v)
    (n' : ∀ g : R ⟶ X, u ≫ F.map g ≫ t ≅ (F.map g ≫ t) ≫ w)
    (hn : ∀ {g g' : R ⟶ X} (ζ : g ⟶ g'), SquareComm (n g) (n g') (F.map₂ ζ) (F.map₂ ζ))
    (hn' : ∀ {g g' : R ⟶ X} (ζ : g ⟶ g'), SquareComm (n' g) (n' g') (F.map₂ ζ ▷ t) (F.map₂ ζ ▷ t))
    (hs : ∀ (c : R ⟶ R) (g : R ⟶ X), SquareComm (pasteNat (s c) (n g)) (n (c ≫ g))
      (F.mapComp c g).inv (F.mapComp c g).inv)
    (hs' : ∀ (c : R ⟶ R) (g : R ⟶ X), SquareComm (pasteNat (s c) (n' g)) (n' (c ≫ g))
      ((α_ _ _ _).inv ≫ (F.mapComp c g).inv ▷ t) ((α_ _ _ _).inv ≫ (F.mapComp c g).inv ▷ t)) :
    ∃ N : v ≫ t ≅ t ≫ w, ∀ g : R ⟶ X, pasteNat (n g) N = n' g := by
  obtain ⟨N, hN⟩ := exists_iso_of_points r (m := v ≫ t) (m' := t ≫ w) (fun g => (α_ _ _ _).symm ≪≫
    whiskerRightIso (n g).symm t ≪≫ α_ _ _ _ ≪≫ n' g ≪≫ α_ _ _ _) (fun {g g'} ζ => by
      have h : F.map₂ ζ ▷ v ≫ (n g').inv = (n g).inv ≫ u ◁ F.map₂ ζ := by
        rw [Iso.comp_inv_eq, Category.assoc, hn ζ, Iso.inv_hom_id_assoc]
      have h' : u ◁ F.map₂ ζ ▷ t ≫ (n' g').hom = _ := hn' ζ
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
      calc _ = (α_ _ _ _).inv ≫ (F.map₂ ζ ▷ v ≫ (n g').inv) ▷ t ≫ (α_ _ _ _).hom ≫ (n' g').hom ≫
            (α_ _ _ _).hom := by simp
        _ = (α_ _ _ _).inv ≫ (n g).inv ▷ t ≫ (α_ _ _ _).hom ≫ (u ◁ F.map₂ ζ ▷ t ≫ (n' g').hom) ≫
            (α_ _ _ _).hom := by rw [h]; simp
        _ = _ := by rw [h']; simp) (fun c g => by
      have h : (F.mapComp c g).inv ▷ v ≫ (n (c ≫ g)).inv =
          (pasteNat (s c) (n g)).inv ≫ u ◁ (F.mapComp c g).inv := by
        rw [Iso.comp_inv_eq, Category.assoc, hs c g, Iso.inv_hom_id_assoc]
      have h' : u ◁ ((α_ _ _ _).inv ≫ (F.mapComp c g).inv ▷ t) ≫ (n' (c ≫ g)).hom = _ := hs' c g
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
      symm
      calc _ = 𝟙 _ ⊗≫ ((F.mapComp c g).inv ▷ v ≫ (n (c ≫ g)).inv) ▷ t ⊗≫ (n' (c ≫ g)).hom ⊗≫
            𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (pasteNat (s c) (n g)).inv ▷ t ⊗≫ (u ◁ ((α_ _ _ _).inv ≫
            (F.mapComp c g).inv ▷ t) ≫ (n' (c ≫ g)).hom) ⊗≫ 𝟙 _ := by rw [h]; bicategory
        _ = 𝟙 _ ⊗≫ F.map c ◁ (n g).inv ▷ t ⊗≫ ((s c).inv ≫ (s c).hom) ▷ (F.map g ≫ t) ⊗≫
            F.map c ◁ (n' g).hom ⊗≫ (F.mapComp c g).inv ▷ t ▷ w ⊗≫ 𝟙 _ := by
          rw [h']
          simp only [pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
            whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
          bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory)
  refine ⟨N, fun g => Iso.ext ?_⟩
  simp [pasteNat, hN]

/-- A transformation on the endomorphisms of an object, from squares that respect 2-morphisms and
composites. -/
def PointTrans.ofSquares {F F' : M ⥤ᵖ D} (app : F.obj R ⟶ F'.obj R)
    (n : ∀ c : R ⟶ R, F.map c ≫ app ≅ app ≫ F'.map c)
    (h₂ : ∀ {c d : R ⟶ R} (η : c ⟶ d), LegsComm (n c) (n d) (F.map₂ η) (F'.map₂ η))
    (h₁ : ∀ c d : R ⟶ R, LegsComm (sqVPaste (n c) (n d)) (n (c ≫ d)) (F.mapComp c d).inv
      (F'.mapComp c d).inv) : PointTrans R F F' where
  app := app
  naturality := n
  naturality_naturality := h₂
  naturality_comp c d := by
    have h := (h₁ c d).inv (F.mapComp c d).symm (F'.mapComp c d).symm
    unfold LegsComm at h
    simp only [Iso.symm_inv] at h
    rw [← h]
    simp [sqVPaste]

end CategoryTheory.Bicategory

end

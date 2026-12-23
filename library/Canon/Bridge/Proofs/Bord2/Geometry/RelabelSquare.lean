/-
The squares of relabellings in the bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Canonical
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelGlue
import Canon.Other.Proofs.TQFT.Extended.StructureSquares
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The squares of relabellings as companion cells

The square of a relabelling between sides of arcs is made of the concatenation of the relabelling
with those of the arcs and of two trivialised cylinders.  The concatenation becomes a glued
square, the arcs and the cylinders become companions, and what is left is the cell of the map of
slabs of the relabelling.

## Main definitions

* `Bridge.Bord2.slabMap₂ η`: the class of a 2-cell, as a 2-morphism of slabs.
* `Bridge.Bord2.arcsSlabIso e`: the slab of the arcs over a bijection is its companion.

## Main results

* `Bridge.Bord2.slabMap₂_relabellingSquare`: the image of the square of a relabelling.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold MooreBordism BordismPoints BordismB BordismB.TwoBordism Oriented
  Oriented.CobBicat

section Pasting

variable {B : Type*} [Bicategory B] {X X' Y Y' : B}

/-- A unit inserted on the left of a pasting is absorbed by the unitors. -/
theorem whisker_unit_left {T : X ⟶ Y'} {A s : X ⟶ Y} {U : Y ⟶ Y'} {c₁ : X ⟶ X} (i₁ : c₁ ≅ 𝟙 X)
    (iA : A ≅ s) (CB : T ≫ 𝟙 Y' ⟶ s ≫ U) :
    (λ_ T).inv ≫ i₁.inv ▷ T ≫ (ρ_ (c₁ ≫ T)).inv ≫ (α_ c₁ T (𝟙 Y')).hom ≫ c₁ ◁ CB ≫
        (α_ c₁ s U).inv ≫ (i₁.hom ▷ s ≫ (λ_ s).hom ≫ iA.inv ≫ (λ_ A).inv) ▷ U ≫
          (α_ (𝟙 X) A U).hom ≫ (λ_ (A ≫ U)).hom =
      (ρ_ T).inv ≫ CB ≫ iA.inv ▷ U := by
  calc _ = (λ_ T).inv ≫ i₁.inv ▷ T ≫ c₁ ◁ ((ρ_ T).inv ≫ CB) ≫ i₁.hom ▷ (s ≫ U) ≫
        (λ_ (s ≫ U)).hom ≫ iA.inv ▷ U := by bicategory
    _ = (λ_ T).inv ≫ i₁.inv ▷ T ≫ i₁.hom ▷ T ≫ 𝟙 X ◁ ((ρ_ T).inv ≫ CB) ≫
        (λ_ (s ≫ U)).hom ≫ iA.inv ▷ U := by rw [whisker_exchange_assoc]
    _ = (λ_ T).inv ≫ 𝟙 X ◁ ((ρ_ T).inv ≫ CB) ≫ (λ_ (s ≫ U)).hom ≫ iA.inv ▷ U := by
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    _ = _ := by bicategory

/-- A unit inserted on the right of a pasting is absorbed by the unitors. -/
theorem whisker_unit_right {f : X ⟶ X'} {g : Y ⟶ Y'} {A s : X ⟶ Y} {A' t : X' ⟶ Y'}
    {c₂ : Y' ⟶ Y'} (i₂ : c₂ ≅ 𝟙 Y') (iA : A ≅ s) (iA' : A' ≅ t) (c : f ≫ t ⟶ s ≫ g) :
    (ρ_ (f ≫ A')).inv ≫ (α_ f A' (𝟙 Y')).hom ≫ f ◁ (iA'.hom ▷ 𝟙 Y' ≫ t ◁ i₂.inv) ≫
        (α_ f t c₂).inv ≫ c ▷ c₂ ≫ (α_ s g c₂).hom ≫ iA.inv ▷ (g ≫ c₂) ≫
          A ◁ (g ◁ i₂.hom ≫ (ρ_ g).hom) =
      f ◁ iA'.hom ≫ c ≫ iA.inv ▷ g := by
  calc _ = f ◁ iA'.hom ≫ (ρ_ (f ≫ t)).inv ≫ (f ≫ t) ◁ i₂.inv ≫ c ▷ c₂ ≫ (α_ s g c₂).hom ≫
        (iA.inv ▷ (g ≫ c₂) ≫ A ◁ (g ◁ i₂.hom ≫ (ρ_ g).hom)) := by bicategory
    _ = f ◁ iA'.hom ≫ (ρ_ (f ≫ t)).inv ≫ c ▷ 𝟙 Y' ≫ (s ≫ g) ◁ i₂.inv ≫ (α_ s g c₂).hom ≫
        (s ◁ (g ◁ i₂.hom ≫ (ρ_ g).hom) ≫ iA.inv ▷ g) := by
        rw [whisker_exchange_assoc, whisker_exchange]
    _ = f ◁ iA'.hom ≫ (ρ_ (f ≫ t)).inv ≫ c ▷ 𝟙 Y' ≫ (α_ s g (𝟙 Y')).hom ≫
        s ◁ (g ◁ (i₂.inv ≫ i₂.hom) ≫ (ρ_ g).hom) ≫ iA.inv ▷ g := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The pasting which gives the square of a relabelling. -/
theorem paste_relabellingSquare {f : X ⟶ X'} {g : Y ⟶ Y'} {A s : X ⟶ Y} {A' t : X' ⟶ Y'}
    {c₁ n₁ : X ⟶ X} {c₂ n₂ : Y' ⟶ Y'} {T₀ T₁ T₂ T₃ : X ⟶ Y'} {T₄ T₆ : Y ⟶ Y'} {T₅ : X ⟶ Y'}
    (u₁ : c₁ ≅ n₁) (v₁ : n₁ ≅ 𝟙 X) (u₂ : c₂ ≅ n₂) (v₂ : n₂ ≅ 𝟙 Y') (iA : A ≅ s) (iA' : A' ≅ t)
    (S₀ : T₀ ≅ n₁ ≫ T₃) (S₁ : T₁ ≅ c₁ ≫ T₃) (S₂ : T₂ ≅ A ≫ T₄) (S₃ : T₃ ≅ f ≫ A')
    (S₄ : T₄ ≅ g ≫ c₂) (S₅ : T₅ ≅ A ≫ g) (S₆ : T₆ ≅ g ≫ n₂) (c : f ≫ t ⟶ s ≫ g) (ψ : T₁ ⟶ T₂)
    (hψ : ψ = (ρ_ T₁).inv ≫
      (S₁.hom ▷ 𝟙 Y' ≫ (α_ c₁ T₃ (𝟙 Y')).hom ≫
        c₁ ◁ (S₃.hom ▷ 𝟙 Y' ≫ (α_ f A' (𝟙 Y')).hom ≫
          f ◁ (iA'.hom ▷ 𝟙 Y' ≫ t ◁ (v₂.inv ≫ u₂.inv)) ≫ (α_ f t c₂).inv ≫ c ▷ c₂ ≫
            (α_ s g c₂).hom ≫ s ◁ S₄.inv) ≫
        (α_ c₁ s T₄).inv ≫
          ((u₁.hom ≫ v₁.hom) ▷ s ≫ (λ_ s).hom ≫ iA.inv ≫ (λ_ A).inv) ▷ T₄ ≫
            (α_ (𝟙 X) A T₄).hom ≫ 𝟙 X ◁ S₂.inv) ≫ (λ_ T₂).hom) :
    ((λ_ T₃).inv ≫ v₁.inv ▷ T₃ ≫ S₀.inv) ≫ (S₀.hom ≫ u₁.inv ▷ T₃ ≫ S₁.inv) ≫ ψ ≫
        (S₂.hom ≫ A ◁ ((S₄.hom ≫ g ◁ u₂.hom ≫ S₆.inv) ≫
          (S₆.hom ≫ g ◁ v₂.hom ≫ (ρ_ g).hom)) ≫ S₅.inv) =
      S₃.hom ≫ f ◁ iA'.hom ≫ c ≫ iA.inv ▷ g ≫ S₅.inv := by
  subst hψ
  set CB := S₃.hom ▷ 𝟙 Y' ≫ (α_ f A' (𝟙 Y')).hom ≫
    f ◁ (iA'.hom ▷ 𝟙 Y' ≫ t ◁ (v₂.inv ≫ u₂.inv)) ≫ (α_ f t c₂).inv ≫ c ▷ c₂ ≫
      (α_ s g c₂).hom ≫ s ◁ S₄.inv with hCB
  calc
    _ = ((λ_ T₃).inv ≫ (v₁.inv ≫ u₁.inv) ▷ T₃ ≫ (ρ_ (c₁ ≫ T₃)).inv ≫
          (α_ c₁ T₃ (𝟙 Y')).hom ≫ c₁ ◁ CB ≫ (α_ c₁ s T₄).inv ≫
            ((u₁.hom ≫ v₁.hom) ▷ s ≫ (λ_ s).hom ≫ iA.inv ≫ (λ_ A).inv) ▷ T₄ ≫
              (α_ (𝟙 X) A T₄).hom ≫ (λ_ (A ≫ T₄)).hom) ≫
        A ◁ (S₄.hom ≫ g ◁ (u₂.hom ≫ v₂.hom) ≫ (ρ_ g).hom) ≫ S₅.inv := by
      simp only [Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight,
        rightUnitor_inv_naturality_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality_assoc,
        Iso.inv_hom_id_assoc]
    _ = ((ρ_ T₃).inv ≫ CB ≫ iA.inv ▷ T₄) ≫
        A ◁ (S₄.hom ≫ g ◁ (u₂.hom ≫ v₂.hom) ≫ (ρ_ g).hom) ≫ S₅.inv :=
      congrArg (fun x => x ≫ _) (whisker_unit_left (u₁ ≪≫ v₁) iA CB)
    _ = S₃.hom ≫ ((ρ_ (f ≫ A')).inv ≫ (α_ f A' (𝟙 Y')).hom ≫
          f ◁ (iA'.hom ▷ 𝟙 Y' ≫ t ◁ (v₂.inv ≫ u₂.inv)) ≫ (α_ f t c₂).inv ≫ c ▷ c₂ ≫
            (α_ s g c₂).hom ≫ iA.inv ▷ (g ≫ c₂) ≫
              A ◁ (g ◁ (u₂.hom ≫ v₂.hom) ≫ (ρ_ g).hom)) ≫ S₅.inv := by
      simp only [hCB, Category.assoc, rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
    _ = S₃.hom ≫ (f ◁ iA'.hom ≫ c ≫ iA.inv ▷ g) ≫ S₅.inv :=
      congrArg (fun x => S₃.hom ≫ x ≫ S₅.inv) (whisker_unit_right (u₂ ≪≫ v₂) iA iA' c)
    _ = _ := by simp

end Pasting

variable {X X' Y Y' Z : BordismPoints ℤˣ}

/-- The class of a 2-cell, as a 2-morphism of slabs. -/
abbrev slabMap₂ {K K' : X ⟶ Y} (η : K ⟶ K') : slabHom K ⟶ slabHom K' :=
  orientedSquareClass η

/-- The class of an invertible 2-cell. -/
abbrev slabIso₂ {K K' : X ⟶ Y} (η : K ≅ K') : slabHom K ≅ slabHom K' :=
  orientedSlabFunctor.map₂Iso η

/-- The comparison of the slab of an identity with the identity. -/
abbrev slabIdIso (X : BordismPoints ℤˣ) :
    slabHom (𝟙 X) ≅ 𝟙 (CobBicat.of (orientedPoints X)) :=
  mapCyl (slabIdDiffeo X)

/-- The class of an inverse left unitor. -/
theorem slabMap₂_leftUnitor_inv (f : X ⟶ Y) :
    slabMap₂ (λ_ f).inv =
      (λ_ (slabHom f)).inv ≫ Bicategory.whiskerRight (slabIdIso X).inv (slabHom f) ≫
        (slabCompIso (𝟙 X) f).inv := by
  have h : slabIso₂ (λ_ f) = slabCompIso (𝟙 X) f ≪≫
      whiskerRightIso (slabIdIso X) (slabHom f) ≪≫ λ_ (slabHom f) :=
    Iso.ext (orientedSlabFunctor.map₂_left_unitor f)
  exact (congrArg Iso.inv h).trans (Category.assoc _ _ _)

/-- The class of a right unitor. -/
theorem slabMap₂_rightUnitor (f : X ⟶ Y) :
    slabMap₂ (ρ_ f).hom = (slabCompIso f (𝟙 Y)).hom ≫
      Bicategory.whiskerLeft (slabHom f) (slabIdIso Y).hom ≫ (ρ_ (slabHom f)).hom :=
  orientedSlabFunctor.map₂_right_unitor f

/-- The class of a whiskering on the left. -/
theorem slabMap₂_whiskerLeft (M : X ⟶ Y) {N N' : Y ⟶ Z} (η : N ⟶ N') :
    slabMap₂ (M ◁ η) = (slabCompIso M N).hom ≫
      Bicategory.whiskerLeft (slabHom M) (slabMap₂ η) ≫ (slabCompIso M N').inv :=
  orientedSquareClass_whiskerLeft M η

/-- The class of a whiskering on the right. -/
theorem slabMap₂_whiskerRight {M M' : X ⟶ Y} (η : M ⟶ M') (N : Y ⟶ Z) :
    slabMap₂ (η ▷ N) = (slabCompIso M N).hom ≫
      Bicategory.whiskerRight (slabMap₂ η) (slabHom N) ≫ (slabCompIso M' N).inv :=
  orientedSquareClass_whiskerRight η N

/-- The class of a composite. -/
theorem slabMap₂_comp {M N P : X ⟶ Y} (η : M ⟶ N) (θ : N ⟶ P) :
    slabMap₂ (η ≫ θ) = slabMap₂ η ≫ slabMap₂ θ :=
  orientedSquareClass_comp η θ

/-- The slab of the arcs over a bijection is its companion. -/
abbrev arcsSlabIso (e : X.DiffeoRep X') :
    slabHom (arcsHom e) ≅ companion (repTight e) :=
  (markedSlab (arcsHom e)).iso

/-- The slab of a cylinder of length one is the identity. -/
def cylinderSlabIso (X : BordismPoints ℤˣ) :
    slabHom (cylinderHom X 1 zero_le_one) ≅ 𝟙 (CobBicat.of (orientedPoints X)) :=
  slabIso₂ (trivialiseId X 1 zero_le_one) ≪≫ slabIdIso X

/-- That comparison is a mapping cylinder. -/
theorem isDiffeoCell_cylinderSlabIso (X : BordismPoints ℤˣ) :
    IsDiffeoCell (cylinderSlabIso X).hom ∧ IsDiffeoCell (cylinderSlabIso X).inv := by
  have h₁ : IsDiffeoCell (slabMap₂ (trivialiseId X 1 zero_le_one).hom) := by
    obtain ⟨q, -, hq⟩ := exists_orientedSquareClass_ofShapeEq
      (M := cylinderHom X 1 zero_le_one) (N := 𝟙 X) rfl
    exact ⟨q, hq⟩
  have h₂ : IsDiffeoCell (slabMap₂ (trivialiseId X 1 zero_le_one).inv) := by
    obtain ⟨q, -, hq⟩ := exists_orientedSquareClass_ofShapeEq
      (M := 𝟙 X) (N := cylinderHom X 1 zero_le_one) rfl
    exact ⟨q, hq⟩
  exact ⟨isDiffeoCell_comp (hη := h₁) _ _ (hθ := isDiffeoCell_mapCyl (slabIdDiffeo X)),
    isDiffeoCell_comp (hη := isDiffeoCell_mapCyl_inv (slabIdDiffeo X)) _ _ (hθ := h₂)⟩

/-- The map of slabs of a relabelling lies over any bijections with the values of its ends. -/
theorem isCellMap_relabelSlab_of_eqOn {M : X ⟶ Y} {N : X' ⟶ Y'} (φ : Relabelling M N)
    {e : X.DiffeoRep X'} {e' : Y.DiffeoRep Y'}
    (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun Y.toSubmanifold.carrier) :
    IsCellMap (f := slabHom M) (g := slabHom N) (repTight e) (repTight e') (relabelSlab φ) := by
  have hR := isCellMap_relabelSlab φ
  rwa [repTight_congr h, repTight_congr h'] at hR

/-- The cell of an isomorphism over identities is that isomorphism between unitors. -/
theorem cell_refl_eq {a b : CobBicat 0} {f g : a ⟶ b}
    (p : CollarDiffeo (BordismB.readOut f (Tight.refl b)) (BordismB.readIn g (Tight.refl a))) :
    (ρ_ f).inv ≫ (cell (Tight.refl a) (Tight.refl b) p).hom ≫ (λ_ g).hom =
      (mapCyl (X := a) (Y := b) (f := f) (g := g) p).hom := by
  have ho : ∀ u : a ⟶ b, (outUnit (Tight.refl b) u).hom = (ρ_ u).hom :=
    fun u => relOut_refl (ρ_ u).hom
  have hg : (inUnit (Tight.refl a) g).inv = (λ_ g).inv := by
    have h : (outUnit (Tight.refl b) g).hom ≫ (mapCyl (X := a) (Y := b) (CollarDiffeo.refl g)).hom ≫
        (inUnit (Tight.refl a) g).inv = (ρ_ g).hom ≫ (λ_ g).inv :=
      congrArg Iso.hom (cell_refl g)
    refine (cancel_epi (ρ_ g).hom).1 (Eq.trans ?_ h)
    exact congrArg₂ (fun u v => u ≫ v) (ho g).symm
      ((Category.id_comp _).symm.trans
        (congrArg (fun t => t ≫ _) (congrArg Iso.hom (mapCyl_refl g)).symm))
  have hc : (cell (Tight.refl a) (Tight.refl b) p).hom =
      (ρ_ f).hom ≫ (mapCyl (X := a) (Y := b) (f := f) (g := g) p).hom ≫ (λ_ g).inv :=
    congrArg₂ (fun u v => u ≫ v) (ho f) (congrArg (fun v => _ ≫ v) hg)
  refine (congrArg (fun t => (ρ_ f).inv ≫ t ≫ (λ_ g).hom) hc).trans ?_
  simp

/-- The class of the 2-cell of a relabelling which fixes the ends. -/
theorem slabMap₂_ofRelabelling {M N : X ⟶ Y} (R : Relabelling M N)
    (hs : EqOn R.source.toFun _root_.id X.toSubmanifold.carrier)
    (ht : EqOn R.target.toFun _root_.id Y.toSubmanifold.carrier)
    (hR : IsCellMap (f := slabHom M) (g := slabHom N) (Tight.refl _) (Tight.refl _)
      (relabelSlab R)) :
    slabMap₂ (TwoCell.ofRelabelling R hs ht).hom = (ρ_ (slabHom M)).inv ≫
      (cell (Tight.refl _) (Tight.refl _) (squareDiffeo hR)).hom ≫ (λ_ (slabHom N)).hom := by
  obtain ⟨r, E, hE, ψ, hr, -, hψ, e⟩ := exists_orientedSquareClass_ofRelabelling R hs ht
  refine Eq.trans ?_ (cell_refl_eq (squareDiffeo hR)).symm
  refine e.trans (congrArg Class.ofDiffeo (CollarDiffeo.ext fun k => ?_))
  exact isSmoothDomain_slabVal.injective ((hψ k).trans ((slabVal_relabelSlab R k hE hr).symm.trans
    (congrArg slabVal (squareDiffeo_apply hR k).symm)))

/-- The square of a concatenation, through the comparisons of composites. -/
theorem cell_relabelSlab_hcomp_eq {Z' : BordismPoints ℤˣ} {A : X ⟶ Y} {B : Y ⟶ Z} {A' : X' ⟶ Y'}
    {B' : Y' ⟶ Z'} (φ : Relabelling A A') (ψ : Relabelling B B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)
    {σ : Tight (CobBicat.of (orientedPoints X)) (CobBicat.of (orientedPoints X'))}
    {τ : Tight (CobBicat.of (orientedPoints Y)) (CobBicat.of (orientedPoints Y'))}
    {χ : Tight (CobBicat.of (orientedPoints Z)) (CobBicat.of (orientedPoints Z'))}
    (hp : IsCellMap (f := slabHom A) (g := slabHom A') σ τ (relabelSlab φ))
    (hq : IsCellMap (f := slabHom B) (g := slabHom B') τ χ (relabelSlab ψ))
    (hpq : IsCellMap (f := slabHom (A.comp B)) (g := slabHom (A'.comp B')) σ χ
      (relabelSlab (φ.hcomp ψ h))) :
    (cell σ χ (squareDiffeo hpq)).hom =
      Bicategory.whiskerRight (slabCompIso A B).hom (companion χ) ≫ (α_ _ _ _).hom ≫
        Bicategory.whiskerLeft (slabHom A) (cell τ χ (squareDiffeo hq)).hom ≫ (α_ _ _ _).inv ≫
          Bicategory.whiskerRight (cell σ τ (squareDiffeo hp)).hom (slabHom B') ≫ (α_ _ _ _).hom ≫
            Bicategory.whiskerLeft (companion σ) (slabCompIso A' B').inv := by
  have e := cell_relabelSlab_hcomp φ ψ h hp hq hpq
  refine ((Iso.eq_comp_inv (whiskerLeftIso (companion σ) (slabCompIso A' B'))).2 e.symm).trans ?_
  refine (congrArg (fun t => ((slabCompIso A B).hom ▷ companion χ ≫ t) ≫ _)
    (cell_glue (squareDiffeo hp) (squareDiffeo hq))).trans ?_
  simp only [whiskerLeftIso_inv, Category.assoc]

variable {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The image of the square of a relabelling is the cell of its map of slabs. -/
theorem slabMap₂_relabellingSquare (φ : Relabelling f g) (e : X.DiffeoRep Y)
    (e' : X'.DiffeoRep Y') (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun X'.toSubmanifold.carrier) :
    slabMap₂ (relabellingSquare φ e e' h h').hom =
      (slabCompIso f (arcsHom e')).hom ≫
        Bicategory.whiskerLeft (slabHom f) (arcsSlabIso e').hom ≫
          (cell (repTight e) (repTight e')
            (squareDiffeo (isCellMap_relabelSlab_of_eqOn φ h h'))).hom ≫
            Bicategory.whiskerRight (arcsSlabIso e).inv (slabHom g) ≫
              (slabCompIso (arcsHom e) g).inv := by
  set a := Relabelling.arcs e
  set b := (Relabelling.arcs e').symm.trans (Relabelling.ofPoints e' (1 : ℝ) zero_le_one)
  have hb : EqOn φ.target.toFun b.source.toFun X'.toSubmanifold.carrier := fun _ hu => h' hu
  have hab : EqOn a.target.toFun (φ.hcomp b hb).source.toFun X.toSubmanifold.carrier :=
    fun _ hu => (h hu).symm
  have ha' : IsCellMap (f := slabHom (cylinderHom X 1 zero_le_one)) (g := slabHom (arcsHom e))
      (Tight.refl _) (repTight e) (relabelSlab a) := by
    rw [← repTight_refl X]
    exact isCellMap_relabelSlab_of_eqOn a (fun _ _ => rfl) fun _ _ => rfl
  have hb' : IsCellMap (f := slabHom (arcsHom e')) (g := slabHom (cylinderHom Y' 1 zero_le_one))
      (repTight e') (Tight.refl _) (relabelSlab b) := by
    rw [← repTight_refl Y']
    exact isCellMap_relabelSlab_of_eqOn b (fun _ _ => rfl) fun _ hu => e'.right_inv hu
  have hφb : IsCellMap (f := slabHom (f ≫ arcsHom e'))
      (g := slabHom (g ≫ cylinderHom Y' 1 zero_le_one)) (repTight e) (Tight.refl _)
      (relabelSlab (φ.hcomp b hb)) := by
    rw [← repTight_refl Y']
    exact isCellMap_relabelSlab_of_eqOn _ h fun _ hu => e'.right_inv hu
  have hR : IsCellMap (f := slabHom (cylinderHom X 1 zero_le_one ≫ f ≫ arcsHom e'))
      (g := slabHom (arcsHom e ≫ g ≫ cylinderHom Y' 1 zero_le_one)) (Tight.refl _) (Tight.refl _)
      (relabelSlab (a.hcomp (φ.hcomp b hb) hab)) := by
    rw [← repTight_refl Y', ← repTight_refl X]
    exact isCellMap_relabelSlab_of_eqOn _ (fun _ _ => rfl) fun _ hu => e'.right_inv hu
  obtain ⟨hi₁, hi₁'⟩ := isDiffeoCell_cylinderSlabIso X
  obtain ⟨hi₂, hi₂'⟩ := isDiffeoCell_cylinderSlabIso Y'
  have hiA : ∀ {U V : BordismPoints ℤˣ} (u : U.DiffeoRep V),
      IsDiffeoCell (arcsSlabIso u).hom ∧ IsDiffeoCell (arcsSlabIso u).inv :=
    fun u => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have ca : (cell (Tight.refl _) (repTight e) (squareDiffeo ha')).hom =
      Bicategory.whiskerRight (cylinderSlabIso X).hom (companion (repTight e)) ≫
        (λ_ (companion (repTight e))).hom ≫ (arcsSlabIso e).inv ≫
          (λ_ (slabHom (arcsHom e))).inv := by
    have hcell := isDiffeoCell_cell _ _ (squareDiffeo ha')
    have := (hiA e).1
    have := (hiA e).2
    refine (cancel_mono ((λ_ (slabHom (arcsHom e))).hom ≫ (arcsSlabIso e).hom)).1 ?_
    exact isDiffeoCell_eq _ _ (hη := isDiffeoCell_comp (hη := hcell) _ _ (hθ := inferInstance))
      (hθ := inferInstance)
  have cb : (cell (repTight e') (Tight.refl _) (squareDiffeo hb')).hom =
      Bicategory.whiskerRight (arcsSlabIso e').hom (𝟙 (CobBicat.of (orientedPoints Y'))) ≫
        Bicategory.whiskerLeft (companion (repTight e')) (cylinderSlabIso Y').inv := by
    have hcell := isDiffeoCell_cell _ _ (squareDiffeo hb')
    have := (hiA e').1
    refine (cancel_mono (Bicategory.whiskerLeft (companion (repTight e')) (cylinderSlabIso Y').hom ≫
      (ρ_ (companion (repTight e'))).hom)).1 ?_
    exact isDiffeoCell_eq _ _ (hη := isDiffeoCell_comp (hη := hcell) _ _ (hθ := inferInstance))
      (hθ := isDiffeoCell_comp
        (hη := isDiffeoCell_comp (hη := isDiffeoCell_whiskerRight (hη := (hiA e').1) _) _ _
          (hθ := isDiffeoCell_whiskerLeft (hη := hi₂') _)) _ _ (hθ := inferInstance))
  have eφb := cell_relabelSlab_hcomp_eq φ b hb (isCellMap_relabelSlab_of_eqOn φ h h') hb' hφb
  have eR := cell_relabelSlab_hcomp_eq a (φ.hcomp b hb) hab ha' hφb hR
  have key := slabMap₂_ofRelabelling (a.hcomp (φ.hcomp b hb) hab) (fun _ _ => rfl)
    (fun _ hu => e'.right_inv hu) hR
  rw [eR, ca, eφb, cb] at key
  simp only [relabellingSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, slabMap₂_comp, slabMap₂_whiskerLeft, slabMap₂_whiskerRight,
    slabMap₂_leftUnitor_inv, slabMap₂_rightUnitor]
  exact paste_relabellingSquare (slabIso₂ (trivialiseId X 1 zero_le_one)) (slabIdIso X)
    (slabIso₂ (trivialiseId Y' 1 zero_le_one)) (slabIdIso Y') (arcsSlabIso e) (arcsSlabIso e')
    (slabCompIso (𝟙 X) (f ≫ arcsHom e'))
    (slabCompIso (cylinderHom X 1 zero_le_one) (f ≫ arcsHom e'))
    (slabCompIso (arcsHom e) (g ≫ cylinderHom Y' 1 zero_le_one)) (slabCompIso f (arcsHom e'))
    (slabCompIso g (cylinderHom Y' 1 zero_le_one)) (slabCompIso (arcsHom e) g)
    (slabCompIso g (𝟙 Y')) _ _ key

end Bridge.Bord2

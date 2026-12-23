/-
Elementary consequences of the product of bimodules over a pair.
-/
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Working among the bimodules over a pair

* `DefectTQFT.Walls.proj`: the universal balanced morphism `X ⊗ Y ⟶ X ⊗_{A,B} Y`, as comparison
  of the functor to underlying objects, with the laws of the actions and of associativity.
* `DefectTQFT.Walls.hom_ext_tensor`: morphisms out of a product are determined after it.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The underlying object of a bimodule over the pair. -/
abbrev under : BimodulesOverPair hA hB ⥤ E :=
  BimodulesOverPair.underlying hA hB

/-- The universal balanced morphism of two bimodules. -/
abbrev proj (X Y : BimodulesOverPair hA hB) :
    (under hA hB).obj X ⊗ (under hA hB).obj Y ⟶ (under hA hB).obj (X ⊗ Y) :=
  Functor.LaxMonoidal.μ (under hA hB) X Y

variable {hA hB}

/-- The left action of a bimodule over the pair. -/
abbrev actL (X : BimodulesOverPair hA hB) :
    A ⊗ (under hA hB).obj X ⟶ (under hA hB).obj X :=
  ((BimodulesOverPair.bimod hA hB).obj X).actLeft

/-- The right action of a bimodule over the pair. -/
abbrev actR (X : BimodulesOverPair hA hB) :
    (under hA hB).obj X ⊗ B ⟶ (under hA hB).obj X :=
  ((BimodulesOverPair.bimod hA hB).obj X).actRight

variable (X Y : BimodulesOverPair hA hB)

/-- The universal balanced morphism is an epimorphism. -/
instance epi_proj : Epi (proj hA hB X Y) :=
  have : IsSplitEpi (BimodulesOverPair.proj hA hB X Y) := BimodulesOverPair.isSplitEpi_proj ..
  (inferInstance : Epi (BimodulesOverPair.proj hA hB X Y))

instance epi_whiskerRight_proj (W : E) : Epi (proj hA hB X Y ▷ W) :=
  BimodulesOverPair.epi_proj_whiskerRight hA hB X Y W

instance epi_whiskerLeft_proj (W : E) : Epi (W ◁ proj hA hB X Y) :=
  BimodulesOverPair.epi_proj_whiskerLeft hA hB X Y W

/-- The universal balanced morphism moves the action of `A` across the first factor. -/
theorem proj_balancedA :
    actL X ▷ (under hA hB).obj Y ≫ proj hA hB X Y =
      (β_ A ((under hA hB).obj X)).hom ▷ (under hA hB).obj Y ≫ (α_ _ _ _).hom ≫
        (under hA hB).obj X ◁ actL Y ≫ proj hA hB X Y := by
  have h := (BimodulesOverPair.proj_balanced hA hB X Y).1
  simp only [pairLeftFst, pairLeftSnd, Category.assoc] at h
  rw [← cancel_epi (α_ A _ _).inv]
  refine h.trans ?_
  monoidal

/-- The universal balanced morphism moves the action of `B` across the second factor. -/
theorem proj_balancedB :
    actR X ▷ (under hA hB).obj Y ≫ proj hA hB X Y =
      (α_ _ _ _).hom ≫
        (under hA hB).obj X ◁ ((β_ ((under hA hB).obj Y) B).inv ≫ actR Y) ≫ proj hA hB X Y := by
  have h := (BimodulesOverPair.proj_balanced hA hB X Y).2
  simp only [pairRightFst, pairRightSnd, Category.assoc] at h
  have h' := congrArg (((α_ X.X B Y.X).hom ≫ X.X ◁ (β_ Y.X B).inv ≫ (α_ X.X Y.X B).inv) ≫ ·) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc] at h'
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact h'

/-- `A` acts on a product through the first factor. -/
theorem proj_actL :
    A ◁ proj hA hB X Y ≫ actL (X ⊗ Y) =
      (α_ A _ _).inv ≫ actL X ▷ (under hA hB).obj Y ≫ proj hA hB X Y :=
  (BimodulesOverPair.proj_actLeft hA hB X Y).trans (Category.assoc _ _ _)

/-- `B` acts on a product through the second factor. -/
theorem proj_actR :
    proj hA hB X Y ▷ B ≫ actR (X ⊗ Y) =
      (α_ _ _ B).hom ≫ (under hA hB).obj X ◁ actR Y ≫ proj hA hB X Y :=
  (BimodulesOverPair.proj_actRight hA hB X Y).trans (Category.assoc _ _ _)

variable {X Y}

/-- Associativity of the universal morphisms, solved for the product bracketed to the right and
followed by a further morphism. -/
theorem proj_assoc (X Y Z : BimodulesOverPair hA hB) {W : E}
    (g : (under hA hB).obj (X ⊗ (Y ⊗ Z)) ⟶ W) :
    (under hA hB).obj X ◁ proj hA hB Y Z ≫ proj hA hB X (Y ⊗ Z) ≫ g =
      (α_ _ _ _).inv ≫ proj hA hB X Y ▷ (under hA hB).obj Z ≫ proj hA hB (X ⊗ Y) Z ≫
        (under hA hB).map (α_ X Y Z).hom ≫ g := by
  rw [Iso.eq_inv_comp]
  simpa only [Category.assoc] using
    congrArg (· ≫ g) (Functor.LaxMonoidal.associativity (F := under hA hB) X Y Z).symm

/-- Associativity of the universal morphisms, followed by a further morphism. -/
theorem proj_assoc' (X Y Z : BimodulesOverPair hA hB) {W : E}
    (g : (under hA hB).obj (X ⊗ (Y ⊗ Z)) ⟶ W) :
    proj hA hB X Y ▷ (under hA hB).obj Z ≫ proj hA hB (X ⊗ Y) Z ≫
        (under hA hB).map (α_ X Y Z).hom ≫ g =
      (α_ _ _ _).hom ≫ (under hA hB).obj X ◁ proj hA hB Y Z ≫ proj hA hB X (Y ⊗ Z) ≫ g := by
  simpa only [Category.assoc] using
    congrArg (· ≫ g) (Functor.LaxMonoidal.associativity (F := under hA hB) X Y Z)

instance : (under hA hB).Faithful where
  map_injective h := Bimod.hom_ext _ _ h

/-- A morphism of bimodules with invertible underlying morphism is invertible. -/
instance : (under hA hB).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    let φ := (BimodulesOverPair.bimod hA hB).map f
    have : IsIso φ.hom := hf
    have : IsIso φ :=
      ⟨(Bimod.isoOfIso (asIso φ.hom) φ.left_act_hom φ.right_act_hom).inv,
        Bimod.hom_ext _ _ (IsIso.hom_inv_id _), Bimod.hom_ext _ _ (IsIso.inv_hom_id _)⟩
    exact isIso_of_reflects_iso f (BimodulesOverPair.bimod hA hB)

omit [BraidedCategory E] [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- Morphisms of bimodules are determined by their underlying morphisms. -/
theorem hom_ext_underlying {f g : X ⟶ Y}
    (h : (under hA hB).map f = (under hA hB).map g) : f = g :=
  (under hA hB).map_injective h

/-- Morphisms out of a product are determined after the universal balanced morphism. -/
theorem hom_ext_tensor {Z : BimodulesOverPair hA hB} {f g : X ⊗ Y ⟶ Z}
    (h : proj hA hB X Y ≫ (under hA hB).map f = proj hA hB X Y ≫ (under hA hB).map g) : f = g :=
  hom_ext_underlying ((cancel_epi _).1 h)

/-- Morphisms out of a triple product are determined on the three factors. -/
theorem hom_ext_tensor₃ {Z W : BimodulesOverPair hA hB} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : proj hA hB X Y ▷ _ ≫ proj hA hB (X ⊗ Y) Z ≫ (under hA hB).map f =
      proj hA hB X Y ▷ _ ≫ proj hA hB (X ⊗ Y) Z ≫ (under hA hB).map g) : f = g :=
  hom_ext_tensor ((cancel_epi (proj hA hB X Y ▷ (under hA hB).obj Z)).1 h)

/-- Morphisms out of a triple product bracketed to the right are determined on the factors. -/
theorem hom_ext_tensor₃' {Z W : BimodulesOverPair hA hB} {f g : X ⊗ (Y ⊗ Z) ⟶ W}
    (h : _ ◁ proj hA hB Y Z ≫ proj hA hB X (Y ⊗ Z) ≫ (under hA hB).map f =
      _ ◁ proj hA hB Y Z ≫ proj hA hB X (Y ⊗ Z) ≫ (under hA hB).map g) : f = g :=
  hom_ext_tensor ((cancel_epi ((under hA hB).obj X ◁ proj hA hB Y Z)).1 h)

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- A morphism that lets both algebras move across is balanced. -/
theorem isBalancedOverPair_of_moves (X Y : Bimod (Mon.mk A) (Mon.mk B)) {Z : E}
    (h : X.X ⊗ Y.X ⟶ Z)
    (hl : X.actLeft ▷ Y.X ≫ h =
      (β_ A X.X).hom ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫ X.X ◁ Y.actLeft ≫ h)
    (hr : X.actRight ▷ Y.X ≫ h =
      (α_ X.X B Y.X).hom ≫ X.X ◁ ((β_ Y.X B).inv ≫ Y.actRight) ≫ h) :
    IsBalancedOverPair X Y h := by
  constructor
  · simp only [pairLeftFst, pairLeftSnd, Category.assoc]
    rw [hl]
  · simp only [pairRightFst, pairRightSnd, Category.assoc]
    rw [hr]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc]

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- A balanced morphism, in terms of the underlying objects. -/
theorem balanced_intro {Z : E} (h : (under hA hB).obj X ⊗ (under hA hB).obj Y ⟶ Z)
    (hl : actL X ▷ (under hA hB).obj Y ≫ h =
      (β_ A ((under hA hB).obj X)).hom ▷ (under hA hB).obj Y ≫ (α_ _ _ _).hom ≫
        (under hA hB).obj X ◁ actL Y ≫ h)
    (hr : actR X ▷ (under hA hB).obj Y ≫ h = (α_ _ _ _).hom ≫
      (under hA hB).obj X ◁ ((β_ ((under hA hB).obj Y) B).inv ≫ actR Y) ≫ h) :
    IsBalancedOverPair ((BimodulesOverPair.bimod hA hB).obj X)
      ((BimodulesOverPair.bimod hA hB).obj Y) h := by
  exact isBalancedOverPair_of_moves _ _ h hl hr

/-- A balanced morphism that commutes with the outer actions descends. -/
theorem exists_descend {Z : BimodulesOverPair hA hB}
    (h : (under hA hB).obj X ⊗ (under hA hB).obj Y ⟶ (under hA hB).obj Z)
    (hb : IsBalancedOverPair ((BimodulesOverPair.bimod hA hB).obj X)
      ((BimodulesOverPair.bimod hA hB).obj Y) h)
    (hl : (α_ A _ _).inv ≫ actL X ▷ (under hA hB).obj Y ≫ h = A ◁ h ≫ actL Z)
    (hr : (α_ _ _ B).hom ≫ (under hA hB).obj X ◁ actR Y ≫ h = h ▷ B ≫ actR Z) :
    ∃ f : X ⊗ Y ⟶ Z, proj hA hB X Y ≫ (under hA hB).map f = h :=
  have hl' : A ◁ h ≫ actL Z = pairLeftFst X Y ≫ h := hl.symm.trans (Category.assoc _ _ _).symm
  have hr' : h ▷ B ≫ actR Z = pairRightSnd X Y ≫ h := hr.symm.trans (Category.assoc _ _ _).symm
  ⟨BimodulesOverPair.lift hA hB X Y (Z := Z) h hb hl' hr',
    BimodulesOverPair.proj_lift hA hB X Y (Z := Z) h hb hl' hr'⟩

end DefectTQFT.Walls

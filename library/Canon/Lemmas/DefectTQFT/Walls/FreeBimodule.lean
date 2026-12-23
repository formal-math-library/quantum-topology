/-
The free functor to the bimodules over a pair, with its monoidal structure.
-/
import Canon.Lemmas.DefectTQFT.Walls.Model
import Canon.Lemmas.DefectTQFT.Walls.TwistedBimodule
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Free bimodules over a pair

* `DefectTQFT.Walls.freeFunctor`: `X ↦ X ⊗ (A ⊗ B)`, left adjoint to taking underlying objects
  (`DefectTQFT.Walls.freeAdjunction`).
* `DefectTQFT.Walls.free_hom_ext_tensor`: a morphism out of a product of two free bimodules is
  determined on the generators.
* `DefectTQFT.Walls.freeFunctorMonoidal`: the free functor is monoidal.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The free functor `X ↦ X ⊗ (A ⊗ B)`. -/
def freeFunctor : E ⥤ BimodulesOverPair hA hB where
  obj X := twist X (pairUnit A B)
  map f := twistMap f (𝟙 (pairUnit A B))
  map_id X := Bimod.hom_ext _ _ (id_tensorHom_id X (pairUnit A B).X)
  map_comp f g := Bimod.hom_ext _ _ (by
    change (_ ⊗ₘ 𝟙 (A ⊗ B)) = (_ ⊗ₘ 𝟙 (A ⊗ B)) ≫ (_ ⊗ₘ 𝟙 (A ⊗ B))
    simp)

/-- The free bimodule on an object, over the pair. -/
abbrev free (X : E) : BimodulesOverPair hA hB :=
  (freeFunctor hA hB).obj X

/-- Its generator. -/
def gen (X : E) : X ⟶ (under hA hB).obj (free hA hB X) :=
  freeGen X

variable {hA hB}

/-- The right action of `A ⊗ B`, through the unit of the product. -/
theorem proj_rightUnitor (N : BimodulesOverPair hA hB) :
    proj hA hB N (𝟙_ _) ≫ (under hA hB).map (ρ_ N).hom =
      actPairUnit ((BimodulesOverPair.bimod hA hB).obj N) := by
  exact BimodulesOverPair.proj_rightUnitIso hA hB N

/-- The map out of a free bimodule extending a morphism. -/
def extend {X : E} {N : BimodulesOverPair hA hB} (k : X ⟶ (under hA hB).obj N) :
    free hA hB X ⟶ N :=
  freeLift (N := (BimodulesOverPair.bimod hA hB).obj N) k

omit [IsIdempotentComplete E] in
/-- The extension restricts to the morphism. -/
theorem gen_extend {X : E} {N : BimodulesOverPair hA hB} (k : X ⟶ (under hA hB).obj N) :
    gen hA hB X ≫ (under hA hB).map (extend k) = k :=
  freeGen_freeLift (N := (BimodulesOverPair.bimod hA hB).obj N) k

omit [IsIdempotentComplete E] in
/-- Maps out of a free bimodule are extensions of their restrictions. -/
theorem extend_gen {X : E} {N : BimodulesOverPair hA hB} (f : free hA hB X ⟶ N) :
    extend (gen hA hB X ≫ (under hA hB).map f) = f :=
  freeLift_unit (N := (BimodulesOverPair.bimod hA hB).obj N) f

omit [IsIdempotentComplete E] in
/-- Maps out of a free bimodule are determined on the generator. -/
theorem free_hom_ext {X : E} {N : BimodulesOverPair hA hB} {f g : free hA hB X ⟶ N}
    (h : gen hA hB X ≫ (under hA hB).map f = gen hA hB X ≫ (under hA hB).map g) : f = g := by
  rw [← extend_gen f, h, extend_gen]

variable (hA hB)

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The generators are natural. -/
theorem gen_naturality {X Y : E} (f : X ⟶ Y) :
    gen hA hB X ≫ (under hA hB).map ((freeFunctor hA hB).map f) = f ≫ gen hA hB Y := by
  change ((ρ_ X).inv ≫ X ◁ pairUnitElement A B) ≫ (f ⊗ₘ 𝟙 (A ⊗ B)) =
    f ≫ (ρ_ Y).inv ≫ Y ◁ pairUnitElement A B
  rw [Category.assoc, tensorHom_id, whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- The free functor is left adjoint to taking underlying objects. -/
def freeAdjunction : freeFunctor hA hB ⊣ under hA hB :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X N =>
        { toFun := fun f => gen hA hB X ≫ (under hA hB).map f
          invFun := fun k => extend (N := N) k
          left_inv := fun f => extend_gen f
          right_inv := fun k => gen_extend k }
      homEquiv_naturality_left_symm := fun {X' X N} f g => free_hom_ext (by
        change gen hA hB X' ≫ (under hA hB).map (extend (f ≫ g)) =
          gen hA hB X' ≫ (under hA hB).map ((freeFunctor hA hB).map f ≫ extend g)
        rw [gen_extend, Functor.map_comp, reassoc_of% (gen_naturality hA hB f), gen_extend])
      homEquiv_naturality_right := fun f g => by
        change _ ≫ (under hA hB).map (f ≫ g) = (_ ≫ (under hA hB).map f) ≫ (under hA hB).map g
        rw [Functor.map_comp, Category.assoc] }

/-- The generator acted on by `A ⊗ B` is the whole free bimodule. -/
theorem gen_rightUnitor (X : E) :
    gen hA hB X ▷ (under hA hB).obj (𝟙_ _) ≫ proj hA hB (free hA hB X) (𝟙_ _) ≫
      (under hA hB).map (ρ_ (free hA hB X)).hom = 𝟙 ((under hA hB).obj (free hA hB X)) :=
  (congrArg (_ ≫ ·) (proj_rightUnitor _)).trans (freeGen_actPairUnit (X := X) (A := A) (B := B))

variable {hA hB}

/-- A map out of a product with a free left factor, from its values on the generator. -/
theorem free_left_expand {X : E} {P Z : BimodulesOverPair hA hB}
    (f : free hA hB X ⊗ P ⟶ Z) :
    proj hA hB (free hA hB X) P ≫ (under hA hB).map f =
      (α_ X (A ⊗ B) ((under hA hB).obj P)).hom ≫
        X ◁ pairUnitAct ((BimodulesOverPair.bimod hA hB).obj P) ≫
          gen hA hB X ▷ (under hA hB).obj P ≫
            proj hA hB (free hA hB X) P ≫ (under hA hB).map f := by
  have hb : (α_ ((under hA hB).obj (free hA hB X)) (A ⊗ B) ((under hA hB).obj P)).hom ≫
      (under hA hB).obj (free hA hB X) ◁ pairUnitAct ((BimodulesOverPair.bimod hA hB).obj P) ≫
        proj hA hB (free hA hB X) P =
      (proj hA hB (free hA hB X) (𝟙_ _) ≫ (under hA hB).map (ρ_ (free hA hB X)).hom) ▷
          (under hA hB).obj P ≫ proj hA hB (free hA hB X) P := by
    rw [proj_rightUnitor]
    exact balanced_pairUnitAct _
      (BimodulesOverPair.proj_balanced hA hB (free hA hB X) P)
  have e : (gen hA hB X ▷ (under hA hB).obj (𝟙_ _) ≫ proj hA hB (free hA hB X) (𝟙_ _) ≫
        (under hA hB).map (ρ_ (free hA hB X)).hom) ▷ (under hA hB).obj P ≫
          proj hA hB (free hA hB X) P ≫ (under hA hB).map f =
      proj hA hB (free hA hB X) P ≫ (under hA hB).map f :=
    (congrArg (fun t => t ▷ _ ≫ _) (gen_rightUnitor hA hB X)).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))
  refine e.symm.trans ?_
  rw [comp_whiskerRight, Category.assoc]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (under hA hB).map f) hb.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))).trans ?_
  refine (associator_naturality_left_assoc _ _ _ _).trans ?_
  exact congrArg (fun t => (α_ X (A ⊗ B) ((under hA hB).obj P)).hom ≫ t)
    (whisker_exchange_assoc _ _ _).symm

/-- A map out of a product with a free right factor, from its values on the generator. -/
theorem free_right_expand {Y : E} {P Z : BimodulesOverPair hA hB}
    (f : P ⊗ free hA hB Y ⟶ Z) :
    proj hA hB P (free hA hB Y) ≫ (under hA hB).map f =
      (α_ ((under hA hB).obj P) Y ((under hA hB).obj (𝟙_ _))).inv ≫
        ((under hA hB).obj P ◁ gen hA hB Y ≫ proj hA hB P (free hA hB Y) ≫
          (under hA hB).map f) ▷ (under hA hB).obj (𝟙_ _) ≫
        proj hA hB Z (𝟙_ _) ≫ (under hA hB).map (ρ_ Z).hom := by
  have hf : (under hA hB).map (f ▷ 𝟙_ _) ≫ (under hA hB).map (ρ_ Z).hom =
      (under hA hB).map (ρ_ (P ⊗ free hA hB Y)).hom ≫ (under hA hB).map f := by
    rw [← Functor.map_comp, rightUnitor_naturality, Functor.map_comp]
  have hn : (under hA hB).map f ▷ (under hA hB).obj (𝟙_ _) ≫ proj hA hB Z (𝟙_ _) =
      proj hA hB (P ⊗ free hA hB Y) (𝟙_ _) ≫ (under hA hB).map (f ▷ 𝟙_ _) :=
    Functor.LaxMonoidal.μ_natural_left (F := under hA hB) f (𝟙_ _)
  have ha := proj_assoc' P (free hA hB Y) (𝟙_ _)
    ((under hA hB).map (P ◁ (ρ_ (free hA hB Y)).hom))
  rw [← Functor.map_comp, ← rightUnitor_tensor_hom,
    ← Functor.LaxMonoidal.μ_natural_right (F := under hA hB) P (ρ_ (free hA hB Y)).hom] at ha
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, reassoc_of% hn, hf,
    reassoc_of% ha, associator_naturality_middle_assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, gen_rightUnitor]
  exact ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
    (Category.id_comp _)).symm

/-- A morphism out of a product of two free bimodules is determined on the generators. -/
theorem free_hom_ext_tensor {X Y : E} {Z : BimodulesOverPair hA hB}
    {f g : free hA hB X ⊗ free hA hB Y ⟶ Z}
    (h : gen hA hB X ▷ Y ≫ (under hA hB).obj (free hA hB X) ◁ gen hA hB Y ≫
        proj hA hB (free hA hB X) (free hA hB Y) ≫ (under hA hB).map f =
      gen hA hB X ▷ Y ≫ (under hA hB).obj (free hA hB X) ◁ gen hA hB Y ≫
        proj hA hB (free hA hB X) (free hA hB Y) ≫ (under hA hB).map g) : f = g := by
  refine hom_ext_tensor ?_
  rw [free_left_expand f, free_left_expand g, free_right_expand f, free_right_expand g]
  refine congrArg (fun t => _ ≫ _ ≫ t) ?_
  have key {W U V V' : E} (w : X ⟶ W) (r : W ⊗ Y ⟶ V) (s : V ⊗ U ⟶ V') :
      w ▷ (Y ⊗ U) ≫ (α_ W Y U).inv ≫ r ▷ U ≫ s = (α_ X Y U).inv ≫ (w ▷ Y ≫ r) ▷ U ≫ s := by
    rw [associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
  exact (key _ _ _).trans ((congrArg (fun t => _ ≫ t ▷ _ ≫ _) h).trans (key _ _ _).symm)

variable (hA hB) (X Y : E)

/-- The product of the free bimodules maps to the free bimodule on the product, generator to
generator. -/
theorem exists_freeTensor :
    ∃ g : free hA hB X ⊗ free hA hB Y ⟶ free hA hB (X ⊗ Y),
      gen hA hB X ▷ Y ≫ (under hA hB).obj (free hA hB X) ◁ gen hA hB Y ≫
        proj hA hB (free hA hB X) (free hA hB Y) ≫ (under hA hB).map g =
      gen hA hB (X ⊗ Y) := by
  let U := pairUnit A B
  let h := twistHom (N := U) (P := twist Y U) (Q := twist Y U) X (pairUnitAct (twist Y U))
  have hb := twist_balanced (N := U) (P := twist Y U) (Q := twist Y U) X
    (pairUnitAct (twist Y U)) (pairUnitAct_balanced (twist Y U))
  have hl := twist_actLeft (N := U) (P := twist Y U) (Q := twist Y U) X _ (pairUnitAct_actLeft
      (twist Y U))
  have hr := twist_actRight (N := U) (P := twist Y U) (Q := twist Y U) X _ (pairUnitAct_actRight
      (twist Y U))
  refine ⟨BimodulesOverPair.lift hA hB (twist X U) (twist Y U) (Z := twist X (twist Y U))
      h hb hl hr ≫ twistAssoc U Y, ?_⟩
  refine (congrArg (fun t => gen hA hB X ▷ Y ≫
    (under hA hB).obj (free hA hB X) ◁ gen hA hB Y ≫ t)
    ((congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans
      (BimodulesOverPair.proj_lift_assoc hA hB (twist X U) (twist Y U)
        (Z := twist X (twist Y U)) h hb hl hr _))).trans ?_
  change ((ρ_ X).inv ≫ X ◁ pairUnitElement A B) ▷ Y ≫
      (X ⊗ (A ⊗ B)) ◁ ((ρ_ Y).inv ≫ Y ◁ pairUnitElement A B) ≫
        ((α_ X (A ⊗ B) (Y ⊗ (A ⊗ B))).hom ≫ X ◁ pairUnitAct (twist Y (pairUnit A B))) ≫
          (α_ X Y (A ⊗ B)).inv =
    (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ pairUnitElement A B
  suffices key : ∀ p : (A ⊗ B) ⊗ Y ⊗ A ⊗ B ⟶ Y ⊗ A ⊗ B,
      (λ_ (Y ⊗ (A ⊗ B))).inv ≫ pairUnitElement A B ▷ (Y ⊗ (A ⊗ B)) ≫ p = 𝟙 _ →
      ((ρ_ X).inv ≫ X ◁ pairUnitElement A B) ▷ Y ≫
        (X ⊗ (A ⊗ B)) ◁ ((ρ_ Y).inv ≫ Y ◁ pairUnitElement A B) ≫
          ((α_ X (A ⊗ B) (Y ⊗ (A ⊗ B))).hom ≫ X ◁ p) ≫ (α_ X Y (A ⊗ B)).inv =
      (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ pairUnitElement A B from
    key _ (pairUnitElement_pairUnitAct (twist Y (pairUnit A B)))
  intro p he
  rw [Category.assoc, ← whisker_exchange_assoc, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  trans X ◁ ((ρ_ Y).inv ≫ Y ◁ pairUnitElement A B) ≫ X ◁ ((λ_ (Y ⊗ (A ⊗ B))).inv ≫
      pairUnitElement A B ▷ (Y ⊗ (A ⊗ B)) ≫ p) ≫ (α_ X Y (A ⊗ B)).inv
  · monoidal
  · rw [he]
    monoidal

/-- The oplax structure of the free functor as a left adjoint. -/
instance freeFunctorOplax : (freeFunctor hA hB).OplaxMonoidal :=
  (freeAdjunction hA hB).leftAdjointOplaxMonoidal

omit [IsIdempotentComplete E] in
/-- The adjunction's bijection is restriction to the generator. -/
theorem gen_homEquiv_symm {W : E} {N : BimodulesOverPair hA hB} (k : W ⟶ (under hA hB).obj N) :
    gen hA hB W ≫ (under hA hB).map (((freeAdjunction hA hB).homEquiv W N).symm k) = k := by
  simp only [freeAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact gen_extend k

open Functor.OplaxMonoidal in
/-- The comparison of the free bimodule on a product with the product restricts to the product of
the generators. -/
theorem gen_δ :
    gen hA hB (X ⊗ Y) ≫ (under hA hB).map (δ (freeFunctor hA hB) X Y) =
      gen hA hB X ▷ Y ≫ (under hA hB).obj (free hA hB X) ◁ gen hA hB Y ≫
        proj hA hB (free hA hB X) (free hA hB Y) := by
  have hu (W : E) : (freeAdjunction hA hB).unit.app W = gen hA hB W := by
    change gen hA hB W ≫ (under hA hB).map (𝟙 _) = gen hA hB W
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  refine (gen_homEquiv_symm hA hB _).trans ?_
  rw [hu, hu]
  exact (congrArg (· ≫ _) (tensorHom_def _ _)).trans (Category.assoc _ _ _)

instance isIso_η : IsIso (Functor.OplaxMonoidal.η (freeFunctor hA hB)) := by
  have h : (under hA hB).map (Functor.OplaxMonoidal.η (freeFunctor hA hB)) =
      (λ_ (A ⊗ B)).hom := by
    have he : Functor.OplaxMonoidal.η (freeFunctor hA hB) =
        extend (N := 𝟙_ (BimodulesOverPair hA hB)) (pairUnitElement A B) :=
      free_hom_ext ((gen_homEquiv_symm hA hB _).trans (gen_extend _).symm)
    rw [he]
    change pairUnitElement A B ▷ (A ⊗ B) ≫ actPairUnit (pairUnit A B) = _
    rw [← Category.comp_id (λ_ (A ⊗ B)).hom, ← pairUnitElement_actPairUnit A B,
      Iso.hom_inv_id_assoc]
  have : IsIso ((under hA hB).map (Functor.OplaxMonoidal.η (freeFunctor hA hB))) :=
    h ▸ inferInstanceAs (IsIso (λ_ (A ⊗ B)).hom)
  exact isIso_of_reflects_iso _ (under hA hB)

instance isIso_δ : IsIso (Functor.OplaxMonoidal.δ (freeFunctor hA hB) X Y) := by
  obtain ⟨g, hg⟩ := exists_freeTensor hA hB X Y
  refine ⟨g, free_hom_ext ?_, free_hom_ext_tensor ?_⟩
  · rw [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc]
    refine (congrArg (· ≫ _) (gen_δ hA hB X Y)).trans ?_
    simpa only [Category.assoc] using hg
  · rw [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id, reassoc_of% hg]
    exact gen_δ hA hB X Y

/-- The free functor is monoidal. -/
instance freeFunctorMonoidal : (freeFunctor hA hB).Monoidal :=
  Functor.Monoidal.ofOplaxMonoidal _

section Linear

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

variable [Preadditive E] [MonoidalPreadditive E]

omit [IsCommMonObj A] [IsCommMonObj B] [IsIdempotentComplete E] in
instance freeFunctor_additive : (freeFunctor hA hB).Additive where
  map_add {X Y f g} := Bimod.hom_ext _ _ <| by
    change (f + g) ⊗ₘ 𝟙 (A ⊗ B) = f ⊗ₘ 𝟙 (A ⊗ B) + g ⊗ₘ 𝟙 (A ⊗ B)
    simp [MonoidalPreadditive.add_whiskerRight]

end Linear

end DefectTQFT.Walls

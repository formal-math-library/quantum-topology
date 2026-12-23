import Canon.CategoryTheory.Monoidal.Braided.BrTens
import Canon.CategoryTheory.Monoidal.Braided.BrTens.Sanity

universe w v u u₁ v₁

namespace CategoryTheory.BrTensFurtherChecks

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxMonoidal Functor.OplaxMonoidal Pr

variable {k : Type w} [CommRing k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {C D : Pr.{w, v, u} k} [MonoidalCategory C] [IsTensorCategory k C] [MonoidalCategory D]
  [IsTensorCategory k D] {M : Pr.{w, v, u} k} [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- The route of diagram (3), `η_{a, F b ⊙ m}` followed by `η_{b, m ⊙ G a}` (bimodule
associators written out), is `η_{a ⊗ b, m}` followed by `m ⊴ G(β_{a,b} ≫ β_{b,a})`, for `X`
braided and `F`, `G` braided. The module's tensor law takes `η_b` first, then `η_a`, the order
of the half-braiding of `F a ⊗ F b` in `Z(C)`; the two routes differ by the double braiding of
`a` and `b`, and agree where it is trivial.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, the definition
whose diagrams (1), (2) are on p. 39; diagram (3) and its number.
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem centeredStructure_diagram3_route [BraidedCategory X] {F : X ⥤ Center C} [F.Braided]
    {G : X ⥤ Center D} [G.Braided] (s : CenteredStructure F G M) (a b : X) (m : M) :
    (δ F a b).f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ (s.η a ((F.obj b).1 ⊙ₗ m)).hom ≫
      (BimoduleAction.middleAssoc (F.obj b).1 m (G.obj a).1).hom ≫
      (s.η b (m ⊙ᵣ (G.obj a).1)).hom ≫ (αᵣ m (G.obj a).1 (G.obj b).1).inv ≫ m ⊴ᵣ (μ G a b).f =
    (s.η (a ⊗ b) m).hom ≫ m ⊴ᵣ (G.map ((β_ a b).hom ≫ (β_ b a).hom)).f := by
  have eF : F.map (β_ a b).hom = δ F a b ≫ (β_ (F.obj a) (F.obj b)).hom ≫ μ F b a := by
    rw [← Functor.LaxBraided.braided, Functor.Monoidal.δ_μ_assoc]
  have eG : G.map (β_ b a).hom = δ G b a ≫ (β_ (G.obj b) (G.obj a)).hom ≫ μ G a b := by
    rw [← Functor.LaxBraided.braided, Functor.Monoidal.δ_μ_assoc]
  have hF : (δ F a b).f ⊵ₗ m ≫ ((F.obj a).2.β (F.obj b).1).hom ⊵ₗ m ≫ (μ F b a).f ⊵ₗ m =
      (F.map (β_ a b).hom).f ⊵ₗ m := by
    rw [eF, Center.comp_f, Center.comp_f, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.comp_actionHomLeft]
    rfl
  have hG : m ⊴ᵣ (δ G b a).f ≫ m ⊴ᵣ ((G.obj b).2.β (G.obj a).1).hom ≫ m ⊴ᵣ (μ G a b).f =
      m ⊴ᵣ (G.map (β_ b a).hom).f := by
    rw [eG, Center.comp_f, Center.comp_f, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_comp]
    rfl
  have hμδF : (μ F b a).f ⊵ₗ m ≫ (δ F b a).f ⊵ₗ m = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, ← Center.comp_f, Functor.Monoidal.μ_δ,
      Center.id_f, MonoidalLeftAction.id_actionHomLeft]
  have hμδG : m ⊴ᵣ (μ G b a).f ≫ m ⊴ᵣ (δ G b a).f = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, ← Center.comp_f, Functor.Monoidal.μ_δ,
      Center.id_f, MonoidalRightAction.actionHomRight_id]
  have hS : (αₗ (F.obj b).1 (F.obj a).1 m).hom ≫ (F.obj b).1 ⊴ₗ (s.η a m).hom ≫
      (BimoduleAction.middleAssoc (F.obj b).1 m (G.obj a).1).inv ≫
      (s.η b m).hom ⊵ᵣ (G.obj a).1 ≫ (αᵣ m (G.obj b).1 (G.obj a).1).inv =
      (μ F b a).f ⊵ₗ m ≫ (s.η (b ⊗ a) m).hom ≫ m ⊴ᵣ (δ G b a).f := by
    rw [s.tensor b a m]
    simp only [Category.assoc, reassoc_of% hμδF]
    repeat erw [Category.assoc]
    erw [hμδG, Category.comp_id]
    rfl
  have hF' : ∀ {Z : M} (h : (F.obj (b ⊗ a)).1 ⊙ₗ m ⟶ Z),
      (δ F a b).f ⊵ₗ m ≫ ((F.obj a).2.β (F.obj b).1).hom ⊵ₗ m ≫ (μ F b a).f ⊵ₗ m ≫ h =
        (F.map (β_ a b).hom).f ⊵ₗ m ≫ h := by
    intro Z h
    rw [← hF]
    repeat erw [Category.assoc]
  have hN := s.naturality_left (β_ a b).hom m
  rw [s.action_left, s.action_right]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [Iso.hom_inv_id_assoc]
  rw [reassoc_of% hS]
  erw [Category.assoc, Category.assoc]
  erw [hF', hG]
  rw [Functor.map_comp, Center.comp_f, MonoidalRightAction.actionHomRight_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hN).trans (Category.assoc _ _ _))

/-- The regular `C`-`C`-bimodule `C` (middle associativity the associator) is centered over any
monoidal `F : X ⥤ Z(C)`, with `η x m := (F.obj x).2.β m`, the half-braiding of `F x`; no symmetry
or braiding of `X` or `C` is used (compare BJS Example 3.11).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Example 3.11.
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem exists_centeredStructure_regular (F : X ⥤ Center C) [F.Monoidal] :
    letI : BimoduleCategory C C C := BrTensSanity.selfBimodule
    ∃ s : CenteredStructure F F C, ∀ x c, s.η x c = (F.obj x).2.β c := by
  let _inst : BimoduleCategory C C C := BrTensSanity.selfBimodule
  refine ⟨{ η := fun x c => (F.obj x).2.β c
            naturality_left := fun f m => (F.map f).comm m
            naturality_right := fun x _ _ g => (F.obj x).2.naturality g
            action_left := fun x c m => (F.obj x).2.monoidal c m
            action_right := fun x m d => (F.obj x).2.monoidal m d
            tensor := fun x y c => ?_ }, fun _ _ => rfl⟩
  change ((F.obj (x ⊗ y)).2.β c).hom = (δ F x y).f ▷ c ≫
    (α_ (F.obj x).1 (F.obj y).1 c).hom ≫
    (F.obj x).1 ◁ ((F.obj y).2.β c).hom ≫
    (α_ (F.obj x).1 c (F.obj y).1).inv ≫
    ((F.obj x).2.β c).hom ▷ (F.obj y).1 ≫
    (α_ c (F.obj x).1 (F.obj y).1).hom ≫ c ◁ (μ F x y).f
  have h1 := (δ F x y).comm c
  have h2 : (δ F x y).f ≫ (μ F x y).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
  calc ((F.obj (x ⊗ y)).2.β c).hom
      = ((F.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ F x y).f ≫ c ◁ (μ F x y).f := by
        rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
    _ = (δ F x y).f ▷ c ≫ ((F.obj x ⊗ F.obj y).2.β c).hom ≫ c ◁ (μ F x y).f := by
        rw [← reassoc_of% h1]
    _ = _ := by simp [Center.tensor_β]

end CategoryTheory.BrTensFurtherChecks

import Canon.CategoryTheory.Monoidal.Braided.BrTens
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.TwistedRep
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe w v u u₁ v₁

namespace CategoryTheory.BrTensSanity

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear Pr

section Central

variable {k : Type w} [CommRing k] {A B C : Pr.{w, v, u} k} [MonoidalCategory A]
  [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory B] [BraidedCategory B]
  [IsTensorCategory k B] [MonoidalCategory C] [IsTensorCategory k C]

/-- On the `B`-factor the central functor is braided for the *reversed* braiding of `B`: it sends
`(𝟙, β_{b',b}⁻¹)` to the braiding of `Z(C)` (fails if `B` enters with its own braiding).
Catalogue: qt-not-a-b-algebra-and-a-b-central-structure-abbreviation. -/
theorem centralStructure_map_braiding_snd (σ : CentralStructure A B C) (b b' : B) :
    σ.functor.map (Prod.mk (𝟙 (𝟙_ A ⊗ 𝟙_ A)) (β_ b' b).inv :
        ((𝟙_ A, b) : A × B) ⊗ (𝟙_ A, b') ⟶ (𝟙_ A, b') ⊗ (𝟙_ A, b)) =
      δ σ.functor (𝟙_ A, b) (𝟙_ A, b') ≫
        (β_ (σ.functor.obj (𝟙_ A, b)) (σ.functor.obj (𝟙_ A, b'))).hom ≫
          μ σ.functor (𝟙_ A, b') (𝟙_ A, b) := by
  rw [← σ.map_braiding]
  congr 1
  ext
  · simp [unitors_inv_equal]
  · simp

/-- The images of `A` and of `B` centralise each other in `Z(C)`: the double braiding of
`F(a, 𝟙)` and `F(𝟙, b)` is the identity (fails if the central functor is only monoidal).
Catalogue: qt-not-a-b-algebra-and-a-b-central-structure-abbreviation. -/
theorem centralStructure_monodromy (σ : CentralStructure A B C) (a : A) (b : B) :
    (β_ (σ.functor.obj (a, 𝟙_ B)) (σ.functor.obj (𝟙_ A, b))).hom ≫
      (β_ (σ.functor.obj (𝟙_ A, b)) (σ.functor.obj (a, 𝟙_ B))).hom = 𝟙 _ := by
  have h1 := σ.map_braiding (a, 𝟙_ B) (𝟙_ A, b)
  have h2 := σ.map_braiding (𝟙_ A, b) (a, 𝟙_ B)
  have e : (δ σ.functor (a, 𝟙_ B) (𝟙_ A, b) ≫
        (β_ (σ.functor.obj (a, 𝟙_ B)) (σ.functor.obj (𝟙_ A, b))).hom ≫
          μ σ.functor (𝟙_ A, b) (a, 𝟙_ B)) ≫
      (δ σ.functor (𝟙_ A, b) (a, 𝟙_ B) ≫
        (β_ (σ.functor.obj (𝟙_ A, b)) (σ.functor.obj (a, 𝟙_ B))).hom ≫
          μ σ.functor (a, 𝟙_ B) (𝟙_ A, b)) = 𝟙 _ := by
    rw [← h1, ← h2, ← Functor.map_comp, ← Functor.map_id]
    congr 1
    ext <;> simp
  calc _ = μ σ.functor (a, 𝟙_ B) (𝟙_ A, b) ≫
        ((δ σ.functor (a, 𝟙_ B) (𝟙_ A, b) ≫
            (β_ (σ.functor.obj (a, 𝟙_ B)) (σ.functor.obj (𝟙_ A, b))).hom ≫
              μ σ.functor (𝟙_ A, b) (a, 𝟙_ B)) ≫
          (δ σ.functor (𝟙_ A, b) (a, 𝟙_ B) ≫
            (β_ (σ.functor.obj (𝟙_ A, b)) (σ.functor.obj (a, 𝟙_ B))).hom ≫
              μ σ.functor (a, 𝟙_ B) (𝟙_ A, b))) ≫ δ σ.functor (a, 𝟙_ B) (𝟙_ A, b) := by simp
    _ = 𝟙 _ := by rw [e]; simp

/-- Degenerate case: the central functor sends `(0, b)` to a zero object of `C` (fails if the
functor is not asked to be additive in each variable).
Catalogue: qt-not-a-b-algebra-and-a-b-central-structure-abbreviation. -/
theorem centralStructure_isZero_of_isZero_left (σ : CentralStructure A B C) {a : A}
    (ha : IsZero a) (b : B) : IsZero (σ.functor.obj (a, b)).1 := by
  obtain ⟨_, _, _⟩ := σ.isBilinearCocontinuous.2 b
  exact Functor.map_isZero ((Functor.curryObj (σ.functor ⋙ Center.forget C)).flip.obj b) ha

/-- The regular `C`-`C`-bimodule, with the associator as middle associativity. -/
abbrev selfBimodule : BimoduleCategory C C C where
  isBilinearCocontinuous_leftAction := IsTensorCategory.isBilinearCocontinuous_tensor
  isBilinearCocontinuous_rightAction := IsTensorCategory.isBilinearCocontinuous_tensor
  middleAssoc := fun a m b => α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

/-- The regular bimodule `C` is centered over any central structure, with centering the
half-braidings `F x ⊗ c ≅ c ⊗ F x` (fails if the tensor condition composes `η x` before `η y`, the
order not matching the half-braiding of `F x ⊗ F y`, or if either action square is mis-oriented).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem exists_centeredStructure_self (σ : CentralStructure A B C) :
    letI : BimoduleCategory C C C := selfBimodule
    ∃ s : CenteredStructure σ.functor σ.functor C, ∀ x c, s.η x c = (σ.functor.obj x).2.β c := by
  let _inst : BimoduleCategory C C C := selfBimodule
  refine ⟨{ η := fun x c => (σ.functor.obj x).2.β c
            naturality_left := fun f m => (σ.functor.map f).comm m
            naturality_right := fun x _ _ g => (σ.functor.obj x).2.naturality g
            action_left := fun x c m => (σ.functor.obj x).2.monoidal c m
            action_right := fun x m d => (σ.functor.obj x).2.monoidal m d
            tensor := fun x y c => ?_ }, fun _ _ => rfl⟩
  change ((σ.functor.obj (x ⊗ y)).2.β c).hom = (δ σ.functor x y).f ▷ c ≫
    (α_ (σ.functor.obj x).1 (σ.functor.obj y).1 c).hom ≫
    (σ.functor.obj x).1 ◁ ((σ.functor.obj y).2.β c).hom ≫
    (α_ (σ.functor.obj x).1 c (σ.functor.obj y).1).inv ≫
    ((σ.functor.obj x).2.β c).hom ▷ (σ.functor.obj y).1 ≫
    (α_ c (σ.functor.obj x).1 (σ.functor.obj y).1).hom ≫ c ◁ (μ σ.functor x y).f
  have h1 := (δ σ.functor x y).comm c
  have h2 : (δ σ.functor x y).f ≫ (μ σ.functor x y).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
  calc ((σ.functor.obj (x ⊗ y)).2.β c).hom
      = ((σ.functor.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ σ.functor x y).f ≫
          c ◁ (μ σ.functor x y).f := by
        rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
    _ = (δ σ.functor x y).f ▷ c ≫ ((σ.functor.obj x ⊗ σ.functor.obj y).2.β c).hom ≫
          c ◁ (μ σ.functor x y).f := by
        rw [← reassoc_of% h1]
    _ = _ := by simp [Center.tensor_β]

end Central

/-- **A braided tensor category is centred over itself by its braiding**: over the functor
`x ↦ (x, β_{x,-})` into the centre, the regular bimodule has the centering `η_{x,m} = β_{x,m}`.
The hexagon for `β_{x ⊗ y, m}` composes `β_{y,m}` and then `β_{x,m}`; the other route differs by
the double braiding of `x` and `y`. -/
theorem exists_centeredStructure_ofBraided {C : Pr.{0, 0, 1} ℚ} [MonoidalCategory C]
    [BraidedCategory C] [IsTensorCategory ℚ C] [BimoduleCategory C C C]
    (hα : ∀ a m b : C, BimoduleAction.middleAssoc a m b = α_ a m b) :
    ∃ s : CenteredStructure (Center.ofBraided C) (Center.ofBraided C) C,
      ∀ x m : C, (s.η x m).hom = (β_ x m).hom := by
  refine ⟨{ η := fun x m => β_ x m
            naturality_left := fun f m => BraidedCategory.braiding_naturality_left f m
            naturality_right := fun x _ _ g => BraidedCategory.braiding_naturality_right x g
            action_left := fun x c m => ?_
            action_right := fun x m d => ?_
            tensor := fun x y m => ?_ }, fun _ _ => rfl⟩
  · rw [hα]
    exact ((Center.ofBraided C).obj x).2.monoidal c m
  · rw [hα]
    exact ((Center.ofBraided C).obj x).2.monoidal m d
  · rw [hα, Center.ofBraided_δ_f, Center.ofBraided_μ_f]
    change (β_ (x ⊗ y) m).hom = 𝟙 (x ⊗ y) ▷ m ≫ (α_ x y m).hom ≫ x ◁ (β_ y m).hom ≫
      (α_ x m y).inv ≫ (β_ x m).hom ▷ y ≫ (α_ m x y).hom ≫ m ◁ 𝟙 (x ⊗ y)
    simp [BraidedCategory.braiding_tensor_left_hom]

/-- **The left action law excludes a mixed pair of half-braidings.** Let `x` act on the left
through the reversed braiding and on the right through the braiding. If the braiding itself is a
centering of the regular bimodule between these, the braiding is symmetric: the law at `c ⊙ m`
compares `β_{y,c}` with the inverse of `β_{c,y}`. The braiding meets the other two laws and is
natural, so this fails when the left action law is dropped. -/
theorem braiding_symmetric_of_centeredStructure_reverse_left {C : Pr.{0, 0, 1} ℚ}
    [MonoidalCategory C] [BraidedCategory C] [IsTensorCategory ℚ C] [BimoduleCategory C C C]
    (hα : ∀ a m b : C, BimoduleAction.middleAssoc a m b = α_ a m b)
    (s : CenteredStructure (@Center.ofBraided C _ _ (reverseBraiding C)) (Center.ofBraided C) C)
    (hs : ∀ x m : C, (s.η x m).hom = (β_ x m).hom) (y c : C) :
    (β_ y c).hom ≫ (β_ c y).hom = 𝟙 (y ⊗ c) := by
  have key := s.action_left y c (𝟙_ C)
  rw [hs, hs, hα] at key
  change (β_ y (c ⊗ 𝟙_ C)).hom = (α_ y c (𝟙_ C)).inv ≫ (β_ c y).inv ▷ 𝟙_ C ≫
    (α_ c y (𝟙_ C)).hom ≫ c ◁ (β_ y (𝟙_ C)).hom ≫ (α_ c (𝟙_ C) y).inv at key
  have h : (β_ y c).hom = (β_ c y).inv := by
    have h0 : (β_ y c).hom = y ◁ (ρ_ c).inv ≫ (β_ y (c ⊗ 𝟙_ C)).hom ≫ (ρ_ c).hom ▷ y := by
      rw [← BraidedCategory.braiding_naturality_right, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        whiskerLeft_id, Category.id_comp]
    rw [h0, key, braiding_tensorUnit_right]
    monoidal
  rw [h, Iso.inv_hom_id]

/-- **The right action law excludes the opposite mixed pair.** Let `x` act on the left through the
braiding and on the right through the reversed braiding. If the braiding itself is a centering
between these, the braiding is symmetric, by the law at `m ⊙ d`. This fails when the right action
law is dropped. -/
theorem braiding_symmetric_of_centeredStructure_reverse_right {C : Pr.{0, 0, 1} ℚ}
    [MonoidalCategory C] [BraidedCategory C] [IsTensorCategory ℚ C] [BimoduleCategory C C C]
    (hα : ∀ a m b : C, BimoduleAction.middleAssoc a m b = α_ a m b)
    (s : CenteredStructure (Center.ofBraided C) (@Center.ofBraided C _ _ (reverseBraiding C)) C)
    (hs : ∀ x m : C, (s.η x m).hom = (β_ x m).hom) (y d : C) :
    (β_ y d).hom ≫ (β_ d y).hom = 𝟙 (y ⊗ d) := by
  have key := s.action_right y (𝟙_ C) d
  rw [hs, hs, hα] at key
  change (β_ y (𝟙_ C ⊗ d)).hom = (α_ y (𝟙_ C) d).inv ≫ (β_ y (𝟙_ C)).hom ▷ d ≫
    (α_ (𝟙_ C) y d).hom ≫ 𝟙_ C ◁ (β_ d y).inv ≫ (α_ (𝟙_ C) d y).inv at key
  have h : (β_ y d).hom = (β_ d y).inv := by
    have h0 : (β_ y d).hom = y ◁ (λ_ d).inv ≫ (β_ y (𝟙_ C ⊗ d)).hom ≫ (λ_ d).hom ▷ y := by
      rw [← BraidedCategory.braiding_naturality_right, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        whiskerLeft_id, Category.id_comp]
    rw [h0, key, braiding_tensorUnit_right]
    monoidal
  rw [h, Iso.inv_hom_id]

/-- A centering is determined on a direct summand by its value on the whole: for `i ≫ p = 𝟙` the
isomorphism at `m` is the one at `m'` composed with `i` and `p`. Fails if a centering is not natural
in the object of the bimodule category.
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem centeredStructure_η_retract {X : Type} [Category.{0} X] [MonoidalCategory X]
    {C D M : Pr.{0, 0, 1} ℚ} [MonoidalCategory C] [IsTensorCategory ℚ C] [MonoidalCategory D]
    [IsTensorCategory ℚ D] {F : X ⥤ Center C} [F.Monoidal] {G : X ⥤ Center D} [G.Monoidal]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    (s : CenteredStructure F G M) (x : X) {m m' : M} (i : m ⟶ m') (p : m' ⟶ m)
    (h : i ≫ p = 𝟙 m) :
    (s.η x m).hom = (F.obj x).1 ⊴ₗ i ≫ (s.η x m').hom ≫ p ⊵ᵣ (G.obj x).1 := by
  rw [← s.naturality_right x p, ← MonoidalLeftAction.actionHomRight_comp_assoc, h,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp]

section Centered

variable {k : Type w} [CommRing k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {C D E : Pr.{w, v, u} k} [MonoidalCategory C] [IsTensorCategory k C] [MonoidalCategory D]
  [IsTensorCategory k D] [MonoidalCategory E] [IsTensorCategory k E]
  {F : X ⥤ Center C} [F.Monoidal] {G : X ⥤ Center D} [G.Monoidal] {H : X ⥤ Center E}
  [H.Monoidal] {M N : Pr.{w, v, u} k} [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- An isomorphism `φ : a ⊙ m ≅ m ⊙ b`, with `a` and `b` isomorphic to the units, that
satisfies the naturality square at `λ_ 𝟙` and the tensor law at `𝟙 ⊗ 𝟙` is the unit composite. -/
theorem unit_aux {a a₂ : C} {b b₂ : D} {m : M} (p : a ≅ 𝟙_ C) (q : 𝟙_ D ≅ b)
    (δ' : a₂ ≅ a ⊗ a) (μ' : b ⊗ b ≅ b₂) {fl : a₂ ⟶ a} {gl : b₂ ⟶ b}
    (hF : fl = δ'.hom ≫ p.hom ▷ a ≫ (λ_ a).hom) (hG : μ'.hom ≫ gl = q.inv ▷ b ≫ (λ_ b).hom)
    (φ : a ⊙ₗ m ≅ m ⊙ᵣ b) {φ₂ : a₂ ⊙ₗ m ⟶ m ⊙ᵣ b₂}
    (hnat : fl ⊵ₗ m ≫ φ.hom = φ₂ ≫ m ⊴ᵣ gl)
    (htensor : φ₂ = δ'.hom ⊵ₗ m ≫ (αₗ a a m).hom ≫ a ⊴ₗ φ.hom ≫
      (BimoduleAction.middleAssoc a m b).inv ≫ φ.hom ⊵ᵣ b ≫ (αᵣ m b b).inv ≫ m ⊴ᵣ μ'.hom) :
    φ.hom = p.hom ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ q.hom := by
  have hG' : gl = μ'.inv ≫ q.inv ▷ b ≫ (λ_ b).hom := by rw [← hG, Iso.inv_hom_id_assoc]
  subst hF hG' htensor
  have h := congrArg (δ'.inv ⊵ₗ m ≫ ·) hnat
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
    Category.assoc, MonoidalLeftAction.inv_hom_actionHomLeft_assoc,
    MonoidalRightAction.actionHomRight_hom_inv_assoc] at h
  have h1 : (p.hom ▷ a) ⊵ₗ m ≫ (λ_ a).hom ⊵ₗ m ≫ φ.hom =
      (αₗ a a m).hom ≫ a ⊴ₗ φ.hom ≫ p.hom ⊵ₗ (m ⊙ᵣ b) ≫ (λₗ (m ⊙ᵣ b)).hom := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, leftUnitor_actionHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc,
      MonoidalLeftAction.actionUnitIso_hom_naturality, MonoidalLeftAction.action_exchange_assoc]
  have h2 : p.hom ⊵ₗ (m ⊙ᵣ b) ≫ (λₗ (m ⊙ᵣ b)).hom = (BimoduleAction.middleAssoc a m b).inv ≫
      (p.hom ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ b := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (BimoduleAction.middleAssoc_naturality_left p.hom m b),
      BimoduleAction.triangle_left, MonoidalRightAction.comp_actionHomLeft]
  have h3 : φ.hom ⊵ᵣ b ≫ (αᵣ m b b).inv ≫ m ⊴ᵣ (q.inv ▷ b) ≫ m ⊴ᵣ (λ_ b).hom =
      (φ.hom ≫ m ⊴ᵣ q.inv ≫ (ρᵣ m).hom) ⊵ᵣ b := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight, actionHom_leftUnitor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.comp_actionHomLeft]

  rw [h1, h2, h3, cancel_epi, cancel_epi, Iso.cancel_iso_inv_left] at h
  have faithful : ∀ {Y : M} (g g' : Y ⟶ m), g ⊵ᵣ b = g' ⊵ᵣ b → g = g' := by
    intro Y g g' hg
    have e : ∀ g : Y ⟶ m, g = (ρᵣ Y).inv ≫ Y ⊴ᵣ q.hom ≫ g ⊵ᵣ b ≫ m ⊴ᵣ q.inv ≫ (ρᵣ m).hom := by
      intro g
      rw [← MonoidalRightAction.action_exchange_assoc,
        ← MonoidalRightAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
        MonoidalRightAction.actionHomRight_id, Category.id_comp,
        ← MonoidalRightAction.actionUnitIso_hom_naturality, Iso.inv_hom_id_assoc]
    rw [e g, e g', hg]
  rw [← Category.assoc, faithful _ _ h]
  simp

/-- At the unit object the centering is the composite of unit constraints,
`η_{𝟙, m} = η_F ⊵ m ≫ λₗ ≫ ρᵣ⁻¹ ≫ m ⊴ ε_G` (a consequence of naturality in `x` and the tensor
law; fails if the tensor law composes `η x` before `η y`, or if either is dropped).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem centeredStructure_η_unit (s : CenteredStructure F G M) (m : M) :
    (s.η (𝟙_ X) m).hom = (η F).f ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ (ε G).f := by
  let p : (F.obj (𝟙_ X)).1 ≅ 𝟙_ C :=
    ⟨(η F).f, (ε F).f, congrArg Center.Hom.f (Functor.Monoidal.η_ε F),
      congrArg Center.Hom.f (Functor.Monoidal.ε_η F)⟩
  let q : 𝟙_ D ≅ (G.obj (𝟙_ X)).1 :=
    ⟨(ε G).f, (η G).f, congrArg Center.Hom.f (Functor.Monoidal.ε_η G),
      congrArg Center.Hom.f (Functor.Monoidal.η_ε G)⟩
  exact unit_aux p q ((Center.forget C).mapIso (Functor.Monoidal.μIso F _ _).symm)
    ((Center.forget D).mapIso (Functor.Monoidal.μIso G _ _))
    (congrArg Center.Hom.f (Functor.Monoidal.map_leftUnitor F (𝟙_ X)))
    (congrArg Center.Hom.f (by rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc] :
      μ G (𝟙_ X) (𝟙_ X) ≫ G.map (λ_ (𝟙_ X)).hom = η G ▷ G.obj (𝟙_ X) ≫ (λ_ _).hom))
    (s.η (𝟙_ X) m) (s.naturality_left (λ_ (𝟙_ X)).hom m) (s.tensor _ _ m)

end Centered

/-- Degenerate case over `ℚ`, objects in `Pr.{0, 0, 1} ℚ` (the universes of `Vect_ℚ`): the central
functor sends `(0, b)` to a zero object of `C`. Fails if the functor is not asked to be additive
in each variable: `(a, b) ↦ b` on `Vect_ℚ` is then a central structure sending `(0, ℚ)` to `ℚ`.
Catalogue: qt-not-a-b-algebra-and-a-b-central-structure-abbreviation. -/
theorem centralStructure_isZero_of_isZero_left_rat {A B C : Pr.{0, 0, 1} ℚ}
    [MonoidalCategory A] [BraidedCategory A] [IsTensorCategory ℚ A] [MonoidalCategory B]
    [BraidedCategory B] [IsTensorCategory ℚ B] [MonoidalCategory C] [IsTensorCategory ℚ C]
    (σ : CentralStructure A B C) {a : A} (ha : IsZero a) (b : B) :
    IsZero (σ.functor.obj (a, b)).1 := by
  obtain ⟨_, _, _⟩ := σ.isBilinearCocontinuous.2 b
  exact Functor.map_isZero ((Functor.curryObj (σ.functor ⋙ Center.forget C)).flip.obj b) ha

section Examples

open PrTensorLemmas

/-- The rational vector spaces, an object of `Pr`. -/
noncomputable abbrev vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk ℚ _ (ModuleCat.{0} ℚ) _ _ _ (isLocallyPresentable_moduleCat ℚ)

/-- The rational representations of the Klein four-group `ℤˣ × ℤˣ`, an object of
`Pr`. -/
noncomputable abbrev kleinPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk ℚ _ (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)) _ _ _ (isLocallyPresentable_action ℚ (ℤˣ × ℤˣ))

/-- The rational vector spaces are a tensor category in `Pr`. -/
theorem isTensorCategory_vectPr : IsTensorCategory ℚ vectPr :=
  ⟨⟨fun X => ⟨(inferInstance : (tensorLeft X).Additive),
      (inferInstance : (tensorLeft X).Linear ℚ),
      (PrTensor.isPrTensor_moduleCat ℚ).preservesColimits_tensorLeft X⟩,
    fun Y => ⟨(inferInstance : (tensorRight Y).Additive),
      (inferInstance : (tensorRight Y).Linear ℚ),
      (PrTensor.isPrTensor_moduleCat ℚ).preservesColimits_tensorRight Y⟩⟩⟩

/-- The rational representations of the Klein four-group are a tensor category in
`Pr`. -/
theorem isTensorCategory_kleinPr : IsTensorCategory ℚ kleinPr :=
  ⟨⟨fun X => ⟨(inferInstance : (tensorLeft X).Additive),
      (inferInstance : (tensorLeft X).Linear ℚ),
      (isPrTensor_action ℚ (ℤˣ × ℤˣ)).preservesColimits_tensorLeft X⟩,
    fun Y => ⟨(inferInstance : (tensorRight Y).Additive),
      (inferInstance : (tensorRight Y).Linear ℚ),
      (isPrTensor_action ℚ (ℤˣ × ℤˣ)).preservesColimits_tensorRight Y⟩⟩⟩

attribute [local instance] isTensorCategory_vectPr isTensorCategory_kleinPr

/-- The listed example: the rational vector spaces are a `Vect_ℚ`–`Vect_ℚ`-algebra. There is a
central structure on `Vect_ℚ` over `Vect_ℚ` on both sides whose central functor sends `(a, b)`
to `a ⊗ b`, made an object of the centre by the symmetry of `a ⊗ b` with each `x`. -/
theorem exists_centralStructure_vect :
    ∃ σ : CentralStructure vectPr vectPr vectPr,
      σ.functor = tensor (ModuleCat.{0} ℚ) ⋙ Center.ofBraided (ModuleCat.{0} ℚ) := by
  have key : ∀ x₁ x₂ y₁ y₂ : ModuleCat.{0} ℚ, (β_ x₁ y₁).hom ⊗ₘ (β_ y₂ x₂).inv =
      tensorδ x₁ x₂ y₁ y₂ ≫ (β_ (x₁ ⊗ x₂) (y₁ ⊗ y₂)).hom ≫ tensorμ y₁ y₂ x₁ x₂ := by
    intro x₁ x₂ y₁ y₂
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction n using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => rfl
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  let Fσ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ ⥤ Center (ModuleCat.{0} ℚ) :=
    tensor _ ⋙ Center.ofBraided _
  refine ⟨{ functor := Fσ
            map_braiding := fun x y => by
              ext1
              simp only [Fσ, Functor.comp_map, Center.ofBraided_map_f, tensor_map, Center.comp_f,
                Functor.OplaxMonoidal.comp_δ, Functor.LaxMonoidal.comp_μ, Center.ofBraided_δ_f,
                Center.ofBraided_μ_f, tensor_δ, tensor_μ, Functor.comp_obj]
              exact key x.1 x.2 y.1 y.2
            isBilinearCocontinuous := by
              obtain ⟨h1, h2⟩ := isTensorCategory_vectPr.isBilinearCocontinuous_tensor
              refine ⟨fun X => ?_, fun Y => ?_⟩
              · obtain ⟨hA, hL, hP⟩ := h1 X
                let e : (curriedTensor vectPr).obj X ≅
                    (Functor.curryObj (Fσ ⋙ Center.forget vectPr)).obj X :=
                  NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
                    simp only [Fσ, Functor.curryObj, Iso.refl_hom]
                    exact (Category.comp_id _).trans ((Category.id_comp _).trans (by simp)).symm)
                exact ⟨Functor.additive_of_iso (e := e), Functor.linear_of_iso (R := ℚ) (e := e),
                  preservesColimits_of_natIso e⟩
              · obtain ⟨hA, hL, hP⟩ := h2 Y
                let e : (curriedTensor vectPr).flip.obj Y ≅
                    (Functor.curryObj (Fσ ⋙ Center.forget vectPr)).flip.obj Y :=
                  NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
                    simp only [Fσ, Functor.curryObj, Iso.refl_hom]
                    exact (Category.comp_id _).trans ((Category.id_comp _).trans (by simp)).symm)
                exact ⟨Functor.additive_of_iso (e := e), Functor.linear_of_iso (R := ℚ) (e := e),
                  preservesColimits_of_natIso e⟩ }, rfl⟩

/-- An example with a braiding that is not symmetric: the rational representations of the Klein
four-group with their twisted braiding `c` are an algebra over themselves on both sides. The
central functor is `(a, b) ↦ (a, c_{a,-}) ⊗ (b, c_{-,b}⁻¹)`: the second factor goes to the centre
by the reversed braiding. -/
theorem exists_centralStructure_klein [b : BraidedCategory kleinPr] (hb : b = kleinBraiding ℚ) :
    ∃ σ : CentralStructure kleinPr kleinPr kleinPr, σ.functor = regularFunctor kleinPr := by
  subst hb
  let _ : BraidedCategory (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)) := kleinBraiding ℚ
  have hB := isCocontinuousBilinear_regularFunctor ℚ (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))
    (isPrTensor_action ℚ (ℤˣ × ℤˣ))
  let _ := regularFunctorMonoidal (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))
  exact ⟨{ functor := regularFunctor (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))
           map_braiding := fun x y => by
             have h1 := isProdBraided_regularFunctor (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))
               x.1 y.1 x.2 y.2
             rw [← h1, Functor.Monoidal.δ_μ_assoc]
             rfl
           isBilinearCocontinuous :=
             ⟨fun X => ⟨(hB.1 X).1, (hB.1 X).2.1, (hB.1 X).2.2⟩,
               fun Y => ⟨(hB.2 Y).1, (hB.2 Y).2.1, (hB.2 Y).2.2⟩⟩ }, rfl⟩

/-- The reversal on the second factor cannot be left out. If the functor
`(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{b,-})`, which sends both factors to the centre by the braiding
itself, is the central functor of a central structure on a braided tensor category over itself
on both sides, then the braiding is symmetric. -/
theorem braiding_symmetric_of_centralStructure_ofBraided_prod {k : Type w} [CommRing k]
    {C : Pr.{w, v, u} k} [MonoidalCategory C] [BraidedCategory C] [IsTensorCategory k C]
    (σ : CentralStructure C C C)
    (hσ : σ.functor = (Center.ofBraided C).prod (Center.ofBraided C) ⋙ tensor (Center C))
    (x y : C) : (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) := by
  have key := centralStructure_monodromy σ x y
  rw [hσ] at key
  exact centralize_of_centralize_ofBraided C
    ((TensorCat.Centralize.of_iso_left
      ((sectLCompProdCompTensorIso (Center.ofBraided C) (Center.ofBraided C)).app x)
        key).of_iso_right
      ((sectRCompProdCompTensorIso (Center.ofBraided C) (Center.ofBraided C)).app y))

/-- A monoidal functor to the centre that is not central. On the rational representations of the
Klein four-group with their twisted braiding `c`, the functor
`(a, b) ↦ (a, c_{a,-}) ⊗ (b, c_{b,-})`, which sends both factors to the centre by `c` itself, is
the central functor of no central structure: the images of the two sign characters do not
centralise each other, because `c` is not symmetric. -/
theorem not_exists_centralStructure_klein_unreversed [b : BraidedCategory kleinPr]
    (hb : b = kleinBraiding ℚ) :
    ¬ ∃ σ : CentralStructure kleinPr kleinPr kleinPr,
      σ.functor = (Center.ofBraided kleinPr).prod (Center.ofBraided kleinPr) ⋙
        tensor (Center kleinPr) := by
  subst hb
  let _ : BraidedCategory (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)) := kleinBraiding ℚ
  rintro ⟨σ, hσ⟩
  exact kleinBraiding_not_symmetric ℚ
    (braiding_symmetric_of_centralStructure_ofBraided_prod σ hσ (charRep (kleinChar₁ ℚ))
      (charRep (kleinChar₂ ℚ)))

/-- The reversal of the braiding of the second factor matters. Take pairs of a rational vector
space `V` and a representation `x` of the Klein four-group with its twisted braiding `c`, and the
functor `(V, x) ↦ V ⊗ x` sent to the centre by `c` itself, with its standard monoidal structure.
It is not a central structure over `Vect_ℚ` and the representations with the braiding `c`: it is
braided for `c` on the second factor and not for the reverse of `c`, and `c` is not symmetric. -/
theorem not_exists_centralStructure_trivTensor [b : BraidedCategory kleinPr]
    (hb : b = kleinBraiding ℚ) [m : (trivTensor ℚ (ℤˣ × ℤˣ)).Monoidal]
    (hm : m = trivTensorMonoidal ℚ (g := ((-1, 1) : ℤˣ × ℤˣ)) (h := (1, -1)) (by decide)
      (by decide)) :
    ¬ ∃ σ : CentralStructure vectPr kleinPr kleinPr,
      σ.functor = trivTensor ℚ (ℤˣ × ℤˣ) ⋙ Center.ofBraided kleinPr ∧
        HEq σ.monoidal
          (Functor.Monoidal.instComp (trivTensor ℚ (ℤˣ × ℤˣ)) (Center.ofBraided kleinPr)) := by
  subst hb hm
  let _ : BraidedCategory (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)) := kleinBraiding ℚ
  let _ : (trivTensor ℚ (ℤˣ × ℤˣ)).Monoidal :=
    trivTensorMonoidal ℚ (g := ((-1, 1) : ℤˣ × ℤˣ)) (h := (1, -1)) (by decide) (by decide)
  have hg : ((-1, 1) : ℤˣ × ℤˣ) * (-1, 1) = 1 := by decide
  have hh : ((1, -1) : ℤˣ × ℤˣ) * (1, -1) = 1 := by decide
  let _ : (Center.ofBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))).Braided :=
    ofBraidedBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))
  rintro ⟨⟨F, hbr, hbil⟩, hσ, hM⟩
  dsimp only at hσ hM
  subst hσ
  obtain rfl := eq_of_heq hM
  have key := hbr (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₁ ℚ))
    (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₂ ℚ))
  have h1 := TensorCat.comp_braided_braiding (trivTensor ℚ (ℤˣ × ℤˣ))
    (Center.ofBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)))
    (isProdBraided_trivTensor ℚ hg hh) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))
    (charRep (kleinChar₁ ℚ)) (charRep (kleinChar₂ ℚ))
  have hm : δ (trivTensor ℚ (ℤˣ × ℤˣ) ⋙ Center.ofBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)))
        (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₁ ℚ))
        (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₂ ℚ)) ≫
      (β_ ((trivTensor ℚ (ℤˣ × ℤˣ) ⋙
            Center.ofBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))).obj
              (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₁ ℚ)))
          ((trivTensor ℚ (ℤˣ × ℤˣ) ⋙
            Center.ofBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))).obj
              (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₂ ℚ)))).hom ≫
        μ (trivTensor ℚ (ℤˣ × ℤˣ) ⋙ Center.ofBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)))
          (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₂ ℚ))
          (𝟙_ (ModuleCat.{0} ℚ), charRep (kleinChar₁ ℚ)) =
      (trivTensor ℚ (ℤˣ × ℤˣ) ⋙ Center.ofBraided (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ))).map
        (Prod.mkHom (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom
          (β_ (charRep (kleinChar₁ ℚ)) (charRep (kleinChar₂ ℚ))).hom) := by
    rw [← h1, Functor.Monoidal.δ_μ_assoc]
  have hβ : (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have cancel : ∀ {Y Y' : Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)} (g₁ g₂ : Y ⟶ Y'),
      (trivTensor ℚ (ℤˣ × ℤˣ)).map
          (Prod.mkHom (𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))) g₁) =
        (trivTensor ℚ (ℤˣ × ℤˣ)).map
          (Prod.mkHom (𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))) g₂) → g₁ = g₂ := by
    intro Y Y' g₁ g₂ hg12
    have hc : ∀ g : Y ⟶ Y',
        ((Functor.curry.obj (trivTensor ℚ (ℤˣ × ℤˣ))).obj (ModuleCat.of ℚ ℚ)).map g =
          (trivTensor ℚ (ℤˣ × ℤˣ)).map
              (Prod.mkHom (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (𝟙 Y)) ≫
            (trivTensor ℚ (ℤˣ × ℤˣ)).map
                (Prod.mkHom (𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))) g) ≫
              (trivTensor ℚ (ℤˣ × ℤˣ)).map
                (Prod.mkHom (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (𝟙 Y')) := by
      intro g
      rw [← Functor.map_comp, ← Functor.map_comp]
      change (trivTensor ℚ (ℤˣ × ℤˣ)).map (Prod.mkHom (𝟙 _) g) = _
      congr 1
      refine Prod.ext ?_ ?_
      · simp
        rfl
      · simp
    have h3 : ((Functor.curry.obj (trivTensor ℚ (ℤˣ × ℤˣ))).obj (ModuleCat.of ℚ ℚ)).map g₁ =
        ((Functor.curry.obj (trivTensor ℚ (ℤˣ × ℤˣ))).obj (ModuleCat.of ℚ ℚ)).map g₂ := by
      rw [hc g₁, hc g₂, hg12]
    have n1 := (trivTensorUnitIso ℚ (ℤˣ × ℤˣ)).hom.naturality g₁
    have n2 := (trivTensorUnitIso ℚ (ℤˣ × ℤˣ)).hom.naturality g₂
    rw [h3] at n1
    exact (cancel_epi ((trivTensorUnitIso ℚ (ℤˣ × ℤˣ)).hom.app Y)).1 (n1.symm.trans n2)
  have e1 := congrArg Center.Hom.f (key.trans hm)
  have e2 : (trivTensor ℚ (ℤˣ × ℤˣ)).map
        (Prod.mkHom (𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)))
          (β_ (charRep (kleinChar₂ ℚ)) (charRep (kleinChar₁ ℚ))).inv) =
      (trivTensor ℚ (ℤˣ × ℤˣ)).map
        (Prod.mkHom (𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)))
          (β_ (charRep (kleinChar₁ ℚ)) (charRep (kleinChar₂ ℚ))).hom) := by
    have e1' : (trivTensor ℚ (ℤˣ × ℤˣ)).map
          (Prod.mkHom (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom
            (β_ (charRep (kleinChar₂ ℚ)) (charRep (kleinChar₁ ℚ))).inv) =
        (trivTensor ℚ (ℤˣ × ℤˣ)).map
          (Prod.mkHom (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom
            (β_ (charRep (kleinChar₁ ℚ)) (charRep (kleinChar₂ ℚ))).hom) := e1
    rw [hβ] at e1'
    exact e1'
  have e3 := cancel _ _ e2
  refine kleinBraiding_not_symmetric ℚ ?_
  change (β_ (charRep (kleinChar₁ ℚ)) (charRep (kleinChar₂ ℚ))).hom ≫
    (β_ (charRep (kleinChar₂ ℚ)) (charRep (kleinChar₁ ℚ))).hom = 𝟙 _
  rw [← e3, Iso.inv_hom_id]

/-- The regular bimodule of the rational representations of the Klein four-group with their twisted
braiding `c` is not centred by `c` when the left central structure is taken with the reversed
braiding and the right one with `c`. -/
theorem not_exists_centeredStructure_klein_reverse_left [b : BraidedCategory kleinPr]
    (hb : b = kleinBraiding ℚ) :
    letI : BimoduleCategory kleinPr kleinPr kleinPr := selfBimodule
    ¬ ∃ s : CenteredStructure (@Center.ofBraided kleinPr _ _ (reverseBraiding kleinPr))
        (Center.ofBraided kleinPr) kleinPr,
      ∀ x m : kleinPr, (s.η x m).hom = (β_ x m).hom := by
  subst hb
  let _inst : BimoduleCategory kleinPr kleinPr kleinPr := selfBimodule
  let _ : BraidedCategory (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)) := kleinBraiding ℚ
  rintro ⟨s, hs⟩
  exact kleinBraiding_not_symmetric ℚ
    (braiding_symmetric_of_centeredStructure_reverse_left (C := kleinPr) (fun _ _ _ => rfl) s hs
      (charRep (kleinChar₁ ℚ))
      (charRep (kleinChar₂ ℚ)))

/-- Nor is it centred by `c` with the roles exchanged: `c` on the left, reversed `c` on the right.
So each of the two action laws fails on its own for some natural monoidal family. -/
theorem not_exists_centeredStructure_klein_reverse_right [b : BraidedCategory kleinPr]
    (hb : b = kleinBraiding ℚ) :
    letI : BimoduleCategory kleinPr kleinPr kleinPr := selfBimodule
    ¬ ∃ s : CenteredStructure (Center.ofBraided kleinPr)
        (@Center.ofBraided kleinPr _ _ (reverseBraiding kleinPr)) kleinPr,
      ∀ x m : kleinPr, (s.η x m).hom = (β_ x m).hom := by
  subst hb
  let _inst : BimoduleCategory kleinPr kleinPr kleinPr := selfBimodule
  let _ : BraidedCategory (Action (ModuleCat.{0} ℚ) (ℤˣ × ℤˣ)) := kleinBraiding ℚ
  rintro ⟨s, hs⟩
  exact kleinBraiding_not_symmetric ℚ
    (braiding_symmetric_of_centeredStructure_reverse_right (C := kleinPr) (fun _ _ _ => rfl) s hs
      (charRep (kleinChar₁ ℚ))
      (charRep (kleinChar₂ ℚ)))

end Examples

end CategoryTheory.BrTensSanity

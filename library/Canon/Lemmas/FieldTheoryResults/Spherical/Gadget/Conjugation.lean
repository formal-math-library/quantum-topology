/-
A family of slides compatible with the products of a generating object makes a bimodule category
regular.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Extension
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.TensorCat.BimoduleBalanced
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Bimodule categories from slides at one object

Let `A₀`, `A₁`, `A₂` be right linear functors from a bimodule category `Z` over `C` to `C`, with
`A₀` an equivalence, and let invertible linear slides `G ⊗ A₂ z ⟶ A₁ (G ⊙ₗ z)`,
`G ⊗ A₁ z ⟶ A₀ (G ⊙ₗ z)` and `G ⊗ A₂ z ⟶ A₀ (G ⊙ₗ z)` be given at an object `G` that splits `C`,
the first two of which compose to the third along every morphism `G ⊗ G ⟶ G`. Then all three
slides extend to all objects of `C`, the extensions are multiplicative, and `A₀` is an equivalence
of bimodule categories.

* `FieldTheoryResults.Spherical.Gadget.nonempty_equivalence_regular_of_slides`: the statement.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear BimoduleCategory

universe w v u

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {Z : FinBimodCat k C C}

/-- The functors `z ↦ x ⊗ A z`, in the object `x`. -/
@[reducible]
def slideSource (A : Z.carrier ⥤ C.carrier) : C.carrier ⥤ Z.carrier ⥤ C.carrier :=
  curriedTensor C.carrier ⋙ (Functor.whiskeringLeft Z.carrier C.carrier C.carrier).obj A

/-- The functors `z ↦ B (x ⊙ₗ z)`, in the object `x`. -/
@[reducible]
def slideTarget (B : Z.carrier ⥤ C.carrier) : C.carrier ⥤ Z.carrier ⥤ C.carrier :=
  MonoidalLeftAction.curriedAction C.carrier Z.carrier ⋙
    (Functor.whiskeringRight Z.carrier Z.carrier C.carrier).obj B

/-- The sources of slides are additive in the object. -/
instance slideSource_additive (A : Z.carrier ⥤ C.carrier) : (slideSource A).Additive :=
  ⟨fun {_ _ f g} => NatTrans.ext (funext fun _ =>
    MonoidalPreadditive.add_whiskerRight f g)⟩

/-- The targets of slides are additive in the object. -/
instance slideTarget_additive (B : Z.carrier ⥤ C.carrier) [B.Additive] :
    (slideTarget B).Additive :=
  ⟨fun {x y f g} => NatTrans.ext (funext fun z => by
    change B.map ((f + g) ⊵ₗ z) = B.map (f ⊵ₗ z) + B.map (g ⊵ₗ z)
    have h := (Z.leftAction_bilinear.2 z).1.map_add (f := f) (g := g)
    rw [← B.map_add]
    exact congrArg B.map h)⟩

variable {G : C.carrier} (hG : Splits G)

include hG in
/-- Two natural families on a bimodule category agree when they agree at the objects acted on
by a splitting object. -/
theorem family_ext {P R : Z.carrier ⥤ C.carrier} [P.Additive] (a b : ∀ z, P.obj z ⟶ R.obj z)
    (ha : ∀ {z z'} (g : z ⟶ z'), P.map g ≫ a z' = a z ≫ R.map g)
    (hb : ∀ {z z'} (g : z ⟶ z'), P.map g ≫ b z' = b z ≫ R.map g)
    (h : ∀ z, a (G ⊙ₗ z) = b (G ⊙ₗ z)) (z : Z.carrier) : a z = b z := by
  obtain ⟨ι, _, p, q, hpq⟩ := hG (𝟙_ C.carrier)
  let F := (MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj z
  have : F.Additive := (Z.leftAction_bilinear.2 z).1
  have hs : (∑ i, p i ≫ q i) ⊵ₗ z = ∑ i, (p i ≫ q i) ⊵ₗ z := F.map_sum _ _
  have hz : 𝟙 z = ∑ i, ((λₗ z).inv ≫ p i ⊵ₗ z) ≫ q i ⊵ₗ z ≫ (λₗ z).hom := by
    calc 𝟙 z = (λₗ z).inv ≫ (∑ i, p i ≫ q i) ⊵ₗ z ≫ (λₗ z).hom := by simp [hpq]
      _ = _ := by simp [hs, Preadditive.comp_sum, Preadditive.sum_comp]
  rw [← Category.id_comp (a z), ← Category.id_comp (b z), ← P.map_id, hz, P.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [P.map_comp, Category.assoc]
  rw [← P.map_comp_assoc (q i ⊵ₗ z), ← P.map_comp_assoc (q i ⊵ₗ z), ha, hb, h]

variable {A B : Z.carrier ⥤ C.carrier}

include hG in
/-- A family of slides at a splitting object that is natural in both variables extends to all
objects, and the extension is invertible when the family is. -/
theorem exists_slide [B.Additive] (t : ∀ z, G ⊗ A.obj z ⟶ B.obj (G ⊙ₗ z))
    (ht : ∀ {z z'} (g : z ⟶ z'), G ◁ A.map g ≫ t z' = t z ≫ B.map (G ⊴ₗ g))
    (he : ∀ (e : G ⟶ G) z, e ▷ A.obj z ≫ t z = t z ≫ B.map (e ⊵ₗ z)) [∀ z, IsIso (t z)] :
    ∃ T : ∀ x z, x ⊗ A.obj z ⟶ B.obj (x ⊙ₗ z), T G = t ∧ (∀ x z, IsIso (T x z)) ∧
      (∀ {x y} (g : x ⟶ y) z, g ▷ A.obj z ≫ T y z = T x z ≫ B.map (g ⊵ₗ z)) ∧
      ∀ x {z z'} (g : z ⟶ z'), x ◁ A.map g ≫ T x z' = T x z ≫ B.map (x ⊴ₗ g) := by
  let j : (slideSource A).obj G ⟶ (slideTarget B).obj G :=
    { app := t, naturality := fun _ _ g => ht g }
  obtain ⟨τ, hτ⟩ := hG.exists_natTrans j fun e => NatTrans.ext (funext fun z => he e z)
  have : IsIso j := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ j (fun z => ‹∀ z, IsIso (t z)› z)
  have : IsIso (τ.app G) := hτ ▸ this
  have := hG.isIso_natTrans τ
  exact ⟨fun x z => (τ.app x).app z, funext fun z => congrArg (fun u => u.app z) hτ,
    fun x z => inferInstanceAs (IsIso ((τ.app x).app z)), fun g z => congrArg (fun u => u.app z) (τ.naturality g),
    fun x _ _ g => (τ.app x).naturality g⟩

variable [A.RightLinear C.carrier] [B.RightLinear C.carrier]

/-- A slide at an object is linear when it commutes with the comparisons of the right
actions. -/
def IsLinearSlide (x : C.carrier) (t : ∀ z, x ⊗ A.obj z ⟶ B.obj (x ⊙ₗ z)) : Prop :=
  ∀ (z : Z.carrier) (d : C.carrier),
    t (z ⊙ᵣ d) ≫ B.map (middleAssocIso x z d).inv ≫ δᵣ B (x ⊙ₗ z) d =
      x ◁ δᵣ A z d ≫ (α_ x (A.obj z) d).inv ≫ t z ▷ d

include hG in
/-- A natural family of slides that is linear at a splitting object is linear. -/
theorem isLinearSlide_of_splits (T : ∀ x z, x ⊗ A.obj z ⟶ B.obj (x ⊙ₗ z))
    (hn : ∀ {x y} (g : x ⟶ y) z, g ▷ A.obj z ≫ T y z = T x z ≫ B.map (g ⊵ₗ z))
    (h : IsLinearSlide G (T G)) (x : C.carrier) : IsLinearSlide x (T x) := fun z d => by
  refine hG.hom_ext (F := tensorRight (A.obj (z ⊙ᵣ d))) fun q => ?_
  have hm : q ⊵ₗ (z ⊙ᵣ d) ≫ (middleAssocIso x z d).inv =
      (middleAssocIso G z d).inv ≫ (q ⊵ₗ z) ⊵ᵣ d := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa using (middleAssocIso_hom_naturality q (𝟙 z) (𝟙 d)).symm
  have hd : B.map ((q ⊵ₗ z) ⊵ᵣ d) ≫ δᵣ B (x ⊙ₗ z) d =
      δᵣ B (G ⊙ₗ z) d ≫ B.map (q ⊵ₗ z) ▷ d :=
    δᵣ_naturality_left B (q ⊵ₗ z) d
  change q ▷ A.obj (z ⊙ᵣ d) ≫ _ = q ▷ A.obj (z ⊙ᵣ d) ≫ _
  rw [reassoc_of% (hn q (z ⊙ᵣ d)), ← B.map_comp_assoc, hm, B.map_comp, Category.assoc, hd,
    reassoc_of% (h z d), ← whisker_exchange_assoc]
  erw [associator_inv_naturality_left_assoc, ← comp_whiskerRight]
  rw [← hn, comp_whiskerRight]

variable {A₀ A₁ A₂ : Z.carrier ⥤ C.carrier} [A₀.RightLinear C.carrier]
  [A₂.RightLinear C.carrier] [A₁.Additive]

include hG in
/-- Invertible slides at a splitting object that compose along every morphism out of its square
make a right linear equivalence to the tensor category a bimodule equivalence. -/
theorem nonempty_equivalence_regular_of_slides (hA₀ : IsRightExactLinear k A₀)
    [A₀.IsEquivalence] (t₁ : ∀ z, G ⊗ A₂.obj z ⟶ A₁.obj (G ⊙ₗ z))
    (t₀ : ∀ z, G ⊗ A₁.obj z ⟶ A₀.obj (G ⊙ₗ z)) (J : ∀ z, G ⊗ A₂.obj z ⟶ A₀.obj (G ⊙ₗ z))
    [∀ z, IsIso (t₁ z)] [∀ z, IsIso (t₀ z)] [∀ z, IsIso (J z)]
    (h₁ : ∀ {z z'} (g : z ⟶ z'), G ◁ A₂.map g ≫ t₁ z' = t₁ z ≫ A₁.map (G ⊴ₗ g))
    (h₀ : ∀ {z z'} (g : z ⟶ z'), G ◁ A₁.map g ≫ t₀ z' = t₀ z ≫ A₀.map (G ⊴ₗ g))
    (hnJ : ∀ {z z'} (g : z ⟶ z'), G ◁ A₂.map g ≫ J z' = J z ≫ A₀.map (G ⊴ₗ g))
    (hJ : IsLinearSlide G J)
    (h : ∀ (g : G ⊗ G ⟶ G) (z : Z.carrier),
      G ◁ t₁ z ≫ t₀ (G ⊙ₗ z) ≫ A₀.map ((αₗ G G z).inv ≫ g ⊵ₗ z) =
        (α_ G G (A₂.obj z)).inv ≫ g ▷ A₂.obj z ≫ J z) :
    Nonempty (Bicategory.Equivalence (regular C) Z) := by
  have : A₀.Additive := hA₀.1
  -- the products of `G` through the unit
  obtain ⟨ι₁, _, p₁, q₁, hpq₁⟩ := hG (𝟙_ C.carrier)
  have hcancel : ∀ {v : Z.carrier} {b b' : G ⊗ A₂.obj v ⟶ A₀.obj (G ⊙ₗ v)},
      (∀ g : G ⊗ G ⟶ G, g ▷ A₂.obj v ≫ b = g ▷ A₂.obj v ≫ b') → b = b' := by
    intro v b b' hb
    have h1 : 𝟙 G = ∑ i, ((ρ_ G).inv ≫ G ◁ p₁ i) ≫ G ◁ q₁ i ≫ (ρ_ G).hom := by
      calc 𝟙 G = (ρ_ G).inv ≫ G ◁ (∑ i, p₁ i ≫ q₁ i) ≫ (ρ_ G).hom := by simp [hpq₁]
        _ = _ := by simp [whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    rw [← Category.id_comp b, ← Category.id_comp b', ← id_whiskerRight, h1, sum_whiskerRight,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [comp_whiskerRight, Category.assoc]
    have h2 := hb (G ◁ q₁ i ≫ (ρ_ G).hom)
    simp only [comp_whiskerRight, Category.assoc] at h2
    rw [h2]
  -- `J` is natural, and extends
  obtain ⟨η, hη, hηi, hηn, hηz⟩ := exists_slide hG J hnJ fun e z => hcancel fun g => by
    rw [← cancel_epi (α_ G G (A₂.obj z)).inv, ← comp_whiskerRight_assoc, ← h (g ≫ e) z,
      ← reassoc_of% (h g z), ← A₀.map_comp]
    simp
  have hGG : ∀ z, η (G ⊗ G) z =
      (α_ G G (A₂.obj z)).hom ≫ G ◁ t₁ z ≫ t₀ (G ⊙ₗ z) ≫ A₀.map (αₗ G G z).inv := by
    intro z
    let F := (MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj z
    have : F.Additive := (Z.leftAction_bilinear.2 z).1
    refine hG.hom_ext' (F := F ⋙ A₀) fun g => ?_
    change η (G ⊗ G) z ≫ A₀.map (g ⊵ₗ z) = _ ≫ A₀.map (g ⊵ₗ z)
    rw [← hηn g z, hη]
    simp only [Category.assoc, ← A₀.map_comp]
    rw [h g z, Iso.hom_inv_id_assoc]
  -- the two factors are natural, and extend
  obtain ⟨a, ha, hai, han, haz⟩ := exists_slide hG t₀ h₀ fun e z => by
    refine family_ext hG (P := A₁ ⋙ tensorLeft G)
      (R := MonoidalLeftAction.actionLeft Z.carrier G ⋙ A₀)
      (fun v => e ▷ A₁.obj v ≫ t₀ v) (fun v => t₀ v ≫ A₀.map (e ⊵ₗ v))
      (fun {v v'} g => ?_) (fun {v v'} g => ?_) (fun v => ?_) z
    · change G ◁ A₁.map g ≫ e ▷ A₁.obj v' ≫ t₀ v' =
        (e ▷ A₁.obj v ≫ t₀ v) ≫ A₀.map (G ⊴ₗ g)
      rw [whisker_exchange_assoc, Category.assoc, h₀]
    · change G ◁ A₁.map g ≫ t₀ v' ≫ A₀.map (e ⊵ₗ v') =
        (t₀ v ≫ A₀.map (e ⊵ₗ v)) ≫ A₀.map (G ⊴ₗ g)
      rw [reassoc_of% (h₀ g), Category.assoc]
      simp only [← A₀.map_comp, MonoidalLeftAction.action_exchange]
    · change e ▷ A₁.obj (G ⊙ₗ v) ≫ t₀ (G ⊙ₗ v) = t₀ (G ⊙ₗ v) ≫ A₀.map (e ⊵ₗ (G ⊙ₗ v))
      have hm : (αₗ G G v).inv ≫ (e ▷ G) ⊵ₗ v = e ⊵ₗ (G ⊙ₗ v) ≫ (αₗ G G v).inv := by simp
      have := hηn (e ▷ G) v
      rw [hGG, associator_naturality_left_assoc, ← whisker_exchange_assoc] at this
      simp only [Category.assoc, cancel_epi, ← A₀.map_comp, hm] at this
      rw [A₀.map_comp] at this
      simp only [← Category.assoc, cancel_mono] at this
      exact this
  obtain ⟨b, hb, hbi, hbn, hbz⟩ := exists_slide hG t₁ h₁ fun e z => by
    refine hG.eq_of_whiskerLeft ?_
    rw [← cancel_mono (t₀ (G ⊙ₗ z))]
    have hm : (αₗ G G z).inv ≫ (G ◁ e) ⊵ₗ z = G ⊴ₗ (e ⊵ₗ z) ≫ (αₗ G G z).inv := by simp
    have := hηn (G ◁ e) z
    rw [hGG, associator_naturality_middle_assoc] at this
    simp only [Category.assoc, cancel_epi, ← A₀.map_comp, hm] at this
    rw [A₀.map_comp] at this
    simp only [← Category.assoc, cancel_mono] at this
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₀]
    simpa only [Category.assoc] using this
  -- the extension is multiplicative
  have hmul : ∀ x y z, η (x ⊗ y) z = (α_ x y (A₂.obj z)).hom ≫
      x ◁ b y z ≫ a x (y ⊙ₗ z) ≫ A₀.map (αₗ x y z).inv := by
    intro x y z
    refine hG.hom_ext (F := tensorRight y ⋙ tensorRight (A₂.obj z)) fun q => ?_
    refine hG.hom_ext (F := tensorLeft G ⋙ tensorRight (A₂.obj z)) fun q' => ?_
    change (G ◁ q') ▷ A₂.obj z ≫ (q ▷ y) ▷ A₂.obj z ≫ _ =
      (G ◁ q') ▷ A₂.obj z ≫ (q ▷ y) ▷ A₂.obj z ≫ _
    have hm₁ : (αₗ G G z).inv ≫ (G ◁ q') ⊵ₗ z = G ⊴ₗ (q' ⊵ₗ z) ≫ (αₗ G y z).inv := by simp
    have hm₂ : (αₗ G y z).inv ≫ (q ▷ y) ⊵ₗ z = q ⊵ₗ (y ⊙ₗ z) ≫ (αₗ x y z).inv := by simp
    rw [hηn (q ▷ y) z, reassoc_of% (hηn (G ◁ q') z), hGG]
    simp only [Category.assoc, ← A₀.map_comp, reassoc_of% hm₁, hm₂]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_naturality_middle_assoc, reassoc_of% (han q (y ⊙ₗ z)), ← A₀.map_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hbn q' z, hb,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (haz G (q' ⊵ₗ z)), ha]
    simp only [← A₀.map_comp]
  -- normalisation at the unit
  let e : ∀ z, A₂.obj z ⟶ A₀.obj z := fun z =>
    (λ_ (A₂.obj z)).inv ≫ η (𝟙_ C.carrier) z ≫ A₀.map (λₗ z).hom
  let b₁ : ∀ z, A₂.obj z ⟶ A₁.obj z := fun z =>
    (λ_ (A₂.obj z)).inv ≫ b (𝟙_ C.carrier) z ≫ A₁.map (λₗ z).hom
  let a₁ : ∀ z, A₁.obj z ⟶ A₀.obj z := fun z =>
    (λ_ (A₁.obj z)).inv ≫ a (𝟙_ C.carrier) z ≫ A₀.map (λₗ z).hom
  have hei : ∀ z, IsIso (e z) := fun z => by
    have : IsIso (A₀.map (λₗ z : 𝟙_ C.carrier ⊙ₗ z ≅ z).hom) := (A₀.mapIso (λₗ z)).isIso_hom
    infer_instance
  have hright : ∀ x z, η x z = x ◁ b₁ z ≫ a x z := fun x z => by
    have hm : (αₗ x (𝟙_ C.carrier) z).inv ≫ (ρ_ x).hom ⊵ₗ z = x ⊴ₗ (λₗ z).hom := by simp
    have hn := haz x (show 𝟙_ C.carrier ⊙ₗ z ⟶ z from (λₗ z).hom)
    rw [← cancel_epi ((ρ_ x).hom ▷ A₂.obj z), hηn, hmul]
    simp only [b₁, Category.assoc, ← A₀.map_comp, hm, MonoidalCategory.whiskerLeft_comp, hn]
    monoidal
  have hleft : ∀ y z, η y z = b y z ≫ a₁ (y ⊙ₗ z) := fun y z => by
    have hm : (αₗ (𝟙_ C.carrier) y z).inv ≫ (λ_ y).hom ⊵ₗ z = (λₗ (y ⊙ₗ z)).hom := by simp
    rw [← cancel_epi ((λ_ y).hom ▷ A₂.obj z), hηn, hmul]
    simp only [a₁, Category.assoc, ← A₀.map_comp, hm]
    rw [id_whiskerLeft_assoc]
    monoidal
  have he : ∀ z, e z = b₁ z ≫ a₁ z := fun z => by
    simp only [e, a₁, hright, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc]
  -- the left lineator
  let δ : ∀ x z, x ⊗ A₀.obj z ⟶ A₀.obj (x ⊙ₗ z) := fun x z =>
    x ◁ inv (e z) ≫ η x z
  have hδi : ∀ x z, IsIso (δ x z) := fun x z => inferInstance
  have hδmul : ∀ x y z, δ (x ⊗ y) z = (α_ x y (A₀.obj z)).hom ≫ x ◁ δ y z ≫ δ x (y ⊙ₗ z) ≫
      A₀.map (αₗ x y z).inv := fun x y z => by
    have key : x ◁ η y z ≫ x ◁ inv (e (y ⊙ₗ z)) ≫ η x (y ⊙ₗ z) =
        x ◁ b y z ≫ a x (y ⊙ₗ z) := by
      rw [hleft, hright]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
      congr 2
      rw [← cancel_mono (a₁ (y ⊙ₗ z))]
      simp [← he]
    simp only [δ, hmul, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% key, associator_naturality_right_assoc]
  have hδone : ∀ z, δ (𝟙_ C.carrier) z ≫ A₀.map (λₗ z).hom = (λ_ (A₀.obj z)).hom := fun z => by
    have : η (𝟙_ C.carrier) z ≫ A₀.map (λₗ z).hom = (λ_ _).hom ≫ e z := by simp [e]
    simp only [δ, Category.assoc, this]
    rw [leftUnitor_naturality_assoc, IsIso.inv_hom_id, Category.comp_id]
  -- linearity
  have hηl : ∀ x, IsLinearSlide x (η x) := isLinearSlide_of_splits hG η hηn (hη ▸ hJ)
  have hel : ∀ z d, e (z ⊙ᵣ d) ≫ δᵣ A₀ z d = δᵣ A₂ z d ≫ e z ▷ d := fun z d => by
    have hl : (λₗ (z ⊙ᵣ d)).hom =
        (middleAssocIso (𝟙_ C.carrier) z d).inv ≫ (λₗ z).hom ⊵ᵣ d := by
      rw [← triangle_left]
      simp
    have hn : A₀.map ((λₗ z).hom ⊵ᵣ d) ≫ δᵣ A₀ z d =
        δᵣ A₀ (𝟙_ C.carrier ⊙ₗ z) d ≫ A₀.map (λₗ z).hom ▷ d :=
      δᵣ_naturality_left A₀ _ d
    simp only [e, Category.assoc, hl, A₀.map_comp, comp_whiskerRight, hn]
    rw [reassoc_of% (hηl _ z d)]
    monoidal
  have hδlin : ∀ x z d, δ x (z ⊙ᵣ d) ≫ A₀.map (middleAssocIso x z d).inv ≫ δᵣ A₀ (x ⊙ₗ z) d =
      x ◁ δᵣ A₀ z d ≫ (α_ x (A₀.obj z) d).inv ≫ δ x z ▷ d := fun x z d => by
    have : inv (e (z ⊙ᵣ d)) ≫ δᵣ A₂ z d = δᵣ A₀ z d ≫ inv (e z) ▷ d := by
      rw [IsIso.inv_comp_eq, reassoc_of% (hel z d), ← comp_whiskerRight, IsIso.hom_inv_id,
        id_whiskerRight]; exact (Category.comp_id _).symm
    simp only [δ, Category.assoc]
    rw [hηl x z d, ← MonoidalCategory.whiskerLeft_comp_assoc, this,
      MonoidalCategory.whiskerLeft_comp_assoc, comp_whiskerRight,
      associator_inv_naturality_middle_assoc]
  have hen : ∀ {z z'} (g : z ⟶ z'), A₂.map g ≫ e z' = e z ≫ A₀.map g := fun {z z'} g => by
    have hn := hηz (𝟙_ C.carrier) g
    simp only [e, Category.assoc, ← A₀.map_comp]
    rw [leftUnitor_inv_naturality_assoc, reassoc_of% hn, ← A₀.map_comp]
    simp
  have hδnat : ∀ x {z z'} (g : z ⟶ z'),
      x ◁ A₀.map g ≫ δ x z' = δ x z ≫ A₀.map (x ⊴ₗ g) := fun x z z' g => by
    have : A₀.map g ≫ inv (e z') = inv (e z) ≫ A₂.map g := by
      rw [IsIso.comp_inv_eq, Category.assoc, hen, IsIso.inv_hom_id_assoc]
    simp only [δ, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, this, MonoidalCategory.whiskerLeft_comp_assoc]
    rw [hηz x g]
  have hδnat' : ∀ {x y} (g : x ⟶ y) z, g ▷ A₀.obj z ≫ δ y z = δ x z ≫ A₀.map (g ⊵ₗ z) :=
    fun g z => by simp only [δ, Category.assoc, ← whisker_exchange_assoc, hηn]
  let _ : A₀.LeftLinear C.carrier :=
    leftLinearOfLineator A₀ (fun x z => (@asIso _ _ _ _ (δ x z) (hδi x z)).symm)
      (fun {x y} g z => by
        change A₀.map (g ⊵ₗ z) ≫ inv (δ y z) = inv (δ x z) ≫ g ▷ A₀.obj z
        rw [IsIso.comp_inv_eq, Category.assoc, hδnat', IsIso.inv_hom_id_assoc])
      (fun x {z z'} g => by
        change A₀.map (x ⊴ₗ g) ≫ inv (δ x z') = inv (δ x z) ≫ x ◁ A₀.map g
        rw [IsIso.comp_inv_eq, Category.assoc, hδnat, IsIso.inv_hom_id_assoc])
      (fun x y z => by
        change inv (δ (x ⊗ y) z) ≫ (α_ x y (A₀.obj z)).hom =
          A₀.map (αₗ x y z).hom ≫ inv (δ x (y ⊙ₗ z)) ≫ x ◁ inv (δ y z)
        rw [IsIso.inv_comp_eq, hδmul]
        simp [← A₀.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp])
      (fun z => by
        change inv (δ (𝟙_ C.carrier) z) ≫ (λ_ (A₀.obj z)).hom = A₀.map (λₗ z).hom
        rw [IsIso.inv_comp_eq, hδone])
  let Φ : Z ⟶ regular C :=
    { toFunctor := A₀
      leftLinear := ‹_›
      rightLinear := ‹_›
      isRightExactLinear := hA₀
      middle := fun x z d => by
        change A₀.map (middleAssocIso x z d).hom ≫ inv (δ x (z ⊙ᵣ d)) ≫ x ◁ δᵣ A₀ z d =
          δᵣ A₀ (x ⊙ₗ z) d ≫ inv (δ x z) ▷ d ≫ (α_ x (A₀.obj z) d).hom
        rw [← cancel_epi (δ x (z ⊙ᵣ d) ≫ A₀.map (middleAssocIso x z d).inv)]
        simp only [Category.assoc]
        rw [reassoc_of% (hδlin x z d), ← A₀.map_comp_assoc, Iso.inv_hom_id, A₀.map_id,
          Category.id_comp, IsIso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
          IsIso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id] }
  obtain ⟨Ψ, ⟨u⟩, ⟨v⟩⟩ := exists_inverse_of_isEquivalence Φ ‹A₀.IsEquivalence›
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit v.symm u⟩

end

end FieldTheoryResults.Spherical.Gadget

/-
A bimodule category whose product with the gadget is the gadget is regular.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Conjugation
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Invertible
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The gadget at a basis of the morphisms out of a square

Let `b` be a basis of the morphisms `G ⊗ G ⟶ G` and let the gadget be built on the members of `b`
and their sum. If it is its own composite with a bimodule category free of rank one on both sides,
the two ways from `d` and from `d'` into each sink differ by a scalar; the relation at the sum of
the basis shows that all these scalars are one, so that the values of the units form slides as
they are required to make the bimodule category regular.

* `FieldTheoryResults.Spherical.Gadget.exists_smul_eq`: natural linear families differ by a scalar.
* `FieldTheoryResults.Spherical.Gadget.nonempty_equivalence_regular_of_composite`: the statement.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear BimoduleCategory

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {Z : FinBimodCat k C C}

section Scalar

variable {F H : Z.carrier ⥤ C.carrier} [F.RightLinear C.carrier] [H.RightLinear C.carrier]
  (m : Z.carrier) [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]

/-- Two natural linear families between the same functors differ by a scalar, the second being
invertible and the value of the source at a generator having scalars as endomorphisms. -/
theorem exists_smul_eq (hm : Module.finrank k (F.obj m ⟶ F.obj m) = 1)
    (a b : ∀ z, F.obj z ⟶ H.obj z)
    (ha : ∀ {z z'} (g : z ⟶ z'), F.map g ≫ a z' = a z ≫ H.map g)
    (hb : ∀ {z z'} (g : z ⟶ z'), F.map g ≫ b z' = b z ≫ H.map g)
    (hla : ∀ z d, a (z ⊙ᵣ d) ≫ δᵣ H z d = δᵣ F z d ≫ a z ▷ d)
    (hlb : ∀ z d, b (z ⊙ᵣ d) ≫ δᵣ H z d = δᵣ F z d ≫ b z ▷ d) [IsIso (b m)] :
    ∃ l : k, ∀ z, a z = l • b z := by
  have hne : (𝟙 (F.obj m)) ≠ 0 := fun h0 => by
    have : Subsingleton (F.obj m ⟶ F.obj m) := ⟨fun u v => by
      rw [← Category.id_comp u, ← Category.id_comp v, h0, zero_comp, zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at hm
    exact zero_ne_one hm
  obtain ⟨l, hl⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (F.obj m)) hne).1 hm (a m ≫ inv (b m))
  refine ⟨l, fun z => ?_⟩
  have ham : a m = l • b m := by
    rw [IsIso.eq_comp_inv] at hl
    rw [← hl, Linear.smul_comp, Category.id_comp]
  let d := (MonoidalRightAction.actionLeft C.carrier m).objPreimage z
  have hd : a (m ⊙ᵣ d) = l • b (m ⊙ᵣ d) := by
    have : IsIso (δᵣ H m d) := (Functor.RightLinear.μᵣIso (C := C.carrier) H m d).symm.isIso_hom
    rw [← cancel_mono (δᵣ H m d), Linear.smul_comp, hla, hlb, ham,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  have : IsIso (F.map (generatorIso m z).hom) := (F.mapIso (generatorIso m z)).isIso_hom
  rw [← cancel_epi (F.map (generatorIso m z).hom), ha, hd, Linear.smul_comp, ← hb,
    Linear.comp_smul]

end Scalar

variable [IsFusion k C.carrier] {n : ℕ} {G : C.carrier} {f : Fin n → (G ⊗ G ⟶ G)} {hG : Detects G}

attribute [local instance] abelianCarrier Rep.rightAction preservesFiniteColimits_tensorLeft
  imageRightLinear

/-- Evaluation at a vertex commutes with the right actions. -/
@[reducible]
def evRightLinear (p : Vert n) : (Rep.ev p : Rep G f ⥤ C.carrier).RightLinear C.carrier :=
  rightLinearOfLineator (Rep.ev p) (fun X d => Iso.refl (X.obj p ⊗ d))
    (fun _ {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun {_ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun X d d' => by
      change 𝟙 _ ≫ (α_ (X.obj p) d d').inv = (α_ (X.obj p) d d').inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ d'
      simp)
    (fun X => Category.id_comp _)

attribute [local instance] evRightLinear

variable (c : Composite (bimodule f hG) Z (bimodule f hG))

/-- The values of the units commute with the right actions. -/
@[reducible]
def unitValueRightLinear (u : Node n) : (unitValue c u).RightLinear C.carrier :=
  rightLinearComp (c.functor.functor.obj (unitAt (.node u))) (Rep.ev (.node u))

attribute [local instance] unitValueRightLinear

/-- The comparisons of the values of the units are those of the products. -/
theorem δᵣ_unitValue (u : Node n) (z : Z.carrier) (d : C.carrier) :
    δᵣ (unitValue c u) z d = lineatorApp c (unitAt (.node u)) (.node u) z d :=
  Category.comp_id _

variable (m : Z.carrier) [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
  [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence]

include m in
/-- The values of the units are right exact linear. -/
theorem isRightExactLinear_unitValue (u : Node n) : IsRightExactLinear k (unitValue c u) := by
  have := isEquivalence_value c m (.node u)
  obtain ⟨h₁, h₂, -⟩ := c.functor.isRightExactBilinear.1 (unitAt (.node u))
  exact ⟨inferInstance, inferInstance, inferInstance⟩

include m in
/-- The endomorphisms of a value of a unit at a generator are scalars. -/
theorem finrank_end_unitValue_generator (u : Node n) :
    Module.finrank k ((unitValue c u).obj m ⟶ (unitValue c u).obj m) = 1 := by
  rw [finrank_end_unitValue c m u m, ← (Linear.homCongr k (λₗ m : 𝟙_ C.carrier ⊙ₗ m ≅ m)
    (λₗ m : 𝟙_ C.carrier ⊙ₗ m ≅ m)).finrank_eq, finrank_end_actionRight m (𝟙_ C.carrier)]
  exact ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C.carrier)))
    IsFusion.unit_end).finrank_eq).symm.trans (Module.finrank_self k)

/-- The comparison of the two ways into a sink. -/
def ratio (i : Fin n) (z : Z.carrier) : (unitValue c .d).obj z ⟶ (unitValue c .d').obj z :=
  haveI := ((isIso_slides c m z).2.2.2.2 i).2.2
  moveY c m i z ≫ inv (moveY' c m i z)

/-- The comparisons of the ways into a sink are natural. -/
theorem ratio_naturality (i : Fin n) {z z' : Z.carrier} (g : z ⟶ z') :
    (unitValue c .d).map g ≫ ratio c m i z' = ratio c m i z ≫ (unitValue c .d').map g := by
  have hi : ∀ v, IsIso (moveY' c m i v) := fun v => ((isIso_slides c m v).2.2.2.2 i).2.2
  have h : (unitValue c .d).map g ≫ moveY c m i z' =
      moveY c m i z ≫ (unitValue c (.y i)).map g := by
    obtain ⟨-, -, -, hD, -⟩ := Rep.isIso_to_app G f
    have := fun v => isIso_image c m (Rep.toD G f) (p := .node .d) v
    have := fun v => isIso_image c m (Rep.fromSink (Rep.atD G f) (isZero_zero _) i)
      (p := .node (.y i)) v
    exact arrowSlide_naturality c (.b i) (Rep.toD G f) _ (𝟙 _) g
  have h' : (unitValue c .d').map g ≫ moveY' c m i z' =
      moveY' c m i z ≫ (unitValue c (.y i)).map g := by
    obtain ⟨-, -, -, -, hD⟩ := Rep.isIso_to_app G f
    have := fun v => isIso_image c m (Rep.toD' G f) (p := .node .d') v
    have := fun v => isIso_image c m (Rep.fromSink (Rep.atD' G f) (isZero_zero _) i)
      (p := .node (.y i)) v
    exact arrowSlide_naturality c (.b' i) (Rep.toD' G f) _ (𝟙 _) g
  simp only [ratio]
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, h']

/-- The comparisons of the ways into a sink are linear. -/
theorem ratio_linear (i : Fin n) (z : Z.carrier) (d : C.carrier) :
    ratio c m i (z ⊙ᵣ d) ≫ δᵣ (unitValue c .d') z d =
      δᵣ (unitValue c .d) z d ≫ ratio c m i z ▷ d := by
  have hi : ∀ v, IsIso (moveY' c m i v) := fun v => ((isIso_slides c m v).2.2.2.2 i).2.2
  have h : moveY c m i (z ⊙ᵣ d) ≫ δᵣ (unitValue c (.y i)) z d =
      δᵣ (unitValue c .d) z d ≫ moveY c m i z ▷ d := by
    rw [δᵣ_unitValue, δᵣ_unitValue]
    obtain ⟨-, -, -, hD, -⟩ := Rep.isIso_to_app G f
    have := fun v => isIso_image c m (Rep.toD G f) (p := .node .d) v
    have := fun v => isIso_image c m (Rep.fromSink (Rep.atD G f) (isZero_zero _) i)
      (p := .node (.y i)) v
    exact arrowSlide_linear c (.b i) (Rep.toD G f) _ (𝟙 _) z d
  have h' : moveY' c m i (z ⊙ᵣ d) ≫ δᵣ (unitValue c (.y i)) z d =
      δᵣ (unitValue c .d') z d ≫ moveY' c m i z ▷ d := by
    rw [δᵣ_unitValue, δᵣ_unitValue]
    obtain ⟨-, -, -, -, hD⟩ := Rep.isIso_to_app G f
    have := fun v => isIso_image c m (Rep.toD' G f) (p := .node .d') v
    have := fun v => isIso_image c m (Rep.fromSink (Rep.atD' G f) (isZero_zero _) i)
      (p := .node (.y i)) v
    exact arrowSlide_linear c (.b' i) (Rep.toD' G f) _ (𝟙 _) z d
  have hr : ∀ v, ratio c m i v ≫ moveY' c m i v = moveY c m i v := fun v => by
    simp [ratio]
  have : IsIso (moveY' c m i z ▷ d) := (whiskerRightIso (asIso (moveY' c m i z)) d).isIso_hom
  rw [← cancel_mono (moveY' c m i z ▷ d)]
  simp only [Category.assoc]
  rw [← h', ← comp_whiskerRight, hr, ← h, reassoc_of% (hr (z ⊙ᵣ d))]

variable {r : ℕ} (b : Module.Basis (Fin r) k (G ⊗ G ⟶ G))

/-- The basis followed by its sum. -/
@[reducible]
def basisWithSum : Fin (r + 1) → (G ⊗ G ⟶ G) :=
  Fin.snoc (α := fun _ => G ⊗ G ⟶ G) b (∑ j, b j)

omit m in
/-- If the gadget at a basis and its sum is its composite with a bimodule category free of rank
one on both sides, that bimodule category is regular. -/
theorem nonempty_equivalence_regular_of_composite (hS : Splits G) {hG : Detects G}
    (c : Composite (bimodule (basisWithSum b) hG) Z (bimodule (basisWithSum b) hG)) (m : Z.carrier)
    [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
    [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence] :
    Nonempty (Bicategory.Equivalence (regular C) Z) := by
  let A₂ := unitValue c .s
  let A₁ := unitValue c .c
  let A₀ := unitValue c .d'
  obtain ⟨hC, hD, hD', hM, hY⟩ :=
    And.intro (fun z => (isIso_slides c m z).1) (And.intro (fun z => (isIso_slides c m z).2.1)
      (And.intro (fun z => (isIso_slides c m z).2.2.1) (And.intro
        (fun z => (isIso_slides c m z).2.2.2.1) fun z => (isIso_slides c m z).2.2.2.2)))
  have hY' : ∀ i z, IsIso (moveY' c m i z) := fun i z => (hY z i).2.2
  have hρ : ∀ i z, IsIso (ratio c m i z) := fun i z => by
    have := (hY z i).2.1
    have := hY' i z
    unfold ratio
    infer_instance
  let L : Fin (r + 1) := Fin.last r
  let t₀ : ∀ z, G ⊗ A₁.obj z ⟶ A₀.obj (G ⊙ₗ z) := fun z =>
    G ◁ inv (moveC c m z) ≫ slideD' c m z
  let J : ∀ z, G ⊗ A₂.obj z ⟶ A₀.obj (G ⊙ₗ z) := fun z =>
    slideD c m z ≫ ratio c m L (G ⊙ₗ z)
  have ht₀ : ∀ z, IsIso (t₀ z) := fun z => inferInstance
  have hJ : ∀ z, IsIso (J z) := fun z => inferInstance
  obtain ⟨hS₁, hS₂, hS₃, -, -⟩ := Rep.isIso_to_app G (basisWithSum b)
  have : IsIso ((Rep.ofC G (basisWithSum b)).app (.node .c)) := (λ_ G).isIso_hom
  have : IsIso ((Rep.ofD G (basisWithSum b)).app (.node .d)) := (λ_ G).isIso_hom
  have : IsIso ((Rep.ofD' G (basisWithSum b)).app (.node .d')) := (λ_ G).isIso_hom
  have : IsIso ((Rep.ofC' G (basisWithSum b)).app (.node .c)) :=
    (ρ_ (𝟙_ C.carrier)).isIso_hom
  have i₁ := fun v => isIso_image c m (Rep.toS G (basisWithSum b)) (p := .node .s) v
  have i₂ := fun v => isIso_image c m (Rep.toS' G (basisWithSum b)) (p := .node .s') v
  have i₃ := fun v => isIso_image c m (Rep.ofC G (basisWithSum b)) (p := .node .c) v
  have i₄ := fun v => isIso_image c m (Rep.ofD G (basisWithSum b)) (p := .node .d) v
  have i₅ := fun v => isIso_image c m (Rep.ofD' G (basisWithSum b)) (p := .node .d') v
  have i₆ := fun v => isIso_image c m (Rep.ofC' G (basisWithSum b)) (p := .node .c) v
  have hnC : ∀ {z z'} (g : z ⟶ z'), G ◁ A₂.map g ≫ slideC c m z' =
      slideC c m z ≫ A₁.map (G ⊴ₗ g) := fun g =>
    edgeSlide_naturality c .uc (Rep.toS G _) (Rep.ofC G _) (Rep.toC G _) g
  have hn₀ : ∀ {z z'} (g : z ⟶ z'), G ◁ A₁.map g ≫ t₀ z' = t₀ z ≫ A₀.map (G ⊴ₗ g) := by
    intro z z' g
    have hw : (unitValue c .s').map g ≫ moveC c m z' = moveC c m z ≫ A₁.map g :=
      arrowSlide_naturality c .w (Rep.toS' G _) (Rep.ofC' G _) (Rep.toC G _) g
    have hd : G ◁ (unitValue c .s').map g ≫ slideD' c m z' =
        slideD' c m z ≫ A₀.map (G ⊴ₗ g) :=
      edgeSlide_naturality c .ud' (Rep.toS' G _) (Rep.ofD' G _) (Rep.toD' G _) g
    have hw' : A₁.map g ≫ inv (moveC c m z') = inv (moveC c m z) ≫ (unitValue c .s').map g := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, hw]
    simp only [t₀, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hw', MonoidalCategory.whiskerLeft_comp_assoc,
      hd]
  have hnD : ∀ {z z'} (g : z ⟶ z'), G ◁ A₂.map g ≫ slideD c m z' =
      slideD c m z ≫ (unitValue c .d).map (G ⊴ₗ g) := fun g =>
    edgeSlide_naturality c .ud (Rep.toS G _) (Rep.ofD G _) (Rep.toD G _) g
  have hnJ : ∀ {z z'} (g : z ⟶ z'), G ◁ A₂.map g ≫ J z' = J z ≫ A₀.map (G ⊴ₗ g) := by
    intro z z' g
    simp only [J, Category.assoc]
    rw [← Category.assoc, hnD g, Category.assoc, ratio_naturality]
  have hlJ : IsLinearSlide G J := by
    intro z d
    have hl : slideD c m (z ⊙ᵣ d) ≫ (unitValue c .d).map (middleAssocIso G z d).inv ≫
        δᵣ (unitValue c .d) (G ⊙ₗ z) d =
          G ◁ δᵣ A₂ z d ≫ (α_ G (A₂.obj z) d).inv ≫ slideD c m z ▷ d := by
      rw [δᵣ_unitValue, δᵣ_unitValue]
      exact edgeSlide_linear c .ud (Rep.toS G _) (Rep.ofD G _) (Rep.toD G _) z d
    simp only [J, Category.assoc, comp_whiskerRight]
    rw [← Category.assoc (ratio c m L (G ⊙ₗ (z ⊙ᵣ d))), ← ratio_naturality, Category.assoc,
      ratio_linear, ← Category.assoc ((unitValue c .d).map _), ← Category.assoc (slideD c m _),
      hl]
    simp only [Category.assoc]
  -- the scalars
  have hlast : IsIso (ratio c m L m) := hρ L m
  have hsc : ∀ i, ∃ l : k, ∀ z, ratio c m i z = l • ratio c m L z := fun i =>
    exists_smul_eq m (finrank_end_unitValue_generator c m .d) _ _ (ratio_naturality c m i)
      (ratio_naturality c m L) (ratio_linear c m i) (ratio_linear c m L)
  choose l hl using hsc
  obtain ⟨hA₀a, hA₀l, hA₀c⟩ := isRightExactLinear_unitValue c m .d'
  let W : ∀ z, (G ⊗ G ⟶ G) →ₗ[k] (G ⊗ G ⊗ A₂.obj z ⟶ A₀.obj (G ⊙ₗ z)) := fun z =>
    let F := (MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj z
    haveI : F.Additive := (Z.leftAction_bilinear.2 z).1
    haveI : F.Linear k := (Z.leftAction_bilinear.2 z).2.1
    { toFun := fun g => G ◁ slideC c m z ≫ t₀ (G ⊙ₗ z) ≫ A₀.map (αₗ G G z).inv ≫ A₀.map (g ⊵ₗ z)
      map_add' := fun g g' => by
        rw [show A₀.map ((g + g') ⊵ₗ z) = A₀.map (g ⊵ₗ z) + A₀.map (g' ⊵ₗ z) from
          (congrArg A₀.map F.map_add).trans A₀.map_add, Preadditive.comp_add,
          Preadditive.comp_add, Preadditive.comp_add]
      map_smul' := fun s g => by
        rw [show A₀.map ((s • g) ⊵ₗ z) = s • A₀.map (g ⊵ₗ z) from
          (congrArg A₀.map (F.map_smul s g)).trans (A₀.map_smul s _), Linear.comp_smul,
          Linear.comp_smul, Linear.comp_smul, RingHom.id_apply] }
  let V : ∀ z, (G ⊗ G ⟶ G) →ₗ[k] (G ⊗ G ⊗ A₂.obj z ⟶ A₀.obj (G ⊙ₗ z)) := fun z =>
    { toFun := fun g => (α_ G G (A₂.obj z)).inv ≫ g ▷ A₂.obj z ≫ J z
      map_add' := fun g g' => by
        rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun s g => by
        rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
          RingHom.id_apply] }
  have hW : ∀ g z, W z g = G ◁ slideC c m z ≫ t₀ (G ⊙ₗ z) ≫
      A₀.map ((αₗ G G z).inv ≫ g ⊵ₗ z) := fun g z => by
    rw [A₀.map_comp]
    rfl
  have hi : ∀ i z, W z (basisWithSum b i) = l i • V z (basisWithSum b i) := fun i z => by
    have hs := square' c m i (G ⊙ₗ z)
    have hy : slideY c m i (G ⊙ₗ z) = t₀ (G ⊙ₗ z) ≫ moveY' c m i (G ⊙ₗ (G ⊙ₗ z)) := by
      simp only [t₀, Category.assoc]
      rw [← hs, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have hn : moveY' c m i (G ⊙ₗ (G ⊙ₗ z)) ≫
        (unitValue c (.y i)).map ((αₗ G G z).inv ≫ basisWithSum b i ⊵ₗ z) =
          A₀.map ((αₗ G G z).inv ≫ basisWithSum b i ⊵ₗ z) ≫ moveY' c m i (G ⊙ₗ z) := by
      obtain ⟨-, -, -, -, hD⟩ := Rep.isIso_to_app G (basisWithSum b)
      have := fun v => isIso_image c m (Rep.toD' G (basisWithSum b)) (p := .node .d') v
      have := fun v => isIso_image c m
        (Rep.fromSink (Rep.atD' G (basisWithSum b)) (isZero_zero _) i) (p := .node (.y i)) v
      exact (arrowSlide_naturality c (.b' i) (Rep.toD' G _) _ (𝟙 _) _).symm
    have hsq := square c m i z
    rw [hy, Category.assoc, hn] at hsq
    have := hY' i (G ⊙ₗ z)
    rw [← cancel_mono (moveY' c m i (G ⊙ₗ z)), hW, Category.assoc, Category.assoc, hsq]
    simp only [V, LinearMap.coe_mk, AddHom.coe_mk, J]
    rw [← Linear.comp_smul, ← Linear.comp_smul, ← Linear.comp_smul, ← hl i]
    simp [ratio]
    rfl
  have hlL : l L = 1 := by
    have h := hl L m
    by_contra hne
    have h0 : (l L - 1) • ratio c m L m = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    have hz : ratio c m L m = 0 :=
      (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    have h1 := finrank_end_unitValue_generator c m .d
    have : Subsingleton ((unitValue c .d).obj m ⟶ (unitValue c .d).obj m) := ⟨fun u v => by
      rw [← cancel_mono (ratio c m L m), hz, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  have hb : ∀ j : Fin r, l j.castSucc = 1 := by
    have hsum : ∀ z, (∑ j : Fin r, (l j.castSucc - 1) • b j) ▷ A₂.obj z = 0 := fun z => by
      have h := hi L z
      rw [hlL, one_smul, basisWithSum, Fin.snoc_last, map_sum, map_sum] at h
      have h' : ∀ j, W z (b j) = l j.castSucc • V z (b j) := fun j => by
        simpa [basisWithSum] using hi j.castSucc z
      rw [Finset.sum_congr rfl fun j _ => h' j] at h
      have hV : V z (∑ j, (l j.castSucc - 1) • b j) = 0 := by
        rw [map_sum]
        simp only [map_smul]
        simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
        rw [h, sub_self]
      simp only [V, LinearMap.coe_mk, AddHom.coe_mk] at hV
      have := hJ z
      rw [← cancel_mono (J z), zero_comp, ← cancel_epi (α_ G G (A₂.obj z)).inv, comp_zero]
      exact hV
    have := isEquivalence_value c m (.node .s)
    let g := ∑ j, (l j.castSucc - 1) • b j
    have h1 : g ▷ 𝟙_ C.carrier = 0 := by
      have e : 𝟙_ C.carrier ≅ A₂.obj (A₂.objPreimage (𝟙_ C.carrier)) :=
        (A₂.objObjPreimageIso _).symm
      rw [← cancel_mono (G ◁ e.hom), ← whisker_exchange, hsum, comp_zero, zero_comp]
    have h0 : g = 0 := by
      rw [← cancel_epi (ρ_ (G ⊗ G)).hom, ← rightUnitor_naturality, h1, zero_comp, comp_zero]
    exact fun j => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 j)
  have : A₀.IsEquivalence := isEquivalence_value c m (.node .d')
  have : A₁.Additive := (isRightExactLinear_unitValue c m .c).1
  refine nonempty_equivalence_regular_of_slides (A₀ := A₀) (A₁ := A₁) (A₂ := A₂) hS
    ⟨hA₀a, hA₀l, hA₀c⟩ (slideC c m) t₀ J hnC hn₀ hnJ hlJ fun g z => ?_
  have hext : W z = V z := b.ext fun j => by
    simpa [basisWithSum, hb j] using hi j.castSucc z
  rw [← hW g z, hext]
  rfl

end

end FieldTheoryResults.Spherical.Gadget

import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.CobordismProgram.Models.CompositeTransformation
import Mathlib.CategoryTheory.Localization.FiniteProducts

/-!
# Pairing in a localisation of a category with finite products

Let `L : N A ⟶ C` be a localisation to a quasicategory at a class of morphisms that is stable
under finite products.  Then `L(∏ a)` receives a transformation over any family of
transformations to the constant maps at the `L a`: the product of `A` extends to `C ⊗ C ⟶ C`, the
diagonal and the projections of `A` extend to transformations because restriction along `L` is
full, and the triangle identity between them holds because it is faithful.

## Main results

* `InfinityCat.ProductLocalization.exists_full`,
  `InfinityCat.ProductLocalization.homotopic_of_restrict`: restriction along a localisation is
  full and faithful on transformations.
* `InfinityCat.ProductLocalization.exists_lift_pi`: pairing with the images of finite products.
* `InfinityCat.ProductLocalization.eq_id_of_comp_eq`: an endomorphism of the image of a product
  over the projections is the identity in the homotopy category.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat.ProductLocalization

/-! ### Full faithfulness on transformations -/

section Restriction

variable {A B E X : SSet.{u}}

/-- A transformation read as a map into maps out of a further factor. -/
def untranspose {Z : SSet.{u}} (h : A ⊗ Z ⟶ (ihom X).obj E) : (X ⊗ A) ⊗ Z ⟶ E :=
  (α_ X A Z).hom ≫ uncurry h

/-- A transformation out of a product read as one into maps out of the first factor. -/
def transpose {Z : SSet.{u}} (h : (X ⊗ A) ⊗ Z ⟶ E) : A ⊗ Z ⟶ (ihom X).obj E :=
  curry ((α_ X A Z).inv ≫ h)

/-- Reading a map back and forth gives it back. -/
theorem untranspose_transpose {Z : SSet.{u}} (h : (X ⊗ A) ⊗ Z ⟶ E) :
    untranspose (transpose h) = h := by
  rw [untranspose, transpose, uncurry_curry, Iso.hom_inv_id_assoc]

/-- Transposition is natural in the second factor. -/
theorem untranspose_whiskerRight {A' Z : SSet.{u}} (k : A' ⟶ A) (h : A ⊗ Z ⟶ (ihom X).obj E) :
    untranspose ((k ▷ Z) ≫ h) = ((X ◁ k) ▷ Z) ≫ untranspose h := by
  rw [untranspose, untranspose, uncurry_natural_left, ← Category.assoc, ← Category.assoc,
    associator_naturality_middle]

/-- Transposition is natural in the cylinder. -/
theorem untranspose_whiskerLeft {Z Z' : SSet.{u}} (d : Z' ⟶ Z) (h : A ⊗ Z ⟶ (ihom X).obj E) :
    untranspose ((A ◁ d) ≫ h) = ((X ⊗ A) ◁ d) ≫ untranspose h := by
  rw [untranspose, untranspose, uncurry_natural_left, ← Category.assoc, ← Category.assoc,
    associator_naturality_right]

/-- Transposition of a constant transformation. -/
theorem untranspose_fst {Z : SSet.{u}} (g : A ⟶ (ihom X).obj E) :
    untranspose (fst A Z ≫ g) = fst (X ⊗ A) Z ≫ uncurry g := by
  rw [untranspose, uncurry_natural_left, ← Category.assoc]
  exact congrArg (· ≫ uncurry g) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The end `0` of a transposed transformation. -/
theorem ι₀_untranspose (h : A ⊗ Δ[1] ⟶ (ihom X).obj E) :
    ι₀ ≫ untranspose h = uncurry (ι₀ ≫ h) := by
  rw [untranspose, uncurry_natural_left, ← Category.assoc]
  refine congrArg (· ≫ uncurry h) (CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
  · simp
  · simp
  · simp [SSet.comp_const]

/-- The end `1` of a transposed transformation. -/
theorem ι₁_untranspose (h : A ⊗ Δ[1] ⟶ (ihom X).obj E) :
    ι₁ ≫ untranspose h = uncurry (ι₁ ≫ h) := by
  rw [untranspose, uncurry_natural_left, ← Category.assoc]
  refine congrArg (· ≫ uncurry h) (CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
  · simp
  · simp
  · simp [SSet.comp_const]

/-- Transposition preserves composites. -/
theorem IsComposite.untranspose {a b c : A ⊗ Δ[1] ⟶ (ihom X).obj E} (h : IsComposite a b c) :
    IsComposite (ProductLocalization.untranspose a) (ProductLocalization.untranspose b)
      (ProductLocalization.untranspose c) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  exact ⟨ProductLocalization.untranspose σ, (untranspose_whiskerLeft _ _).symm,
    (untranspose_whiskerLeft _ _).symm, (untranspose_whiskerLeft _ _).symm⟩

/-- Transposition preserves homotopies. -/
theorem Homotopic.untranspose {a b : A ⊗ Δ[1] ⟶ (ihom X).obj E} (h : Homotopic a b) :
    Homotopic (ProductLocalization.untranspose a) (ProductLocalization.untranspose b) := by
  have h' := IsComposite.untranspose h
  rw [untranspose_fst] at h'
  rw [Homotopic, ι₁_untranspose]
  exact h'

variable {S : A _⦋1⦌ → Prop} {i : A ⟶ B}

/-- The restriction of the edge of a transformation is the edge of the restricted one. -/
theorem pre_app_homEdge (h : B ⊗ Δ[1] ⟶ E) {f g : B ⟶ E} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    ((pre i).app E).app _ (homEdge h h₀ h₁).edge = SSet.yonedaEquiv (curry ((i ▷ Δ[1]) ≫ h)) := by
  change ((pre i).app E).app _ (SSet.yonedaEquiv (curry h)) = _
  rw [← SSet.yonedaEquiv_comp, curry_pre_app]

/-- The end `0` of a restricted transformation. -/
theorem ι₀_whiskerRight (k : A ⟶ B) (h : B ⊗ Δ[1] ⟶ E) :
    ι₀ ≫ (k ▷ Δ[1]) ≫ h = k ≫ ι₀ ≫ h := by
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [Category.assoc, whiskerRight_snd, ι₀_snd, Category.assoc, ι₀_snd, SSet.comp_const]

/-- Conjugating twice by equalities changes nothing. -/
theorem eqToHom_conj {H : Type*} [Category H] {a b c d : H} (e : a = b) (e' : c = d)
    (m : a ⟶ c) :
    eqToHom e ≫ (eqToHom e.symm ≫ m ≫ eqToHom e') ≫ eqToHom e'.symm = m := by
  subst e e'
  simp

/-- Conjugating by equalities is injective. -/
theorem eqToHom_conj_injective {H : Type*} [Category H] {a b c d : H} (e : a = b) (e' : c = d)
    {m m' : b ⟶ c} (h : eqToHom e ≫ m ≫ eqToHom e' = eqToHom e ≫ m' ≫ eqToHom e') : m = m' := by
  subst e e'
  simpa using h

/-- **Fullness**: a transformation between restrictions along a localisation is homotopic to the
restriction of one. -/
theorem exists_full (hi : IsLocalizationAt S i) [Quasicategory E] (f g : B ⟶ E)
    (h : A ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = i ≫ f) (h₁ : ι₁ ≫ h = i ≫ g) :
    ∃ k : B ⊗ Δ[1] ⟶ E, ι₀ ≫ k = f ∧ ι₁ ≫ k = g ∧ Homotopic ((i ▷ Δ[1]) ≫ k) h := by
  obtain ⟨hfull, -, -⟩ := hi.2 E inferInstance
  let V := (hoFunctor.map ((pre i).app E)).toFunctor
  have : V.Full := hfull
  have hk : ∀ p : B ⟶ E, V.obj (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj ((ihom B).obj E)) (diagramVertex p)) =
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom A).obj E))
        (diagramVertex (i ≫ p)) := fun p =>
    congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom A).obj E)))
      (pre_app_diagramVertex i p)
  obtain ⟨k, k₀, k₁, hkm⟩ := exists_cls_eq (f := f) (g := g)
    (V.preimage (eqToHom (hk f) ≫ cls h h₀ h₁ ≫ eqToHom (hk g).symm))
  have r₀ : ι₀ ≫ (i ▷ Δ[1]) ≫ k = i ≫ f := by rw [ι₀_whiskerRight, k₀]
  have r₁ : ι₁ ≫ (i ▷ Δ[1]) ≫ k = i ≫ g := by rw [ι₁_whiskerRight, k₁]
  refine ⟨k, k₀, k₁, (homotopic_iff_cls _ h r₀ r₁ h₀ h₁).2 ?_⟩
  have hV := (congrArg V.map hkm).trans (V.map_preimage _)
  have hE : eqToHom (hk f).symm ≫ V.map (cls k k₀ k₁) ≫ eqToHom (hk g) =
      cls ((i ▷ Δ[1]) ≫ k) r₀ r₁ :=
    TwoCells.eqToHom_homMk_eqToHom _ _ (pre_app_homEdge k k₀ k₁) _ _
  rw [← hE, hV]
  exact eqToHom_conj _ _ _

/-- **Faithfulness**: transformations whose restrictions along a localisation are homotopic are
homotopic. -/
theorem homotopic_of_restrict (hi : IsLocalizationAt S i) [Quasicategory E]
    {a b : B ⊗ Δ[1] ⟶ E} (h₀ : ι₀ ≫ b = ι₀ ≫ a) (h₁ : ι₁ ≫ b = ι₁ ≫ a)
    (h : Homotopic ((i ▷ Δ[1]) ≫ a) ((i ▷ Δ[1]) ≫ b)) : Homotopic a b := by
  obtain ⟨-, hfaith, -⟩ := hi.2 E inferInstance
  let V := (hoFunctor.map ((pre i).app E)).toFunctor
  have : V.Faithful := hfaith
  refine (homotopic_iff_cls a b rfl rfl h₀ h₁).2 (V.map_injective ?_)
  have key := (homotopic_iff_cls _ _ (ι₀_whiskerRight i a) (ι₁_whiskerRight i a)
    ((ι₀_whiskerRight i b).trans (by rw [h₀])) ((ι₁_whiskerRight i b).trans (by rw [h₁]))).1 h
  have hk : ∀ p : B ⟶ E, V.obj (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj ((ihom B).obj E)) (diagramVertex p)) =
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom A).obj E))
        (diagramVertex (i ≫ p)) := fun p =>
    congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom A).obj E)))
      (pre_app_diagramVertex i p)
  have hE : ∀ (c : B ⊗ Δ[1] ⟶ E) (c₀ : ι₀ ≫ c = ι₀ ≫ a) (c₁ : ι₁ ≫ c = ι₁ ≫ a),
      eqToHom (hk (ι₀ ≫ a)).symm ≫ V.map (cls c c₀ c₁) ≫ eqToHom (hk (ι₁ ≫ a)) =
        cls ((i ▷ Δ[1]) ≫ c) ((ι₀_whiskerRight i c).trans (congrArg (i ≫ ·) c₀))
          ((ι₁_whiskerRight i c).trans (congrArg (i ≫ ·) c₁)) := fun c c₀ c₁ =>
    TwoCells.eqToHom_homMk_eqToHom _ _ (pre_app_homEdge c c₀ c₁) _ _
  exact eqToHom_conj_injective _ _ ((hE a rfl rfl).trans (key.trans (hE b h₀ h₁).symm))

/-- Fullness with a further factor in front. -/
theorem exists_full_whiskerLeft (hi : IsLocalizationAt S i) [Quasicategory E]
    (f g : X ⊗ B ⟶ E) (h : (X ⊗ A) ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = (X ◁ i) ≫ f)
    (h₁ : ι₁ ≫ h = (X ◁ i) ≫ g) :
    ∃ k : (X ⊗ B) ⊗ Δ[1] ⟶ E, ι₀ ≫ k = f ∧ ι₁ ≫ k = g ∧
      Homotopic (((X ◁ i) ▷ Δ[1]) ≫ k) h := by
  have e₀ : ι₀ ≫ transpose h = i ≫ curry f := by
    rw [← curry_natural_left, ← h₀, ← curry_uncurry (ι₀ ≫ transpose h), ← ι₀_untranspose,
      untranspose_transpose]
  have e₁ : ι₁ ≫ transpose h = i ≫ curry g := by
    rw [← curry_natural_left, ← h₁, ← curry_uncurry (ι₁ ≫ transpose h), ← ι₁_untranspose,
      untranspose_transpose]
  obtain ⟨k, k₀, k₁, hk⟩ := exists_full hi (curry f) (curry g) (transpose h) e₀ e₁
  refine ⟨untranspose k, ?_, ?_, ?_⟩
  · rw [ι₀_untranspose, k₀, uncurry_curry]
  · rw [ι₁_untranspose, k₁, uncurry_curry]
  · have h' := hk.untranspose
    rwa [untranspose_whiskerRight, untranspose_transpose] at h'

/-- Fullness with a further factor behind. -/
theorem exists_full_whiskerRight (hi : IsLocalizationAt S i) [Quasicategory E]
    (f g : B ⊗ X ⟶ E) (h : (A ⊗ X) ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = (i ▷ X) ≫ f)
    (h₁ : ι₁ ≫ h = (i ▷ X) ≫ g) :
    ∃ k : (B ⊗ X) ⊗ Δ[1] ⟶ E, ι₀ ≫ k = f ∧ ι₁ ≫ k = g ∧
      Homotopic (((i ▷ X) ▷ Δ[1]) ≫ k) h := by
  have hb : (X ◁ i) ≫ (β_ X B).hom = (β_ X A).hom ≫ (i ▷ X) :=
    BraidedCategory.braiding_naturality_right X i
  obtain ⟨k, k₀, k₁, hk⟩ := exists_full_whiskerLeft hi ((β_ X B).hom ≫ f) ((β_ X B).hom ≫ g)
    (((β_ X A).hom ▷ Δ[1]) ≫ h)
    (by rw [ι₀_whiskerRight, h₀, ← Category.assoc, ← Category.assoc, hb])
    (by rw [ι₁_whiskerRight, h₁, ← Category.assoc, ← Category.assoc, hb])
  refine ⟨((β_ X B).inv ▷ Δ[1]) ≫ k, ?_, ?_, ?_⟩
  · rw [ι₀_whiskerRight, k₀, Iso.inv_hom_id_assoc]
  · rw [ι₁_whiskerRight, k₁, Iso.inv_hom_id_assoc]
  · have h' := hk.restrict (β_ X A).inv
    simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp] at h' ⊢
    rwa [show (i ▷ X) ≫ (β_ X B).inv = (β_ X A).inv ≫ (X ◁ i) from
      (Iso.comp_inv_eq _).2 (by rw [Category.assoc, hb, Iso.inv_hom_id_assoc])]

end Restriction

/-! ### Transformations at an edge -/

section EdgeTransformation

variable {S T C : SSet.{u}}

/-- The transformation between constant maps of an edge. -/
def edgeTransformation (S : SSet.{u}) {x y : C _⦋0⦌} (e : Edge x y) : S ⊗ Δ[1] ⟶ C :=
  snd S Δ[1] ≫ SSet.yonedaEquiv.symm e.edge

/-- The transformation of an edge starts at the constant map at its source. -/
theorem ι₀_edgeTransformation (S : SSet.{u}) {x y : C _⦋0⦌} (e : Edge x y) :
    ι₀ ≫ edgeTransformation S e = SSet.const x := by
  rw [edgeTransformation, ι₀_snd_assoc, SSet.const_comp, Edge.yonedaEquiv_symm_app_zero]

/-- The transformation of an edge ends at the constant map at its target. -/
theorem ι₁_edgeTransformation (S : SSet.{u}) {x y : C _⦋0⦌} (e : Edge x y) :
    ι₁ ≫ edgeTransformation S e = SSet.const y := by
  rw [edgeTransformation, ι₁_snd_assoc, SSet.const_comp, Edge.yonedaEquiv_symm_app_one]

/-- The transformation of a degenerate edge is constant. -/
theorem edgeTransformation_id (S : SSet.{u}) (x : C _⦋0⦌) :
    edgeTransformation S (Edge.id x) = fst S Δ[1] ≫ SSet.const x := by
  rw [edgeTransformation, Edge.id_edge,
    ← (SSet.yonedaEquiv (X := C)).apply_symm_apply x, ← stdSimplex.yonedaEquiv_σ_comp,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
    SSet.comp_const, SSet.comp_const]

/-- A triangle of edges is a composite of their transformations. -/
theorem isComposite_edgeTransformation (S : SSet.{u}) {x y z : C _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (s : Edge.CompStruct e f g) :
    IsComposite (edgeTransformation S e) (edgeTransformation S f) (edgeTransformation S g) := by
  refine ⟨snd S Δ[2] ≫ SSet.yonedaEquiv.symm s.simplex, ?_, ?_, ?_⟩ <;>
    rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  · rw [s.d₂]; rfl
  · rw [s.d₀]; rfl
  · rw [s.d₁]; rfl

/-- Restricting a transformation to a vertex gives the transformation of its component. -/
theorem whiskerRight_const_comp (v : S _⦋0⦌) (h : S ⊗ Δ[1] ⟶ C) {x y : C _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h) = e.edge) :
    ((SSet.const v : T ⟶ S) ▷ Δ[1]) ≫ h = edgeTransformation T e := by
  rw [edgeTransformation, ← he, Equiv.symm_apply_apply, ← Category.assoc, comp_lift,
    SSet.comp_const, Category.comp_id]
  exact congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _
    (by rw [whiskerRight_fst, lift_fst, SSet.comp_const]) (by simp))

end EdgeTransformation

/-! ### Products -/

section Products

variable {A : Type (u + 1)} [Category.{u} A] [HasFiniteProducts A]

/-- A pair of chains is a chain of pairs. -/
def nervePair (A : Type (u + 1)) [Category.{u} A] : nerve A ⊗ nerve A ⟶ nerve (A × A) where
  app _ := ↾fun z => Functor.prod' z.1 z.2
  naturality _ _ _ := rfl

/-- The product of two objects, as a functor. -/
abbrev prodFunctor (A : Type (u + 1)) [Category.{u} A] [HasFiniteProducts A] : A × A ⥤ A :=
  Functor.uncurry.obj prod.functor

/-- The first projection, as a transformation. -/
def prodFst (A : Type (u + 1)) [Category.{u} A] [HasFiniteProducts A] :
    prodFunctor A ⟶ CategoryTheory.Prod.fst A A where
  app p := prod.fst
  naturality p q f := by
    change (prod.map f.1 (𝟙 p.2) ≫ prod.map (𝟙 q.1) f.2) ≫ prod.fst = prod.fst ≫ f.1
    rw [prod.map_map, prod.map_fst, Category.comp_id]

/-- The second projection, as a transformation. -/
def prodSnd (A : Type (u + 1)) [Category.{u} A] [HasFiniteProducts A] :
    prodFunctor A ⟶ CategoryTheory.Prod.snd A A where
  app p := prod.snd
  naturality p q f := by
    change (prod.map f.1 (𝟙 p.2) ≫ prod.map (𝟙 q.1) f.2) ≫ prod.snd = prod.snd ≫ f.2
    rw [prod.map_map, prod.map_snd, Category.id_comp]

/-- The diagonal, as a transformation. -/
def prodDiag (A : Type (u + 1)) [Category.{u} A] [HasFiniteProducts A] :
    𝟭 A ⟶ Functor.prod' (𝟭 A) (𝟭 A) ⋙ prodFunctor A where
  app a := prod.lift (𝟙 a) (𝟙 a)
  naturality a b f := by
    change f ≫ prod.lift (𝟙 b) (𝟙 b) =
      prod.lift (𝟙 a) (𝟙 a) ≫ prod.map f (𝟙 a) ≫ prod.map (𝟙 b) f
    rw [prod.map_map, prod.lift_map, prod.comp_lift]
    simp

variable (W : MorphismProperty A) [W.ContainsIdentities] [W.IsStableUnderFiniteProducts]
  {C : SSet.{u + 1}} [Quasicategory C] {L : nerve A ⟶ C}

/-- The class is stable under products with an object on the right. -/
theorem prod_map_id_mem {a a' : A} (b : A) (f : a ⟶ a') (hf : W f) :
    W (prod.map f (𝟙 b)) := by
  refine MorphismProperty.limMap _ fun j => ?_
  obtain ⟨_ | _⟩ := j
  · exact hf
  · exact W.id_mem b

/-- The class is stable under products with an object on the left. -/
theorem id_prod_map_mem (a : A) {b b' : A} (f : b ⟶ b') (hf : W f) :
    W (prod.map (𝟙 a) f) := by
  refine MorphismProperty.limMap _ fun j => ?_
  obtain ⟨_ | _⟩ := j
  · exact W.id_mem a
  · exact hf

variable {W}

open CobordismGeneral.Localisation in
/-- **The product extends to the localisation**, up to natural equivalence. -/
theorem exists_productExtension
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) :
    ∃ R : C ⊗ C ⟶ C,
      NatEquiv ((L ▷ nerve A) ≫ (C ◁ L) ≫ R) (nervePair A ≫ nerveMap (prodFunctor A) ≫ L) := by
  let P : nerve A ⊗ nerve A ⟶ C := nervePair A ≫ nerveMap (prodFunctor A) ≫ L
  -- first extend in the first variable
  let f₁ : nerve A ⟶ (ihom (nerve A)).obj C := curry ((β_ _ _).hom ≫ P)
  have hf₁ : ∀ e : (nerve A) _⦋1⦌, W (e : ComposableArrows A 1).hom →
      ((ihom (nerve A)).obj C).IsInvertibleEdge (f₁.app _ e) := by
    intro e he
    refine isInvertibleEdge_of_components _ fun k => ?_
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
    refine hL.1 (Functor.prod' e ((Functor.const _).obj b) ⋙ prodFunctor A) ?_
    change W (prod.map (e.map' 0 1) (𝟙 _) ≫ prod.map (𝟙 _) (𝟙 b))
    rw [prod.map_id_id, Category.comp_id]
    exact prod_map_id_mem W b _ he
  obtain ⟨M₁, hM₁⟩ := exists_extension hL inferInstance f₁ hf₁
  let G : C ⊗ nerve A ⟶ C := (β_ _ _).hom ≫ uncurry M₁
  have hG : NatEquiv ((L ▷ nerve A) ≫ G) P := by
    have h := natEquiv_comp_left (β_ (nerve A) (nerve A)).hom (natEquiv_uncurry hM₁)
    rw [uncurry_natural_left, uncurry_curry, SymmetricCategory.symmetry_assoc,
      ← BraidedCategory.braiding_naturality_left_assoc] at h
    exact h
  -- then in the second
  let f₂ : nerve A ⟶ (ihom C).obj C := curry G
  have hf₂ : ∀ e : (nerve A) _⦋1⦌, W (e : ComposableArrows A 1).hom →
      ((ihom C).obj C).IsInvertibleEdge (f₂.app _ e) := by
    intro e he
    have hP : ((ihom (nerve A)).obj C).IsInvertibleEdge ((curry P).app _ e) := by
      refine isInvertibleEdge_of_components _ fun k => ?_
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
      refine hL.1 (Functor.prod' ((Functor.const _).obj a) e ⋙ prodFunctor A) ?_
      change W (prod.map (𝟙 a) (𝟙 _) ≫ prod.map (𝟙 _) (e.map' 0 1))
      rw [prod.map_id_id, Category.id_comp]
      exact id_prod_map_mem W a _ he
    -- the restricted edge is invertible
    have hres : ((ihom (nerve A)).obj C).IsInvertibleEdge
        (((pre L).app C).app _ (f₂.app _ e)) := by
      have h2 : f₂ ≫ (pre L).app C = curry ((L ▷ nerve A) ≫ G) := curry_pre_app L G
      obtain ⟨m⟩ := natEquiv_symm (natEquiv_curry hG)
      have := InfinityCat.LocalizationExistence.invertsEdges_of_iso
        (S := fun z => z = e) (G := diagramVertex (curry P))
        (G' := diagramVertex (curry ((L ▷ nerve A) ≫ G))) m
        (fun z hz => by rw [homOfVertex_diagramVertex_eq, hz]; exact hP) e rfl
      rw [homOfVertex_diagramVertex_eq, ← h2] at this
      exact this
    -- restriction along `L` reflects invertible edges
    obtain ⟨hfull, hfaith, -⟩ := hL.2 C inferInstance
    let V := (hoFunctor.map ((pre L).app C)).toFunctor
    have : V.Full := hfull
    have : V.Faithful := hfaith
    let ε : Edge (((ihom C).obj C).δ 1 (f₂.app _ e)) (((ihom C).obj C).δ 0 (f₂.app _ e)) :=
      Edge.mk (f₂.app _ e) rfl rfl
    have hV : IsIso (V.map (Truncated.HomotopyCategory.homMk ε.toTruncated)) :=
      (isInvertibleEdge_iff_isIso_homMk (ε.map ((pre L).app C))).1 hres
    exact (isInvertibleEdge_iff_isIso_homMk ε).2 (isIso_of_fully_faithful V _)
  obtain ⟨M₂, hM₂⟩ := exists_extension hL inferInstance f₂ hf₂
  refine ⟨uncurry M₂, natEquiv_trans (natEquiv_comp_left (L ▷ nerve A) ?_) hG⟩
  have h := natEquiv_uncurry hM₂
  rw [uncurry_natural_left, uncurry_curry] at h
  exact h

open CobordismGeneral.Localisation in
/-- A natural equivalence gives a transformation with a left inverse. -/
theorem exists_transformation_of_natEquiv {X : SSet.{u + 1}} {f g : X ⟶ C} (h : NatEquiv f g) :
    ∃ θ θ' : X ⊗ Δ[1] ⟶ C, ι₀ ≫ θ = f ∧ ι₁ ≫ θ = g ∧ ι₀ ≫ θ' = g ∧ ι₁ ≫ θ' = f ∧
      IsComposite θ' θ (fst _ _ ≫ g) := by
  obtain ⟨e⟩ := h
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := exists_cls_eq (f := f) (g := g) e.hom
  obtain ⟨θ', θ'₀, θ'₁, hθ'⟩ := exists_cls_eq (f := g) (g := f) e.inv
  refine ⟨θ, θ', θ₀, θ₁, θ'₀, θ'₁, (isComposite_iff_cls θ' θ _ θ'₀ θ'₁ θ₀ θ₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).2 ?_⟩
  rw [hθ, hθ', cls_fst]
  exact e.inv_hom_id

variable (L) in
/-- The edge of the image of a morphism. -/
abbrev imageEdge {a b : A} (f : a ⟶ b) :
    Edge (L.app (op ⦋0⦌) (nerveEquiv.symm a)) (L.app (op ⦋0⦌) (nerveEquiv.symm b)) :=
  (nerve.edgeMk f).map L

omit [HasFiniteProducts A] [Quasicategory C] in
/-- The component of the image of a natural transformation. -/
theorem component_nerveHomotopy_comp {B : Type (u + 1)} [Category.{u} B] {F G : B ⥤ A}
    (α : F ⟶ G) (b : B) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm b)) (𝟙 Δ[1]) ≫ nerveHomotopy α ≫ L) =
      (imageEdge L (α.app b)).edge := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
  exact congrArg (L.app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [HasFiniteProducts A] [Quasicategory C] in
/-- The image of a composite morphism is a composite of transformations. -/
theorem isComposite_imageEdge (S : SSet.{u + 1}) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    IsComposite (edgeTransformation S (imageEdge L f)) (edgeTransformation S (imageEdge L g))
      (edgeTransformation S (imageEdge L (f ≫ g))) :=
  isComposite_edgeTransformation S
    (((nerve.nonempty_compStruct_iff f g _).2 rfl).some.map L)

/-- **Binary pairing**: over two transformations to constant maps at images of objects there is
one to the constant map at the image of their product. -/
theorem exists_lift_prod (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    (a b : A) {S : SSet.{u + 1}} (P : S ⟶ C) (ℓ₁ ℓ₂ : S ⊗ Δ[1] ⟶ C)
    (s₁ : ι₀ ≫ ℓ₁ = P) (t₁ : ι₁ ≫ ℓ₁ = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (s₂ : ι₀ ≫ ℓ₂ = P) (t₂ : ι₁ ≫ ℓ₂ = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm b))) :
    ∃ g : S ⊗ Δ[1] ⟶ C, ι₀ ≫ g = P ∧
      ι₁ ≫ g = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm (a ⨯ b))) ∧
      IsComposite g (edgeTransformation S (imageEdge L (prod.fst : a ⨯ b ⟶ a))) ℓ₁ ∧
      IsComposite g (edgeTransformation S (imageEdge L (prod.snd : a ⨯ b ⟶ b))) ℓ₂ := by
  obtain ⟨R, hR⟩ := exists_productExtension hL
  obtain ⟨θ, θ', θ₀, θ₁, θ'₀, θ'₁, hθ⟩ := exists_transformation_of_natEquiv hR
  let N : nerve A ⊗ nerve A ⟶ nerve A := nervePair A ≫ nerveMap (prodFunctor A)
  let LL : nerve A ⊗ nerve A ⟶ C ⊗ C := (L ▷ nerve A) ≫ (C ◁ L)
  let ΔA : nerve A ⟶ nerve A ⊗ nerve A := lift (𝟙 _) (𝟙 _)
  let ΔC : C ⟶ C ⊗ C := lift (𝟙 _) (𝟙 _)
  have hΔ : L ≫ ΔC = ΔA ≫ LL := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [ΔC, ΔA, LL]
  -- extending the projections
  have hpr : ∀ (pr : nerve A ⊗ nerve A ⟶ nerve A) (F : A × A ⥤ A) (α : prodFunctor A ⟶ F)
      (prC : C ⊗ C ⟶ C), nervePair A ≫ nerveMap F = pr → LL ≫ prC = pr ≫ L →
      ∃ ε : (C ⊗ C) ⊗ Δ[1] ⟶ C, ι₀ ≫ ε = R ∧ ι₁ ≫ ε = prC ∧
        IsComposite θ ((nervePair A ▷ Δ[1]) ≫ nerveHomotopy α ≫ L) ((LL ▷ Δ[1]) ≫ ε) := by
    intro pr F α prC hpr hprC
    let εA : (nerve A ⊗ nerve A) ⊗ Δ[1] ⟶ C := (nervePair A ▷ Δ[1]) ≫ nerveHomotopy α ≫ L
    have εA₁ : ι₁ ≫ εA = LL ≫ prC := by
      rw [ι₁_whiskerRight, ι₁_nerveHomotopy_assoc, hprC, ← hpr, Category.assoc]
    obtain ⟨hε, hc⟩ := exists_isComposite θ εA
      (by rw [θ₁, ι₀_whiskerRight, ι₀_nerveHomotopy_assoc])
    obtain ⟨k, k₀, k₁, hk⟩ := exists_full_whiskerRight (X := nerve A) hL ((C ◁ L) ≫ R)
      ((C ◁ L) ≫ prC) hε (hc.source.trans θ₀)
      (hc.target.trans (εA₁.trans (Category.assoc _ _ _)))
    obtain ⟨ε, ε₀, ε₁, hε'⟩ := exists_full_whiskerLeft (X := C) hL R prC k k₀ k₁
    refine ⟨ε, ε₀, ε₁, hc.congr (Homotopic.refl θ) (Homotopic.refl εA) ?_⟩
    have h' := hε'.restrict (L ▷ nerve A)
    rw [← comp_whiskerRight_assoc] at h'
    exact hk.symm.trans h'.symm
  obtain ⟨ε₁, ε₁₀, ε₁₁, hε₁⟩ := hpr (fst _ _) (CategoryTheory.Prod.fst A A) (prodFst A) (fst _ _)
    (by rfl) (by simp [LL])
  obtain ⟨ε₂, ε₂₀, ε₂₁, hε₂⟩ := hpr (snd _ _) (CategoryTheory.Prod.snd A A) (prodSnd A) (snd _ _)
    (by rfl) (by simp [LL])
  -- extending the diagonal
  let δA : nerve A ⊗ Δ[1] ⟶ C := nerveHomotopy (prodDiag A) ≫ L
  have δA₁ : ι₁ ≫ δA = ΔA ≫ N ≫ L := by
    rw [ι₁_nerveHomotopy_assoc, ← Category.assoc]
    rfl
  obtain ⟨hη, hm⟩ := exists_isComposite δA ((ΔA ▷ Δ[1]) ≫ θ') (by
    rw [δA₁, ι₀_whiskerRight, θ'₀, Category.assoc])
  obtain ⟨η, η₀, η₁, hη'⟩ := exists_full hL (𝟙 C) (ΔC ≫ R) hη
    (hm.source.trans (by rw [ι₀_nerveHomotopy_assoc, Category.comp_id]; rfl))
    (hm.target.trans (by rw [ι₁_whiskerRight, θ'₁, ← Category.assoc L, hΔ]; simp [LL]))
  -- the triangle identity
  have htri : ∀ (F : A × A ⥤ A) (α : prodFunctor A ⟶ F) (prC : C ⊗ C ⟶ C)
      (ε : (C ⊗ C) ⊗ Δ[1] ⟶ C), ι₀ ≫ ε = R → ι₁ ≫ ε = prC → ΔC ≫ prC = 𝟙 C →
      Functor.prod' (𝟭 A) (𝟭 A) ⋙ F = 𝟭 A → (∀ a, (prodDiag A).app a ≫ α.app (a, a) ≍ 𝟙 a) →
      IsComposite θ ((nervePair A ▷ Δ[1]) ≫ nerveHomotopy α ≫ L) ((LL ▷ Δ[1]) ≫ ε) →
      IsComposite η ((ΔC ▷ Δ[1]) ≫ ε) (fst _ _) := by
    intro F α prC ε hε₀ hε₁ hprC hF hid hε
    obtain ⟨x, hx⟩ := exists_isComposite η ((ΔC ▷ Δ[1]) ≫ ε)
      (by rw [η₁, ι₀_whiskerRight, hε₀])
    have x₀ : ι₀ ≫ x = 𝟙 C := hx.source.trans η₀
    have x₁ : ι₁ ≫ x = 𝟙 C := hx.target.trans (by rw [ι₁_whiskerRight, hε₁, hprC])
    refine hx.congr (Homotopic.refl η) (Homotopic.refl _) ?_
    refine homotopic_of_restrict hL ((ι₀_fst _).trans x₀.symm) ((ι₁_fst _).trans x₁.symm) ?_
    -- after restriction along `L`
    have h₁ := hx.restrict L
    rw [← comp_whiskerRight_assoc L ΔC, hΔ, comp_whiskerRight_assoc] at h₁
    have h₂ := h₁.congr hη' (Homotopic.refl _) (Homotopic.refl _)
    have hid' : Homotopic ((ΔA ▷ Δ[1]) ≫ (fst _ _ ≫ N ≫ L)) (fst _ _ ≫ ΔA ≫ N ≫ L) := by
      rw [whiskerRight_fst_assoc]
      exact Homotopic.refl _
    have hmid : IsComposite ((ΔA ▷ Δ[1]) ≫ θ') ((ΔA ▷ Δ[1]) ≫ (LL ▷ Δ[1]) ≫ ε)
        ((ΔA ▷ Δ[1]) ≫ (nervePair A ▷ Δ[1]) ≫ nerveHomotopy α ≫ L) := by
      refine ((IsComposite.assoc hθ hε _).2 ?_).restrict ΔA
      exact isComposite_fst_left _ (by rw [ι₀_whiskerRight, ι₀_nerveHomotopy_assoc])
    have h₃ := (IsComposite.assoc hm hmid _).2 h₂
    -- the same composite in `A`
    have h₄ : IsComposite δA ((ΔA ▷ Δ[1]) ≫ (nervePair A ▷ Δ[1]) ≫ nerveHomotopy α ≫ L)
        (fst _ _ ≫ L) := by
      let β : Functor.prod' (𝟭 A) (𝟭 A) ⋙ prodFunctor A ⟶ Functor.prod' (𝟭 A) (𝟭 A) ⋙ F :=
        Functor.whiskerLeft (Functor.prod' (𝟭 A) (𝟭 A)) α
      refine ⟨nervePrism (prodDiag A) β ≫ L, ?_, ?_, ?_⟩
      · rw [← Category.assoc, δ_two_nervePrism]
      · rw [← Category.assoc, δ_zero_nervePrism, ← whiskerRight_nerveMap_comp_nerveHomotopy,
          Category.assoc, ← comp_whiskerRight_assoc]
        rfl
      · rw [← Category.assoc, δ_one_nervePrism]
        have key : ∀ (G : A ⥤ A) (_ : G = 𝟭 A) (γ : 𝟭 A ⟶ G), (∀ a, γ.app a ≍ 𝟙 a) →
            nerveHomotopy γ = fst _ _ := by
          rintro G rfl γ hγ
          rw [show γ = 𝟙 (𝟭 A) from NatTrans.ext (funext fun a => eq_of_heq (hγ a)),
            nerveHomotopy_id]
          exact Category.comp_id _
        rw [key _ hF (prodDiag A ≫ β) hid]
    rw [whiskerRight_fst]
    exact h₃.homotopic h₄
  have htri₁ : IsComposite η ((ΔC ▷ Δ[1]) ≫ ε₁) (fst _ _) :=
    htri _ (prodFst A) _ ε₁ ε₁₀ ε₁₁ (lift_fst _ _) rfl
      (fun a => heq_of_eq (prod.lift_fst _ _)) hε₁
  have htri₂ : IsComposite η ((ΔC ▷ Δ[1]) ≫ ε₂) (fst _ _) :=
    htri _ (prodSnd A) _ ε₂ ε₂₀ ε₂₁ (lift_snd _ _) rfl
      (fun a => heq_of_eq (prod.lift_snd _ _)) hε₂
  -- the pairing
  let v : (nerve A ⊗ nerve A : SSet.{u + 1}) _⦋0⦌ := (nerveEquiv.symm a, nerveEquiv.symm b)
  let k : S ⟶ nerve A ⊗ nerve A := SSet.const v
  let xa := L.app (op ⦋0⦌) (nerveEquiv.symm a)
  let xb := L.app (op ⦋0⦌) (nerveEquiv.symm b)
  have hkLL : k ≫ LL = lift (SSet.const xa) (SSet.const xb) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, show LL ≫ fst _ _ = fst _ _ ≫ L by simp [LL]]
      rw [← Category.assoc]
      exact (congrArg (· ≫ L) (SSet.const_comp _ _)).trans (SSet.const_comp _ _)
    · rw [Category.assoc, lift_snd, show LL ≫ snd _ _ = snd _ _ ≫ L by simp [LL]]
      rw [← Category.assoc]
      exact (congrArg (· ≫ L) (SSet.const_comp _ _)).trans (SSet.const_comp _ _)
  let pl : S ⊗ Δ[1] ⟶ C ⊗ C := lift ℓ₁ ℓ₂
  have pl₀ : ι₀ ≫ pl = P ≫ ΔC := by
    rw [comp_lift, s₁, s₂, comp_lift, Category.comp_id]
  have pl₁ : ι₁ ≫ pl = k ≫ LL := by rw [comp_lift, t₁, t₂, hkLL]
  obtain ⟨c₁, hc₁⟩ := exists_isComposite ((P ▷ Δ[1]) ≫ η) (pl ≫ R)
    (by rw [ι₁_whiskerRight, η₁, ← Category.assoc, ← Category.assoc ι₀, pl₀])
  have kθ₁ : ι₁ ≫ (k ▷ Δ[1]) ≫ θ =
      SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm (a ⨯ b))) := by
    rw [ι₁_whiskerRight, θ₁, SSet.const_comp]
    exact congrArg SSet.const (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨g, hg⟩ := exists_isComposite c₁ ((k ▷ Δ[1]) ≫ θ)
    (by rw [hc₁.target, ← Category.assoc, pl₁, ι₀_whiskerRight, θ₀]; simp [LL])
  refine ⟨g, hg.source.trans (hc₁.source.trans (by rw [ι₀_whiskerRight, η₀, Category.comp_id])),
    hg.target.trans kθ₁, ?_⟩
  have main : ∀ {F : A × A ⥤ A} (α : prodFunctor A ⟶ F) {prC : C ⊗ C ⟶ C}
      {ε : (C ⊗ C) ⊗ Δ[1] ⟶ C} (ℓ : S ⊗ Δ[1] ⟶ C) {c : A} (π : a ⨯ b ⟶ c),
      ι₀ ≫ ε = R → ι₁ ≫ ε = prC → pl ≫ prC = ℓ → ι₀ ≫ ℓ = P →
      (imageEdge L (α.app (a, b))).edge = (imageEdge L π).edge →
      IsComposite θ ((nervePair A ▷ Δ[1]) ≫ nerveHomotopy α ≫ L) ((LL ▷ Δ[1]) ≫ ε) →
      IsComposite η ((ΔC ▷ Δ[1]) ≫ ε) (fst _ _) →
      IsComposite g (edgeTransformation S (imageEdge L π)) ℓ := by
    intro F α prC ε ℓ c π hε₀ hε₁ hℓ hℓ₀ hπ hε hη
    have hk : (k ▷ Δ[1]) ≫ (nervePair A ▷ Δ[1]) ≫ nerveHomotopy α ≫ L =
        edgeTransformation S (imageEdge L π) := by
      rw [← comp_whiskerRight_assoc, SSet.const_comp]
      refine whiskerRight_const_comp _ _ _ (Eq.trans ?_ hπ)
      refine Eq.trans ?_ (component_nerveHomotopy_comp α (a, b))
      exact congrArg (fun z => SSet.yonedaEquiv
        (lift (SSet.const z) (𝟙 Δ[1]) ≫ nerveHomotopy α ≫ L)) (ComposableArrows.ext₀ rfl)
    have h₁ := hε.restrict k
    rw [hk] at h₁
    obtain ⟨d, hd₁, hd₂⟩ := exists_interchange pl ε pl₀ pl₁ hε₀ hε₁
    rw [hℓ, comp_whiskerRight_assoc] at hd₂
    rw [comp_whiskerRight_assoc] at hd₁
    have h₂ := hη.restrict P
    rw [whiskerRight_fst] at h₂
    have h₃ : IsComposite (fst _ _ ≫ P) ℓ ℓ := isComposite_fst_left ℓ hℓ₀
    have h₄ := (IsComposite.assoc h₂ hd₂ ℓ).2 h₃
    have h₅ := (IsComposite.assoc hc₁ hd₁ ℓ).1 h₄
    exact (IsComposite.assoc hg h₁ ℓ).1 h₅
  exact ⟨main (prodFst A) ℓ₁ prod.fst ε₁₀ ε₁₁ (lift_fst _ _) s₁ rfl hε₁ htri₁,
    main (prodSnd A) ℓ₂ prod.snd ε₂₀ ε₂₁ (lift_snd _ _) s₂ rfl hε₂ htri₂⟩

omit [W.ContainsIdentities] [W.IsStableUnderFiniteProducts] in
/-- Every map to `C` has a transformation to the constant map at the image of the point. -/
theorem exists_lift_terminal (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    {S : SSet.{u + 1}} (P : S ⟶ C) :
    ∃ g : S ⊗ Δ[1] ⟶ C, ι₀ ≫ g = P ∧
      ι₁ ≫ g = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm (⊤_ A))) := by
  let τ : 𝟭 A ⟶ (Functor.const A).obj (⊤_ A) :=
    { app := fun a => terminal.from a
      naturality := fun _ _ _ => terminal.hom_ext _ _ }
  obtain ⟨η, η₀, η₁, -⟩ := exists_full hL (𝟙 C)
    (SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm (⊤_ A)))) (nerveHomotopy τ ≫ L)
    (by rw [ι₀_nerveHomotopy_assoc, Category.comp_id]; rfl)
    (by
      rw [ι₁_nerveHomotopy_assoc, SSet.comp_const, nerveMap_const]
      exact SSet.const_comp _ _)
  exact ⟨(P ▷ Δ[1]) ≫ η, by rw [ι₀_whiskerRight, η₀, Category.comp_id],
    by rw [ι₁_whiskerRight, η₁, SSet.comp_const]⟩

/-- **Pairing with finite products.** -/
theorem exists_lift_pi (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) :
    ∀ {m : ℕ} (a : Fin m → A) {S : SSet.{u + 1}} (P : S ⟶ C) (ℓ : Fin m → (S ⊗ Δ[1] ⟶ C)),
      (∀ i, ι₀ ≫ ℓ i = P) →
      (∀ i, ι₁ ≫ ℓ i = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm (a i)))) →
      ∃ g : S ⊗ Δ[1] ⟶ C, ι₀ ≫ g = P ∧
        ι₁ ≫ g = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm (∏ᶜ a))) ∧
        ∀ i, IsComposite g (edgeTransformation S (imageEdge L (Pi.π a i))) (ℓ i) := by
  intro m
  induction m with
  | zero =>
    intro a S P ℓ _ _
    obtain ⟨g, g₀, g₁⟩ := exists_lift_terminal hL P
    let u : ⊤_ A ⟶ ∏ᶜ a := Pi.lift fun i : Fin 0 => i.elim0
    obtain ⟨g', hg'⟩ := exists_isComposite g (edgeTransformation S (imageEdge L u))
      (by rw [g₁, ι₀_edgeTransformation])
    exact ⟨g', hg'.source.trans g₀, hg'.target.trans (ι₁_edgeTransformation S _),
      fun i => i.elim0⟩
  | succ m ih =>
    intro a S P ℓ s t
    let a' : Fin m → A := fun i => a i.succ
    obtain ⟨g', s', t', hg'⟩ := ih a' P (fun i => ℓ i.succ) (fun i => s _) (fun i => t _)
    obtain ⟨g₂, g₂₀, g₂₁, hfst, hsnd⟩ :=
      exists_lift_prod hL (a 0) (∏ᶜ a') P (ℓ 0) g' (s 0) (t 0) s' t'
    let u : a 0 ⨯ ∏ᶜ a' ⟶ ∏ᶜ a :=
      Pi.lift (Fin.cases prod.fst fun i => prod.snd ≫ Pi.π a' i)
    obtain ⟨g, hg⟩ := exists_isComposite g₂ (edgeTransformation S (imageEdge L u))
      (by rw [g₂₁, ι₀_edgeTransformation])
    refine ⟨g, hg.source.trans g₂₀, hg.target.trans (ι₁_edgeTransformation S _), fun i => ?_⟩
    have hu := isComposite_imageEdge (L := L) S u (Pi.π a i)
    refine (IsComposite.assoc hg hu (ℓ i)).1 ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show u ≫ Pi.π a 0 = (prod.fst : a 0 ⨯ ∏ᶜ a' ⟶ a 0) from Pi.lift_π _ _]
      exact hfst
    · rw [show u ≫ Pi.π a j.succ = (prod.snd : a 0 ⨯ ∏ᶜ a' ⟶ _) ≫ Pi.π a' j from Pi.lift_π _ _]
      exact (IsComposite.assoc hsnd (isComposite_imageEdge S prod.snd (Pi.π a' j)) (ℓ j.succ)).2
        (hg' j)

/-- **Pairing with an object that is a product up to the class**: the same for an object with
morphisms to the factors whose map to the product is in the class. -/
theorem exists_lift_of_mem (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    {m : ℕ} {a : Fin m → A} {x : A} (p : ∀ i, x ⟶ a i) (hp : W (Pi.lift p))
    {S : SSet.{u + 1}} (P : S ⟶ C) (ℓ : Fin m → (S ⊗ Δ[1] ⟶ C)) (s : ∀ i, ι₀ ≫ ℓ i = P)
    (t : ∀ i, ι₁ ≫ ℓ i = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm (a i)))) :
    ∃ g : S ⊗ Δ[1] ⟶ C, ι₀ ≫ g = P ∧
      ι₁ ≫ g = SSet.const (L.app (op ⦋0⦌) (nerveEquiv.symm x)) ∧
      ∀ i, IsComposite g (edgeTransformation S (imageEdge L (p i))) (ℓ i) := by
  obtain ⟨g, g₀, g₁, hg⟩ := exists_lift_pi hL a P ℓ s t
  have hinv : C.IsInvertibleEdge (imageEdge L (Pi.lift p)).edge := hL.1 _ hp
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _
    ((SSet.isInvertibleEdge_iff_isIso_homMk (imageEdge L (Pi.lift p))).1 hinv)
  obtain ⟨g', hg'⟩ := exists_isComposite g (edgeTransformation S I.inv)
    (by rw [g₁, ι₀_edgeTransformation])
  refine ⟨g', hg'.source.trans g₀, hg'.target.trans (ι₁_edgeTransformation S _), fun i => ?_⟩
  have hJ : IsComposite (edgeTransformation S I.inv) (edgeTransformation S (imageEdge L (p i)))
      (edgeTransformation S (imageEdge L (Pi.π a i))) := by
    have h₁ := isComposite_edgeTransformation S I.invHomId
    have h₂ := isComposite_imageEdge (L := L) S (Pi.lift p) (Pi.π a i)
    rw [Pi.lift_π] at h₂
    refine (IsComposite.assoc h₁ h₂ _).2 ?_
    rw [edgeTransformation_id]
    exact isComposite_fst_left _ (ι₀_edgeTransformation _ _)
  exact (IsComposite.assoc hg' hJ (ℓ i)).1 (hg i)

open CobordismGeneral.Localisation in
/-- In the homotopy category of a localisation an endomorphism of the image of a product over
its projections is the identity. -/
theorem eq_id_of_comp_eq (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    {m : ℕ} {a : Fin m → A} {x : A} (p : ∀ i, x ⟶ a i) (hp : W (Pi.lift p))
    (g : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm x)) (L.app (op ⦋0⦌) (nerveEquiv.symm x)))
    (hg : ∀ i, Truncated.HomotopyCategory.homMk g.toTruncated ≫
        Truncated.HomotopyCategory.homMk (imageEdge L (p i)).toTruncated =
      Truncated.HomotopyCategory.homMk (imageEdge L (p i)).toTruncated) :
    Truncated.HomotopyCategory.homMk g.toTruncated = 𝟙 _ := by
  let G : A ⥤ ((SSet.truncation 2).obj C).HomotopyCategory :=
    { obj := fun b => Truncated.HomotopyCategory.mk (L.app _ (nerveEquiv.symm b))
      map := fun f => Truncated.HomotopyCategory.homMk (imageEdge L f).toTruncated
      map_id := fun b => by
        refine (congrArg (fun e => Truncated.HomotopyCategory.homMk (SSet.Edge.toTruncated e))
          (SSet.Edge.ext (congrArg SSet.Edge.edge ((congrArg (·.map L) (nerve.edgeMk_id b)).trans
            (SSet.Edge.map_id (X := nerve _) _ L))))).trans ?_
        exact Truncated.HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj C) _
      map_comp := fun f g => (Truncated.HomotopyCategory.homMk_comp_homMk
        (((nerve.nonempty_compStruct_iff _ _ _).2
          (rfl : f ≫ g = f ≫ g)).some.map L).toTruncated).symm }
  have : G.IsLocalization W := isLocalization_of_isLocalizationAt _ L hL G fun _ => rfl
  have : PreservesFiniteProducts G := CategoryTheory.Localization.preservesFiniteProducts G W
  have hl := isLimitFanMkObjOfIsLimit G a (Pi.π a) (productIsProduct a)
  have : IsIso (G.map (Pi.lift p)) := CategoryTheory.Localization.inverts G W _ hp
  refine (cancel_mono (G.map (Pi.lift p))).1 (Fan.IsLimit.hom_ext hl _ _ fun i => ?_)
  change (_ ≫ G.map (Pi.lift p)) ≫ G.map (Pi.π a i) = (_ ≫ G.map (Pi.lift p)) ≫ G.map (Pi.π a i)
  rw [Category.assoc, Category.assoc, ← G.map_comp, Pi.lift_π]
  exact (hg i).trans (Category.id_comp _).symm

end Products

end InfinityCat.ProductLocalization

end

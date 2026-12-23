import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Exchanges
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SwapSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Moves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Letters

/-!
# Moves of words among the members of a congruence

A congruence of cells of paths of layers which contains the cancellation of two exchanges, the
braid move and the slides of exchanges past single layers contains the cell of every move of words
of exchanges, read on the paths of the words.

## Main results

* `CobordismLow.mem_wordMove`: the cell of a move of words is a member.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {P : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- A member read between equal paths is one. -/
theorem mem_of_eqToHom (h : IsLayerCongruence (obj := obj) (hom := hom) P) {L L' : List O}
    {p q : Layers G L L'} (e : p = q) (i : p.eval obj hom ≅ q.eval obj hom)
    (hi : i.hom = eqToHom (congrArg (Layers.eval obj hom) e)) : P i := by
  obtain rfl : i = CategoryTheory.eqToIso (congrArg (Layers.eval obj hom) e) := Iso.ext hi
  exact h.eqToIso e

/-- A square natural along two cells, between paths of two steps, with the changes of its sides
through comparisons. -/
theorem square_conj {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ y₀ y₁ : B} {σ : x₀ ⟶ y₀}
    {σ' : x₁ ⟶ y₁} {P₁ P P' : x₀ ⟶ x₁} {Q₁ Q Q' : y₀ ⟶ y₁} {A C : x₀ ⟶ y₁}
    (s : BicatSquare σ σ' P₁ Q₁) (t : BicatSquare σ σ' P Q) (p : P₁ ≅ P) (q : Q₁ ≅ Q)
    (EP : P' ≅ P) (EQ : Q' ≅ Q) (a : A ≅ (σ ≫ 𝟙 y₀) ≫ Q') (c : C ≅ P' ≫ σ' ≫ 𝟙 y₁)
    (h : BicatSquare.IsNatural s t p.hom q.hom) :
    a ≪≫ (whiskerRightIso (ρ_ σ) _ ≪≫ whiskerLeftIso _ EQ ≪≫ t.symm ≪≫
        whiskerRightIso EP.symm σ' ≪≫ whiskerLeftIso P' (ρ_ σ').symm) ≪≫ c.symm =
      (whiskerRightIso (ρ_ σ).symm Q₁ ≪≫ whiskerLeftIso _ (q ≪≫ EQ.symm) ≪≫ a.symm).symm ≪≫
        s.symm ≪≫ (whiskerRightIso (p ≪≫ EP.symm) σ' ≪≫ whiskerLeftIso _ (ρ_ σ').symm ≪≫
          c.symm) := by
  simp only [BicatSquare.IsNatural] at h
  have h' : t.inv = σ ◁ q.inv ≫ s.inv ≫ p.hom ▷ σ' := by
    rw [← cancel_mono t.hom, Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc,
      whiskerLeft_inv_hom, Iso.inv_hom_id]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [h']
  bicategory

/-- The slide of an exchange past a word, read on paths, is a member. -/
theorem mem_wordMove_slide (h : IsLayerCongruence (obj := obj) (hom := hom) P)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer G L L'), P ((Move.slide x y f).eval obj hom))
    (x y : O) {L L' : List O} (e : SwapWord L L') :
    P (p := (SwapWord.comp (.swap x y L) (.lift y (.lift x e))).path)
      (q := (SwapWord.comp (.lift x (.lift y e)) (.swap x y L')).path)
      ((SwapWord.pathIso (obj := obj) hom _).symm ≪≫ (SwapMove.slide x y e).eval obj ≪≫
        SwapWord.pathIso hom _) := by
  have hm := PathReading.mem_exchange_swap h x y (hslide x y) (e.path (G := G))
  rw [PathReading.exchange_swap] at hm
  refine (congrArg (fun i => P
    (p := (SwapWord.comp (.swap x y L) (.lift y (.lift x e))).path)
    (q := (SwapWord.comp (.lift x (.lift y e)) (.swap x y L')).path) i) (Iso.ext ?_)).mpr hm
  have twice : ∀ (z₁ z₂ : O),
      SwapWord.pathIso (obj := obj) hom (SwapWord.lift z₁ (.lift z₂ e)) =
        tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (e.pathIso hom)) ≪≫
          (PathReading.liftTwiceIso z₁ z₂ (e.path (G := G))).symm := fun z₁ z₂ ↦ by
    simp only [SwapWord.pathIso, tensorIso_refl_trans, Iso.trans_assoc]
    ext
    rfl
  change ((whiskerRightIso (SwapWord.pathIso (obj := obj) hom (.swap x y L)) _ ≪≫
        whiskerLeftIso _ (SwapWord.pathIso hom (.lift y (.lift x e))) ≪≫
          ((SwapWord.swap x y L).path.evalAppend obj hom _).symm).symm ≪≫
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (e.eval obj)).symm ≪≫
      (whiskerRightIso (SwapWord.pathIso hom (.lift x (.lift y e))) _ ≪≫
        whiskerLeftIso _ (SwapWord.pathIso (obj := obj) hom (.swap x y L')) ≪≫
          ((SwapWord.lift x (.lift y e)).path.evalAppend obj hom _).symm)).hom = _
  rw [twice, twice]
  exact (congrArg Iso.hom (square_conj
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (e.eval obj))
    (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) ((e.path (G := G)).eval obj hom))
    (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (e.pathIso hom)))
    (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (e.pathIso hom)))
    (PathReading.liftTwiceIso x y e.path) (PathReading.liftTwiceIso y x e.path)
    ((Layers.single (.swap x y L)).evalAppend obj hom ((e.path.lift x).lift y))
    (((e.path.lift y).lift x).evalAppend obj hom (.single (.swap x y L')))
    (swapHeadNat_natural (𝟙 (𝟙 (obj x))) (𝟙 (𝟙 (obj y)))
      (e.pathIso (obj := obj) hom).hom))).symm

/-- The path of an exchange behind a letter names it through the unitor. -/
theorem pathIso_lift_swap (z x y : O) (L : List O) :
    SwapWord.pathIso (obj := obj) (G := G) hom (.lift z (.swap x y L)) =
      (ρ_ (tensorHom (𝟙 (obj z)) (swapHead (obj x) (obj y) (nest obj L)))).symm := by
  have k : (whiskerLeftIso _ (tensorId (obj z) (nest obj (y :: x :: L))).symm ≪≫
      compTensorLeft (obj z) (swapHead (obj x) (obj y) (nest obj L)) (𝟙 _)) ≪≫
        tensorIso (Iso.refl _) (ρ_ _) = ρ_ _ :=
    Iso.ext ((Category.assoc _ _ _).trans
      (compTensorLeft_comp_id (obj z) (swapHead (obj x) (obj y) (nest obj L))))
  exact (congrArg Iso.symm k)

/-- The cell of the braid move of words is that of the braid move of paths. -/
theorem mem_wordMove_braid
    (hbraid : ∀ (x y z : O) (L : List O), P ((Move.braid (G := G) x y z L).eval obj hom))
    (x y z : O) (L : List O) :
    P ((SwapWord.pathIso (obj := obj) hom _).symm ≪≫ (SwapMove.braid x y z L).eval obj ≪≫
      SwapWord.pathIso hom _) := by
  refine (congrArg (fun i => P (p := (SwapWord.comp (.swap x y (z :: L))
      (.comp (.lift y (.swap x z L)) (.swap y z (x :: L)))).path)
    (q := (SwapWord.comp (.lift x (.swap y z L))
      (.comp (.swap x z (y :: L)) (.lift z (.swap x y L)))).path) i) (Iso.ext ?_)).mpr
    (hbraid x y z L)
  simp only [↓pathIso_lift_swap, SwapWord.pathIso, SwapMove.eval, Move.eval, Layers.evalAppend,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  generalize swapHeadBraid (obj x) (obj y) (obj z) (nest obj L) = β
  bicategory

/-- Three parts composed in either order, with their comparisons. -/
theorem assoc_comparison {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ x₂ x₃ : B} {U A : x₀ ⟶ x₁}
    {U' A' : x₁ ⟶ x₂} {U'' A'' : x₂ ⟶ x₃} {AA : x₀ ⟶ x₂} {AA' : x₁ ⟶ x₃} {T T' : x₀ ⟶ x₃}
    (e : U ≅ A) (e' : U' ≅ A') (e'' : U'' ≅ A'') (a₁ : AA ≅ A ≫ A') (a₂ : T ≅ AA ≫ A'')
    (b₁ : AA' ≅ A' ≫ A'') (b₂ : T' ≅ A ≫ AA') (E : T ⟶ T')
    (h : E ≫ b₂.hom ≫ A ◁ b₁.hom = a₂.hom ≫ a₁.hom ▷ A'' ≫ (α_ _ _ _).hom) :
    ((whiskerRightIso (whiskerRightIso e U' ≪≫ whiskerLeftIso A e' ≪≫ a₁.symm) U'' ≪≫
          whiskerLeftIso AA e'' ≪≫ a₂.symm).symm ≪≫ α_ U U' U'' ≪≫
        whiskerRightIso e _ ≪≫ whiskerLeftIso A (whiskerRightIso e' U'' ≪≫
          whiskerLeftIso A' e'' ≪≫ b₁.symm) ≪≫ b₂.symm).hom = E := by
  have h' : E = a₂.hom ≫ a₁.hom ▷ A'' ≫ (α_ _ _ _).hom ≫ A ◁ b₁.inv ≫ b₂.inv := by
    rw [← reassoc_of% h, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [h', Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  simp [whisker_exchange_assoc]

/-- Two lifted parts composed, with their comparisons. -/
theorem lift_comparison (z : M) {p q r : M} {U A : p ⟶ q} {U' A' : q ⟶ r} {AA : p ⟶ r}
    {PA : tensorObj z p ⟶ tensorObj z q} {PA' : tensorObj z q ⟶ tensorObj z r}
    {T' PAA : tensorObj z p ⟶ tensorObj z r} (e : U ≅ A) (e' : U' ≅ A')
    (LA : PA ≅ tensorHom (𝟙 z) A) (LA' : PA' ≅ tensorHom (𝟙 z) A') (a : AA ≅ A ≫ A')
    (a' : T' ≅ PA ≫ PA') (LAA : PAA ≅ tensorHom (𝟙 z) AA) (E : T' ⟶ PAA)
    (h : a'.hom ≫ (LA.hom ▷ PA' ≫ tensorHom (𝟙 z) A ◁ LA'.hom) ≫ (compTensorLeft z A A').hom =
      E ≫ LAA.hom ≫ tensorHom₂ (𝟙 (𝟙 z)) a.hom) :
    ((whiskerRightIso (tensorIso (Iso.refl _) e ≪≫ LA.symm) _ ≪≫
          whiskerLeftIso PA (tensorIso (Iso.refl _) e' ≪≫ LA'.symm) ≪≫ a'.symm).symm ≪≫
        compTensorLeft z U U' ≪≫
        tensorIso (Iso.refl (𝟙 z)) (whiskerRightIso e U' ≪≫ whiskerLeftIso A e' ≪≫ a.symm) ≪≫
          LAA.symm).hom = E := by
  have hl := HomFunctor.compTensorLeft_natural_left z e.inv U'
  have hr := HomFunctor.compTensorLeft_natural_right z A e'.inv
  have tj : ∀ {x y : M} {f g : x ⟶ y} (i : f ≅ g),
      (tensorIso (Iso.refl (𝟙 z)) i).hom = tensorHom₂ (𝟙 (𝟙 z)) i.hom ∧
        (tensorIso (Iso.refl (𝟙 z)) i).inv = tensorHom₂ (𝟙 (𝟙 z)) i.inv := fun i ↦ ⟨rfl, rfl⟩
  generalize compTensorLeft z U U' = c at hl ⊢
  generalize compTensorLeft z A U' = c' at hl hr
  generalize compTensorLeft z A A' = c'' at hr h
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, (tj _).1, (tj _).2,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h ⊢
  have tt : ∀ {x y : M} {f g k : x ⟶ y} {W : tensorObj z x ⟶ tensorObj z y} (i : f ⟶ g)
      (j : g ⟶ k) (w : tensorHom (𝟙 z) k ⟶ W),
      tensorHom₂ (𝟙 (𝟙 z)) i ≫ tensorHom₂ (𝟙 (𝟙 z)) j ≫ w =
        tensorHom₂ (𝟙 (𝟙 z)) (i ≫ j) ≫ w := fun i j w ↦ by
    rw [← Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.comp_id]
  rw [reassoc_of% hl, whisker_exchange_assoc, whisker_exchange_assoc, reassoc_of% hr,
    reassoc_of% h, tt, tt, tt]
  simp [HomFunctor.tensorHom₂_id]

variable (h : IsLayerCongruence (obj := obj) (hom := hom) P)
  (hinv : ∀ (x y : O) (L : List O), P ((Move.involution (G := G) x y L).eval obj hom))
  (hbraid : ∀ (x y z : O) (L : List O), P ((Move.braid (G := G) x y z L).eval obj hom))
  (hslide : ∀ (x y : O) {L L' : List O} (f : Layer G L L'), P ((Move.slide x y f).eval obj hom))

include h hinv hbraid hslide

/-- The cell of a move of words, read on the paths of the words, is a member. -/
theorem mem_wordMove : ∀ {L L' : List O} {u u' : SwapWord L L'} (m : SwapMove u u'),
    P (p := u.path) (q := u'.path)
      ((u.pathIso (obj := obj) hom).symm ≪≫ m.eval obj ≪≫ u'.pathIso hom) := by
  intro L L' u u' m
  induction m with
  | involution x y L =>
    convert hinv x y L using 1
    ext
    simp only [SwapWord.pathIso, SwapMove.eval, Move.eval, Layers.evalAppend, Iso.trans_hom,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.refl_hom]
    bicategory
  | braid x y z L => exact mem_wordMove_braid hbraid x y z L
  | slide x y e => exact mem_wordMove_slide h hslide x y e
  | assoc e e' e'' =>
    refine mem_of_eqToHom h (Layers.append_assoc _ _ _) _ ?_
    exact assoc_comparison _ _ _ _ _ _ _ _ (Layers.evalAppend_assoc _ _ _)
  | leftUnit e =>
    convert h.refl (e.path (G := G)) using 1
    ext
    simp [SwapWord.pathIso, SwapMove.eval, Layers.evalAppend]
  | rightUnit e =>
    refine mem_of_eqToHom h (Layers.append_nil _) _ ?_
    rw [← Layers.evalAppend_nil]
    simp [SwapWord.pathIso, SwapMove.eval]
  | liftComp x e e' =>
    refine mem_of_eqToHom h (Layers.lift_append x _ _).symm _ ?_
    refine lift_comparison (obj x) _ _ _ _ _ _ _ _ ?_
    rw [← Layers.evalLift_append, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | liftId x L =>
    convert h.refl (Layers.nil (G := G) (x :: L)) using 1
    ext
    simp [SwapWord.pathIso, SwapMove.eval, Layers.evalLift]
    erw [tensor.map₂_id]
    simp
  | refl e =>
    convert h.refl (e.path (G := G)) using 1
    ext
    simp [SwapMove.eval]
  | symm m ih =>
    convert h.symm ih using 1
    ext
    simp [SwapMove.eval]
  | trans m m' ih ih' =>
    convert h.trans ih ih' using 1
    ext
    simp [SwapMove.eval]
  | whiskerLeft e m ih =>
    convert h.prependPath (e.path (G := G)) ih using 1
    ext
    simp only [SwapWord.pathIso, SwapMove.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  | whiskerRight m e ih =>
    convert h.append (e.path (G := G)) ih using 1
    ext
    simp only [SwapWord.pathIso, SwapMove.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      whiskerLeft_inv_hom_assoc]
  | lift x m ih =>
    convert h.lift x ih using 1
    simp only [SwapWord.pathIso, SwapMove.eval, Iso.trans_symm, Iso.symm_symm_eq,
      tensorIso_refl_trans, Iso.trans_assoc]
    rfl

end CobordismLow

import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.StageMoves
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.NewPair
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.RemovalInterchange
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.WordMembers

/-!
# A removal passes an insertion of the next stage

With compatible moves at the head, the interchange of a removed pair with an insertion is a member:
it is computed from the slides of both letters of the inserted pair past the removal, which are
members, and a move of words.

## Main results

* `CobordismLow.HasHeadMoves.mem_removeSlideTwice`: two slides past a removal are members.
* `CobordismLow.HasHeadMoves.natEv_ins`: the interchange of a removal with an insertion is one.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {G : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} {K : Type t}
  {e : tensorObj (obj a) (obj b) ⟶ unit} {d : K → (unit ⟶ tensorObj (obj a) (obj b))}
  {rem : ∀ L, G (a :: b :: L) L} {ins : K → ∀ L, G L (a :: b :: L)}
  {ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)}
  {η : ∀ k L, hom (ins k L) ≅ coevHead (d k) (nest obj L)} {k₀ : K}
  {φ' : SymmetricMonoidalBicategoryData.zigzagFst e (d k₀ ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : SymmetricMonoidalBicategoryData.zigzagSnd e (d k₀ ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}
  {P : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- Two letters slide past the removing layer. -/
abbrev removeSlideTwice (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)) (y x : O) (L : List O) :
    ((slideTwiceWord a b y x L).path.append
        (Layers.single (Layer.of (rem (y :: x :: L))))).eval obj hom ≅
      (Layers.single (.cons y (.cons x (.of (rem L))))).eval obj hom :=
  (slideTwiceWord a b y x L).path.evalAppend obj hom _ ≪≫
    whiskerRightIso ((slideTwiceWord a b y x L).pathIso hom).symm _ ≪≫
    whiskerLeftIso _ (ρ_ _ ≪≫ ε (y :: x :: L)) ≪≫ evHeadSlideTwice obj e y x L ≪≫
    (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (ε L))).symm ≪≫ (ρ_ _).symm

/-- A letter slides past the removing layer, read on the path of its word. -/
theorem removeSlide_eq (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L)) (x : O) (L : List O) :
    removeSlide ε x L =
      (SwapWord.comp (.swap x a (b :: L)) (.lift a (.swap x b L))).path.evalAppend obj hom
          (Layers.single (Layer.of (rem (x :: L)))) ≪≫
        whiskerRightIso ((SwapWord.comp (.swap x a (b :: L)) (.lift a (.swap x b L))).pathIso
          hom).symm _ ≪≫
        whiskerLeftIso _ (ρ_ _ ≪≫ ε (x :: L)) ≪≫ α_ _ _ _ ≪≫ evHeadSlide e (obj x) (nest obj L) ≪≫
        (tensorIso (Iso.refl _) (ε L)).symm ≪≫ (ρ_ _).symm := by
  have e₁ : tensorIso (Iso.refl (𝟙 (obj a))) (ρ_ ((Layer.swap x b L).eval obj hom (G := G))).symm ≪≫
      ((Layers.single (Layer.swap x b L)).evalLift obj hom a).symm = (ρ_ _).symm := by
    rw [evalLift_single, Iso.trans_symm, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  simp only [removeSlide, SwapWord.pathIso]
  erw [e₁]
  ext
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  dsimp only [Layers.eval]
  bicategory

/-- Two slides past a removed pair, one behind a factor, through comparisons of paths. -/
theorem slide_twice_step (y : M) {p q r : M} {t : M} {W₁ P₁ : p ⟶ q} (π₁ : W₁ ≅ P₁)
    {R₁ E₁ : q ⟶ r} (ρ₁ : R₁ ≅ E₁) {H₁ X₁ : p ⟶ r} (S₁ : W₁ ≫ E₁ ≅ H₁) (T₁ : H₁ ≅ X₁)
    {PR : p ⟶ r} (a₁ : PR ≅ P₁ ≫ R₁) {PL : tensorObj y p ⟶ tensorObj y q}
    (l₁ : PL ≅ tensorHom (𝟙 y) P₁) {W₂ P₂ : tensorObj y q ⟶ t} (π₂ : W₂ ≅ P₂)
    {R₂ E₂ : t ⟶ tensorObj y r} (ρ₂ : R₂ ≅ E₂) (S₂ : W₂ ≫ E₂ ≅ tensorHom (𝟙 y) E₁)
    {RL : tensorObj y q ⟶ tensorObj y r} (U : tensorHom (𝟙 y) E₁ ≅ RL)
    (lR : RL ≅ tensorHom (𝟙 y) R₁) (hU : U.hom ≫ lR.hom = tensorHom₂ (𝟙 (𝟙 y)) ρ₁.inv)
    {PQ : tensorObj y p ⟶ t} (ab : PQ ≅ PL ≫ P₂) {QR : tensorObj y q ⟶ tensorObj y r}
    (c : QR ≅ P₂ ≫ R₂) {PQR PRL Z : tensorObj y p ⟶ tensorObj y r} (a₂ : PQR ≅ PQ ≫ R₂)
    (b : PQR ≅ PL ≫ QR)
    (hb : b.hom ≫ PL ◁ c.hom = a₂.hom ≫ ab.hom ▷ R₂ ≫ (α_ _ _ _).hom)
    (b' : PRL ≅ PL ≫ RL) (l : PRL ≅ tensorHom (𝟙 y) PR)
    (hl : b'.hom ≫ l₁.hom ▷ RL ≫ tensorHom (𝟙 y) P₁ ◁ lR.hom ≫
      (compTensorLeft y P₁ R₁).hom = l.hom ≫ tensorHom₂ (𝟙 (𝟙 y)) a₁.hom)
    (F : tensorHom (𝟙 y) X₁ ≅ Z) (T : tensorHom (𝟙 y) H₁ ≅ Z)
    (hT : tensorHom₂ (𝟙 (𝟙 y)) T₁.hom ≫ F.hom = T.hom) :
    a₂ ≪≫ whiskerRightIso (whiskerRightIso (tensorIso (Iso.refl _) π₁ ≪≫ l₁.symm) W₂ ≪≫
          whiskerLeftIso PL π₂ ≪≫ ab.symm).symm R₂ ≪≫
        whiskerLeftIso _ ρ₂ ≪≫ (α_ _ _ _ ≪≫ whiskerLeftIso _ S₂ ≪≫
          compTensorLeft y W₁ E₁ ≪≫ tensorIso (Iso.refl _) S₁) ≪≫ T =
      (b ≪≫ whiskerLeftIso PL (c ≪≫ whiskerRightIso π₂.symm R₂ ≪≫ whiskerLeftIso _ ρ₂ ≪≫
          S₂ ≪≫ U) ≪≫ b'.symm) ≪≫ l ≪≫
        tensorIso (Iso.refl _) (a₁ ≪≫ whiskerRightIso π₁.symm R₁ ≪≫ whiskerLeftIso _ ρ₁ ≪≫
          S₁ ≪≫ T₁) ≪≫ F := by
  have n₁ := HomFunctor.compTensorLeft_natural_left y π₁.inv R₁
  have n₂ := HomFunctor.compTensorLeft_natural_right y W₁ ρ₁.hom
  have hl' : b'.inv ≫ l.hom ≫ tensorHom₂ (𝟙 (𝟙 y)) a₁.hom = l₁.hom ▷ RL ≫
      tensorHom (𝟙 y) P₁ ◁ lR.hom ≫ (compTensorLeft y P₁ R₁).hom := by
    rw [← hl, Iso.inv_hom_id_assoc]
  have hU' : lR.hom ≫ tensorHom₂ (𝟙 (𝟙 y)) ρ₁.hom = U.inv := by
    rw [← cancel_epi U.hom, Iso.hom_inv_id, reassoc_of% hU, ← tensorLeft_comp, Iso.inv_hom_id,
      HomFunctor.tensorHom₂_id]
  generalize compTensorLeft y W₁ E₁ = K₁, compTensorLeft y W₁ R₁ = K₂,
    compTensorLeft y P₁ R₁ = K₃ at n₁ n₂ hl' ⊢
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, tensorIso_left_hom,
    tensorLeft_comp, Category.assoc, ← hT, reassoc_of% hl']
  rw [← reassoc_of% n₁, ← reassoc_of% n₂,
    show (tensorIso (Iso.refl (𝟙 y)) π₁).inv = tensorHom₂ (𝟙 (𝟙 y)) π₁.inv from rfl]
  generalize tensorHom₂ (𝟙 (𝟙 y)) π₁.inv = π, tensorHom₂ (𝟙 (𝟙 y)) S₁.hom ≫
    tensorHom₂ (𝟙 (𝟙 y)) T₁.hom ≫ F.hom = Y
  generalize tensorHom₂ (𝟙 (𝟙 y)) ρ₁.hom = ρ at hU' ⊢
  calc
    _ = 𝟙 _ ⊗≫ (a₂.hom ≫ ab.hom ▷ R₂ ≫ (α_ _ _ _).hom) ⊗≫ PL ◁ π₂.inv ▷ R₂ ⊗≫
          ((l₁.hom ≫ π) ▷ (W₂ ≫ R₂) ≫ tensorHom (𝟙 y) W₁ ◁ (W₂ ◁ ρ₂.hom ≫ S₂.hom)) ⊗≫
          (K₁.hom ≫ Y) := by bicategory
    _ = 𝟙 _ ⊗≫ b.hom ⊗≫ PL ◁ (c.hom ≫ π₂.inv ▷ R₂ ≫ W₂ ◁ ρ₂.hom ≫ S₂.hom) ⊗≫
          (l₁.hom ≫ π) ▷ tensorHom (𝟙 y) E₁ ⊗≫ (K₁.hom ≫ Y) := by
      rw [← whisker_exchange, ← hb]; bicategory
    _ = 𝟙 _ ⊗≫ b.hom ⊗≫ PL ◁ (c.hom ≫ π₂.inv ▷ R₂ ≫ W₂ ◁ ρ₂.hom ≫ S₂.hom ≫
            (U.hom ≫ lR.hom ≫ ρ)) ⊗≫
          (l₁.hom ≫ π) ▷ tensorHom (𝟙 y) E₁ ⊗≫ (K₁.hom ≫ Y) := by
      rw [hU', Iso.hom_inv_id]; simp
    _ = 𝟙 _ ⊗≫ b.hom ⊗≫ PL ◁ (c.hom ≫ π₂.inv ▷ R₂ ≫ W₂ ◁ ρ₂.hom ≫ S₂.hom ≫ U.hom) ⊗≫
          PL ◁ lR.hom ⊗≫ (PL ◁ ρ ≫ (l₁.hom ≫ π) ▷ tensorHom (𝟙 y) E₁) ⊗≫ (K₁.hom ≫ Y) := by
      bicategory
    _ = 𝟙 _ ⊗≫ b.hom ⊗≫ PL ◁ (c.hom ≫ π₂.inv ▷ R₂ ≫ W₂ ◁ ρ₂.hom ≫ S₂.hom ≫ U.hom) ⊗≫
          (PL ◁ lR.hom ≫ l₁.hom ▷ tensorHom (𝟙 y) R₁) ⊗≫
          (π ▷ tensorHom (𝟙 y) R₁ ≫ tensorHom (𝟙 y) W₁ ◁ ρ) ⊗≫ (K₁.hom ≫ Y) := by
      rw [whisker_exchange (l₁.hom ≫ π)]; bicategory
    _ = _ := by
      rw [whisker_exchange l₁.hom]; bicategory

/-- With compatible moves at the head, two slides past a removed pair are members. -/
theorem HasHeadMoves.mem_removeSlideTwice (h : HasHeadMoves ε η k₀ φ' φ P) (y x : O) (L : List O) :
    P (removeSlideTwice ε y x L) := by
  let p₁ := (SwapWord.comp (.swap x a (b :: L)) (.lift a (.swap x b L))).path (G := G)
  have h₁ := h.congruence.prependPath (p₁.lift y) (h.slideEv y (x :: L))
  have h₂ := h.congruence.lift y (h.slideEv x L)
  convert h.congruence.trans h₁ h₂ using 1
  rw [removeSlide_eq, removeSlide_eq]
  simp only [removeSlideTwice, evHeadSlideTwice]
  refine (slide_twice_step (obj y)
    ((SwapWord.comp (.swap x a (b :: L)) (.lift a (.swap x b L))).pathIso hom)
    (ρ_ _ ≪≫ ε (x :: L))
    (α_ _ _ _ ≪≫ evHeadSlide e (obj x) (nest obj L))
    ((tensorIso (Iso.refl _) (ε L)).symm ≪≫ (ρ_ _).symm)
    (p₁.evalAppend obj hom (Layers.single (Layer.of (rem (x :: L)))))
    (p₁.evalLift obj hom y)
    ((SwapWord.comp (.swap y a (b :: x :: L)) (.lift a (.swap y b (x :: L)))).pathIso hom)
    (ρ_ _ ≪≫ ε (y :: x :: L))
    (α_ _ _ _ ≪≫ evHeadSlide e (obj y) (nest obj (x :: L)))
    ((tensorIso (Iso.refl _) (ε (x :: L))).symm ≪≫ (ρ_ _).symm)
    ((Layers.single (Layer.of (rem (x :: L)))).evalLift obj hom y) ?_ _
    ((SwapWord.comp (.swap y a (b :: x :: L)) (.lift a (.swap y b (x :: L)))).path.evalAppend obj
        hom
      (Layers.single (Layer.of (rem (y :: x :: L))))) _
    ((p₁.lift y).evalAppend obj hom _) ?_
    ((p₁.lift y).evalAppend obj hom ((Layers.single (Layer.of (rem (x :: L)))).lift y))
    ((p₁.append (Layers.single (Layer.of (rem (x :: L))))).evalLift obj hom y) ?_
    ((Layers.single (Layer.cons x (Layer.of (rem L)))).evalLift obj hom y).symm
    ((tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (ε L))).symm ≪≫ (ρ_ _).symm) ?_).trans ?_
  · rw [evalLift_single]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, tensorIso_left_hom,
      tensorLeft_comp, Iso.inv_hom_id_assoc]
    rfl
  · exact (Category.id_comp _).symm.trans (Layers.evalAppend_assoc (obj := obj) (hom := hom)
      (p₁.lift y) (SwapWord.comp (.swap y a (b :: x :: L)) (.lift a (.swap y b (x :: L)))).path
      (Layers.single (Layer.of (rem (y :: x :: L)))))
  · have k := Layers.evalLift_append (obj := obj) (hom := hom) y p₁
      (Layers.single (Layer.of (rem (x :: L))))
    simp only [Category.assoc] at k
    exact (Category.id_comp _).symm.trans k
  · rw [evalLift_single]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom]
    rw [show (tensorIso (Iso.refl (𝟙 (obj y)))
        (ρ_ ((Layer.cons x (Layer.of (rem L))).eval obj hom (G := G))).symm).inv =
      tensorHom₂ (𝟙 (𝟙 (obj y))) (ρ_ _).hom from rfl]
    erw [← reassoc_of% tensorLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · simp only [Iso.trans_assoc]
    rfl

/-- The interchange of a removal with the new pair, through comparisons of paths. -/
theorem natEv_ins_step {B : Type u} [Bicategory.{w, v} B] {o p q : B} {D₀ : o ⟶ q} {D : q ⟶ p}
    {T : q ⟶ p} {E₀ R₀ : q ⟶ o} {E₂ R₂ : p ⟶ q} {W V P P' : p ⟶ p} {Z : p ⟶ q}
    {F F' : p ⟶ q} (ε₀ : R₀ ≅ E₀) (ε₂ : R₂ ≅ E₂) (S : D ≫ W ≅ T) (m : W ≅ V) (π : W ≅ P)
    (π' : V ≅ P') (a₁ : Z ≅ P ≫ R₂ ≫ 𝟙 q) (Ev : V ≫ E₂ ≅ F) (TT : F' ≅ F)
    (j : T ≅ D ≫ P) (hj : j.hom = S.inv ≫ D ◁ π.hom) (cn : E₀ ≫ D₀ ≅ D ≫ F)
    (N : R₀ ≫ D₀ ≅ D ≫ F') (hN : N.hom = ε₀.hom ▷ D₀ ≫ cn.hom ≫ D ◁ TT.inv)
    (ν : T ≫ E₂ ≅ E₀ ≫ D₀) (hν : ν.hom = S.inv ▷ E₂ ≫ (α_ _ _ _).hom ≫
      D ◁ (m.hom ▷ E₂ ≫ Ev.hom) ≫ cn.inv)
    (i : R₂ ≫ 𝟙 q ≅ R₂ ≫ 𝟙 q) (hi : i.hom = 𝟙 _) (i' : D₀ ≫ 𝟙 q ≅ D₀ ≫ 𝟙 q)
    (hi' : i'.hom = 𝟙 _) :
    D ◁ (a₁.hom ≫ (π.inv ≫ m.hom ≫ π'.hom) ▷ (R₂ ≫ 𝟙 q) ≫ π'.inv ▷ (R₂ ≫ 𝟙 q) ≫
        V ◁ ((ρ_ R₂).hom ≫ ε₂.hom) ≫ Ev.hom ≫ TT.inv ≫ (ρ_ F').inv) =
      ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso D a₁.symm).inv ≫
        (T ◁ (ρ_ R₂).hom ≫ (T ◁ ε₂.hom ≫ ν.hom ≫ ε₀.inv ▷ D₀) ≫ R₀ ◁ (ρ_ D₀).inv) ≫
        ((whiskerRightIso (Iso.refl R₀) _ ≪≫ whiskerLeftIso _ i') ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso N _ ≪≫ α_ _ _ _).hom := by
  have hi₂ : i.inv = 𝟙 _ := by rw [← cancel_epi i.hom, Iso.hom_inv_id, hi, Category.id_comp]
  have hj' : j.inv = D ◁ π.inv ≫ S.hom := by rw [← cancel_epi j.hom, Iso.hom_inv_id, hj]; simp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, hi', hi₂, hj',
    hN, hν]
  symm
  calc
    _ = 𝟙 _ ⊗≫ D ◁ a₁.hom ⊗≫ D ◁ π.inv ▷ R₂ ⊗≫ (S.hom ▷ R₂ ≫ T ◁ ε₂.hom) ⊗≫ S.inv ▷ E₂ ⊗≫
          D ◁ (m.hom ▷ E₂ ≫ Ev.hom) ⊗≫
          (cn.inv ≫ (ε₀.inv ≫ ε₀.hom) ▷ D₀ ≫ cn.hom) ⊗≫ D ◁ TT.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ D ◁ a₁.hom ⊗≫ D ◁ π.inv ▷ R₂ ⊗≫ (D ≫ W) ◁ ε₂.hom ⊗≫ (S.hom ≫ S.inv) ▷ E₂ ⊗≫
          D ◁ (m.hom ▷ E₂ ≫ Ev.hom) ⊗≫ D ◁ TT.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ D ◁ a₁.hom ⊗≫ D ◁ π.inv ▷ R₂ ⊗≫ D ◁ (W ◁ ε₂.hom ≫ m.hom ▷ E₂) ⊗≫
          D ◁ Ev.hom ⊗≫ D ◁ TT.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ D ◁ a₁.hom ⊗≫ D ◁ π.inv ▷ R₂ ⊗≫ D ◁ (m.hom ▷ R₂ ≫ V ◁ ε₂.hom) ⊗≫
          D ◁ Ev.hom ⊗≫ D ◁ TT.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
      bicategory

/-- With compatible moves at the head, the interchange of a removed pair with an insertion of the
next stage is a member. -/
theorem HasHeadMoves.natEv_ins (h : HasHeadMoves ε η k₀ φ' φ P)
    (d' : unit ⟶ tensorObj (obj a) (obj b)) (L : List O) :
    Inserted d' P (removeInterchange (hom := InsertLayer.eval hom d') (rem := stageRem G rem)
      (fun L => ε L) (Layer.of (InsertLayer.ins L))) := by
  obtain ⟨m, hm⟩ := exists_evHeadNat_coevHead e d' L
  have hw := mem_wordMove h.congruence h.involution h.braid h.slide m
  refine (Agrees.once (h.congruence.trans
    (h.congruence.append (Layers.single (Layer.of (rem (a :: b :: L)))) hw)
    (h.mem_removeSlideTwice a b L))).of_eq ?_
  have hi := insertSplitIso_cons_cons_ins (hom := hom) (d := d') (G := G) a b L
  have hn : (coevHeadNat d' (hom (rem L))).hom = (ε L).hom ▷ coevHead d' (nest obj L) ≫
      (coevHeadNat d' (evHead e (nest obj L))).hom ≫ coevHead d' (nest obj (a :: b :: L)) ◁
        (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (ε L))).inv := by
    have k := coevHeadNat_natural d' (ε L).hom
    simp only [BicatSquare.IsNatural] at k
    rw [reassoc_of% k, ← Bicategory.whiskerLeft_comp,
      show (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (ε L))).inv =
        tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom₂ (𝟙 (𝟙 (obj b))) (ε L).inv) from rfl,
      ← tensorLeft_comp, ← tensorLeft_comp, Iso.hom_inv_id, HomFunctor.tensorHom₂_id,
      HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id]
  have key := natEv_ins_step (ε L) (ε (a :: b :: L)) (coevHeadSlideTwice obj d' a b L) (m.eval obj)
    ((slideTwiceBackWord a b a b L).pathIso (G := G) hom)
    ((slideTwiceWord a b a b L).pathIso (G := G) hom)
    ((slideTwiceBackWord a b a b L).path.evalAppend obj hom
      (Layers.single (Layer.of (rem (a :: b :: L))))) (evHeadSlideTwice obj e a b L)
    (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (ε L)))
    (insertSplitIso (G := G) hom d' (.cons a (.cons b (.of (.ins L))))) hi
    (coevHeadNat d' (evHead e (nest obj L))) (coevHeadNat d' (hom (rem L))) hn
    (evHeadNat e (coevHead d' (nest obj L))) (by
      rw [hm]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom])
    (extractIso hom d' (Layers.single (Layer.of (stageRem G rem (a :: b :: L))))) (by
      simp [extractIso, Extracted.consIso, insertSplitIso])
    (extractIso hom d' (Layers.single (Layer.of (InsertLayer.ins (a := a) (b := b) L)))) (by
      simp [extractIso, Extracted.consIso, insertSplitIso, Layers.evalAppend])
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [removeSlideTwice, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  · simp only [removeInterchange, removeNat, BicatSquare.changeEnds, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom]
    rfl

end CobordismLow

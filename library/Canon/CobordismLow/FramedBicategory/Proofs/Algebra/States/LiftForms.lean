import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Concat
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.LiftStep

/-!
# Forms of paths with a letter in front

The form of a path with a letter put in front agrees with the form of the path with the letter put
in front, once exchanges slide past layers by members of the congruence. So agreement of forms is
preserved by letters in front, and it is a congruence.

## Main definitions

* `CobordismLow.Extracted.lift`: a form with a letter in front.

## Main results

* `CobordismLow.agrees_extract_lift`, `CobordismLow.Inserted.lift`.
* `CobordismLow.isLayerCongruence_inserted`: agreement of forms is a congruence.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {G : List O → List O → Type o}

/-- A form with a letter put in front. -/
@[reducible]
def Extracted.lift (x : O) {L L' : List O} :
    Extracted a b G L L' → Extracted a b G (x :: L) (x :: L')
  | .none q => .none (q.lift x)
  | .once q => .once ((shiftPath a b G x L).append (q.lift x))
  | .many p => .many (p.lift x)

variable {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {d : unit ⟶ tensorObj (obj a) (obj b)}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}
  {L L' L'' : List O}

variable (hom d) in
/-- A path with a letter in front names its form with the letter in front. -/
def Extracted.liftFormIso (x : O) (p : Layers (InsertLayer a b G) L L') :
    ∀ E : Extracted a b G L L', (p.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d) →
      ((p.lift x).eval obj (InsertLayer.eval hom d) ≅ (E.lift x).eval hom d)
  | .none q, i => p.evalLift obj _ x ≪≫ tensorIso (Iso.refl _) i ≪≫ (q.evalLift obj hom x).symm
  | .once q, i => p.evalLift obj _ x ≪≫ tensorIso (Iso.refl _) i ≪≫
      InsertSplit.consIso hom d x (.ins q)
  | .many p', i => p.evalLift obj _ x ≪≫ tensorIso (Iso.refl _) i ≪≫ (p'.evalLift obj _ x).symm

/-- A cell behind an inserted pair with a factor in front, conjugated through the exchanges. -/
theorem lift_pair_conj (x : M) {p q r s t : M} {P : p ⟶ q} {μ μ' : q ⟶ r} {u u' : p ⟶ r}
    {U U' : tensorObj x p ⟶ tensorObj x r} {P' : tensorObj x p ⟶ s} {f₁ : s ⟶ t}
    {f₂ : t ⟶ tensorObj x q} {ℓ ℓ' : tensorObj x q ⟶ tensorObj x r}
    (A : U ≅ tensorHom (𝟙 x) u) (A' : U' ≅ tensorHom (𝟙 x) u')
    (S : tensorHom (𝟙 x) P ≅ P' ≫ f₁ ≫ f₂) (E : ℓ ≅ tensorHom (𝟙 x) μ)
    (E' : ℓ' ≅ tensorHom (𝟙 x) μ') (i : u ≅ P ≫ μ) (i' : u' ≅ P ≫ μ') (m : μ ≅ μ') :
    (A ≪≫ tensorIso (Iso.refl _) i ≪≫ (compTensorLeft x P μ).symm ≪≫ whiskerRightIso S _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso P' (α_ _ _ _ ≪≫
            whiskerLeftIso f₁ (whiskerLeftIso f₂ E.symm))).symm ≪≫
        (A ≪≫ tensorIso (Iso.refl _) (i ≪≫ whiskerLeftIso P m ≪≫ i'.symm) ≪≫ A'.symm) ≪≫
        (A' ≪≫ tensorIso (Iso.refl _) i' ≪≫ (compTensorLeft x P μ').symm ≪≫
          whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P' (α_ _ _ _ ≪≫
            whiskerLeftIso f₁ (whiskerLeftIso f₂ E'.symm))) =
      whiskerLeftIso P'
        ((whiskerLeftIso f₁ (whiskerLeftIso f₂ (λ_ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm) ≪≫
          whiskerLeftIso (f₁ ≫ f₂ ≫ 𝟙 _) (E ≪≫ tensorIso (Iso.refl _) m ≪≫ E'.symm) ≪≫
          (whiskerLeftIso f₁ (whiskerLeftIso f₂ (λ_ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm).symm) := by
  ext
  have h := HomFunctor.compTensorLeft_natural_right x P m.hom
  have hT : tensorHom₂ (𝟙 (𝟙 x)) i.inv ≫ tensorHom₂ (𝟙 (𝟙 x)) (i.hom ≫ P ◁ m.hom ≫ i'.inv) ≫
      tensorHom₂ (𝟙 (𝟙 x)) i'.hom = tensorHom₂ (𝟙 (𝟙 x)) (P ◁ m.hom) := by
    rw [← tensorLeft_comp, ← tensorLeft_comp]; simp
  generalize compTensorLeft x P μ = K, compTensorLeft x P μ' = K' at h ⊢
  simp
  erw [reassoc_of% hT, ← reassoc_of% h]
  simp only [Iso.hom_inv_id_assoc, whisker_exchange_assoc]
  simp

variable (hC : IsLayerCongruence (obj := obj) (hom := hom) C)
  (hS : ∀ (x y : O) {L L' : List O} (f : Layer G L L'), C ((Move.slide x y f).eval obj hom))

/-- A factor in front of a first layer, regrouped. -/
theorem lift_layer_eq (x : M) {u v w : M} {f g : u ⟶ v} {p q : v ⟶ w}
    {P Q : tensorObj x v ⟶ tensorObj x w} (E : P ≅ tensorHom (𝟙 x) p) (E' : Q ≅ tensorHom (𝟙 x) q)
    (j : f ≅ g) (i : p ≅ q) :
    (whiskerLeftIso (tensorHom (𝟙 x) f) E ≪≫ compTensorLeft x f p) ≪≫
        tensorIso (Iso.refl _) (whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫
        (whiskerLeftIso (tensorHom (𝟙 x) g) E' ≪≫ compTensorLeft x g q).symm =
      whiskerRightIso (tensorIso (Iso.refl _) j) _ ≪≫
        whiskerLeftIso _ (E ≪≫ tensorIso (Iso.refl _) i ≪≫ E'.symm) := by
  ext
  have h₁ := HomFunctor.compTensorLeft_natural_left x j.hom p
  have h₂ := HomFunctor.compTensorLeft_natural_right x g i.hom
  generalize compTensorLeft x f p = K, compTensorLeft x g p = K', compTensorLeft x g q = K''
    at h₁ h₂ ⊢
  change (tensorHom (𝟙 x) f ◁ E.hom ≫ K.hom) ≫ tensorHom₂ (𝟙 (𝟙 x)) (j.hom ▷ p ≫ g ◁ i.hom) ≫
      K''.inv ≫ tensorHom (𝟙 x) g ◁ E'.inv = tensorHom₂ (𝟙 (𝟙 x)) j.hom ▷ P ≫
        tensorHom (𝟙 x) g ◁ (E.hom ≫ tensorHom₂ (𝟙 (𝟙 x)) i.hom ≫ E'.inv)
  rw [tensorLeft_comp, Category.assoc, Category.assoc, ← reassoc_of% h₁, ← reassoc_of% h₂,
    Iso.hom_inv_id_assoc, whisker_exchange_assoc]
  simp

/-- A layer passes a shifted pair as it passes the pair and then each of the two exchanges. -/
theorem shift_square_step {B : Type u} [Bicategory.{w, v} B] {l l' lt ls m m' mt ms n : B}
    {F G : l ⟶ m} {p : m ⟶ n} {U : l ⟶ ls} {U₁ : m ⟶ ms} {C : l ⟶ l'} {t : l' ⟶ lt}
    {s : lt ⟶ ls} {C₁ : m ⟶ m'} {t₁ : m' ⟶ mt} {s₁ : mt ⟶ ms} {H : l' ⟶ m'} {K : lt ⟶ mt}
    {k : ls ⟶ ms} {q q' : ms ⟶ n} (C₀ : BicatSquare C C₁ G H) (N₂ : BicatSquare t t₁ H K)
    (N₁ : BicatSquare s s₁ K k) (T : BicatSquare U U₁ G k) (S : U ≅ C ≫ t ≫ s)
    (S₁ : U₁ ≅ C₁ ≫ t₁ ≫ s₁)
    (h : BicatSquare.IsCompatible T (BicatSquare.paste C₀ (BicatSquare.paste N₂ N₁)) S S₁)
    (j : F ⟶ G) (i : p ⟶ U₁ ≫ q) (e : q ⟶ q') :
    j ▷ p ≫ G ◁ i ≫ (α_ _ _ _).inv ≫ T.hom ▷ q ≫ (α_ _ _ _).hom ≫ S.hom ▷ _ ≫ (α_ _ _ _).hom ≫
        C ◁ ((α_ _ _ _).hom ≫ t ◁ s ◁ k ◁ e) =
      (j ▷ p ≫ G ◁ (i ≫ S₁.hom ▷ q ≫ (α_ _ _ _).hom ≫
          C₁ ◁ ((α_ _ _ _).hom ≫ t₁ ◁ s₁ ◁ e))) ≫
        (α_ _ _ _).inv ≫ C₀.hom ▷ _ ≫ (α_ _ _ _).hom ≫
          C ◁ ((α_ _ _ _).inv ≫ N₂.hom ▷ _ ≫ (α_ _ _ _).hom ≫
            t ◁ ((α_ _ _ _).inv ≫ N₁.hom ▷ q' ≫ (α_ _ _ _).hom)) := by
  simp only [BicatSquare.IsCompatible] at h
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso] at h
  calc
    _ = j ▷ p ≫ G ◁ i ⊗≫ (T.hom ≫ S.hom ▷ k) ▷ q ⊗≫ (C ≫ t ≫ s ≫ k) ◁ e ⊗≫ 𝟙 _ := by bicategory
    _ = j ▷ p ≫ G ◁ i ⊗≫ G ◁ S₁.hom ▷ q ⊗≫ C₀.hom ▷ (t₁ ≫ s₁ ≫ q) ⊗≫
          C ◁ N₂.hom ▷ (s₁ ≫ q) ⊗≫
            ((C ≫ t) ◁ N₁.hom ▷ q ≫ (C ≫ t) ◁ (s ≫ k) ◁ e) ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = j ▷ p ≫ G ◁ i ⊗≫ G ◁ S₁.hom ▷ q ⊗≫ C₀.hom ▷ (t₁ ≫ s₁ ≫ q) ⊗≫
          C ◁ (N₂.hom ▷ (s₁ ≫ q) ≫ (t ≫ K) ◁ (s₁ ◁ e)) ⊗≫
            (C ≫ t) ◁ N₁.hom ▷ q' ⊗≫ 𝟙 _ := by
      rw [← Bicategory.whiskerLeft_comp, ← whisker_exchange]; bicategory
    _ = j ▷ p ≫ G ◁ i ⊗≫ G ◁ S₁.hom ▷ q ⊗≫
          (C₀.hom ▷ (t₁ ≫ s₁ ≫ q) ≫ (C ≫ H) ◁ (t₁ ◁ s₁ ◁ e)) ⊗≫
          C ◁ N₂.hom ▷ (s₁ ≫ q') ⊗≫ (C ≫ t) ◁ N₁.hom ▷ q' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange N₂.hom]; bicategory
    _ = _ := by rw [← whisker_exchange C₀.hom]; bicategory

/-- A factor in front of a layer that passes a pair, followed by the shift of the pair. -/
theorem lift_pair_step (x : M) {L L₁ L₂ L' L₁' : M} {lt ls : M} {f g : L ⟶ L₁} {p : L₁ ⟶ L₂}
    {P : L ⟶ L'} {P' : L₁ ⟶ L₁'} {g' : L' ⟶ L₁'} {q : L₁' ⟶ L₂} (j : f ≅ g) (i : p ≅ P' ≫ q)
    (N : g ≫ P' ≅ P ≫ g') {C : tensorObj x L ⟶ lt} {t : lt ⟶ ls} {s : ls ⟶ tensorObj x L'}
    (S : tensorHom (𝟙 x) P ≅ C ≫ t ≫ s) {pl : tensorObj x L₁ ⟶ tensorObj x L₂}
    (A : pl ≅ tensorHom (𝟙 x) p) {ql : tensorObj x L₁' ⟶ tensorObj x L₂}
    (E : ql ≅ tensorHom (𝟙 x) q) :
    tensorHom₂ (𝟙 (𝟙 x)) j.hom ▷ pl ≫
        tensorHom (𝟙 x) g ◁ (A.hom ≫ tensorHom₂ (𝟙 (𝟙 x)) i.hom ≫ (compTensorLeft x P' q).inv) ≫
        (α_ _ _ _).inv ≫ (BicatSquare.tensor (BicatSquare.id (𝟙 x)) N).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        S.hom ▷ _ ≫ (α_ _ _ _).hom ≫
          C ◁ ((α_ _ _ _).hom ≫ t ◁ s ◁ tensorHom (𝟙 x) g' ◁ E.inv) =
      ((whiskerLeftIso _ A ≪≫ compTensorLeft x f p) ≪≫
        tensorIso (Iso.refl _) ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso N _ ≪≫ α_ _ _ _) ≪≫ (compTensorLeft x P (g' ≫ q)).symm ≪≫
        whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C (α_ _ _ _ ≪≫ whiskerLeftIso t
          (whiskerLeftIso s (whiskerLeftIso _ E ≪≫ compTensorLeft x g' q).symm))).hom := by
  have h := lift_square_step x j i N
  rw [← tensor_id_square] at h
  generalize compTensorLeft x P' q = K₁, compTensorLeft x f p = K₂,
    compTensorLeft x P (g' ≫ q) = K₃, compTensorLeft x g' q = K₄,
    BicatSquare.tensor (BicatSquare.id (𝟙 x)) N = T at h ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc C (α_ t s (tensorHom (𝟙 x) (g' ≫ q))).hom,
    ← associator_naturality_right t s K₄.inv, Bicategory.whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc C (t ≫ s) K₄.inv, ← whisker_exchange_assoc S.hom K₄.inv]
  erw [reassoc_of% h]
  rw [whisker_exchange_assoc]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]

/-- The cell of a tensored isomorphism. -/
theorem tensorIso_left_hom (x : M) {u v : M} {f g : u ⟶ v} (j : f ≅ g) :
    (tensorIso (Iso.refl (𝟙 x)) j).hom = tensorHom₂ (𝟙 (𝟙 x)) j.hom := rfl

/-- A factor in front of a layer with a pair and a path, followed by the shift of the pair. -/
theorem lift_ins_step (x : M) {L L' L₁ L₂ lt ls : M} {f : L ⟶ L₁} {p : L₁ ⟶ L₂} {P : L ⟶ L'}
    {r : L' ⟶ L₁} {q : L₁ ⟶ L₂} {rq : L' ⟶ L₂} (j : f ≅ P ≫ r) (i : p ≅ q) (Q : rq ≅ r ≫ q)
    {C : tensorObj x L ⟶ lt} {t : lt ⟶ ls} {s : ls ⟶ tensorObj x L'}
    (S : tensorHom (𝟙 x) P ≅ C ≫ t ≫ s) {pl : tensorObj x L₁ ⟶ tensorObj x L₂}
    (A : pl ≅ tensorHom (𝟙 x) p) {rl : tensorObj x L' ⟶ tensorObj x L₁}
    (R : rl ≅ tensorHom (𝟙 x) r) {ql : tensorObj x L₁ ⟶ tensorObj x L₂}
    (E : ql ≅ tensorHom (𝟙 x) q) {rql rql' : tensorObj x L' ⟶ tensorObj x L₂}
    (E' : rql' ≅ tensorHom (𝟙 x) rq) (Q' : rql ≅ rl ≫ ql) :
    (((whiskerRightIso (tensorIso (Iso.refl _) j ≪≫ (compTensorLeft x P r).symm ≪≫
              whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C (α_ _ _ _ ≪≫
                whiskerLeftIso t (whiskerLeftIso s R.symm))) pl ≪≫
            whiskerLeftIso _ (A ≪≫ tensorIso (Iso.refl _) i ≪≫ E.symm)) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso C (whiskerLeftIso t (whiskerLeftIso s Q' ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm).symm) ≪≫
        whiskerLeftIso C (whiskerLeftIso t (whiskerLeftIso s (Q' ≪≫
          (whiskerRightIso R _ ≪≫ whiskerLeftIso _ E) ≪≫ compTensorLeft x r q ≪≫
            tensorIso (Iso.refl _) Q.symm ≪≫ E'.symm)))).hom =
      ((whiskerLeftIso _ A ≪≫ compTensorLeft x f p) ≪≫
        tensorIso (Iso.refl _) ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P Q.symm) ≪≫ (compTensorLeft x P rq).symm ≪≫
        whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso C (α_ _ _ _ ≪≫
          whiskerLeftIso t (whiskerLeftIso s E'.symm))).hom := by
  have h₁ := HomFunctor.compTensorLeft_natural_left x j.hom p
  have h₂ := HomFunctor.compTensorLeft_natural_right x (P ≫ r) i.hom
  have h₃ := compTensorLeft_assoc x P r q
  have h₄ := HomFunctor.compTensorLeft_natural_right x P Q.inv
  generalize compTensorLeft x P r = K₁, compTensorLeft x f p = K₂,
    compTensorLeft x (P ≫ r) p = K₃, compTensorLeft x (P ≫ r) q = K₄,
    compTensorLeft x r q = K₅, compTensorLeft x P (r ≫ q) = K₆,
    compTensorLeft x P rq = K₇ at h₁ h₂ h₃ h₄ ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, tensorIso_left_hom, Category.assoc]
  have h₃' : K₄.hom ≫ tensorHom₂ (𝟙 (𝟙 x)) (α_ P r q).hom = K₁.inv ▷ _ ≫ (α_ _ _ _).hom ≫
      tensorHom (𝟙 x) P ◁ K₅.hom ≫ K₆.hom := by
    rw [← cancel_epi (K₁.hom ▷ tensorHom (𝟙 x) q), hom_inv_whiskerRight_assoc, h₃]
  have hT : tensorHom₂ (𝟙 (𝟙 x)) (j.hom ▷ p ≫ (P ≫ r) ◁ i.hom ≫ (α_ P r q).hom ≫ P ◁ Q.inv) =
      tensorHom₂ (𝟙 (𝟙 x)) (j.hom ▷ p) ≫ tensorHom₂ (𝟙 (𝟙 x)) ((P ≫ r) ◁ i.hom) ≫
        tensorHom₂ (𝟙 (𝟙 x)) (α_ P r q).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) (P ◁ Q.inv) := by
    rw [← tensorLeft_comp, ← tensorLeft_comp, ← tensorLeft_comp]
  erw [hT]
  simp only [Category.assoc]
  erw [← reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h₃', ← reassoc_of% h₄,
    Iso.hom_inv_id_assoc, whisker_exchange_assoc]
  generalize tensorHom₂ (𝟙 (𝟙 x)) j.hom = J, tensorHom₂ (𝟙 (𝟙 x)) i.hom = I,
    tensorHom₂ (𝟙 (𝟙 x)) Q.inv = W
  calc
    _ = J ▷ pl ⊗≫ K₁.inv ▷ pl ⊗≫ S.hom ▷ (tensorHom (𝟙 x) r ≫ pl) ⊗≫
          C ◁ t ◁ s ◁ (R.inv ▷ pl ≫ rl ◁ (A.hom ≫ I ≫ E.inv)) ⊗≫
          C ◁ t ◁ s ◁ ((Q'.inv ≫ Q'.hom) ≫ R.hom ▷ ql ≫ tensorHom (𝟙 x) r ◁ E.hom ≫ K₅.hom ≫
            W ≫ E'.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = J ▷ pl ⊗≫ K₁.inv ▷ pl ⊗≫ S.hom ▷ (tensorHom (𝟙 x) r ≫ pl) ⊗≫
          C ◁ t ◁ s ◁ (tensorHom (𝟙 x) r ◁ (A.hom ≫ I ≫ E.inv) ≫ (R.inv ≫ R.hom) ▷ ql ≫
            tensorHom (𝟙 x) r ◁ E.hom ≫ K₅.hom ≫ W ≫ E'.inv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange R.inv, Iso.inv_hom_id Q', Category.id_comp]; bicategory
    _ = J ▷ pl ⊗≫ K₁.inv ▷ pl ⊗≫
          (S.hom ▷ (tensorHom (𝟙 x) r ≫ pl) ≫
            (C ≫ t ≫ s) ◁ (tensorHom (𝟙 x) r ◁ ((A.hom ≫ I) ≫ E.inv ≫ E.hom) ≫ K₅.hom ≫ W)) ⊗≫
          C ◁ t ◁ s ◁ E'.inv ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id R, id_whiskerRight, Category.id_comp]; bicategory
    _ = J ▷ pl ⊗≫ (K₁.inv ▷ pl ≫ _ ◁ (A.hom ≫ I)) ⊗≫ tensorHom (𝟙 x) P ◁ (K₅.hom ≫ W) ⊗≫
          S.hom ▷ tensorHom (𝟙 x) rq ⊗≫ C ◁ t ◁ s ◁ E'.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange S.hom, Iso.inv_hom_id E, Category.comp_id]; bicategory
    _ = _ := by rw [← whisker_exchange K₁.inv]; bicategory

variable (hom) in
/-- An exchange slid past a layer, in front of a letter, is the square of that exchange. -/
theorem evalLift_slide (a b x : O) {L L₁ : List O} (g : Layer G L L₁) :
    (Layers.evalLift obj hom a
          (.cons (.cons b (.cons x g)) (.single (.swap b x L₁))) ≪≫
          tensorIso (Iso.refl _) (Move.eval obj hom (Move.slide b x g)).symm ≪≫
          (Layers.evalLift obj hom a
            (.cons (.swap b x L) (.single (.cons x (.cons b g))))).symm) =
        whiskerLeftIso _ (ρ_ _) ≪≫ BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
          (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) (g.eval obj hom)) ≪≫
          whiskerLeftIso _ (ρ_ _).symm := by
  have h := Layers.liftIso_square (hom := hom) a (f := .cons b (.cons x g))
    (g := .swap b x L₁) (h := .swap b x L) (k := .cons x (.cons b g))
    (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) (g.eval obj hom))
  simp only [Move.eval, Layers.liftIso, Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso, Iso.trans_assoc] at h ⊢
  exact h

/-- Equal paths behind a pair and its two exchanges have the evident identification of forms. -/
theorem eqToHom_once_swaps (x : O) {L L₂ : List O} {r r' : Layers G (x :: a :: b :: L) (x :: L₂)}
    (h : r = r') :
    eqToHom (congrArg (Extracted.eval hom d)
        (congrArg (fun r => Extracted.once (.cons (.cons a (.swap b x L))
          (.cons (.swap a x (b :: L)) r))) h)) =
      coevHead d (nest obj (x :: L)) ◁ tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj x) _) ◁
        swapHead (obj a) (obj x) (tensorObj (obj b) _) ◁
          eqToHom (congrArg (Layers.eval obj hom) h) := by
  subst h
  simp

/-- The identification of a lifted append with the append of the lifts, through their values. -/
theorem eqToHom_lift_append (x : O) {L L₁ L₂ : List O} (post : Layers G L L₁)
    (q : Layers G L₁ L₂) :
    eqToHom (congrArg (Layers.eval obj hom) (Layers.lift_append x post q).symm) =
        (Layers.evalAppend obj hom (post.lift x) (q.lift x) ≪≫
          (whiskerRightIso (post.evalLift obj hom x) _ ≪≫
            whiskerLeftIso _ (q.evalLift obj hom x)) ≪≫ compTensorLeft (obj x) _ _ ≪≫
          tensorIso (Iso.refl _) (Layers.evalAppend obj hom post q).symm ≪≫
          (Layers.evalLift obj hom x (post.append q)).symm).hom := by
  have h := Layers.evalLift_append (obj := obj) (hom := hom) x post q
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorIso_left_hom, Category.assoc] at h ⊢
  have hQ : tensorHom₂ (𝟙 (𝟙 (obj x))) (Layers.evalAppend obj hom post q).hom ≫
      tensorHom₂ (𝟙 (𝟙 (obj x))) (Layers.evalAppend obj hom post q).inv = 𝟙 _ := by
    rw [← tensorLeft_comp, Iso.hom_inv_id, HomFunctor.tensorHom₂_id]
  rw [← cancel_epi (eqToHom (congrArg (Layers.eval obj hom)
    (Layers.lift_append x post q))), eqToHom_trans, eqToHom_refl]
  erw [reassoc_of% h, reassoc_of% hQ, Iso.hom_inv_id]

include hC hS in
/-- A layer in front of a form with a letter in front agrees with the layer in front of the form,
with the letter in front of both. -/
theorem agrees_cons_lift (x : O) {L L₁ L₂ : List O} (f : Layer (InsertLayer a b G) L L₁)
    (p : Layers (InsertLayer a b G) L₁ L₂) (s : InsertSplit a b G L L₁)
    (j : f.eval obj (InsertLayer.eval hom d) ≅ s.eval hom d) (E : Extracted a b G L₁ L₂)
    (i : p.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d) :
    Agrees d C (Extracted.cons (.cons (.cons x f) (p.lift x)) (s.cons x) (E.lift x))
      ((Extracted.cons (.cons f p) s E).lift x)
      ((Extracted.consIso hom d (.cons x f) (p.lift x) (s.cons x)
          (tensorIso (Iso.refl _) j ≪≫ s.consIso hom d x) _
          (Extracted.liftFormIso hom d x p E i)).symm ≪≫
        Extracted.liftFormIso hom d x (.cons f p) _
          (Extracted.consIso hom d f p s j E i)) := by
  cases s with
  | base g =>
    cases E with
    | none q =>
      refine (Agrees.refl hC _).of_eq ?_
      simp only [Extracted.consIso, Extracted.liftFormIso, InsertSplit.consIso, Iso.trans_refl,
        Layers.evalLift]
      rw [lift_layer_eq, Iso.symm_self_id, Iso.refl_hom]
    | once q =>
      refine (Agrees.once (hC.trans
        (hC.append (.cons (.swap a x (b :: L₁)) (q.lift x)) (hC.lift a (hC.symm (hS b x g))))
        (hC.prepend (.cons a (.swap b x L))
          (hC.append (q.lift x) (hC.symm (hS a x (.cons b g))))))).of_eq ?_
      have hshift := shift_square_step
        (F := tensorHom (𝟙 (obj x)) (f.eval obj (InsertLayer.eval hom d)))
        (coevHeadNat d (tensorHom (𝟙 (obj x)) (g.eval obj hom)))
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a)))
          (swapHeadNat (𝟙 (obj b)) (𝟙 (obj x)) (g.eval obj hom)))
        (swapHeadNat (𝟙 (obj a)) (𝟙 (obj x)) (tensorHom (𝟙 (obj b)) (g.eval obj hom)))
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (coevHeadNat d (g.eval obj hom)))
        (coevHeadShift d (obj x) (nest obj L)) (coevHeadShift d (obj x) (nest obj L₁))
        (coevHeadShift_natural d (𝟙 (obj x)) (g.eval obj hom))
        (tensorHom₂ (𝟙 (𝟙 (obj x))) j.hom)
        ((p.evalLift obj (InsertLayer.eval hom d) x).hom ≫ tensorHom₂ (𝟙 (𝟙 (obj x))) i.hom ≫
          (compTensorLeft (obj x) _ _).inv)
        (q.evalLift obj hom x).inv
      have hs := evalLift_slide hom a b x g
      rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp, hs]
      refine (Eq.trans ?_ hshift.symm).trans ?_
      · clear hshift hs
        simp only [Extracted.consIso, Extracted.liftFormIso, InsertSplit.consIso, Move.eval,
          Layers.evalAppend, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
          Iso.refl_hom, Category.comp_id]
        dsimp only [Layers.eval, Layer.eval]
        bicategory
      · exact lift_pair_step (obj x) j i (coevHeadNat d (g.eval obj hom)) _ _ _
    | many => exact .many _
  | ins post =>
    cases E with
    | none q =>
      refine (Agrees.eqToIso hC (congrArg (fun r => Extracted.once (.cons (.cons a (.swap b x L))
        (.cons (.swap a x (b :: L)) r))) (Layers.lift_append x post q).symm)).of_eq ?_
      rw [CategoryTheory.eqToIso.hom, eqToHom_once_swaps x (Layers.lift_append x post q).symm,
        Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp, eqToHom_lift_append x post q]
      exact lift_ins_step (obj x) j i (Layers.evalAppend obj hom post q)
        (coevHeadShift d (obj x) (nest obj L)) _ _ _ _
        (Layers.evalAppend obj hom (post.lift x) (q.lift x))
    | once => exact .many _
    | many => exact .many _

include hC hS in
/-- The form of a path with a letter in front agrees with that form with the letter in front. -/
theorem agrees_extract_lift (x : O) : ∀ {L L' : List O} (p : Layers (InsertLayer a b G) L L'),
    Agrees d C (extract (p.lift x)) ((extract p).lift x)
      ((extractIso hom d (p.lift x)).symm ≪≫
        Extracted.liftFormIso hom d x p (extract p) (extractIso hom d p)) := by
  intro L L' p
  induction p with
  | nil L =>
    refine (Agrees.refl hC (Extracted.none (.nil (x :: L)))).of_eq ?_
    simp [Extracted.liftFormIso, extractIso, Layers.evalLift]
    erw [tensor.map₂_id]
    simp
  | @cons L L₁ L₂ f p ih =>
    refine Agrees.of_eq (Agrees.trans hC (Agrees.cons hC (.cons x f) (insertSplit (.cons x f))
      (insertSplitIso hom d (.cons x f)) (extractIso hom d (p.lift x))
      (Extracted.liftFormIso hom d x p (extract p) (extractIso hom d p))
      (κ := Iso.refl _) (ih.of_eq (by simp)))
      (θ' := (Extracted.consIso hom d (.cons x f) (p.lift x) (insertSplit (.cons x f))
          (insertSplitIso hom d (.cons x f)) _
          (Extracted.liftFormIso hom d x p (extract p) (extractIso hom d p))).symm ≪≫
        Extracted.liftFormIso hom d x (.cons f p) (extract (.cons f p))
          (extractIso hom d (.cons f p))) ?_) (by simp [extractIso])
    exact agrees_cons_lift hC hS x f p (insertSplit f) (insertSplitIso hom d f) (extract p)
      (extractIso hom d p)

include hC in
/-- A letter in front preserves agreement of forms. -/
theorem Agrees.lift (x : O) {p p' : Layers (InsertLayer a b G) L L'}
    {E E' : Extracted a b G L L'} (i : p.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d)
    (i' : p'.eval obj (InsertLayer.eval hom d) ≅ E'.eval hom d)
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ p'.eval obj (InsertLayer.eval hom d)}
    (h : Agrees d C E E' (i.symm ≪≫ κ ≪≫ i')) :
    Agrees d C (E.lift x) (E'.lift x)
      ((Extracted.liftFormIso hom d x p E i).symm ≪≫
        (p.evalLift obj _ x ≪≫ tensorIso (Iso.refl _) κ ≪≫ (p'.evalLift obj _ x).symm) ≪≫
        Extracted.liftFormIso hom d x p' E' i') := by
  obtain ⟨θ, rfl⟩ : ∃ θ, κ = i ≪≫ θ ≪≫ i'.symm :=
    ⟨i.symm ≪≫ κ ≪≫ i', by ext; simp⟩
  replace h : Agrees d C E E' θ := h.of_eq (by simp)
  cases h with
  | none hm =>
    refine (Agrees.none (hC.lift x hm)).of_eq ?_
    simp [Extracted.liftFormIso]
    erw [← reassoc_of% (tensorLeft_comp (obj x)), ← reassoc_of% (tensorLeft_comp (obj x))]
    simp
  | @once q q' m hm =>
    refine (Agrees.once (hC.prependPath (shiftPath a b G x L) (hC.lift x hm))).of_eq ?_
    exact (congrArg Iso.hom (lift_pair_conj _ _ _ _ _ _ i i' m)).symm
  | many => exact .many _

namespace Inserted

include hC hS in
/-- A letter in front. -/
theorem lift (x : O) {p q : Layers (InsertLayer a b G) L L'}
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj (InsertLayer.eval hom d)}
    (h : Inserted d C κ) : Inserted d C (p := p.lift x) (q := q.lift x)
      (p.evalLift obj _ x ≪≫ tensorIso (Iso.refl _) κ ≪≫ (q.evalLift obj _ x).symm) :=
  (((agrees_extract_lift hC hS x p).trans hC (Agrees.lift hC x (extractIso hom d p)
    (extractIso hom d q) h)).trans hC ((agrees_extract_lift hC hS x q).symm hC)).of_eq (by simp)

end Inserted

include hC hS in
/-- Agreement of forms is a congruence. -/
theorem isLayerCongruence_inserted :
    IsLayerCongruence (obj := obj) (hom := InsertLayer.eval hom d)
      (fun {_ _ _ _} κ => Inserted (a := a) (b := b) d C κ) where
  refl p := Inserted.refl hC p
  symm h := Inserted.symm hC h
  trans h h' := Inserted.trans hC h h'
  prepend f _ _ _ h := Inserted.prepend hC f h
  append r h := Inserted.append hC h r
  lift x _ _ _ _ _ h := Inserted.lift hC hS x h

end CobordismLow

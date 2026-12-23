import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.TwoCell
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Word
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Generation of framed 2-cells over Frobenius words

Let `F` send framed endomorphisms of an object to oriented endomorphisms of the unit, composites
to composites, and each circle of a family to one object `A`. If a property of framed 2-cells is
kept by vertical composition, passes from the pieces of a horizontal splitting to the whole, and
holds of all cells over the generating operations of `A`, then it holds of all cells over words of
these operations, and so of all cells out of the identity when the states of `A` are words.

## Main definitions

* `CobordismLow.composeList`: the composite of the circles of a list.
* `CobordismLow.IsGeneratedOver`: every cell over a morphism of powers has the property.

## Main results

* `CobordismLow.GenerationData.isGeneratedOver_eval`, `CobordismLow.GenerationData.generates`.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SymmetricMonoidalBicategory SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow

variable {X : FramedPoints} {ι : Type*}

/-- The composite of the members of a family of endomorphisms listed by `l`. -/
def composeList (c : ι → FramedBordism X X) : List ι → FramedBordism X X
  | [] => .id X
  | x :: l => (c x).comp (composeList c l)

/-- The oriented endomorphisms of the unit. -/
private abbrev End₁ := ((unit : BordismPoints ℤˣ) ⟶ unit)

/-- A conjugate of a morphism by identifications, tensored with an identification, is a conjugate
of a whiskering on the right. -/
theorem eqToHom_conj_tensorHom {C : Type*} [Category C] [MonoidalCategory C] {P P' Q Q' R R' : C}
    (hP : P = Q) (f : Q ⟶ Q') (hQ : Q' = P') (hR : R = R') :
    ((eqToHom hP ≫ f ≫ eqToHom hQ) ⊗ₘ eqToHom hR) =
      eqToHom (by rw [hP, hR]) ≫ f ▷ R' ≫ eqToHom (by rw [hQ]) := by
  subst hP hQ hR
  simp

/-- An identification tensored with a conjugate of a morphism is a conjugate of a whiskering on
the left. -/
theorem tensorHom_eqToHom_conj {C : Type*} [Category C] [MonoidalCategory C] {P P' Q Q' R R' : C}
    (hR : R = R') (hP : P = Q) (f : Q ⟶ Q') (hQ : Q' = P') :
    (eqToHom hR ⊗ₘ (eqToHom hP ≫ f ≫ eqToHom hQ)) =
      eqToHom (by rw [hP]) ≫ R ◁ f ≫ eqToHom (by rw [hQ, hR]) := by
  subst hP hQ hR
  simp

/-- Equalities around a conjugate by equalities merge with those of the conjugate. -/
theorem eqToHom_conj_regroup {C : Type*} [Category C] {P Q R R' S T : C} (h : P = Q) (g : Q ⟶ S)
    (l : S = T) {f : R ⟶ R'} (k : Q = R) (m : R' = S) (hg : g = eqToHom k ≫ f ≫ eqToHom m) :
    eqToHom h ≫ g ≫ eqToHom l = eqToHom (h.trans k) ≫ f ≫ eqToHom (m.trans l) := by
  subst h l k m
  simp [hg]

variable (F : FramedBordism X X ⥤ End₁) (c : ι → FramedBordism X X) (A : End₁)

/-- A functor to oriented endomorphisms sends composites to composites and the circles of a
family to `A`. -/
structure IsShadow : Prop where
  obj_id : F.obj (.id X) = 𝟙_ End₁
  obj_comp : ∀ P Q, F.obj (P.comp Q) = F.obj P ⊗ F.obj Q
  obj_circle : ∀ x, F.obj (c x) = A

variable {F c A}

namespace IsShadow

/-- The image of a list of circles is the power of `A`. -/
theorem obj_composeList (hF : IsShadow F c A) :
    ∀ {l : List ι} {n : ℕ}, l.length = n → F.obj (composeList c l) = tensorPow A n
  | [], _, rfl => hF.obj_id
  | x :: l, _, rfl => by
    rw [composeList, hF.obj_comp, hF.obj_circle, hF.obj_composeList rfl]
    rfl

/-- The image of two circles. -/
theorem obj_pair (hF : IsShadow F c A) (x y : ι) : F.obj ((c x).comp (c y)) = A ⊗ A := by
  rw [hF.obj_comp, hF.obj_circle, hF.obj_circle]

end IsShadow

variable (F c A) in
/-- Every framed cell between lists of circles over a morphism of powers has the property `G`. -/
def IsGeneratedOver (G : ∀ {P Q : FramedBordism X X}, (P ⟶ Q) → Prop) {a b : ℕ}
    (w : tensorPow A a ⟶ tensorPow A b) : Prop :=
  ∀ ⦃l l' : List ι⦄, l.length = a → l'.length = b →
    ∀ (h : F.obj (composeList c l) = tensorPow A a) (h' : F.obj (composeList c l') = tensorPow A b)
      (θ : composeList c l ⟶ composeList c l'),
      F.map θ = eqToHom h ≫ w ≫ eqToHom h'.symm → G θ

section

variable [MonObj A] [ComonObj A]

variable (F c A) in
/-- What generation over Frobenius words needs: closure under vertical composition, cutting at a
level, standard middles, horizontal splitting, and the cells over the generating operations. -/
structure GenerationData (G : ∀ {P Q : FramedBordism X X}, (P ⟶ Q) → Prop) : Prop
    extends IsShadow F c A where
  comp : ∀ {P Q R : FramedBordism X X} (θ : P ⟶ Q) (θ' : Q ⟶ R), G θ → G θ' → G (θ ≫ θ')
  cut : ∀ {P Q : FramedBordism X X} {m : ℕ} (θ : P ⟶ Q) (f : F.obj P ⟶ tensorPow A m)
    (g : tensorPow A m ⟶ F.obj Q), F.map θ = f ≫ g →
      ∃ (R : FramedBordism X X) (θ₁ : P ⟶ R) (θ₂ : R ⟶ Q) (h : F.obj R = tensorPow A m),
        θ = θ₁ ≫ θ₂ ∧ F.map θ₁ = f ≫ eqToHom h.symm ∧ F.map θ₂ = eqToHom h ≫ g
  standard : ∀ {m : ℕ} (R : FramedBordism X X), F.obj R = tensorPow A m →
    ∃ (l : List ι) (e : R ≅ composeList c l) (h : F.obj R = F.obj (composeList c l)),
      l.length = m ∧ F.map e.hom = eqToHom h
  factor : ∀ {P P' Q Q' : FramedBordism X X} (θ : P.comp Q ⟶ P'.comp Q') (f : F.obj P ⟶ F.obj P')
    (g : F.obj Q ⟶ F.obj Q'),
    F.map θ = eqToHom (obj_comp P Q) ≫ (f ⊗ₘ g) ≫ eqToHom (obj_comp P' Q').symm →
      (∀ θ₁ : P ⟶ P', F.map θ₁ = f → G θ₁) → (∀ θ₂ : Q ⟶ Q', F.map θ₂ = g → G θ₂) → G θ
  empty : ∀ θ : FramedBordism.id X ⟶ FramedBordism.id X, F.map θ = 𝟙 _ → G θ
  tube : ∀ x y (θ : c x ⟶ c y),
    F.map θ = eqToHom ((obj_circle x).trans (obj_circle y).symm) → G θ
  birth : ∀ x (θ : FramedBordism.id X ⟶ c x),
    F.map θ = eqToHom obj_id ≫ η[A] ≫ eqToHom (obj_circle x).symm → G θ
  death : ∀ x (θ : c x ⟶ FramedBordism.id X),
    F.map θ = eqToHom (obj_circle x) ≫ ε[A] ≫ eqToHom obj_id.symm → G θ
  product : ∀ x y z (θ : (c x).comp (c y) ⟶ c z), F.map θ =
    eqToHom (toIsShadow.obj_pair x y) ≫ μ[A] ≫ eqToHom (obj_circle z).symm → G θ
  coproduct : ∀ x y z (θ : c x ⟶ (c y).comp (c z)), F.map θ =
    eqToHom (obj_circle x) ≫ Δ[A] ≫ eqToHom (toIsShadow.obj_pair y z).symm → G θ
  exchange : ∀ x y z u (θ : (c x).comp (c y) ⟶ (c z).comp (c u)), F.map θ =
    eqToHom (toIsShadow.obj_pair x y) ≫ (β_ A A).hom ≫ eqToHom (toIsShadow.obj_pair z u).symm →
      G θ

namespace GenerationData

variable {G : ∀ {P Q : FramedBordism X X}, (P ⟶ Q) → Prop} (hG : GenerationData F c A G)
include hG

/-- Cells over equalities between lists of circles. -/
theorem isGeneratedOver_id : ∀ n, IsGeneratedOver F c A G (𝟙 (tensorPow A n)) := by
  intro n
  induction n with
  | zero =>
    rintro (_ | _) (_ | _) hl hl' h h' θ hθ <;> simp_all
    exact hG.empty θ (hθ.trans (eqToHom_trans _ _))
  | succ n ih =>
    rintro (_ | ⟨x, l⟩) (_ | ⟨y, l'⟩) hl hl' h h' θ hθ
    iterate 3 simp at hl hl'
    replace hl : l.length = n := by simpa using hl
    replace hl' : l'.length = n := by simpa using hl'
    refine hG.factor θ (eqToHom ((hG.obj_circle x).trans (hG.obj_circle y).symm))
      (eqToHom (hG.obj_composeList hl) ≫ 𝟙 _ ≫ eqToHom (hG.obj_composeList hl').symm) ?_
      (hG.tube x y) fun θ₂ h₂ ↦
        ih hl hl' (hG.obj_composeList hl) (hG.obj_composeList hl') θ₂ h₂
    refine hθ.trans ?_
    rw [tensorHom_eqToHom_conj]
    simp
    exact eqToHom_trans _ _

/-- Cells over vertical composites. -/
theorem isGeneratedOver_comp {a m b : ℕ} {f : tensorPow A a ⟶ tensorPow A m}
    {g : tensorPow A m ⟶ tensorPow A b} (hf : IsGeneratedOver F c A G f)
    (hg : IsGeneratedOver F c A G g) : IsGeneratedOver F c A G (f ≫ g) := by
  intro l l' hl hl' h h' θ hθ
  obtain ⟨R, θ₁, θ₂, hR, rfl, h₁, h₂⟩ :=
    hG.cut θ (eqToHom h ≫ f) (g ≫ eqToHom h'.symm) (by simp [hθ])
  obtain ⟨k, e, he, hk, hek⟩ := hG.standard R hR
  rw [show θ₁ ≫ θ₂ = (θ₁ ≫ e.hom) ≫ e.inv ≫ θ₂ by simp]
  refine hG.comp _ _ (hf hl hk h (hG.obj_composeList hk) _ ?_)
    (hg hk hl' (hG.obj_composeList hk) h' _ ?_)
  · simp [h₁, hek]
  · have hinv : F.map e.inv = eqToHom he.symm := by
      rw [← cancel_epi (F.map e.hom), ← F.map_comp, e.hom_inv_id, F.map_id, hek]
      simp
    simp [h₂, hinv]

/-- Cells over an operation beside further factors. -/
theorem isGeneratedOver_whiskerRight {P P' : FramedBordism X X} {n : ℕ} {l l' : List ι}
    (hl : l.length = n) (hl' : l'.length = n) {P₀ Q₀ : FramedBordism X X}
    (hP₀ : P₀ = P.comp (composeList c l)) (hQ₀ : Q₀ = P'.comp (composeList c l')) (θ : P₀ ⟶ Q₀)
    {O O' : End₁} (f : O ⟶ O') (hP : F.obj P = O)
    (hP' : F.obj P' = O') (hθ₁ : ∀ θ₁, F.map θ₁ = eqToHom hP ≫ f ≫ eqToHom hP'.symm → G θ₁)
    (h : F.obj P₀ = O ⊗ tensorPow A n) (h' : F.obj Q₀ = O' ⊗ tensorPow A n)
    (hθ : F.map θ = eqToHom h ≫ f ▷ tensorPow A n ≫ eqToHom h'.symm) : G θ := by
  subst hP₀ hQ₀
  refine hG.factor θ (eqToHom hP ≫ f ≫ eqToHom hP'.symm)
    (eqToHom ((hG.obj_composeList hl).trans (hG.obj_composeList hl').symm)) ?_ hθ₁
    fun θ₂ h₂ ↦ hG.isGeneratedOver_id n hl hl' (hG.obj_composeList hl) (hG.obj_composeList hl') θ₂
      (by simpa using h₂)
  rw [eqToHom_conj_tensorHom, hθ]
  have hw : ∀ {R : End₁} (hR : tensorPow A n = R), f ▷ R =
      eqToHom (by rw [hR]) ≫ f ▷ tensorPow A n ≫ eqToHom (by rw [hR]) := by
    rintro R rfl
    simp
  rw [hw (hG.obj_composeList hl').symm]
  simp

/-- Cells over a new first factor. -/
theorem isGeneratedOver_unit (n : ℕ) : IsGeneratedOver F c A G (FrobeniusWord.cons A 0 n) := by
  intro l l' hl hl' h h' θ hθ
  obtain ⟨x, l', rfl⟩ : ∃ x k, l' = x :: k := List.exists_cons_of_length_eq_add_one hl'
  replace hl' : l'.length = n := by simpa using hl'
  have ha : 𝟙_ End₁ ⊗ tensorPow A n = tensorPow A n := MooreBordism.id_comp _
  refine hG.isGeneratedOver_whiskerRight hl hl' (FramedBordism.id_comp _).symm rfl θ η[A]
    hG.obj_id (hG.obj_circle x) (hG.birth x) (h.trans ha.symm) h' (hθ.trans ?_)
  exact eqToHom_conj_regroup h _ _ ha.symm rfl
    (congrArg (eqToHom ha.symm ≫ ·) (Category.comp_id _)).symm

/-- Cells over the removal of the first factor. -/
theorem isGeneratedOver_counit (n : ℕ) :
    IsGeneratedOver F c A G (FrobeniusWord.counitHead A n) := by
  intro l l' hl hl' h h' θ hθ
  obtain ⟨x, l, rfl⟩ : ∃ x k, l = x :: k := List.exists_cons_of_length_eq_add_one hl
  replace hl : l.length = n := by simpa using hl
  have ha : 𝟙_ End₁ ⊗ tensorPow A n = tensorPow A n := MooreBordism.id_comp _
  refine hG.isGeneratedOver_whiskerRight hl hl' rfl (FramedBordism.id_comp _).symm θ ε[A]
    (hG.obj_circle x) hG.obj_id (hG.death x) h (h'.trans ha.symm) (hθ.trans ?_)
  exact eqToHom_conj_regroup h _ _ rfl ha (Category.id_comp _).symm

/-- Cells over the product of the first two factors. -/
theorem isGeneratedOver_mul (n : ℕ) : IsGeneratedOver F c A G (FrobeniusWord.mulHead A n) := by
  intro l l' hl hl' h h' θ hθ
  obtain ⟨x, l, rfl⟩ : ∃ x k, l = x :: k := List.exists_cons_of_length_eq_add_one hl
  obtain ⟨y, l, rfl⟩ : ∃ y k, l = y :: k :=
    List.exists_cons_of_length_eq_add_one (Nat.succ_injective hl)
  obtain ⟨z, l', rfl⟩ : ∃ z k, l' = z :: k := List.exists_cons_of_length_eq_add_one hl'
  replace hl : l.length = n := by simpa using hl
  replace hl' : l'.length = n := by simpa using hl'
  have ha : (A ⊗ A) ⊗ tensorPow A n = A ⊗ A ⊗ tensorPow A n := MooreBordism.comp_assoc _ _ _
  refine hG.isGeneratedOver_whiskerRight hl hl' (FramedBordism.comp_assoc _ _ _).symm rfl θ μ[A]
    (hG.obj_pair x y) (hG.obj_circle z) (hG.product x y z) (h.trans ha.symm) h' (hθ.trans ?_)
  exact eqToHom_conj_regroup h _ _ ha.symm rfl
    (congrArg (eqToHom ha.symm ≫ ·) (Category.comp_id _)).symm

/-- Cells over the coproduct on the first factor. -/
theorem isGeneratedOver_comul (n : ℕ) : IsGeneratedOver F c A G (FrobeniusWord.comulHead A n) := by
  intro l l' hl hl' h h' θ hθ
  obtain ⟨x, l, rfl⟩ : ∃ x k, l = x :: k := List.exists_cons_of_length_eq_add_one hl
  obtain ⟨y, l', rfl⟩ : ∃ y k, l' = y :: k := List.exists_cons_of_length_eq_add_one hl'
  obtain ⟨z, l', rfl⟩ : ∃ z k, l' = z :: k :=
    List.exists_cons_of_length_eq_add_one (Nat.succ_injective hl')
  replace hl : l.length = n := by simpa using hl
  replace hl' : l'.length = n := by simpa using hl'
  have ha : (A ⊗ A) ⊗ tensorPow A n = A ⊗ A ⊗ tensorPow A n := MooreBordism.comp_assoc _ _ _
  refine hG.isGeneratedOver_whiskerRight hl hl' rfl (FramedBordism.comp_assoc _ _ _).symm θ Δ[A]
    (hG.obj_circle x) (hG.obj_pair y z) (hG.coproduct x y z) h (h'.trans ha.symm) (hθ.trans ?_)
  exact eqToHom_conj_regroup h _ _ rfl ha (Category.id_comp _).symm

/-- Cells over the exchange of neighbouring factors. -/
theorem isGeneratedOver_swapAt :
    ∀ {n : ℕ} (k : Fin n), IsGeneratedOver F c A G (FrobeniusWord.swapAt A k) := by
  intro n
  induction n with
  | zero => exact fun k ↦ k.elim0
  | succ n ih =>
    intro k l l' hl hl' h h' θ hθ
    obtain ⟨x, l, rfl⟩ : ∃ x k, l = x :: k := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨z, l', rfl⟩ : ∃ z k, l' = z :: k := List.exists_cons_of_length_eq_add_one hl'
    replace hl : l.length = n + 1 := by simpa using hl
    replace hl' : l'.length = n + 1 := by simpa using hl'
    induction k using Fin.cases with
    | zero =>
      obtain ⟨y, l, rfl⟩ : ∃ y k, l = y :: k := List.exists_cons_of_length_eq_add_one hl
      obtain ⟨u, l', rfl⟩ : ∃ u k, l' = u :: k := List.exists_cons_of_length_eq_add_one hl'
      replace hl : l.length = n := by simpa using hl
      replace hl' : l'.length = n := by simpa using hl'
      have ha : (A ⊗ A) ⊗ tensorPow A n = A ⊗ A ⊗ tensorPow A n := MooreBordism.comp_assoc _ _ _
      refine hG.isGeneratedOver_whiskerRight hl hl' (FramedBordism.comp_assoc _ _ _).symm
        (FramedBordism.comp_assoc _ _ _).symm θ (β_ A A).hom (hG.obj_pair x y)
        (hG.obj_pair z u) (hG.exchange x y z u) (h.trans ha.symm) (h'.trans ha.symm) (hθ.trans ?_)
      exact eqToHom_conj_regroup h _ _ ha.symm ha rfl
    | succ k =>
      refine hG.factor θ (eqToHom ((hG.obj_circle x).trans (hG.obj_circle z).symm))
        (eqToHom (hG.obj_composeList hl) ≫ FrobeniusWord.swapAt A k ≫
          eqToHom (hG.obj_composeList hl').symm) ?_
        (hG.tube x z) fun θ₂ h₂ ↦
          ih k hl hl' (hG.obj_composeList hl) (hG.obj_composeList hl') θ₂ h₂
      refine hθ.trans ?_
      rw [tensorHom_eqToHom_conj, FrobeniusWord.swapAt_succ, FrobeniusWord.lift]
      have hw : ∀ {R : End₁} (_ : A = R) {Q Q' : End₁} (f : Q ⟶ Q'), R ◁ f =
          eqToHom (by subst R; rfl) ≫ A ◁ f ≫ eqToHom (by subst R; rfl) := by
        rintro R rfl
        simp
      rw [hw (hG.obj_circle x).symm]
      simp only [Category.assoc]
      erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans]
      rfl

/-- Every cell over the value of a word has the property. -/
theorem isGeneratedOver_eval {a b : ℕ} (w : FrobeniusWord a b) :
    IsGeneratedOver F c A G (w.eval A) := by
  induction w with
  | id n => exact hG.isGeneratedOver_id n
  | unit n => exact hG.isGeneratedOver_unit n
  | counit n => exact hG.isGeneratedOver_counit n
  | mul n => exact hG.isGeneratedOver_mul n
  | comul n => exact hG.isGeneratedOver_comul n
  | swap k => exact hG.isGeneratedOver_swapAt k
  | comp f g hf hg => exact hG.isGeneratedOver_comp hf hg

/-- When every state of `A` is the value of a word, every cell out of the identity into a list of
circles has the property. -/
theorem generates (hw : ∀ {m : ℕ} (x : tensorPow A 0 ⟶ tensorPow A m),
      ∃ w : FrobeniusWord 0 m, w.eval A = x)
    {l : List ι} (θ : FramedBordism.id X ⟶ composeList c l) : G θ := by
  obtain ⟨w, hw⟩ := hw (eqToHom hG.obj_id.symm ≫ F.map θ ≫ eqToHom (hG.obj_composeList rfl))
  exact hG.isGeneratedOver_eval w (l := []) rfl rfl hG.obj_id (hG.obj_composeList rfl) θ
    (by rw [hw]
        exact ((eqToHom_conj_regroup hG.obj_id _ (hG.obj_composeList rfl).symm hG.obj_id.symm
          (hG.obj_composeList rfl) rfl).trans
            ((Category.id_comp _).trans (Category.comp_id _))).symm)

end GenerationData

end

end CobordismLow

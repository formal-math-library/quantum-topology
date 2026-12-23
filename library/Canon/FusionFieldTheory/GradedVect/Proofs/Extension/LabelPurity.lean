/-
Two different arrows out of a cell of a simple label in a part.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedTranspose
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingConj
import Canon.FusionFieldTheory.Proofs.Extension.ClosingCells
import Canon.FusionFieldTheory.Proofs.Extension.EquivalenceArrows
import Canon.FusionFieldTheory.Proofs.Extension.ModelInclusion
import Canon.FusionFieldTheory.Proofs.Extension.PartArrows
import Canon.FusionFieldTheory.Proofs.Extension.ReadingLabels

/-!
# Cells of simple labels are pure

Two cells of labels of a presentation have two different arrows when the bimodule functors have a
non-zero transformation, also in the models. So in a part, if the image of a cell is that of a
label whose non-zero transformations out are split, two cells with two different arrows from it
have two different arrows among themselves, and so do their transposes along adjunctions.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_modelReading_two_iff`: labels in the model.
* `FusionFieldTheory.Extension.hasTwoCells_trans_of_label`: **purity in a part.**
* `FusionFieldTheory.Extension.hasTwoCells_trans_counit`, `hasTwoCells_trans_unit`: transposes.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (labelReading TCReading)

noncomputable section

namespace FusionFieldTheory.Extension

section Labels

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA : IsSymmetricMonoidalComplete A)
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}

include hA in
/-- Cells of labels have two different arrows when their functors have two transformations. -/
theorem hasTwoCells_labelReading_two_iff {hAa : IsSymmetricMonoidalComplete (arrows A)}
    {B E : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k B E} (s t : M ⟶ N) :
    HasTwoCells hAa (identityArrow_arrowSource A) (identityArrow_arrowTarget A)
      ((labelReading P hA₂).two s) ((labelReading P hA₂).two t) ↔ Nontrivial (s ⟶ t) := by
  refine (hasTwoCells_label_iff_nontrivial P hA _ _ (edge_labelReading_one P hA₂ M)
    (edge_labelReading_one P hA₂ N) (cellArrowOf_labelReading_two P hA₂ s)
    (cellArrowOf_labelReading_two P hA₂ t)).trans ?_
  exact ((Functor.FullyFaithful.ofFullyFaithful (threeFunctor P M N)).homEquiv
    (X := s) (Y := t)).nontrivial_congr.symm

variable {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}

include hA in
/-- **Cells of labels in the model.** -/
theorem hasTwoCells_modelReading_two_iff {B E : FinTensorCat.{0, 0, 1} k}
    {M N : FinBimodCat k B E} (s t : M ⟶ N) :
    HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
        (modelHom_comp_eq_id (identityArrow_arrowTarget A))
      ((toModelReading hN (labelReading P hA₂)).two s)
      ((toModelReading hN (labelReading P hA₂)).two t) ↔ Nontrivial (s ⟶ t) :=
  (hasTwoCells_modelUnit_iff (hA := isSymmetricMonoidalComplete_fixLast hA ⦋1⦌) _ _
    (hMA := hNA) rfl rfl _ _).trans (hasTwoCells_labelReading_two_iff P hA s t)

end Labels

section Reading

variable {k : Type} [Field k] {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hC : IsSymmetricMonoidalComplete C} {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR}
  {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C)
  (R : TCReading k (LabelBicat hC oneLabel))

/-- Conjugation of a reading keeps two different arrows between cells of labels. -/
theorem hasTwoCells_conj_two_iff {x : FinTensorCat.{0, 0, 1} k → LabelBicat hC oneLabel}
    (e : ∀ B, Bicategory.Equivalence (R.pt B) (x B)) {B E : FinTensorCat.{0, 0, 1} k}
    {M N : FinBimodCat k B E} (p q : M ⟶ N) :
    HasTwoCells hA hs ht ((R.conj e).two p) ((R.conj e).two q) ↔
      HasTwoCells hA hs ht (R.two p) (R.two q) :=
  (hasTwoCells_whiskerLeft_iff hs ht (isInvertible_iff_exists_equivalence.2
      ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (e B).counit.symm (e B).unit.symm, rfl⟩)
      _ _).trans
    (hasTwoCells_whiskerRight_iff hs ht (isInvertible_iff_exists_equivalence.2 ⟨e E, rfl⟩) _ _)

end Reading

section Transpose

universe u

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
  {hC : IsSymmetricMonoidalComplete C} {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR}
  {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C) {x y : LabelBicat hC oneLabel}
  {c : x ⟶ y} {ev : y ⟶ x} {l : x ⟶ x} (ι : l ≅ c ≫ ev) (k : c ⟶ c)
  (hk : ∀ k₂ k₃ : c ⟶ c, HasTwoCells hA hs ht k k₂ → HasTwoCells hA hs ht k k₃ →
    HasTwoCells hA hs ht k₂ k₃)

include hk in
/-- **Transposes of a pure cell over a counit** are pure. -/
theorem hasTwoCells_trans_counit (adj : ev ⊣ c) (n₂ n₃ : l ⟶ 𝟙 x)
    (h₂ : HasTwoCells hA hs ht (ι.hom ≫ k ▷ ev ≫ adj.counit) n₂)
    (h₃ : HasTwoCells hA hs ht (ι.hom ≫ k ▷ ev ≫ adj.counit) n₃) :
    HasTwoCells hA hs ht n₂ n₃ := by
  let T : (l ⟶ 𝟙 x) → (c ⟶ c) := fun n ↦ adj.homEquiv₂ (ι.inv ≫ n) ≫ (λ_ c).hom
  have hT : ∀ n n', HasTwoCells hA hs ht (T n) (T n') ↔ HasTwoCells hA hs ht n n' := fun n n' ↦ by
    have h₁ := hasTwoCells_conj_iff (hA := hA) hs ht (Iso.refl c) (λ_ c)
      (adj.homEquiv₂ (ι.inv ≫ n)) (adj.homEquiv₂ (ι.inv ≫ n'))
    simp only [Iso.refl_inv, Category.id_comp] at h₁
    exact h₁.trans ((hasTwoCells_homEquiv₂_iff hs ht adj _ _).trans
      (hasTwoCells_comp_iff hs ht ι.symm n n'))
  have hzig : adj.homEquiv₂ adj.counit = (λ_ c).inv := by
    simpa [Adjunction.homEquiv₂_apply, rightZigzag, bicategoricalComp] using
      congrArg ((ρ_ c).inv ≫ ·) adj.right_triangle
  have e : T (ι.hom ≫ k ▷ ev ≫ adj.counit) = k := by
    simp [T, Boundary.homEquiv₂_whiskerRight_comp, hzig]
  exact (hT _ _).1 (hk _ _ (e ▸ (hT _ _).2 h₂) (e ▸ (hT _ _).2 h₃))

include hk in
/-- **Transposes of a pure cell over a unit** are pure. -/
theorem hasTwoCells_trans_unit (adj : c ⊣ ev) (n₂ n₃ : 𝟙 x ⟶ l)
    (h₂ : HasTwoCells hA hs ht (adj.unit ≫ k ▷ ev ≫ ι.inv) n₂)
    (h₃ : HasTwoCells hA hs ht (adj.unit ≫ k ▷ ev ≫ ι.inv) n₃) :
    HasTwoCells hA hs ht n₂ n₃ := by
  let T : (𝟙 x ⟶ l) → (c ⟶ c) := fun n ↦ (λ_ c).inv ≫ adj.homEquiv₂.symm (n ≫ ι.hom)
  have hT : ∀ n n', HasTwoCells hA hs ht (T n) (T n') ↔ HasTwoCells hA hs ht n n' := fun n n' ↦ by
    have h₁ := hasTwoCells_conj_iff (hA := hA) hs ht (λ_ c) (Iso.refl c)
      (adj.homEquiv₂.symm (n ≫ ι.hom)) (adj.homEquiv₂.symm (n' ≫ ι.hom))
    have h₂ := hasTwoCells_homEquiv₂_iff (hA := hA) hs ht adj
      (adj.homEquiv₂.symm (n ≫ ι.hom)) (adj.homEquiv₂.symm (n' ≫ ι.hom))
    have h₃ := hasTwoCells_conj_iff (hA := hA) hs ht (Iso.refl (𝟙 x)) ι n n'
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id] at h₁ h₃
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h₂
    exact h₁.trans (h₂.symm.trans h₃)
  have e : T (adj.unit ≫ k ▷ ev ≫ ι.inv) = k := by
    have h' : adj.homEquiv₂ ((λ_ c).hom ≫ k) = adj.unit ≫ k ▷ ev := by
      simp [Adjunction.homEquiv₂_apply]
    simp [T, ← h']
  exact (hT _ _).1 (hk _ _ (e ▸ (hT _ _).2 h₂) (e ▸ (hT _ _).2 h₃))

end Transpose

/-- Where non-zero morphisms out of an object split, two objects with a non-zero morphism from
it have one between them. -/
theorem nontrivial_hom_of_isSplitMono {B : Type*} [Category B] [Limits.HasZeroMorphisms B]
    {l Y Z : B} (hl : ∀ {Y : B} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ) (hY : Nontrivial (l ⟶ Y))
    (hZ : Nontrivial (l ⟶ Z)) : Nontrivial (Y ⟶ Z) := by
  obtain ⟨τ, hτ⟩ := exists_ne (0 : l ⟶ Y)
  obtain ⟨τ', hτ'⟩ := exists_ne (0 : l ⟶ Z)
  have := hl τ hτ
  refine nontrivial_of_ne (retraction τ ≫ τ') 0 fun e ↦ hτ' ?_
  simpa using congrArg (τ ≫ ·) e

section Part

variable {k : Type} [Field k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
  {Fc : Set (Dualizable.EdgeClasses A)}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}

include hι in
/-- **In the models of a part two different arrows are those of the whole.** -/
theorem hasTwoCells_modelPart_iff {a b : LabelBicat hM oneLabel} {f g : a ⟶ b} (p r : f ⟶ g) :
    HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
        (modelHom_comp_eq_id (identityArrow_arrowTarget A))
        ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ p)
        ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ r) ↔
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) p r := by
  have hc : ∀ {X Y Z W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {p : X ⟶ Y} {q : Y ⟶ W}
      {p' : X ⟶ Z} {q' : Z ⟶ W}, p ≫ q = p' ≫ q' →
      modelHom p ≫ modelHom q = modelHom p' ≫ modelHom q' := fun {_ _ _ _ p q p' q'} h ↦ by
    simp only [← Functor.map_comp, ← Canon.InjectiveReplacement.map_comp, h]
  have hδ : ∀ δ : ⦋0⦌ ⟶ ⦋1⦌, (fixLast ⦋1⦌).map ι ≫ (fixLastMap δ).app A ≫
      eqToHom (fixLast_zero A) = ((fixLastMap δ).app D ≫ eqToHom (fixLast_zero D)) ≫
        Functor.whiskerRight ι (truncation 2 1) := fun δ ↦ by
    rw [← Category.assoc, Dualizable.fixLastMap_naturality, Category.assoc,
      Dualizable.fixLast_map_zero, Category.assoc]
  refine hasTwoCells_targetHom_iff_of_fullyFaithful _ _ _ _
    (modelMap ((fixLast ⦋1⦌).map ι)) (hc ?_) (hc (hδ _)) (hc (hδ _))
    (fun a b ↦ (full_faithful_modelMap (fun m K ↦ (hι m _).1)
      (Dualizable.containsArrows_part hι) a b).2)
    (fun {x y x' y'} hx hy ↦ by
      subst hx hy
      exact full_faithful_modelMap (fun m K ↦ (hι m _).1)
        (Dualizable.containsArrows_part_fixLast hι ⦋1⦌) x y) rfl rfl p r
  rw [identityArrow, identityArrow, Category.assoc, ← Dualizable.fixLastMap_naturality,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [← cancel_epi (eqToHom (fixLast_zero D)), ← Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, ← Category.assoc, ← Dualizable.fixLast_map_zero, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

variable (R : TCReading k (LabelBicat hN oneLabel)) {B E : FinTensorCat.{0, 0, 1} k}
  {M N : FinBimodCat k B E}
  (hR : ∀ s t : M ⟶ N, HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
    (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two s) (R.two t) ↔ Nontrivial (s ⟶ t))

include hι hR in
/-- **Cells of simple labels are pure in a part.** -/
theorem hasTwoCells_trans_of_label {a b : LabelBicat hM oneLabel} {f g : a ⟶ b}
    (e₀ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a) (R.pt B))
    (e₁ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b) (R.pt E))
    (i : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f ≅
      (e₀.hom ≫ R.one M) ≫ e₁.inv)
    (j : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map g ≅
      (e₀.hom ≫ R.one N) ≫ e₁.inv)
    {k₁ : f ⟶ g} {l : M ⟶ N} (hl : ∀ {Y : M ⟶ N} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ)
    (hk : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ k₁ ≫
      j.hom = i.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv)
    (k₂ k₃ : f ⟶ g)
    (h₂ : HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
      (modelHom_comp_eq_id (identityArrow_arrowTarget D)) k₁ k₂)
    (h₃ : HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
      (modelHom_comp_eq_id (identityArrow_arrowTarget D)) k₁ k₃) :
    HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
      (modelHom_comp_eq_id (identityArrow_arrowTarget D)) k₂ k₃ := by
  let Φ := targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel
  have hex : ∀ q : f ⟶ g, ∃ m : M ⟶ N,
      i.inv ≫ Φ.map₂ q ≫ j.hom = (e₀.hom ◁ R.two m) ▷ e₁.inv := fun q ↦ by
    obtain ⟨w, hw⟩ := ((Bicategory.Equivalence.mkOfAdjointifyCounit e₁.counit.symm
      e₁.unit.symm).postcompEquivalence _).functor.map_surjective
      (X := e₀.hom ≫ R.one M) (Y := e₀.hom ≫ R.one N) (i.inv ≫ Φ.map₂ q ≫ j.hom)
    obtain ⟨v, rfl⟩ := (e₀.precompEquivalence (R.pt E)).functor.map_surjective
      (X := R.one M) (Y := R.one N) w
    obtain ⟨m, rfl⟩ := R.exists_two v
    exact ⟨m, hw.symm⟩
  have key : ∀ {q q' : f ⟶ g} {m m' : M ⟶ N},
      i.inv ≫ Φ.map₂ q ≫ j.hom = (e₀.hom ◁ R.two m) ▷ e₁.inv →
      i.inv ≫ Φ.map₂ q' ≫ j.hom = (e₀.hom ◁ R.two m') ▷ e₁.inv →
      (HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
          (modelHom_comp_eq_id (identityArrow_arrowTarget D)) q q' ↔ Nontrivial (m ⟶ m')) :=
    fun {q q' m m'} hm hm' ↦ by
      rw [← hasTwoCells_modelPart_iff hι (hN := hN) (hNA := hNA), ← hR m m',
        ← hasTwoCells_whiskerLeft_iff _ _
          (isInvertible_iff_exists_equivalence.2 ⟨e₀, rfl⟩) (R.two m) (R.two m'),
        ← hasTwoCells_whiskerRight_iff _ _
          ⟨e₁.hom, ⟨e₁.counit.symm⟩, ⟨e₁.unit.symm⟩⟩
          (e₀.hom ◁ R.two m) (e₀.hom ◁ R.two m'), ← hasTwoCells_conj_iff _ _ i j]
      exact Iff.of_eq (congrArg₂ _ hm hm')
  obtain ⟨m₂, hm₂⟩ := hex k₂
  obtain ⟨m₃, hm₃⟩ := hex k₃
  have hm₁ : i.inv ≫ Φ.map₂ k₁ ≫ j.hom = (e₀.hom ◁ R.two l) ▷ e₁.inv := by
    rw [hk, Iso.inv_hom_id_assoc]
  exact (key hm₂ hm₃).2
    (nontrivial_hom_of_isSplitMono hl ((key hm₁ hm₂).1 h₂) ((key hm₁ hm₃).1 h₃))

end Part

end FusionFieldTheory.Extension

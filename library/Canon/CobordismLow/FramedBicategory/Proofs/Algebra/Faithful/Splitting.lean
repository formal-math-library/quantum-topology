import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.LegsProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Splitting a leg of connected composites

Splitting a leg into two legs of one connected composite gives a connected composite with one more
handle; splitting it into legs of two connected composites joins them into one.

## Main results

* `CobordismLow.FramedFrobenius.IsLegsProduct.merge`: two products, shuffled, multiply to one.
* `CobordismLow.FramedFrobenius.IsEval.split_self`, `IsEval.split_join`.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow.FramedFrobenius

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C)

/-- Splitting a circle into two, a pair being born beside it. -/
def splitting {s i j p : ℤ} (h : i + j = 2) (h' : s + i = p) : F.X s ⟶ F.X p ⊗ F.X j :=
  (ρ_ (F.X s)).inv ≫ (F.X s ◁ F.pair h) ≫ (α_ _ _ _).inv ≫ (F.mul h' ▷ F.X j)

/-- A pair with a rotated end, merged, is a handle. -/
theorem pair_spin_mul {i j : ℤ} (h : i + j = 2) (n : ℤ) :
    F.pair h ≫ (F.X i ◁ F.spin j n) ≫ F.mul h = F.handle (i - 1) (-n - 1) := by
  have e : (F.X i ◁ F.spin j n) ≫ F.mul h = (F.spin i (-n) ▷ F.X j) ≫ F.mul h := by
    rw [F.spin_left_mul h (-n), spin_two, Category.comp_id, neg_neg]
  rw [e, handle]
  have key : ∀ {i' j' : ℤ} (h'' : i' + j' = 2) (m : ℤ), i' = i → j' = j → m = -n →
      F.pair h ≫ (F.spin i (-n) ▷ F.X j) ≫ F.mul h =
        F.pair h'' ≫ (F.spin i' m ▷ F.X j') ≫ F.mul h'' := by
    rintro _ _ _ _ rfl rfl rfl
    rfl
  exact key _ _ (by omega) (by omega) (by omega)

/-- Splitting, rotating one leg and merging again is multiplying by a handle. -/
theorem splitting_spin_mul {s i j p w : ℤ} (h : i + j = 2) (h' : s + i = p) (hw : p + j = w)
    (n : ℤ) (hs : 2 + s = w) :
    F.splitting h h' ≫ (F.X p ◁ F.spin j n) ≫ F.mul hw =
      F.leftMul (F.handle (i - 1) (-n - 1)) hs := by
  rw [← F.rightMul_eq_leftMul _ (show s + 2 = w by omega) hs, ← F.pair_spin_mul h n, splitting,
    rightMul]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← whisker_exchange_assoc, F.mul_assoc h' hw h (show s + 2 = w by omega),
    associator_naturality_right_assoc, Iso.inv_hom_id_assoc]

/-- A rotation of one end of a pair passes to the other side of a zigzag. -/
theorem whiskerLeft_splitting_counit {s i j p a : ℤ} (h : i + j = 2) (h' : s + i = p)
    (ha : a + p = 2) (hs : a + s = j) :
    (F.X a ◁ F.splitting h h') ≫ (α_ _ _ _).inv ≫ ((F.mul ha ≫ F.counit) ▷ F.X j) ≫
        (λ_ (F.X j)).hom = F.mul hs := by
  have hj : j + i = 2 := by omega
  have e : (α_ (F.X a) (F.X s) (F.X i)).inv ≫ (F.mul hs ▷ F.X i) ≫ F.mul hj =
      (F.X a ◁ F.mul h') ≫ F.mul ha := by
    rw [F.mul_assoc hs hj h' ha, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (F.X a ⊗ F.X s) ◁ F.pair h ⊗≫
        (((F.X a ◁ F.mul h') ≫ F.mul ha) ≫ F.counit) ▷ F.X j ⊗≫ 𝟙 _ := by
        simp only [splitting]; monoidal
    _ = 𝟙 _ ⊗≫ ((F.X a ⊗ F.X s) ◁ F.pair h ≫ F.mul hs ▷ (F.X i ⊗ F.X j)) ⊗≫
        (F.mul hj ≫ F.counit) ▷ F.X j ⊗≫ 𝟙 _ := by rw [← e]; monoidal
    _ = F.mul hs ≫ ((ρ_ (F.X j)).inv ≫ (F.X j ◁ F.pair h) ≫ (α_ _ _ _).inv ≫
        ((F.mul hj ≫ F.counit) ▷ F.X j) ≫ (λ_ (F.X j)).hom) := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [F.snake h hj, Category.comp_id]

/-- Splitting between two pairings is a product in one pairing. -/
theorem splitting_pairings {s i j p a b w : ℤ} (h : i + j = 2) (h' : s + i = p) (hp : p + a = 2)
    (hj : j + b = 2) (hab : a + b = w) (hw : s + w = 2) :
    (F.splitting h h' ▷ (F.X a ⊗ F.X b)) ≫ (α_ _ _ _).hom ≫
        (F.X p ◁ tensorCrossing (F.X j) (F.X a) (F.X b)) ≫ (α_ _ _ _).inv ≫
          ((F.mul hp ≫ F.counit) ⊗ₘ (F.mul hj ≫ F.counit)) ≫ (λ_ (𝟙_ C)).hom =
      (F.X s ◁ ((F.spin a (p - s) ▷ F.X b) ≫ F.mul hab)) ≫ F.mul hw ≫ F.counit := by
  have hp' : a + p = 2 := by omega
  have hs : a + s = j := by omega
  have hs' : s + a = j := by omega
  rw [F.mul_eq_braiding hp hp']
  -- take the pairing on the left through the crossing
  have cross : ∀ {P J A B : C} (G : A ⊗ P ⟶ 𝟙_ C) (H : J ⊗ B ⟶ 𝟙_ C),
      (α_ P J (A ⊗ B)).hom ≫ P ◁ tensorCrossing J A B ≫ (α_ P A (J ⊗ B)).inv ≫
          (((β_ P A).hom ≫ G) ⊗ₘ H) ≫ (λ_ (𝟙_ C)).hom =
        tensorCrossing (P ⊗ J) A B ≫ A ◁ (α_ P J B).hom ≫ (α_ A P (J ⊗ B)).inv ≫
          (G ⊗ₘ H) ≫ (λ_ (𝟙_ C)).hom := by
    intro P J A B G H
    have t := tensorCrossing_tensor_left P J A B
    rw [Iso.inv_comp_eq] at t
    rw [t]
    simp only [Category.assoc,
      ← whiskerLeft_comp_assoc A, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    congr 2
    simp only [tensorCrossing, tensorHom_def, comp_whiskerRight, Category.assoc,
      Iso.hom_inv_id_assoc]
  have spin : (α_ (F.X p) (F.X j) (F.X a ⊗ F.X b)).hom ≫
      (F.X p ◁ tensorCrossing (F.X j) (F.X a) (F.X b)) ≫ (α_ _ _ _).inv ≫
        (((F.X p ◁ F.spin a p) ≫ (β_ _ _).hom ≫ F.mul hp' ≫ F.counit) ⊗ₘ
          (F.mul hj ≫ F.counit)) =
      ((F.X p ⊗ F.X j) ◁ (F.spin a p ▷ F.X b)) ≫ (α_ _ _ _).hom ≫
        (F.X p ◁ tensorCrossing (F.X j) (F.X a) (F.X b)) ≫ (α_ _ _ _).inv ≫
        (((β_ _ _).hom ≫ F.mul hp' ≫ F.counit) ⊗ₘ (F.mul hj ≫ F.counit)) := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      whiskerRight_tensorCrossing, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc]
    congr 3
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% spin, ← whisker_exchange_assoc, cross]
  -- take the splitting through the crossing and straighten the zigzag
  have nat : (F.splitting h h' ▷ (F.X a ⊗ F.X b)) ≫ tensorCrossing (F.X p ⊗ F.X j) (F.X a) (F.X b) =
      tensorCrossing (F.X s) (F.X a) (F.X b) ≫ F.X a ◁ (F.splitting h h' ▷ F.X b) := by
    simpa using tensorCrossing_naturality (F.splitting h h') (𝟙 (F.X a)) (𝟙 (F.X b))
  rw [reassoc_of% nat]
  have zig : F.X a ◁ (F.splitting h h' ▷ F.X b) ≫ F.X a ◁ (α_ (F.X p) (F.X j) (F.X b)).hom ≫
      (α_ _ _ _).inv ≫ ((F.mul hp' ≫ F.counit) ⊗ₘ (F.mul hj ≫ F.counit)) ≫ (λ_ (𝟙_ C)).hom =
      (α_ _ _ _).inv ≫ F.mul hs ▷ F.X b ≫ F.mul hj ≫ F.counit := by
    rw [← F.whiskerLeft_splitting_counit h h' hp' hs, tensorHom_def]
    monoidal
  rw [zig]
  have hab' : s + w = 2 := hw
  have comm : tensorCrossing (F.X s) (F.X a) (F.X b) ≫ (α_ _ _ _).inv ≫ F.mul hs ▷ F.X b =
      (α_ _ _ _).inv ≫ ((F.X s ◁ F.spin a (-s)) ≫ F.mul hs') ▷ F.X b := by
    simp only [tensorCrossing, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
    rw [F.mul_comm hs hs', SymmetricCategory.symmetry_assoc]
    rfl
  rw [reassoc_of% comm, comp_whiskerRight, Category.assoc,
    reassoc_of% (F.mul_assoc hs' hj hab hw), ← associator_inv_naturality_middle_assoc,
    Iso.inv_hom_id_assoc]
  simp only [← whiskerLeft_comp_assoc]
  rw [← comp_whiskerRight_assoc, spin_spin, ← sub_eq_add_neg]

variable {F}

/-- Two products of legs, shuffled, multiply to a product of legs. -/
theorem IsLegsProduct.merge {ps as bs : List ℤ} {u} (hu : F.Shuffle ps as bs u) :
    ∀ {a b w : ℤ} {f g}, F.IsLegsProduct as a f → F.IsLegsProduct bs b g → ∀ h : a + b = w,
      F.IsLegsProduct ps w (u ≫ (f ⊗ₘ g) ≫ F.mul h) := by
  induction hu with
  | nil =>
    intro a b w f g hf hg h
    cases hf
    cases hg
    obtain rfl : w = 0 := by omega
    have e : (λ_ (𝟙_ C)).inv ≫ (F.one ⊗ₘ F.one) ≫ F.mul h = F.one := by
      rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, F.cap_mul,
        Category.comp_id]
    rw [e]
    exact .one
  | @left p ps as bs u _ ih =>
    intro a b w f g hf hg h
    cases hf with
    | @cons _ m _ a₀ _ f hf h₁ =>
      have h₂ : p + (a₀ + b) = w := by omega
      have e₁ : (((F.spin p m ▷ F.legsObj as) ≫ (F.X p ◁ f) ≫ F.mul h₁) ⊗ₘ g) =
          ((F.spin p m ⊗ₘ f) ⊗ₘ g) ≫ (F.mul h₁ ▷ F.X b) := by
        rw [← tensorHom_id (F.mul h₁), tensorHom_comp_tensorHom, Category.comp_id,
          tensorHom_def _ f, Category.assoc]
      have e : ((F.X p ◁ u) ≫ (α_ _ _ _).inv) ≫
          (((F.spin p m ▷ F.legsObj as) ≫ (F.X p ◁ f) ≫ F.mul h₁) ⊗ₘ g) ≫ F.mul h =
          (F.spin p m ▷ F.legsObj ps) ≫ (F.X p ◁ (u ≫ (f ⊗ₘ g) ≫ F.mul (rfl : a₀ + b = a₀ + b))) ≫
            F.mul h₂ := by
        rw [e₁]
        simp only [Category.assoc]
        rw [F.mul_assoc h₁ h rfl h₂, ← associator_inv_naturality_assoc, Iso.inv_hom_id_assoc,
          tensorHom_def (F.spin p m), Category.assoc, whisker_exchange_assoc]
        simp only [whiskerLeft_comp, Category.assoc]
      exact e ▸ (ih hf hg rfl).cons p m h₂
  | @right p ps as bs u _ ih =>
    intro a b w f g hf hg h
    cases hg with
    | @cons _ n _ b₀ _ g hg h₁ =>
      have h₂ : p + (a + b₀) = w := by omega
      have e₁ : (f ⊗ₘ ((F.spin p n ▷ F.legsObj bs) ≫ (F.X p ◁ g) ≫ F.mul h₁)) =
          (f ⊗ₘ (F.spin p n ⊗ₘ g)) ≫ (F.X a ◁ F.mul h₁) := by
        rw [← id_tensorHom (F.X a), tensorHom_comp_tensorHom, Category.comp_id, tensorHom_def _ g,
          Category.assoc]
      have e : ((F.X p ◁ u) ≫ tensorCrossing _ _ _) ≫
          (f ⊗ₘ ((F.spin p n ▷ F.legsObj bs) ≫ (F.X p ◁ g) ≫ F.mul h₁)) ≫ F.mul h =
          (F.spin p n ▷ F.legsObj ps) ≫ (F.X p ◁ (u ≫ ((f ≫ F.spin a (-p)) ⊗ₘ g) ≫
            F.mul (rfl : a + b₀ = a + b₀))) ≫ F.mul h₂ := by
        rw [e₁]
        simp only [Category.assoc]
        rw [reassoc_of% (tensorCrossing_naturality (F.spin p n) f g).symm,
          F.mul_mul_swap h₁ h rfl h₂]
        have h₃ : ∀ {Y : C}, (α_ (F.X a) (F.X p) Y).inv ≫ (β_ (F.X a) (F.X p)).hom ▷ Y ≫
            (α_ (F.X p) (F.X a) Y).hom = tensorCrossing (F.X a) (F.X p) Y := rfl
        rw [reassoc_of% h₃, tensorCrossing_tensorCrossing_assoc, tensorHom_def (F.spin p n),
          Category.assoc, whisker_exchange_assoc]
        congr 1
        simp only [← whiskerLeft_comp_assoc]
        congr 2
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      exact e ▸ (ih (hf.comp_spin (-p)) hg rfl).cons p n h₂

/-- Splitting a leg into two legs of one connected composite gives one more handle. -/
theorem IsEval.split_self {s i j p : ℤ} (h : i + j = 2) (h' : s + i = p) {ps : List ℤ} {φ}
    (hφ : F.IsEval (p :: j :: ps) φ) :
    F.IsEval (s :: ps) ((F.splitting h h' ▷ F.legsObj ps) ≫ (α_ _ _ _).hom ≫ φ) := by
  obtain ⟨a, v, f, l, hv, hl, hf, rfl⟩ := hφ.exists_head
  cases hf with
  | @cons _ n _ b _ f hf hb =>
    have hw : 2 * (((i - 1, -n - 1) :: l).length : ℤ) + (s + b) = 2 := by
      simp only [List.length_cons]; push_cast; omega
    have h₁ : p + j + b = v := by omega
    have h₂ : 2 + (s + b) = v := by omega
    have hs : 2 + s = p + j := by omega
    have hl' : 2 + (2 * (l.length : ℤ) + (s + b)) = 2 := by omega
    have key : (F.splitting h h' ▷ F.legsObj ps) ≫ (α_ _ _ _).hom ≫
        (F.X p ◁ ((F.spin j n ▷ F.legsObj ps) ≫ (F.X j ◁ f) ≫ F.mul hb)) ≫ F.mul hv ≫
          F.handlesMul l hl ≫ F.counit =
        (F.X s ◁ f) ≫ F.mul rfl ≫ F.handlesMul ((i - 1, -n - 1) :: l) hw ≫ F.counit := by
      simp only [handlesMul, Category.assoc]
      rw [← Category.assoc (F.handlesMul l rfl),
        ← F.leftMul_handlesMul (F.handle (i - 1) (-n - 1)) l h₂ hl rfl hl', Category.assoc,
        ← Category.assoc (F.mul rfl), F.mul_leftMul_fst _ rfl h₂ hs h₁, Category.assoc,
        ← F.splitting_spin_mul h h' rfl n hs, comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc, whiskerLeft_comp]
      rw [reassoc_of% (F.mul_assoc rfl h₁ hb hv), whisker_exchange_assoc,
        associator_naturality_middle_assoc, ← associator_naturality_middle_assoc,
        ← associator_naturality_middle_assoc]
      congr 1
      rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    exact key ▸ hf.isEval_cons _ rfl hw

/-- Splitting a leg into legs of two connected composites joins them. -/
theorem IsEval.split_join {s i j p : ℤ} (h : i + j = 2) (h' : s + i = p) {ps as bs : List ℤ} {u}
    (hu : F.Shuffle ps as bs u) {φ ψ} (hφ : F.IsEval (p :: as) φ) (hψ : F.IsEval (j :: bs) ψ) :
    F.IsEval (s :: ps) ((F.splitting h h' ▷ F.legsObj ps) ≫ (α_ _ _ _).hom ≫
      ((F.X p ◁ ((F.X j ◁ u) ≫ tensorCrossing _ _ _)) ≫ (α_ _ _ _).inv) ≫ (φ ⊗ₘ ψ) ≫
        (λ_ (𝟙_ C)).hom) := by
  obtain ⟨a₀, v, f, l, hv, hl, hf, rfl⟩ := hφ.exists_head
  obtain ⟨b₀, v', g, l', hv', hl', hg, rfl⟩ := hψ.exists_head
  have hp : p + (2 * (l.length : ℤ) + a₀) = 2 := by omega
  have hj : j + (2 * (l'.length : ℤ) + b₀) = 2 := by omega
  rw [← Category.assoc (F.mul hv), ← Category.assoc (F.mul hv'), F.mul_handlesMul l hv hl rfl hp,
    F.mul_handlesMul l' hv' hl' rfl hj]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc]
  set a := 2 * (l.length : ℤ) + a₀
  set b := 2 * (l'.length : ℤ) + b₀
  have hw : s + (a + b) = 2 := by omega
  have nat : (F.X p ◁ tensorCrossing (F.X j) (F.legsObj as) (F.legsObj bs)) ≫ (α_ _ _ _).inv ≫
      (((F.X p ◁ (f ≫ F.handlesMul l rfl)) ≫ F.mul hp ≫ F.counit) ⊗ₘ
        ((F.X j ◁ (g ≫ F.handlesMul l' rfl)) ≫ F.mul hj ≫ F.counit)) =
      (F.X p ◁ (F.X j ◁ ((f ≫ F.handlesMul l rfl) ⊗ₘ (g ≫ F.handlesMul l' rfl)))) ≫
        (F.X p ◁ tensorCrossing (F.X j) (F.X a) (F.X b)) ≫ (α_ _ _ _).inv ≫
          ((F.mul hp ≫ F.counit) ⊗ₘ (F.mul hj ≫ F.counit)) := by
    rw [← tensorHom_comp_tensorHom (F.X p ◁ _), ← id_tensorHom, ← id_tensorHom,
      ← associator_inv_naturality_assoc, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, ← tensorCrossing_naturality,
      id_tensorHom (F.X p), whiskerLeft_comp, Category.assoc, ← id_tensorHom (F.X p)]
  rw [whiskerLeft_comp (F.X p) (F.X j ◁ u)]
  simp only [Category.assoc]
  rw [reassoc_of% nat, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp,
    ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, F.splitting_pairings h h' hp hj rfl hw]
  have hP : F.IsLegsProduct ps (a₀ + b₀)
      (u ≫ ((f ≫ F.spin a₀ (p - s)) ⊗ₘ g) ≫ F.mul rfl) := (hf.comp_spin _).merge hu hg rfl
  have h₁ : a₀ + b = a₀ + b₀ + 2 * (l'.length : ℤ) := by omega
  have hh : 2 * ((l ++ l').length : ℤ) + (a₀ + b₀) = a + b := by
    simp only [List.length_append]; push_cast; omega
  have e : (u ≫ ((f ≫ F.handlesMul l rfl) ⊗ₘ (g ≫ F.handlesMul l' rfl))) ≫
      (F.spin a (p - s) ▷ F.X b) ≫ F.mul rfl =
      (u ≫ ((f ≫ F.spin a₀ (p - s)) ⊗ₘ g) ≫ F.mul rfl) ≫ F.handlesMul (l ++ l') hh := by
    rw [← F.handlesMul_append l l' (v := a₀ + b) (by omega) (by omega) hh]
    simp only [Category.assoc]
    congr 1
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc, ← F.spin_handlesMul,
      Category.comp_id, ← Category.assoc (F.mul (rfl : a₀ + b₀ = a₀ + b₀)),
      F.mul_handlesMul l' rfl (show 2 * (l'.length : ℤ) + (a₀ + b₀) = a₀ + b by omega) rfl rfl,
      Category.assoc, F.mul_handlesMul_fst l rfl (show 2 * (l.length : ℤ) + (a₀ + b) = a + b by
          omega)
        rfl rfl, tensorHom_def' , tensorHom_def']
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc f, whisker_exchange_assoc (F.spin a₀ (p - s))]
  rw [← whiskerLeft_comp_assoc, e, whiskerLeft_comp, Category.assoc,
    ← Category.assoc (_ ◁ F.handlesMul _ _),
    ← F.mul_handlesMul (l ++ l') rfl (show 2 * ((l ++ l').length : ℤ) + (s + (a₀ + b₀)) = 2 by
        omega) hh hw,
    Category.assoc]
  exact hP.isEval_cons _ _ _

end CobordismLow.FramedFrobenius

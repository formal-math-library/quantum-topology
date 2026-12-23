/-
Braids that move nothing on a sphere, acting on the invariants of a product.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.SphereKernel
import Canon.Lemmas.DefectTQFT.RTDefect.StrandTurns
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistBraid
import Canon.Lemmas.Garside.PermBraid

/-!
# Invariants and braids that move nothing on a sphere

The full twist of some neighbouring factors of a product in a ribbon category is the twist of their
product without the twists of the factors.  On morphisms from the unit object to the product of all
factors, the twists of two complementary parts agree.  So a braid that moves nothing on a sphere
only turns the factors there.

## Main definitions

* `DefectTQFT.RTDefect.rowTurns θ V e`: the factor `i` of a product is turned `e i` times.

## Main results

* `DefectTQFT.RTDefect.rowTurns_braidMor`: turns pass through a braid.
* `DefectTQFT.RTDefect.IsPush.comp_braidMor`: braids that move nothing on a sphere act on invariants
  by turns.
-/

open CategoryTheory MonoidalCategory TensorCat Anyon
open Braid (BraidGroup)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The factor in the place `i` of a product is turned `e i` times. -/
private def turns : ∀ (l : List C), (ℕ → ℤ) → (chargeTensor l ⟶ chargeTensor l)
  | [], _ => 𝟙 _
  | a :: l, e => (fullTurns θ (e 0) a).hom ⊗ₘ turns l fun i => e (i + 1)

private theorem turns_zero : ∀ l : List C, turns θ l 0 = 𝟙 _
  | [] => rfl
  | a :: l => by
    show (fullTurns θ 0 a).hom ⊗ₘ turns θ l 0 = 𝟙 (a ⊗ chargeTensor l)
    rw [fullTurns_zero, turns_zero l, Iso.refl_hom, id_tensorHom_id]

private theorem turns_add : ∀ (l : List C) (e e' : ℕ → ℤ),
    turns θ l (e + e') = turns θ l e ≫ turns θ l e'
  | [], _, _ => (Category.comp_id _).symm
  | a :: l, e, e' => by
    refine Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _).symm
    rw [← Iso.trans_hom, ← fullTurns_add, ← turns_add l]
    rfl

private theorem turns_congr : ∀ {l : List C} {e e' : ℕ → ℤ}, (∀ i < l.length, e i = e' i) →
    turns θ l e = turns θ l e'
  | [], _, _, _ => rfl
  | a :: l, e, e', h => by
    show (fullTurns θ (e 0) a).hom ⊗ₘ turns θ l _ = (fullTurns θ (e' 0) a).hom ⊗ₘ turns θ l _
    rw [h 0 (by simp), turns_congr fun i hi => h (i + 1) (by simpa using hi)]

private theorem turns_eqToHom {l l' : List C} (h : l = l') (e : ℕ → ℤ) :
    turns θ l e ≫ eqToHom (congrArg chargeTensor h) =
      eqToHom (congrArg chargeTensor h) ≫ turns θ l' e := by
  subst h
  simp

private theorem turns_append : ∀ (l l' : List C) (e : ℕ → ℤ),
    turns θ (l ++ l') e ≫ (appendIso l l').hom =
      (appendIso l l').hom ≫ (turns θ l e ⊗ₘ turns θ l' fun i => e (i + l.length))
  | [], l', e => by
    show turns θ l' e ≫ (λ_ _).inv = (λ_ _).inv ≫ (𝟙 _ ⊗ₘ turns θ l' e)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  | a :: l, l', e => by
    have h := turns_append l l' fun i => e (i + 1)
    have h2 : (fun i => e (i + l.length + 1)) = fun i => e (i + (a :: l).length) := rfl
    rw [h2] at h
    show ((fullTurns θ (e 0) a).hom ⊗ₘ turns θ (l ++ l') _) ≫ a ◁ (appendIso l l').hom ≫
      (α_ _ _ _).inv = (a ◁ (appendIso l l').hom ≫ (α_ _ _ _).inv) ≫
        (((fullTurns θ (e 0) a).hom ⊗ₘ turns θ l _) ⊗ₘ _)
    rw [Category.assoc, ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, h, Category.comp_id, Category.id_comp]

/-- The strand `i` of a row is turned `e i` times. -/
def rowTurns {n : ℕ} (V : Fin n → C) (e : Fin n → ℤ) : chargeObj V ⟶ chargeObj V :=
  eqToHom (MappingCylinder.orderedTensor_eq_chargeObj V).symm ≫
    orderedTensorHom (fun i => (fullTurns θ (e i) (V i)).hom) ≫
      eqToHom (MappingCylinder.orderedTensor_eq_chargeObj V)

private theorem rowTurns_eq : ∀ {n : ℕ} (V : Fin n → C) (e : ℕ → ℤ),
    rowTurns θ V (fun i => e i) = turns θ (List.ofFn V) e
  | 0, V, e => by
    simp [rowTurns, orderedTensorHom]
    rfl
  | n + 1, V, e => by
    have key : ∀ {a S L T : C} (p : S = L) (q : T = a ⊗ S) (r : T = a ⊗ L) (f : a ⟶ a)
        (g : S ⟶ S), eqToHom q ≫ (f ⊗ₘ g) ≫ eqToHom q.symm =
          eqToHom r ≫ (f ⊗ₘ (eqToHom p.symm ≫ g ≫ eqToHom p)) ≫ eqToHom r.symm := by
      rintro a S _ T rfl q r f g
      simp
    have h := turns_eqToHom θ (List.ofFn_succ (f := V)) e
    have h1 : turns θ (V 0 :: List.ofFn fun i => V i.succ) e =
        (fullTurns θ (e 0) (V 0)).hom ⊗ₘ rowTurns θ (fun i => V i.succ) fun i => e (i + 1) :=
      congrArg _ (rowTurns_eq _ _).symm
    rw [h1, ← eqToIso.hom, ← Iso.eq_comp_inv] at h
    refine Eq.trans ?_ (h.trans (Category.assoc _ _ _)).symm
    exact key (MappingCylinder.orderedTensor_eq_chargeObj _) _
      (congrArg chargeTensor (List.ofFn_succ (f := V))) _ _

private theorem exists_eq_comp_val {n : ℕ} (e : Fin n → ℤ) :
    ∃ e' : ℕ → ℤ, e = fun i : Fin n => e' i :=
  ⟨fun i => if h : i < n then e ⟨i, h⟩ else 0, by simp⟩

theorem rowTurns_zero {n : ℕ} (V : Fin n → C) : rowTurns θ V 0 = 𝟙 _ :=
  (rowTurns_eq θ V 0).trans (turns_zero θ _)

theorem rowTurns_add {n : ℕ} (V : Fin n → C) (e e' : Fin n → ℤ) :
    rowTurns θ V (e + e') = rowTurns θ V e ≫ rowTurns θ V e' := by
  obtain ⟨e, rfl⟩ := exists_eq_comp_val e
  obtain ⟨e', rfl⟩ := exists_eq_comp_val e'
  rw [rowTurns_eq, rowTurns_eq, ← turns_add, ← rowTurns_eq]
  rfl

variable [BraidedCategory C]

/-- The exchange of two neighbours in front of an object. -/
private abbrev cross (a b R : C) : a ⊗ b ⊗ R ⟶ b ⊗ a ⊗ R :=
  (α_ a b R).inv ≫ (β_ a b).hom ▷ R ≫ (α_ b a R).hom

private theorem tensorHom_cross {a b R a' b' R' : C} (f : a ⟶ a') (g : b ⟶ b') (h : R ⟶ R') :
    (f ⊗ₘ g ⊗ₘ h) ≫ cross a' b' R' = cross a b R ≫ (g ⊗ₘ f ⊗ₘ h) := by
  simp only [cross, Category.assoc]
  rw [associator_inv_naturality_assoc, ← associator_naturality, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, BraidedCategory.braiding_naturality]

private theorem turns_crossAt : ∀ (i : ℕ) (l : List C) (_ : i + 1 < l.length) (e : ℕ → ℤ),
    turns θ l e ≫ (crossAt i l).hom =
      (crossAt i l).hom ≫ turns θ (swapAt i l) (e ∘ Equiv.swap i (i + 1))
  | 0, a :: b :: l, _, e => by
    have h : turns θ (b :: a :: l) (e ∘ Equiv.swap 0 1) =
        (fullTurns θ (e 1) b).hom ⊗ₘ (fullTurns θ (e 0) a).hom ⊗ₘ turns θ l fun i => e (i + 2) := by
      have h2 : (fun i => (e ∘ Equiv.swap 0 1) (i + 2)) = fun i => e (i + 2) :=
        funext fun i => congrArg e (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
      rw [← h2]
      rfl
    refine (tensorHom_cross _ _ _).trans ?_
    exact congrArg (cross a b _ ≫ ·) h.symm
  | i + 1, a :: l, h, e => by
    have h1 : (e ∘ Equiv.swap (i + 1) (i + 1 + 1)) 0 = e 0 :=
      congrArg e (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
    have h2 : (fun j => (e ∘ Equiv.swap (i + 1) (i + 1 + 1)) (j + 1)) =
        (fun j => e (j + 1)) ∘ Equiv.swap i (i + 1) := funext fun j => congrArg e (by
      simp only [Equiv.swap_apply_def, Nat.add_right_cancel_iff]
      split_ifs <;> rfl)
    show ((fullTurns θ (e 0) a).hom ⊗ₘ turns θ l _) ≫ a ◁ (crossAt i l).hom =
      a ◁ (crossAt i l).hom ≫ ((fullTurns θ _ a).hom ⊗ₘ turns θ (swapAt i l) _)
    rw [h1, h2, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, turns_crossAt i l (by simpa using h)]
  | 0, [], h, _ => absurd h (by simp)
  | 0, [_], h, _ => absurd h (by simp)
  | i + 1, [], h, _ => absurd h (by simp)

/-- Turns pass through a braid. -/
theorem rowTurns_braidMor {n : ℕ} (g : BraidGroup n) : ∀ (V W : Fin n → C)
    (h : ∀ i, W (BraidGroup.toPerm n g i) = V i) (e e' : Fin n → ℤ)
    (_ : ∀ i, e' (BraidGroup.toPerm n g i) = e i),
    rowTurns θ V e ≫ braidMor g V W h = braidMor g V W h ≫ rowTurns θ W e' := by
  induction g using BraidGroup.induction_σ with
  | one =>
    intro V W h e e' he
    obtain rfl : W = V := funext fun i => by simpa using h i
    obtain rfl : e' = e := funext fun i => by simpa using he i
    rw [braidMor_one, Category.comp_id, Category.id_comp]
  | gen i =>
    intro V W h e e' he
    obtain ⟨p, hp⟩ := braidMor_σ i V W h
    obtain ⟨e, rfl⟩ := exists_eq_comp_val e
    obtain ⟨e', rfl⟩ := exists_eq_comp_val e'
    have hi : BraidGroup.toPerm n (BraidGroup.σ i) = BraidGroup.adjSwap n i :=
      BraidGroup.lift_σ _ _ _ i
    rw [hp, rowTurns_eq, rowTurns_eq, Category.assoc, ← turns_eqToHom θ p, ← Category.assoc,
      turns_crossAt θ i _ (by simp; omega), Category.assoc]
    congr 2
    refine turns_congr θ fun j hj => ?_
    rw [length_swapAt, List.length_ofFn] at hj
    have h1 : (BraidGroup.adjSwap n i ⟨j, hj⟩).val = Equiv.swap i.val (i + 1) j := by
      simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    have h2 := he (BraidGroup.adjSwap n i ⟨j, hj⟩)
    rw [hi, ← Equiv.Perm.mul_apply, BraidGroup.adjSwap, Equiv.swap_mul_self] at h2
    exact (congrArg e h1.symm).trans h2.symm
  | mul a b ha hb =>
    intro V W h e e' he
    rw [braidMor_mul a b V (fun j => W (BraidGroup.toPerm n a j)) W (by simpa using h) fun i => rfl,
      ← Category.assoc, hb V _ _ e (fun j => e' (BraidGroup.toPerm n a j)) (by simpa using he),
      Category.assoc, ha _ _ _ _ e' fun i => rfl, Category.assoc]
  | inv a ha =>
    intro V W h e e' he
    have h' : ∀ i, V (BraidGroup.toPerm n a i) = W i := fun i => by
      simpa using (h (BraidGroup.toPerm n a i)).symm
    have he' : ∀ i, e (BraidGroup.toPerm n a i) = e' i := fun i => by
      simpa using (he (BraidGroup.toPerm n a i)).symm
    have h1 := ha W V h' e' e he'
    rw [← Category.id_comp (rowTurns θ V e), ← braidMor_inv_comp a W V h' h, Category.assoc,
      Category.assoc, ← reassoc_of% h1, braidMor_comp_inv, Category.comp_id]

/-! ### Full twists -/

/-- A strand runs once round a block of strands in front of an object. -/
private def monodromy (x L R : C) : x ⊗ L ⊗ R ⟶ x ⊗ L ⊗ R :=
  (α_ x L R).inv ≫ ((β_ x L).hom ≫ (β_ L x).hom) ▷ R ≫ (α_ x L R).hom

private theorem monodromy_tensor (x y L R : C) :
    cross x y (L ⊗ R) ≫ y ◁ monodromy x L R ≫ cross y x (L ⊗ R) =
      x ◁ (α_ y L R).inv ≫ monodromy x (y ⊗ L) R ≫ x ◁ (α_ y L R).hom := by
  simp only [cross, monodromy, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom]
  monoidal

@[reassoc]
private theorem whiskerLeft_cross (a b : C) {R R' : C} (h : R ⟶ R') :
    a ◁ b ◁ h ≫ cross a b R' = cross a b R ≫ b ◁ a ◁ h := by
  have := tensorHom_cross (𝟙 a) (𝟙 b) h
  simpa only [id_tensorHom] using this

private theorem monodromy_cons (x y : C) {S L R : C} (φ : S ≅ L ⊗ R) :
    x ◁ (y ◁ φ.hom ≫ (α_ y L R).inv) ≫ monodromy x (y ⊗ L) R ≫ x ◁ ((α_ y L R).hom ≫ y ◁ φ.inv) =
      (cross x y S ≫ y ◁ (x ◁ φ.hom ≫ monodromy x L R ≫ x ◁ φ.inv)) ≫ cross y x S := by
  have h := monodromy_tensor x y L R
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% h, ← whiskerLeft_cross_assoc, whiskerLeft_cross]
  simp only [Category.assoc]

private theorem monodromy_whiskerLeft (x : C) {S L R : C} (φ : S ≅ L ⊗ R) (f : L ⟶ L) :
    (x ◁ φ.hom ≫ (α_ x L R).inv) ≫ ((β_ x L).hom ≫ (β_ L x).hom ≫ x ◁ f) ▷ R ≫
        (α_ x L R).hom ≫ x ◁ φ.inv =
      (x ◁ φ.hom ≫ monodromy x L R ≫ x ◁ φ.inv) ≫ x ◁ (φ.hom ≫ f ▷ R ≫ φ.inv) := by
  simp [monodromy]

private theorem monodromy_unit (x R : C) : monodromy x (𝟙_ C) R = 𝟙 _ := by
  simp [monodromy, braiding_tensorUnit_right, braiding_tensorUnit_left]

/-- The braid in which the strand `0` runs once round the next `k` strands. -/
private def loopRound (N k : ℕ) : BraidGroup N :=
  Garside.ascProd (BraidGroup.σNat N) k * Garside.descProd (BraidGroup.σNat N) k

private theorem σNat_succ (N i : ℕ) : BraidGroup.σNat (N + 1) (i + 1) =
    BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega) (BraidGroup.σNat N i) := by
  by_cases h : i < N - 1
  · rw [BraidGroup.σNat_of_lt h, BraidGroup.σNat_of_lt (show i + 1 < N + 1 - 1 by omega),
      BraidGroup.shiftHom_σ]
    exact congrArg _ (Fin.ext (Nat.add_comm i 1))
  · rw [BraidGroup.σNat_of_le (by omega), BraidGroup.σNat_of_le (by omega), map_one]

private theorem loopRound_succ (N k : ℕ) : loopRound (N + 1) (k + 1) =
    BraidGroup.σNat (N + 1) 0 * (BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega)
      (loopRound N k) * BraidGroup.σNat (N + 1) 0) := by
  have h1 : ∀ k, Garside.ascProd (BraidGroup.σNat (N + 1)) (k + 1) = BraidGroup.σNat (N + 1) 0 *
      BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega)
        (Garside.ascProd (BraidGroup.σNat N) k) := by
    intro k
    induction k with
    | zero => simp [Garside.ascProd]
    | succ k ih =>
      rw [Garside.ascProd_succ, ih, Garside.ascProd_succ, map_mul, σNat_succ, mul_assoc]
  have h2 : ∀ k, Garside.descProd (BraidGroup.σNat (N + 1)) (k + 1) =
      BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega)
        (Garside.descProd (BraidGroup.σNat N) k) * BraidGroup.σNat (N + 1) 0 := by
    intro k
    induction k with
    | zero => simp [Garside.descProd]
    | succ k ih =>
      rw [Garside.descProd_succ, ih, Garside.descProd_succ, map_mul, σNat_succ, mul_assoc]
  rw [loopRound, h1, h2, loopRound, map_mul]
  simp only [mul_assoc]

private theorem acts_loopRound (x : C) : ∀ (l l' : List C) {N : ℕ}
    (h : (x :: (l ++ l')).length = N),
    Acts (loopRound N l.length) ⟨x :: (l ++ l'), h⟩ ⟨x :: (l ++ l'), h⟩
      (x ◁ (appendIso l l').hom ≫ monodromy x (chargeTensor l) (chargeTensor l') ≫
        x ◁ (appendIso l l').inv)
  | [], l', N, h => by
    have h1 : loopRound N ([] : List C).length = 1 := mul_one 1
    have h2 : x ◁ (λ_ _).inv ≫ monodromy x (𝟙_ C) (chargeTensor l') ≫ x ◁ (λ_ _).hom =
        𝟙 (x ⊗ chargeTensor l') := by
      rw [monodromy_unit, Category.id_comp, whiskerLeft_inv_hom]
    rw [h1]
    exact (congrArg (Acts 1 _ _) h2).mpr (Acts.one _)
  | y :: l, l', 0, h => absurd h (by simp)
  | y :: l, l', N + 1, h => by
    have hN : (x :: (l ++ l')).length = N := by simpa using h
    have h0 : 0 < N + 1 - 1 := by simp at hN; omega
    have h1 := acts_σ ⟨0, h0⟩ ⟨x :: y :: (l ++ l'), h⟩
    have h2 := (acts_loopRound x l l' hN).cons y
    have h3 := acts_σ ⟨0, h0⟩ ⟨y :: x :: (l ++ l'), by simpa using h⟩
    rw [← BraidGroup.σNat_of_lt h0] at h1 h3
    have h4 := (h1.mul h2).mul h3
    rw [List.length_cons, loopRound_succ]
    exact (congrArg (Acts _ _ _) (monodromy_cons x y (appendIso l l'))).mpr h4

/-- The full twist of a block, without the twists of its factors. -/
private def rowTwist (l : List C) : chargeTensor l ≅ chargeTensor l where
  hom := turns θ l (-1) ≫ θ.hom.app _
  inv := θ.inv.app _ ≫ turns θ l 1
  hom_inv_id := by
    have h : turns θ l (-1) ≫ turns θ l 1 = 𝟙 _ := by
      rw [← turns_add, neg_add_cancel, turns_zero]
    simp [h]
  inv_hom_id := by
    have h : turns θ l 1 ≫ turns θ l (-1) = 𝟙 _ := by
      rw [← turns_add, add_neg_cancel, turns_zero]
    simp [reassoc_of% h]

variable {θ}

private theorem rowTwist_cons (hθ : IsTwist θ) (x : C) (l : List C) : (rowTwist θ (x :: l)).hom =
    (β_ x (chargeTensor l)).hom ≫ (β_ (chargeTensor l) x).hom ≫ x ◁ (rowTwist θ l).hom := by
  have h1 : (fullTurns θ (-1) x).hom ≫ θ.hom.app x = 𝟙 x := by
    rw [← Iso.app_hom, ← fullTurns_one, ← Iso.trans_hom, ← fullTurns_add, neg_add_cancel,
      fullTurns_zero, Iso.refl_hom]
  show ((fullTurns θ (-1) x).hom ⊗ₘ turns θ l (-1)) ≫ θ.hom.app (x ⊗ chargeTensor l) = _
  rw [hθ, BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom, h1, id_tensorHom]
  rfl

private theorem fullTwist_succ (N k : ℕ) (h : k ≤ N) :
    Garside.fullTwist (BraidGroup.σNat (N + 1)) 0 k =
      BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega)
        (Garside.fullTwist (BraidGroup.σNat N) 0 (k - 1)) * loopRound (N + 1) k := by
  cases k with
  | zero => simp [loopRound, Garside.ascProd, Garside.descProd]
  | succ k =>
    rw [Garside.fullTwist_zero_left, (Braid.artinFamily_σNat (N + 1)).halfTwist_sq_succ_left h,
      Nat.add_sub_cancel, Garside.fullTwist_zero_left, map_pow, Garside.Perm.map_halfTwist]
    simp only [σNat_succ]
    rfl

private theorem acts_fullTwist (hθ : IsTwist θ) : ∀ (l l' : List C) {N : ℕ}
    (h : (l ++ l').length = N),
    Acts (Garside.fullTwist (BraidGroup.σNat N) 0 (l.length - 1)) ⟨l ++ l', h⟩ ⟨l ++ l', h⟩
      ((appendIso l l').hom ≫ (rowTwist θ l).hom ▷ chargeTensor l' ≫ (appendIso l l').inv)
  | [], l', N, h => by
    have h1 : (λ_ _).inv ≫ (𝟙 _ ≫ θ.hom.app (𝟙_ C)) ▷ chargeTensor l' ≫ (λ_ _).hom = 𝟙 _ := by
      rw [hθ.app_unit]
      simp
    exact (congrArg₂ (fun g f => Acts g _ _ f) (Garside.fullTwist_zero _ _) h1).mpr (Acts.one _)
  | x :: l, l', 0, h => absurd h (by simp)
  | x :: l, l', N + 1, h => by
    have hN : (l ++ l').length = N := by simpa using h
    have h1 := (acts_loopRound x l l' h).mul ((acts_fullTwist hθ l l' hN).cons x)
    rw [← fullTwist_succ N l.length (by simp at hN; omega)] at h1
    refine (congrArg (Acts _ _ _) ?_).mpr h1
    rw [rowTwist_cons hθ]
    exact monodromy_whiskerLeft x (appendIso l l') _

omit [BraidedCategory C] in
private theorem appendIso_nil : ∀ l : List C, (appendIso l []).hom =
    eqToHom (congrArg chargeTensor (List.append_nil l)) ≫ (ρ_ _).inv
  | [] => by
    show (λ_ (𝟙_ C)).inv = eqToHom rfl ≫ (ρ_ (𝟙_ C)).inv
    rw [unitors_inv_equal, eqToHom_refl, Category.id_comp]
  | a :: l => by
    have h : ∀ {S L : C} (e : S = L), a ◁ (eqToHom e ≫ (ρ_ L).inv) ≫ (α_ a L (𝟙_ C)).inv =
        eqToHom (congrArg (a ⊗ ·) e) ≫ (ρ_ (a ⊗ L)).inv := by
      rintro S _ rfl
      simp
    exact (congrArg (fun f => a ◁ f ≫ (α_ a (chargeTensor l) (𝟙_ C)).inv) (appendIso_nil l)).trans
      (h _)

private theorem acts_fullTwist_row (hθ : IsTwist θ) (l : List C) {N : ℕ} (h : l.length = N) :
    Acts (Garside.fullTwist (BraidGroup.σNat N) 0 (l.length - 1)) ⟨l, h⟩ ⟨l, h⟩
      (rowTwist θ l).hom := by
  have key : ∀ {g : BraidGroup N} {l l' : List C} (e : l = l') (h : l.length = N)
      (h' : l'.length = N) (f : chargeTensor l' ⟶ chargeTensor l'), Acts g ⟨l, h⟩ ⟨l, h⟩
        (eqToHom (congrArg chargeTensor e) ≫ f ≫ eqToHom (congrArg chargeTensor e.symm)) →
          Acts g ⟨l', h'⟩ ⟨l', h'⟩ f := by
    rintro g l _ rfl h h' f hf
    simpa using hf
  refine key (List.append_nil l) (by simpa using h) h _ ?_
  refine (congrArg (Acts _ _ _) ?_).mpr (acts_fullTwist hθ l [] (by simpa using h))
  have h1 : ∀ {S L : C} (e : S = L) (φ : S ≅ L ⊗ 𝟙_ C) (_ : φ.hom = eqToHom e ≫ (ρ_ L).inv)
      (f : L ⟶ L), eqToHom e ≫ f ≫ eqToHom e.symm = φ.hom ≫ f ▷ 𝟙_ C ≫ φ.inv := by
    rintro S _ rfl φ hφ f
    rw [← Category.assoc φ.hom, Iso.eq_comp_inv, hφ]
    simp
  exact h1 _ (appendIso l []) (appendIso_nil l) _

private theorem acts_fullTwist_last (hθ : IsTwist θ) : ∀ (l l' : List C) {N : ℕ}
    (h : (l ++ l').length = N),
    Acts (Garside.fullTwist (BraidGroup.σNat N) l.length (l'.length - 1)) ⟨l ++ l', h⟩ ⟨l ++ l', h⟩
      ((appendIso l l').hom ≫ chargeTensor l ◁ (rowTwist θ l').hom ≫ (appendIso l l').inv)
  | [], l', N, h => by
    have h1 : (λ_ _).inv ≫ 𝟙_ C ◁ (rowTwist θ l').hom ≫ (λ_ _).hom = (rowTwist θ l').hom := by
      simp
    exact (congrArg (Acts _ _ _) h1).mpr (acts_fullTwist_row hθ l' h)
  | x :: l, l', 0, h => absurd h (by simp)
  | x :: l, l', N + 1, h => by
    have hN : (l ++ l').length = N := by simpa using h
    have h1 := (acts_fullTwist_last hθ l l' hN).cons x
    have h2 : Garside.fullTwist (BraidGroup.σNat (N + 1)) (x :: l).length (l'.length - 1) =
        BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega)
          (Garside.fullTwist (BraidGroup.σNat N) l.length (l'.length - 1)) := by
      rw [Garside.fullTwist, Garside.fullTwist, map_pow, Garside.Perm.map_halfTwist]
      simp only [← σNat_succ]
      rfl
    rw [h2]
    have h3 : ∀ {S L R : C} (φ : S ≅ L ⊗ R) (f : R ⟶ R), (x ◁ φ.hom ≫ (α_ x L R).inv) ≫
        (x ⊗ L) ◁ f ≫ (α_ x L R).hom ≫ x ◁ φ.inv = x ◁ (φ.hom ≫ L ◁ f ≫ φ.inv) := by
      intro S L R φ f
      simp
    exact (congrArg (Acts _ _ _) (h3 (appendIso l l') _)).mpr h1

variable [RightRigidCategory C]

/-- A ribbon twist passes round a cup. -/
theorem comp_whiskerRight_of_isRibbon (hθ : IsRibbon θ) {X Y : C} (u : 𝟙_ C ⟶ X ⊗ Y) :
    u ≫ θ.hom.app X ▷ Y = u ≫ X ◁ θ.hom.app Y := by
  obtain ⟨f, rfl⟩ : ∃ f : (Xᘁ : C) ⟶ Y, u = η_ X Xᘁ ≫ X ◁ f := by
    refine ⟨(ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y).symm u, ?_⟩
    conv_lhs => rw [← (tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y).apply_symm_apply u]
    simp [tensorLeftHomEquiv, ← unitors_equal]
  have key {X' : C} (η : 𝟙_ C ⟶ X ⊗ X') (f : X' ⟶ Y) (a : X ⟶ X) (a' : X' ⟶ X') (b : Y ⟶ Y)
      (h : η ≫ X ◁ a' = η ≫ a ▷ X') (h' : a' ≫ f = f ≫ b) :
      (η ≫ X ◁ f) ≫ a ▷ Y = (η ≫ X ◁ f) ≫ X ◁ b := by
    rw [Category.assoc, whisker_exchange, ← reassoc_of% h, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h']
  refine key _ f _ (θ.hom.app Xᘁ) _ ?_ (θ.hom.naturality f).symm
  rw [← hθ.2 X]
  exact coevaluation_comp_rightAdjointMate _

private theorem exists_acts_twist (hθ : IsRibbon θ) {N s : ℕ} {m : List C} (h : m.length = N)
    (hs : s ≤ N) :
    ∃ f, Acts ((Garside.fullTwist (BraidGroup.σNat N) 0 (s - 1))⁻¹ *
        Garside.fullTwist (BraidGroup.σNat N) s (N - 1 - s)) ⟨m, h⟩ ⟨m, h⟩ f ∧
      ∀ u : 𝟙_ C ⟶ chargeTensor m, u ≫ f = u ≫ turns θ m fun i => if i < s then 1 else -1 := by
  obtain ⟨l, l', rfl, rfl⟩ : ∃ l l', m = l ++ l' ∧ l.length = s :=
    ⟨m.take s, m.drop s, (List.take_append_drop s m).symm, by simp; omega⟩
  have h1 := acts_fullTwist_last hθ.1 l l' h
  have h2 := Acts.inv (l := ⟨l ++ l', h⟩) (m := ⟨l ++ l', h⟩) (e := appendIso l l' ≪≫
    whiskerRightIso (rowTwist θ l) _ ≪≫ (appendIso l l').symm) (acts_fullTwist hθ.1 l l' h)
  rw [show l'.length - 1 = N - 1 - l.length by simp at h; omega] at h1
  refine ⟨_, h1.mul h2, fun u => ?_⟩
  have h3 := turns_append θ l l' fun i => if i < l.length then 1 else -1
  have h4 : turns θ l (fun i => if i < l.length then 1 else -1) = turns θ l 1 :=
    turns_congr θ fun i hi => if_pos hi
  have h5 : turns θ l' (fun i => if i + l.length < l.length then 1 else -1) = turns θ l' (-1) :=
    turns_congr θ fun i hi => if_neg (by omega)
  rw [h4, h5, ← Iso.eq_comp_inv] at h3
  rw [h3]
  have h6 := comp_whiskerRight_of_isRibbon hθ (u ≫ (appendIso l l').hom)
  have key {S L R : C} (A : S ≅ L ⊗ R) (a : L ≅ L) (b q : R ⟶ R) (p : L ⟶ L) (u : 𝟙_ C ⟶ S)
      (h : (u ≫ A.hom) ≫ a.hom ▷ R = (u ≫ A.hom) ≫ L ◁ b) (hq : q ≫ b = b ≫ q) :
      u ≫ (A.hom ≫ L ◁ (q ≫ b) ≫ A.inv) ≫ A.hom ≫ (a.inv ≫ p) ▷ R ≫ A.inv =
        u ≫ (A.hom ≫ (p ⊗ₘ q)) ≫ A.inv := by
    rw [hq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight] at h ⊢
    rw [← reassoc_of% h, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp, MonoidalCategory.tensorHom_def', Category.assoc]
  refine Eq.trans ?_ (key (appendIso l l') (θ.app (chargeTensor l)) (θ.hom.app (chargeTensor l'))
    (turns θ l' (-1)) (turns θ l 1) u h6 (θ.hom.naturality _))
  congr 2
  exact Category.assoc _ _ _

/-- Braids that move nothing on a sphere act on invariants by turns. -/
theorem IsPush.comp_braidMor (hθ : IsRibbon θ) {n : ℕ} {δ : BraidGroup n} {e : Fin n → ℤ}
    (h : IsPush δ e) (V : Fin n → C) (hV : ∀ i, V (BraidGroup.toPerm n δ i) = V i)
    (u : 𝟙_ C ⟶ chargeObj V) : u ≫ braidMor δ V V hV = u ≫ rowTurns θ V e := by
  refine (IsPush.induction (P := fun δ e => BraidGroup.toPerm n δ = 1 ∧ ∀ (V : Fin n → C)
    (hV : ∀ i, V (BraidGroup.toPerm n δ i) = V i) (u : 𝟙_ C ⟶ chargeObj V),
      u ≫ braidMor δ V V hV = u ≫ rowTurns θ V e) ⟨map_one _, fun V hV u => ?_⟩
    (fun δ δ' e e' h h' => ⟨?_, fun V hV u => ?_⟩) (fun δ e h => ⟨?_, fun V hV u => ?_⟩)
    (fun γ δ e hγ h => ⟨?_, fun V hV u => ?_⟩)
    (fun s hs => ⟨(isPush_twist hs).1, fun V hV u => ?_⟩) h).2 V hV u
  · rw [braidMor_one, rowTurns_zero]
  · rw [map_mul, h.1, h'.1, one_mul]
  · rw [braidMor_mul δ δ' V V V (by simp [h'.1]) (by simp [h.1]), add_comm, rowTurns_add,
      ← Category.assoc, h.2, h'.2, Category.assoc]
  · rw [map_inv, h.1, inv_one]
  · have h1 := h.2 V (by simp [h.1]) (u ≫ braidMor δ⁻¹ V V hV)
    rw [Category.assoc, braidMor_inv_comp, Category.comp_id] at h1
    conv_rhs => rw [h1]
    rw [Category.assoc, ← rowTurns_add, add_neg_cancel, rowTurns_zero, Category.comp_id]
  · rw [map_mul, map_mul, h.1, map_inv, hγ, inv_one, one_mul, one_mul]
  · have h1 : ∀ i, V (BraidGroup.toPerm n γ i) = V i := by simp [hγ]
    have h2 : ∀ i, V (BraidGroup.toPerm n δ i) = V i := by simp [h.1]
    rw [braidMor_mul (γ * δ) γ⁻¹ V V V (by simp [hγ]) (by simp [hγ, h.1]),
      braidMor_mul γ δ V V V h2 h1, ← Category.assoc, ← Category.assoc, h.2, Category.assoc,
      rowTurns_braidMor θ γ V V h1 e e (by simp [hγ]), Category.assoc, braidMor_inv_comp_assoc]
  · obtain ⟨f, hf, hu⟩ := exists_acts_twist hθ (List.length_ofFn (f := V)) hs.le
    obtain ⟨hp, rfl⟩ := hf.braidMor
    rw [hu, ← rowTurns_eq]

end DefectTQFT.RTDefect

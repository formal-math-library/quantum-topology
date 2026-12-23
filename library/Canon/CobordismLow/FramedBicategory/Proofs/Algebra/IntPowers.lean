import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.Basic
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Coherent integral powers of an invertible endomorphism

An endomorphism of an object of a bicategory with a weak inverse has integral powers which
multiply coherently. No zigzag identity is needed: the comparisons are determined by their values
at the exponent zero and by the comparisons with one more factor.

## Main definitions

* `CobordismLow.IntPowers`: powers with associative comparisons.
* `CobordismLow.endWord`: the composite of a word in endomorphisms.

## Main results

* `CobordismLow.IntPowers.exists_of_weakInverse`: every invertible endomorphism has such powers.
* `CobordismLow.IntPowers.exists_slide`: a slide of the first power off a 1-morphism extends to
  multiplicative slides of all powers.
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismLow

variable {B : Type u} [Bicategory.{w, v} B]

/-- Integral powers of an endomorphism of an object, with comparisons which are associative and
unital. -/
structure IntPowers (P : B) where
  /-- The powers. -/
  pow : ℤ → (P ⟶ P)
  /-- Powers add. -/
  add {p q s : ℤ} (h : p + q = s) : pow p ≫ pow q ≅ pow s
  /-- The comparisons are associative. -/
  add_assoc {p q r pq qr s : ℤ} (h₁ : p + q = pq) (h₂ : pq + r = s) (h₃ : q + r = qr)
    (h₄ : p + qr = s) :
    (add h₁).hom ▷ pow r ≫ (add h₂).hom =
      (α_ _ _ _).hom ≫ pow p ◁ (add h₃).hom ≫ (add h₄).hom
  /-- The power zero is the identity. -/
  zero : pow 0 ≅ 𝟙 P
  /-- The power zero is neutral in front. -/
  zero_add (q : ℤ) : (add (Int.zero_add q)).hom = zero.hom ▷ pow q ≫ (λ_ _).hom
  /-- The power zero is neutral behind. -/
  add_zero (q : ℤ) : (add (Int.add_zero q)).hom = pow q ◁ zero.hom ≫ (ρ_ _).hom

/-- The composite of the endomorphisms named by the letters of a word. -/
def endWord {ι : Type*} {P : B} (g : ι → (P ⟶ P)) : List ι → (P ⟶ P)
  | [] => 𝟙 P
  | x :: w => g x ≫ endWord g w

/-- The composite of two words is that of their concatenation. -/
def endWordAppend {ι : Type*} {P : B} (g : ι → (P ⟶ P)) :
    ∀ w w' : List ι, endWord g w ≫ endWord g w' ≅ endWord g (w ++ w')
  | [], w' => λ_ (endWord g w')
  | x :: w, w' => α_ _ _ _ ≪≫ whiskerLeftIso (g x) (endWordAppend g w w')

namespace IntPowers

section Families

variable {a P : B} {f g : P ⟶ P} (i : Canon.WeakInverse f g) {X Y : ℤ → (a ⟶ P)}
  (σ : ∀ {n m : ℤ}, n + 1 = m → (X n ≫ f ≅ X m)) (τ : ∀ {n m : ℤ}, n + 1 = m → (Y n ≫ f ≅ Y m))

include i

/-- Two families of isomorphisms commuting with the steps are equal when they agree at zero. -/
theorem ext_of_step {φ ψ : ∀ n, X n ⟶ Y n}
    (hφ : ∀ {n m : ℤ} (h : n + 1 = m), (σ h).hom ≫ φ m = φ n ▷ f ≫ (τ h).hom)
    (hψ : ∀ {n m : ℤ} (h : n + 1 = m), (σ h).hom ≫ ψ m = ψ n ▷ f ≫ (τ h).hom)
    (h₀ : φ 0 = ψ 0) : ∀ n, φ n = ψ n := by
  have := Canon.HomFunctor.isEquivalence_postcomp a i
  intro n
  induction n using Int.induction_on with
  | zero => exact h₀
  | succ n ih => rw [← cancel_epi (σ (rfl : (n : ℤ) + 1 = _)).hom, hφ, hψ, ih]
  | pred n ih =>
    refine (postcomp a f).map_injective ?_
    change φ _ ▷ f = ψ _ ▷ f
    rw [← cancel_mono (τ (sub_add_cancel (-(n : ℤ)) 1)).hom]
    exact ((hφ _).symm.trans (by rw [ih])).trans (hψ _)

/-- A family of isomorphisms commuting with the steps exists with any value at zero. -/
theorem exists_of_step (e : X 0 ≅ Y 0) :
    ∃ φ : ∀ n, X n ≅ Y n, φ 0 = e ∧
      ∀ {n m : ℤ} (h : n + 1 = m), (σ h).hom ≫ (φ m).hom = (φ n).hom ▷ f ≫ (τ h).hom := by
  have := Canon.HomFunctor.isEquivalence_postcomp a i
  let up : ∀ n : ℕ, X n ≅ Y n := fun n => Nat.rec e
    (fun n φ => (σ (show (n : ℤ) + 1 = (n + 1 : ℕ) from rfl)).symm ≪≫ whiskerRightIso φ f ≪≫
      τ (show (n : ℤ) + 1 = (n + 1 : ℕ) from rfl)) n
  let step : ∀ {n m : ℤ}, n + 1 = m → (X m ≅ Y m) → (X n ≅ Y n) := fun h φ =>
    (postcomp a f).preimageIso (σ h ≪≫ φ ≪≫ (τ h).symm)
  let down : ∀ n : ℕ, X (Int.negSucc n) ≅ Y (Int.negSucc n) := fun n =>
    Nat.rec (motive := fun n => X (Int.negSucc n) ≅ Y (Int.negSucc n))
      (step (show Int.negSucc 0 + 1 = 0 from rfl) e)
      (fun n φ => step (show Int.negSucc (n + 1) + 1 = Int.negSucc n from rfl) φ) n
  have hstep : ∀ {n m : ℤ} (h : n + 1 = m) (φ : X m ≅ Y m),
      (σ h).hom ≫ φ.hom = (step h φ).hom ▷ f ≫ (τ h).hom := by
    intro n m h φ
    have e' : (postcomp a f).map (step h φ).hom = (σ h ≪≫ φ ≪≫ (τ h).symm).hom :=
      (postcomp a f).map_preimage _
    rw [show (step h φ).hom ▷ f = _ from e']
    simp
  refine ⟨fun | .ofNat n => up n | .negSucc n => down n, rfl, ?_⟩
  rintro (n | n) m h
  · obtain rfl : Int.ofNat (n + 1) = m := h
    change (σ _).hom ≫ ((σ _).symm ≪≫ whiskerRightIso (up n) f ≪≫ τ _).hom = _
    simp
  · cases n with
    | zero =>
      obtain rfl : (0 : ℤ) = m := h
      exact hstep _ e
    | succ n =>
      obtain rfl : Int.negSucc n = m := h
      exact hstep _ (down n)

end Families

variable {P : B} {f g : P ⟶ P}

/-- The iterates of an endomorphism, the new factor behind. -/
def iter (f : P ⟶ P) : ℕ → (P ⟶ P)
  | 0 => 𝟙 P
  | n + 1 => iter f n ≫ f

/-- The powers of an endomorphism with an inverse. -/
def powOf (f g : P ⟶ P) : ℤ → (P ⟶ P)
  | .ofNat n => iter f n
  | .negSucc n => iter g (n + 1)

/-- One more factor raises the power by one. -/
def powStep (i : Canon.WeakInverse f g) : ∀ {n m : ℤ}, n + 1 = m → (powOf f g n ≫ f ≅ powOf f g m)
  | .ofNat _, _, h => eqToIso (by subst h; rfl)
  | .negSucc n, _, h => α_ (iter g n) g f ≪≫ whiskerLeftIso _ i.counit ≪≫ ρ_ _ ≪≫
      eqToIso (by subst h; cases n <;> rfl)

/-- An endomorphism with a weak inverse has coherent integral powers. -/
theorem exists_of_weakInverse (i : Canon.WeakInverse f g) :
    ∃ W : IntPowers P, Nonempty (W.pow 1 ≅ f) ∧ Nonempty (W.pow (-1) ≅ g) := by
  obtain ⟨X, σ, z, ⟨one⟩, ⟨negOne⟩⟩ : ∃ (X : ℤ → (P ⟶ P))
      (_ : ∀ {n m : ℤ}, n + 1 = m → (X n ≫ f ≅ X m)) (_ : X 0 ≅ 𝟙 P),
        Nonempty (X 1 ≅ f) ∧ Nonempty (X (-1) ≅ g) :=
    ⟨powOf f g, powStep i, Iso.refl _, ⟨λ_ f⟩, ⟨eqToIso
        (congrArg (powOf f g) (show (-1 : ℤ) = Int.negSucc 0 from rfl)) ≪≫ λ_ g⟩⟩
  let σA : ∀ p : ℤ, ∀ {n m : ℤ}, n + 1 = m → ((X p ≫ X n) ≫ f ≅ X p ≫ X m) :=
    fun p {_ _} h => α_ _ _ _ ≪≫ whiskerLeftIso (X p) (σ h)
  let σB : ∀ p : ℤ, ∀ {n m : ℤ}, n + 1 = m → (X (p + n) ≫ f ≅ X (p + m)) :=
    fun p {_ _} h => σ (by omega)
  choose φ hφ₀ hφ using fun p : ℤ =>
    exists_of_step (X := fun n => X p ≫ X n) (Y := fun n => X (p + n)) i (σA p) (σB p)
      (whiskerLeftIso (X p) z ≪≫ ρ_ (X p) ≪≫ eqToIso (congrArg X (Int.add_zero p).symm))
  let add : ∀ {p q s : ℤ}, p + q = s → (X p ≫ X q ≅ X s) :=
    fun {p q _} h => φ p q ≪≫ eqToIso (congrArg X h)
  -- The step in the second exponent.
  have add_succ : ∀ {p q s q' s' : ℤ} (h : p + q = s) (h' : p + q' = s') (hq : q + 1 = q')
      (hs : s + 1 = s'), X p ◁ (σ hq).hom ≫ (add h').hom =
        (α_ _ _ _).inv ≫ (add h).hom ▷ f ≫ (σ hs).hom := by
    intro p q s q' s' h h' hq hs
    subst h h'
    have e := hφ p hq
    simp only [σA, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] at e
    simp [add, ← Iso.eq_inv_comp] at e ⊢
    exact e
  have add_self_zero : ∀ {p s : ℤ} (h : p + 0 = s), (add h).hom =
      X p ◁ z.hom ≫ (ρ_ (X p)).hom ≫ eqToHom (congrArg X (show p = s by omega)) := by
    intro p s h
    subst h
    simp [add, hφ₀]
  have add_cast : ∀ {p q q' s s' : ℤ} (e : q = q') (e' : s = s') (h : p + q = s)
      (h' : p + q' = s'), X p ◁ eqToHom (congrArg X e) ≫ (add h').hom =
        (add h).hom ≫ eqToHom (congrArg X e') := by
    intro p q q' s s' e e' h h'
    subst e e'
    simp
  refine ⟨{ pow := X
            add := @add
            add_assoc := ?_
            zero := z
            zero_add := ?_
            add_zero := ?_ }, ⟨one⟩, ⟨negOne⟩⟩
  · intro p q r pq qr s h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃
    exact ext_of_step i (X := fun r => (X p ≫ X q) ≫ X r) (Y := fun r => X (p + q + r))
      (fun h => α_ _ _ _ ≪≫ whiskerLeftIso (X p ≫ X q) (σ h)) (σB (p + q))
      (φ := fun r => (add rfl).hom ▷ X r ≫ (add rfl).hom)
      (ψ := fun r => (α_ _ _ _).hom ≫ X p ◁ (add rfl).hom ≫
        (add (show p + (q + r) = p + q + r by omega)).hom)
      (fun {n m} h => by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight]
        rw [whisker_exchange_assoc, add_succ rfl rfl h (show p + q + n + 1 = p + q + m by omega)]
        simp [σB])
      (fun {n m} h => by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight,
          comp_whiskerLeft, Iso.inv_hom_id_assoc]
        rw [← whiskerLeft_comp_assoc, add_succ rfl rfl h (show q + n + 1 = q + m by omega)]
        simp only [whiskerLeft_comp, Category.assoc]
        rw [add_succ (show p + (q + n) = p + q + n by omega) (show p + (q + m) = p + q + m by omega)
            _
          (show p + q + n + 1 = p + q + m by omega)]
        simp [σB])
      (by
        simp only [add_self_zero, whiskerLeft_comp, Category.assoc]
        rw [add_cast (show q = q + 0 by omega) (show p + q = p + q + 0 by omega) rfl
          (show p + (q + 0) = p + q + 0 by omega), ← whisker_exchange_assoc]
        simp)
      r
  · intro q
    exact ext_of_step i (X := fun r => X 0 ≫ X r) (Y := X) (σA 0) σ
      (φ := fun r => (add (Int.zero_add r)).hom) (ψ := fun r => z.hom ▷ X r ≫ (λ_ (X r)).hom)
      (fun {n m} h => by
        simp only [σA, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
        rw [add_succ (Int.zero_add n) (Int.zero_add m) h h]
        simp)
      (fun {n m} h => by
        simp only [σA, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight]
        rw [whisker_exchange_assoc, leftUnitor_naturality]
        simp)
      (by
        rw [add_self_zero (Int.zero_add 0), eqToHom_refl, Category.comp_id, ← cancel_mono z.hom]
        simp only [Category.assoc]
        rw [← leftUnitor_naturality, ← rightUnitor_naturality, ← whisker_exchange_assoc,
          unitors_equal])
      q
  · intro q
    rw [add_self_zero (Int.add_zero q)]
    simp

/-- A slide of the first power off a 1-morphism extends to multiplicative slides of all powers. -/
theorem exists_slide {o : B} (W : IntPowers P) {ev : P ⟶ o} (κ : W.pow 1 ≫ ev ≅ ev) :
    ∃ φ : ∀ n, W.pow n ≫ ev ≅ ev, ∀ {k l m : ℤ} (h : k + l = m),
      (W.add h).hom ▷ ev ≫ (φ m).hom =
        (α_ _ _ _).hom ≫ W.pow k ◁ (φ l).hom ≫ (φ k).hom := by
  let z : W.pow 0 ≫ ev ≅ ev := whiskerRightIso W.zero ev ≪≫ λ_ ev
  let next : ∀ {n m : ℤ}, n + 1 = m → (W.pow n ≫ ev ≅ ev) → (W.pow m ≫ ev ≅ ev) := fun h φ =>
    whiskerRightIso (W.add h).symm ev ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ κ ≪≫ φ
  let prev : ∀ {n m : ℤ}, n + 1 = m → (W.pow m ≫ ev ≅ ev) → (W.pow n ≫ ev ≅ ev) := fun h φ =>
    (whiskerLeftIso _ κ).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (W.add h) ev ≪≫ φ
  let up : ∀ n : ℕ, W.pow n ≫ ev ≅ ev := fun n =>
    Nat.rec (motive := fun n : ℕ => W.pow n ≫ ev ≅ ev) z
      (fun n φ => next (show (n : ℤ) + 1 = (n + 1 : ℕ) from rfl) φ) n
  let down : ∀ n : ℕ, W.pow (Int.negSucc n) ≫ ev ≅ ev := fun n =>
    Nat.rec (motive := fun n => W.pow (Int.negSucc n) ≫ ev ≅ ev)
      (prev (show Int.negSucc 0 + 1 = 0 from rfl) z)
      (fun n φ => prev (show Int.negSucc (n + 1) + 1 = Int.negSucc n from rfl) φ) n
  let φ : ∀ n, W.pow n ≫ ev ≅ ev := fun | .ofNat n => up n | .negSucc n => down n
  have φ_zero : (φ 0).hom = W.zero.hom ▷ ev ≫ (λ_ ev).hom := rfl
  have step : ∀ {n m : ℤ} (h : n + 1 = m), (W.add h).hom ▷ ev ≫ (φ m).hom =
      (α_ _ _ _).hom ≫ W.pow n ◁ κ.hom ≫ (φ n).hom := by
    rintro (n | n) m h
    · obtain rfl : Int.ofNat (n + 1) = m := h
      change _ ≫ (next _ (up n)).hom = _ ≫ _ ≫ (up n).hom
      simp [next]
    · cases n with
      | zero =>
        obtain rfl : (0 : ℤ) = m := h
        change _ = _ ≫ _ ≫ (prev _ z).hom
        simp [prev, φ_zero, z]
      | succ n =>
        obtain rfl : Int.negSucc n = m := h
        change _ ≫ (down n).hom = _ ≫ _ ≫ (prev _ (down n)).hom
        simp [prev]
  -- The statement for the second exponent and for one more are equivalent.
  have shift : ∀ {k l m l' m' : ℤ} (h : k + l = m) (h' : k + l' = m'), l + 1 = l' →
      ((W.add h').hom ▷ ev ≫ (φ m').hom =
          (α_ _ _ _).hom ≫ W.pow k ◁ (φ l').hom ≫ (φ k).hom ↔
        (W.add h).hom ▷ ev ≫ (φ m).hom =
          (α_ _ _ _).hom ≫ W.pow k ◁ (φ l).hom ≫ (φ k).hom) := by
    intro k l m l' m' h h' hl
    have hm : m + 1 = m' := by omega
    let E := (α_ (W.pow k) (W.pow l) (W.pow 1)).hom ▷ ev ≫ (W.pow k ◁ (W.add hl).hom) ▷ ev
    let F := (α_ (W.pow k ≫ W.pow l) (W.pow 1) ev).hom ≫ (W.pow k ≫ W.pow l) ◁ κ.hom
    have left : E ≫ (W.add h').hom ▷ ev ≫ (φ m').hom =
        F ≫ (W.add h).hom ▷ ev ≫ (φ m).hom := by
      calc _ = ((α_ _ _ _).hom ≫ W.pow k ◁ (W.add hl).hom ≫ (W.add h').hom) ▷ ev ≫
            (φ m').hom := by simp [E]
        _ = (W.add h).hom ▷ W.pow 1 ▷ ev ≫ (W.add hm).hom ▷ ev ≫ (φ m').hom := by
            rw [← W.add_assoc h hm hl h', comp_whiskerRight_assoc]
        _ = 𝟙 _ ⊗≫ ((W.add h).hom ▷ (W.pow 1 ≫ ev) ≫ W.pow m ◁ κ.hom) ≫ (φ m).hom := by
            rw [step hm]; bicategory
        _ = _ := by rw [← whisker_exchange]; dsimp [F]; bicategory
    have right : E ≫ (α_ _ _ _).hom ≫ W.pow k ◁ (φ l').hom ≫ (φ k).hom =
        F ≫ (α_ _ _ _).hom ≫ W.pow k ◁ (φ l).hom ≫ (φ k).hom := by
      calc _ = 𝟙 _ ⊗≫ W.pow k ◁ ((W.add hl).hom ▷ ev ≫ (φ l').hom) ≫ (φ k).hom := by
            dsimp [E]; bicategory
        _ = _ := by rw [step hl]; dsimp [F]; bicategory
    constructor <;> intro e
    · rw [← cancel_epi F, ← left, ← right, e]
    · rw [← cancel_epi E, left, right, e]
  refine ⟨φ, fun {k l m} h => ?_⟩
  induction l using Int.induction_on generalizing m with
  | zero =>
    obtain rfl : k = m := by omega
    rw [W.add_zero, φ_zero]
    simp
  | succ n ih => exact (shift rfl h rfl).2 (ih rfl)
  | pred n ih => exact (shift h rfl (by omega)).1 (ih rfl)

end IntPowers

end CobordismLow

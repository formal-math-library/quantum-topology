import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Mathlib.Algebra.BigOperators.Fin

/-!
# Elements of a symmetric ring spectrum with labelled places

The `n` places of an element of level `n` of a symmetric ring spectrum can be labelled by a finite
set `A`, by a bijection `e : A ≃ Fin n`.  Two labelled elements are compared by moving the places;
in this form products are associative, and the unit map is central, without shuffles.
-/

open OnePoint

universe u

noncomputable section

namespace ComplementaryLemmas.RingPlaces

variable (R : SymmetricRingSpectrum.{u}) {A B C : Type*} {a b c k a' b' k' ab bc : ℕ}

/-- The action of a bijection between the places. -/
def move (γ : Fin a ≃ Fin b) (x : R.R a) : R.R b :=
  R.act b ((finCongr (Fin.equiv_iff_eq.1 ⟨γ⟩)).symm.trans γ) (Fin.equiv_iff_eq.1 ⟨γ⟩ ▸ x)

variable {R}

/-- A permutation of the places acts as before. -/
theorem move_perm (γ : Equiv.Perm (Fin a)) (x : R.R a) : move R γ x = R.act a γ x :=
  rfl

/-- The identity moves nothing. -/
theorem move_refl (x : R.R a) : move R (Equiv.refl _) x = x := by
  rw [move_perm]
  exact congrArg (fun f : R.R a ≃ₜ R.R a => f x) (map_one (R.act a))

/-- The places can be moved in two steps. -/
theorem move_trans (γ : Fin a ≃ Fin b) (δ : Fin b ≃ Fin c) (x : R.R a) :
    move R (γ.trans δ) x = move R δ (move R γ x) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨γ⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨δ⟩
  rw [move_perm, move_perm, move_perm]
  exact congrArg (fun f : R.R a ≃ₜ R.R a => f x) (map_mul (R.act a) δ γ)

/-- The labels of the places of a product. -/
def sumLabel (h : a + b = k) (e : A ≃ Fin a) (f : B ≃ Fin b) : A ⊕ B ≃ Fin k :=
  (e.sumCongr f).trans (finSumFinEquiv.trans (finCongr h))

variable (R) in
/-- The element `x` with the labels `e` is the element `x'` with the labels `e'`. -/
def Same (e : A ≃ Fin a) (x : R.R a) (e' : A ≃ Fin b) (x' : R.R b) : Prop :=
  move R (e.symm.trans e') x = x'

/-- Two comparisons in a row. -/
theorem Same.trans {e : A ≃ Fin a} {x : R.R a} {e' : A ≃ Fin b} {x' : R.R b} {e'' : A ≃ Fin c}
    {x'' : R.R c} (h : Same R e x e' x') (h' : Same R e' x' e'' x'') : Same R e x e'' x'' := by
  rw [Same, ← h', ← h, ← move_trans]
  congr 1
  ext i
  simp

/-- Comparison is symmetric. -/
theorem Same.symm {e : A ≃ Fin a} {x : R.R a} {e' : A ≃ Fin b} {x' : R.R b}
    (h : Same R e x e' x') : Same R e' x' e x := by
  rw [Same, ← h, ← move_trans]
  convert move_refl x
  ext i
  simp

/-- Equal elements with equal labels. -/
theorem same_of_eq {e e' : A ≃ Fin a} {x x' : R.R a} (h : ∀ i, e i = e' i) (hx : x = x') :
    Same R e x e' x' := by
  subst hx
  rw [Same, Equiv.ext h, Equiv.symm_trans_self, move_refl]

/-- The labels can be renamed. -/
theorem Same.relabel (θ : B ≃ A) {e : A ≃ Fin a} {x : R.R a} {e' : A ≃ Fin b} {x' : R.R b}
    (h : Same R e x e' x') : Same R (θ.trans e) x (θ.trans e') x' := by
  rw [Same, ← h]
  congr 1
  ext i
  simp

/-- Products of equal labelled elements are equal. -/
theorem Same.mul {e : A ≃ Fin a} {x : R.R a} {e' : A ≃ Fin a'} {x' : R.R a'} {f : B ≃ Fin b}
    {y : R.R b} {f' : B ≃ Fin b'} {y' : R.R b'} (hx : Same R e x e' x') (hy : Same R f y f' y')
    (h : a + b = k) (h' : a' + b' = k') :
    Same R (sumLabel h e f) (R.μ a b k h x y) (sumLabel h' e' f') (R.μ a' b' k' h' x' y') := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e.symm.trans e'⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨f.symm.trans f'⟩
  obtain rfl := h.symm.trans h'
  rw [← hx, ← hy, move_perm, move_perm, R.μ_equivariant, Same, move_perm]
  congr 2
  ext i
  subst h
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [sumLabel, Equiv.Perm.blockSum]

/-- Two comparisons in a row, when the labels in the middle agree. -/
theorem Same.trans' {e : A ≃ Fin a} {x : R.R a} {e' f : A ≃ Fin b} {x' : R.R b} {f' : A ≃ Fin c}
    {x'' : R.R c} (h : Same R e x e' x') (h' : Same R f x' f' x'') (hl : ∀ i, e' i = f i) :
    Same R e x f' x'' := by
  obtain rfl := Equiv.ext hl
  exact h.trans h'

/-- Elements can be compared after renaming the labels. -/
theorem Same.of_relabel (θ : B ≃ A) {e : A ≃ Fin a} {x : R.R a} {e' : A ≃ Fin b} {x' : R.R b}
    {f : B ≃ Fin a} {f' : B ≃ Fin b} (h : Same R f x f' x') (hf : ∀ i, f i = e (θ i))
    (hf' : ∀ i, f' i = e' (θ i)) : Same R e x e' x' := by
  obtain rfl : f = θ.trans e := Equiv.ext hf
  obtain rfl : f' = θ.trans e' := Equiv.ext hf'
  rw [Same, ← h]
  congr 1
  ext i
  simp

/-- Every labelled element is itself. -/
theorem same_refl (e : A ≃ Fin a) (x : R.R a) : Same R e x e x :=
  same_of_eq (fun _ => rfl) rfl

/-- Multiplication is associative, with levels given by any sums. -/
theorem mul_assoc (h₁ : a + b = ab) (h₂ : b + c = bc) (h : ab + c = k) (h' : a + bc = k)
    (x : R.R a) (y : R.R b) (z : R.R c) :
    R.μ ab c k h (R.μ a b ab h₁ x y) z = R.μ a bc k h' x (R.μ b c bc h₂ y z) := by
  subst h₁ h₂ h
  exact R.μ_assoc a b c x y z

/-- Multiplication is associative on labelled elements. -/
theorem same_assoc (h₁ : a + b = ab) (h₂ : b + c = bc) (h : ab + c = k) (h' : a + bc = k)
    (e : A ≃ Fin a) (f : B ≃ Fin b) (g : C ≃ Fin c) (x : R.R a) (y : R.R b) (z : R.R c) :
    Same R (sumLabel h (sumLabel h₁ e f) g) (R.μ ab c k h (R.μ a b ab h₁ x y) z)
      ((Equiv.sumAssoc A B C).trans (sumLabel h' e (sumLabel h₂ f g)))
      (R.μ a bc k h' x (R.μ b c bc h₂ y z)) := by
  refine same_of_eq (fun i => Fin.ext ?_) (mul_assoc h₁ h₂ h h' x y z)
  subst h₁ h₂ h
  rcases i with (i | i) | i
  · rfl
  · rfl
  · exact Nat.add_assoc a b (g i)

/-- An element is central when it commutes with all elements, up to the order of the places. -/
def Central (y : R.R b) : Prop :=
  ∀ ⦃a k : ℕ⦄ (h : a + b = k) (h' : b + a = k) (x : R.R a),
    Same R (sumLabel h (Equiv.refl _) (Equiv.refl _)) (R.μ a b k h x y)
      ((Equiv.sumComm _ _).trans (sumLabel h' (Equiv.refl _) (Equiv.refl _))) (R.μ b a k h' y x)

/-- Central elements commute with all labelled elements. -/
theorem Central.same {y : R.R b} (hy : Central y) (h : a + b = k) (h' : b + a = k)
    (e : A ≃ Fin a) (f : B ≃ Fin b) (x : R.R a) :
    Same R (sumLabel h e f) (R.μ a b k h x y)
      ((Equiv.sumComm A B).trans (sumLabel h' f e)) (R.μ b a k h' y x) := by
  refine ((same_of_eq (fun i => ?_) rfl).trans ((hy h h' x).relabel (e.sumCongr f))).trans'
    (same_refl _ _) fun i => ?_ <;> rcases i with i | i <;> rfl

/-- The product of central elements is central. -/
theorem Central.mul {y : R.R b} {z : R.R c} (hy : Central y) (hz : Central z) (h₀ : b + c = bc) :
    Central (R.μ b c bc h₀ y z) := fun a k h h' x => by
  let e := Equiv.refl (Fin a)
  let f := Equiv.refl (Fin b)
  let g := Equiv.refl (Fin c)
  have s₁ := (same_assoc rfl h₀ (show a + b + c = k by omega) h e f g x y z).symm
  have s₂ := (hy.same rfl (Nat.add_comm b a) e f x).mul (same_refl g z)
    (show a + b + c = k by omega) (show a + b + c = k by omega)
  have s₃ := (same_assoc (Nat.add_comm b a) rfl (show a + b + c = k by omega)
    (show b + (a + c) = k by omega) f e g y x z).relabel ((Equiv.sumComm _ _).sumCongr
      (Equiv.refl _))
  have s₄ := ((same_refl f y).mul (hz.same rfl (Nat.add_comm c a) e g x)
    (show b + (a + c) = k by omega) (show b + (a + c) = k by omega)).relabel
      (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  have s₅ := (same_assoc h₀ (Nat.add_comm c a) h' (show b + (a + c) = k by omega)
    f g e y z x).symm.relabel ((Equiv.sumAssoc _ _ _).trans (Equiv.sumComm _ _))
  refine Same.of_relabel ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr
    (sumLabel h₀ f g))) ((((s₁.trans s₂).trans' s₃ ?_).trans' s₄ ?_).trans' s₅ ?_) ?_ ?_ <;>
    rintro ((i | i) | i) <;> rfl

/-- In a product of four elements a central one can change places with the next. -/
theorem Central.mul_mul_mul_comm {D : Type*} {d cd ac bd : ℕ} {y : R.R b} (hy : Central y)
    (h₁ : a + b = ab) (h₂ : c + d = cd) (h : ab + cd = k) (h₁' : a + c = ac) (h₂' : b + d = bd)
    (h' : ac + bd = k) (e : A ≃ Fin a) (f : B ≃ Fin b) (g : C ≃ Fin c) (l : D ≃ Fin d)
    (x : R.R a) (z : R.R c) (w : R.R d) :
    Same R (sumLabel h (sumLabel h₁ e f) (sumLabel h₂ g l))
      (R.μ ab cd k h (R.μ a b ab h₁ x y) (R.μ c d cd h₂ z w))
      ((Equiv.sumSumSumComm A B C D).trans
        (sumLabel h' (sumLabel h₁' e g) (sumLabel h₂' f l)))
      (R.μ ac bd k h' (R.μ a c ac h₁' x z) (R.μ b d bd h₂' y w)) := by
  have k₁ : a + (b + cd) = k := by omega
  let θ : (A ⊕ B) ⊕ (C ⊕ D) ≃ A ⊕ ((B ⊕ C) ⊕ D) := (Equiv.sumAssoc A B (C ⊕ D)).trans
    ((Equiv.refl A).sumCongr (Equiv.sumAssoc B C D).symm)
  let θ' : (A ⊕ B) ⊕ (C ⊕ D) ≃ A ⊕ ((C ⊕ B) ⊕ D) := θ.trans
    ((Equiv.refl A).sumCongr ((Equiv.sumComm B C).sumCongr (Equiv.refl D)))
  have s₁ := same_assoc h₁ rfl h k₁ e f (sumLabel h₂ g l) x y (R.μ c d cd h₂ z w)
  have s₂ := ((same_refl e x).mul (same_assoc rfl h₂ (show b + c + d = b + cd by omega) rfl
    f g l y z w).symm k₁ k₁).relabel θ
  have s₃ := ((same_refl e x).mul ((hy.same (Nat.add_comm c b) rfl g f z).symm.mul (same_refl l w)
    (show b + c + d = b + cd by omega) (show b + c + d = b + cd by omega)) k₁ k₁).relabel θ'
  have s₄ := ((same_refl e x).mul (same_assoc (Nat.add_comm c b) h₂'
    (show b + c + d = b + cd by omega) (show c + bd = b + cd by omega) g f l z y w) k₁ k₁).relabel
      θ'
  have s₅ := (same_assoc h₁' (show c + bd = b + cd by omega) h' k₁ e g (sumLabel h₂' f l) x z
    (R.μ b d bd h₂' y w)).symm.relabel (Equiv.sumSumSumComm A B C D)
  refine (((s₁.trans' s₂ ?_).trans' s₃ ?_).trans' s₄ ?_).trans' s₅ ?_ <;>
    rintro ((i | i) | (i | i)) <;> rfl

end ComplementaryLemmas.RingPlaces

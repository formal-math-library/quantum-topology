import Canon.Lemmas.ClassicalLanglands.Koszul.Variables
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.Abel

/-!
# Untwisting the variables of a polynomial object

For commuting endomorphisms `η_i` of `M`, the map sending `x^a ⊗ m` to `(x + η)^a m` is an
automorphism of the polynomial object `M[x₀, …, x_{n-1}]`, with inverse the same map for `-η`.
For the flat connection of the universal line bundle with connection on an abelian variety, whose
covariant derivatives are `ξ_i + η_i` in the coordinates `ξ_i` of the fibre, it identifies
`D ⊗ P` with the pushforward of the universal bundle.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section Monomial

variable {X : C} {n : ℕ}

/-- The monomial of exponent `a` in the endomorphisms `g`. -/
def endMonomial (g : Fin n → End X) (a : Fin n → ℕ) : End X :=
  (List.ofFn fun i => g i ^ a i).prod

/-- The monomial of exponent zero is the identity. -/
@[simp]
theorem endMonomial_zero (g : Fin n → End X) : endMonomial g 0 = 1 := by
  simp only [endMonomial, Pi.zero_apply, pow_zero, List.ofFn_const, List.prod_replicate, one_pow]

/-- The monomial in commuting endomorphisms takes adding `e_i` to composing with the `i`th. -/
theorem endMonomial_add_single : ∀ {n : ℕ} (g : Fin n → End X) (_ : ∀ i j, Commute (g i) (g j))
    (a : Fin n → ℕ) (i : Fin n),
    endMonomial g (a + Pi.single i 1) = g i * endMonomial g a := by
  intro n
  induction n with
  | zero => exact fun _ _ _ i => i.elim0
  | succ n ih =>
    intro g hg a i
    simp only [endMonomial, List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pow_succ']
    · have h := ih (fun k => g k.succ) (fun k l => hg k.succ l.succ) (fun k => a k.succ) j
      simp only [endMonomial] at h
      have e : ∀ k : Fin n, (Pi.single j.succ 1 : Fin (n + 1) → ℕ) k.succ =
          (Pi.single j 1 : Fin n → ℕ) k := fun k => by simp [Pi.single_apply, Fin.succ_inj]
      simp only [Pi.add_apply, e, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, add_zero] at h ⊢
      rw [h, ← mul_assoc, ← mul_assoc, ((hg 0 j.succ).pow_left (a 0)).eq]

end Monomial

variable [Preadditive C] {M : C} {n : ℕ} [HasCoproductsOfShape (Fin n → ℕ) C]

/-- An endomorphism of `M` acting on every coefficient of a polynomial object. -/
def polyCoeff (θ : M ⟶ M) : polyObj M n ⟶ polyObj M n :=
  Sigma.desc fun a => θ ≫ Sigma.ι (fun _ : Fin n → ℕ => M) a

omit [Preadditive C] in
/-- Acting on coefficients is computed summand by summand. -/
@[reassoc (attr := simp)]
theorem ι_polyCoeff (θ : M ⟶ M) (a : Fin n → ℕ) :
    Sigma.ι (fun _ : Fin n → ℕ => M) a ≫ polyCoeff θ =
      θ ≫ Sigma.ι (fun _ : Fin n → ℕ => M) a :=
  Sigma.ι_desc _ _

/-- The twisted variable `x_i + η_i`. -/
def polyTwistVar (η : Fin n → (M ⟶ M)) (i : Fin n) : polyObj M n ⟶ polyObj M n :=
  polyVar M n i + polyCoeff (η i)

/-- Twisted variables of commuting endomorphisms commute. -/
theorem polyTwistVar_comm (η : Fin n → (M ⟶ M)) (hη : ∀ i j, η i ≫ η j = η j ≫ η i)
    (i j : Fin n) : polyTwistVar η i ≫ polyTwistVar η j = polyTwistVar η j ≫ polyTwistVar η i :=
  Sigma.hom_ext _ _ fun a => by
    simp [polyTwistVar, add_right_comm _ (Pi.single i 1), reassoc_of% hη i j]
    abel

/-- An endomorphism commuting with all the `η_i` commutes with the twisted variables when acting
on coefficients. -/
theorem polyTwistVar_polyCoeff (η : Fin n → (M ⟶ M)) (θ : M ⟶ M)
    (hθ : ∀ i, η i ≫ θ = θ ≫ η i) (i : Fin n) :
    polyTwistVar η i ≫ polyCoeff θ = polyCoeff θ ≫ polyTwistVar η i :=
  Sigma.hom_ext _ _ fun a => by simp [polyTwistVar, reassoc_of% hθ i]

variable (η : Fin n → (M ⟶ M))

/-- The map sending the summand of exponent `a` by `(x + η)^a` applied to constants. -/
def untwist : polyObj M n ⟶ polyObj M n :=
  Sigma.desc fun a => Sigma.ι (fun _ : Fin n → ℕ => M) 0 ≫ endMonomial (polyTwistVar η) a

/-- The untwisting map on a summand. -/
@[reassoc]
theorem ι_untwist (a : Fin n → ℕ) :
    Sigma.ι (fun _ : Fin n → ℕ => M) a ≫ untwist η =
      Sigma.ι (fun _ : Fin n → ℕ => M) 0 ≫ endMonomial (polyTwistVar η) a :=
  Sigma.ι_desc _ _

/-- The untwisting map fixes constants. -/
theorem ι_zero_untwist :
    Sigma.ι (fun _ : Fin n → ℕ => M) 0 ≫ untwist η = Sigma.ι (fun _ : Fin n → ℕ => M) 0 := by
  rw [ι_untwist, endMonomial_zero]
  exact Category.comp_id _

variable (hη : ∀ i j, η i ≫ η j = η j ≫ η i)
include hη

/-- The untwisting map takes a variable to the twisted variable. -/
theorem polyVar_untwist (i : Fin n) :
    polyVar M n i ≫ untwist η = untwist η ≫ polyTwistVar η i :=
  Sigma.hom_ext _ _ fun a => by
    rw [ι_polyVar_assoc, ι_untwist, ι_untwist_assoc,
      endMonomial_add_single _ (fun i j => polyTwistVar_comm η hη j i)]
    rfl

omit hη in
/-- An endomorphism commuting with all the `η_i` commutes with untwisting. -/
theorem polyCoeff_untwist (θ : M ⟶ M) (hθ : ∀ i, η i ≫ θ = θ ≫ η i) :
    polyCoeff θ ≫ untwist η = untwist η ≫ polyCoeff θ :=
  Sigma.hom_ext _ _ fun a => by
    have h : Commute (End.of (polyCoeff θ)) (endMonomial (polyTwistVar η) a) :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
        exact (show Commute (End.of (polyCoeff θ)) (polyTwistVar η i) from
          polyTwistVar_polyCoeff η θ hθ i).pow_right _
    have h' : endMonomial (polyTwistVar η) a ≫ polyCoeff θ =
        polyCoeff θ ≫ endMonomial (polyTwistVar η) a := h.eq
    rw [ι_polyCoeff_assoc, ι_untwist, ι_untwist_assoc, h', ι_polyCoeff_assoc]

/-- Untwisting by `η` and then by `-η` is the identity. -/
theorem untwist_untwist_neg : untwist η ≫ untwist (-η) = 𝟙 (polyObj M n) := by
  have hneg : ∀ i j, (-η) i ≫ (-η) j = (-η) j ≫ (-η) i := fun i j => by simp [hη i j]
  have hstep : ∀ i, polyVar M n i ≫ untwist η ≫ untwist (-η) =
      (untwist η ≫ untwist (-η)) ≫ polyVar M n i := fun i => by
    rw [reassoc_of% polyVar_untwist η hη i, polyTwistVar, Preadditive.add_comp,
      polyVar_untwist _ hneg i,
      polyCoeff_untwist (-η) (η i) fun j => by simp [hη j i], ← Preadditive.comp_add,
      Category.assoc]
    congr 2
    exact Sigma.hom_ext _ _ fun a => by simp [polyTwistVar]
  refine Sigma.hom_ext _ _ fun a => ?_
  induction hd : ∑ i, a i generalizing a with
  | zero =>
    obtain rfl : a = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hd) i (Finset.mem_univ i)
    rw [reassoc_of% ι_zero_untwist η, ι_zero_untwist, Category.comp_id]
  | succ d ih =>
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      simp [h] at hd
    have ha : a - Pi.single i 1 + Pi.single i 1 = a := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)
      · simp [hj]
    have hb : ∑ j, (a - Pi.single i 1 : Fin n → ℕ) j = d := by
      have hsum : ∑ j, (a - Pi.single i 1 + Pi.single i 1 : Fin n → ℕ) j = ∑ j, a j := by rw [ha]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single'] at hsum
      omega
    rw [← ha, ← ι_polyVar_assoc, hstep, ← Category.assoc, ih _ hb]
    simp

/-- Untwisting is an isomorphism, with inverse untwisting by the opposite endomorphisms. -/
@[simps]
def untwistIso : polyObj M n ≅ polyObj M n where
  hom := untwist η
  inv := untwist (-η)
  hom_inv_id := untwist_untwist_neg η hη
  inv_hom_id := by
    have h := untwist_untwist_neg (-η) fun i j => by simp [hη i j]
    rwa [neg_neg] at h

end CategoryTheory

end

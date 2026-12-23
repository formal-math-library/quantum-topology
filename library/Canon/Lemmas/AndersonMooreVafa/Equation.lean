import Canon.Lemmas.AndersonMooreVafa.DoubleBraiding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The Anderson–Moore–Vafa equation

Let `C` be a `k`-linear braided monoidal category and `X : I → C` a finite family of pairwise
orthogonal objects with one-dimensional endomorphism spaces such that every `X i ⊗ X j` is a
finite direct sum of members of the family (for instance representatives of the simple objects of
a braided fusion category).  Write `N x y z = dim (X z ⟶ X x ⊗ X y)`.  Suppose `T : I → k` are
non-zero scalars such that the double braiding acts on `X s ⟶ X p ⊗ X q` by `T s / (T p * T q)`
(as the twist scalars of a balanced twist do).  Then, for all `i j m r`,

`(T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
  = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r)`.

This is Theorem 8.18.1 of Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*; the proof
follows the book: the hexagon identities give a factorisation of determinants on
`X r ⟶ (X i ⊗ X j) ⊗ X m`, and each determinant is evaluated on a decomposition of the relevant
tensor product.
-/

namespace AndersonMooreVafa

open CategoryTheory MonoidalCategory BraidedCategory Module

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]

section Twist

variable [MonoidalLinear k C] [BraidedCategory C]

/-- Twist scalars.  Let `θ` be a natural family of endomorphisms with the balancing property
`θ (X ⊗ Y) = β_{X,Y} ≫ β_{Y,X} ≫ (θ X ⊗ θ Y)`.  If `θ` is multiplication by `tP`, `tQ`, `tS` on
`P`, `Q`, `S` and `tP`, `tQ` are non-zero, then the double braiding of `P` and `Q` multiplies
every morphism `S ⟶ P ⊗ Q` by `tS / (tP * tQ)`. -/
theorem comp_braiding_braiding_eq_smul_of_twist
    (θ : ∀ X : C, X ⟶ X) (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f)
    (hbal : ∀ X Y : C, θ (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y))
    {P Q S : C} {tP tQ tS : k} (hP : θ P = tP • 𝟙 P) (hQ : θ Q = tQ • 𝟙 Q) (hS : θ S = tS • 𝟙 S)
    (hP0 : tP ≠ 0) (hQ0 : tQ ≠ 0) (f : S ⟶ P ⊗ Q) :
    f ≫ (β_ P Q).hom ≫ (β_ Q P).hom = (tS / (tP * tQ)) • f := by
  have h1 : f ≫ θ (P ⊗ Q) = tS • f := by
    rw [hnat, hS, Linear.smul_comp, Category.id_comp]
  have h2 : f ≫ θ (P ⊗ Q) = (tP * tQ) • (f ≫ (β_ P Q).hom ≫ (β_ Q P).hom) := by
    rw [hbal, hP, hQ, tensorHom_def]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Category.comp_id, smul_smul,
      mul_comm tQ tP]
  have h3 : (tP * tQ) • (f ≫ (β_ P Q).hom ≫ (β_ Q P).hom) = tS • f := h2.symm.trans h1
  have hne : tP * tQ ≠ 0 := mul_ne_zero hP0 hQ0
  rw [div_eq_inv_mul, ← smul_smul, ← h3, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Twist

section Evaluation

variable {I : Type*} [Fintype I] (X : I → C) [∀ A B : C, Module.Finite k (A ⟶ B)]
  (hS0 : ∀ p q, p ≠ q → finrank k (X p ⟶ X q) = 0) (hS1 : ∀ p, finrank k (X p ⟶ X p) = 1)
  {A : C} {J : Type*} [Fintype J] (s : J → I) (ι : ∀ a, X (s a) ⟶ A) (π : ∀ a, A ⟶ X (s a))
  (hιπ : ∀ a, ι a ≫ π a = 𝟙 (X (s a))) (hιπ' : ∀ a b, a ≠ b → ι a ≫ π b = 0)
  (hπι : ∑ a, π a ≫ ι a = 𝟙 A)

include hS0 hS1 hιπ hιπ' hπι

/-- If `A` is a direct sum of objects `X (s a)`, then
`dim (R ⟶ A ⊗ Y) = ∑ p, dim (X p ⟶ A) * dim (R ⟶ X p ⊗ Y)`. -/
theorem finrank_hom_tensor_right (R Y : C) :
    finrank k (R ⟶ A ⊗ Y) = ∑ p, finrank k (X p ⟶ A) * finrank k (R ⟶ X p ⊗ Y) := by
  rw [finrank_hom_eq_sum (k := k) (R := R) (fun a => ι a ▷ Y) (fun a => π a ▷ Y)
    (fun a => by rw [← comp_whiskerRight, hιπ a, id_whiskerRight])
    (fun a b hab => by
      rw [← comp_whiskerRight, hιπ' a b hab, MonoidalPreadditive.zero_whiskerRight])
    (by simp_rw [← comp_whiskerRight]; rw [← sum_whiskerRight, hπι, id_whiskerRight])]
  exact sum_comp_eq_sum_finrank_mul X hS0 hS1 s ι π hιπ hιπ' hπι
    (fun p => finrank k (R ⟶ X p ⊗ Y))

/-- If `A` is a direct sum of objects `X (s a)`, then
`dim (R ⟶ Y ⊗ A) = ∑ p, dim (X p ⟶ A) * dim (R ⟶ Y ⊗ X p)`. -/
theorem finrank_hom_tensor_left (R Y : C) :
    finrank k (R ⟶ Y ⊗ A) = ∑ p, finrank k (X p ⟶ A) * finrank k (R ⟶ Y ⊗ X p) := by
  rw [finrank_hom_eq_sum (k := k) (R := R) (fun a => Y ◁ ι a) (fun a => Y ◁ π a)
    (fun a => by rw [← whiskerLeft_comp, hιπ a, whiskerLeft_id])
    (fun a b hab => by
      rw [← whiskerLeft_comp, hιπ' a b hab, MonoidalPreadditive.whiskerLeft_zero])
    (by simp_rw [← whiskerLeft_comp]; rw [← whiskerLeft_sum, hπι, whiskerLeft_id])]
  exact sum_comp_eq_sum_finrank_mul X hS0 hS1 s ι π hιπ hιπ' hπι
    (fun p => finrank k (R ⟶ Y ⊗ X p))

/-- If `A` is a direct sum of objects `X (s a)` and `u : A ⟶ A` multiplies every morphism
`X p ⟶ A` by `c p`, then post-composition with `u ▷ Y` on `R ⟶ A ⊗ Y` has determinant
`∏ p, (c p ^ dim (R ⟶ X p ⊗ Y)) ^ dim (X p ⟶ A)`. -/
theorem det_rightComp_whiskerRight [MonoidalLinear k C] (R Y : C) (u : A ⟶ A) (c : I → k)
    (hu : ∀ p (f : X p ⟶ A), f ≫ u = c p • f) :
    LinearMap.det (Linear.rightComp k R (u ▷ Y))
      = ∏ p, (c p ^ finrank k (R ⟶ X p ⊗ Y)) ^ finrank k (X p ⟶ A) := by
  rw [det_rightComp_eq_prod_pow (k := k) (R := R) (fun a => ι a ▷ Y) (fun a => π a ▷ Y)
    (fun a => by rw [← comp_whiskerRight, hιπ a, id_whiskerRight])
    (fun a b hab => by
      rw [← comp_whiskerRight, hιπ' a b hab, MonoidalPreadditive.zero_whiskerRight])
    (by simp_rw [← comp_whiskerRight]; rw [← sum_whiskerRight, hπι, id_whiskerRight])
    (u ▷ Y) (fun a => c (s a))
    (fun a g => by
      rw [← comp_whiskerRight, hu, MonoidalLinear.smul_whiskerRight, Linear.comp_smul])]
  exact prod_comp_eq_prod_pow_finrank X hS0 hS1 s ι π hιπ hιπ' hπι
    (fun p => c p ^ finrank k (R ⟶ X p ⊗ Y))

/-- If `A` is a direct sum of objects `X (s a)` and `u : A ⟶ A` multiplies every morphism
`X p ⟶ A` by `c p`, then post-composition with `Y ◁ u` on `R ⟶ Y ⊗ A` has determinant
`∏ p, (c p ^ dim (R ⟶ Y ⊗ X p)) ^ dim (X p ⟶ A)`. -/
theorem det_rightComp_whiskerLeft [MonoidalLinear k C] (R Y : C) (u : A ⟶ A) (c : I → k)
    (hu : ∀ p (f : X p ⟶ A), f ≫ u = c p • f) :
    LinearMap.det (Linear.rightComp k R (Y ◁ u))
      = ∏ p, (c p ^ finrank k (R ⟶ Y ⊗ X p)) ^ finrank k (X p ⟶ A) := by
  rw [det_rightComp_eq_prod_pow (k := k) (R := R) (fun a => Y ◁ ι a) (fun a => Y ◁ π a)
    (fun a => by rw [← whiskerLeft_comp, hιπ a, whiskerLeft_id])
    (fun a b hab => by
      rw [← whiskerLeft_comp, hιπ' a b hab, MonoidalPreadditive.whiskerLeft_zero])
    (by simp_rw [← whiskerLeft_comp]; rw [← whiskerLeft_sum, hπι, whiskerLeft_id])
    (Y ◁ u) (fun a => c (s a))
    (fun a g => by
      rw [← whiskerLeft_comp, hu, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])]
  exact prod_comp_eq_prod_pow_finrank X hS0 hS1 s ι π hιπ hιπ' hπι
    (fun p => c p ^ finrank k (R ⟶ Y ⊗ X p))

/-- If `A` is a direct sum of objects `X (s a)` and the double braiding of `X p` and `Z`
multiplies every morphism `R ⟶ X p ⊗ Z` by `c p`, then post-composition with the double braiding
of `A` and `Z` on `R ⟶ A ⊗ Z` has determinant
`∏ p, (c p ^ dim (R ⟶ X p ⊗ Z)) ^ dim (X p ⟶ A)`. -/
theorem det_rightComp_braiding_braiding [BraidedCategory C] (R Z : C) (c : I → k)
    (hc : ∀ p (g : R ⟶ X p ⊗ Z), g ≫ (β_ (X p) Z).hom ≫ (β_ Z (X p)).hom = c p • g) :
    LinearMap.det (Linear.rightComp k R ((β_ A Z).hom ≫ (β_ Z A).hom))
      = ∏ p, (c p ^ finrank k (R ⟶ X p ⊗ Z)) ^ finrank k (X p ⟶ A) := by
  rw [det_rightComp_eq_prod_pow (k := k) (R := R) (fun a => ι a ▷ Z) (fun a => π a ▷ Z)
    (fun a => by rw [← comp_whiskerRight, hιπ a, id_whiskerRight])
    (fun a b hab => by
      rw [← comp_whiskerRight, hιπ' a b hab, MonoidalPreadditive.zero_whiskerRight])
    (by simp_rw [← comp_whiskerRight]; rw [← sum_whiskerRight, hπι, id_whiskerRight])
    ((β_ A Z).hom ≫ (β_ Z A).hom) (fun a => c (s a))
    (fun a g => by
      rw [braiding_naturality_left_assoc, braiding_naturality_right, ← Category.assoc,
        ← Category.assoc, Category.assoc g, hc, Linear.smul_comp])]
  exact prod_comp_eq_prod_pow_finrank X hS0 hS1 s ι π hιπ hιπ' hπι
    (fun p => c p ^ finrank k (R ⟶ X p ⊗ Z))

end Evaluation

section Main

variable {I : Type*} [Fintype I] (X : I → C) [MonoidalLinear k C] [BraidedCategory C]
  [∀ A B : C, Module.Finite k (A ⟶ B)]

/-- The determinant identity behind the Anderson–Moore–Vafa equation, in the form in which the
hexagon identities give it: with `N x y z = dim (X z ⟶ X x ⊗ X y)` and the double braiding
acting on `X s ⟶ X p ⊗ X q` by `T s / (T p * T q)`,
`∏ p, (T r / (T p * T m)) ^ (N p m r * N i j p)
  = (∏ p, (T p / (T i * T m)) ^ (N p j r * N i m p)) * ∏ p, (T p / (T m * T j)) ^ (N i p r * N m j p)`
(written with iterated powers). -/
theorem det_identity
    (hS0 : ∀ p q, p ≠ q → finrank k (X p ⟶ X q) = 0) (hS1 : ∀ p, finrank k (X p ⟶ X p) = 1)
    (hss : ∀ i j, ∃ (n : ℕ) (s : Fin n → I) (ι : ∀ a, X (s a) ⟶ X i ⊗ X j)
      (π : ∀ a, X i ⊗ X j ⟶ X (s a)), (∀ a, ι a ≫ π a = 𝟙 (X (s a))) ∧
        (∀ a b, a ≠ b → ι a ≫ π b = 0) ∧ ∑ a, π a ≫ ι a = 𝟙 (X i ⊗ X j))
    (T : I → k)
    (hT : ∀ p q s (f : X s ⟶ X p ⊗ X q),
      f ≫ (β_ (X p) (X q)).hom ≫ (β_ (X q) (X p)).hom = (T s / (T p * T q)) • f)
    (i j m r : I) :
    ∏ p, ((T r / (T p * T m)) ^ finrank k (X r ⟶ X p ⊗ X m)) ^ finrank k (X p ⟶ X i ⊗ X j)
      = (∏ p, ((T p / (T i * T m)) ^ finrank k (X r ⟶ X p ⊗ X j)) ^ finrank k (X p ⟶ X i ⊗ X m))
        * ∏ p, ((T p / (T m * T j)) ^ finrank k (X r ⟶ X i ⊗ X p))
            ^ finrank k (X p ⟶ X m ⊗ X j) := by
  obtain ⟨n₁, s₁, ι₁, π₁, h₁, h₁', h₁''⟩ := hss i j
  obtain ⟨n₂, s₂, ι₂, π₂, h₂, h₂', h₂''⟩ := hss i m
  obtain ⟨n₃, s₃, ι₃, π₃, h₃, h₃', h₃''⟩ := hss m j
  rw [← det_rightComp_braiding_braiding X hS0 hS1 s₁ ι₁ π₁ h₁ h₁' h₁'' (X r) (X m)
      (fun p => T r / (T p * T m)) (fun p g => hT p m r g),
    ← det_rightComp_whiskerRight X hS0 hS1 s₂ ι₂ π₂ h₂ h₂' h₂'' (X r) (X j)
      ((β_ (X i) (X m)).hom ≫ (β_ (X m) (X i)).hom) (fun p => T p / (T i * T m))
      (fun p f => hT i m p f),
    ← det_rightComp_whiskerLeft X hS0 hS1 s₃ ι₃ π₃ h₃ h₃' h₃'' (X r) (X i)
      ((β_ (X m) (X j)).hom ≫ (β_ (X j) (X m)).hom) (fun p => T p / (T m * T j))
      (fun p f => hT m j p f)]
  exact det_rightComp_braiding_braiding_tensor_left (X r) (X i) (X j) (X m)

/-- **The Anderson–Moore–Vafa equation** (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1).
Let `X : I → C` be a finite family of pairwise orthogonal objects with one-dimensional
endomorphism spaces in a `k`-linear braided monoidal category with finite-dimensional Hom
spaces, such that each `X i ⊗ X j` is a finite direct sum of members of the family.  If `T` are
non-zero scalars such that the double braiding multiplies every morphism `X s ⟶ X p ⊗ X q` by
`T s / (T p * T q)`, then, with `N x y z = dim (X z ⟶ X x ⊗ X y)`,
`(T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
  = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r)`. -/
theorem equation
    (hS0 : ∀ p q, p ≠ q → finrank k (X p ⟶ X q) = 0) (hS1 : ∀ p, finrank k (X p ⟶ X p) = 1)
    (hss : ∀ i j, ∃ (n : ℕ) (s : Fin n → I) (ι : ∀ a, X (s a) ⟶ X i ⊗ X j)
      (π : ∀ a, X i ⊗ X j ⟶ X (s a)), (∀ a, ι a ≫ π a = 𝟙 (X (s a))) ∧
        (∀ a b, a ≠ b → ι a ≫ π b = 0) ∧ ∑ a, π a ≫ ι a = 𝟙 (X i ⊗ X j))
    (T : I → k) (hT0 : ∀ p, T p ≠ 0)
    (hT : ∀ p q s (f : X s ⟶ X p ⊗ X q),
      f ≫ (β_ (X p) (X q)).hom ≫ (β_ (X q) (X p)).hom = (T s / (T p * T q)) • f)
    (i j m r : I) :
    (T i * T j * T m * T r)
        ^ (∑ p, finrank k (X p ⟶ X i ⊗ X j) * finrank k (X r ⟶ X p ⊗ X m))
      = ∏ p, T p ^ (finrank k (X p ⟶ X i ⊗ X j) * finrank k (X r ⟶ X p ⊗ X m)
          + finrank k (X p ⟶ X i ⊗ X m) * finrank k (X r ⟶ X j ⊗ X p)
          + finrank k (X p ⟶ X j ⊗ X m) * finrank k (X r ⟶ X i ⊗ X p)) := by
  have H := det_identity X hS0 hS1 hss T hT i j m r
  obtain ⟨n₁, s₁, ι₁, π₁, h₁, h₁', h₁''⟩ := hss i j
  obtain ⟨n₂, s₂, ι₂, π₂, h₂, h₂', h₂''⟩ := hss i m
  obtain ⟨n₃, s₃, ι₃, π₃, h₃, h₃', h₃''⟩ := hss m j
  -- the three exponent functions
  obtain ⟨a, ha⟩ : ∃ a : I → ℕ, ∀ p, a p
      = finrank k (X p ⟶ X i ⊗ X j) * finrank k (X r ⟶ X p ⊗ X m) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : I → ℕ, ∀ p, b p
      = finrank k (X p ⟶ X i ⊗ X m) * finrank k (X r ⟶ X j ⊗ X p) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : I → ℕ, ∀ p, c p
      = finrank k (X p ⟶ X j ⊗ X m) * finrank k (X r ⟶ X i ⊗ X p) := ⟨_, fun _ => rfl⟩
  simp only [← ha, ← hb, ← hc]
  -- symmetry of the multiplicities under the braiding
  have hsym₁ : ∀ p, finrank k (X r ⟶ X p ⊗ X j) = finrank k (X r ⟶ X j ⊗ X p) :=
    fun p => finrank_hom_congr_right (X r) (β_ (X p) (X j))
  have hsym₂ : ∀ p, finrank k (X p ⟶ X m ⊗ X j) = finrank k (X p ⟶ X j ⊗ X m) :=
    fun p => finrank_hom_congr_right (X p) (β_ (X m) (X j))
  -- the three sums of exponents agree
  have hsa : ∑ p, a p = finrank k (X r ⟶ (X i ⊗ X j) ⊗ X m) := by
    rw [finrank_hom_tensor_right X hS0 hS1 s₁ ι₁ π₁ h₁ h₁' h₁'' (X r) (X m)]
    exact Finset.sum_congr rfl fun p _ => ha p
  have hsb : ∑ p, b p = finrank k (X r ⟶ (X i ⊗ X m) ⊗ X j) := by
    rw [finrank_hom_tensor_right X hS0 hS1 s₂ ι₂ π₂ h₂ h₂' h₂'' (X r) (X j)]
    exact Finset.sum_congr rfl fun p _ => by rw [hb, hsym₁]
  have hsc : ∑ p, c p = finrank k (X r ⟶ X i ⊗ (X m ⊗ X j)) := by
    rw [finrank_hom_tensor_left X hS0 hS1 s₃ ι₃ π₃ h₃ h₃' h₃'' (X r) (X i)]
    exact Finset.sum_congr rfl fun p _ => by rw [hc, hsym₂]
  have hab : ∑ p, b p = ∑ p, a p := by
    rw [hsa, hsb]
    exact finrank_hom_congr_right (X r)
      (α_ (X i) (X m) (X j) ≪≫ whiskerLeftIso (X i) (β_ (X m) (X j)) ≪≫ (α_ (X i) (X j) (X m)).symm)
  have hac : ∑ p, c p = ∑ p, a p := by
    rw [← hab, hsb, hsc]
    exact (finrank_hom_congr_right (X r) (α_ (X i) (X m) (X j))).symm
  -- rewrite the determinant identity with the exponents `a`, `b`, `c`
  have H' : ∏ p, (T r / (T p * T m)) ^ a p
      = (∏ p, (T p / (T i * T m)) ^ b p) * ∏ p, (T p / (T m * T j)) ^ c p := by
    have e₁ : ∀ p, ((T r / (T p * T m)) ^ finrank k (X r ⟶ X p ⊗ X m))
        ^ finrank k (X p ⟶ X i ⊗ X j) = (T r / (T p * T m)) ^ a p := fun p => by
      rw [← pow_mul, ha, Nat.mul_comm]
    have e₂ : ∀ p, ((T p / (T i * T m)) ^ finrank k (X r ⟶ X p ⊗ X j))
        ^ finrank k (X p ⟶ X i ⊗ X m) = (T p / (T i * T m)) ^ b p := fun p => by
      rw [← pow_mul, hb, hsym₁, Nat.mul_comm]
    have e₃ : ∀ p, ((T p / (T m * T j)) ^ finrank k (X r ⟶ X i ⊗ X p))
        ^ finrank k (X p ⟶ X m ⊗ X j) = (T p / (T m * T j)) ^ c p := fun p => by
      rw [← pow_mul, hc, hsym₂, Nat.mul_comm]
    simpa only [e₁, e₂, e₃] using H
  -- separate the products
  have hPa : ∏ p, (T r / (T p * T m)) ^ a p = (T r / T m) ^ (∑ p, a p) / ∏ p, T p ^ a p := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← div_pow, div_div, mul_comm]
  have hPb : ∏ p, (T p / (T i * T m)) ^ b p = (∏ p, T p ^ b p) / (T i * T m) ^ (∑ p, a p) := by
    rw [← hab, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p _ => div_pow _ _ _
  have hPc : ∏ p, (T p / (T m * T j)) ^ c p = (∏ p, T p ^ c p) / (T m * T j) ^ (∑ p, a p) := by
    rw [← hac, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p _ => div_pow _ _ _
  rw [hPa, hPb, hPc] at H'
  have hprod : ∏ p, T p ^ (a p + b p + c p)
      = (∏ p, T p ^ a p) * (∏ p, T p ^ b p) * ∏ p, T p ^ c p := by
    simp_rw [pow_add]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hne : ∀ e : I → ℕ, ∏ p, T p ^ e p ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hT0 p)
  have hi := hT0 i
  have hj := hT0 j
  have hm := hT0 m
  have key : (T i * T j * T m * T r) ^ (∑ p, a p)
      = (T r / T m) ^ (∑ p, a p) * (T i * T m) ^ (∑ p, a p) * (T m * T j) ^ (∑ p, a p) := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [hprod, key]
  have hA := hne a
  have h1 : (T i * T m) ^ (∑ p, a p) ≠ 0 := pow_ne_zero _ (mul_ne_zero hi hm)
  have h2 : (T m * T j) ^ (∑ p, a p) ≠ 0 := pow_ne_zero _ (mul_ne_zero hm hj)
  rw [div_eq_iff hA] at H'
  rw [H']
  field_simp

end Main

end AndersonMooreVafa

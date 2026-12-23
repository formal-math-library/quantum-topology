import Canon.Lemmas.Checks.Soergel.CrossingUniqueness
import Canon.Lemmas.FurtherTheory.SingularSoergel.SquareRing
import Canon.Lemmas.Soergel.Singular.SquareInvariants

/-!
# The complexes of a crossing by their form

Over a field the complexes `Soergel.Singular.positiveCrossing` and
`Soergel.Singular.negativeCrossing` are, up to isomorphism, the only complexes of graded bimodules
over `R_{a, b}` and `R_{b, a}` of the forms

`⋯ → M_{i+1}(ab - (i+1)(i+2)) → M_i(ab - i(i+1)) → ⋯` and
`⋯ → M_i(ab - i(i-1)) → M_{i+1}(ab - i(i+1)) → ⋯`

with non-zero differentials, where `M_i` is the tensor product of the rings `R_{i, a-i, b}` and
`R_{i, b-i, a}` of partially symmetric polynomials over `R_{i, a+b-i}`.

## Main results

* `Checks.CrossingForm.exists_iso_positiveCrossing_iff`,
  `Checks.CrossingForm.exists_iso_negativeCrossing_iff`.
-/

open TensorProduct Polynomial Soergel Soergel.Singular Soergel.PartiallySymmetric

noncomputable section

namespace Checks.CrossingForm

attribute [local instance] algebraThreeSymmetric

variable (k : Type) [CommRing k] {a b i m n : ℕ}

/-- What is symmetric in the first `m` variables and in the others is symmetric in the first `i`, in
the following `m - i` and in the others. -/
theorem twoSymmetric_le_three (h : i ≤ m) :
    blockInvariants k (twoBlocks a b m) ≤ blockInvariants k (threeBlocks a b i m) := by
  intro f hf p q hpq
  refine hf p q ?_
  unfold threeBlocks at hpq
  unfold twoBlocks
  split_ifs at hpq ⊢ <;> first | rfl | omega

/-- The generators of the ring `R_{m, n}` of the polynomials that are symmetric in the first `m` and
in the other `n` variables: up to sign the elementary symmetric polynomials of the two blocks. -/
def gen : Fin m ⊕ Fin n → TwoSymmetric k a b m :=
  Sum.elim (fun r => blockSym (twoBlocks a b m) 0 r) fun r => blockSym (twoBlocks a b m) 1 r

/-- The bimodule `M_i`: the tensor product of `R_{i, a-i, b}` and `R_{i, b-i, a}` over
`R_{i, a+b-i}`. -/
def Summand (a b i : ℕ) : Type :=
  ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] ThreeSymmetric k a b i b

instance : CommRing (Summand k a b i) :=
  inferInstanceAs (CommRing (ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] _))

instance : Algebra k (Summand k a b i) :=
  inferInstanceAs (Algebra k (ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] _))

/-- The ring `R_{a, b}` acts on `M_i` from the left through `R_{i, a-i, b}`. -/
def left (h : i ≤ a) (f : TwoSymmetric k a b a) : Summand k a b i :=
  Subalgebra.inclusion (twoSymmetric_le_three k h) f ⊗ₜ 1

/-- The ring `R_{b, a}` acts on `M_i` from the right through `R_{i, b-i, a}`. -/
def right (h : i ≤ b) (g : TwoSymmetric k a b b) : Summand k a b i :=
  1 ⊗ₜ Subalgebra.inclusion (twoSymmetric_le_three k h) g

/-- The part of degree `d` of `M_i`, the variables having degree two. -/
def termPiece (a b i : ℕ) (d : ℤ) : Submodule k (Summand k a b i) :=
  Submodule.span k {t | ∃ (f : ThreeSymmetric k a b i a) (g : ThreeSymmetric k a b i b) (p q : ℤ),
    (f : MvPolynomial (Fin (a + b)) k) ∈ polyPiece k (a + b) p ∧
      (g : MvPolynomial (Fin (a + b)) k) ∈ polyPiece k (a + b) q ∧ p + q = d ∧ f ⊗ₜ g = t}

variable {k}

/-- The product of homogeneous elements of `M_i` is homogeneous. -/
theorem gradedMonoid_termPiece : SetLike.GradedMonoid (termPiece k a b i) where
  one_mem := Submodule.subset_span ⟨1, 1, 0, 0, MvPolynomial.isWeightedHomogeneous_one k _,
    MvPolynomial.isWeightedHomogeneous_one k _, add_zero 0, rfl⟩
  mul_mem d e x y hx hy := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨f, g, p, q, hf, hg, rfl, rfl⟩ := hx
      obtain ⟨f', g', p', q', hf', hg', rfl, rfl⟩ := hy
      refine Submodule.subset_span ⟨f * f', g * g', p + p', q + q', ?_, ?_, by ring,
        (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm⟩
      · exact mul_mem_polyPiece k _ _ _ _ _ hf hf'
      · exact mul_mem_polyPiece k _ _ _ _ _ hg hg'
    | zero_left y hy => rw [zero_mul]; exact zero_mem _
    | zero_right x hx => rw [mul_zero]; exact zero_mem _
    | add_left x y z _ _ _ h h' => rw [add_mul]; exact add_mem h h'
    | add_right x y z _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
    | smul_right r x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

/-- The monic polynomial whose coefficients are the symmetric polynomials of a block is the product
over its variables. -/
theorem map_monicOf_blockSym {N l : ℕ} {c : Fin N → Fin n} {s : Fin n}
    (h : (Finset.univ.filter fun p => c p = s).card = l) :
    (monicOf fun r : Fin l => blockSym (k := k) c s r).map
      (blockInvariants k c).val.toRingHom = blockPoly k c s := by
  rw [map_monicOf]
  exact monicOf_coeff (h ▸ hasTop_blockPoly (fun _ => rfl) s)

/-- The first `m` variables form the first two of the three blocks. -/
theorem blockPoly_three_zero_mul (hi : i ≤ m) :
    blockPoly k (threeBlocks a b i m) 0 * blockPoly k (threeBlocks a b i m) 1 =
      blockPoly k (twoBlocks a b m) 0 := by
  rw [blockPoly, blockPoly, blockPoly, ← Finset.prod_union]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    unfold twoBlocks threeBlocks
    split_ifs <;> simp
    omega
  · exact Finset.disjoint_filter.mpr fun p _ h h' => by simp [h] at h'

/-- The other variables form the last of the three blocks. -/
theorem blockPoly_three_two (hi : i ≤ m) :
    blockPoly k (threeBlocks a b i m) 2 = blockPoly k (twoBlocks a b m) 1 := by
  refine Finset.prod_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
  unfold twoBlocks threeBlocks
  split_ifs <;> simp
  omega

/-- The left variables in terms of the three blocks. -/
theorem leftImage_blockSym (hi : i ≤ m) (hn : m + n = a + b) (x : Fin m ⊕ Fin n) :
    leftImage (monicOf fun r : Fin i => blockSym (threeBlocks a b i m) 0 r)
      (monicOf fun r : Fin (m - i) => blockSym (threeBlocks a b i m) 1 r)
      (monicOf fun r : Fin n => blockSym (threeBlocks a b i m) 2 r) x =
      Subalgebra.inclusion (twoSymmetric_le_three k hi) (gen k x) := by
  have hcard := card_threeBlocks hi (hn ▸ Nat.le_add_right m n : m ≤ a + b)
  have h2 : a + b - m = n := by omega
  apply Subtype.ext
  refine (map_leftImage (blockInvariants k (threeBlocks a b i m)).val.toRingHom _ _ _ x).trans ?_
  rw [map_monicOf_blockSym (l := i) (hcard 0), map_monicOf_blockSym (l := m - i) (hcard 1),
    map_monicOf_blockSym (l := n) ((hcard 2).trans h2), blockPoly_three_two hi]
  cases x with
  | inl r => exact congrArg (coeff · (r : ℕ)) (blockPoly_three_zero_mul hi)
  | inr r => rfl

/-- Maps that agree on the polynomials of three blocks agree on the left variables. -/
theorem apply_leftImage {T : Type*} [CommRing T] (hi : i ≤ m) (hn : m + n = a + b)
    (φ : SquareRing k a b i →+* T) (u : ThreeSymmetric k a b i m →+* T)
    {g₀ : Fin i → SquareGen a b i} {g₁ : Fin (m - i) → SquareGen a b i}
    {g₂ : Fin n → SquareGen a b i}
    (h₀ : ∀ r, φ (Ideal.Quotient.mk _ (MvPolynomial.X (g₀ r))) = u (blockSym _ 0 r))
    (h₁ : ∀ r, φ (Ideal.Quotient.mk _ (MvPolynomial.X (g₁ r))) = u (blockSym _ 1 r))
    (h₂ : ∀ r, φ (Ideal.Quotient.mk _ (MvPolynomial.X (g₂ r))) = u (blockSym _ 2 r))
    (x : Fin m ⊕ Fin n) :
    φ (leftImage (squarePoly k a b i g₀) (squarePoly k a b i g₁) (squarePoly k a b i g₂) x) =
      u (Subalgebra.inclusion (twoSymmetric_le_three k hi) (gen k x)) := by
  rw [← leftImage_blockSym hi hn x, map_leftImage, map_leftImage]
  simp only [squarePoly, map_monicOf, h₀, h₁, h₂]

/-- The symmetric polynomials of a block have the degrees of the coefficients. -/
theorem blockSym_mem {N l : ℕ} {c : Fin N → Fin n} {s : Fin n}
    (h : (Finset.univ.filter fun p => c p = s).card = l) (r : Fin l) :
    (blockSym (k := k) c s r : MvPolynomial (Fin N) k) ∈ polyPiece k N (2 * ((l : ℤ) - r)) := by
  subst h
  exact blockVar_mem_polyPiece (k := k) c (fun _ => rfl) ⟨s, r⟩

/-- Maps that respect the degrees of the symmetric polynomials of three blocks respect degrees. -/
theorem apply_mem_of_three [IsDomain k] {T : Type*} [CommRing T] [Algebra k T]
    {𝒜 : ℤ → Submodule k T} [SetLike.GradedMonoid 𝒜] (hi : i ≤ m) (hn : m + n = a + b)
    (u : ThreeSymmetric k a b i m →ₐ[k] T)
    (h₀ : ∀ r : Fin i, u (blockSym _ 0 r) ∈ 𝒜 (2 * ((i : ℤ) - r)))
    (h₁ : ∀ r : Fin (m - i), u (blockSym _ 1 r) ∈ 𝒜 (2 * (((m - i : ℕ) : ℤ) - r)))
    (h₂ : ∀ r : Fin n, u (blockSym _ 2 r) ∈ 𝒜 (2 * ((n : ℤ) - r)))
    {f : ThreeSymmetric k a b i m} {d : ℤ}
    (hf : (f : MvPolynomial (Fin (a + b)) k) ∈ polyPiece k (a + b) d) : u f ∈ 𝒜 d := by
  obtain rfl : n = a + b - m := by omega
  refine FurtherTheory.SingularSoergel.hom_mem_piece _
    (card_threeBlocks hi (hn ▸ Nat.le_add_right m _ : m ≤ a + b)) (fun s => ?_) hf
  rw [FurtherTheory.SingularSoergel.symmetricPoly, map_monicOf]
  refine isHomogeneousPoly_monicOf k fun r => ?_
  fin_cases s
  · exact h₀ r
  · exact h₁ r
  · exact h₂ r

/-- The symmetric polynomials of three blocks have the same degrees in `M_i`. -/
theorem symm_apply_mem [IsDomain k] {T : Type*} [CommRing T] [Algebra k T] (hi : i ≤ m)
    (hn : m + n = a + b) (E : SquareRing k a b i ≃ₐ[k] T) (u : ThreeSymmetric k a b i m →ₐ[k] T)
    {g₀ : Fin i → SquareGen a b i} {g₁ : Fin (m - i) → SquareGen a b i}
    {g₂ : Fin n → SquareGen a b i} (w₀ : ∀ r, squareWeight a b i (g₀ r) = 2 * ((i : ℤ) - r))
    (w₁ : ∀ r, squareWeight a b i (g₁ r) = 2 * (((m - i : ℕ) : ℤ) - r))
    (w₂ : ∀ r, squareWeight a b i (g₂ r) = 2 * ((n : ℤ) - r))
    (h₀ : ∀ r, E (Ideal.Quotient.mk _ (MvPolynomial.X (g₀ r))) = u (blockSym _ 0 r))
    (h₁ : ∀ r, E (Ideal.Quotient.mk _ (MvPolynomial.X (g₁ r))) = u (blockSym _ 1 r))
    (h₂ : ∀ r, E (Ideal.Quotient.mk _ (MvPolynomial.X (g₂ r))) = u (blockSym _ 2 r))
    {f : ThreeSymmetric k a b i m} {d : ℤ}
    (hf : (f : MvPolynomial (Fin (a + b)) k) ∈ polyPiece k (a + b) d) :
    E.symm (u f) ∈ squarePiece k a b i d := by
  have key : ∀ {γ : SquareGen a b i} {t : T} {d : ℤ}, squareWeight a b i γ = d →
      E (Ideal.Quotient.mk _ (MvPolynomial.X γ)) = t → E.symm t ∈ squarePiece k a b i d :=
    fun hd h => by
      rw [← h, ← hd, E.symm_apply_apply]
      exact gen_mem_squarePiece k a b i _
  exact apply_mem_of_three hi hn ((E.symm : T →ₐ[k] SquareRing k a b i).comp u)
    (fun r => key (w₀ r) (h₀ r)) (fun r => key (w₁ r) (h₁ r)) (fun r => key (w₂ r) (h₂ r)) hf

/-- Maps that respect the degrees of the generators of `M_i` respect degrees. -/
theorem apply_mem_of_gen {T : Type*} [CommRing T] [Algebra k T] {𝒜 : ℤ → Submodule k T}
    [SetLike.GradedMonoid 𝒜] (φ : SquareRing k a b i →ₐ[k] T)
    (h : ∀ γ, φ (Ideal.Quotient.mk _ (MvPolynomial.X γ)) ∈ 𝒜 (squareWeight a b i γ)) {d : ℤ}
    {x : SquareRing k a b i} (hx : x ∈ squarePiece k a b i d) : φ x ∈ 𝒜 d := by
  obtain ⟨f, hf, rfl⟩ := hx
  have h' := AlgHom.congr_fun (MvPolynomial.aeval_unique
    (φ.comp (Ideal.Quotient.mkₐ k (squareIdeal k a b i)))) f
  exact h'.symm ▸ aeval_mem (w := squareWeight a b i) h hf

/-- The common alphabet lies in both factors. -/
theorem blockSym_tmul_one (t : ℕ) :
    (blockSym (threeBlocks a b i a) 0 t ⊗ₜ 1 : Summand k a b i) =
      1 ⊗ₜ blockSym (threeBlocks a b i b) 0 t := by
  have h := Algebra.TensorProduct.tmul_one_eq_one_tmul (A := ThreeSymmetric k a b i a)
    (B := ThreeSymmetric k a b i b) (blockSym (k := k) (twoBlocks a b i) 0 t)
  have h₁ : algebraMap (TwoSymmetric k a b i) (ThreeSymmetric k a b i a) (blockSym _ 0 t) =
    blockSym _ 0 t := inclusion_blockSym_zero k a t
  have h₂ : algebraMap (TwoSymmetric k a b i) (ThreeSymmetric k a b i b) (blockSym _ 0 t) =
    blockSym _ 0 t := inclusion_blockSym_zero k b t
  rwa [h₁, h₂] at h

/-- The left factor of `M_i`. -/
def inl : ThreeSymmetric k a b i a →ₐ[k] Summand k a b i :=
  have : IsScalarTower k (TwoSymmetric k a b i) (ThreeSymmetric k a b i a) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  (Algebra.TensorProduct.includeLeft : ThreeSymmetric k a b i a →ₐ[TwoSymmetric k a b i]
    ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] ThreeSymmetric k a b i b).restrictScalars k

/-- The right factor of `M_i`. -/
def inr : ThreeSymmetric k a b i b →ₐ[k] Summand k a b i :=
  have : IsScalarTower k (TwoSymmetric k a b i) (ThreeSymmetric k a b i a) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (TwoSymmetric k a b i) (ThreeSymmetric k a b i b) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  (Algebra.TensorProduct.includeRight : ThreeSymmetric k a b i b →ₐ[TwoSymmetric k a b i]
    ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] ThreeSymmetric k a b i b).restrictScalars k

/-- The degrees of the left factor. -/
theorem inl_mem {f : ThreeSymmetric k a b i a} {d : ℤ}
    (hf : (f : MvPolynomial (Fin (a + b)) k) ∈ polyPiece k (a + b) d) :
    inl f ∈ termPiece k a b i d :=
  Submodule.subset_span
    ⟨f, 1, d, 0, hf, MvPolynomial.isWeightedHomogeneous_one k _, add_zero d, rfl⟩

/-- The degrees of the right factor. -/
theorem inr_mem {g : ThreeSymmetric k a b i b} {d : ℤ}
    (hg : (g : MvPolynomial (Fin (a + b)) k) ∈ polyPiece k (a + b) d) :
    inr g ∈ termPiece k a b i d :=
  Submodule.subset_span
    ⟨1, g, 0, d, MvPolynomial.isWeightedHomogeneous_one k _, hg, zero_add d, rfl⟩

/-- The model of `M_i` by generators and relations. -/
theorem exists_termEquiv [IsDomain k] (ha : i ≤ a) (hb : i ≤ b) :
    ∃ E : SquareRing k a b i ≃ₐ[k] Summand k a b i,
      (∀ x, E (leftValue k a b i x) = left k ha (gen k x)) ∧
      (∀ x, E (rightValue k a b i x) = right k hb (gen k x)) ∧
      ∀ d m, E m ∈ termPiece k a b i d ↔ m ∈ squarePiece k a b i d := by
  obtain ⟨E, h0, h1, h2, h3, h4⟩ : ∃ E : SquareRing k a b i ≃ₐ[k] Summand k a b i,
    (∀ r : Fin i, E (Ideal.Quotient.mk _ (.X (.common r))) = inl (blockSym _ 0 r)) ∧
    (∀ r : Fin (a - i), E (Ideal.Quotient.mk _ (.X (.leftFirst r))) = inl (blockSym _ 1 r)) ∧
    (∀ r : Fin b, E (Ideal.Quotient.mk _ (.X (.leftSecond r))) = inl (blockSym _ 2 r)) ∧
    (∀ r : Fin (b - i), E (Ideal.Quotient.mk _ (.X (.rightFirst r))) = inr (blockSym _ 1 r)) ∧
    ∀ r : Fin a, E (Ideal.Quotient.mk _ (.X (.rightSecond r))) = inr (blockSym _ 2 r) :=
    SquareRing.exists_algEquiv k ha hb
  have h0' : ∀ r : Fin i, E (Ideal.Quotient.mk _ (.X (.common r))) = inr (blockSym _ 0 r) :=
    fun r => (h0 r).trans (blockSym_tmul_one r)
  have hla := card_threeBlocks ha (Nat.le_add_right a b)
  have hlb := card_threeBlocks hb (Nat.le_add_left b a)
  have h2a : a + b - a = b := Nat.add_sub_cancel_left a b
  have h2b : a + b - b = a := Nat.add_sub_cancel a b
  refine ⟨E, apply_leftImage ha rfl (E : SquareRing k a b i →+* _) inl.toRingHom h0 h1 h2,
    apply_leftImage hb (Nat.add_comm b a) (E : SquareRing k a b i →+* _) inr.toRingHom h0' h3 h4,
    fun d m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · suffices h : termPiece k a b i d ≤ (squarePiece k a b i d).comap E.symm.toLinearMap by
      simpa using h hm
    rw [termPiece, Submodule.span_le]
    rintro _ ⟨f, g, p, q, hf, hg, rfl, rfl⟩
    have hmul : (f ⊗ₜ g : Summand k a b i) = inl f * inr g :=
      ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])).symm
    refine (congrArg (E.symm · ∈ squarePiece k a b i (p + q)) hmul).mpr ?_
    rw [map_mul]
    exact SetLike.GradedMul.mul_mem
      (symm_apply_mem ha rfl E inl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h0 h1 h2 hf)
      (symm_apply_mem hb (Nat.add_comm b a) E inr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        h0' h3 h4 hg)
  · have := gradedMonoid_termPiece (k := k) (a := a) (b := b) (i := i)
    refine apply_mem_of_gen (E : SquareRing k a b i →ₐ[k] Summand k a b i) (fun γ => ?_) hm
    rcases γ with r | r | r | r | r
    · exact (congrArg (· ∈ _) (h0 r)).mpr (inl_mem (blockSym_mem (hla 0) r))
    · exact (congrArg (· ∈ _) (h1 r)).mpr (inl_mem (blockSym_mem (hla 1) r))
    · exact (congrArg (· ∈ _) (h2 r)).mpr (inl_mem (blockSym_mem ((hla 2).trans h2a) r))
    · exact (congrArg (· ∈ _) (h3 r)).mpr (inr_mem (blockSym_mem (hlb 1) r))
    · exact (congrArg (· ∈ _) (h4 r)).mpr (inr_mem (blockSym_mem ((hlb 2).trans h2b) r))

section Terms

variable {σ c : ℤ → ℤ} {C D : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a)}

/-- A complex of graded bimodules over `R_{a, b}` and `R_{b, a}` with the terms `M_i(c i)`, for
`i ≤ min a b`, in the homological degrees `σ i`, along an isomorphism with the sum of the `M_i`. -/
structure HasTerms (C : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a)) (σ c : ℤ → ℤ)
    (e : C.carrier ≃ₗ[k] ∀ i : Fin (min a b + 1), Summand k a b i) : Prop where
  /-- The left variables are the generators of `R_{a, b}`. -/
  xl : ∀ x m i, e (C.xl x m) i = left k (by omega) (gen k x) * e m i
  /-- The right variables are the generators of `R_{b, a}`. -/
  xr : ∀ x m i, e (C.xr x m) i = e m i * right k (by omega) (gen k x)
  /-- The shift `M_i(c i)` has the part of degree `p + c i` of `M_i` in degree `p`. -/
  mem_piece : ∀ p h m, m ∈ C.piece p h ↔ ∀ i : Fin (min a b + 1),
    (h = σ i → e m i ∈ termPiece k a b i (p + c i)) ∧ (h ≠ σ i → e m i = 0)

/-- Two complexes with the same terms are isomorphic but for their differentials. -/
theorem HasTerms.isBimodHom {e : C.carrier ≃ₗ[k] ∀ i : Fin (min a b + 1), Summand k a b i}
    {e' : D.carrier ≃ₗ[k] ∀ i : Fin (min a b + 1), Summand k a b i} (h : HasTerms C σ c e)
    (h' : HasTerms D σ c e') :
    C.IsBimodHom D 0 0 (e.trans e'.symm).toLinearMap where
  xl x m := e'.injective <| funext fun i => by
    rw [h'.xl]
    simp [h.xl]
  xr x m := e'.injective <| funext fun i => by
    rw [h'.xr]
    simp [h.xr]
  mem p q m hm := by
    rw [add_zero, add_zero, h'.mem_piece]
    simpa using (h.mem_piece p q m).mp hm

/-- The terms are carried over by an isomorphism. -/
theorem HasTerms.comp {e : D.carrier ≃ₗ[k] ∀ i : Fin (min a b + 1), Summand k a b i}
    (h : HasTerms D σ c e) {f : C.carrier ≃ₗ[k] D.carrier} (hf : C.IsBimodHom D 0 0 f.toLinearMap) :
    HasTerms C σ c (f.trans e) where
  xl x m i := (congrArg (e · i) (hf.xl x m)).trans (h.xl x _ i)
  xr x m i := (congrArg (e · i) (hf.xr x m)).trans (h.xr x _ i)
  mem_piece p q m := by
    refine Iff.trans ⟨fun hm => ?_, fun hm => ?_⟩ (h.mem_piece p q (f m))
    · simpa using hf.mem p q m hm
    · simpa using (GradedBimoduleComplex.IsBimodHom.symm f hf).mem p q (f m) hm

/-- The crossing complexes have the terms of their source. -/
theorem exists_hasTerms [IsDomain k] (a b : ℕ) :
    ∃ E : ∀ i : Fin (min a b + 1), SquareRing k a b i ≃ₐ[k] Summand k a b i,
      HasTerms (positiveCrossing k a b) (fun i => -i) (fun i => a * b - i * (i + 1))
          (LinearEquiv.piCongrRight fun i => (E i).toLinearEquiv) ∧
        HasTerms (negativeCrossing k a b) (fun i => i) (fun i => a * b - i * (i - 1))
          (LinearEquiv.piCongrRight fun i => (E i).toLinearEquiv) := by
  choose E hl hr hE using fun i : Fin (min a b + 1) =>
    exists_termEquiv (k := k) (a := a) (b := b) (i := i) (by omega) (by omega)
  have hxl : ∀ x (m : CrossingModule k a b) i, E i (leftValue k a b i x * m i) =
      left k (by omega) (gen k x) * E i (m i) := fun x m i => by rw [map_mul, hl]
  have hxr : ∀ x (m : CrossingModule k a b) i, E i (rightValue k a b i x * m i) =
      E i (m i) * right k (by omega) (gen k x) := fun x m i => by rw [map_mul, hr, mul_comm]
  have hmem : ∀ {σ c c' : Fin (min a b + 1) → ℤ} {p h : ℤ} {m : CrossingModule k a b},
      (∀ i, c i = c' i) → (m ∈ crossingPiece k a b σ c p h ↔ ∀ i : Fin (min a b + 1),
        (h = σ i → E i (m i) ∈ termPiece k a b i (p + c' i)) ∧ (h ≠ σ i → E i (m i) = 0)) :=
    fun hc => by
      obtain rfl := funext hc
      simp only [hE, EmbeddingLike.map_eq_zero_iff]
      exact Internal.mem_placedPiece
  exact ⟨E, ⟨hxl, hxr, fun p h m => hmem fun i => by ring⟩,
    ⟨hxl, hxr, fun p h m => hmem fun i => by ring⟩⟩

/-- The complexes isomorphic to one with a differential that its terms determine. -/
theorem exists_iso_iff {P : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a)}
    {e₀ : P.carrier ≃ₗ[k] ∀ i : Fin (min a b + 1), Summand k a b i} (h₀ : HasTerms P σ c e₀)
    {nz : Module.End k (∀ i : Fin (min a b + 1), Summand k a b i) → Prop} (hP : nz (e₀.conj P.d))
    (hD : ∀ D, P.IsBimodHom P 0 1 D → nz (e₀.conj D) → ∃ s : P.carrier ≃ₗ[k] P.carrier,
      P.IsBimodHom P 0 0 s.toLinearMap ∧ ∀ m, s (D m) = P.d (s m)) :
    (∃ f : C.carrier ≃ₗ[k] P.carrier, C.IsBimodHom P 0 0 f.toLinearMap ∧
      ∀ m, f (C.d m) = P.d (f m)) ↔ ∃ e, HasTerms C σ c e ∧ nz (e.conj C.d) := by
  refine ⟨fun ⟨f, hf, hd⟩ => ⟨f.trans e₀, h₀.comp hf, ?_⟩, fun ⟨e, he, hne⟩ => ?_⟩
  · convert hP using 1
    refine LinearMap.ext fun x => ?_
    simp [LinearEquiv.conj_apply, hd]
  · have hg := he.isBimodHom h₀
    have hC : C.IsBimodHom C 0 1 C.d :=
      ⟨C.d_xl_apply, C.d_xr_apply, fun p q m hm => by simpa using C.d_mem p q m hm⟩
    obtain ⟨s, hs, hsd⟩ := hD ((e.trans e₀.symm).conj C.d) ((hg.comp hC).comp hg.symm) (by
      convert hne using 1
      refine LinearMap.ext fun x => ?_
      simp [LinearEquiv.conj_apply])
    exact ⟨(e.trans e₀.symm).trans s, hs.comp hg, fun m => by
      simpa [LinearEquiv.conj_apply] using hsd (e₀.symm (e m))⟩

/-- Multiplication of the terms of a crossing by units. -/
def scaleEquiv (v : Fin (min a b + 1) → kˣ) : CrossingModule k a b ≃ₗ[k] CrossingModule k a b :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (v i)

/-- It is an isomorphism of bimodules. -/
theorem scaleEquiv_mem (v : Fin (min a b + 1) → kˣ) {σ c : Fin (min a b + 1) → ℤ} {p h : ℤ}
    {m : CrossingModule k a b} (hm : m ∈ crossingPiece k a b σ c p h) :
    scaleEquiv v m ∈ crossingPiece k a b σ c (p + 0) (h + 0) := by
  rw [add_zero, add_zero]
  exact Internal.mem_placedPiece.mpr fun i =>
    ⟨fun hi => Submodule.smul_mem _ _ ((Internal.mem_placedPiece.mp hm i).1 hi),
      fun hi => (congrArg (v i • ·) ((Internal.mem_placedPiece.mp hm i).2 hi)).trans (smul_zero _)⟩

/-- It commutes with multiplication. -/
theorem scaleEquiv_crossingMul (v : Fin (min a b + 1) → kˣ)
    (u : ∀ i : Fin (min a b + 1), SquareRing k a b i) (m : CrossingModule k a b) :
    scaleEquiv v (crossingMul k a b u m) = crossingMul k a b u (scaleEquiv v m) :=
  funext fun i => (mul_smul_comm (v i) (u i) (m i)).symm

/-- The image of a differential on single terms. -/
theorem conj_single {E : ∀ i : Fin (min a b + 1), SquareRing k a b i ≃ₐ[k] Summand k a b i}
    (D : Module.End k (CrossingModule k a b)) (i j : Fin (min a b + 1)) (x : Summand k a b i) :
    (LinearEquiv.piCongrRight fun i => (E i).toLinearEquiv).conj D (Pi.single i x) j =
      E j (D (Pi.single i ((E i).symm x)) j) :=
  congrArg (fun m => E j (D m j)) <| funext fun l =>
    Pi.apply_single (fun i => (E i).symm) (fun _ => map_zero _) i x l

end Terms

variable {k : Type} [Field k] {a b : ℕ}
  {C : GradedBimoduleComplex k (pairWeight a b) (pairWeight b a)}

/-- **The complex of a positive crossing is the unique complex of its form**: a complex of graded
bimodules over `R_{a, b}` and `R_{b, a}` is isomorphic to it exactly when it is of the form
`⋯ → M_{i+1}(ab - (i+1)(i+2)) → M_i(ab - i(i+1)) → ⋯ → M_0(ab)` with `M_0` in degree zero and all
differentials non-zero. -/
theorem exists_iso_positiveCrossing_iff :
    (∃ f : C.carrier ≃ₗ[k] (positiveCrossing k a b).carrier,
      C.IsBimodHom (positiveCrossing k a b) 0 0 f.toLinearMap ∧
        ∀ m, f (C.d m) = (positiveCrossing k a b).d (f m)) ↔
    ∃ e : C.carrier ≃ₗ[k] ∀ i : Fin (min a b + 1), Summand k a b i,
      HasTerms C (fun i => -i) (fun i => a * b - i * (i + 1)) e ∧
        ∀ i : Fin (min a b), ∃ m, e (C.d (e.symm (Pi.single i.succ m))) i.castSucc ≠ 0 := by
  obtain ⟨E, h₀, -⟩ := exists_hasTerms (k := k) a b
  refine exists_iso_iff (nz := fun D => ∀ i : Fin (min a b), ∃ m,
    D (Pi.single i.succ m) i.castSucc ≠ 0) h₀ (fun i => ?_) fun D hD hne => ?_
  · refine ⟨1, (conj_single (positiveD k a b) i.succ i.castSucc 1).trans_ne fun h => ?_⟩
    rw [positiveD_castSucc, Pi.single_eq_same, map_one, EmbeddingLike.map_eq_zero_iff] at h
    exact squareDown_one_ne_zero _ _ h
  · obtain ⟨v, hv⟩ := CrossingUniqueness.exists_units_positive hD fun j h => by
      obtain ⟨m, hm⟩ := hne j
      exact hm ((conj_single D j.succ j.castSucc m).trans
        ((congrArg (E j.castSucc) (LinearMap.congr_fun h _)).trans (map_zero _)))
    exact ⟨scaleEquiv v, ⟨fun x => scaleEquiv_crossingMul v _,
      fun x => scaleEquiv_crossingMul v _, fun p q m => scaleEquiv_mem v⟩, LinearMap.congr_fun hv⟩

/-- **The complex of a negative crossing is the unique complex of its form**: a complex of graded
bimodules over `R_{a, b}` and `R_{b, a}` is isomorphic to it exactly when it is of the form
`M_0(ab) → ⋯ → M_i(ab - i(i-1)) → M_{i+1}(ab - (i+1)i) → ⋯` with `M_0` in degree zero and all
differentials non-zero. -/
theorem exists_iso_negativeCrossing_iff :
    (∃ f : C.carrier ≃ₗ[k] (negativeCrossing k a b).carrier,
      C.IsBimodHom (negativeCrossing k a b) 0 0 f.toLinearMap ∧
        ∀ m, f (C.d m) = (negativeCrossing k a b).d (f m)) ↔
    ∃ e : C.carrier ≃ₗ[k] ∀ i : Fin (min a b + 1), Summand k a b i,
      HasTerms C (fun i => i) (fun i => a * b - i * (i - 1)) e ∧
        ∀ i : Fin (min a b), ∃ m, e (C.d (e.symm (Pi.single i.castSucc m))) i.succ ≠ 0 := by
  obtain ⟨E, -, h₀⟩ := exists_hasTerms (k := k) a b
  refine exists_iso_iff (nz := fun D => ∀ i : Fin (min a b), ∃ m,
    D (Pi.single i.castSucc m) i.succ ≠ 0) h₀ (fun i => ?_) fun D hD hne => ?_
  · refine ⟨E i.castSucc ((squarePoly k a b i .common).coeff 0),
      (conj_single (negativeD k a b) i.castSucc i.succ _).trans_ne fun h => ?_⟩
    have := nontrivial_squareRing (k := k) (a := a) (b := b) (i := i + 1) (by omega) (by omega)
    rw [negativeD_succ, Pi.single_eq_same, AlgEquiv.symm_apply_apply,
      EmbeddingLike.map_eq_zero_iff] at h
    exact one_ne_zero ((squareUp_coeff_zero _ _).symm.trans h)
  · obtain ⟨v, hv⟩ := CrossingUniqueness.exists_units_negative hD fun j h => by
      obtain ⟨m, hm⟩ := hne j
      exact hm ((conj_single D j.castSucc j.succ m).trans
        ((congrArg (E j.succ) (LinearMap.congr_fun h _)).trans (map_zero _)))
    exact ⟨scaleEquiv v, ⟨fun x => scaleEquiv_crossingMul v _,
      fun x => scaleEquiv_crossingMul v _, fun p q m => scaleEquiv_mem v⟩, LinearMap.congr_fun hv⟩

end Checks.CrossingForm

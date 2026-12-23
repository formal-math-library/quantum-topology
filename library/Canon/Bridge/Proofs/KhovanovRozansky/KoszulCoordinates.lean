import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulExterior
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Homology

/-!
# Coordinates on tensor products in which they are Koszul factorizations

A tensor product of Koszul factorizations is itself one, on the sets of rows, with the sign rule
that an odd generator anticommutes past the rows after it. This file writes the factorization
made from the two resolutions of a crossing, and tensor products of such, in these coordinates,
and follows maps of one factor through the tensor product.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open scoped TensorProduct

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (koszulDifferential koszulSign)

variable {ι : Type} {n : ℕ}

/-- The coordinates of an element in a basis indexed by sets of rows, with a sign on each. -/
def signedCoordinates {p : MvPolynomial ι ℚ} (M : GradedFactorization ι n p) {N : ℕ}
    (gen : M.Gen ≃ Finset (Fin N)) (twist : Finset (Fin N) → ℕ) :
    M.carrier ≃ₗ[MvPolynomial ι ℚ] (Finset (Fin N) → MvPolynomial ι ℚ) :=
  (M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin N))) gen).trans
    (LinearEquiv.piCongrRight fun S =>
      LinearEquiv.smulOfUnit ((-1 : (MvPolynomial ι ℚ)ˣ) ^ twist S))

/-- The value of the signed coordinates at a set. -/
theorem signedCoordinates_apply {p : MvPolynomial ι ℚ} (M : GradedFactorization ι n p) {N : ℕ}
    (gen : M.Gen ≃ Finset (Fin N)) (twist : Finset (Fin N) → ℕ) (x : M.carrier)
    (S : Finset (Fin N)) :
    signedCoordinates M gen twist x S = (-1) ^ twist S * M.basis.repr x (gen.symm S) := by
  show ((-1 : (MvPolynomial ι ℚ)ˣ) ^ twist S) •
    (M.basis.equiv (Pi.basisFun (MvPolynomial ι ℚ) (Finset (Fin N))) gen x S) = _
  rw [_root_.KhovanovRozansky.Rasmussen.basis_equiv_basisFun_apply, Units.smul_def, smul_eq_mul]
  simp

/-- Coordinates in which a graded factorization is the Koszul factorization of the rows `(a, b)`:
a set of rows stands for a basis element up to sign, of parity its size and of degree `s` plus
the sum of `c` over it. -/
structure KoszulCoord {p : MvPolynomial ι ℚ} (M : GradedFactorization ι n p) {N : ℕ}
    (a b : Fin N → MvPolynomial ι ℚ) (c : Fin N → ℤ) (s : ℤ) where
  /-- the basis element of a set of rows -/
  gen : M.Gen ≃ Finset (Fin N)
  /-- the exponent of the sign of a set of rows -/
  twist : Finset (Fin N) → ℕ
  parity_eq : ∀ g, M.parity g = ((gen g).card : ZMod 2)
  deg_eq : ∀ g, M.deg g = s + ∑ r ∈ gen g, c r
  d_eq : ∀ x, signedCoordinates M gen twist (M.d x) =
    koszulDifferential a b (signedCoordinates M gen twist x)

/-- A sign does not change the degree of a polynomial. -/
theorem hasDegree_sign_mul_iff (q : ℕ) (x : MvPolynomial ι ℚ) (d : ℤ) :
    HasDegree ((-1) ^ q * x) d ↔ HasDegree x d := by
  rcases Nat.even_or_odd q with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow, neg_one_mul]
    exact ⟨fun hx => by simpa using hx.neg, fun hx => hx.neg⟩

namespace KoszulCoord

section Basic

variable {p : MvPolynomial ι ℚ} {M : GradedFactorization ι n p} {N : ℕ}
  {a b : Fin N → MvPolynomial ι ℚ} {c : Fin N → ℤ} {s : ℤ} (C : KoszulCoord M a b c s)

/-- The coordinates of an element. -/
def toLin : M.carrier ≃ₗ[MvPolynomial ι ℚ] (Finset (Fin N) → MvPolynomial ι ℚ) :=
  signedCoordinates M C.gen C.twist

/-- The value of the coordinates at a set. -/
theorem toLin_apply (x : M.carrier) (S : Finset (Fin N)) :
    C.toLin x S = (-1) ^ C.twist S * M.basis.repr x (C.gen.symm S) :=
  signedCoordinates_apply M C.gen C.twist x S

/-- The differential is the Koszul differential. -/
theorem toLin_d (x : M.carrier) : C.toLin (M.d x) = koszulDifferential a b (C.toLin x) :=
  C.d_eq x

/-- The parity operator multiplies the coordinate at a set by the sign of its size. -/
theorem toLin_sign (x : M.carrier) (S : Finset (Fin N)) :
    C.toLin (M.sign x) S = (-1) ^ S.card * C.toLin x S := by
  rw [toLin_apply, toLin_apply, GradedFactorization.repr_sign, C.parity_eq,
    Equiv.apply_symm_apply, mul_left_comm]
  congr 1
  rcases Nat.even_or_odd S.card with h | h
  · rw [h.neg_one_pow, (ZMod.natCast_eq_zero_iff_even).2 h]
    simp [paritySign]
  · rw [h.neg_one_pow, (ZMod.natCast_eq_one_iff_odd).2 h]
    simp [paritySign]

/-- The homogeneous elements, by their coordinates. -/
theorem isHomogeneous_iff (e : ZMod 2) (j : ℤ) (x : M.carrier) :
    M.IsHomogeneous e j x ↔ ∀ S : Finset (Fin N), ((S.card : ZMod 2) ≠ e → C.toLin x S = 0) ∧
      HasDegree (C.toLin x S) (j - s - ∑ r ∈ S, c r) := by
  have key : ∀ (S : Finset (Fin N)) (k : ℤ),
      HasDegree (C.toLin x S) k ↔ HasDegree (M.basis.repr x (C.gen.symm S)) k := fun S k => by
    rw [toLin_apply]
    exact hasDegree_sign_mul_iff _ _ _
  constructor
  · intro h S
    have h' := h (C.gen.symm S)
    rw [C.parity_eq, C.deg_eq, Equiv.apply_symm_apply] at h'
    exact ⟨fun hS => by rw [toLin_apply, h'.1 hS, mul_zero],
      (key S _).2 (h'.2.congr (by ring))⟩
  · intro h g
    obtain ⟨h₁, h₂⟩ := h (C.gen g)
    rw [key, Equiv.symm_apply_apply] at h₂
    rw [C.parity_eq, C.deg_eq]
    refine ⟨fun hg => ?_, h₂.congr (by ring)⟩
    have := h₁ hg
    rw [toLin_apply, Equiv.symm_apply_apply] at this
    rcases Nat.even_or_odd (C.twist (C.gen g)) with e | e <;>
      simpa [e.neg_one_pow] using this

/-- Coordinates of a shifted factorization. -/
def gradingShift (k : ℤ) : KoszulCoord (M.gradingShift k) a b c (s + k) where
  gen := C.gen
  twist := C.twist
  parity_eq := C.parity_eq
  deg_eq g := by
    show M.deg g + k = _
    exact (congrArg (· + k) (C.deg_eq g)).trans (add_right_comm _ _ _)
  d_eq := C.d_eq

/-- The coordinates with the rows renumbered along an equality. -/
def cast {N' : ℕ} (h : N' = N) :
    KoszulCoord M (a ∘ Fin.cast h) (b ∘ Fin.cast h) (c ∘ Fin.cast h) s := by
  subst h
  exact C

/-- The renumbered coordinates take the old values. -/
theorem toLin_cast {N' : ℕ} (h : N' = N) (x : M.carrier) (S : Finset (Fin N')) :
    (C.cast h).toLin x S = C.toLin x (S.map (Fin.castOrderIso h).toEquiv.toEmbedding) := by
  subst h
  have : S.map (Fin.castOrderIso (rfl : N' = N')).toEquiv.toEmbedding = S := by
    ext
    simp
  rw [this]
  rfl

end Basic

end KoszulCoord

/-! ### Two blocks of rows -/

section Blocks

variable {k m : ℕ}

/-- The rows of the first block in a set. -/
def leftPart (S : Finset (Fin (k + m))) : Finset (Fin k) :=
  Finset.univ.filter fun i => Fin.castAdd m i ∈ S

/-- The rows of the second block in a set. -/
def rightPart (S : Finset (Fin (k + m))) : Finset (Fin m) :=
  Finset.univ.filter fun i => Fin.natAdd k i ∈ S

/-- A set of rows of the first block together with one of the second. -/
def joinParts (L : Finset (Fin k)) (R : Finset (Fin m)) : Finset (Fin (k + m)) :=
  L.map (Fin.castAddEmb m) ∪ R.map (Fin.natAddEmb k)

theorem castAdd_mem_joinParts {L : Finset (Fin k)} {R : Finset (Fin m)} {i : Fin k} :
    Fin.castAdd m i ∈ joinParts L R ↔ i ∈ L := by
  simp [joinParts, Fin.ext_iff]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, _, h⟩)
    · rwa [← Fin.ext h]
    · omega
  · exact fun h => Or.inl ⟨i, h, rfl⟩

theorem natAdd_mem_joinParts {L : Finset (Fin k)} {R : Finset (Fin m)} {i : Fin m} :
    Fin.natAdd k i ∈ joinParts L R ↔ i ∈ R := by
  simp [joinParts, Fin.ext_iff]
  constructor
  · rintro (⟨x, _, h⟩ | ⟨x, hx, h⟩)
    · omega
    · rwa [← Fin.ext h]
  · exact fun h => Or.inr ⟨i, h, rfl⟩

@[simp]
theorem leftPart_joinParts (L : Finset (Fin k)) (R : Finset (Fin m)) :
    leftPart (joinParts L R) = L := by
  ext i
  simp [leftPart, castAdd_mem_joinParts]

@[simp]
theorem rightPart_joinParts (L : Finset (Fin k)) (R : Finset (Fin m)) :
    rightPart (joinParts L R) = R := by
  ext i
  simp [rightPart, natAdd_mem_joinParts]

@[simp]
theorem joinParts_leftPart_rightPart (S : Finset (Fin (k + m))) :
    joinParts (leftPart S) (rightPart S) = S := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [castAdd_mem_joinParts, leftPart]
  | right i => simp [natAdd_mem_joinParts, rightPart]

/-- Sets of rows of two blocks are pairs of sets. -/
def partsEquiv (k m : ℕ) : Finset (Fin k) × Finset (Fin m) ≃ Finset (Fin (k + m)) where
  toFun x := joinParts x.1 x.2
  invFun S := (leftPart S, rightPart S)
  left_inv := fun ⟨L, R⟩ => by simp
  right_inv S := joinParts_leftPart_rightPart S

theorem disjoint_blocks (L : Finset (Fin k)) (R : Finset (Fin m)) :
    Disjoint (L.map (Fin.castAddEmb m)) (R.map (Fin.natAddEmb k)) := by
  rw [Finset.disjoint_left]
  simp [Fin.ext_iff]
  omega

/-- A sum over a set of two blocks. -/
theorem sum_joinParts {A : Type*} [AddCommMonoid A] (f : Fin (k + m) → A) (L : Finset (Fin k))
    (R : Finset (Fin m)) :
    ∑ r ∈ joinParts L R, f r =
      ∑ i ∈ L, f (Fin.castAdd m i) + ∑ i ∈ R, f (Fin.natAdd k i) := by
  rw [joinParts, Finset.sum_union (disjoint_blocks L R), Finset.sum_map, Finset.sum_map]
  rfl

theorem card_joinParts (L : Finset (Fin k)) (R : Finset (Fin m)) :
    (joinParts L R).card = L.card + R.card := by
  rw [joinParts, Finset.card_union_of_disjoint (disjoint_blocks L R), Finset.card_map,
    Finset.card_map]

theorem compl_joinParts (L : Finset (Fin k)) (R : Finset (Fin m)) :
    (joinParts L R)ᶜ = joinParts Lᶜ Rᶜ := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [castAdd_mem_joinParts]
  | right i => simp [natAdd_mem_joinParts]

theorem erase_castAdd (L : Finset (Fin k)) (R : Finset (Fin m)) (i : Fin k) :
    (joinParts L R).erase (Fin.castAdd m i) = joinParts (L.erase i) R := by
  ext j
  induction j using Fin.addCases with
  | left j => simp [castAdd_mem_joinParts]
  | right j =>
    simp [natAdd_mem_joinParts, Fin.ext_iff]
    intro _
    omega

theorem erase_natAdd (L : Finset (Fin k)) (R : Finset (Fin m)) (i : Fin m) :
    (joinParts L R).erase (Fin.natAdd k i) = joinParts L (R.erase i) := by
  ext j
  induction j using Fin.addCases with
  | left j =>
    simp [castAdd_mem_joinParts, Fin.ext_iff]
    intro _
    omega
  | right j => simp [natAdd_mem_joinParts]

theorem insert_castAdd (L : Finset (Fin k)) (R : Finset (Fin m)) (i : Fin k) :
    insert (Fin.castAdd m i) (joinParts L R) = joinParts (insert i L) R := by
  ext j
  induction j using Fin.addCases with
  | left j => simp [castAdd_mem_joinParts]
  | right j =>
    simp [natAdd_mem_joinParts, Fin.ext_iff]
    intro _
    omega

theorem insert_natAdd (L : Finset (Fin k)) (R : Finset (Fin m)) (i : Fin m) :
    insert (Fin.natAdd k i) (joinParts L R) = joinParts L (insert i R) := by
  ext j
  induction j using Fin.addCases with
  | left j =>
    simp [castAdd_mem_joinParts, Fin.ext_iff]
    intro _
    omega
  | right j => simp [natAdd_mem_joinParts]

theorem koszulSign_castAdd {A : Type*} [CommRing A] (L : Finset (Fin k)) (R : Finset (Fin m))
    (i : Fin k) :
    (koszulSign (joinParts L R) (Fin.castAdd m i) : A) = koszulSign L i * (-1) ^ R.card := by
  unfold koszulSign
  rw [← pow_add, Finset.card_filter, sum_joinParts, Finset.card_filter]
  congr 2
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun j _ => if_pos ?_
  simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

theorem koszulSign_natAdd {A : Type*} [CommRing A] (L : Finset (Fin k)) (R : Finset (Fin m))
    (i : Fin m) :
    (koszulSign (joinParts L R) (Fin.natAdd k i) : A) = koszulSign R i := by
  unfold koszulSign
  rw [Finset.card_filter, sum_joinParts, Finset.card_filter]
  congr 1
  rw [Finset.sum_eq_zero (s := L) fun j _ => if_neg (by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega), zero_add]
  refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
  omega

/-- The Koszul differential of two blocks of rows on a product of coordinates. -/
theorem koszulDifferential_blocks {A : Type*} [CommRing A] (a b : Fin (k + m) → A)
    (u : Finset (Fin k) → A) (v : Finset (Fin m) → A) (S : Finset (Fin (k + m))) :
    koszulDifferential a b
        (fun S => (-1) ^ ((leftPart S).card * (rightPart S).card) *
          (u (leftPart S) * v (rightPart S))) S =
      (-1) ^ ((leftPart S).card * (rightPart S).card) *
        (koszulDifferential (a ∘ Fin.castAdd m) (b ∘ Fin.castAdd m) u (leftPart S) *
            v (rightPart S) +
          (-1) ^ (leftPart S).card * u (leftPart S) *
            koszulDifferential (a ∘ Fin.natAdd k) (b ∘ Fin.natAdd k) v (rightPart S)) := by
  obtain ⟨⟨L, R⟩, rfl⟩ := (partsEquiv k m).surjective S
  have hsq : ∀ q : ℕ, ((-1 : A) ^ q) * (-1) ^ q = 1 := fun q => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [partsEquiv, Equiv.coe_fn_mk, leftPart_joinParts, rightPart_joinParts,
    koszulDifferential, LinearMap.coe_mk, AddHom.coe_mk, compl_joinParts, sum_joinParts,
    erase_castAdd, erase_natAdd, insert_castAdd, insert_natAdd, koszulSign_castAdd,
    koszulSign_natAdd, Function.comp_apply, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  rw [add_add_add_comm]
  congr 1 <;> congr 1
  all_goals refine Finset.sum_congr rfl fun i hi => ?_
  · rw [← Finset.card_erase_add_one hi, Nat.add_mul, one_mul, pow_add]
    ring
  · rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi), Nat.add_mul, one_mul, pow_add]
    linear_combination ((-1 : A) ^ (L.card * R.card) * koszulSign L i *
      b (Fin.castAdd m i) * u (insert i L) * v R) * hsq R.card
  · rw [← Finset.card_erase_add_one hi, Nat.mul_add, mul_one, pow_add]
    linear_combination (-(-1 : A) ^ (L.card * (R.erase i).card) * koszulSign (R.erase i) i *
      a (Fin.natAdd k i) * u L * v (R.erase i)) * hsq L.card
  · rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi), Nat.mul_add, mul_one, pow_add]
    ring

end Blocks

namespace KoszulCoord

/-! ### Tensor products -/

section Tensor

variable {p₀ p₁ : MvPolynomial ι ℚ} {M₀ : GradedFactorization ι n p₀}
  {M₁ : GradedFactorization ι n p₁} {k m : ℕ} {a₀ b₀ : Fin k → MvPolynomial ι ℚ}
  {c₀ : Fin k → ℤ} {s₀ : ℤ} {a₁ b₁ : Fin m → MvPolynomial ι ℚ} {c₁ : Fin m → ℤ} {s₁ : ℤ}

/-- The coordinates on a tensor product at a pure tensor, for any coordinates of the factors. -/
theorem signedCoordinates_tmul (g₀ : M₀.Gen ≃ Finset (Fin k)) (t₀ : Finset (Fin k) → ℕ)
    (g₁ : M₁.Gen ≃ Finset (Fin m)) (t₁ : Finset (Fin m) → ℕ) (x : M₀.carrier) (y : M₁.carrier)
    (S : Finset (Fin (k + m))) :
    signedCoordinates (M₀.tensor M₁) ((g₀.prodCongr g₁).trans (partsEquiv k m))
        (fun S => t₀ (leftPart S) + t₁ (rightPart S) + (leftPart S).card * (rightPart S).card)
        (x ⊗ₜ[MvPolynomial ι ℚ] y) S =
      (-1) ^ ((leftPart S).card * (rightPart S).card) *
        (signedCoordinates M₀ g₀ t₀ x (leftPart S) *
          signedCoordinates M₁ g₁ t₁ y (rightPart S)) := by
  refine (signedCoordinates_apply (M₀.tensor M₁) _ _ _ S).trans ?_
  rw [signedCoordinates_apply, signedCoordinates_apply]
  show _ * (M₀.basis.tensorProduct M₁.basis).repr (x ⊗ₜ[MvPolynomial ι ℚ] y)
    (g₀.symm (leftPart S), g₁.symm (rightPart S)) = _
  rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, pow_add, pow_add]
  ring

/-- Coordinates on a tensor product: the rows of the first factor, then those of the second. -/
def tensor (C₀ : KoszulCoord M₀ a₀ b₀ c₀ s₀) (C₁ : KoszulCoord M₁ a₁ b₁ c₁ s₁) :
    KoszulCoord (M₀.tensor M₁) (Fin.append a₀ a₁) (Fin.append b₀ b₁) (Fin.append c₀ c₁)
      (s₀ + s₁) where
  gen := (C₀.gen.prodCongr C₁.gen).trans (partsEquiv k m)
  twist S := C₀.twist (leftPart S) + C₁.twist (rightPart S) +
    (leftPart S).card * (rightPart S).card
  parity_eq g := by
    show M₀.parity g.1 + M₁.parity g.2 = ((joinParts (C₀.gen g.1) (C₁.gen g.2)).card : ZMod 2)
    rw [card_joinParts, Nat.cast_add, C₀.parity_eq, C₁.parity_eq]
  deg_eq g := by
    show M₀.deg g.1 + M₁.deg g.2 =
      s₀ + s₁ + ∑ r ∈ joinParts (C₀.gen g.1) (C₁.gen g.2), Fin.append c₀ c₁ r
    rw [sum_joinParts, C₀.deg_eq, C₁.deg_eq]
    simp only [Fin.append_left, Fin.append_right]
    ring
  d_eq z := by
    induction z using TensorProduct.induction_on with
    | zero =>
      refine (congrArg _ (map_zero (M₀.tensor M₁).d)).trans ?_
      exact (map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm
    | add z z' h h' =>
      refine (congrArg _ (map_add (M₀.tensor M₁).d z z')).trans ?_
      refine ((map_add _ _ _).trans (congrArg₂ (· + ·) h h')).trans ?_
      exact ((congrArg _ (map_add _ z z')).trans (map_add _ _ _)).symm
    | tmul x y =>
      funext S
      have e : (M₀.tensor M₁).d (x ⊗ₜ[MvPolynomial ι ℚ] y) =
          M₀.d x ⊗ₜ[MvPolynomial ι ℚ] y + M₀.sign x ⊗ₜ[MvPolynomial ι ℚ] M₁.d y := rfl
      refine ((congrFun (congrArg _ e) S).trans (congrFun (map_add _ _ _) S)).trans ?_
      refine (congrArg₂ (· + ·) (signedCoordinates_tmul C₀.gen C₀.twist C₁.gen C₁.twist _ y S)
        (signedCoordinates_tmul C₀.gen C₀.twist C₁.gen C₁.twist _ _ S)).trans ?_
      refine Eq.trans ?_ (congrFun (congrArg (koszulDifferential _ _)
        (funext (signedCoordinates_tmul C₀.gen C₀.twist C₁.gen C₁.twist x y))) S).symm
      rw [koszulDifferential_blocks]
      have h₀ : signedCoordinates M₀ C₀.gen C₀.twist (M₀.sign x) (leftPart S) =
          (-1) ^ (leftPart S).card * signedCoordinates M₀ C₀.gen C₀.twist x (leftPart S) :=
        C₀.toLin_sign x _
      rw [C₀.d_eq, C₁.d_eq, h₀]
      simp only [Function.comp_def, Fin.append_left, Fin.append_right]
      ring

/-- The coordinates of a pure tensor. -/
theorem tensor_toLin_tmul (C₀ : KoszulCoord M₀ a₀ b₀ c₀ s₀) (C₁ : KoszulCoord M₁ a₁ b₁ c₁ s₁)
    (x : M₀.carrier) (y : M₁.carrier) (S : Finset (Fin (k + m))) :
    (C₀.tensor C₁).toLin (x ⊗ₜ[MvPolynomial ι ℚ] y) S =
      (-1) ^ ((leftPart S).card * (rightPart S).card) *
        (C₀.toLin x (leftPart S) * C₁.toLin y (rightPart S)) :=
  signedCoordinates_tmul C₀.gen C₀.twist C₁.gen C₁.twist x y S

/-- Exponents with equal parities give equal signs. -/
theorem neg_one_pow_mul_congr {A : Type*} [CommRing A] {l l' r r' : ℕ}
    (hl : (l : ZMod 2) = l') (hr : (r : ZMod 2) = r') :
    (-1 : A) ^ (l * r) = (-1) ^ (l' * r') := by
  apply neg_one_pow_congr
  rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_mul,
    Nat.cast_mul, hl, hr]

/-- A map of the first factor, tensored with the identity. -/
theorem tensor_toLin_map_left {p₀' : MvPolynomial ι ℚ} {M₀' : GradedFactorization ι n p₀'}
    {a₀' b₀' : Fin k → MvPolynomial ι ℚ} {c₀' : Fin k → ℤ} {s₀' : ℤ}
    (C₀ : KoszulCoord M₀ a₀ b₀ c₀ s₀) (C₀' : KoszulCoord M₀' a₀' b₀' c₀' s₀')
    (C₁ : KoszulCoord M₁ a₁ b₁ c₁ s₁)
    (E : M₀.carrier →ₗ[MvPolynomial ι ℚ] M₀'.carrier)
    (G : Finset (Fin k) → Finset (Fin k) → MvPolynomial ι ℚ)
    (hG : ∀ L T, G L T ≠ 0 → (T.card : ZMod 2) = L.card)
    (hE : ∀ x L, C₀'.toLin (E x) L = ∑ T, G L T * C₀.toLin x T)
    (z : M₀.carrier ⊗[MvPolynomial ι ℚ] M₁.carrier) (S : Finset (Fin (k + m))) :
    (C₀'.tensor C₁).toLin (TensorProduct.map E LinearMap.id z) S =
      ∑ T, G (leftPart S) T * (C₀.tensor C₁).toLin z (joinParts T (rightPart S)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ((congrFun (congrArg (C₀'.tensor C₁).toLin (map_zero _)) S).trans
      (congrFun (map_zero (C₀'.tensor C₁).toLin) S)).trans (Finset.sum_eq_zero fun T _ => ?_).symm
    exact (congrArg (_ * ·) (congrFun (map_zero (C₀.tensor C₁).toLin) _)).trans (mul_zero _)
  | add z z' h h' =>
    refine (congrFun (congrArg (C₀'.tensor C₁).toLin (map_add _ z z')) S).trans
      (((congrFun (map_add (C₀'.tensor C₁).toLin _ _) S).trans (congrArg₂ (· + ·) h h')).trans ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    exact ((congrArg (_ * ·) (congrFun (map_add (C₀.tensor C₁).toLin z z') _)).trans (mul_add _ _ _)).symm
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, tensor_toLin_tmul, hE, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [tensor_toLin_tmul, leftPart_joinParts, rightPart_joinParts]
    by_cases h : G (leftPart S) T = 0
    · simp [h]
    · rw [neg_one_pow_mul_congr (hG _ _ h) (rfl : ((rightPart S).card : ZMod 2) = _)]
      ring

/-- A map of the second factor, tensored with the identity. -/
theorem tensor_toLin_map_right {p₁' : MvPolynomial ι ℚ} {M₁' : GradedFactorization ι n p₁'}
    {a₁' b₁' : Fin m → MvPolynomial ι ℚ} {c₁' : Fin m → ℤ} {s₁' : ℤ}
    (C₀ : KoszulCoord M₀ a₀ b₀ c₀ s₀) (C₁ : KoszulCoord M₁ a₁ b₁ c₁ s₁)
    (C₁' : KoszulCoord M₁' a₁' b₁' c₁' s₁')
    (F : M₁.carrier →ₗ[MvPolynomial ι ℚ] M₁'.carrier) {τ : Type} [Fintype τ]
    (H : Finset (Fin m) → τ → MvPolynomial ι ℚ) (ρ : Finset (Fin m) → τ → Finset (Fin m))
    (hH : ∀ R t, H R t ≠ 0 → ((ρ R t).card : ZMod 2) = R.card)
    (hF : ∀ y R, C₁'.toLin (F y) R = ∑ t, H R t * C₁.toLin y (ρ R t))
    (z : M₀.carrier ⊗[MvPolynomial ι ℚ] M₁.carrier) (S : Finset (Fin (k + m))) :
    (C₀.tensor C₁').toLin (TensorProduct.map LinearMap.id F z) S =
      ∑ t, H (rightPart S) t *
        (C₀.tensor C₁).toLin z (joinParts (leftPart S) (ρ (rightPart S) t)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ((congrFun (congrArg (C₀.tensor C₁').toLin (map_zero _)) S).trans
      (congrFun (map_zero (C₀.tensor C₁').toLin) S)).trans (Finset.sum_eq_zero fun t _ => ?_).symm
    exact (congrArg (_ * ·) (congrFun (map_zero (C₀.tensor C₁).toLin) _)).trans (mul_zero _)
  | add z z' h h' =>
    refine (congrFun (congrArg (C₀.tensor C₁').toLin (map_add _ z z')) S).trans
      (((congrFun (map_add (C₀.tensor C₁').toLin _ _) S).trans (congrArg₂ (· + ·) h h')).trans ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ((congrArg (_ * ·) (congrFun (map_add (C₀.tensor C₁).toLin z z') _)).trans (mul_add _ _ _)).symm
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, tensor_toLin_tmul, hF, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tensor_toLin_tmul, leftPart_joinParts, rightPart_joinParts]
    by_cases h : H (rightPart S) t = 0
    · simp [h]
    · rw [neg_one_pow_mul_congr (rfl : ((leftPart S).card : ZMod 2) = _) (hH _ _ h)]
      ring

end Tensor

end KoszulCoord

end Canon.Bridge.KhovanovRozansky

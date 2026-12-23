import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Divided powers of Chevalley generators

Modules with divided powers of the Chevalley generators of a generalised Cartan matrix, and their
tensor products.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open TensorProduct

namespace ComplementaryLemmas.KacMoodyGroup

section Ring

variable (k : Type*) {R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- The powers of `ad x` in terms of divided powers of `x`. -/
lemma ad_pow_apply {x : R} {d : ℕ → R} (hd : ∀ n, x ^ n = n.factorial • d n) (y : R) (N : ℕ) :
    ((LieAlgebra.ad k R x) ^ N) y = N.factorial •
      ∑ p ∈ Finset.antidiagonal N, (-1 : ℤ) ^ p.2 • (d p.1 * y * d p.2) := by
  have h1 : LieAlgebra.ad k R x = LinearMap.mulLeft k x + LinearMap.mulRight k (-x) := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LieAlgebra.ad_apply, Ring.lie_def, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_neg, sub_eq_add_neg]
  have h2 : Commute (LinearMap.mulLeft k x) (LinearMap.mulRight k (-x)) :=
    LinearMap.ext fun z ↦ (mul_assoc x z (-x)).symm
  rw [h1, h2.add_pow', LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h3 := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [← Nat.choose_symm_add, Finset.mem_antidiagonal.1 hp] at h3
  have h4 : (-x) ^ p.2 = (-1 : ℤ) ^ p.2 • p.2.factorial • d p.2 := by
    rw [neg_pow, hd, zsmul_eq_mul]
    push_cast
    rfl
  rw [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hd, h4, ← h3]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [smul_comm ((-1 : ℤ) ^ p.2) p.2.factorial, smul_comm ((-1 : ℤ) ^ p.2) p.1.factorial, smul_smul,
    smul_smul, mul_assoc, mul_comm p.2.factorial]

/-- The powers of `ad x` act on the sum of two commuting subrings through both of them. -/
lemma ad_add_pow_apply {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] [Algebra k R₁] [Algebra k R₂]
    {φ : R₁ →ₐ[k] R} {ψ : R₂ →ₐ[k] R} (h : ∀ a b, Commute (φ a) (ψ b)) (x y : R₁) (z w : R₂)
    (N : ℕ) : ((LieAlgebra.ad k R (φ x + ψ z)) ^ N) (φ y + ψ w) =
      φ (((LieAlgebra.ad k R₁ x) ^ N) y) + ψ (((LieAlgebra.ad k R₂ z) ^ N) w) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, Ring.lie_def, map_sub,
      map_mul]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, (h _ _).eq, (h _ _).eq]
    abel

end Ring

section Intertwine

variable {R K V W : Type*} [CommRing R] [CommRing K] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module K W] (φ : V →+ W)

/-- A map that intertwines two endomorphisms intertwines their powers. -/
lemma map_pow_apply {x : Module.End R V} {y : Module.End K W} (h : ∀ v, φ (x v) = y (φ v)) (n : ℕ)
    (v : V) : φ ((x ^ n) v) = (y ^ n) (φ v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

/-- A map that intertwines endomorphisms intertwines their iterated commutators. -/
lemma map_ad_pow_apply {x z : Module.End R V} {y w : Module.End K W} (h : ∀ v, φ (x v) = y (φ v))
    (h' : ∀ v, φ (z v) = w (φ v)) (n : ℕ) (v : V) :
    φ (((LieAlgebra.ad R (Module.End R V) x) ^ n) z v) =
      ((LieAlgebra.ad K (Module.End K W) y) ^ n) w (φ v) := by
  induction n generalizing v with
  | zero => exact h' v
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, Ring.lie_def, Ring.lie_def, LinearMap.sub_apply, LinearMap.sub_apply,
      map_sub, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, h, ih, ih, h]

end Intertwine

/-- Divided powers of the Chevalley generators `e_i` (sign `1`) and `f_i` (sign `-1`) of a matrix on
a module, each vector being killed by almost all of them. -/
structure DividedAction (k : Type*) [CommRing k] {I : Type*} (A : Matrix I I ℤ) (V : Type*)
    [AddCommGroup V] [Module k V] where
  /-- The divided powers of the generators. -/
  op (s : ℤˣ) (i : I) (n : ℕ) : Module.End k V
  op_pow (s : ℤˣ) (i : I) (n : ℕ) : op s i 1 ^ n = n.factorial • op s i n
  commute {i j : I} (h : i ≠ j) : Commute (op 1 i 1) (op (-1) j 1)
  serre (s : ℤˣ) {i j : I} (h : i ≠ j) :
    ((LieAlgebra.ad k (Module.End k V) (op s i 1)) ^ (1 - A i j).toNat) (op s j 1) = 0
  finite (s : ℤˣ) (i : I) (v : V) : ∃ N, ∀ n ≥ N, op s i n v = 0

namespace DividedAction

variable {k : Type*} [CommRing k] {I : Type*} {A : Matrix I I ℤ} {V W : Type*} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] (a : DividedAction k A V) (b : DividedAction k A W)

/-- The zeroth divided power is the identity. -/
lemma op_zero (s : ℤˣ) (i : I) : a.op s i 0 = 1 := by
  rw [← pow_zero (a.op s i 1), a.op_pow, Nat.factorial_zero, one_smul]

/-- The product of two divided powers. -/
lemma op_mul [IsAddTorsionFree (Module.End k V)] (s : ℤˣ) (i : I) (m n : ℕ) :
    a.op s i m * a.op s i n = (m + n).choose m • a.op s i (m + n) := by
  refine nsmul_right_injective (n := m.factorial * n.factorial)
    (mul_ne_zero m.factorial_ne_zero n.factorial_ne_zero) ?_
  simp only
  rw [← smul_mul_smul_comm, ← a.op_pow, ← a.op_pow, ← pow_add, a.op_pow, smul_smul,
    ← Nat.add_choose_mul_factorial_mul_factorial, ← Nat.choose_symm_add]
  congr 1
  ring

/-- The Serre relations in terms of the divided powers. -/
lemma serre_sum [IsAddTorsionFree (Module.End k V)] (s : ℤˣ) {i j : I} (h : i ≠ j) :
    ∑ p ∈ Finset.antidiagonal (1 - A i j).toNat,
      (-1 : ℤ) ^ p.1 • (a.op s i p.1 * (a.op s j 1 * a.op s i p.2)) = 0 := by
  have h1 := a.serre s h
  generalize (1 - A i j).toNat = N at h1 ⊢
  rw [ad_pow_apply k (a.op_pow s i), smul_eq_zero_iff_right N.factorial_ne_zero] at h1
  have h2 := congrArg ((-1 : ℤ) ^ N • ·) h1
  simp only [Finset.smul_sum, smul_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.1 hp, smul_smul, pow_add, mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, mul_one, mul_assoc]

/-- The exchange of the `e_i` and the `f_i`. -/
def swap : DividedAction k A V where
  op s := a.op (-s)
  op_pow s := a.op_pow (-s)
  commute h := by
    rw [neg_neg]
    exact (a.commute h.symm).symm
  serre s := a.serre (-s)
  finite s := a.finite (-s)

/-- The divided powers on a subgroup that they keep, which may be a module over a smaller ring. -/
def restrict {R : Type*} [CommRing R] [Algebra R k] [Module R V] [IsScalarTower R k V]
    (L : Submodule R V) (hL : ∀ s i n, ∀ v ∈ L, a.op s i n v ∈ L) : DividedAction R A L where
  op s i n := ((a.op s i n).restrictScalars R).restrict (hL s i n)
  op_pow s i n := LinearMap.ext fun v ↦ Subtype.ext <|
    (map_pow_apply L.subtype.toAddMonoidHom (fun _ ↦ rfl) n v).trans
      (LinearMap.congr_fun (a.op_pow s i n) v.1)
  commute h := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (a.commute h).eq v.1)
  serre s {i j} h := LinearMap.ext fun v ↦ Subtype.ext <|
    (map_ad_pow_apply L.subtype.toAddMonoidHom (fun _ ↦ rfl) (fun _ ↦ rfl) _ v).trans
      (LinearMap.congr_fun (a.serre s h) v.1)
  finite s i v := by
    obtain ⟨N, hN⟩ := a.finite s i v.1
    exact ⟨N, fun n hn ↦ Subtype.ext (hN n hn)⟩

/-- The endomorphisms of the two factors of a tensor product commute. -/
lemma commute_tensor (f : Module.End k V) (g : Module.End k W) :
    Commute (Module.End.rTensorAlgHom k V W f) (Module.End.lTensorAlgHom k W V g) :=
  (LinearMap.rTensor_comp_lTensor _ _ _).trans (LinearMap.lTensor_comp_rTensor _ _ _).symm

/-- The divided powers on the tensor product. -/
noncomputable def tensorOp (s : ℤˣ) (i : I) (n : ℕ) : Module.End k (V ⊗[k] W) :=
  ∑ p ∈ Finset.antidiagonal n, TensorProduct.map (a.op s i p.1) (b.op s i p.2)

/-- The generators act on the tensor product as derivations. -/
lemma tensorOp_one (s : ℤˣ) (i : I) : tensorOp a b s i 1 =
    Module.End.rTensorAlgHom k V W (a.op s i 1) + Module.End.lTensorAlgHom k W V (b.op s i 1) := by
  rw [tensorOp, show Finset.antidiagonal (1 : ℕ) = {(1, 0), (0, 1)} by decide,
    Finset.sum_pair (by decide)]
  exact congrArg₂ (· + ·) (congrArg (TensorProduct.map _) (b.op_zero s i))
    (congrArg (TensorProduct.map · _) (a.op_zero s i))

/-- The tensor product of two modules with divided powers. -/
noncomputable def tensor : DividedAction k A (V ⊗[k] W) where
  op := tensorOp a b
  op_pow s i n := by
    rw [tensorOp_one, (commute_tensor _ _).add_pow', tensorOp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    rw [← Nat.choose_symm_add, Finset.mem_antidiagonal.1 hp] at h
    rw [← map_pow, ← map_pow, a.op_pow, b.op_pow, map_nsmul, map_nsmul, smul_mul_smul_comm,
      smul_smul, ← mul_assoc, h]
    exact congrArg _ (LinearMap.rTensor_comp_lTensor _ _ _)
  commute {i j} h := by
    rw [tensorOp_one, tensorOp_one]
    exact (((a.commute h).map _).add_right (commute_tensor _ _)).add_left
      ((commute_tensor _ _).symm.add_right ((b.commute h).map _))
  serre s {i j} h := by
    rw [tensorOp_one, tensorOp_one, ad_add_pow_apply k commute_tensor, a.serre s h, b.serre s h,
      map_zero, map_zero, add_zero]
  finite s i v := by
    induction v with
    | zero => exact ⟨0, fun n _ ↦ map_zero _⟩
    | add v w hv hw =>
      obtain ⟨N, hN⟩ := hv
      obtain ⟨N', hN'⟩ := hw
      exact ⟨max N N', fun n hn ↦ by rw [map_add, hN n ((le_max_left _ _).trans hn),
        hN' n ((le_max_right _ _).trans hn), add_zero]⟩
    | tmul v w =>
      obtain ⟨N, hN⟩ := a.finite s i v
      obtain ⟨N', hN'⟩ := b.finite s i w
      refine ⟨N + N', fun n hn ↦ ?_⟩
      rw [tensorOp, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp := Finset.mem_antidiagonal.1 hp
      rw [TensorProduct.map_tmul]
      rcases le_or_gt N p.1 with h | h
      · rw [hN _ h, TensorProduct.zero_tmul]
      · rw [hN' _ (by omega), TensorProduct.tmul_zero]

end DividedAction

end ComplementaryLemmas.KacMoodyGroup

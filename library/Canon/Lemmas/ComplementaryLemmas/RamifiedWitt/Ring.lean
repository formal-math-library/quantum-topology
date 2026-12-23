import Canon.Lemmas.ComplementaryLemmas.RamifiedWitt.Dwork
import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# The ring of ramified Witt vectors

For `π` and `q` as in Dwork's criterion, the sequences in an `A`-algebra `B` form an `A`-algebra
whose ghost components are algebra homomorphisms, functorially in `B`.
-/

open MvPolynomial

namespace ComplementaryLemmas.RamifiedWitt

/-- The ramified Witt vectors over `B`: sequences in `B`. -/
@[ext]
structure Vec {A : Type*} (π : A) (q : ℕ) (B : Type*) where
  /-- The coordinates. -/
  coeff : ℕ → B

namespace Vec

variable {A : Type*} [CommRing A] {π : A} {q : ℕ} {B B' : Type*} [CommRing B] [Algebra A B]
  [CommRing B'] [Algebra A B'] {σ : Type*}

/-- The `n`-th ghost component. -/
def ghost (x : Vec π q B) : ℕ → B :=
  RamifiedWitt.ghost (algebraMap A B π) q x.coeff

/-- The map induced by a homomorphism of algebras, on the coordinates. -/
def map (f : B →ₐ[A] B') (x : Vec π q B) : Vec π q B' :=
  ⟨f ∘ x.coeff⟩

theorem ghost_map (f : B →ₐ[A] B') (x : Vec π q B) (n : ℕ) :
    ghost (map f x) n = f (ghost x n) := by
  simp only [ghost, RamifiedWitt.ghost, map, map_sum, map_mul, map_pow, AlgHom.commutes,
    Function.comp_apply]

/-- The operation with given polynomials as ghost components. -/
noncomputable def op (x : ℕ → MvPolynomial σ A) (v : σ → B) : Vec π q B :=
  ⟨fun n => aeval v (ofGhost (C π) q x n)⟩

theorem map_op (f : B →ₐ[A] B') (x : ℕ → MvPolynomial σ A) (v : σ → B) :
    map f (op x v : Vec π q B) = op x (f ∘ v) := by
  ext n
  exact comp_aeval_apply v f _

theorem ghost_op (h : IsBase π q) {x : ℕ → MvPolynomial σ A} (hx : x ∈ congruent σ π q) (v : σ → B)
    (n : ℕ) : ghost (op x v : Vec π q B) n = aeval v (x n) := by
  rw [← congrFun (h.ghost_ofGhost hx) n]
  simp only [ghost, RamifiedWitt.ghost, op, map_sum, map_mul, map_pow, aeval_C]

theorem aeval_ghost (c : ℕ → MvPolynomial σ A) (v : σ → B) (n : ℕ) :
    aeval v (RamifiedWitt.ghost (C π) q c n) = ghost (⟨fun n => aeval v (c n)⟩ : Vec π q B) n := by
  simp only [ghost, RamifiedWitt.ghost, map_sum, map_mul, map_pow, aeval_C]

/-- Over a ring of polynomials the Witt vectors are determined by their ghost components. -/
theorem ext_ghost (h : IsBase π q) {x y : Vec π q (MvPolynomial σ A)}
    (e : ∀ n, ghost x n = ghost y n) : x = y :=
  Vec.ext (ghost_injective h.eq_zero_of_C_mul (funext e))

/-- Every Witt vector comes from a ring of polynomials. -/
theorem exists_map_aeval (x : Vec π q B) :
    ∃ y : Vec π q (MvPolynomial B A), map (aeval id) y = x :=
  ⟨⟨fun n => X (x.coeff n)⟩, Vec.ext (funext fun n => aeval_X id (x.coeff n))⟩

section Operations

noncomputable instance : Zero (Vec π q B) := ⟨op (σ := ℕ) 0 0⟩

noncomputable instance : One (Vec π q B) := ⟨op (σ := ℕ) 1 0⟩

noncomputable instance : Neg (Vec π q B) :=
  ⟨fun x => op (-RamifiedWitt.ghost (C π) q X) x.coeff⟩

noncomputable instance : Add (Vec π q B) :=
  ⟨fun x y => op (RamifiedWitt.ghost (C π) q (fun n => X (Sum.inl n)) +
    RamifiedWitt.ghost (C π) q (fun n => X (Sum.inr n))) (Sum.elim x.coeff y.coeff)⟩

noncomputable instance : Mul (Vec π q B) :=
  ⟨fun x y => op (RamifiedWitt.ghost (C π) q (fun n => X (Sum.inl n)) *
    RamifiedWitt.ghost (C π) q (fun n => X (Sum.inr n))) (Sum.elim x.coeff y.coeff)⟩

theorem map_zero (f : B →ₐ[A] B') : map f (0 : Vec π q B) = 0 :=
  (map_op f _ _).trans (congrArg _ (funext fun _ => _root_.map_zero f))

theorem map_one (f : B →ₐ[A] B') : map f (1 : Vec π q B) = 1 :=
  (map_op f _ _).trans (congrArg _ (funext fun _ => _root_.map_zero f))

theorem map_neg (f : B →ₐ[A] B') (x : Vec π q B) : map f (-x) = -map f x :=
  map_op f _ _

theorem map_add (f : B →ₐ[A] B') (x y : Vec π q B) : map f (x + y) = map f x + map f y :=
  (map_op f _ _).trans (congrArg _ (Sum.comp_elim _ _ _))

theorem map_mul (f : B →ₐ[A] B') (x y : Vec π q B) : map f (x * y) = map f x * map f y :=
  (map_op f _ _).trans (congrArg _ (Sum.comp_elim _ _ _))

theorem ghost_zero (h : IsBase π q) (n : ℕ) : ghost (0 : Vec π q B) n = 0 :=
  (ghost_op h (zero_mem _) _ n).trans (_root_.map_zero _)

theorem ghost_one (h : IsBase π q) (n : ℕ) : ghost (1 : Vec π q B) n = 1 :=
  (ghost_op h (one_mem _) _ n).trans (_root_.map_one _)

theorem ghost_neg (h : IsBase π q) (x : Vec π q B) (n : ℕ) : ghost (-x) n = -ghost x n := by
  refine (ghost_op h (neg_mem (h.ghost_mem _)) _ n).trans ?_
  rw [Pi.neg_apply, _root_.map_neg, aeval_ghost]
  simp only [aeval_X]

theorem ghost_add (h : IsBase π q) (x y : Vec π q B) (n : ℕ) :
    ghost (x + y) n = ghost x n + ghost y n := by
  refine (ghost_op h (add_mem (h.ghost_mem _) (h.ghost_mem _)) _ n).trans ?_
  rw [Pi.add_apply, _root_.map_add, aeval_ghost, aeval_ghost]
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr]

theorem ghost_mul (h : IsBase π q) (x y : Vec π q B) (n : ℕ) :
    ghost (x * y) n = ghost x n * ghost y n := by
  refine (ghost_op h (mul_mem (h.ghost_mem _) (h.ghost_mem _)) _ n).trans ?_
  rw [Pi.mul_apply, _root_.map_mul, aeval_ghost, aeval_ghost]
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr]

/-- The Witt vector all of whose ghost components are `a`. -/
noncomputable def ofScalar (a : A) : Vec π q B :=
  op (σ := ℕ) (algebraMap A _ a) 0

theorem map_ofScalar (f : B →ₐ[A] B') (a : A) : map f (ofScalar a : Vec π q B) = ofScalar a :=
  (map_op f _ _).trans (congrArg _ (funext fun _ => _root_.map_zero f))

theorem ghost_ofScalar (h : IsBase π q) (a : A) (n : ℕ) :
    ghost (ofScalar a : Vec π q B) n = algebraMap A B a :=
  (ghost_op h (Subalgebra.algebraMap_mem _ a) _ n).trans (AlgHom.commutes _ a)

/-- The Frobenius on the coordinates. -/
noncomputable def frobenius (x : Vec π q B) : Vec π q B :=
  op (fun n => RamifiedWitt.ghost (C π) q X (n + 1)) x.coeff

theorem map_frobenius (f : B →ₐ[A] B') (x : Vec π q B) :
    map f (frobenius x) = frobenius (map f x) :=
  map_op f _ _

theorem ghost_frobenius (h : IsBase π q) (x : Vec π q B) (n : ℕ) :
    ghost (frobenius x) n = ghost x (n + 1) := by
  refine (ghost_op h (fun n => ?_) _ n).trans ?_
  · exact (pow_dvd_pow _ (by omega)).trans (h.ghost_mem X (n + 1))
  · rw [aeval_ghost]
    simp only [aeval_X]

end Operations

variable [Fact (IsBase π q)]

noncomputable instance : CommRing (Vec π q B) :=
  have h : IsBase π q := Fact.out
  CommRing.ofMinimalAxioms
    (fun x y z => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      obtain ⟨y, rfl⟩ := exists_map_aeval y
      obtain ⟨z, rfl⟩ := exists_map_aeval z
      simp only [← map_add]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_add h, add_assoc]))
    (fun x => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      rw [← map_zero (aeval id), ← map_add]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_add h, ghost_zero h, zero_add]))
    (fun x => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      rw [← map_zero (aeval id), ← map_neg, ← map_add]
      exact congrArg _ (ext_ghost h fun n => by
        simp only [ghost_add h, ghost_zero h, ghost_neg h, neg_add_cancel]))
    (fun x y z => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      obtain ⟨y, rfl⟩ := exists_map_aeval y
      obtain ⟨z, rfl⟩ := exists_map_aeval z
      simp only [← map_mul]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_mul h, mul_assoc]))
    (fun x y => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      obtain ⟨y, rfl⟩ := exists_map_aeval y
      simp only [← map_mul]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_mul h, mul_comm]))
    (fun x => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      rw [← map_one (aeval id), ← map_mul]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_mul h, ghost_one h, one_mul]))
    (fun x y z => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      obtain ⟨y, rfl⟩ := exists_map_aeval y
      obtain ⟨z, rfl⟩ := exists_map_aeval z
      simp only [← map_add, ← map_mul]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_mul h, ghost_add h, mul_add]))

/-- The Witt vectors with constant ghost components, as a ring homomorphism. -/
noncomputable def scalarHom : A →+* Vec π q B :=
  have h : IsBase π q := Fact.out
  { toFun := ofScalar
    map_one' := by
      rw [← map_ofScalar (aeval id : MvPolynomial B A →ₐ[A] B), ← map_one (aeval id)]
      exact congrArg _ (ext_ghost h fun n => by
        rw [ghost_ofScalar h, ghost_one h, _root_.map_one])
    map_mul' a b := by
      simp only [← map_ofScalar (aeval id : MvPolynomial B A →ₐ[A] B)]
      rw [← map_mul]
      exact congrArg _ (ext_ghost h fun n => by
        simp only [ghost_ofScalar h, ghost_mul h, _root_.map_mul])
    map_zero' := by
      rw [← map_ofScalar (aeval id : MvPolynomial B A →ₐ[A] B), ← map_zero (aeval id)]
      exact congrArg _ (ext_ghost h fun n => by
        rw [ghost_ofScalar h, ghost_zero h, _root_.map_zero])
    map_add' a b := by
      simp only [← map_ofScalar (aeval id : MvPolynomial B A →ₐ[A] B)]
      rw [← map_add]
      exact congrArg _ (ext_ghost h fun n => by
        simp only [ghost_ofScalar h, ghost_add h, _root_.map_add]) }

noncomputable instance : Algebra A (Vec π q B) := scalarHom.toAlgebra

/-- The map induced by a homomorphism of algebras. -/
noncomputable def mapHom (f : B →ₐ[A] B') : Vec π q B →ₐ[A] Vec π q B' where
  toFun := map f
  map_one' := map_one f
  map_mul' := map_mul f
  map_zero' := map_zero f
  map_add' := map_add f
  commutes' := map_ofScalar f

/-- The ghost components as homomorphisms of algebras. -/
noncomputable def ghostHom (n : ℕ) : Vec π q B →ₐ[A] B :=
  have h : IsBase π q := Fact.out
  { toFun := fun x => ghost x n
    map_one' := ghost_one h n
    map_mul' := fun x y => ghost_mul h x y n
    map_zero' := ghost_zero h n
    map_add' := fun x y => ghost_add h x y n
    commutes' := fun a => ghost_ofScalar h a n }

/-- The Frobenius as a homomorphism of algebras. -/
noncomputable def frobeniusHom : Vec π q B →ₐ[A] Vec π q B :=
  have h : IsBase π q := Fact.out
  { toFun := frobenius
    map_one' := by
      rw [← map_one (aeval id : MvPolynomial B A →ₐ[A] B), ← map_frobenius]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_frobenius h, ghost_one h])
    map_mul' := fun x y => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      obtain ⟨y, rfl⟩ := exists_map_aeval y
      simp only [← map_mul, ← map_frobenius]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_frobenius h, ghost_mul h])
    map_zero' := by
      rw [← map_zero (aeval id : MvPolynomial B A →ₐ[A] B), ← map_frobenius]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_frobenius h, ghost_zero h])
    map_add' := fun x y => by
      obtain ⟨x, rfl⟩ := exists_map_aeval x
      obtain ⟨y, rfl⟩ := exists_map_aeval y
      simp only [← map_add, ← map_frobenius]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_frobenius h, ghost_add h])
    commutes' := fun a => by
      change frobenius (ofScalar a) = ofScalar a
      rw [← map_ofScalar (aeval id : MvPolynomial B A →ₐ[A] B), ← map_frobenius]
      exact congrArg _ (ext_ghost h fun n => by simp only [ghost_frobenius h, ghost_ofScalar h]) }

end Vec

end ComplementaryLemmas.RamifiedWitt

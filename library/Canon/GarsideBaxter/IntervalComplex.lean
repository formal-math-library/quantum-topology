import Canon.AlgebraicTopology.DeltaComplex.Homology
import Canon.GarsideBaxter.CoxeterInterval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The interval complex

For a Coxeter system and an element `w`, the interval complex has one `d`-simplex for each
`d`-tuple of non-trivial elements of `[1, w]` whose product lies in the interval with additive
reflection length. The faces of such a simplex drop an outer entry or multiply two neighbours.

## Main definitions

* `GarsideBaxter.intervalSimplices`: the simplices, as a semi-simplicial set.
* `GarsideBaxter.IntervalComplex`: the interval complex, as a space.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace GarsideBaxter

variable {B : Type*} {W : Type u} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The tuples that span simplices of the interval complex: non-trivial elements of `[1, w]`
whose product lies in `[1, w]` and has as reflection length the sum of theirs. -/
def IsIntervalSimplex (w : W) {d : ℕ} (x : Fin d → W) : Prop :=
  (∀ i, x i ≠ 1 ∧ x i ∈ reflectionInterval cs w) ∧
    (List.ofFn x).prod ∈ reflectionInterval cs w ∧
    reflectionLength cs (List.ofFn x).prod = ∑ i, reflectionLength cs (x i)

/-- The product of a block of consecutive entries of a tuple. -/
def blockProd {d : ℕ} (x : Fin d → W) (a b : Fin (d + 1)) : W :=
  (Fin.partialProd x a)⁻¹ * Fin.partialProd x b

/-- The tuple of block products cut out by an order embedding. -/
def pullSimplex {m d : ℕ} (θ : Fin (m + 1) ↪o Fin (d + 1)) (x : Fin d → W) : Fin m → W :=
  fun j => blockProd x (θ j.castSucc) (θ j.succ)

@[simp]
theorem blockProd_self {d : ℕ} (x : Fin d → W) (a : Fin (d + 1)) : blockProd x a a = 1 :=
  inv_mul_cancel _

theorem blockProd_mul {d : ℕ} (x : Fin d → W) (a b c : Fin (d + 1)) :
    blockProd x a b * blockProd x b c = blockProd x a c := by
  simp [blockProd, mul_assoc]

theorem blockProd_castSucc_succ {d : ℕ} (x : Fin d → W) (i : Fin d) :
    blockProd x i.castSucc i.succ = x i :=
  Fin.partialProd_right_inv x i

theorem partialProd_last {d : ℕ} (x : Fin d → W) :
    Fin.partialProd x (Fin.last d) = (List.ofFn x).prod := by
  rw [Fin.partialProd, List.take_of_length_le (by simp)]

/-- The partial products of a pulled back tuple are the blocks starting at the first vertex. -/
theorem partialProd_pullSimplex {m d : ℕ} (θ : Fin (m + 1) ↪o Fin (d + 1)) (x : Fin d → W)
    (j : Fin (m + 1)) : Fin.partialProd (pullSimplex θ x) j = blockProd x (θ 0) (θ j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih => rw [Fin.partialProd_succ, ih, pullSimplex, blockProd_mul]

theorem blockProd_pullSimplex {m d : ℕ} (θ : Fin (m + 1) ↪o Fin (d + 1)) (x : Fin d → W)
    (a b : Fin (m + 1)) : blockProd (pullSimplex θ x) a b = blockProd x (θ a) (θ b) := by
  rw [blockProd, partialProd_pullSimplex, partialProd_pullSimplex]
  simp [blockProd, mul_assoc]

/-- A block has reflection length at most the total length of its entries. -/
theorem reflectionLength_blockProd_le {d : ℕ} (x : Fin d → W) {a b : Fin (d + 1)} (hab : a ≤ b) :
    reflectionLength cs (blockProd x a b) +
        Fin.partialSum (fun i => reflectionLength cs (x i)) a ≤
      Fin.partialSum (fun i => reflectionLength cs (x i)) b := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl : a = 0 := Fin.le_zero_iff.1 hab
    simp
  | succ i ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have h := ih (Fin.le_castSucc_iff.2 hlt)
      rw [Fin.partialSum_succ, ← blockProd_mul x a i.castSucc i.succ, blockProd_castSucc_succ]
      have := reflectionLength_mul_le cs (blockProd x a i.castSucc) (x i)
      omega

theorem partialSum_last {d : ℕ} (f : Fin d → ℕ) :
    Fin.partialSum f (Fin.last d) = ∑ i, f i := by
  rw [Fin.partialSum, List.take_of_length_le (by simp), List.sum_ofFn]

/-- In a simplex, the reflection length of a block is the total length of its entries. -/
theorem IsIntervalSimplex.reflectionLength_blockProd {w : W} {d : ℕ} {x : Fin d → W}
    (hx : IsIntervalSimplex cs w x) {a b : Fin (d + 1)} (hab : a ≤ b) :
    reflectionLength cs (blockProd x a b) +
        Fin.partialSum (fun i => reflectionLength cs (x i)) a =
      Fin.partialSum (fun i => reflectionLength cs (x i)) b := by
  refine le_antisymm (reflectionLength_blockProd_le cs x hab) ?_
  have h₁ := reflectionLength_blockProd_le cs x (Fin.zero_le a)
  have h₂ := reflectionLength_blockProd_le cs x (Fin.le_last b)
  have h₃ : reflectionLength cs (blockProd x 0 (Fin.last d)) =
      Fin.partialSum (fun i => reflectionLength cs (x i)) (Fin.last d) := by
    rw [partialSum_last, blockProd, Fin.partialProd_zero, inv_one, one_mul, partialProd_last]
    exact hx.2.2
  have h₄ := reflectionLength_mul_le cs (blockProd x 0 a) (blockProd x a b)
  have h₅ := reflectionLength_mul_le cs (blockProd x 0 b) (blockProd x b (Fin.last d))
  rw [blockProd_mul] at h₄ h₅
  rw [Fin.partialSum_zero, add_zero] at h₁
  omega

/-- The blocks of a simplex lie in the interval. -/
theorem IsIntervalSimplex.blockProd_mem {w : W} {d : ℕ} {x : Fin d → W}
    (hx : IsIntervalSimplex cs w x) {a b : Fin (d + 1)} (hab : a ≤ b) :
    blockProd x a b ∈ reflectionInterval cs w := by
  refine mem_reflectionInterval_of_mul cs (a := blockProd x 0 a)
    (c := blockProd x b (Fin.last d)) ?_ ?_
  · rw [blockProd_mul, blockProd_mul, blockProd, Fin.partialProd_zero, inv_one, one_mul,
      partialProd_last]
    exact hx.2.1
  · rw [blockProd_mul, blockProd_mul]
    have h₁ := hx.reflectionLength_blockProd cs (Fin.zero_le a)
    have h₂ := hx.reflectionLength_blockProd cs hab
    have h₃ := hx.reflectionLength_blockProd cs (Fin.le_last b)
    have h₄ := hx.reflectionLength_blockProd cs (Fin.zero_le (Fin.last d))
    rw [Fin.partialSum_zero, add_zero] at h₁ h₄
    omega

/-- A non-empty block of a simplex is non-trivial. -/
theorem IsIntervalSimplex.blockProd_ne_one {w : W} {d : ℕ} {x : Fin d → W}
    (hx : IsIntervalSimplex cs w x) {a b : Fin (d + 1)} (hab : a < b) : blockProd x a b ≠ 1 := by
  intro h
  obtain ⟨i, rfl⟩ : ∃ i : Fin d, i.castSucc = a :=
    Fin.exists_castSucc_eq.2 (hab.trans_le (Fin.le_last b)).ne
  have h₁ := hx.reflectionLength_blockProd cs hab.le
  have h₂ := hx.reflectionLength_blockProd cs (Fin.castSucc_lt_iff_succ_le.1 hab)
  rw [Fin.partialSum_succ] at h₂
  rw [h, reflectionLength_one] at h₁
  exact (hx.1 i).1 (eq_one_of_reflectionLength_eq_zero cs (by omega))

/-- Pulling back along an order embedding keeps simplices. -/
theorem IsIntervalSimplex.pull {w : W} {m d : ℕ} (θ : Fin (m + 1) ↪o Fin (d + 1))
    {x : Fin d → W} (hx : IsIntervalSimplex cs w x) :
    IsIntervalSimplex cs w (pullSimplex θ x) := by
  refine ⟨fun j => ⟨hx.blockProd_ne_one cs (θ.strictMono (Fin.castSucc_lt_succ (i := j))),
    hx.blockProd_mem cs (θ.monotone (Fin.castSucc_lt_succ (i := j)).le)⟩, ?_, ?_⟩ <;>
      rw [← partialProd_last, partialProd_pullSimplex]
  · exact hx.blockProd_mem cs (θ.monotone (Fin.zero_le _))
  · have key : ∀ j : Fin (m + 1), Fin.partialSum
        (fun i => reflectionLength cs (pullSimplex θ x i)) j +
          Fin.partialSum (fun i => reflectionLength cs (x i)) (θ 0) =
        Fin.partialSum (fun i => reflectionLength cs (x i)) (θ j) := by
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ i ih =>
        have h := hx.reflectionLength_blockProd cs (θ.monotone (Fin.castSucc_lt_succ (i := i)).le)
        rw [Fin.partialSum_succ]
        simp only [pullSimplex] at ih ⊢
        omega
    have h := hx.reflectionLength_blockProd cs (θ.monotone (Fin.zero_le (Fin.last m)))
    have h' := key (Fin.last m)
    rw [partialSum_last] at h'
    omega

/-- The semi-simplicial set of the interval complex: its `d`-simplices are the tuples
`(x₁, …, x_d)` of non-trivial elements of `[1, w]` whose product lies in `[1, w]` and has
reflection length `ℓ x₁ + ⋯ + ℓ x_d`; an order embedding of vertices sends a tuple to the
products of the blocks that it cuts out. So the outer faces drop `x₁` or `x_d` and the inner
ones multiply two neighbours.

See more: paolini-salvetti-proof-k-i p.12 ; paolini-salvetti-proof-k-i p.14
Convention: reflections have weight one; the interval is then balanced, so no such hypothesis is needed, and any `w` is allowed. -/
def intervalSimplices (w : W) : SemiSimplicialObject (Type u) where
  obj S := {x : Fin S.unop.len → W // IsIntervalSimplex cs w x}
  map f := TypeCat.ofHom fun x => ⟨pullSimplex (SemiSimplexCategory.homEquiv f.unop) x.1,
    x.2.pull cs _⟩
  map_id S := by
    ext x i
    exact blockProd_castSucc_succ x.1 i
  map_comp f g := by
    ext x i
    change pullSimplex (SemiSimplexCategory.homEquiv (g.unop ≫ f.unop)) x.1 i =
      pullSimplex (SemiSimplexCategory.homEquiv g.unop)
        (pullSimplex (SemiSimplexCategory.homEquiv f.unop) x.1) i
    rw [SemiSimplexCategory.homEquiv_comp]
    simp only [pullSimplex]
    rw [blockProd_pullSimplex]
    rfl

/-- The **interval complex** of a Coxeter system and an element `w`: the Δ-complex with a
`d`-simplex for each tuple `(x₁, …, x_d)` of non-trivial elements of `[1, w]` whose product lies
in `[1, w]` with reflection length `ℓ x₁ + ⋯ + ℓ x_d`, glued along the faces that drop `x₁`,
multiply two neighbours, or drop `x_d`, as a topological space with the quotient topology of the
disjoint union of the simplices.

See more: paolini-salvetti-proof-k-i p.12 ; paolini-salvetti-proof-k-i p.14
Convention: a point of a simplex is given by barycentric coordinates, and any `w` is allowed. -/
def IntervalComplex (w : W) : TopCat.{u} :=
  TopCat.of (SemiSimplicialObject.realization (intervalSimplices cs w))

end GarsideBaxter

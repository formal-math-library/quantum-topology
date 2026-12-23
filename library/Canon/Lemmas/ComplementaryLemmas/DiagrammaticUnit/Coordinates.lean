import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.MatrixProduct

/-!
# Coordinates of elements of Bott–Samelson bimodules

Over the fraction field of `R = Sym(𝔥^*)` an element of the Bott–Samelson bimodule of a colour
sequence is a function on the subexpressions of the sequence. This file describes the functions that
come from homogeneous elements of the bimodule itself, one colour at a time, and proves that they
can be added and multiplied by homogeneous polynomials.
-/

noncomputable section

open Module CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-! ### Polynomials -/

/-- The Coxeter group acts on the polynomials by maps of degree zero. -/
theorem polyAction_mem (w : W) {i : ℤ} {p : SymmetricAlgebra k (Dual k h)}
    (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    P.polyAction cs w p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i := by
  have key : SymmetricAlgebra.doubledIntGrading k (Dual k h) i ≤
      (SymmetricAlgebra.doubledIntGrading k (Dual k h) i).comap
        (P.polyAction cs w).toLinearMap := by
    refine iSup₂_le fun n hn => ?_
    rw [← Submodule.map_le_iff_le_comap]
    refine le_trans ?_ (le_iSup₂_of_le n hn le_rfl)
    rw [Submodule.map_pow]
    refine pow_le_pow_left' ?_ n
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    simp only [polyAction, AlgHom.toLinearMap_apply, SymmetricAlgebra.lift_ι_apply,
      LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  exact key hp

/-- The simple reflection `s` sends the linear form `γ` to `γ - γ(α_s^∨) α_s`. -/
theorem polyAction_simple_ι (s : B) (γ : Dual k h) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k (Dual k h) γ) =
      SymmetricAlgebra.ι k (Dual k h) γ -
        γ (P.coroot s) • SymmetricAlgebra.ι k (Dual k h) (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_smul, ← map_sub]
  congr 1
  ext v
  rw [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The root `α_s` divides `p - s(p)`, and the quotient has two degrees less than `p`. -/
theorem exists_root_mul_eq (s : B) {i : ℤ} {p : SymmetricAlgebra k (Dual k h)}
    (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    ∃ q ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) (i - 2),
      SymmetricAlgebra.ι k _ (P.root s) * q = p - P.polyAction cs (cs.simple s) p := by
  have mem : ∀ (n : ℕ) (p : SymmetricAlgebra k (Dual k h)),
      p ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n →
        p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 * n) := fun n p hp =>
    Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem rfl hp)
  have key : ∀ (n : ℕ) (p : SymmetricAlgebra k (Dual k h)),
      p ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n →
      ∃ q ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 * n - 2),
        SymmetricAlgebra.ι k _ (P.root s) * q = p - P.polyAction cs (cs.simple s) p := by
    intro n p hp
    induction hp using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨0, zero_mem _, by rw [AlgHom.commutes, sub_self, mul_zero]⟩
    | add x y n _ _ hx hy =>
      obtain ⟨q, hq, hq'⟩ := hx
      obtain ⟨r, hr, hr'⟩ := hy
      exact ⟨q + r, add_mem hq hr, by rw [mul_add, hq', hr', map_add]; ring⟩
    | mem_mul m hm n x hx ih =>
      obtain ⟨γ, rfl⟩ := hm
      obtain ⟨q, hq, hq'⟩ := ih
      refine ⟨γ (P.coroot s) • x +
        P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ γ) * q, add_mem ?_ ?_, ?_⟩
      · have h1 := Submodule.smul_mem _ (γ (P.coroot s)) (mem n x hx)
        convert h1 using 2
        push_cast
        ring
      · have h1 := SetLike.mul_mem_graded (polyAction_mem P cs (cs.simple s)
          (mem 1 (SymmetricAlgebra.ι k _ γ) (by rw [pow_one]; exact LinearMap.mem_range_self _ _)))
          hq
        convert h1 using 2
        push_cast
        ring
      · rw [mul_add, mul_left_comm, hq', map_mul, polyAction_simple_ι, Algebra.smul_def,
          Algebra.smul_def]
        ring
  by_cases hi : ∃ n : ℕ, 2 * (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    exact key n p ((iSup₂_le fun m hm => by
      obtain rfl : m = n := by omega
      exact le_rfl : SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 * n) ≤
        LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) hp)
  · obtain rfl : p = 0 := (Submodule.mem_bot k).1
      ((iSup₂_le fun n hn => (hi ⟨n, hn⟩).elim :
        SymmetricAlgebra.doubledIntGrading k (Dual k h) i ≤ ⊥) hp)
    exact ⟨0, zero_mem _, by rw [map_zero, sub_self, mul_zero]⟩

/-! ### Coordinates -/

variable [IsDomain k]

/-- The functions on the subexpressions of a colour sequence that are the coordinates of an element
of degree `n` of its Bott–Samelson bimodule. For one more colour `s` on the left they are the
functions with `v(0, e) = f(e)` and `v(1, e) = s(f(e) - α_s u(e))`, where `f` and `u` are
coordinates of elements of degree `n` and `n - 2` for the remaining sequence. -/
def IsCoordinate : List B → ℤ → (List Bool → FractionRing (SymmetricAlgebra k (Dual k h))) → Prop
  | [], n, v => ∃ p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) n, v [] = algebraMap _ _ p
  | s :: x, n, v => ∃ f u, IsCoordinate x n f ∧ IsCoordinate x (n - 2) u ∧
      ∀ e : List Bool, e.length = x.length → v (false :: e) = f e ∧
        v (true :: e) = P.fractionAction cs (cs.simple s) (f e - P.fractionRoot s * u e)

variable {P cs}

/-- A simple reflection acts on the rational functions by an involution. -/
theorem fractionAction_simple_simple (s : B)
    (q : FractionRing (SymmetricAlgebra k (Dual k h))) :
    P.fractionAction cs (cs.simple s) (P.fractionAction cs (cs.simple s) q) = q := by
  rw [← RingHom.comp_apply, ← fractionAction_mul, cs.simple_mul_simple_self, fractionAction_one,
    RingHom.id_apply]

/-- Only the values at the subexpressions matter. -/
theorem IsCoordinate.congr {x : List B} {n : ℤ}
    {v w : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hv : IsCoordinate P cs x n v) (h : ∀ e : List Bool, e.length = x.length → v e = w e) :
    IsCoordinate P cs x n w := by
  cases x with
  | nil =>
    obtain ⟨p, hp, hv⟩ := hv
    exact ⟨p, hp, (h [] rfl).symm.trans hv⟩
  | cons s x =>
    obtain ⟨f, u, hf, hu, hv⟩ := hv
    refine ⟨f, u, hf, hu, fun e he => ?_⟩
    rw [← h (false :: e) (by simp [he]), ← h (true :: e) (by simp [he])]
    exact hv e he

/-- Zero has the coordinates zero. -/
theorem isCoordinate_zero (x : List B) (n : ℤ) : IsCoordinate P cs x n (fun _ => 0) := by
  induction x generalizing n with
  | nil => exact ⟨0, zero_mem _, (map_zero _).symm⟩
  | cons s x ih => exact ⟨_, _, ih n, ih (n - 2), fun e _ => ⟨rfl, by simp⟩⟩

/-- Sums of coordinates are coordinates. -/
theorem IsCoordinate.add {x : List B} {n : ℤ}
    {v w : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hv : IsCoordinate P cs x n v) (hw : IsCoordinate P cs x n w) :
    IsCoordinate P cs x n (fun e => v e + w e) := by
  induction x generalizing n v w with
  | nil =>
    obtain ⟨p, hp, hv⟩ := hv
    obtain ⟨q, hq, hw⟩ := hw
    exact ⟨p + q, add_mem hp hq, by rw [map_add, ← hv, ← hw]⟩
  | cons s x ih =>
    obtain ⟨f, u, hf, hu, hv⟩ := hv
    obtain ⟨f', u', hf', hu', hw⟩ := hw
    refine ⟨_, _, ih hf hf', ih hu hu', fun e he => ⟨?_, ?_⟩⟩
    · rw [← (hv e he).1, ← (hw e he).1]
    · beta_reduce
      rw [(hv e he).2, (hw e he).2, ← map_add]
      congr 1
      ring

/-- Differences of coordinates are coordinates. -/
theorem IsCoordinate.sub {x : List B} {n : ℤ}
    {v w : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hv : IsCoordinate P cs x n v) (hw : IsCoordinate P cs x n w) :
    IsCoordinate P cs x n (fun e => v e - w e) := by
  induction x generalizing n v w with
  | nil =>
    obtain ⟨p, hp, hv⟩ := hv
    obtain ⟨q, hq, hw⟩ := hw
    exact ⟨p - q, sub_mem hp hq, by rw [map_sub, ← hv, ← hw]⟩
  | cons s x ih =>
    obtain ⟨f, u, hf, hu, hv⟩ := hv
    obtain ⟨f', u', hf', hu', hw⟩ := hw
    refine ⟨_, _, ih hf hf', ih hu hu', fun e he => ⟨?_, ?_⟩⟩
    · rw [← (hv e he).1, ← (hw e he).1]
    · beta_reduce
      rw [(hv e he).2, (hw e he).2, ← map_sub]
      congr 1
      ring

/-- The product of coordinates with a homogeneous polynomial on the left. -/
theorem IsCoordinate.polynomial_mul {x : List B} {n i : ℤ}
    {v : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hv : IsCoordinate P cs x n v) {p : SymmetricAlgebra k (Dual k h)}
    (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    IsCoordinate P cs x (i + n) (fun e => algebraMap _ _ p * v e) := by
  induction x generalizing n i v p with
  | nil =>
    obtain ⟨q, hq, hv⟩ := hv
    exact ⟨p * q, SetLike.mul_mem_graded hp hq, by rw [map_mul, ← hv]⟩
  | cons s x ih =>
    obtain ⟨f, u, hf, hu, hv⟩ := hv
    obtain ⟨q, hq, hq'⟩ := exists_root_mul_eq P cs s hp
    have h1 := ih hf hq
    have h2 := ih hu (polyAction_mem P cs (cs.simple s) hp)
    rw [show i - 2 + n = i + n - 2 by ring] at h1
    rw [show i + (n - 2) = i + n - 2 by ring] at h2
    refine ⟨_, _, ih hf hp, h1.add h2, fun e he => ⟨?_, ?_⟩⟩
    · rw [← (hv e he).1]
    · have h3 := congrArg (algebraMap _ (FractionRing (SymmetricAlgebra k (Dual k h)))) hq'
      rw [map_mul, map_sub] at h3
      beta_reduce
      rw [(hv e he).2]
      conv_lhs =>
        rw [← fractionAction_simple_simple (P := P) (cs := cs) s (algebraMap _ _ p), ← map_mul,
          fractionAction_algebraMap]
      congr 1
      rw [fractionRoot]
      linear_combination f e * h3

end ComplementaryLemmas.DiagrammaticUnit

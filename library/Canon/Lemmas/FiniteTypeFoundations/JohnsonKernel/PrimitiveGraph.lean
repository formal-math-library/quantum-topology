/-
Sections over the graph of primitive vectors of a symplectic lattice.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.BasisComplex
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Sections over the graph of primitive vectors

Let `B` be a unimodular alternating form on a lattice `H` of rank at least four. Two primitive
vectors up to sign are adjacent if they are part of a basis and their product is at most `1` in
absolute value. A family of fibres with unique lifts of edges has exactly one section through a
given point, as soon as two kinds of triangles lift: the triples that are part of a basis with
at most one nonzero product, and `u, v, u + v` for orthogonal `u, v`.

For a base vertex `e` choose `f` with product `1`. The section is built first on the orthogonal
lattice of `f`, by the height given by `e`, and then on `H`, by the height given by `f`. At a
new vertex the orthogonal neighbours already reached are connected by triangles at the vertex,
and every other neighbour is in a triangle with one of them.

## Main results

* `FiniteTypeFoundations.PrimitiveGraph.existsUnique_section`: the unique section.
* `FiniteTypeFoundations.PrimitiveGraph.section_neg`: a section does not see the signs.
-/

namespace FiniteTypeFoundations.PrimitiveGraph

open BasisComplex

variable {H : Type*} [AddCommGroup H] {B : LinearMap.BilinForm ℤ H}

/-- Adjacency: a pair in a basis of product at most `1`. -/
def Adj (B : LinearMap.BilinForm ℤ H) (u v : H) : Prop :=
  IsBasisPair u v ∧ |B u v| ≤ 1

/-- A triple in a basis with two products zero and the third at most `1`. -/
def IsSmallTriple (B : LinearMap.BilinForm ℤ H) (u v w : H) : Prop :=
  IsBasisTriple u v w ∧ ((B u v = 0 ∧ B v w = 0 ∧ |B u w| ≤ 1) ∨
    (B u v = 0 ∧ B u w = 0 ∧ |B v w| ≤ 1) ∨ (B v w = 0 ∧ B u w = 0 ∧ |B u v| ≤ 1))

/-- Fibres with signs ignored, unique and symmetric lifts of edges, and the two kinds of
triangles. -/
structure IsCovering {X : Type*} (B : LinearMap.BilinForm ℤ H) (Over : X → H → Prop)
    (R : X → X → Prop) : Prop where
  over_neg : ∀ x v, Over x v → Over x (-v)
  lift : ∀ x v w, Over x v → Adj B v w → ∃! y, Over y w ∧ R x y
  symm : ∀ x y v w, Adj B v w → Over x v → Over y w → R x y → R y x
  triangle_add : ∀ x y z u v, IsBasisPair u v → B u v = 0 → Over x u → Over y v →
    Over z (u + v) → R x y → R y z → R x z
  triangle_basis : ∀ x y z u v w, IsSmallTriple B u v w → Over x u → Over y v → Over z w →
    R x y → R y z → R x z

theorem Adj.symm (hB : B.IsAlt) {u v : H} (h : Adj B u v) : Adj B v u :=
  ⟨h.1.symm, by rw [← hB.neg_eq u v, abs_neg]; exact h.2⟩

theorem Adj.neg_right {u v : H} (h : Adj B u v) : Adj B u (-v) :=
  ⟨h.1.neg_right, by rw [map_neg, abs_neg]; exact h.2⟩

theorem adj_of_eq_zero {u v : H} (h : IsBasisPair u v) (h0 : B u v = 0) : Adj B u v :=
  ⟨h, by simp [h0]⟩

theorem mul_self_of_abs {s : ℤ} (h : |s| = 1) : s * s = 1 := by
  rcases abs_eq (zero_le_one (α := ℤ)) |>.mp h with rfl | rfl <;> rfl

section Free

variable [Module.Free ℤ H]

/-- A nonzero vector is a nonzero multiple of a primitive vector. -/
theorem exists_eq_smul {w : H} (h : w ≠ 0) :
    ∃ (d : ℤ) (z : H), d ≠ 0 ∧ w = d • z ∧ IsPrimitive z := by
  let b := Module.Free.chooseBasis ℤ H
  let ev : (H →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ := LinearMap.applyₗ w
  let d := Submodule.IsPrincipal.generator (LinearMap.range ev)
  have hdvd : ∀ φ : H →ₗ[ℤ] ℤ, d ∣ φ w := fun φ =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp (LinearMap.mem_range_self ev φ)
  have hd : d ≠ 0 := fun hd => h (b.forall_coord_eq_zero_iff.mp fun i => by
    simpa [hd] using hdvd (b.coord i))
  obtain ⟨k, hk⟩ := Submodule.IsPrincipal.generator_mem (LinearMap.range ev)
  let z := b.repr.symm ((b.repr w).mapRange (fun a => a / d) (Int.zero_ediv d))
  have hz : w = d • z := by
    apply b.repr.injective
    ext i
    simp only [z, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply,
      Finsupp.mapRange_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hdvd (b.coord i))).symm
  refine ⟨d, z, hd, hz, k, mul_left_cancel₀ hd ?_⟩
  rw [mul_one, ← smul_eq_mul, ← map_smul, ← hz]
  exact hk

/-- A vector off the line of a primitive vector gives a pair, orthogonal as the vector is. -/
theorem exists_pair_of_ne {v w : H} {φ : H →ₗ[ℤ] ℤ} (hv : φ v = 1) (hw : w - φ w • v ≠ 0) :
    ∃ (d : ℤ) (z : H), d ≠ 0 ∧ IsBasisPair v z ∧ w - φ w • v = d • z := by
  obtain ⟨d, z, hd, hz, k, hk⟩ := exists_eq_smul hw
  refine ⟨d, z, hd, ⟨φ, k - k v • φ, ⟨hv, ?_⟩, by simp [hv], ?_⟩, hz⟩ <;>
  have h0 : φ z = 0 := mul_left_cancel₀ hd (by
    rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hz]; simp [hv])
  · exact h0
  · simp [hk, h0]

/-- A vector off the span of a pair gives a triple, in the saturation of the span of the
three. -/
theorem exists_triple_of_ne {v p w : H} {φ ψ : H →ₗ[ℤ] ℤ} (hφ : φ v = 1 ∧ φ p = 0)
    (hψ : ψ v = 0 ∧ ψ p = 1) (hw : w - φ w • v - ψ w • p ≠ 0) :
    ∃ (d : ℤ) (z : H), d ≠ 0 ∧ IsBasisTriple v p z ∧ w - φ w • v - ψ w • p = d • z := by
  obtain ⟨d, z, hd, hz, k, hk⟩ := exists_eq_smul hw
  have h1 : φ z = 0 := mul_left_cancel₀ hd (by
    rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hz]; simp [hφ.1, hφ.2])
  have h2 : ψ z = 0 := mul_left_cancel₀ hd (by
    rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hz]; simp [hψ.1, hψ.2])
  exact ⟨d, z, hd, ⟨φ, ψ, k - k v • φ - k p • ψ, ⟨hφ.1, hφ.2, h1⟩, ⟨hψ.1, hψ.2, h2⟩,
    by simp [hφ.1, hψ.1], by simp [hφ.2, hψ.2], by simp [hk, h1, h2]⟩, hz⟩

/-- In rank at least four three functionals kill a primitive vector. -/
theorem exists_primitive_forall_eq_zero [Module.Finite ℤ H] (hr : 4 ≤ Module.finrank ℤ H)
    (φ₁ φ₂ φ₃ : H →ₗ[ℤ] ℤ) : ∃ z, IsPrimitive z ∧ φ₁ z = 0 ∧ φ₂ z = 0 ∧ φ₃ z = 0 := by
  have hker : LinearMap.ker (LinearMap.pi ![φ₁, φ₂, φ₃]) ≠ ⊥ := fun h => by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨d, z, hd, rfl, hz⟩ := exists_eq_smul hw0
  have h : ∀ i, (![φ₁, φ₂, φ₃] i) z = 0 := fun i => by
    have := congrFun (LinearMap.mem_ker.mp hw) i
    simpa [hd] using this
  exact ⟨z, hz, h 0, h 1, h 2⟩

end Free

/-- A vector orthogonal to two vectors of product `±1` completes them to a triple. -/
theorem triple_of_orthogonal (hB : B.IsAlt) {v u p : H} (h : |B v u| = 1) (hp : IsPrimitive p)
    (hvp : B v p = 0) (hup : B u p = 0) : IsBasisTriple v u p := by
  obtain ⟨k, hk⟩ := hp
  have hss := mul_self_of_abs h
  have huv : B u v = -B v u := (hB.neg_eq v u).symm
  refine ⟨-(B v u) • B u, B v u • B v,
    k - k v • (-(B v u) • B u) - k u • (B v u • B v),
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [hB.self_eq_zero, huv, hvp, hup, hk, hss]

variable {X : Type*} {Over : X → H → Prop} {R : X → X → Prop}

namespace IsCovering

variable (hC : IsCovering B Over R)
include hC

theorem lift_unique {x y y' : X} {v w : H} (hx : Over x v) (h : Adj B v w)
    (hy : Over y w) (hy' : Over y' w) (hxy : R x y) (hxy' : R x y') : y = y' :=
  (hC.lift x v w hx h).unique ⟨hy, hxy⟩ ⟨hy', hxy'⟩

theorem triangle {x y z : X} {u v : H} {a b : ℤ} (ha : IsUnit a) (hb : IsUnit b)
    (h : IsBasisPair u v) (h0 : B u v = 0) (hx : Over x u) (hy : Over y v)
    (hz : Over z (a • u + b • v)) (hxy : R x y) (hyz : R y z) : R x z := by
  have hu : Over x (a • u) := by
    rcases Int.isUnit_iff.mp ha with rfl | rfl
    · simpa using hx
    · simpa using hC.over_neg x u hx
  have hv : Over y (b • v) := by
    rcases Int.isUnit_iff.mp hb with rfl | rfl
    · simpa using hy
    · simpa using hC.over_neg y v hy
  have huv : IsBasisPair (a • u) (b • v) := by
    simpa using ((h.smul_add hb 0).symm.smul_add ha 0).symm
  exact hC.triangle_add x y z _ _ huv (by simp [h0]) hu hv hz hxy hyz

end IsCovering

/-- A section on a set of primitive vectors. -/
structure IsSectionOn (B : LinearMap.BilinForm ℤ H) (Over : X → H → Prop) (R : X → X → Prop)
    (K : Set H) (s : H → X) : Prop where
  over : ∀ v ∈ K, Over (s v) v
  neg : ∀ v ∈ K, s (-v) = s v
  edge : ∀ u ∈ K, ∀ v ∈ K, Adj B u v → R (s u) (s v)

theorem IsSectionOn.mono {K K' : Set H} {s : H → X} (h : IsSectionOn B Over R K s)
    (hK : K' ⊆ K) : IsSectionOn B Over R K' s :=
  ⟨fun v hv => h.over v (hK hv), fun v hv => h.neg v (hK hv),
    fun u hu v hv => h.edge u (hK hu) v (hK hv)⟩

/-- An orthogonal neighbour in the lattice `W`. -/
def IsNode (B : LinearMap.BilinForm ℤ H) (W : Submodule ℤ H) (v p : H) : Prop :=
  p ∈ W ∧ IsBasisPair v p ∧ B v p = 0

theorem IsNode.smul_add {W : Submodule ℤ H} {v p : H} (hB : B.IsAlt) (hv : v ∈ W)
    (h : IsNode B W v p) {b : ℤ} (hb : IsUnit b) (a : ℤ) : IsNode B W v (a • v + b • p) :=
  ⟨W.add_mem (W.smul_mem _ hv) (W.smul_mem _ h.1), h.2.1.smul_add hb a,
    by simp [hB.self_eq_zero, h.2.2]⟩

/-- What a step of the construction needs to add the vertices of `N` to those of `K`. -/
structure IsExtension (B : LinearMap.BilinForm ℤ H) (W : Submodule ℤ H) (K N : Set H) :
    Prop where
  saturated : ∀ (d : ℤ) z, d ≠ 0 → d • z ∈ W → z ∈ W
  subset : ∀ v ∈ K ∪ N, IsPrimitive v ∧ v ∈ W
  neg_known : ∀ v ∈ K, -v ∈ K
  neg_new : ∀ v ∈ N, -v ∈ N
  disjoint : ∀ v ∈ N, v ∉ K
  exists_node : ∀ v ∈ N, ∃ p, IsNode B W v p
  exists_known : ∀ v ∈ N, ∀ p, IsNode B W v p → ∃ j : ℤ, j • v + (1 : ℤ) • p ∈ K
  class_bound : ∀ v ∈ N, ∀ p q (a b : ℤ), IsNode B W v p → p ∈ K → q ∈ K → IsUnit b →
    q = a • v + b • p → |a| ≤ 1
  exists_middle : ∀ v ∈ N, ∀ u ∈ K ∪ N, |B v u| = 1 →
    ∃ p ∈ K, IsPrimitive p ∧ B v p = 0 ∧ B u p = 0
  exists_partner : ∀ v ∈ N, ∀ p p₀, IsNode B W v p → IsNode B W v p₀ → 2 ≤ |B p p₀| →
    ∃ z ∈ W, IsBasisTriple v p z ∧ B v z = 0 ∧ |B p z| ≤ 1
  exists_difference : ∀ v ∈ N, ∀ v' ∈ N, B v v' = 0 → IsBasisPair v v' →
    ∃ c : ℤ, IsUnit c ∧ c • v + (1 : ℤ) • v' ∈ K

variable (hC : IsCovering B Over R) (hB : B.IsAlt)

section Step

variable [Module.Free ℤ H] {W : Submodule ℤ H} {K N : Set H}

include hB in
/-- The orthogonal neighbours are connected through triangles at the vertex. -/
theorem node_connected (hE : IsExtension B W K N) {v : H} (hv : v ∈ N) {Q : H → Prop}
    {p₀ : H} (h₀ : IsNode B W v p₀) (hQ₀ : Q p₀)
    (htriple : ∀ p q, IsNode B W v p → IsNode B W v q → IsBasisTriple v p q → |B p q| ≤ 1 →
      Q p → Q q)
    (hclass : ∀ p (a b : ℤ), IsNode B W v p → IsUnit b → Q p → Q (a • v + b • p)) :
    ∀ p, IsNode B W v p → Q p := by
  have hvW := (hE.subset v (Or.inr hv)).2
  obtain ⟨hp₀W, hpair₀, hvp₀⟩ := h₀
  obtain ⟨f₀, g₀, hf₀, g1, g2⟩ := id hpair₀
  have horth : ∀ n p, IsNode B W v p → B p p₀ = 0 → (g₀ p).natAbs = n → Q p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp hpp hn
      by_cases hg : g₀ p = 0
      · exact htriple p₀ p ⟨hp₀W, hpair₀, hvp₀⟩ hp
          (hp.2.1.triple g1 hg g2).swap_right (by rw [← hB.neg_eq p p₀, hpp]; simp) hQ₀
      obtain ⟨φ, ψ, hφ, hψ⟩ := id hp.2.1
      by_cases hz0 : p₀ - φ p₀ • v - ψ p₀ • p = 0
      · set a := φ p₀
        set b := ψ p₀
        have hab : p₀ = a • v + b • p := by
          rw [sub_sub, sub_eq_zero] at hz0
          exact hz0
        have hbg : b * g₀ p = 1 := by simpa [hab, g1] using g2
        have hb : IsUnit b := .of_mul_eq_one _ hbg
        have hp' : p = (-(a * b)) • v + b • p₀ := by
          rw [hab, smul_add, smul_smul, smul_smul, Int.isUnit_mul_self hb, one_smul, ← add_assoc,
            ← add_smul, mul_comm b a, neg_add_cancel, zero_smul, zero_add]
        rw [hp']
        exact hclass p₀ _ b ⟨hp₀W, hpair₀, hvp₀⟩ hb hQ₀
      obtain ⟨d, z, hd, hz, hzeq⟩ := exists_triple_of_ne hφ hψ hz0
      have hzW : z ∈ W := hE.saturated d z hd (hzeq ▸
        W.sub_mem (W.sub_mem hp₀W (W.smul_mem _ hvW)) (W.smul_mem _ hp.1))
      have hval : ∀ u, B u v = 0 → B u p = 0 → B u p₀ = 0 → B u z = 0 :=
        fun u h1 h2 h3 => mul_left_cancel₀ hd (by
          rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hzeq]; simp [h1, h2, h3])
      have hpv : B p v = 0 := by rw [← hB.neg_eq v p, hp.2.2, neg_zero]
      have hp₀v : B p₀ v = 0 := by rw [← hB.neg_eq v p₀, hvp₀, neg_zero]
      have hp₀p : B p₀ p = 0 := by rw [← hB.neg_eq p p₀, hpp, neg_zero]
      have hvz := hval v (hB.self_eq_zero v) hp.2.2 hvp₀
      have hpz := hval p hpv (hB.self_eq_zero p) hpp
      have hzp₀ : B z p₀ = 0 := by
        rw [← hB.neg_eq p₀ z, hval p₀ hp₀v hp₀p (hB.self_eq_zero p₀), neg_zero]
      set z' := -(g₀ z / g₀ p) • p + (1 : ℤ) • z with hz'def
      have hz' : IsBasisTriple v z' p := by
        exact (hz.rotate.smul_add isUnit_one (-(g₀ z / g₀ p))).rotate.rotate.swap_right
      have hnode : IsNode B W v z' := ⟨W.add_mem (W.smul_mem _ hp.1) (W.smul_mem _ hzW),
        hz'.pair_left, by simp [hz'def, hp.2.2, hvz]⟩
      refine htriple z' p hnode hp hz' ?_ (ih _ ?_ z' hnode ?_ rfl)
      · rw [← hB.neg_eq p z']
        simp [hz'def, hB.self_eq_zero, hpz]
      · have h1 := Int.emod_nonneg (g₀ z) hg
        have h2 := Int.emod_lt_abs (g₀ z) hg
        rw [Int.abs_eq_natAbs] at h2
        have he : g₀ z' = g₀ z % g₀ p := by simp [hz'def, Int.emod_def]; ring
        omega
      · simp [hz'def, hpp, hzp₀]
  suffices H : ∀ n p, IsNode B W v p → (B p p₀).natAbs = n → Q p from fun p hp => H _ p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn
    by_cases h0 : B p p₀ = 0
    · exact horth _ p hp h0 rfl
    by_cases h1 : |B p p₀| = 1
    · have hk : (B p p₀ • B p) p₀ = 1 := by simp [mul_self_of_abs h1]
      have hpv : B p v = 0 := by rw [← hB.neg_eq v p, hp.2.2, neg_zero]
      refine htriple p₀ p ⟨hp₀W, hpair₀, hvp₀⟩ hp
        (hp.2.1.triple (by simp [hpv]) (by simp [hB.self_eq_zero]) hk).swap_right ?_ hQ₀
      rw [← hB.neg_eq p p₀, abs_neg, h1]
    · have h2 : 2 ≤ |B p p₀| := by
        have := abs_pos.mpr h0
        omega
      obtain ⟨z, hzW, hz, hvz, hpz⟩ :=
        hE.exists_partner v hv p p₀ hp ⟨hp₀W, hpair₀, hvp₀⟩ h2
      set z' := -(B z p₀ / B p p₀) • p + (1 : ℤ) • z with hz'def
      have hz' : IsBasisTriple v z' p := by
        exact (hz.rotate.smul_add isUnit_one (-(B z p₀ / B p p₀))).rotate.rotate.swap_right
      have hnode : IsNode B W v z' := ⟨W.add_mem (W.smul_mem _ hp.1) (W.smul_mem _ hzW),
        hz'.pair_left, by simp [hz'def, hp.2.2, hvz]⟩
      refine htriple z' p hnode hp hz' ?_ (ih _ ?_ z' hnode rfl)
      · rw [← hB.neg_eq p z', abs_neg]
        simpa [hz'def, hB.self_eq_zero] using hpz
      · have h3 := Int.emod_nonneg (B z p₀) h0
        have h4 := Int.emod_lt_abs (B z p₀) h0
        rw [Int.abs_eq_natAbs] at h4
        have he : B z' p₀ = B z p₀ % B p p₀ := by simp [hz'def, Int.emod_def]; ring
        omega

include hC hB in
/-- All known neighbours of a new vertex lift to one point over it. -/
theorem exists_common_lift (hE : IsExtension B W K N) {s : H → X}
    (hs : IsSectionOn B Over R K s) {v : H} (hv : v ∈ N) :
    ∃ x, Over x v ∧ ∀ u ∈ K, Adj B v u → R (s u) x := by
  have hvW := (hE.subset v (Or.inr hv)).2
  have hpW : ∀ u ∈ K, u ∈ W := fun u hu => (hE.subset u (Or.inl hu)).2
  obtain ⟨p, hp⟩ := hE.exists_node v hv
  obtain ⟨j, hj⟩ := hE.exists_known v hv p hp
  set p₀ := j • v + (1 : ℤ) • p with hp₀
  have hn₀ : IsNode B W v p₀ := hp.smul_add hB hvW isUnit_one j
  obtain ⟨x, ⟨hx, hxR⟩, -⟩ := hC.lift (s p₀) p₀ v (hs.over _ hj)
    ((adj_of_eq_zero hn₀.2.1 hn₀.2.2).symm hB)
  refine ⟨x, hx, ?_⟩
  let Q : H → Prop := fun p => ∀ a b : ℤ, IsUnit b → a • v + b • p ∈ K →
    R (s (a • v + b • p)) x
  have hzero : ∀ p, IsNode B W v p → p ∈ K → R (s p) x := by
    intro q hq hqK
    suffices hQ : Q q by simpa using hQ 0 1 isUnit_one (by simpa using hqK)
    refine node_connected hB hE hv hn₀ ?_ ?_ ?_ q hq
    · intro a b hb hK
      have ha := hE.class_bound v hv p₀ _ a b hn₀ hj hK hb rfl
      by_cases ha0 : a = 0
      · subst ha0
        rcases Int.isUnit_iff.mp hb with rfl | rfl
        · simpa using hxR
        · simpa [hs.neg p₀ hj] using hxR
      · have hau : IsUnit a := Int.isUnit_iff.mpr (by rw [abs_le] at ha; omega)
        set z := a • v + b • p₀ with hz
        have hz0 : B p₀ v = 0 := by rw [← hB.neg_eq v p₀, hn₀.2.2, neg_zero]
        have hpz : IsBasisPair z p₀ := by
          have := (hn₀.2.1.symm.smul_add hau b).symm
          rwa [add_comm, ← hz] at this
        have hzp : B z p₀ = 0 := by simp [hz, hn₀.2.2, hB.self_eq_zero]
        have hvz : v = a • z + (-(a * b)) • p₀ := by
          rw [hz, smul_add, smul_smul, smul_smul, Int.isUnit_mul_self hau, one_smul, add_assoc,
            ← add_smul, add_neg_cancel, zero_smul, add_zero]
        refine hC.triangle hau (hau.mul hb).neg hpz hzp (hs.over _ hK) (hs.over _ hj)
          (by rw [← hvz]; exact hx) (hs.edge _ hK _ hj (adj_of_eq_zero hpz hzp)) hxR
    · intro p q hp hq hpq hsmall hQp a b hb hK
      obtain ⟨i, hi⟩ := hE.exists_known v hv p hp
      have h3 : IsBasisTriple v (a • v + b • q) (i • v + (1 : ℤ) • p) :=
        (((hpq.smul_add isUnit_one i).swap_right).smul_add hb a)
      have hbb := Int.isUnit_iff.mp hb
      have habs : |B (a • v + b • q) (i • v + (1 : ℤ) • p)| ≤ 1 := by
        have : B q v = 0 := by rw [← hB.neg_eq v q, hq.2.2, neg_zero]
        rcases hbb with rfl | rfl <;>
          simpa [hB.self_eq_zero, hp.2.2, this, ← hB.neg_eq p q] using hsmall
      refine hC.triangle_basis (s (a • v + b • q)) _ x _ _ _
        ⟨h3.rotate, Or.inr (Or.inr ⟨?_, ?_, habs⟩)⟩ (hs.over _ hK) (hs.over _ hi) hx
        (hs.edge _ hK _ hi ⟨h3.rotate.pair_left, habs⟩) (hQp i 1 isUnit_one hi)
      · rw [← hB.neg_eq v, (hp.smul_add hB hvW isUnit_one i).2.2, neg_zero]
      · rw [← hB.neg_eq v, (hq.smul_add hB hvW hb a).2.2, neg_zero]
    · intro p a' b' _ hb' hQp a b hb hK
      have he : a • v + b • (a' • v + b' • p) = (a + b * a') • v + (b * b') • p := by
        simp [smul_add, smul_smul, add_smul, add_assoc]
      rw [he] at hK ⊢
      exact hQp _ _ (hb.mul hb') hK
  intro u hu hvu
  by_cases h0 : B v u = 0
  · exact hzero u ⟨hpW u hu, hvu.1, h0⟩ hu
  have h1 : |B v u| = 1 := le_antisymm hvu.2 (by have := abs_pos.mpr h0; omega)
  obtain ⟨q, hq, hqp, hvq, huq⟩ := hE.exists_middle v hv u (Or.inl hu) h1
  have h3 := triple_of_orthogonal hB h1 hqp hvq huq
  have hqv : B q v = 0 := by rw [← hB.neg_eq v q, hvq, neg_zero]
  refine hC.triangle_basis (s u) (s q) x u q v
    ⟨h3.rotate, Or.inl ⟨huq, hqv, by rw [← hB.neg_eq v u, abs_neg, h1]⟩⟩
    (hs.over u hu) (hs.over q hq) hx
    (hs.edge u hu q hq (adj_of_eq_zero h3.rotate.pair_left huq))
    (hzero q ⟨hpW q hq, h3.swap_right.pair_left, hvq⟩ hq)

include hC hB in
theorem exists_extend (hE : IsExtension B W K N) {s : H → X}
    (hs : IsSectionOn B Over R K s) :
    ∃ s', IsSectionOn B Over R (K ∪ N) s' ∧ ∀ v ∈ K, s' v = s v := by
  classical
  have hex : ∀ v, ∃ x, v ∈ N → Over x v ∧ ∀ u ∈ K, Adj B v u → R (s u) x := fun v => by
    by_cases hv : v ∈ N
    · obtain ⟨x, hx⟩ := exists_common_lift hC hB hE hs hv
      exact ⟨x, fun _ => hx⟩
    · exact ⟨s v, fun h => absurd h hv⟩
  choose t ht using hex
  let s' : H → X := fun v => if v ∈ K then s v else t v
  have hold : ∀ v ∈ K, s' v = s v := fun v h => if_pos h
  have hnew : ∀ v ∈ N, s' v = t v := fun v h => if_neg (hE.disjoint v h)
  refine ⟨s', ⟨fun v hv => ?_, fun v hv => ?_, fun u hu v hv huv => ?_⟩, hold⟩
  · rcases hv with h | h
    · rw [hold v h]; exact hs.over v h
    · rw [hnew v h]; exact (ht v h).1
  · rcases hv with h | h
    · rw [hold v h, hold _ (hE.neg_known v h)]; exact hs.neg v h
    · rw [hnew v h, hnew _ (hE.neg_new v h)]
      obtain ⟨p, hp⟩ := hE.exists_node v h
      obtain ⟨j, hj⟩ := hE.exists_known v h p hp
      have hn := hp.smul_add hB (hE.subset v (Or.inr h)).2 isUnit_one j
      have hadj := adj_of_eq_zero hn.2.1 hn.2.2
      exact hC.lift_unique (hs.over _ hj) (hadj.symm hB)
        (by simpa using hC.over_neg _ _ (ht _ (hE.neg_new v h)).1) (ht v h).1
        ((ht _ (hE.neg_new v h)).2 _ hj ((hadj.symm hB).neg_right.symm hB))
        ((ht v h).2 _ hj hadj)
  · rcases hu with h | h <;> rcases hv with h' | h'
    · rw [hold u h, hold v h']; exact hs.edge u h v h' huv
    · rw [hold u h, hnew v h']; exact (ht v h').2 u h (huv.symm hB)
    · rw [hnew u h, hold v h']
      exact hC.symm _ _ _ _ (huv.symm hB) (hs.over v h') (ht u h).1 ((ht u h).2 v h' huv)
    · rw [hnew u h, hnew v h']
      by_cases h0 : B u v = 0
      · obtain ⟨c, hc, hz⟩ := hE.exists_difference u h v h' h0 huv.1
        set z := c • u + (1 : ℤ) • v with hzdef
        have huz : IsBasisPair u z := huv.1.smul_add isUnit_one c
        have hvz : IsBasisPair v z := by
          have := huv.1.symm.smul_add hc 1
          rwa [add_comm, ← hzdef] at this
        have h1 : B u z = 0 := by simp [hzdef, h0, hB.self_eq_zero]
        have h2 : B v z = 0 := by simp [hzdef, hB.self_eq_zero, ← hB.neg_eq u v, h0]
        have hwv : v = (-c) • u + (1 : ℤ) • z := by
          rw [hzdef, one_smul, one_smul, ← add_assoc, ← add_smul, neg_add_cancel, zero_smul,
            zero_add]
        refine hC.triangle hc.neg isUnit_one huz h1 (ht u h).1 (hs.over z hz)
          (by rw [← hwv]; exact (ht v h').1) ?_ ((ht v h').2 z hz (adj_of_eq_zero hvz h2))
        exact hC.symm _ _ _ _ ((adj_of_eq_zero huz h1).symm hB) (hs.over z hz) (ht u h).1
          ((ht u h).2 z hz (adj_of_eq_zero huz h1))
      · have h1 : |B u v| = 1 := le_antisymm huv.2 (by have := abs_pos.mpr h0; omega)
        obtain ⟨q, hq, hqp, huq, hvq⟩ := hE.exists_middle u h v (Or.inr h') h1
        have h3 := triple_of_orthogonal hB h1 hqp huq hvq
        have hqv : B q v = 0 := by rw [← hB.neg_eq v q, hvq, neg_zero]
        have hadj := adj_of_eq_zero h3.swap_right.pair_left huq
        exact hC.triangle_basis (t u) (s q) (t v) u q v
          ⟨h3.swap_right, Or.inl ⟨huq, hqv, h1.le⟩⟩ (ht u h).1 (hs.over q hq) (ht v h').1
          (hC.symm _ _ _ _ (hadj.symm hB) (hs.over q hq) (ht u h).1 ((ht u h).2 q hq hadj))
          ((ht v h').2 q hq (adj_of_eq_zero h3.rotate.pair_left hvq))

include hC hB in
omit [Module.Free ℤ H] in
theorem eqOn_extend (hE : IsExtension B W K N) {s t : H → X}
    (hs : IsSectionOn B Over R (K ∪ N) s) (ht : IsSectionOn B Over R (K ∪ N) t)
    (h : ∀ v ∈ K, s v = t v) {v : H} (hv : v ∈ K ∪ N) : s v = t v := by
  rcases hv with hv | hv
  · exact h v hv
  obtain ⟨p, hp⟩ := hE.exists_node v hv
  obtain ⟨j, hj⟩ := hE.exists_known v hv p hp
  have hn := hp.smul_add hB (hE.subset v (Or.inr hv)).2 isUnit_one j
  have hadj := (adj_of_eq_zero hn.2.1 hn.2.2).symm hB
  refine hC.lift_unique (hs.over _ (Or.inl hj)) hadj (hs.over v (Or.inr hv))
    (ht.over v (Or.inr hv)) (hs.edge _ (Or.inl hj) v (Or.inr hv) hadj) ?_
  rw [h _ hj]
  exact ht.edge _ (Or.inl hj) v (Or.inr hv) hadj

end Step

/-- Sections on an increasing sequence of sets combine. -/
theorem exists_sectionOn_iUnion {K : ℕ → Set H} (hK : Monotone K)
    (hneg : ∀ n, ∀ v ∈ K n, -v ∈ K n) {s₀ : H → X} (h₀ : IsSectionOn B Over R (K 0) s₀)
    (hstep : ∀ n s, IsSectionOn B Over R (K n) s →
      ∃ s', IsSectionOn B Over R (K (n + 1)) s' ∧ ∀ v ∈ K n, s' v = s v) :
    ∃ s, IsSectionOn B Over R (⋃ n, K n) s ∧ ∀ v ∈ K 0, s v = s₀ v := by
  classical
  choose F hF hF' using hstep
  let S : ∀ n, {s // IsSectionOn B Over R (K n) s} := fun n =>
    Nat.rec ⟨s₀, h₀⟩ (fun k s => ⟨F k s.1 s.2, hF k s.1 s.2⟩) n
  have hagree : ∀ n m, n ≤ m → ∀ v ∈ K n, (S m).1 v = (S n).1 v := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih => exact fun v hv => (hF' m _ _ v (hK hm hv)).trans (ih v hv)
  let s : H → X := fun v => if h : ∃ n, v ∈ K n then (S (Nat.find h)).1 v else s₀ v
  have hval : ∀ n v, v ∈ K n → s v = (S n).1 v := fun n v hv => by
    have h : ∃ n, v ∈ K n := ⟨n, hv⟩
    simp only [s, dif_pos h]
    exact (hagree _ n (Nat.find_le hv) v (Nat.find_spec h)).symm
  refine ⟨s, ⟨fun v hv => ?_, fun v hv => ?_, fun u hu v hv huv => ?_⟩, fun v hv => hval 0 v hv⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    rw [hval n v hn]; exact (S n).2.over v hn
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    rw [hval n v hn, hval n _ (hneg n v hn)]; exact (S n).2.neg v hn
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hv
    rw [hval _ u (hK (le_max_left n m) hn), hval _ v (hK (le_max_right n m) hm)]
    exact (S _).2.edge u (hK (le_max_left n m) hn) v (hK (le_max_right n m) hm) huv

/-- The vectors orthogonal to `f`. -/
def orth (B : LinearMap.BilinForm ℤ H) (f : H) : Submodule ℤ H :=
  LinearMap.ker (B f)

/-- The vertices orthogonal to `f` up to height `n` for `e`, with `f`. -/
def lowSet (B : LinearMap.BilinForm ℤ H) (e f : H) (n : ℕ) : Set H :=
  {v | IsPrimitive v ∧ B f v = 0 ∧ ((B e v).natAbs ≤ n ∨ v = f ∨ v = -f)}

/-- The vertices up to height `n` for `f`. -/
def highSet (B : LinearMap.BilinForm ℤ H) (f : H) (n : ℕ) : Set H :=
  {v | IsPrimitive v ∧ (B f v).natAbs ≤ n}

theorem neg_mem_lowSet {e f v : H} {n : ℕ} (h : v ∈ lowSet B e f n) :
    -v ∈ lowSet B e f n :=
  ⟨h.1.neg, by simp [h.2.1], h.2.2.elim (fun h => Or.inl (by simpa using h))
    fun h => Or.inr (h.elim (fun h => Or.inr (by rw [h])) fun h => Or.inl (by simp [h]))⟩

theorem neg_mem_highSet {f v : H} {n : ℕ} (h : v ∈ highSet B f n) : -v ∈ highSet B f n :=
  ⟨h.1.neg, by simpa using h.2⟩

theorem saturated_orth (f : H) (d : ℤ) (z : H) (hd : d ≠ 0) (h : d • z ∈ orth B f) :
    z ∈ orth B f := by
  simpa [orth, hd] using h

theorem abs_le_one_of_combination {n : ℕ} {a lv lp lq b : ℤ} (hv : lv.natAbs = n + 1)
    (hb : IsUnit b) (hq : lq = a * lv + b * lp) (hle : lp.natAbs + lq.natAbs < 2 * (n + 1)) :
    |a| ≤ 1 := by
  have h1 : (a * lv).natAbs ≤ lp.natAbs + lq.natAbs := by
    rcases Int.isUnit_iff.mp hb with rfl | rfl <;> omega
  rw [Int.natAbs_mul, hv] at h1
  by_contra hc
  have h2 : 2 * (n + 1) ≤ a.natAbs * (n + 1) :=
    Nat.mul_le_mul_right _ (by rw [Int.abs_eq_natAbs] at hc; omega)
  omega

theorem emod_natAbs_le {n : ℕ} {lv : ℤ} (hv : lv.natAbs = n + 1) (x : ℤ) :
    (-(x / lv) * lv + x).natAbs ≤ n := by
  have hne : lv ≠ 0 := by omega
  have h1 := Int.emod_nonneg x hne
  have h2 := Int.emod_lt_abs x hne
  rw [Int.abs_eq_natAbs] at h2
  have he : -(x / lv) * lv + x = x % lv := by simp [Int.emod_def]; ring
  omega

section Stages

variable [Module.Free ℤ H] {e f : H}

include hB in
/-- The step on the orthogonal lattice of `f`. -/
theorem isExtension_low (hef : B e f = 1) (n : ℕ) :
    IsExtension B (orth B f) (lowSet B e f n) (lowSet B e f (n + 1) \ lowSet B e f n) := by
  have hfe : B f e = -1 := by rw [← hB.neg_eq e f, hef]
  have hfp : IsPrimitive f := ⟨B e, hef⟩
  have hff : f ∈ lowSet B e f n := ⟨hfp, hB.self_eq_zero f, Or.inr (Or.inl rfl)⟩
  have hnew : ∀ v ∈ lowSet B e f (n + 1) \ lowSet B e f n,
      (B e v).natAbs = n + 1 ∧ v ≠ f ∧ v ≠ -f := fun v hv => by
    obtain ⟨⟨hp, h0, h⟩, hn⟩ := hv
    have hn' : ¬((B e v).natAbs ≤ n ∨ v = f ∨ v = -f) := fun hh => hn ⟨hp, h0, hh⟩
    push Not at hn'
    exact ⟨by rcases h with h | h | h <;> first | omega | simp_all, hn'.2⟩
  -- `f` is off the span of a new vertex.
  have hoff : ∀ v ∈ lowSet B e f (n + 1) \ lowSet B e f n, ∀ φ : H →ₗ[ℤ] ℤ,
      φ v = 1 → f - φ f • v ≠ 0 := fun v hv φ _ h => by
    obtain ⟨-, hne, hne'⟩ := hnew v hv
    have hf : f = φ f • v := sub_eq_zero.mp h
    have hmul : φ f * B e v = 1 := by
      rw [← hef]
      conv_rhs => rw [hf]
      simp
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hmul) with h1 | h1
    · exact hne (by rw [hf, h1, one_smul])
    · exact hne' (by rw [hf, h1]; simp)
  refine ⟨saturated_orth f, ?_, fun v hv => neg_mem_lowSet hv,
    fun v hv => ⟨neg_mem_lowSet hv.1, fun h => hv.2 (by simpa using neg_mem_lowSet h)⟩,
    fun v hv => hv.2, fun v hv => ?_, fun v hv p hp => ?_,
    fun v hv p q a b hp hpK hqK hb hq => ?_, fun v hv u hu huv => ?_,
    fun v hv p p₀ hp hp₀ h2 => ?_, fun v hv v' hv' h0 hpair => ?_⟩
  · rintro v (hv | hv)
    · exact ⟨hv.1, hv.2.1⟩
    · exact ⟨hv.1.1, hv.1.2.1⟩
  · obtain ⟨φ, hφ⟩ := hv.1.1
    obtain ⟨d, z, hd, hz, hzeq⟩ := exists_pair_of_ne hφ (hoff v hv φ hφ)
    have hfv : B f v = 0 := hv.1.2.1
    have hvf : B v f = 0 := by rw [← hB.neg_eq f v, hfv, neg_zero]
    refine ⟨z, saturated_orth f d z hd (hzeq ▸ ?_), hz, mul_left_cancel₀ hd ?_⟩
    · simp [orth, hB.self_eq_zero, hfv]
    · rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hzeq]
      simp [hB.self_eq_zero, hvf]
  · obtain ⟨hh, -⟩ := hnew v hv
    have hfv : B f v = 0 := hv.1.2.1
    have hp0 : B f p = 0 := hp.1
    refine ⟨-(B e p / B e v), (hp.2.1.smul_add isUnit_one _).primitive_right, by simp [hfv, hp0],
      Or.inl ?_⟩
    simpa using emod_natAbs_le hh (B e p)
  · obtain ⟨hh, hne, hne'⟩ := hnew v hv
    have hlin : B e q = a * B e v + b * B e p := by simp [hq]
    have hf1 : ∀ w, w = f ∨ w = -f → (B e w).natAbs = 1 := by
      rintro w (rfl | rfl) <;> simp [hef]
    rcases hpK.2.2 with h1 | h1 <;> rcases hqK.2.2 with h2 | h2
    · exact abs_le_one_of_combination hh hb hlin (by omega)
    · have := hf1 q h2
      exact abs_le_one_of_combination hh hb hlin (by omega)
    · have := hf1 p h1
      exact abs_le_one_of_combination hh hb hlin (by omega)
    · obtain ⟨φ, ψ, ⟨hφv, hφp⟩, -⟩ := hp.2.1
      have hφf : φ f = 0 := by rcases h1 with h1 | h1 <;> simpa [h1] using hφp
      have hφq : φ q = 0 := by rcases h2 with h2 | h2 <;> simp [h2, hφf]
      have ha : φ q = a := by simp [hq, hφv, hφp]
      simp [← ha, hφq]
  · have hf : ∀ w, B f w = 0 → B w f = 0 := fun w h => by rw [← hB.neg_eq f w, h, neg_zero]
    refine ⟨f, hff, hfp, hf v hv.1.2.1, hf u ?_⟩
    rcases hu with hu | hu
    · exact hu.2.1
    · exact hu.1.2.1
  · obtain ⟨φ, ψ, hφ, hψ⟩ := id hp.2.1
    have hfv : B f v = 0 := hv.1.2.1
    have hfp' : B f p = 0 := hp.1
    have hvf : B v f = 0 := by rw [← hB.neg_eq f v, hfv, neg_zero]
    have hpf : B p f = 0 := by rw [← hB.neg_eq f p, hfp', neg_zero]
    have hpv : B p v = 0 := by rw [← hB.neg_eq v p, hp.2.2, neg_zero]
    have hne : f - φ f • v - ψ f • p ≠ 0 := fun h => by
      have hf : f = φ f • v + ψ f • p := by
        rw [sub_sub, sub_eq_zero] at h
        exact h
      have hb : ψ f * B p p₀ = 0 := by
        have hf0 : B f p₀ = 0 := hp₀.1
        rw [hf] at hf0
        simpa [hp₀.2.2] using hf0
      have h0 : ψ f = 0 := (mul_eq_zero.mp hb).resolve_right fun h => by simp [h] at h2
      exact hoff v hv φ hφ.1 (by simpa [h0] using h)
    obtain ⟨d, z, hd, hz, hzeq⟩ := exists_triple_of_ne hφ hψ hne
    refine ⟨z, saturated_orth f d z hd (hzeq ▸ ?_), hz, mul_left_cancel₀ hd ?_, ?_⟩
    · simp [orth, hB.self_eq_zero, hfv, hfp']
    · rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hzeq]
      simp [hB.self_eq_zero, hvf, hp.2.2]
    · have : B p z = 0 := mul_left_cancel₀ hd (by
        rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hzeq]
        simp [hB.self_eq_zero, hpf, hpv])
      simp [this]
  · obtain ⟨hh, -⟩ := hnew v hv
    obtain ⟨hh', -⟩ := hnew v' hv'
    rcases Int.natAbs_eq_natAbs_iff.mp (hh'.trans hh.symm) with h | h
    · exact ⟨-1, isUnit_one.neg, (hpair.smul_add isUnit_one _).primitive_right,
        by simp [hv.1.2.1, hv'.1.2.1], Or.inl (by simp [h])⟩
    · exact ⟨1, isUnit_one, (hpair.smul_add isUnit_one _).primitive_right,
        by simp [hv.1.2.1, hv'.1.2.1], Or.inl (by simp [h])⟩

include hB in
/-- The step on the whole lattice. -/
theorem isExtension_high [Module.Finite ℤ H] (hr : 4 ≤ Module.finrank ℤ H)
    (hU : ∀ φ : H →ₗ[ℤ] ℤ, ∃ z, ∀ x, B x z = φ x) (f : H) (n : ℕ) :
    IsExtension B ⊤ (highSet B f n) (highSet B f (n + 1) \ highSet B f n) := by
  have hnew : ∀ v ∈ highSet B f (n + 1) \ highSet B f n, (B f v).natAbs = n + 1 := fun v hv => by
    have hn : ¬(B f v).natAbs ≤ n := fun h => hv.2 ⟨hv.1.1, h⟩
    have := hv.1.2
    omega
  refine ⟨fun _ _ _ _ => trivial, ?_, fun v hv => neg_mem_highSet hv,
    fun v hv => ⟨neg_mem_highSet hv.1, fun h => hv.2 (by simpa using neg_mem_highSet h)⟩,
    fun v hv => hv.2, fun v hv => ?_, fun v hv p hp => ?_,
    fun v hv p q a b _ hpK hqK hb hq => ?_, fun v hv u _ _ => ?_,
    fun v hv p p₀ hp _ _ => ?_, fun v hv v' hv' _ hpair => ?_⟩
  · rintro v (hv | hv)
    · exact ⟨hv.1, trivial⟩
    · exact ⟨hv.1.1, trivial⟩
  · obtain ⟨φ, hφ⟩ := hv.1.1
    obtain ⟨z, ⟨k, hk⟩, h1, h2, -⟩ := exists_primitive_forall_eq_zero hr φ (B v) 0
    exact ⟨z, trivial, ⟨φ, k - k v • φ, ⟨hφ, h1⟩, by simp [hφ], by simp [hk, h1]⟩, h2⟩
  · refine ⟨-(B f p / B f v), (hp.2.1.smul_add isUnit_one _).primitive_right, ?_⟩
    simpa using emod_natAbs_le (hnew v hv) (B f p)
  · have := hpK.2
    have := hqK.2
    exact abs_le_one_of_combination (lp := B f p) (lq := B f q) (hnew v hv) hb (by simp [hq])
      (by omega)
  · obtain ⟨z, hz, h1, h2, h3⟩ := exists_primitive_forall_eq_zero hr (B v) (B u) (B f)
    exact ⟨z, ⟨hz, by simp [h3]⟩, hz, h1, h2⟩
  · obtain ⟨φ, ψ, hφ, hψ⟩ := id hp.2.1
    obtain ⟨z, hz⟩ := hU ψ
    have hpz : B p z = 1 := (hz p).trans hψ.2
    have hpv : B p v = 0 := by rw [← hB.neg_eq v p, hp.2.2, neg_zero]
    refine ⟨z, trivial, hp.2.1.triple (l := B p) hpv (hB.self_eq_zero p) hpz, ?_, by simp [hpz]⟩
    exact (hz v).trans hψ.1
  · rcases Int.natAbs_eq_natAbs_iff.mp ((hnew v' hv').trans (hnew v hv).symm) with h | h
    · exact ⟨-1, isUnit_one.neg, (hpair.smul_add isUnit_one _).primitive_right, by simp [h]⟩
    · exact ⟨1, isUnit_one, (hpair.smul_add isUnit_one _).primitive_right, by simp [h]⟩

omit [Module.Free ℤ H] in
theorem union_diff_lowSet (n : ℕ) :
    lowSet B e f n ∪ lowSet B e f (n + 1) \ lowSet B e f n = lowSet B e f (n + 1) :=
  Set.union_sdiff_cancel fun _ hv => ⟨hv.1, hv.2.1, hv.2.2.imp_left fun h => h.trans n.le_succ⟩

omit [Module.Free ℤ H] in
theorem union_diff_highSet (n : ℕ) :
    highSet B f n ∪ highSet B f (n + 1) \ highSet B f n = highSet B f (n + 1) :=
  Set.union_sdiff_cancel fun _ hv => ⟨hv.1, hv.2.trans n.le_succ⟩

include hB in
omit [Module.Free ℤ H] in
/-- The vertices of height zero are orthogonal neighbours of `f`. -/
theorem adj_of_mem_lowSet_zero (hef : B e f = 1) {v : H} (hv : IsPrimitive v) (hfv : B f v = 0)
    (hev : (B e v).natAbs ≤ 0) : Adj B f v ∧ B v f = 0 :=
  ⟨adj_of_eq_zero (hv.pair (l := B e) (by omega) hef) hfv,
    by rw [← hB.neg_eq f v, hfv, neg_zero]⟩

include hC hB in
omit [Module.Free ℤ H] in
theorem exists_sectionOn_low_zero (hef : B e f = 1) {y₀ : X} (hy₀ : Over y₀ f) :
    ∃ s, IsSectionOn B Over R (lowSet B e f 0) s ∧ s f = y₀ := by
  classical
  have hlift : ∀ v, ∃ y, (IsPrimitive v ∧ B f v = 0 ∧ (B e v).natAbs ≤ 0) →
      Over y v ∧ R y₀ y := fun v => by
    by_cases h : IsPrimitive v ∧ B f v = 0 ∧ (B e v).natAbs ≤ 0
    · obtain ⟨y, hy, -⟩ := hC.lift y₀ f v hy₀ (adj_of_mem_lowSet_zero hB hef h.1 h.2.1 h.2.2).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨y₀, fun h' => absurd h' h⟩
  choose t ht using hlift
  let s : H → X := fun v => if v = f ∨ v = -f then y₀ else t v
  have hsf : ∀ v, v = f ∨ v = -f → s v = y₀ := fun v h => if_pos h
  have hst : ∀ v, (B e v).natAbs ≤ 0 → s v = t v := fun v h =>
    if_neg fun h' => by rcases h' with rfl | rfl <;> simp [hef] at h
  have hedge : ∀ w, w = f ∨ w = -f → ∀ v, IsPrimitive v → B f v = 0 → (B e v).natAbs ≤ 0 →
      R (s w) (s v) := fun w hw v h1 h2 h3 => by
    rw [hsf w hw, hst v h3]
    exact (ht v ⟨h1, h2, h3⟩).2
  have hover : ∀ v ∈ lowSet B e f 0, Over (s v) v := by
    rintro v ⟨h1, h2, h3 | h3⟩
    · rw [hst v h3]; exact (ht v ⟨h1, h2, h3⟩).1
    · rw [hsf v h3]
      rcases h3 with rfl | rfl
      · exact hy₀
      · exact hC.over_neg _ _ hy₀
  refine ⟨s, ⟨hover, ?_, ?_⟩, hsf f (Or.inl rfl)⟩
  · rintro v ⟨h1, h2, h3 | h3⟩
    · have h4 : (B e (-v)).natAbs ≤ 0 := by simpa using h3
      rw [hst v h3, hst _ h4]
      exact hC.lift_unique hy₀ (adj_of_mem_lowSet_zero hB hef h1 h2 h3).1
        (by simpa using hC.over_neg _ _ (ht (-v) ⟨h1.neg, by simp [h2], h4⟩).1)
        (ht v ⟨h1, h2, h3⟩).1 (ht (-v) ⟨h1.neg, by simp [h2], h4⟩).2 (ht v ⟨h1, h2, h3⟩).2
    · rw [hsf v h3, hsf (-v) (h3.symm.imp (fun h => by simp [h]) fun h => by simp [h])]
  · rintro u ⟨u1, u2, u3 | u3⟩ v ⟨v1, v2, v3 | v3⟩ huv
    · have hu := adj_of_mem_lowSet_zero hB hef u1 u2 u3
      rw [hst u u3, hst v v3]
      exact hC.triangle_basis _ _ _ u f v
        ⟨(huv.1.triple (l := B e) (by omega) (by omega) hef).swap_right,
          Or.inl ⟨hu.2, v2, huv.2⟩⟩ (ht u ⟨u1, u2, u3⟩).1 hy₀ (ht v ⟨v1, v2, v3⟩).1
        (hC.symm _ _ _ _ hu.1 hy₀ (ht u ⟨u1, u2, u3⟩).1 (ht u ⟨u1, u2, u3⟩).2)
        (ht v ⟨v1, v2, v3⟩).2
    · exact hC.symm _ _ _ _ (huv.symm hB) (hover v ⟨v1, v2, Or.inr v3⟩)
        (hover u ⟨u1, u2, Or.inl u3⟩) (hedge v v3 u u1 u2 u3)
    · exact hedge u u3 v v1 v2 v3
    · obtain ⟨φ, ψ, ⟨h1, h1'⟩, -⟩ := huv.1
      rcases u3 with rfl | rfl <;> rcases v3 with rfl | rfl <;> simp_all

end Stages

include hC hB in
/-- A section takes the same value at opposite vectors. -/
theorem section_neg [Module.Free ℤ H] [Module.Finite ℤ H] (hr : 4 ≤ Module.finrank ℤ H)
    {s : {v : H // IsPrimitive v} → X} (ho : ∀ v, Over (s v) v.1)
    (he : ∀ v w, Adj B v.1 w.1 → R (s v) (s w)) (v : {v : H // IsPrimitive v}) :
    s ⟨-v.1, v.2.neg⟩ = s v := by
  obtain ⟨φ, hφ⟩ := v.2
  obtain ⟨z, ⟨k, hk⟩, h1, h2, -⟩ := exists_primitive_forall_eq_zero hr φ (B v.1) 0
  have hadj := (adj_of_eq_zero (B := B) (u := v.1) (v := z)
    ⟨φ, k - k v.1 • φ, ⟨hφ, h1⟩, by simp [hφ], by simp [hk, h1]⟩ h2).symm hB
  exact hC.lift_unique (ho ⟨z, k, hk⟩) hadj
    (by simpa using hC.over_neg _ _ (ho ⟨-v.1, v.2.neg⟩)) (ho v)
    (he ⟨z, k, hk⟩ ⟨-v.1, v.2.neg⟩ hadj.neg_right) (he ⟨z, k, hk⟩ v hadj)

include hC hB in
/-- **The section lemma.** Over the primitive vectors of a symplectic lattice of rank at least
four there is exactly one section through a given point. -/
theorem existsUnique_section [Module.Free ℤ H] [Module.Finite ℤ H]
    (hr : 4 ≤ Module.finrank ℤ H) (hU : ∀ φ : H →ₗ[ℤ] ℤ, ∃ z, ∀ x, B x z = φ x)
    {e : H} (he : IsPrimitive e) {x₀ : X} (hx₀ : Over x₀ e) :
    ∃! s : {v : H // IsPrimitive v} → X, (∀ v, Over (s v) v.1) ∧
      (∀ v w, Adj B v.1 w.1 → R (s v) (s w)) ∧ s ⟨e, he⟩ = x₀ := by
  classical
  obtain ⟨φ, hφ⟩ := id he
  obtain ⟨f, hf⟩ := hU φ
  have hef : B e f = 1 := (hf e).trans hφ
  have hfe : B f e = -1 := by rw [← hB.neg_eq e f, hef]
  have hadj : Adj B e f :=
    ⟨⟨-(B f), B e, ⟨by simp [hfe], by simp [hB.self_eq_zero]⟩, hB.self_eq_zero e, hef⟩,
      by simp [hef]⟩
  obtain ⟨y₀, ⟨hy₀, hy₀R⟩, -⟩ := hC.lift x₀ e f hx₀ hadj
  obtain ⟨s₀, hs₀, hs₀f⟩ := exists_sectionOn_low_zero hC hB hef hy₀
  have hmono : Monotone (lowSet B e f) := fun n m h v hv =>
    ⟨hv.1, hv.2.1, hv.2.2.imp_left fun h' => h'.trans h⟩
  obtain ⟨s₁, hs₁, hs₁0⟩ := exists_sectionOn_iUnion hmono (fun _ _ h => neg_mem_lowSet h) hs₀
    fun n s hs => by
      obtain ⟨s', h1, h2⟩ := exists_extend hC hB (isExtension_low hB hef n) hs
      rw [union_diff_lowSet] at h1
      exact ⟨s', h1, h2⟩
  have hbase : highSet B f 0 ⊆ ⋃ n, lowSet B e f n := fun v hv =>
    Set.mem_iUnion.mpr ⟨(B e v).natAbs, hv.1, by have := hv.2; omega, Or.inl le_rfl⟩
  obtain ⟨s, hs, hs0⟩ := exists_sectionOn_iUnion (K := highSet B f)
    (fun n m h v hv => ⟨hv.1, hv.2.trans h⟩) (fun _ _ h => neg_mem_highSet h) (hs₁.mono hbase)
    fun n s hs => by
      obtain ⟨s', h1, h2⟩ := exists_extend hC hB (isExtension_high hB hr hU f n) hs
      rw [union_diff_highSet] at h1
      exact ⟨s', h1, h2⟩
  have hall : ∀ v, IsPrimitive v → v ∈ ⋃ n, highSet B f n := fun v hv =>
    Set.mem_iUnion.mpr ⟨_, hv, le_rfl⟩
  have hfp : IsPrimitive f := hadj.1.primitive_right
  have hff : f ∈ lowSet B e f 0 := ⟨hfp, hB.self_eq_zero f, Or.inr (Or.inl rfl)⟩
  have hsf : s f = y₀ := by
    rw [hs0 f ⟨hfp, by simp [hB.self_eq_zero]⟩, hs₁0 f hff, hs₀f]
  have hse : s e = x₀ :=
    hC.lift_unique hy₀ (hadj.symm hB) (hs.over e (hall e he)) hx₀
      (hsf ▸ hs.edge f (hall f hfp) e (hall e he) (hadj.symm hB))
      (hC.symm _ _ _ _ hadj hx₀ hy₀ hy₀R)
  refine ⟨fun v => s v.1, ⟨fun v => hs.over v.1 (hall _ v.2),
    fun v w h => hs.edge v.1 (hall _ v.2) w.1 (hall _ w.2) h, hse⟩, ?_⟩
  rintro t ⟨hto, hte, ht0⟩
  let T : H → X := fun v => if h : IsPrimitive v then t ⟨v, h⟩ else x₀
  have hT : ∀ v (h : IsPrimitive v), T v = t ⟨v, h⟩ := fun v h => dif_pos h
  have hTs : IsSectionOn B Over R {v | IsPrimitive v} T := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · rw [hT v hv]; exact hto _
    · rw [hT v hv, hT _ (IsPrimitive.neg hv)]; exact section_neg hC hB hr hto hte ⟨v, hv⟩
    · rw [hT u hu, hT v hv]; exact hte ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hSs : IsSectionOn B Over R {v | IsPrimitive v} s := hs.mono fun v hv => hall v hv
  have hTf : T f = y₀ := by
    rw [hT f hfp]
    exact hC.lift_unique hx₀ hadj (hto _) hy₀ (ht0 ▸ hte ⟨e, he⟩ ⟨f, hfp⟩ hadj) hy₀R
  have hlow : ∀ n, ∀ v ∈ lowSet B e f n, T v = s v := by
    intro n
    induction n with
    | zero =>
      rintro v ⟨h1, h2, h3 | rfl | rfl⟩
      · have ha := (adj_of_mem_lowSet_zero hB hef h1 h2 h3).1
        exact hC.lift_unique hy₀ ha (hTs.over v h1) (hSs.over v h1)
          (hTf ▸ hTs.edge f hfp v h1 ha) (hsf ▸ hSs.edge f hfp v h1 ha)
      · rw [hTf, hsf]
      · rw [hTs.neg f hfp, hSs.neg f hfp, hTf, hsf]
    | succ n ih =>
      intro v hv
      rw [← union_diff_lowSet] at hv
      have hsub : lowSet B e f n ∪ lowSet B e f (n + 1) \ lowSet B e f n ⊆
          {v | IsPrimitive v} := by
        rintro u (hu | hu)
        · exact hu.1
        · exact hu.1.1
      exact eqOn_extend hC hB (isExtension_low hB hef n) (hTs.mono hsub) (hSs.mono hsub) ih hv
  have hhigh : ∀ n, ∀ v ∈ highSet B f n, T v = s v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hbase hv)
      exact hlow m v hm
    | succ n ih =>
      intro v hv
      rw [← union_diff_highSet] at hv
      have hsub : highSet B f n ∪ highSet B f (n + 1) \ highSet B f n ⊆
          {v | IsPrimitive v} := by
        rintro u (hu | hu)
        · exact hu.1
        · exact hu.1.1
      exact eqOn_extend hC hB (isExtension_high hB hr hU f n) (hTs.mono hsub) (hSs.mono hsub)
        ih hv
  funext v
  rw [← hT v.1 v.2]
  exact hhigh _ v.1 ⟨v.2, le_rfl⟩

end FiniteTypeFoundations.PrimitiveGraph

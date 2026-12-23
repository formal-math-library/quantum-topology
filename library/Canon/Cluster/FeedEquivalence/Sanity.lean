import Canon.Cluster.FeedEquivalence
import Canon.Cluster.FeedTransformation.Sanity
import Canon.Cluster.SaturatedCoordinateGroupoid.Sanity
import Canon.Skein.Cluster.Ensemble.Seed

/-!
# Tests for cluster equivalence of feeds

Cluster equivalence is an equivalence relation, so the classes `|f|` partition the feeds.  It
contains the mutations of Fock and Goncharov along a bijection of the index sets and the feed
isomorphisms, in particular the automorphisms, and it is the smallest such relation.

The feed of type `B₂` is equivalent to its mutation, and no relabelling relates the two; the
feed `0 → 1 ← 2` of type `A₃` is equivalent to the oriented triangle, which is two mutations and
not one step away; the feed of type `A₂` is not equivalent to the feed with two indices and no
arrows, to the feed of the Kronecker quiver, to the feed of type `B₂`, to a feed on three
indices, or to the feed with the same exchange matrix and the multipliers `2`; the linear feed
of type `A₃` is not equivalent to the acyclic triangle.  Equivalent feeds have the same multipliers up to a
bijection, so the integer multipliers of the source are preserved.

On the feeds of the older part of the library, with a fixed index set and integer multipliers, the relation
is `ClusterAlgebra.Feed.ClusterEquivalent`, and it is the equivalence of feeds used for the
saturated coordinate groupoid.
-/

namespace Cluster.RationalFeed.FeedEquivalenceSanity

open ClusterTransformation

universe u

section Relation

variable {I J L : Type u} [Finite I] [Finite J] [Finite L]

/-- Every feed is equivalent to itself. -/
theorem isClusterEquivalent_refl (f : RationalFeed I) : f.IsClusterEquivalent f :=
  nonempty_refl f

/-- Cluster equivalence is symmetric. -/
theorem isClusterEquivalent_symm {f : RationalFeed I} {g : RationalFeed J}
    (h : f.IsClusterEquivalent g) : g.IsClusterEquivalent f :=
  nonempty_symm h

/-- Cluster equivalence is transitive. -/
theorem isClusterEquivalent_trans {f : RationalFeed I} {g : RationalFeed J} {h : RationalFeed L}
    (h₁ : f.IsClusterEquivalent g) (h₂ : g.IsClusterEquivalent h) : f.IsClusterEquivalent h :=
  nonempty_trans h₁ h₂

/-- On the feeds with a given index set cluster equivalence is an equivalence relation. -/
theorem equivalence_isClusterEquivalent :
    Equivalence fun f g : RationalFeed I => f.IsClusterEquivalent g :=
  ⟨isClusterEquivalent_refl, isClusterEquivalent_symm, isClusterEquivalent_trans⟩

/-- The classes of two feeds with the same index set, among the feeds with this index set, are
equal if and only if the feeds are equivalent. -/
theorem setOf_isClusterEquivalent_eq_iff (f g : RationalFeed I) :
    {x : RationalFeed I | f.IsClusterEquivalent x} = {x | g.IsClusterEquivalent x} ↔
      f.IsClusterEquivalent g := by
  constructor
  · intro h
    have hg : g ∈ {x : RationalFeed I | f.IsClusterEquivalent x} := by
      rw [h]
      exact isClusterEquivalent_refl g
    exact hg
  · intro h
    ext x
    exact ⟨fun hx => isClusterEquivalent_trans (isClusterEquivalent_symm h) hx,
      fun hx => isClusterEquivalent_trans h hx⟩

end Relation

section Generators

variable {I J : Type u} [Finite I] [Finite J]

/-- The mutation of a feed on its index set is a mutation along the identity bijection in the
sense of Fock and Goncharov. -/
theorem isMutation_mutation (f : RationalFeed I) (k : I) :
    f.IsMutation (mutation f k) k (Equiv.refl I) :=
  ⟨fun _ => rfl, fun _ _ h => mutation_ε_of_eq f h,
    fun _ _ ha hb h => mutation_ε_of_mul_nonpos f ha hb h,
    fun _ _ ha hb h => mutation_ε_of_mul_pos f ha hb h⟩

/-- A mutation along a bijection in the sense of Fock and Goncharov is the mutation on the
index set followed by the relabelling along the bijection. -/
theorem isRelabelling_of_isMutation {f : RationalFeed I} {g : RationalFeed J} {k : I}
    {μ : I ≃ J} (h : f.IsMutation g k μ) : IsRelabelling μ (mutation f k) g := by
  refine ⟨fun a b => ?_, h.1⟩
  by_cases hc : a = k ∨ b = k
  · rw [h.2.1 a b hc, mutation_ε_of_eq f hc]
  · rw [not_or] at hc
    rcases le_or_gt (f.ε a k * f.ε k b) 0 with h0 | h0
    · rw [h.2.2.1 a b hc.1 hc.2 h0, mutation_ε_of_mul_nonpos f hc.1 hc.2 h0]
    · rw [h.2.2.2 a b hc.1 hc.2 h0, mutation_ε_of_mul_pos f hc.1 hc.2 h0]

/-- A mutation of Fock and Goncharov, a bijection `μ` of the index sets with
`ε' (μ a) (μ b) = -ε a b` if `a = k` or `b = k`, `ε' (μ a) (μ b) = ε a b` if
`ε a k * ε k b ≤ 0` and `ε' (μ a) (μ b) = ε a b + |ε a k| * ε k b` otherwise, relates
equivalent feeds. -/
theorem isClusterEquivalent_of_isMutation {f : RationalFeed I} {g : RationalFeed J} {k : I}
    {μ : I ≃ J} (h : f.IsMutation g k μ) : f.IsClusterEquivalent g :=
  ⟨relabel (mutate nil k) μ (isRelabelling_of_isMutation h)⟩

/-- Isomorphic feeds are equivalent. -/
theorem isClusterEquivalent_of_isIsomorphism {f : RationalFeed I} {g : RationalFeed J}
    {σ : I ≃ J} (h : f.IsIsomorphism g σ) : f.IsClusterEquivalent g :=
  ⟨relabel nil σ h⟩

/-- Cluster equivalence is the smallest relation that contains the mutations of Fock and
Goncharov and the feed isomorphisms and is reflexive and transitive: the feeds equivalent to
`f` are those that lie in every class of feeds that contains `f` and is closed under mutations
along bijections and under feed isomorphisms. -/
theorem isClusterEquivalent_iff_forall (f : RationalFeed I) (g : RationalFeed J) :
    f.IsClusterEquivalent g ↔
      ∀ P : ∀ {K : Type u} [Finite K], RationalFeed K → Prop, P f →
        (∀ {K K' : Type u} [Finite K] [Finite K'] (x : RationalFeed K) (x' : RationalFeed K')
          (k : K) (μ : K ≃ K'), x.IsMutation x' k μ → P x → P x') →
        (∀ {K K' : Type u} [Finite K] [Finite K'] (x : RationalFeed K) (x' : RationalFeed K')
          (σ : K ≃ K'), x.IsIsomorphism x' σ → P x → P x') → P g := by
  constructor
  · rintro ⟨c⟩ P hf hm hr
    induction c with
    | nil => exact hf
    | mutate c k ih => exact hm _ _ k (Equiv.refl _) (isMutation_mutation _ k) ih
    | relabel c σ hσ ih => exact hr _ _ σ hσ ih
  · intro hP
    exact hP (fun x => f.IsClusterEquivalent x) (isClusterEquivalent_refl f)
      (fun x x' k μ hμ hx => isClusterEquivalent_trans hx (isClusterEquivalent_of_isMutation hμ))
      (fun x x' σ hσ hx =>
        isClusterEquivalent_trans hx (isClusterEquivalent_of_isIsomorphism hσ))

end Generators

section Examples

/-- The feed of type `A₂`: two indices joined by one arrow, with multipliers `1`. -/
def typeA2 : RationalFeed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The feed of type `B₂`, with exchange matrix `!![0, 1; -2, 0]` and multipliers `2` and
`1`. -/
def typeB2 : RationalFeed (Fin 2) where
  ε := !![0, 1; -2, 0]
  d := ![2, 1]
  d_pos i := by fin_cases i <;> simp
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The feed of type `A₃` with the linear orientation `0 → 1 → 2`. -/
def typeA3 : RationalFeed (Fin 3) where
  ε := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The feed on two indices with no arrows and multipliers `1`. -/
def isolated : RationalFeed (Fin 2) where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by simp

/-- The feed of type `A₃` with both arrows pointing to the middle index, `0 → 1 ← 2`. -/
def typeA3Sink : RationalFeed (Fin 3) where
  ε := !![0, 1, 0; -1, 0, -1; 0, 1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The feed with the exchange matrix of type `A₂` and both multipliers `2`. -/
def typeA2Double : RationalFeed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := fun _ => 2
  d_pos _ := two_pos
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The feed of type `B₂` is equivalent to its mutation in the direction `0`, whose exchange
matrix is `!![0, -1; 2, 0]`. -/
theorem isClusterEquivalent_typeB2_mutation :
    typeB2.IsClusterEquivalent (mutation typeB2 0) ∧ (mutation typeB2 0).ε = !![0, -1; 2, 0] :=
  ⟨nonempty_mutation b2 0, b2_mutation_zero.1⟩

/-- No relabelling relates the feed of type `B₂` and its mutation: equivalent feeds need not be
isomorphic. -/
theorem not_isRelabelling_typeB2_mutation (σ : Fin 2 ≃ Fin 2) :
    ¬ IsRelabelling σ typeB2 (mutation typeB2 0) :=
  b2_not_isRelabelling σ

/-- The linear feed of type `A₃` is equivalent to a feed whose exchange matrix is that of the
oriented triangle. -/
theorem exists_isClusterEquivalent_typeA3_triangle : ∃ g : RationalFeed (Fin 3),
    g.ε = !![0, -1, 1; 1, 0, -1; -1, 1, 0] ∧ typeA3.IsClusterEquivalent g :=
  exists_a3_triangle

/-- A composite of two mutations: the feed `0 → 1 ← 2` is equivalent to its mutation in the
direction `0` followed by the mutation in the direction `1`, whose exchange matrix is that of
the oriented triangle `0 → 1 → 2 → 0`. -/
theorem isClusterEquivalent_typeA3Sink_triangle :
    (mutation (mutation typeA3Sink 0) 1).ε = !![0, 1, -1; -1, 0, 1; 1, -1, 0] ∧
      typeA3Sink.IsClusterEquivalent (mutation (mutation typeA3Sink 0) 1) := by
  refine ⟨?_, ⟨mutate (mutate nil 0) 1⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutation, mutationMatrix, typeA3Sink]

/-- One step does not lead from the feed `0 → 1 ← 2` to the oriented triangle: the triangle is
not a relabelling of this feed or of one of its three mutations, which have no arrow between
`0` and `2`. -/
theorem not_isRelabelling_typeA3Sink_triangle (σ : Fin 3 ≃ Fin 3) :
    ¬ IsRelabelling σ typeA3Sink (mutation (mutation typeA3Sink 0) 1) ∧
      ∀ k, ¬ IsRelabelling σ (mutation typeA3Sink k) (mutation (mutation typeA3Sink 0) 1) := by
  have key : ∀ f : RationalFeed (Fin 3), f.ε 0 2 = 0 →
      ¬ IsRelabelling σ f (mutation (mutation typeA3Sink 0) 1) := by
    intro f h0 h
    have h1 := h.1 0 2
    rw [h0, isClusterEquivalent_typeA3Sink_triangle.1] at h1
    have hne : σ 0 ≠ σ 2 := fun hc => absurd (σ.injective hc) (by decide)
    generalize σ 0 = a at h1 hne
    generalize σ 2 = b at h1 hne
    fin_cases a <;> fin_cases b <;> simp at h1 hne
  refine ⟨key _ (by simp [typeA3Sink]), fun k => key _ ?_⟩
  fin_cases k <;> simp [mutation, mutationMatrix, typeA3Sink]

/-- The multipliers are part of a feed: the feeds with the exchange matrix of type `A₂` and
the multipliers `1` and `2` are not equivalent. -/
theorem not_isClusterEquivalent_typeA2_typeA2Double :
    ¬ typeA2.IsClusterEquivalent typeA2Double := by
  rintro ⟨c⟩
  obtain ⟨σ, hσ⟩ := c.exists_equiv_d
  have h0 := hσ 0
  simp [typeA2, typeA2Double] at h0

/-- The feed of type `A₂` is not equivalent to the feed with two indices and no arrows. -/
theorem not_isClusterEquivalent_typeA2_isolated : ¬ typeA2.IsClusterEquivalent isolated :=
  not_nonempty_a2_isolated2

/-- The feed of type `A₂` is not equivalent to the feed of type `B₂`. -/
theorem not_isClusterEquivalent_typeA2_typeB2 : ¬ typeA2.IsClusterEquivalent typeB2 :=
  not_nonempty_a2_b2

/-- The feed of type `A₂` is not equivalent to a feed on three indices. -/
theorem not_isClusterEquivalent_typeA2_typeA3 : ¬ typeA2.IsClusterEquivalent typeA3 :=
  not_nonempty_a2_a3

end Examples

section Invariants

variable {I J : Type u} [Finite I] [Finite J]

/-- Equivalent feeds have the same multipliers up to a bijection of the index sets. -/
theorem exists_equiv_d_of_isClusterEquivalent {f : RationalFeed I} {g : RationalFeed J}
    (h : f.IsClusterEquivalent g) : ∃ σ : I ≃ J, ∀ i, g.d (σ i) = f.d i :=
  h.elim fun c => c.exists_equiv_d

/-- The feeds of the source, whose multipliers are positive integers, are only equivalent to
feeds of the source. -/
theorem exists_nat_of_isClusterEquivalent {f : RationalFeed I} {g : RationalFeed J}
    (h : f.IsClusterEquivalent g) (hf : ∀ i, ∃ n : ℕ, f.d i = n) (j : J) : ∃ n : ℕ, g.d j = n := by
  obtain ⟨σ, hσ⟩ := exists_equiv_d_of_isClusterEquivalent h
  obtain ⟨n, hn⟩ := hf (σ.symm j)
  exact ⟨n, by rw [← hn, ← hσ, σ.apply_symm_apply]⟩

/-- The feeds with no arrows are only equivalent to feeds with no arrows. -/
theorem ε_eq_zero_iff_of_isClusterEquivalent {f : RationalFeed I} {g : RationalFeed J}
    (h : f.IsClusterEquivalent g) : f.ε = 0 ↔ g.ε = 0 :=
  h.elim fun c => c.ε_eq_zero_iff

end Invariants

section Classes

variable {I J : Type u} [Finite I] [Finite J]

/-- Cluster transformations can be rearranged: a feed equivalent to `f` is a relabelling of a
feed on the index set of `f` that lies in every set of such feeds which contains `f` and is
closed under mutation. -/
theorem exists_isRelabelling_of_isClusterEquivalent {f : RationalFeed I} {g : RationalFeed J}
    (h : f.IsClusterEquivalent g) (P : RationalFeed I → Prop) (hf : P f)
    (hP : ∀ x k, P x → P (mutation x k)) :
    ∃ (σ : I ≃ J) (x : RationalFeed I), P x ∧ IsRelabelling σ x g := by
  obtain ⟨c⟩ := h
  induction c with
  | nil => exact ⟨Equiv.refl I, f, hf, isRelabelling_refl f⟩
  | mutate c k ih =>
    obtain ⟨σ, x, hx, hσ⟩ := ih
    refine ⟨σ, mutation x (σ.symm k), hP _ _ hx, ?_⟩
    have h' := isRelabelling_mutation hσ (σ.symm k)
    rwa [σ.apply_symm_apply] at h'
  | relabel c τ hτ ih =>
    obtain ⟨σ, x, hx, hσ⟩ := ih
    exact ⟨σ.trans τ, x, hx, hσ.trans hτ⟩

/-- A common divisor of the entries of the exchange matrix divides the entries of every
equivalent feed. -/
theorem dvd_ε_of_isClusterEquivalent {f : RationalFeed I} {g : RationalFeed J}
    (h : f.IsClusterEquivalent g) (m : ℤ) (hf : ∀ a b, m ∣ f.ε a b) (a b : J) : m ∣ g.ε a b := by
  obtain ⟨σ, x, hx, hσ⟩ := exists_isRelabelling_of_isClusterEquivalent h
    (fun x => ∀ a b, m ∣ x.ε a b) hf fun x k hx a b => by
      by_cases hc : a = k ∨ b = k
      · rw [mutation_ε_of_eq x hc]
        exact dvd_neg.2 (hx a b)
      · rw [not_or] at hc
        rw [mutation_ε_of_ne x hc.1 hc.2]
        exact dvd_add (dvd_add (hx a b) (dvd_mul_of_dvd_right (hx k b) _))
          (dvd_mul_of_dvd_left (hx a k) _)
  rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, hσ.1]
  exact hx _ _

/-- The feed of the Kronecker quiver, two arrows `0 → 1`, with multipliers `1`. -/
def kronecker : RationalFeed (Fin 2) where
  ε := !![0, 2; -2, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- Feeds with the same multipliers and with arrows need not be equivalent: the feed of the
Kronecker quiver is not equivalent to the feed of type `A₂`, because its entries are even. -/
theorem not_isClusterEquivalent_kronecker_typeA2 : ¬ kronecker.IsClusterEquivalent typeA2 := by
  intro h
  have h2 := dvd_ε_of_isClusterEquivalent h 2
    (fun a b => by fin_cases a <;> fin_cases b <;> simp [kronecker]) 0 1
  simp [typeA2] at h2

/-- The skew-symmetric matrix on three indices with the entries `a`, `b` and `c` at `(0, 1)`,
`(1, 2)` and `(2, 0)`. -/
def cyclicMatrix (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, a, -c; -a, 0, b; c, -b, 0]

/-- The entries `a`, `b` and `c` of `cyclicMatrix` are at most `1` in absolute value and, if
none is zero, go round the triangle in one direction: these are the path quivers, the oriented
triangles and the quivers with fewer arrows. -/
abbrev IsTypeA3Data (a b c : ℤ) : Prop :=
  a ∈ Finset.Icc (-1 : ℤ) 1 ∧ b ∈ Finset.Icc (-1 : ℤ) 1 ∧ c ∈ Finset.Icc (-1 : ℤ) 1 ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 → a = b ∧ b = c)

set_option synthInstance.maxSize 1024 in
/-- The mutation formula preserves the data of `IsTypeA3Data`. -/
theorem isTypeA3Data_mutation : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, IsTypeA3Data a b c → ∀ k : Fin 3,
      let m := matrixMutation id (cyclicMatrix a b c) k
      IsTypeA3Data (m 0 1) (m 1 2) (m 2 0) ∧ m = cyclicMatrix (m 0 1) (m 1 2) (m 2 0) := by
  decide +kernel

/-- The feed with an acyclic triangle, `0 → 1 → 2` and `0 → 2`, with multipliers `1`. -/
def acyclicTriangle : RationalFeed (Fin 3) where
  ε := !![0, 1, 1; -1, 0, 1; -1, -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The orientation of the arrows matters: the oriented triangle is equivalent to the linear
feed of type `A₃`, and the acyclic triangle, which has the same entries up to sign, is not. -/
theorem not_isClusterEquivalent_typeA3_acyclicTriangle :
    ¬ typeA3.IsClusterEquivalent acyclicTriangle := by
  intro h
  obtain ⟨σ, x, ⟨a, b, c, hd, hx⟩, hσ⟩ := exists_isRelabelling_of_isClusterEquivalent h
    (fun x => ∃ a b c, IsTypeA3Data a b c ∧ x.ε = cyclicMatrix a b c)
    ⟨1, 1, 0, by decide, by simp [typeA3, cyclicMatrix]⟩ fun x k ⟨a, b, c, hd, hx⟩ => by
      have hm := isTypeA3Data_mutation a hd.1 b hd.2.1 c hd.2.2.1 hd k
      refine ⟨_, _, _, hm.1, ?_⟩
      rw [mutation_ε, hx]
      exact hm.2
  have h01 := hσ.1 0 1
  have h12 := hσ.1 1 2
  have h20 := hσ.1 2 0
  rw [hx] at h01 h12 h20
  have hne : σ 0 ≠ σ 1 ∧ σ 1 ≠ σ 2 ∧ σ 2 ≠ σ 0 :=
    ⟨fun e => absurd (σ.injective e) (by decide), fun e => absurd (σ.injective e) (by decide),
      fun e => absurd (σ.injective e) (by decide)⟩
  have key : ∀ p q r : Fin 3, p ≠ q → q ≠ r → r ≠ p →
      let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 1; -1, 0, 1; -1, -1, 0]
      M p q ≠ 0 ∧ M q r ≠ 0 ∧ M r p ≠ 0 ∧ ¬ (M p q = M q r ∧ M q r = M r p) := by
    intro p q r
    fin_cases p <;> fin_cases q <;> fin_cases r <;> simp
  obtain ⟨k1, k2, k3, k4⟩ := key (σ 0) (σ 1) (σ 2) hne.1 hne.2.1 hne.2.2
  simp only [acyclicTriangle] at h01 h12 h20
  rw [h01, h12, h20] at k4
  rw [h01] at k1
  rw [h12] at k2
  rw [h20] at k3
  simp [cyclicMatrix] at k1 k2 k3 k4
  exact k4 (hd.2.2.2 k1 k2 k3).1 (hd.2.2.2 k1 k2 k3).2

end Classes

section Older

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- A feed of the older part of the library, with integer multipliers, as a feed with rational
multipliers. -/
def ofFeed (i : ClusterAlgebra.Feed I) : RationalFeed I where
  ε := i.ε
  d a := i.d a
  d_pos a := by exact_mod_cast i.d_pos a
  skew a b := by
    have ha : (i.d a : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos a).ne'
    have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
    have h : (i.ε a b : ℚ) * i.d a = -((i.ε b a : ℚ) * i.d b) := by exact_mod_cast i.skew a b
    field_simp
    linear_combination h

/-- The mutation of the older part of the library is the mutation of feeds on the index set. -/
theorem ofFeed_mutate (i : ClusterAlgebra.Feed I) (k : I) :
    ofFeed (i.mutate k) = mutation (ofFeed i) k := by
  refine RationalFeed.ext ?_ rfl
  ext a b
  by_cases hc : a = k ∨ b = k
  · rw [mutation_ε_of_eq _ hc]
    simp [ofFeed, ClusterAlgebra.Feed.mutate, hc]
  · have hc' := hc
    rw [not_or] at hc'
    rw [mutation_ε_of_ne _ hc'.1 hc'.2]
    simp only [ofFeed, ClusterAlgebra.Feed.mutate, Matrix.of_apply, if_neg hc]
    rcases le_total 0 (i.ε a k) with h1 | h1 <;> rcases le_total 0 (i.ε k b) with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.2 h1),
        max_eq_right (neg_nonpos.2 h2)]
      ring
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (neg_nonpos.2 h1),
        max_eq_left (neg_nonneg.2 h2)]
      ring
    · rw [max_eq_right h1, max_eq_left h2, max_eq_left (neg_nonneg.2 h1),
        max_eq_right (neg_nonpos.2 h2)]
      ring
    · rw [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.2 h1),
        max_eq_left (neg_nonneg.2 h2)]
      ring

omit [DecidableEq I] in
/-- The relabelling of the older part of the library along a permutation is a relabelling of feeds. -/
theorem isRelabelling_ofFeed_relabel (i : ClusterAlgebra.Feed I) (σ : Equiv.Perm I) :
    IsRelabelling σ (ofFeed i) (ofFeed (i.relabel σ)) :=
  ⟨fun a b => by simp [ofFeed, ClusterAlgebra.Feed.relabel],
    fun a => by simp [ofFeed, ClusterAlgebra.Feed.relabel]⟩

/-- A feed cluster transformation that begins at a feed of the older part of the library ends, up to a
relabelling, at a feed of the older part of the library that is equivalent to it there. -/
theorem exists_clusterEquivalent_isRelabelling (i : ClusterAlgebra.Feed I) {J : Type u}
    [Finite J] {g : RationalFeed J} (c : ClusterTransformation (ofFeed i) g) :
    ∃ (σ : I ≃ J) (j : ClusterAlgebra.Feed I),
      i.ClusterEquivalent j ∧ IsRelabelling σ (ofFeed j) g := by
  induction c with
  | nil => exact ⟨Equiv.refl I, i, Relation.ReflTransGen.refl, isRelabelling_refl _⟩
  | mutate c k ih =>
    obtain ⟨σ, j, hj, hσ⟩ := ih
    refine ⟨σ, j.mutate (σ.symm k), hj.tail (Or.inl ⟨_, rfl⟩), ?_⟩
    have h := isRelabelling_mutation hσ (σ.symm k)
    rwa [σ.apply_symm_apply, ← ofFeed_mutate] at h
  | relabel c τ hτ ih =>
    obtain ⟨σ, j, hj, hσ⟩ := ih
    exact ⟨σ.trans τ, j, hj, hσ.trans hτ⟩

/-- On the feeds of the older part of the library, with a fixed index set and integer multipliers, cluster
equivalence is the cluster equivalence of the older part of the library. -/
theorem clusterEquivalent_iff (i j : ClusterAlgebra.Feed I) :
    i.ClusterEquivalent j ↔ (ofFeed i).IsClusterEquivalent (ofFeed j) := by
  constructor
  · intro h
    induction h with
    | refl => exact isClusterEquivalent_refl _
    | tail _ hstep ih =>
      rcases hstep with ⟨k, rfl⟩ | ⟨σ, rfl⟩
      · rw [ofFeed_mutate]
        exact isClusterEquivalent_trans ih (nonempty_mutation _ k)
      · exact isClusterEquivalent_trans ih
          (nonempty_of_isRelabelling (isRelabelling_ofFeed_relabel _ σ))
  · rintro ⟨c⟩
    obtain ⟨σ, j', hj', hσ⟩ := exists_clusterEquivalent_isRelabelling i c
    refine hj'.tail (Or.inr ⟨σ, ?_⟩)
    refine ClusterAlgebra.Feed.ext ?_ ?_
    · ext a b
      have h := hσ.1 (σ.symm a) (σ.symm b)
      rw [σ.apply_symm_apply, σ.apply_symm_apply] at h
      simpa [ofFeed, ClusterAlgebra.Feed.relabel] using h
    · ext a
      have h := hσ.2 (σ.symm a)
      rw [σ.apply_symm_apply] at h
      have h' : j.d a = j'.d (σ.symm a) := by
        have h2 : ((j.d a : ℤ) : ℚ) = (j'.d (σ.symm a) : ℤ) := h
        exact_mod_cast h2
      simpa [ClusterAlgebra.Feed.relabel] using h'

end Older

section Groupoid

open CategoryTheory

/-- A feed cluster transformation gives a formal composite of mutations and feed isomorphisms
in the quiver of the saturated cluster modular groupoid. -/
theorem isEquivalent_of_clusterTransformation (i : IndexedFeed.{u}) {J : Type u} [Finite J]
    {g : RationalFeed J} (c : ClusterTransformation i.2 g) :
    SaturatedCoordinateGroupoid.IsEquivalent i ⟨FintypeCat.of J, g⟩ := by
  induction c with
  | nil => exact SaturatedCoordinateGroupoid.isEquivalent_refl i
  | @mutate J _ g c k ih =>
    exact SaturatedCoordinateGroupoid.isEquivalent_of_isMutation
      (g := ⟨FintypeCat.of J, mutation g k⟩) ih k (Equiv.refl J) (isMutation_mutation g k)
  | @relabel J J' _ _ g g' c σ hσ ih =>
    exact SaturatedCoordinateGroupoid.isEquivalent_of_isIsomorphism
      (g := ⟨FintypeCat.of J', g'⟩) ih σ hσ

/-- Cluster equivalence is the equivalence of feeds of the saturated coordinate groupoid: a
formal composite of mutations along bijections and of feed isomorphisms leads from one feed to
the other. -/
theorem isEquivalent_iff (i f : IndexedFeed.{u}) :
    SaturatedCoordinateGroupoid.IsEquivalent i f ↔ i.2.IsClusterEquivalent f.2 := by
  constructor
  · rintro ⟨p⟩
    have q : Quiver.Path i f := p
    clear p
    induction q with
    | nil => exact isClusterEquivalent_refl _
    | cons _ e ih =>
      have e' : FeedStep _ _ := e
      rcases e' with ⟨σ, h⟩ | ⟨⟨k, μ⟩, h⟩
      · exact isClusterEquivalent_trans ih (isClusterEquivalent_of_isIsomorphism h)
      · exact isClusterEquivalent_trans ih (isClusterEquivalent_of_isMutation h)
  · rintro ⟨c⟩
    exact isEquivalent_of_clusterTransformation i c

end Groupoid

end Cluster.RationalFeed.FeedEquivalenceSanity

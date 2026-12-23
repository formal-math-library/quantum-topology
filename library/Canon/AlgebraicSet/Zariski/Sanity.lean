/-
Tests for `Canon.AlgebraicSet.Zariski`: the affine line, the discrete and the trivial cases,
closures, vanishing ideals, dimensions and irreducible components, two lines meeting in a point,
affine space and the dimension of its coordinate ring.
-/
import Canon.AlgebraicSet.Zariski
import Canon.AlgebraicGeometry.Variety.Zariski
import Canon.Lemmas.AlgebraicSet.Line
import Canon.Lemmas.AlgebraicSet.TwoPowers
import Canon.AffineVariety.AlgebraicSet
import Canon.AffineVariety.Coordinates
import Canon.RingTheory.CharacterZariski
import Canon.Lemmas.Unicity.Density
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.NoetherianSpace

namespace AlgebraicSet.ZariskiSanity

open Topology Polynomial

variable {k : Type*} [Field k] {V : Type*}

/-! ### General properties -/

/-- The algebraic subsets of `V`: the subsets that are closed in the Zariski topology given by
the algebra `A` of regular functions. -/
def IsZariskiClosed (A : Subalgebra k (V → k)) (Z : Set V) : Prop :=
  IsClosed[zariskiTopology A] Z

/-- A subset is Zariski closed exactly when it is the common zero set of a set of regular
functions. -/
theorem isZariskiClosed_iff (A : Subalgebra k (V → k)) (Z : Set V) :
    IsZariskiClosed A Z ↔ ∃ S : Set A, Z = zeroLocus A S :=
  AlgebraicSet.isClosed_iff A Z

/-- Zero loci are Zariski closed. -/
theorem isZariskiClosed_zeroLocus (A : Subalgebra k (V → k)) (S : Set A) :
    IsZariskiClosed A (zeroLocus A S) :=
  (isZariskiClosed_iff A _).2 ⟨S, rfl⟩

/-- The zero set of one regular function is Zariski closed. -/
theorem isZariskiClosed_setOf_eq_zero (A : Subalgebra k (V → k)) (f : A) :
    IsZariskiClosed A {x | (f : V → k) x = 0} := by
  have h : {x | (f : V → k) x = 0} = zeroLocus A {f} := by
    ext x
    simp [zeroLocus]
  rw [h]
  exact isZariskiClosed_zeroLocus A _

/-- The whole space and the empty set are Zariski closed, and so are finite unions and
arbitrary intersections of Zariski closed sets. -/
theorem isZariskiClosed_univ_empty_union_sInter (A : Subalgebra k (V → k)) :
    IsZariskiClosed A Set.univ ∧ IsZariskiClosed A ∅ ∧
      (∀ Z W : Set V, IsZariskiClosed A Z → IsZariskiClosed A W → IsZariskiClosed A (Z ∪ W)) ∧
      ∀ T : Set (Set V), (∀ Z ∈ T, IsZariskiClosed A Z) → IsZariskiClosed A (⋂₀ T) :=
  ⟨@isClosed_univ _ (zariskiTopology A), @isClosed_empty _ (zariskiTopology A),
    fun _ _ hZ hW => @IsClosed.union _ _ _ (zariskiTopology A) hZ hW,
    fun _ hT => @isClosed_sInter _ (zariskiTopology A) _ hT⟩

/-- The Galois connection between subsets and sets of regular functions. -/
theorem subset_zeroLocus_iff (A : Subalgebra k (V → k)) (Z : Set V) (S : Set A) :
    Z ⊆ zeroLocus A S ↔ S ⊆ (vanishingIdeal A Z : Set A) :=
  ⟨fun h _ hf _ hx => h hx _ hf, fun h _ hx _ hf => h hf _ hx⟩

/-- The zero locus of the vanishing ideal of `Z` is the Zariski closure of `Z`, the smallest
Zariski closed set containing `Z`: it contains `Z`, it is closed, and it lies in every Zariski
closed set containing `Z`. -/
theorem zeroLocus_vanishingIdeal_minimal (A : Subalgebra k (V → k)) (Z : Set V) :
    Z ⊆ zeroLocus A (vanishingIdeal A Z : Set A) ∧
      IsZariskiClosed A (zeroLocus A (vanishingIdeal A Z : Set A)) ∧
      ∀ W : Set V, IsZariskiClosed A W → Z ⊆ W →
        zeroLocus A (vanishingIdeal A Z : Set A) ⊆ W := by
  refine ⟨(subset_zeroLocus_iff A Z _).2 subset_rfl, isZariskiClosed_zeroLocus A _, ?_⟩
  intro W hW hZW
  obtain ⟨S, rfl⟩ := (isZariskiClosed_iff A W).1 hW
  exact fun _ hx f hf => hx f ((subset_zeroLocus_iff A Z S).1 hZW hf)

/-- A Zariski closed set is the zero locus of its vanishing ideal. -/
theorem zeroLocus_vanishingIdeal_eq (A : Subalgebra k (V → k)) (Z : Set V)
    (hZ : IsZariskiClosed A Z) : zeroLocus A (vanishingIdeal A Z : Set A) = Z :=
  Set.Subset.antisymm ((zeroLocus_vanishingIdeal_minimal A Z).2.2 Z hZ subset_rfl)
    (zeroLocus_vanishingIdeal_minimal A Z).1

/-- Every regular function vanishes on the empty set. -/
theorem vanishingIdeal_empty (A : Subalgebra k (V → k)) : vanishingIdeal A (∅ : Set V) = ⊤ :=
  eq_top_iff.2 fun _ _ _ hx => (Set.notMem_empty _ hx).elim

/-- Only the zero function vanishes everywhere. -/
theorem vanishingIdeal_univ (A : Subalgebra k (V → k)) :
    vanishingIdeal A (Set.univ : Set V) = ⊥ :=
  eq_bot_iff.2 fun f hf => by
    rw [Ideal.mem_bot]
    exact Subtype.ext (funext fun x => hf x trivial)

/-- The vanishing ideal of a point is the kernel of the evaluation there, a maximal ideal. -/
theorem vanishingIdeal_singleton_isMaximal (A : Subalgebra k (V → k)) (x : V) :
    (vanishingIdeal A {x}).IsMaximal := by
  have h : vanishingIdeal A {x} =
      RingHom.ker ((Pi.evalAlgHom k (fun _ : V => k) x).comp A.val) := by
    ext f
    simp [vanishingIdeal, RingHom.mem_ker]
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ fun c =>
    ⟨algebraMap k A c, by simp⟩

/-- A nonzero constant is not in the vanishing ideal of a nonempty set. -/
theorem one_notMem_vanishingIdeal (A : Subalgebra k (V → k)) (x : V) :
    (1 : A) ∉ vanishingIdeal A {x} := by
  intro h
  simpa using h x rfl

/-- The vanishing ideal of a union is the intersection of the vanishing ideals: a function
vanishes on `Z ∪ W` exactly when it vanishes on `Z` and on `W`. -/
theorem vanishingIdeal_union (A : Subalgebra k (V → k)) (Z W : Set V) :
    vanishingIdeal A (Z ∪ W) = vanishingIdeal A Z ⊓ vanishingIdeal A W := by
  ext f
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

/-! ### All functions: the discrete topology; constants: the trivial topology -/

/-- When every function is regular, the Zariski topology is the discrete topology. -/
theorem zariskiTopology_top : zariskiTopology (⊤ : Subalgebra k (V → k)) = ⊥ := by
  let _ := zariskiTopology (⊤ : Subalgebra k (V → k))
  have : DiscreteTopology V := discreteTopology_iff_forall_isClosed.2 isClosed_of_top
  exact DiscreteTopology.eq_bot

/-- When only the constants are regular, the Zariski closed subsets are the empty set and the
whole space. -/
theorem isZariskiClosed_bot_iff (Z : Set V) :
    IsZariskiClosed (⊥ : Subalgebra k (V → k)) Z ↔ Z = ∅ ∨ Z = Set.univ := by
  rw [isZariskiClosed_iff]
  constructor
  · rintro ⟨S, rfl⟩
    by_cases h : ∀ f ∈ S, f = 0
    · right
      ext x
      simp only [zeroLocus, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro f hf
      simp [h f hf]
    · left
      push Not at h
      obtain ⟨f, hf, hf0⟩ := h
      obtain ⟨c, hc⟩ := Algebra.mem_bot.1 f.2
      ext x
      simp only [zeroLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 := hx f hf
      rw [← hc] at h1
      have hc0 : c = 0 := by simpa using h1
      apply hf0
      apply Subtype.ext
      rw [← hc, hc0]
      simp
  · rintro (rfl | rfl)
    · exact ⟨{1}, by ext x; simp [zeroLocus]⟩
    · exact ⟨∅, by simp [zeroLocus]⟩

/-- When only the constants are regular, the Zariski topology is the trivial topology. -/
theorem zariskiTopology_bot : zariskiTopology (⊥ : Subalgebra k (V → k)) = ⊤ := by
  refine TopologicalSpace.ext_iff.2 fun U => ?_
  rw [TopologicalSpace.isOpen_top_iff]
  have h := isZariskiClosed_bot_iff (k := k) Uᶜ
  rw [IsZariskiClosed, @isClosed_compl_iff _ (zariskiTopology (⊥ : Subalgebra k (V → k)))] at h
  rw [h, Set.compl_empty_iff, Set.compl_univ_iff, or_comm]

/-! ### The affine line -/

/-- The regular functions on the model line are the polynomial functions. -/
theorem mem_line_iff (f : k → k) : f ∈ line k ↔ ∃ p : k[X], f = fun x => p.eval x :=
  Iff.rfl

/-- The regular function of a polynomial on the model line is its polynomial function. -/
theorem ofPoly_apply (p : k[X]) (x : k) : (line.ofPoly p : k → k) x = p.eval x :=
  rfl

/-- The zero set of a nonzero polynomial function is finite. -/
theorem finite_zeroLocus_ofPoly {p : k[X]} (hp : line.ofPoly p ≠ 0) :
    (zeroLocus (line k) {line.ofPoly p}).Finite :=
  line.finite_zeroLocus hp

/-- The Zariski closed subsets of the line are the finite sets and the line. -/
theorem isZariskiClosed_line_iff (Z : Set k) :
    IsZariskiClosed (line k) Z ↔ Z.Finite ∨ Z = Set.univ :=
  line.isClosed_iff_finite_or_eq_univ Z

/-- The set of natural numbers is not Zariski closed in the rational line: a polynomial with
infinitely many zeros vanishes. -/
theorem not_isZariskiClosed_range_natCast :
    ¬ IsZariskiClosed (line ℚ) (Set.range ((↑) : ℕ → ℚ)) := by
  rw [isZariskiClosed_line_iff]
  rintro (h | h)
  · exact Set.infinite_range_of_injective Nat.cast_injective h
  · have h1 : (-1 : ℚ) ∈ Set.range ((↑) : ℕ → ℚ) := h ▸ Set.mem_univ _
    obtain ⟨n, hn⟩ := h1
    have h2 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    rw [hn] at h2
    norm_num at h2

/-- The natural numbers are Zariski dense in the rational line: a Zariski closed subset that
contains them is the whole line. -/
theorem eq_univ_of_range_natCast_subset (W : Set ℚ) (hW : IsZariskiClosed (line ℚ) W)
    (h : Set.range ((↑) : ℕ → ℚ) ⊆ W) : W = Set.univ := by
  rcases (isZariskiClosed_line_iff W).1 hW with hfin | h'
  · exact absurd (hfin.subset h) (Set.infinite_range_of_injective Nat.cast_injective)
  · exact h'

/-- On the line, the vanishing ideal of a point `a` is generated by `X - a`. -/
theorem vanishingIdeal_line_singleton (a : k) :
    vanishingIdeal (line k) {a} = Ideal.span {line.ofPoly (X - C a)} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨p, rfl⟩ := line.exists_eq_ofPoly f
    have h0 : p.eval a = 0 := by
      have := hf a rfl
      rwa [line.ofPoly_apply] at this
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h0
    rw [Ideal.mem_span_singleton]
    exact ⟨line.ofPoly q, map_mul _ _ _⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    simp [line.ofPoly_apply]

/-- On the line, the vanishing ideal of two distinct points `a` and `b` is generated by
`(X - a) * (X - b)`: it is the intersection of the ideals of the two points, and not their sum,
which is the whole ring. -/
theorem vanishingIdeal_line_pair {a b : k} (hab : a ≠ b) :
    vanishingIdeal (line k) {a, b} = Ideal.span {line.ofPoly ((X - C a) * (X - C b))} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨p, rfl⟩ := line.exists_eq_ofPoly f
    have ha : p.eval a = 0 := by
      have := hf a (Set.mem_insert _ _)
      rwa [line.ofPoly_apply] at this
    have hb : p.eval b = 0 := by
      have := hf b (Set.mem_insert_of_mem _ rfl)
      rwa [line.ofPoly_apply] at this
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 ha
    have hq : q.eval b = 0 := by
      rw [eval_mul, eval_sub, eval_X, eval_C] at hb
      exact (mul_eq_zero.1 hb).resolve_left (sub_ne_zero.2 (Ne.symm hab))
    obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hq
    rw [Ideal.mem_span_singleton]
    exact ⟨line.ofPoly r, by rw [← map_mul, mul_assoc]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    intro x hx
    rcases hx with rfl | hx
    · simp [line.ofPoly_apply]
    · rw [Set.mem_singleton_iff.1 hx]
      simp [line.ofPoly_apply]

/-- A regular function on the line vanishing on an infinite set is zero: the vanishing ideal
of the natural numbers in the rational line is zero. -/
theorem vanishingIdeal_range_natCast :
    vanishingIdeal (line ℚ) (Set.range ((↑) : ℕ → ℚ)) = ⊥ :=
  line.vanishingIdeal_eq_bot_of_infinite (Set.infinite_range_of_injective Nat.cast_injective)

/-- The line over an infinite field is irreducible: it is not the union of two proper Zariski
closed subsets. -/
theorem union_ne_univ_line [Infinite k] (Z W : Set k) (hZ : IsZariskiClosed (line k) Z)
    (hW : IsZariskiClosed (line k) W) (hZ' : Z ≠ Set.univ) (hW' : W ≠ Set.univ) :
    Z ∪ W ≠ Set.univ := by
  have hZf := ((isZariskiClosed_line_iff Z).1 hZ).resolve_right hZ'
  have hWf := ((isZariskiClosed_line_iff W).1 hW).resolve_right hW'
  intro h
  exact Set.infinite_univ (h ▸ hZf.union hWf)

/-! ### Dimension -/

/-- The complex line without the unit circle is connected in the Zariski topology and is
disconnected in the Euclidean one. -/
theorem isPreconnected_compl_circle :
    @IsPreconnected ℂ (zariskiTopology (line ℂ)) {z : ℂ | ‖z‖ ≠ 1} ∧
      ¬ IsPreconnected {z : ℂ | ‖z‖ ≠ 1} := by
  refine ⟨?_, fun h => ?_⟩
  · have hinf : {z : ℂ | ‖z‖ ≠ 1}.Infinite :=
      (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds 0 one_pos)).mono fun z hz => by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact ne_of_lt hz
    exact @IsPreirreducible.isPreconnected ℂ (zariskiTopology (line ℂ)) _
      (line.isIrreducible_of_infinite hinf).2
  · have h1 : IsPreconnected ((fun z : ℂ => ‖z‖) '' {z : ℂ | ‖z‖ ≠ 1}) :=
      h.image _ continuous_norm.continuousOn
    have h2 : (1 : ℝ) ∈ (fun z : ℂ => ‖z‖) '' {z : ℂ | ‖z‖ ≠ 1} :=
      h1.ordConnected.out ⟨0, by simp, norm_zero⟩ ⟨2, by norm_num, by norm_num⟩
        ⟨zero_le_one, one_le_two⟩
    obtain ⟨z, hz, hz1⟩ := h2
    exact hz hz1

/-- The empty set has dimension `⊥`. -/
theorem dim_empty (A : Subalgebra k (V → k)) : dim A (∅ : Set V) = ⊥ := by
  let _ := zariskiTopology A
  exact KrullDimCofinite.topologicalKrullDim_eq_bot_of_isEmpty

/-- A point has dimension zero. -/
theorem dim_singleton (A : Subalgebra k (V → k)) (x : V) : dim A {x} = 0 := by
  let _ := zariskiTopology A
  exact KrullDimCofinite.topologicalKrullDim_eq_zero_of_subsingleton

/-- The dimension is monotone. -/
theorem dim_mono (A : Subalgebra k (V → k)) {Z W : Set V} (h : Z ⊆ W) : dim A Z ≤ dim A W := by
  let _ := zariskiTopology A
  exact (Topology.IsInducing.of_comp (continuous_inclusion h) continuous_subtype_val
    (by exact Topology.IsInducing.subtypeVal)).topologicalKrullDim_le

/-- The affine line over an infinite field has dimension one. -/
theorem dim_line [Infinite k] : dim (line k) Set.univ = 1 :=
  line.dim_eq_one_of_infinite Set.infinite_univ

/-- An infinite subset of the line has dimension one, closed or not: the natural numbers in the
rational line. -/
theorem dim_range_natCast : dim (line ℚ) (Set.range ((↑) : ℕ → ℚ)) = 1 :=
  line.dim_eq_one_of_infinite (Set.infinite_range_of_injective Nat.cast_injective)

/-- The line without a point, an open subset that is not closed, has dimension one: the chains
run through the subsets closed in the subset, and not only through those closed in the line,
which are its points. -/
theorem dim_compl_singleton_line [Infinite k] (a : k) : dim (line k) ({a}ᶜ : Set k) = 1 :=
  line.dim_eq_one_of_infinite (Set.finite_singleton a).infinite_compl

/-- A finite nonempty subset of the line has dimension zero. -/
theorem dim_pair_line (a b : k) : dim (line k) {a, b} = 0 := by
  let _ := zariskiTopology (line k)
  have : T1Space k := ⟨line.isClosed_singleton⟩
  have : Finite ({a, b} : Set k) := Set.finite_coe_iff.2 (Set.toFinite _)
  have : Nonempty ({a, b} : Set k) := ⟨⟨a, Set.mem_insert a _⟩⟩
  have hd : DiscreteTopology ({a, b} : Set k) := inferInstance
  apply le_antisymm (topologicalKrullDim_zero_of_discreteTopology _)
  have : Nonempty (TopologicalSpace.IrreducibleCloseds ({a, b} : Set k)) :=
    ⟨⟨{⟨a, Set.mem_insert a _⟩}, isIrreducible_singleton, isClosed_singleton⟩⟩
  exact Order.krullDim_nonneg

/-- When every function is regular, every subset has dimension at most zero. -/
theorem dim_top_le (Z : Set V) : dim (⊤ : Subalgebra k (V → k)) Z ≤ 0 := by
  let _ := zariskiTopology (⊤ : Subalgebra k (V → k))
  have : DiscreteTopology V := discreteTopology_iff_forall_isClosed.2 isClosed_of_top
  exact topologicalKrullDim_zero_of_discreteTopology _

/-! ### Irreducible components -/

/-- Every point lies in an irreducible component. -/
theorem sUnion_irreducibleComponents (A : Subalgebra k (V → k)) :
    ⋃₀ irreducibleComponents A = Set.univ :=
  @_root_.sUnion_irreducibleComponents V (zariskiTopology A)

/-- The line over an infinite field has one irreducible component, the line itself. -/
theorem irreducibleComponents_line [Infinite k] : irreducibleComponents (line k) = {Set.univ} := by
  let _ := zariskiTopology (line k)
  have : PreirreducibleSpace k := ⟨(line.isIrreducible_of_infinite Set.infinite_univ).2⟩
  have : IrreducibleSpace k := ⟨⟨0⟩⟩
  exact irreducibleComponents_eq_singleton

/-- A two-point set on which every function is regular has two irreducible components, its
two points. -/
theorem irreducibleComponents_top_bool :
    irreducibleComponents (⊤ : Subalgebra k (Bool → k)) = {{true}, {false}} := by
  let _ := zariskiTopology (⊤ : Subalgebra k (Bool → k))
  have : DiscreteTopology Bool := discreteTopology_iff_forall_isClosed.2 isClosed_of_top
  ext Z
  change Z ∈ _root_.irreducibleComponents Bool ↔ _
  constructor
  · intro hZ
    have hirr : IsIrreducible Z := hZ.1
    obtain ⟨b, hb⟩ := hirr.1
    have hsub : Z ⊆ {b} := fun c hc =>
      (isPreirreducible_iff_subsingleton.1 hirr.2) hc hb
    have hZb : Z = {b} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hb)
    cases b <;> simp [hZb]
  · rintro (rfl | rfl)
    · exact ⟨isIrreducible_singleton, fun W hW hsub c hc =>
        (isPreirreducible_iff_subsingleton.1 hW.2) hc (hsub rfl)⟩
    · exact ⟨isIrreducible_singleton, fun W hW hsub c hc =>
        (isPreirreducible_iff_subsingleton.1 hW.2) hc (hsub rfl)⟩

/-! ### Two lines meeting in a point -/

/-- A space covered by two closed irreducible subsets, neither containing the other, has these
two subsets as its irreducible components. -/
theorem irreducibleComponents_eq_pair_of_union_eq_univ {X : Type*} [TopologicalSpace X]
    {Z₁ Z₂ : Set X} (h₁ : IsIrreducible Z₁) (h₂ : IsIrreducible Z₂) (hc₁ : IsClosed Z₁)
    (hc₂ : IsClosed Z₂) (hcov : Z₁ ∪ Z₂ = Set.univ) (h₁₂ : ¬ Z₁ ⊆ Z₂) (h₂₁ : ¬ Z₂ ⊆ Z₁) :
    _root_.irreducibleComponents X = {Z₁, Z₂} := by
  have key : ∀ S : Set X, IsIrreducible S → S ⊆ Z₁ ∨ S ⊆ Z₂ := fun S hS =>
    (isPreirreducible_iff_isClosed_union_isClosed.1 hS.2) Z₁ Z₂ hc₁ hc₂
      (hcov ▸ Set.subset_univ S)
  ext S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hS
    rcases key S hS.1 with h | h
    · exact Or.inl (Set.Subset.antisymm h (hS.2 h₁ h))
    · exact Or.inr (Set.Subset.antisymm h (hS.2 h₂ h))
  · rintro (rfl | rfl)
    · refine ⟨h₁, fun T hT hsub => ?_⟩
      rcases key T hT with h | h
      · exact h
      · exact absurd (hsub.trans h) h₁₂
    · refine ⟨h₂, fun T hT hsub => ?_⟩
      rcases key T hT with h | h
      · exact absurd (hsub.trans h) h₂₁
      · exact h

/-- The union of the two coordinate axes in the plane: the points `(x, y)` with `x * y = 0`. -/
def Cross (k : Type*) [Field k] : Type _ :=
  {p : k × k // p.1 * p.2 = 0}

/-- The regular functions on the union of the two axes: the algebra generated by the two
coordinate functions. -/
def cross (k : Type*) [Field k] : Subalgebra k (Cross k → k) :=
  Algebra.adjoin k {fun p => p.1.1, fun p => p.1.2}

/-- The first coordinate, as a regular function on the union of the axes. -/
def cross.x : cross k :=
  ⟨fun p => p.1.1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

/-- The second coordinate, as a regular function on the union of the axes. -/
def cross.y : cross k :=
  ⟨fun p => p.1.2, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩

/-- On each axis, a regular function on the union of the axes is a polynomial in the
coordinate. -/
theorem cross.exists_eval {f : Cross k → k} (hf : f ∈ cross k) :
    ∃ g h : k[X], (∀ p : Cross k, p.1.2 = 0 → f p = g.eval p.1.1) ∧
      ∀ p : Cross k, p.1.1 = 0 → f p = h.eval p.1.2 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl
    · exact ⟨X, 0, fun p _ => by simp, fun p hp => by simp [hp]⟩
    · exact ⟨0, X, fun p hp => by simp [hp], fun p _ => by simp⟩
  | algebraMap r => exact ⟨C r, C r, fun p _ => by simp, fun p _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨f₁, f₂, hf₁, hf₂⟩ := hf
    obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hg
    exact ⟨f₁ + g₁, f₂ + g₂, fun p hp => by simp [hf₁ p hp, hg₁ p hp],
      fun p hp => by simp [hf₂ p hp, hg₂ p hp]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨f₁, f₂, hf₁, hf₂⟩ := hf
    obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hg
    exact ⟨f₁ * g₁, f₂ * g₂, fun p hp => by simp [hf₁ p hp, hg₁ p hp],
      fun p hp => by simp [hf₂ p hp, hg₂ p hp]⟩

/-- A regular function on the union of the axes that does not vanish on the first axis has
finitely many zeros on it. -/
theorem cross.inter_zeroLocus_finite_fst (f : cross k)
    (hf : f ∉ vanishingIdeal (cross k) {p : Cross k | p.1.2 = 0}) :
    ({p : Cross k | p.1.2 = 0} ∩ zeroLocus (cross k) {f}).Finite := by
  classical
  obtain ⟨g, -, hg, -⟩ := cross.exists_eval f.2
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf fun p hp => by simpa using hg p hp
  refine Set.Finite.of_finite_image ((g.roots.toFinset.finite_toSet).subset ?_)
    (f := fun p : Cross k => p.1.1) ?_
  · rintro _ ⟨p, ⟨hp, hpf⟩, rfl⟩
    have h0 : (f : Cross k → k) p = 0 := hpf f rfl
    rw [hg p hp] at h0
    simpa [Polynomial.mem_roots hg0] using h0
  · intro p hp q hq hpq
    exact Subtype.ext (Prod.ext hpq (hp.1.trans hq.1.symm))

/-- A regular function on the union of the axes that does not vanish on the second axis has
finitely many zeros on it. -/
theorem cross.inter_zeroLocus_finite_snd (f : cross k)
    (hf : f ∉ vanishingIdeal (cross k) {p : Cross k | p.1.1 = 0}) :
    ({p : Cross k | p.1.1 = 0} ∩ zeroLocus (cross k) {f}).Finite := by
  classical
  obtain ⟨-, h, -, hh⟩ := cross.exists_eval f.2
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hf fun p hp => by simpa using hh p hp
  refine Set.Finite.of_finite_image ((h.roots.toFinset.finite_toSet).subset ?_)
    (f := fun p : Cross k => p.1.2) ?_
  · rintro _ ⟨p, ⟨hp, hpf⟩, rfl⟩
    have h0 : (f : Cross k → k) p = 0 := hpf f rfl
    rw [hh p hp] at h0
    simpa [Polynomial.mem_roots hh0] using h0
  · intro p hp q hq hpq
    exact Subtype.ext (Prod.ext (hp.1.trans hq.1.symm) hpq)

/-- Each axis is infinite when the field is. -/
theorem cross.infinite_fst [Infinite k] : {p : Cross k | p.1.2 = 0}.Infinite := by
  have hinj : Function.Injective (fun t : k => (⟨(t, 0), mul_zero t⟩ : Cross k)) :=
    fun a b h => congrArg (fun p : Cross k => p.1.1) h
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨t, rfl⟩; rfl)

/-- Each axis is infinite when the field is. -/
theorem cross.infinite_snd [Infinite k] : {p : Cross k | p.1.1 = 0}.Infinite := by
  have hinj : Function.Injective (fun t : k => (⟨(0, t), zero_mul t⟩ : Cross k)) :=
    fun a b h => congrArg (fun p : Cross k => p.1.2) h
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨t, rfl⟩; rfl)

/-- The first axis is Zariski closed in the union of the axes. -/
theorem isZariskiClosed_cross_fst : IsZariskiClosed (cross k) {p : Cross k | p.1.2 = 0} := by
  refine (isZariskiClosed_iff (cross k) _).2 ⟨{cross.y}, ?_⟩
  ext p
  simp [zeroLocus, cross.y]

/-- The second axis is Zariski closed in the union of the axes. -/
theorem isZariskiClosed_cross_snd : IsZariskiClosed (cross k) {p : Cross k | p.1.1 = 0} := by
  refine (isZariskiClosed_iff (cross k) _).2 ⟨{cross.x}, ?_⟩
  ext p
  simp [zeroLocus, cross.x]

/-- The union of the two axes has two irreducible components, the two axes; they meet in the
origin, so they are not its connected components. -/
theorem irreducibleComponents_cross [Infinite k] :
    irreducibleComponents (cross k) =
      {{p : Cross k | p.1.2 = 0}, {p : Cross k | p.1.1 = 0}} := by
  let _ := zariskiTopology (cross k)
  refine irreducibleComponents_eq_pair_of_union_eq_univ
    (isIrreducible_of_infinite (cross k) cross.infinite_fst cross.inter_zeroLocus_finite_fst)
    (isIrreducible_of_infinite (cross k) cross.infinite_snd cross.inter_zeroLocus_finite_snd)
    isZariskiClosed_cross_fst isZariskiClosed_cross_snd ?_ ?_ ?_
  · ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (mul_eq_zero.1 p.2).symm
  · intro h
    have h1 : (⟨(1, 0), mul_zero 1⟩ : Cross k) ∈ {p : Cross k | p.1.1 = 0} := h rfl
    exact one_ne_zero h1
  · intro h
    have h1 : (⟨(0, 1), zero_mul 1⟩ : Cross k) ∈ {p : Cross k | p.1.2 = 0} := h rfl
    exact one_ne_zero h1

/-- Points of the union of the axes are Zariski closed. -/
theorem cross.isClosed_singleton (q : Cross k) :
    IsClosed[zariskiTopology (cross k)] ({q} : Set (Cross k)) := by
  refine (AlgebraicSet.isClosed_iff (cross k) _).2
    ⟨{cross.x - algebraMap k (cross k) q.1.1, cross.y - algebraMap k (cross k) q.1.2}, ?_⟩
  ext p
  simp only [Set.mem_singleton_iff, zeroLocus, Set.mem_insert_iff, forall_eq_or_imp, forall_eq,
    Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    simp [cross.x, cross.y]
  · rintro ⟨h1, h2⟩
    have h1' : p.1.1 = q.1.1 := by simpa [cross.x, sub_eq_zero] using h1
    have h2' : p.1.2 = q.1.2 := by simpa [cross.y, sub_eq_zero] using h2
    exact Subtype.ext (Prod.ext h1' h2')

/-- Each of the two axes has dimension one. -/
theorem dim_cross_axis [Infinite k] : dim (cross k) {p : Cross k | p.1.2 = 0} = 1 :=
  dim_eq_one_of_infinite (cross k) cross.infinite_fst cross.inter_zeroLocus_finite_fst
    fun q _ => cross.isClosed_singleton q

/-! ### Affine space: algebraic subsets -/

/-- The regular functions on the affine space `σ → k`: the polynomial functions. -/
def affineSpace (σ k : Type*) [Field k] : Subalgebra k ((σ → k) → k) where
  carrier := {f | ∃ p : MvPolynomial σ k, f = fun x => MvPolynomial.eval x p}
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p * q, by funext x; simp⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by funext x; simp⟩
  algebraMap_mem' r := ⟨MvPolynomial.C r, by funext x; simp⟩

/-- In affine space with the polynomial functions, the Zariski closed sets are the algebraic
subsets: the sets cut out by a family of polynomial equations. -/
theorem isZariskiClosed_affineSpace_iff {σ : Type*} (Z : Set (σ → k)) :
    IsZariskiClosed (affineSpace σ k) Z ↔ AffineVariety.IsAlgebraicSet Z := by
  rw [isZariskiClosed_iff]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨{p | ∃ f ∈ S, (f : (σ → k) → k) = fun x => MvPolynomial.eval x p}, ?_⟩
    ext x
    simp only [zeroLocus, Set.mem_ofPred_eq]
    constructor
    · rintro h p ⟨f, hf, hfp⟩
      have h1 := h f hf
      rwa [hfp] at h1
    · intro h f hf
      obtain ⟨p, hp⟩ := f.2
      rw [hp]
      exact h p ⟨f, hf, hp⟩
  · rintro ⟨S, rfl⟩
    refine ⟨{f | ∃ p ∈ S, (f : (σ → k) → k) = fun x => MvPolynomial.eval x p}, ?_⟩
    ext x
    simp only [zeroLocus, Set.mem_ofPred_eq]
    constructor
    · intro h f ⟨p, hp, hfp⟩
      rw [hfp]
      exact h p hp
    · intro h p hp
      exact h ⟨fun y => MvPolynomial.eval y p, p, rfl⟩ ⟨p, hp, rfl⟩

/-- The polynomial function of a polynomial in several variables, as a regular function on
affine space. -/
noncomputable def ofMvPoly {σ : Type*} (p : MvPolynomial σ k) : affineSpace σ k :=
  ⟨fun x => MvPolynomial.eval x p, p, rfl⟩

/-- In affine space, the zero locus of the polynomial functions of an ideal of polynomials is
the zero locus of that ideal in the sense of Mathlib. -/
theorem zeroLocus_affineSpace {σ : Type*} (I : Ideal (MvPolynomial σ k)) :
    zeroLocus (affineSpace σ k) (ofMvPoly '' (I : Set (MvPolynomial σ k))) =
      MvPolynomial.zeroLocus k I := by
  ext x
  simp only [zeroLocus, Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp,
    Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h p hp
    have := h (ofMvPoly p) p hp rfl
    simpa [ofMvPoly, MvPolynomial.aeval_eq_eval] using this
  · rintro h _ p hp rfl
    simpa [ofMvPoly, MvPolynomial.aeval_eq_eval] using h p hp

/-- In affine space, a polynomial lies in the vanishing ideal of a set in the sense of Mathlib
exactly when its polynomial function lies in the vanishing ideal of the set. -/
theorem ofMvPoly_mem_vanishingIdeal_iff {σ : Type*} (Z : Set (σ → k)) (p : MvPolynomial σ k) :
    ofMvPoly p ∈ vanishingIdeal (affineSpace σ k) Z ↔ p ∈ MvPolynomial.vanishingIdeal k Z := by
  simp only [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_eq_eval]
  exact Iff.rfl

/-- The Nullstellensatz: over an algebraically closed field, a polynomial in finitely many
variables vanishes on the zero locus of an ideal of polynomials exactly when it lies in the
radical of the ideal. -/
theorem ofMvPoly_mem_vanishingIdeal_zeroLocus_iff [IsAlgClosed k] {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    ofMvPoly p ∈ vanishingIdeal (affineSpace σ k)
      (zeroLocus (affineSpace σ k) (ofMvPoly '' (I : Set (MvPolynomial σ k)))) ↔
      p ∈ I.radical := by
  rw [zeroLocus_affineSpace, ofMvPoly_mem_vanishingIdeal_iff,
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]

/-! ### Algebraic subsets of affine space -/

/-- For the polynomial functions on affine space the topology is the Zariski topology of affine
space: a point is then recovered from the values of all polynomial functions at it. -/
theorem zariskiTopology_affineSpace (σ : Type*) :
    zariskiTopology (affineSpace σ k) = AffineVariety.zariskiTopology k σ :=
  TopologicalSpace.ext_iff_isClosed.2 fun Z =>
    (isZariskiClosed_affineSpace_iff Z).trans
      (AffineVariety.isClosed_iff_isAlgebraicSet Z).symm

/-- Any family of generators of the regular functions can serve as coordinates: the Zariski
topology of an algebraic set is the one induced from the affine space of these coordinates, so
the closed sets are the solution sets of systems of polynomial equations in the generators. -/
theorem zariskiTopology_eq_induced_of_adjoin {σ : Type*} (f : σ → V → k)
    (A : Subalgebra k (V → k)) (hA : Algebra.adjoin k (Set.range f) = A) :
    zariskiTopology A =
      TopologicalSpace.induced (fun x i => f i x) (AffineVariety.zariskiTopology k σ) := by
  subst hA
  have hev : ∀ (p : MvPolynomial σ k) (x : V),
      MvPolynomial.aeval f p x = MvPolynomial.eval (fun i => f i x) p := fun p x =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval f (Pi.evalAlgHom k (fun _ : V => k) x)) p
  refine TopologicalSpace.ext_iff_isClosed.2 fun Z => ?_
  rw [AlgebraicSet.isClosed_iff,
    @isClosed_induced_iff _ _ (AffineVariety.zariskiTopology k σ)]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨{y | ∀ p ∈ {p | ∃ g ∈ S, (g : V → k) = MvPolynomial.aeval f p},
        MvPolynomial.eval y p = 0},
      (AffineVariety.isClosed_iff_isAlgebraicSet _).2 ⟨_, rfl⟩, Set.ext fun x => ?_⟩
    simp only [zeroLocus, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h g hg
      have hg' : (g : V → k) ∈ (MvPolynomial.aeval (R := k) f).range :=
        Algebra.adjoin_range_eq_range_aeval k f ▸ g.2
      obtain ⟨p, hp⟩ : ∃ p, MvPolynomial.aeval f p = (g : V → k) := hg'
      rw [← hp, hev]
      exact h p ⟨g, hg, hp.symm⟩
    · rintro h p ⟨g, hg, hp⟩
      rw [← hev, ← hp]
      exact h g hg
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨S, rfl⟩ := (AffineVariety.isClosed_iff_isAlgebraicSet C).1 hC
    refine ⟨{g | ∃ p ∈ S, (g : V → k) = MvPolynomial.aeval f p}, Set.ext fun x => ?_⟩
    simp only [zeroLocus, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro h g ⟨p, hp, hg⟩
      rw [hg, hev]
      exact h p hp
    · intro h p hp
      rw [← hev]
      exact h ⟨MvPolynomial.aeval f p, Algebra.adjoin_range_eq_range_aeval k f ▸ ⟨p, rfl⟩⟩
        ⟨p, hp, rfl⟩

/-- In particular, with coordinates that embed the points in affine space, the Zariski topology
is that of a subspace of affine space. -/
theorem isEmbedding_of_isCoordinateSystem {σ : Type*} (A : Subalgebra k (V → k))
    (f : σ → V → k) (hf : AffineVariety.IsCoordinateSystem A f) :
    @Topology.IsEmbedding V (σ → k) (zariskiTopology A) (AffineVariety.zariskiTopology k σ)
      fun x i => f i x := by
  let _ := zariskiTopology A
  let _ := AffineVariety.zariskiTopology k σ
  exact ⟨⟨zariskiTopology_eq_induced_of_adjoin f A hf.1⟩, hf.2.1⟩

/-- The restriction of the polynomial functions to a subset `W` of affine space. -/
def restrictAlgebra {σ : Type*} (W : Set (σ → k)) : Subalgebra k (W → k) :=
  (affineSpace σ k).map (AlgHom.pi fun x : W => Pi.evalAlgHom k (fun _ => k) x.1)

/-- The regular functions on a subset of affine space are the restrictions of the polynomial
functions. -/
theorem mem_restrictAlgebra_iff {σ : Type*} (W : Set (σ → k)) (f : W → k) :
    f ∈ restrictAlgebra W ↔ ∃ p : MvPolynomial σ k, ∀ x : W, f x = MvPolynomial.eval x.1 p := by
  constructor
  · rintro ⟨g, ⟨p, hp⟩, rfl⟩
    exact ⟨p, fun x => congrFun hp x.1⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, ⟨p, rfl⟩, funext fun x => (hp x).symm⟩

/-- On a subset of affine space with the restricted polynomial functions, the Zariski closed
sets are exactly the solution sets of systems of polynomial equations inside it. -/
theorem isZariskiClosed_restrictAlgebra_iff {σ : Type*} (W : Set (σ → k)) (Z : Set W) :
    IsZariskiClosed (restrictAlgebra W) Z ↔
      ∃ S : Set (MvPolynomial σ k), Z = {x | ∀ p ∈ S, MvPolynomial.eval x.1 p = 0} := by
  rw [isZariskiClosed_iff]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨{p | ∃ f ∈ S, ∀ x : W, (f : W → k) x = MvPolynomial.eval x.1 p}, Set.ext fun x =>
      ⟨fun h p ⟨f, hf, hp⟩ => (hp x).symm.trans (h f hf), fun h f hf => ?_⟩⟩
    obtain ⟨p, hp⟩ := (mem_restrictAlgebra_iff W f).1 f.2
    exact (hp x).trans (h p ⟨f, hf, hp⟩)
  · rintro ⟨S, rfl⟩
    refine ⟨{f | ∃ p ∈ S, ∀ x : W, (f : W → k) x = MvPolynomial.eval x.1 p}, Set.ext fun x =>
      ⟨fun h f ⟨p, hp, hf⟩ => (hf x).trans (h p hp), fun h p hp => ?_⟩⟩
    exact h ⟨fun y => MvPolynomial.eval y.1 p, (mem_restrictAlgebra_iff W _).2 ⟨p, fun _ => rfl⟩⟩
      ⟨p, hp, fun _ => rfl⟩

/-- The Zariski topology of a subset of affine space is the one induced from the Zariski
topology of affine space. -/
theorem zariskiTopology_restrictAlgebra {σ : Type*} (W : Set (σ → k)) :
    zariskiTopology (restrictAlgebra W) =
      TopologicalSpace.induced Subtype.val (zariskiTopology (affineSpace σ k)) := by
  refine TopologicalSpace.ext_iff_isClosed.2 fun Z => ?_
  refine (isZariskiClosed_restrictAlgebra_iff W Z).trans (Iff.trans ?_
    (@isClosed_induced_iff _ _ (zariskiTopology (affineSpace σ k)) _ _).symm)
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨_, (isZariskiClosed_affineSpace_iff _).2 ⟨S, rfl⟩, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨S, rfl⟩ := (isZariskiClosed_affineSpace_iff C).1 hC
    exact ⟨S, rfl⟩

/-- On a subset of affine space, the restriction of a polynomial lies in the vanishing ideal of
`Z` exactly when the polynomial vanishes on `Z` in the sense of Mathlib. -/
theorem mem_vanishingIdeal_restrictAlgebra_iff {σ : Type*} (W : Set (σ → k)) (Z : Set W)
    (f : restrictAlgebra W) (p : MvPolynomial σ k)
    (hp : ∀ x : W, (f : W → k) x = MvPolynomial.eval x.1 p) :
    f ∈ vanishingIdeal (restrictAlgebra W) Z ↔
      p ∈ MvPolynomial.vanishingIdeal k (Subtype.val '' Z) := by
  simp only [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_eq_eval,
    Set.forall_mem_image]
  exact forall₂_congr fun x _ => by rw [hp x]

/-- The coordinate ring of a set of points `Z` of a subset `W` of affine space, the regular
functions on `W` modulo the ideal of `Z`, is the polynomial ring modulo the ideal of polynomials
vanishing on `Z`. -/
theorem nonempty_coordinateRing_equiv {σ : Type*} (W : Set (σ → k)) (Z : Set W) :
    Nonempty ((MvPolynomial σ k ⧸ MvPolynomial.vanishingIdeal k (Subtype.val '' Z)) ≃+*
      (restrictAlgebra W ⧸ vanishingIdeal (restrictAlgebra W) Z)) := by
  let ρ : MvPolynomial σ k →+* restrictAlgebra W :=
    { toFun := fun p => ⟨fun x => MvPolynomial.eval x.1 p,
        (mem_restrictAlgebra_iff W _).2 ⟨p, fun _ => rfl⟩⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun p q => Subtype.ext (funext fun _ => map_mul _ p q)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun p q => Subtype.ext (funext fun _ => map_add _ p q) }
  have hρ : Function.Surjective ρ := fun f => by
    obtain ⟨p, hp⟩ := (mem_restrictAlgebra_iff W f).1 f.2
    exact ⟨p, Subtype.ext (funext fun x => (hp x).symm)⟩
  let φ : MvPolynomial σ k →+* restrictAlgebra W ⧸ vanishingIdeal (restrictAlgebra W) Z :=
    (Ideal.Quotient.mk _).comp ρ
  have hφ : RingHom.ker φ = MvPolynomial.vanishingIdeal k (Subtype.val '' Z) := by
    ext p
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_vanishingIdeal_restrictAlgebra_iff W Z (ρ p) p fun _ => rfl
  exact ⟨(Ideal.quotEquivOfEq hφ.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hρ))⟩

/-! ### Affine space: dimension and coordinate ring -/

section AffineSpaceDim

variable {σ : Type*}

/-- A Zariski closed subset of affine space is the zero locus of its ideal of polynomials. -/
theorem eq_zeroLocus_of_isZariskiClosed {Z : Set (σ → k)}
    (hZ : IsZariskiClosed (affineSpace σ k) Z) :
    MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k Z) = Z := by
  refine Set.Subset.antisymm (fun x hx => ?_) (MvPolynomial.zeroLocus_vanishingIdeal_le Z)
  obtain ⟨S, rfl⟩ := (isZariskiClosed_iff _ _).1 hZ
  intro f hf
  obtain ⟨p, hp⟩ := f.2
  have hfp : f = ofMvPoly p := Subtype.ext hp
  rw [hfp]
  have hmem : p ∈ MvPolynomial.vanishingIdeal k (zeroLocus (affineSpace σ k) S) := by
    rw [← ofMvPoly_mem_vanishingIdeal_iff, ← hfp]
    exact fun y hy => hy f hf
  simpa [ofMvPoly, MvPolynomial.aeval_eq_eval] using hx p hmem

/-- The zero locus of an ideal of polynomials is Zariski closed in affine space. -/
theorem isZariskiClosed_mvPolynomialZeroLocus (I : Ideal (MvPolynomial σ k)) :
    IsZariskiClosed (affineSpace σ k) (MvPolynomial.zeroLocus k I) :=
  zeroLocus_affineSpace I ▸ isZariskiClosed_zeroLocus _ _

/-- The polynomials that vanish on an irreducible subset of affine space form a prime ideal. -/
theorem isPrime_vanishingIdeal_of_isIrreducible {Z : Set (σ → k)}
    (hirr : @IsIrreducible _ (zariskiTopology (affineSpace σ k)) Z) :
    (MvPolynomial.vanishingIdeal k Z).IsPrime := by
  obtain ⟨x, hx⟩ := hirr.1
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {p q} hpq => ?_⟩
  · have h1 : (1 : MvPolynomial σ k) ∈ MvPolynomial.vanishingIdeal k Z :=
      htop ▸ Submodule.mem_top
    simpa using h1 x hx
  · have hsub : Z ⊆ {y | (ofMvPoly p : (σ → k) → k) y = 0} ∪
        {y | (ofMvPoly q : (σ → k) → k) y = 0} := by
      intro y hy
      simpa [ofMvPoly, MvPolynomial.aeval_eq_eval, mul_eq_zero] using hpq y hy
    rcases (@isPreirreducible_iff_isClosed_union_isClosed _ (zariskiTopology (affineSpace σ k))
      Z).1 hirr.2 _ _ (isZariskiClosed_setOf_eq_zero _ _) (isZariskiClosed_setOf_eq_zero _ _)
      hsub with h | h
    · exact Or.inl ((ofMvPoly_mem_vanishingIdeal_iff Z p).1 fun y hy => h hy)
    · exact Or.inr ((ofMvPoly_mem_vanishingIdeal_iff Z q).1 fun y hy => h hy)

/-- Over an algebraically closed field the zero locus of a prime ideal is irreducible. -/
theorem isIrreducible_zeroLocus_of_isPrime [IsAlgClosed k] [Finite σ]
    (P : Ideal (MvPolynomial σ k)) [hP : P.IsPrime] :
    @IsIrreducible _ (zariskiTopology (affineSpace σ k)) (MvPolynomial.zeroLocus k P) := by
  let _ := zariskiTopology (affineSpace σ k)
  have hI : MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k P) = P :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  refine ⟨Set.nonempty_iff_ne_empty.2 fun h => hP.ne_top ?_,
    isPreirreducible_iff_isClosed_union_isClosed.2 fun C D hC hD hsub => ?_⟩
  · rw [← hI, h, MvPolynomial.vanishingIdeal_empty]
  · have hmul : MvPolynomial.vanishingIdeal k C * MvPolynomial.vanishingIdeal k D ≤ P := by
      refine Ideal.mul_le.2 fun p hp q hq => hI ▸ fun y hy => ?_
      rcases hsub hy with h | h
      · have h' : MvPolynomial.aeval y p = 0 := hp y h
        simp [-MvPolynomial.aeval_eq_eval, h']
      · have h' : MvPolynomial.aeval y q = 0 := hq y h
        simp [-MvPolynomial.aeval_eq_eval, h']
    rcases hP.mul_le.1 hmul with h | h
    · exact Or.inl ((MvPolynomial.zeroLocus_anti_mono h).trans
        (eq_zeroLocus_of_isZariskiClosed hC).le)
    · exact Or.inr ((MvPolynomial.zeroLocus_anti_mono h).trans
        (eq_zeroLocus_of_isZariskiClosed hD).le)

/-- Over an algebraically closed field the dimension of affine space is the Krull dimension of
its coordinate ring, the polynomial ring. -/
theorem dim_affineSpace_eq_ringKrullDim [IsAlgClosed k] [Finite σ] :
    dim (affineSpace σ k) Set.univ = ringKrullDim (MvPolynomial σ k) := by
  let _ := zariskiTopology (affineSpace σ k)
  have h0 : dim (affineSpace σ k) Set.univ = topologicalKrullDim (σ → k) :=
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ (σ → k)).isHomeomorph
  let e : (TopologicalSpace.IrreducibleCloseds (σ → k))ᵒᵈ ≃o
      PrimeSpectrum (MvPolynomial σ k) :=
    { toFun := fun Z => ⟨MvPolynomial.vanishingIdeal k ((OrderDual.ofDual Z).carrier),
        isPrime_vanishingIdeal_of_isIrreducible (OrderDual.ofDual Z).isIrreducible⟩
      invFun := fun P => OrderDual.toDual ⟨MvPolynomial.zeroLocus k P.asIdeal,
        isIrreducible_zeroLocus_of_isPrime P.asIdeal, isZariskiClosed_mvPolynomialZeroLocus _⟩
      left_inv := fun Z => congrArg OrderDual.toDual (TopologicalSpace.IrreducibleCloseds.ext
        (eq_zeroLocus_of_isZariskiClosed (OrderDual.ofDual Z).isClosed))
      right_inv := fun P => PrimeSpectrum.ext
        (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P.asIdeal)
      map_rel_iff' := fun {Z W} => by
        refine ⟨fun h => ?_, fun h => MvPolynomial.vanishingIdeal_anti_mono h⟩
        change ((OrderDual.ofDual W).carrier) ⊆ ((OrderDual.ofDual Z).carrier)
        have hW := eq_zeroLocus_of_isZariskiClosed (OrderDual.ofDual W).isClosed
        have hZ := eq_zeroLocus_of_isZariskiClosed (OrderDual.ofDual Z).isClosed
        exact (hW.symm.le.trans (MvPolynomial.zeroLocus_anti_mono h)).trans hZ.le }
  rw [h0, ringKrullDim, ← Order.krullDim_eq_of_orderIso e, Order.krullDim_orderDual]
  rfl

/-- The affine plane over an algebraically closed field has dimension two, and affine `n`-space
has dimension `n`. -/
theorem dim_affineSpace [IsAlgClosed k] (n : ℕ) :
    dim (affineSpace (Fin n) k) Set.univ = n := by
  rw [dim_affineSpace_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

/-- The affine plane over an algebraically closed field has dimension two. -/
theorem dim_affinePlane [IsAlgClosed k] :
    dim (affineSpace (Fin 2) k) Set.univ = 2 :=
  dim_affineSpace 2

/-- The dimension of a subset that is not closed can be smaller than that of its closure: an
algebraic curve meets the points `(2 ^ n, n)` of the complex plane in finitely many points, so they
have dimension one, while their closure is the plane. -/
theorem exists_dim_lt_dim_closure :
    ∃ (A : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ)) (Z : Set (Fin 2 → ℂ)),
      dim A Z < dim A (@closure _ (zariskiTopology A) Z) := by
  let Z : Set (Fin 2 → ℂ) := Set.range fun n : ℕ => ![(2 : ℂ) ^ n, (n : ℂ)]
  have hinf : Z.Infinite := Set.infinite_range_of_injective fun m n h =>
    Nat.cast_injective (R := ℂ) (by simpa using congrFun h 1)
  have hfin {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
      {x ∈ Z | MvPolynomial.eval x p = 0}.Finite := by
    refine ((FurtherNotions.finite_setOf_eval_two_pow_eq_zero hp).image
      fun n : ℕ => ![(2 : ℂ) ^ n, (n : ℂ)]).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    exact ⟨n, hn, rfl⟩
  have hcl : @closure _ (zariskiTopology (affineSpace (Fin 2) ℂ)) Z = Set.univ := by
    let _ := zariskiTopology (affineSpace (Fin 2) ℂ)
    obtain ⟨S, hS⟩ := (isZariskiClosed_affineSpace_iff (closure Z)).1 isClosed_closure
    have hS0 (p) (hp : p ∈ S) : p = 0 := by
      by_contra hp0
      refine hinf ((hfin hp0).subset fun x hx => ⟨hx, ?_⟩)
      exact (hS ▸ subset_closure hx : x ∈ {x | ∀ p ∈ S, MvPolynomial.eval x p = 0}) p hp
    rw [hS]
    exact Set.eq_univ_of_forall fun x p hp => by rw [hS0 p hp, map_zero]
  refine ⟨affineSpace (Fin 2) ℂ, Z, ?_⟩
  rw [hcl, dim_affinePlane, AlgebraicSet.dim_eq_one_of_infinite _ hinf (fun f hf => ?_) fun x _ => ?_]
  · exact_mod_cast one_lt_two
  · obtain ⟨p, hp⟩ := f.2
    refine (hfin (p := p) ?_).subset fun x hx => ⟨hx.1, by simpa [hp] using hx.2 f rfl⟩
    rintro rfl
    exact hf fun x _ => by simp [hp]
  · rw [zariskiTopology_affineSpace]
    refine (AffineVariety.isClosed_iff_isAlgebraicSet _).2 ⟨{p | MvPolynomial.eval x p = 0},
      Set.ext fun y => ⟨fun h p hp => h ▸ hp, fun h => funext fun i => ?_⟩⟩
    have hi : MvPolynomial.eval y (MvPolynomial.X i - MvPolynomial.C (x i)) = 0 := h _ (by simp)
    rwa [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hi

/-- Affine space in finitely many variables is a Noetherian space: Zariski closed sets are
determined by their ideals of polynomials. -/
theorem noetherianSpace_affineSpace [Finite σ] :
    @TopologicalSpace.NoetherianSpace (σ → k) (zariskiTopology (affineSpace σ k)) := by
  let _ := zariskiTopology (affineSpace σ k)
  have hanti : StrictAnti fun C : TopologicalSpace.Closeds (σ → k) =>
      MvPolynomial.vanishingIdeal k (C : Set (σ → k)) := fun C D h => by
    refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono h.le) fun he =>
      h.ne (TopologicalSpace.Closeds.ext ?_)
    rw [← eq_zeroLocus_of_isZariskiClosed C.isClosed,
      ← eq_zeroLocus_of_isZariskiClosed D.isClosed]
    exact congrArg (MvPolynomial.zeroLocus k) he.symm
  exact ((TopologicalSpace.noetherianSpace_TFAE _).out 0 1).2 hanti.wellFoundedLT

/-- An algebraic subset of affine space in finitely many variables is the union of finitely
many irreducible components. -/
theorem finite_irreducibleComponents_restrictAlgebra [Finite σ] (W : Set (σ → k)) :
    (irreducibleComponents (restrictAlgebra W)).Finite ∧
      ⋃₀ irreducibleComponents (restrictAlgebra W) = Set.univ := by
  refine ⟨?_, sUnion_irreducibleComponents _⟩
  rw [irreducibleComponents, zariskiTopology_restrictAlgebra]
  let _ := zariskiTopology (affineSpace σ k)
  have := noetherianSpace_affineSpace (k := k) (σ := σ)
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

end AffineSpaceDim

/-! ### Homomorphisms to the field: the Zariski topology on characters of the algebra -/

/-- Evaluation at a point of `V`, as a homomorphism of `k`-algebras from the algebra of
regular functions to `k`. -/
def evalAt (A : Subalgebra k (V → k)) (x : V) : A →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : V => k) x).comp A.val

/-- The Zariski topology of an algebraic set is induced, along the evaluation map, by the
Zariski topology on the set of `k`-algebra homomorphisms from its algebra of regular functions
to `k`. -/
theorem zariskiTopology_eq_induced (A : Subalgebra k (V → k)) :
    zariskiTopology A = TopologicalSpace.induced (evalAt A) (AlgHom.zariskiTopology k A) := by
  have key : ∀ C : Set (A →ₐ[k] k), IsClosed[AlgHom.zariskiTopology k A] C ↔
      ∃ s : Set A, C = {f | ∀ c ∈ s, f c = 0} := by
    intro C
    rw [← @_root_.isOpen_compl_iff _ _ (AlgHom.zariskiTopology k A),
      Unicity.isOpen_induced_ker_iff (AlgHom.kerMaximal k A) (fun _ => rfl)]
    refine exists_congr fun s => ?_
    rw [compl_eq_comm]
    refine ⟨fun h => h ▸ ?_, fun h => h ▸ ?_⟩ <;>
    · ext f
      simp
  refine TopologicalSpace.ext_iff_isClosed.2 fun Z => ?_
  rw [AlgebraicSet.isClosed_iff, @isClosed_induced_iff _ _ (AlgHom.zariskiTopology k A)]
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨{f | ∀ c ∈ S, f c = 0}, (key _).2 ⟨S, rfl⟩, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨S, rfl⟩ := (key C).1 hC
    exact ⟨S, rfl⟩

/-! ### Irreducible components: further values and properties -/

/-- When every function is regular, the irreducible components are the points. -/
theorem irreducibleComponents_top :
    irreducibleComponents (⊤ : Subalgebra k (V → k)) = Set.range fun x : V => ({x} : Set V) := by
  let _ := zariskiTopology (⊤ : Subalgebra k (V → k))
  have : DiscreteTopology V := discreteTopology_iff_forall_isClosed.2 isClosed_of_top
  ext Z
  change Z ∈ _root_.irreducibleComponents V ↔ _
  constructor
  · intro hZ
    have hirr : IsIrreducible Z := hZ.1
    obtain ⟨b, hb⟩ := hirr.1
    have hsub : Z ⊆ {b} := fun c hc => (isPreirreducible_iff_subsingleton.1 hirr.2) hc hb
    exact ⟨b, (Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hb)).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨isIrreducible_singleton, fun W hW hsub c hc =>
      (isPreirreducible_iff_subsingleton.1 hW.2) hc (hsub rfl)⟩

/-- When only the constants are regular and there is a point, the whole set is the only
irreducible component. -/
theorem irreducibleComponents_bot [Nonempty V] :
    irreducibleComponents (⊥ : Subalgebra k (V → k)) = {Set.univ} := by
  have hopen : ∀ U : Set V, IsOpen[zariskiTopology (⊥ : Subalgebra k (V → k))] U ↔
      U = ∅ ∨ U = Set.univ := fun U => by
    rw [zariskiTopology_bot]
    exact TopologicalSpace.isOpen_top_iff U
  let _ := zariskiTopology (⊥ : Subalgebra k (V → k))
  have : PreirreducibleSpace V := by
    refine ⟨fun U W hU hW hUn hWn => ?_⟩
    rcases (hopen U).1 hU with rfl | rfl
    · simp at hUn
    · rcases (hopen W).1 hW with rfl | rfl
      · simp at hWn
      · simp
  have : IrreducibleSpace V := ⟨‹_›⟩
  exact irreducibleComponents_eq_singleton

/-- A set without points has no irreducible component. -/
theorem irreducibleComponents_of_isEmpty [IsEmpty V] (A : Subalgebra k (V → k)) :
    irreducibleComponents A = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun Z hZ => ?_
  have hirr : @IsIrreducible V (zariskiTopology A) Z := hZ.1
  obtain ⟨x, -⟩ := hirr.1
  exact isEmptyElim x

/-- An irreducible component is an algebraic subset: the common zero set of a set of regular
functions. -/
theorem exists_eq_zeroLocus_of_mem_irreducibleComponents (A : Subalgebra k (V → k)) {Z : Set V}
    (hZ : Z ∈ irreducibleComponents A) : ∃ S : Set A, Z = zeroLocus A S :=
  (isZariskiClosed_iff A Z).1 (@isClosed_of_mem_irreducibleComponents V (zariskiTopology A) Z hZ)

/-- The vanishing ideal of an irreducible component is a prime ideal. -/
theorem vanishingIdeal_isPrime_of_mem_irreducibleComponents (A : Subalgebra k (V → k))
    {Z : Set V} (hZ : Z ∈ irreducibleComponents A) : (vanishingIdeal A Z).IsPrime := by
  have hirr : @IsIrreducible V (zariskiTopology A) Z := hZ.1
  obtain ⟨x, hx⟩ := hirr.1
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
  · have h1 : (1 : A) ∈ vanishingIdeal A Z := htop ▸ Submodule.mem_top
    have h2 : ((1 : A) : V → k) x = 0 := h1 x hx
    simp at h2
  · have hsub : Z ⊆ {y | (f : V → k) y = 0} ∪ {y | (g : V → k) y = 0} := by
      intro y hy
      have h1 : ((f * g : A) : V → k) y = 0 := hfg y hy
      simpa [mul_eq_zero] using h1
    rcases (@isPreirreducible_iff_isClosed_union_isClosed V (zariskiTopology A) Z).1 hirr.2 _ _
      (isZariskiClosed_setOf_eq_zero A f) (isZariskiClosed_setOf_eq_zero A g) hsub with h | h
    · exact Or.inl fun y hy => h hy
    · exact Or.inr fun y hy => h hy

/-- No irreducible component contains another one. -/
theorem eq_of_subset_of_mem_irreducibleComponents (A : Subalgebra k (V → k)) {Z W : Set V}
    (hZ : Z ∈ irreducibleComponents A) (hW : W ∈ irreducibleComponents A) (h : Z ⊆ W) :
    Z = W :=
  Set.Subset.antisymm h (hZ.2 hW.1 h)

/-- A point is not an irreducible component of the line over an infinite field. -/
theorem singleton_notMem_irreducibleComponents_line [Infinite k] (a : k) :
    ({a} : Set k) ∉ irreducibleComponents (line k) := by
  rw [irreducibleComponents_line]
  intro h
  have h1 : ({a} : Set k) = Set.univ := h
  exact Set.infinite_univ (h1 ▸ Set.finite_singleton a)

/-- The union of the two axes is not one of its irreducible components, and neither is the
point in which the axes meet. -/
theorem notMem_irreducibleComponents_cross [Infinite k] :
    (Set.univ : Set (Cross k)) ∉ irreducibleComponents (cross k) ∧
      ({⟨(0, 0), mul_zero 0⟩} : Set (Cross k)) ∉ irreducibleComponents (cross k) := by
  rw [irreducibleComponents_cross]
  have p10 : (⟨(1, 0), mul_zero 1⟩ : Cross k) ∈ (Set.univ : Set (Cross k)) := Set.mem_univ _
  have p01 : (⟨(0, 1), zero_mul 1⟩ : Cross k) ∈ (Set.univ : Set (Cross k)) := Set.mem_univ _
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · rw [h] at p01
      exact one_ne_zero p01
    · rw [h] at p10
      exact one_ne_zero p10
  · rintro (h | h)
    · have h1 : (⟨(1, 0), mul_zero 1⟩ : Cross k) ∈ ({⟨(0, 0), mul_zero 0⟩} : Set (Cross k)) := by
        rw [h]
        rfl
      have h2 := congrArg (fun p : Cross k => p.1.1) h1
      exact one_ne_zero h2
    · have h1 : (⟨(0, 1), zero_mul 1⟩ : Cross k) ∈ ({⟨(0, 0), mul_zero 0⟩} : Set (Cross k)) := by
        rw [h]
        rfl
      have h2 := congrArg (fun p : Cross k => p.1.2) h1
      exact one_ne_zero h2

/-! ### The complex numbers: comparison with the Euclidean topology -/

/-- An algebraic subset of `ℂ^σ` is closed in the Euclidean topology. -/
theorem isClosed_of_isZariskiClosed {σ : Type*} {Z : Set (σ → ℂ)}
    (hZ : IsZariskiClosed (affineSpace σ ℂ) Z) : IsClosed Z := by
  obtain ⟨S, rfl⟩ := (isZariskiClosed_affineSpace_iff Z).1 hZ
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

/-- The closed unit disc is closed in the Euclidean topology of the complex line and is not
Zariski closed there: the Zariski topology is strictly coarser. -/
theorem not_isZariskiClosed_closedBall :
    IsClosed (Metric.closedBall (0 : ℂ) 1) ∧
      ¬ IsZariskiClosed (line ℂ) (Metric.closedBall (0 : ℂ) 1) := by
  refine ⟨Metric.isClosed_closedBall, fun h => ?_⟩
  rcases (isZariskiClosed_line_iff _).1 h with hfin | huniv
  · exact Set.not_infinite.2 hfin (infinite_of_mem_nhds (0 : ℂ) (Metric.closedBall_mem_nhds 0 one_pos))
  · have h2 : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := huniv ▸ Set.mem_univ _
    simp at h2

/-- The solution set of `x y = 0` is Zariski closed in the plane, with the topology of the
polynomial functions. -/
theorem isZariskiClosed_mul_eq_zero :
    IsZariskiClosed (affineSpace (Fin 2) k) {v : Fin 2 → k | v 0 * v 1 = 0} :=
  (isZariskiClosed_affineSpace_iff _).2 ⟨{MvPolynomial.X 0 * MvPolynomial.X 1}, by ext v; simp⟩

/-! ### Projective space and quasi-projective sets

A subset of projective space has no embedding given by regular functions, but its Zariski
topology is recovered in two ways: as the quotient of the Zariski topology on the punctured cone
over it, and, chart by chart, as the Zariski topology of affine space. -/

section Projective

open scoped LinearAlgebra.Projectivization

variable {σ τ : Type*}

/-- A homogeneous polynomial of degree `n` takes the value `c ^ n * p(v)` at `c • v`. -/
theorem eval_smul_of_isHomogeneous {p : MvPolynomial σ k} {n : ℕ} (hp : p.IsHomogeneous n)
    (c : k) (v : σ → k) :
    MvPolynomial.eval (c • v) p = c ^ n * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hp.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

/-- Whether a homogeneous polynomial vanishes at a point of projective space does not depend on
the homogeneous coordinates chosen for the point. -/
theorem eval_rep_eq_zero_iff {p : MvPolynomial σ k} {n : ℕ} (hp : p.IsHomogeneous n)
    (v : σ → k) (hv : v ≠ 0) :
    MvPolynomial.eval (Projectivization.mk k v hv).rep p = 0 ↔ MvPolynomial.eval v p = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  rw [← ha, Units.smul_def, eval_smul_of_isHomogeneous hp]
  simp [a.ne_zero]

/-- Over an infinite field, a polynomial that vanishes on all non-zero multiples of a vector
has every homogeneous component vanishing at that vector. -/
theorem eval_homogeneousComponent_eq_zero [Infinite k] (p : MvPolynomial σ k) (v : σ → k)
    (h : ∀ c : k, c ≠ 0 → MvPolynomial.eval (c • v) p = 0) (d : ℕ) :
    MvPolynomial.eval v (MvPolynomial.homogeneousComponent d p) = 0 := by
  rcases lt_or_ge p.totalDegree d with hd | hd
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ hd, map_zero]
  set q : k[X] := ∑ i ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent i p)) * X ^ i with hq
  have hroot : ∀ c : k, c ≠ 0 → q.eval c = 0 := fun c hc => by
    rw [← h c hc]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    rw [hq, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i p)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc => hroot c hc)
  have hcoeff := congrArg (Polynomial.coeff · d) hq0
  simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff] at hcoeff
  rwa [if_pos hd] at hcoeff

/-- The punctured cone over a subset of projective space: the non-zero vectors of its points. -/
def coneOver (X : Set (ℙ k (σ → k))) : Set (σ → k) :=
  {v | ∃ h : v ≠ 0, Projectivization.mk k v h ∈ X}

/-- The projection of the punctured cone onto the subset of projective space. -/
def coneProj (X : Set (ℙ k (σ → k))) (v : coneOver X) : X :=
  ⟨Projectivization.mk k v.1 v.2.1, v.2.2⟩

/-- The quotient of the Zariski topology of the punctured cone over `X`, for the polynomial
functions on the cone. -/
@[instance_reducible]
def quotientOfCone (X : Set (ℙ k (σ → k))) : TopologicalSpace X :=
  TopologicalSpace.coinduced (coneProj X) (zariskiTopology (restrictAlgebra (coneOver X)))

/-- The subsets of `X` in projective space that are closed for the Zariski topology of the cone
are those cut out in `X` by homogeneous polynomials. -/
theorem isClosed_quotientOfCone_iff [Infinite k] (X : Set (ℙ k (σ → k))) (Z : Set X) :
    IsClosed[quotientOfCone X] Z ↔ ∃ S : Set (MvPolynomial σ k),
      (∀ p ∈ S, ∃ n, p.IsHomogeneous n) ∧
        Z = {x | ∀ p ∈ S, MvPolynomial.eval x.1.rep p = 0} := by
  refine (@isClosed_coinduced _ _ (zariskiTopology (restrictAlgebra (coneOver X))) _ _).trans ?_
  refine Iff.trans (isZariskiClosed_restrictAlgebra_iff _ _) ?_
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨{q | ∃ p ∈ S, ∃ d, q = MvPolynomial.homogeneousComponent d p}, ?_, ?_⟩
    · rintro _ ⟨p, -, d, rfl⟩
      exact ⟨d, MvPolynomial.homogeneousComponent_isHomogeneous d p⟩
    have hmem : ∀ v : coneOver X, coneProj X v ∈ Z ↔ ∀ p ∈ S, MvPolynomial.eval v.1 p = 0 :=
      fun v => Set.ext_iff.1 hS v
    ext ⟨x, hx⟩
    induction x using Projectivization.ind with | h v hv =>
    constructor
    · rintro hxZ _ ⟨p, hp, d, rfl⟩
      rw [eval_rep_eq_zero_iff (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
      refine eval_homogeneousComponent_eq_zero p v (fun c hc => ?_) d
      have hcv : c • v ≠ 0 := smul_ne_zero hc hv
      have hmk : Projectivization.mk k (c • v) hcv = Projectivization.mk k v hv :=
        (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨c, rfl⟩
      refine (hmem ⟨c • v, hcv, hmk ▸ hx⟩).1 ?_ p hp
      convert hxZ using 1
      exact Subtype.ext hmk
    · intro h
      refine (hmem ⟨v, hv, hx⟩).2 fun p hp => ?_
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun d _ => (eval_rep_eq_zero_iff
        (MvPolynomial.homogeneousComponent_isHomogeneous d p) v hv).1 (h _ ⟨p, hp, d, rfl⟩)
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S, Set.ext fun v => forall₂_congr fun p hp => ?_⟩
    obtain ⟨n, hn⟩ := hS p hp
    exact eval_rep_eq_zero_iff hn v.1 v.2.1

/-- In finitely many variables finitely many homogeneous polynomials suffice: the closed subsets
of a quasi-projective set are those cut out in it by finitely many homogeneous polynomials. -/
theorem isClosed_quotientOfCone_iff_finite [Infinite k] [Finite σ] (X : Set (ℙ k (σ → k)))
    (Z : Set X) : IsClosed[quotientOfCone X] Z ↔ ∃ S : Finset (MvPolynomial σ k),
      (∀ p ∈ S, ∃ n, p.IsHomogeneous n) ∧
        Z = {x | ∀ p ∈ S, MvPolynomial.eval x.1.rep p = 0} := by
  rw [isClosed_quotientOfCone_iff]
  refine ⟨?_, fun ⟨S, h⟩ => ⟨↑S, h⟩⟩
  rintro ⟨S, hS, rfl⟩
  obtain ⟨T, hTS, hT⟩ := Submodule.fg_span_iff_fg_span_finset_subset S |>.1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial σ k) S))
  refine ⟨T, fun p hp => hS p (hTS hp),
    Set.ext fun x => ⟨fun h p hp => h p (hTS hp), fun h p hp => ?_⟩⟩
  have hle : Submodule.span (MvPolynomial σ k) (T : Set (MvPolynomial σ k)) ≤
      RingHom.ker (MvPolynomial.eval x.1.rep) :=
    Submodule.span_le.2 fun q hq => RingHom.mem_ker.2 (h q hq)
  exact RingHom.mem_ker.1 (hle (hT ▸ Submodule.subset_span hp))

/-- The Zariski topology of a subset of projective space, defined by homogeneous polynomials, is
the quotient of the Zariski topology of the punctured cone over it. -/
theorem quotientOfCone_eq_projectivization [Infinite k] (X : Set (ℙ k (σ → k))) :
    quotientOfCone X =
      TopologicalSpace.induced Subtype.val (Projectivization.zariskiTopology k σ) := by
  refine le_antisymm ?_ (fun U hU => ?_)
  · rw [Projectivization.zariskiTopology, induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨_, ⟨p, n, hp, rfl⟩, rfl⟩
    rw [← @isClosed_compl_iff _ (quotientOfCone X), isClosed_quotientOfCone_iff]
    exact ⟨{p}, fun q hq => ⟨n, Set.mem_singleton_iff.1 hq ▸ hp⟩, by ext x; simp⟩
  · let _ : TopologicalSpace (ℙ k (σ → k)) := Projectivization.zariskiTopology k σ
    rw [← @isClosed_compl_iff _ (quotientOfCone X), isClosed_quotientOfCone_iff] at hU
    obtain ⟨S, hS, hUS⟩ := hU
    rw [← @isClosed_compl_iff, hUS]
    have hC : IsClosed (⋂ p ∈ S, {x : ℙ k (σ → k) | MvPolynomial.eval x.rep p = 0}) :=
      isClosed_biInter fun p hp => by
        obtain ⟨n, hn⟩ := hS p hp
        rw [← isOpen_compl_iff]
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, n, hn, rfl⟩
    exact isClosed_induced_iff.2 ⟨_, hC, by ext x; simp⟩

/-- The affine chart of projective space where the coordinate `none` is one. -/
def chart (y : τ → k) : ℙ k (Option τ → k) :=
  Projectivization.mk k (fun o => o.elim 1 y) fun h => one_ne_zero (congrFun h none)

/-- On an affine chart the Zariski topology of projective space is that of affine space with the
polynomial functions: every polynomial can be made homogeneous with the extra coordinate. -/
theorem zariskiTopology_affineSpace_eq_induced_chart :
    zariskiTopology (affineSpace τ k) =
      TopologicalSpace.induced chart (Projectivization.zariskiTopology k (Option τ)) := by
  refine le_antisymm ?_ (fun U hU => ?_)
  · rw [Projectivization.zariskiTopology, induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨_, ⟨p, n, hp, rfl⟩, rfl⟩
    rw [← @isClosed_compl_iff _ (zariskiTopology (affineSpace τ k))]
    refine (isZariskiClosed_affineSpace_iff _).2 ⟨{MvPolynomial.aeval
      (fun o : Option τ => o.elim 1 MvPolynomial.X) p}, Set.ext fun y => ?_⟩
    have hev : MvPolynomial.eval y (MvPolynomial.aeval
        (fun o : Option τ => o.elim (1 : MvPolynomial τ k) MvPolynomial.X) p) =
          MvPolynomial.eval (fun o => o.elim 1 y) p := by
      rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        ← MvPolynomial.aeval_eq_eval]
      congr 2
      funext o
      cases o <;> simp
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_not,
      Set.mem_singleton_iff, forall_eq, hev]
    exact eval_rep_eq_zero_iff hp _ _
  · let _ : TopologicalSpace (ℙ k (Option τ → k)) := Projectivization.zariskiTopology k (Option τ)
    rw [← @isClosed_compl_iff _ (zariskiTopology (affineSpace τ k))] at hU
    obtain ⟨S, hS⟩ := (isZariskiClosed_affineSpace_iff _).1 hU
    let hom : MvPolynomial τ k → MvPolynomial (Option τ) k := fun q =>
      ∑ d ∈ Finset.range (q.totalDegree + 1), MvPolynomial.X none ^ (q.totalDegree - d) *
        MvPolynomial.rename some (MvPolynomial.homogeneousComponent d q)
    have hhom : ∀ q, (hom q).IsHomogeneous q.totalDegree := fun q => by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
      have hle : d ≤ q.totalDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      convert (MvPolynomial.isHomogeneous_X_pow none (q.totalDegree - d)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous d q).rename_isHomogeneous using 1
      omega
    have heval : ∀ q (y : τ → k),
        MvPolynomial.eval (fun o => o.elim 1 y) (hom q) = MvPolynomial.eval y q := fun q y => by
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent q, map_sum]
      simp [hom, map_sum, MvPolynomial.eval_rename, Function.comp_def]
    rw [← @isClosed_compl_iff, hS]
    have hC : IsClosed (⋂ q ∈ S, {x : ℙ k (Option τ → k) |
        MvPolynomial.eval x.rep (hom q) = 0}) := isClosed_biInter fun q _ => by
      rw [← isOpen_compl_iff]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, hhom q, rfl⟩
    refine isClosed_induced_iff.2 ⟨_, hC, Set.ext fun y => ?_⟩
    simp only [chart, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    exact forall₂_congr fun q _ => (eval_rep_eq_zero_iff (hhom q) _ _).trans (by rw [heval])

/-- The conic `x₀ x₁ = x₂²` is closed in the projective plane for the topology of the cone. -/
theorem isClosed_conic [Infinite k] :
    IsClosed[quotientOfCone (Set.univ : Set (ℙ k (Fin 3 → k)))]
      {x | x.1.rep 0 * x.1.rep 1 = x.1.rep 2 ^ 2} :=
  (isClosed_quotientOfCone_iff _ _).2 ⟨{MvPolynomial.X 0 * MvPolynomial.X 1 -
      MvPolynomial.X 2 ^ 2}, fun _ hp => ⟨2, Set.mem_singleton_iff.1 hp ▸
        ((MvPolynomial.isHomogeneous_X k 0).mul (MvPolynomial.isHomogeneous_X k 1)).sub
          (MvPolynomial.isHomogeneous_X_pow 2 2)⟩,
    by ext x; simp [sub_eq_zero]⟩

end Projective

end AlgebraicSet.ZariskiSanity

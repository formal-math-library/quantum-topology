import Canon.ChordDiagram.SurfaceHorizontal
import Canon.Lemmas.ChordDiagram.SurfaceHorizontal
import Canon.Lemmas.ChordDiagram.LabelOperators
import Canon.Lemmas.Topology.PuncturedPlaneDisplacement
import Canon.ChordDiagram.Horizontal
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.ChordDiagram.ThreeStrands
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Tests for the algebra of horizontal chord diagrams on strings over a surface

* The relations between the generators, and the universal property of the presentation.
* The group algebra of the product of the fundamental groups sits inside, as the diagrams
  without chords; forgetting the chords maps onto it; on at most one string the algebra is the
  group algebra.
* The number of chords is a degree; a chord symbol is not a combination of diagrams without
  chords. The algebra is graded by the number of chords, every element is the sum of its
  homogeneous parts, and the part of degree zero is spanned by the diagrams without chords.
* The disc: over a simply connected space the algebra is the algebra of horizontal chord
  diagrams on `n` strands; over any space it maps to that algebra, and on three strings it is not
  commutative.
* Chord symbols remember their labels. In the punctured plane a family of loops passes through a
  chord symbol by changing its displacement by the difference of the displacements of the two
  loops on its strings; one turn of a string around the puncture does not commute with a chord.
* Moving the base points along paths gives an isomorphic algebra.
-/

namespace ChordDiagram.SurfaceHorizontalAlgebra.Sanity

open Polynomial MulOpposite

section Presentation

variable (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] {n : ℕ} (p : Fin n → X)

/-- Relation. The diagram without chords whose strings are constant is the unit. -/
theorem loop_refl_eq_one : loop k p (fun i => Path.Homotopic.Quotient.refl (p i)) = 1 :=
  loop_refl k p

/-- Relation. Diagrams without chords multiply as the families of loops do: the product of `g`
and `h` is the family of the concatenations, the loops of `g` run first. So the second factor of
a product is stacked above the first. -/
theorem loop_mul_loop_eq (g h : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    loop k p g * loop k p h = loop k p fun i => (g i).trans (h i) :=
  loop_mul_loop k g h

/-- Property. The class of a family of loops is invertible, with inverse the class of the family
of the reversed loops. -/
theorem loop_mul_loop_symm_eq_one (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    loop k p g * loop k p (fun i => (g i).symm) = 1 ∧
      loop k p (fun i => (g i).symm) * loop k p g = 1 :=
  ⟨loop_mul_loop_symm k g, loop_symm_mul_loop k g⟩

/-- Relation. A chord symbol is the chord symbol of the reversed path between the exchanged
strings. -/
theorem chord_eq_chord_symm (i j : Fin n) (hij : i ≠ j)
    (a : Path.Homotopic.Quotient (p i) (p j)) :
    chord k p i j hij a = chord k p j i hij.symm a.symm :=
  chord_symm k i j hij a

/-- Relation. Conjugating the chord symbol `t_ij^a` by a family `g` of loops gives the chord
symbol whose path runs along `g i`, then `a`, then `g j` backwards. -/
theorem loop_mul_chord_mul_loop_symm (g : ∀ i, Path.Homotopic.Quotient (p i) (p i))
    (i j : Fin n) (hij : i ≠ j) (a : Path.Homotopic.Quotient (p i) (p j)) :
    loop k p g * chord k p i j hij a * loop k p (fun i => (g i).symm) =
      chord k p i j hij (((g i).trans a).trans (g j).symm) :=
  loop_mul_chord_mul_loop k g i j hij a

/-- Relation. Two chord symbols on four distinct strings commute. -/
theorem commute_chord_chord (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m)
    (a : Path.Homotopic.Quotient (p i) (p j)) (b : Path.Homotopic.Quotient (p l) (p m))
    (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    Commute (chord k p i j hij a) (chord k p l m hlm b) :=
  chord_mul_chord_of_disjoint k i j l m hij hlm a b hil him hjl hjm

/-- Relation. The four-term relation: on three distinct strings `i`, `j`, `l` the chord symbol
of `a` from `i` to `j` commutes with the sum of the chord symbols of `a` followed by `b`, from
`i` to `l`, and of `b`, from `j` to `l`. -/
theorem commute_chord_add (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a : Path.Homotopic.Quotient (p i) (p j)) (b : Path.Homotopic.Quotient (p j) (p l)) :
    Commute (chord k p i j hij a) (chord k p i l hil (a.trans b) + chord k p j l hjl b) :=
  chord_mul_add k i j l hij hil hjl a b

/-- Property. The universal property of the presentation: two families in a `k`-algebra, one
indexed by the families of loops and one by the chord symbols, that satisfy the six relations
are the images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom {B : Type*} [Semiring B] [Algebra k B]
    (fL : (∀ i, Path.Homotopic.Quotient (p i) (p i)) → B)
    (fT : ∀ i j : Fin n, i ≠ j → Path.Homotopic.Quotient (p i) (p j) → B)
    (h_one : fL (fun i => Path.Homotopic.Quotient.refl (p i)) = 1)
    (h_mul : ∀ g h, fL g * fL h = fL fun i => (g i).trans (h i))
    (h_symm : ∀ i j hij a, fT i j hij a = fT j i hij.symm a.symm)
    (h_conj : ∀ g i j hij a, fL g * fT i j hij a * fL (fun i => (g i).symm) =
      fT i j hij (((g i).trans a).trans (g j).symm))
    (h_comm : ∀ i j l m hij hlm a b, i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      fT i j hij a * fT l m hlm b = fT l m hlm b * fT i j hij a)
    (h_4T : ∀ i j l hij hil hjl a b,
      fT i j hij a * (fT i l hil (a.trans b) + fT j l hjl b) =
        (fT i l hil (a.trans b) + fT j l hjl b) * fT i j hij a) :
    ∃! φ : SurfaceHorizontalAlgebra k p →ₐ[k] B,
      (∀ g, φ (loop k p g) = fL g) ∧ ∀ i j hij a, φ (chord k p i j hij a) = fT i j hij a := by
  refine ⟨lift fL fT h_one h_mul h_symm h_conj h_comm h_4T,
    ⟨fun g => lift_loop _ _ _ _ _ _ _ _ g, fun i j hij a => lift_chord _ _ _ _ _ _ _ _ i j hij a⟩,
    fun φ hφ => algHom_ext (fun g => ?_) fun i j hij a => ?_⟩
  · rw [hφ.1, lift_loop]
  · rw [hφ.2, lift_chord]

end Presentation

section GroupAlgebra

variable (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] {n : ℕ} (p : Fin n → X)

/-- The algebra map onto the group algebra that forgets the chords. -/
private noncomputable def retraction :
    SurfaceHorizontalAlgebra k p →ₐ[k] MonoidAlgebra k (∀ i, (FundamentalGroup X (p i))ᵐᵒᵖ) :=
  lift (fun g => MonoidAlgebra.of k _ fun i => op (FundamentalGroup.fromPath (g i)))
    (fun _ _ _ _ => 0) (map_one _) (fun g h => (map_mul _ _ _).symm) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => by simp)

/-- The algebra map from the group algebra given by the diagrams without chords. -/
private noncomputable def section' :
    MonoidAlgebra k (∀ i, (FundamentalGroup X (p i))ᵐᵒᵖ) →ₐ[k] SurfaceHorizontalAlgebra k p :=
  MonoidAlgebra.lift k _ _
    { toFun := fun x => loop k p fun i => FundamentalGroup.toPath (x i).unop
      map_one' := loop_refl k p
      map_mul' := fun _ _ => (loop_mul_loop k _ _).symm }

private theorem retraction_comp_section :
    (retraction k p).comp (section' k p) =
      AlgHom.id k (MonoidAlgebra k (∀ i, (FundamentalGroup X (p i))ᵐᵒᵖ)) := by
  refine (MonoidAlgebra.lift k _ _).symm.injective (MonoidHom.ext fun x => ?_)
  have h : section' k p (MonoidAlgebra.of k _ x) =
      loop k p fun i => FundamentalGroup.toPath (x i).unop := MonoidAlgebra.lift_of _ _
  exact (congrArg (retraction k p) h).trans (lift_loop _ _ _ _ _ _ _ _ _)

/-- Value. The group algebra of the product of the fundamental groups at the base points sits
inside `A_n(Σ)`, as the diagrams without chords. The groups are the opposites of Mathlib's, whose
product runs the second factor first. -/
theorem exists_injective_algHom_monoidAlgebra :
    ∃ s : MonoidAlgebra k (∀ i, (FundamentalGroup X (p i))ᵐᵒᵖ) →ₐ[k]
        SurfaceHorizontalAlgebra k p,
      Function.Injective s ∧
        ∀ x, s (MonoidAlgebra.of k _ x) = loop k p fun i => FundamentalGroup.toPath (x i).unop :=
  ⟨section' k p, Function.LeftInverse.injective (g := retraction k p) fun x =>
    AlgHom.congr_fun (retraction_comp_section k p) x, fun _ => MonoidAlgebra.lift_of _ _⟩

/-- Value. Forgetting the chords: there is an algebra map from `A_n(Σ)` onto the group algebra of
the product of the fundamental groups that sends a diagram without chords to its family of loops
and every chord symbol to zero. -/
theorem exists_algHom_monoidAlgebra_chord_eq_zero :
    ∃ r : SurfaceHorizontalAlgebra k p →ₐ[k]
        MonoidAlgebra k (∀ i, (FundamentalGroup X (p i))ᵐᵒᵖ),
      (∀ g, r (loop k p g) = MonoidAlgebra.of k _ fun i => op (FundamentalGroup.fromPath (g i))) ∧
        ∀ i j hij a, r (chord k p i j hij a) = 0 :=
  ⟨retraction k p, fun g => lift_loop _ _ _ _ _ _ _ _ g,
    fun i j hij a => lift_chord _ _ _ _ _ _ _ _ i j hij a⟩

/-- Value. On at most one string there is no chord, and `A_n(Σ)` is the group algebra of the
fundamental group: for `n = 1` it is `k[π_1(Σ, p_1)]`, and for `n = 0` it is `k`. -/
theorem exists_algEquiv_monoidAlgebra_of_le_one (hn : n ≤ 1) :
    ∃ e : SurfaceHorizontalAlgebra k p ≃ₐ[k]
        MonoidAlgebra k (∀ i, (FundamentalGroup X (p i))ᵐᵒᵖ),
      ∀ g, e (loop k p g) = MonoidAlgebra.of k _ fun i => op (FundamentalGroup.fromPath (g i)) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have h : (section' k p).comp (retraction k p) = AlgHom.id k _ := by
    refine algHom_ext (fun g => ?_) fun i j hij a => absurd (Subsingleton.elim i j) hij
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    exact (congrArg (section' k p) (lift_loop _ _ _ _ _ _ _ _ g)).trans
      (MonoidAlgebra.lift_of _ _)
  exact ⟨AlgEquiv.ofAlgHom (retraction k p) (section' k p) (retraction_comp_section k p) h,
    fun g => lift_loop _ _ _ _ _ _ _ _ g⟩

end GroupAlgebra

section Degree

variable (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] {n : ℕ} (p : Fin n → X)

/-- Property. The number of chords is a degree: there is an algebra map to the polynomials in one
variable that sends the diagrams without chords to `1` and every chord symbol to the variable, so
a product of `d` chord symbols and of families of loops goes to the `d`-th power of the
variable. -/
theorem exists_algHom_polynomial :
    ∃ δ : SurfaceHorizontalAlgebra k p →ₐ[k] k[X],
      (∀ g, δ (loop k p g) = 1) ∧ ∀ i j hij a, δ (chord k p i j hij a) = Polynomial.X :=
  ⟨lift (fun _ => 1) (fun _ _ _ _ => Polynomial.X) rfl (fun _ _ => mul_one 1) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ _ => by rw [one_mul, mul_one]) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ => mul_comm _ _),
    fun g => lift_loop _ _ _ _ _ _ _ _ g, fun i j hij a => lift_chord _ _ _ _ _ _ _ _ i j hij a⟩

/-- Value. A chord symbol is not zero, and it is not a linear combination of diagrams without
chords: it has degree one and they have degree zero. -/
theorem chord_ne_zero_and_notMem_span [Nontrivial k] (i j : Fin n) (hij : i ≠ j)
    (a : Path.Homotopic.Quotient (p i) (p j)) :
    chord k p i j hij a ≠ 0 ∧ chord k p i j hij a ∉ Submodule.span k (Set.range (loop k p)) := by
  obtain ⟨δ, hδ1, hδ2⟩ := exists_algHom_polynomial k p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg δ h
    rw [hδ2, map_zero] at h1
    exact Polynomial.X_ne_zero h1
  · have h1 : δ (chord k p i j hij a) ∈
        Submodule.map δ.toLinearMap (Submodule.span k (Set.range (loop k p))) :=
      Submodule.mem_map_of_mem h
    rw [Submodule.map_span, hδ2] at h1
    have h2 : δ.toLinearMap '' Set.range (loop k p) ⊆ {(1 : k[X])} := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact hδ1 g
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.span_mono h2 h1)
    have h3 := congrArg (fun q : k[X] => q.coeff 1) hc
    simp [Polynomial.coeff_one] at h3

end Degree

section Grading

variable (k : Type*) [CommRing k] {S : Type*} [TopologicalSpace S] {n : ℕ} (p : Fin n → S)

private theorem C_mul_X_mul_C_mul_X {R : Type*} [Semiring R] (a b : R) :
    (C a * X) * (C b * X) = C (a * b) * X ^ 2 := by
  rw [mul_assoc, ← mul_assoc X, X_mul_C, mul_assoc, ← mul_assoc, ← C_mul, sq]

/-- The algebra map that marks every chord symbol with the variable. -/
private noncomputable def grading :
    SurfaceHorizontalAlgebra k p →ₐ[k] (SurfaceHorizontalAlgebra k p)[X] :=
  lift (fun g => C (loop k p g)) (fun i j hij a => C (chord k p i j hij a) * X)
    (by rw [loop_refl, C_1])
    (fun g h => by rw [← C_mul, loop_mul_loop])
    (fun i j hij a => by rw [chord_symm])
    (fun g i j hij a => by
      rw [← mul_assoc, ← C_mul, mul_assoc, X_mul_C, ← mul_assoc, ← C_mul,
        loop_mul_chord_mul_loop])
    (fun i j l m hij hlm a b h1 h2 h3 h4 => by
      rw [C_mul_X_mul_C_mul_X, C_mul_X_mul_C_mul_X,
        chord_mul_chord_of_disjoint k i j l m hij hlm a b h1 h2 h3 h4])
    (fun i j l hij hil hjl a b => by
      rw [← add_mul, ← C_add, C_mul_X_mul_C_mul_X, C_mul_X_mul_C_mul_X, chord_mul_add])

private theorem grading_loop (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    grading k p (loop k p g) = C (loop k p g) :=
  lift_loop _ _ _ _ _ _ _ _ g

private theorem grading_chord (i j : Fin n) (hij : i ≠ j)
    (a : Path.Homotopic.Quotient (p i) (p j)) :
    grading k p (chord k p i j hij a) = C (chord k p i j hij a) * X :=
  lift_chord _ _ _ _ _ _ _ _ i j hij a

private theorem grading_coeff_of_eq (x : SurfaceHorizontalAlgebra k p) (e : ℕ)
    (h : grading k p x = C x * X ^ e) (d : ℕ) :
    grading k p ((grading k p x).coeff d) = C ((grading k p x).coeff d) * X ^ d := by
  rw [h, coeff_C_mul_X_pow]
  split_ifs with hd
  · rw [hd, h]
  · rw [map_zero, C_0, zero_mul]

private theorem grading_coeff (x : SurfaceHorizontalAlgebra k p) (d : ℕ) :
    grading k p ((grading k p x).coeff d) = C ((grading k p x).coeff d) * X ^ d := by
  induction x using induction_on generalizing d with
  | algebraMap r =>
    refine grading_coeff_of_eq k p _ 0 ?_ d
    rw [AlgHom.commutes, pow_zero, mul_one]
    rfl
  | loop g => exact grading_coeff_of_eq k p _ 0 (by rw [grading_loop, pow_zero, mul_one]) d
  | chord i j hij a => exact grading_coeff_of_eq k p _ 1 (by rw [grading_chord, pow_one]) d
  | add a b ha hb => rw [map_add, coeff_add, map_add, ha, hb, C_add, add_mul]
  | mul a b ha hb =>
    rw [map_mul, coeff_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_mul, ha, hb, C_mul, mul_assoc, ← mul_assoc (Polynomial.X ^ x.1), X_pow_mul_C,
      mul_assoc, ← pow_add, ← mul_assoc, Finset.mem_antidiagonal.mp hx]

/-- Setting the variable to `1`. -/
private noncomputable def evalOne :
    (SurfaceHorizontalAlgebra k p)[X] →+* SurfaceHorizontalAlgebra k p :=
  eval₂RingHom' (RingHom.id _) 1 fun a => Commute.one_right a

private theorem eval_one_grading (x : SurfaceHorizontalAlgebra k p) :
    (grading k p x).eval 1 = x := by
  change evalOne k p (grading k p x) = x
  induction x using induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact eval₂_C _ _
  | loop g =>
    rw [grading_loop]
    exact eval₂_C _ _
  | chord i j hij a =>
    rw [grading_chord, map_mul]
    change eval₂ _ _ _ * eval₂ _ _ _ = _
    rw [eval₂_C, eval₂_X, mul_one]
    rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-- Setting the variable to `0`. -/
private noncomputable def evalZero :
    (SurfaceHorizontalAlgebra k p)[X] →+* SurfaceHorizontalAlgebra k p :=
  eval₂RingHom' (RingHom.id _) 0 fun a => Commute.zero_right a

private theorem mul_mem_span_range_loop {a b : SurfaceHorizontalAlgebra k p}
    (ha : a ∈ Submodule.span k (Set.range (loop k p)))
    (hb : b ∈ Submodule.span k (Set.range (loop k p))) :
    a * b ∈ Submodule.span k (Set.range (loop k p)) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩
  exact ⟨_, (loop_mul_loop k g g').symm⟩

private theorem eval_zero_grading_mem (x : SurfaceHorizontalAlgebra k p) :
    (grading k p x).eval 0 ∈ Submodule.span k (Set.range (loop k p)) := by
  change evalZero k p (grading k p x) ∈ _
  induction x using induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes]
    have h : evalZero k p (algebraMap k _ r) = r • loop k p fun i =>
        Path.Homotopic.Quotient.refl (p i) := by
      rw [loop_refl, Algebra.smul_def, mul_one]
      exact eval₂_C _ _
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | loop g =>
    rw [grading_loop]
    have h : evalZero k p (C (loop k p g)) = loop k p g := eval₂_C _ _
    rw [h]
    exact Submodule.subset_span ⟨g, rfl⟩
  | chord i j hij a =>
    rw [grading_chord, map_mul]
    have h : evalZero k p (Polynomial.X) = 0 := eval₂_X _ _
    rw [h, mul_zero]
    exact Submodule.zero_mem _
  | add a b ha hb =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ ha hb
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact mul_mem_span_range_loop k p ha hb

private theorem grading_eq_C_iff (x : SurfaceHorizontalAlgebra k p) :
    grading k p x = C x ↔ x ∈ Submodule.span k (Set.range (loop k p)) := by
  constructor
  · intro h
    have h1 := eval_zero_grading_mem k p x
    rwa [h, eval_C] at h1
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact grading_loop k p g
    | zero => rw [map_zero, C_0]
    | add x y _ _ hx hy => rw [map_add, hx, hy, C_add]
    | smul r x _ hx => rw [map_smul, hx, smul_C]

/-- Property. The grading by the number of chords. There is an algebra map `δ` from `A_n(Σ)` to
the polynomials with coefficients in `A_n(Σ)` that fixes the diagrams without chords and
multiplies every chord symbol by the variable. The coefficient of the `d`-th power of the
variable in `δ x` is the part of `x` of degree `d`: it is homogeneous of degree `d`, and `x` is
the sum of these parts. So `A_n(Σ)` is graded, the families of loops in degree `0` and the chord
symbols in degree `1`; and the elements of degree `0`, those with `δ x = x`, are exactly the
linear combinations of the diagrams without chords, the image of the group algebra. -/
theorem exists_grading :
    ∃ δ : SurfaceHorizontalAlgebra k p →ₐ[k] (SurfaceHorizontalAlgebra k p)[X],
      (∀ g, δ (loop k p g) = C (loop k p g)) ∧
      (∀ i j hij a, δ (chord k p i j hij a) = C (chord k p i j hij a) * Polynomial.X) ∧
      (∀ x d, δ ((δ x).coeff d) = C ((δ x).coeff d) * Polynomial.X ^ d) ∧
      (∀ x, (δ x).eval 1 = x) ∧
      ∀ x, δ x = C x ↔ x ∈ Submodule.span k (Set.range (loop k p)) :=
  ⟨grading k p, grading_loop k p, grading_chord k p, grading_coeff k p, eval_one_grading k p,
    grading_eq_C_iff k p⟩

end Grading

section Disc

variable (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] {n : ℕ} (p : Fin n → X)

/-- The algebra map to the algebra of horizontal chord diagrams on `n` strands that forgets the
loops and the labels of the chords. -/
private noncomputable def forget : SurfaceHorizontalAlgebra k p →ₐ[k] HorizontalAlgebra k n :=
  lift (fun _ => 1) (fun i j hij _ => HorizontalAlgebra.chord k i j hij) rfl
    (fun _ _ => mul_one 1) (fun i j hij _ => HorizontalAlgebra.chord_comm k i j hij)
    (fun _ _ _ _ _ => by rw [one_mul, mul_one])
    (fun i j l m hij hlm _ _ h1 h2 h3 h4 =>
      HorizontalAlgebra.chord_mul_chord_of_disjoint i j l m hij hlm h1 h2 h3 h4)
    (fun i j l hij hil hjl _ _ => HorizontalAlgebra.chord_mul_add i j l hij hil hjl)

/-- Property. Forgetting the surface: for every space there is an algebra map from `A_n(Σ)` to the
algebra of horizontal chord diagrams on `n` strands that sends the diagrams without chords to `1`
and the chord symbol `t_ij^a` to the chord `u_ij`. -/
theorem exists_algHom_horizontalAlgebra :
    ∃ φ : SurfaceHorizontalAlgebra k p →ₐ[k] HorizontalAlgebra k n,
      (∀ g, φ (loop k p g) = 1) ∧
        ∀ i j hij a, φ (chord k p i j hij a) = HorizontalAlgebra.chord k i j hij :=
  ⟨forget k p, fun g => lift_loop _ _ _ _ _ _ _ _ g,
    fun i j hij a => lift_chord _ _ _ _ _ _ _ _ i j hij a⟩

/-- Value. The disc: over a simply connected space, so over a disc, every label is unique and
`A_n(Σ)` is the algebra of horizontal chord diagrams on `n` strands, generated by the chords
`u_ij = u_ji` with `[u_ij, u_lm] = 0` for disjoint pairs and `[u_ij, u_il + u_jl] = 0`. -/
theorem exists_algEquiv_horizontalAlgebra [SimplyConnectedSpace X] :
    ∃ e : SurfaceHorizontalAlgebra k p ≃ₐ[k] HorizontalAlgebra k n,
      (∀ g, e (loop k p g) = 1) ∧
        ∀ i j hij a, e (chord k p i j hij a) = HorizontalAlgebra.chord k i j hij := by
  classical
  let c : ∀ i j, Path.Homotopic.Quotient (p i) (p j) := fun i j =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (p i) (p j))
  let f : Fin n → Fin n → SurfaceHorizontalAlgebra k p := fun i j =>
    if h : i ≠ j then chord k p i j h (c i j) else 0
  have hf : ∀ i j (h : i ≠ j) (a : Path.Homotopic.Quotient (p i) (p j)),
      f i j = chord k p i j h a := fun i j h a => by
    rw [show f i j = chord k p i j h (c i j) from dif_pos h, Subsingleton.elim (c i j) a]
  let ψ : HorizontalAlgebra k n →ₐ[k] SurfaceHorizontalAlgebra k p :=
    HorizontalAlgebra.liftFamily f
      (fun i j => by
        by_cases h : i ≠ j
        · rw [hf i j h (c i j), hf j i h.symm (c i j).symm]
          exact chord_symm k i j h _
        · rw [show f i j = 0 from dif_neg h, show f j i = 0 from dif_neg fun h' => h h'.symm])
      (fun i j l hij hil hjl => by
        rw [hf i j hij (c i j), hf i l hil ((c i j).trans (c j l)), hf j l hjl (c j l)]
        exact chord_mul_add k i j l hij hil hjl _ _)
      (fun i j l m hij hlm h1 h2 h3 h4 => by
        rw [hf i j hij (c i j), hf l m hlm (c l m)]
        exact chord_mul_chord_of_disjoint k i j l m hij hlm _ _ h1 h2 h3 h4)
  have h1 : (forget k p).comp ψ = AlgHom.id k _ := by
    refine HorizontalAlgebra.algHom_ext fun d => ?_
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk d
    change forget k p (ψ (HorizontalAlgebra.chord k i j h)) = HorizontalAlgebra.chord k i j h
    rw [HorizontalAlgebra.liftFamily_chord, hf i j h (c i j)]
    exact lift_chord _ _ _ _ _ _ _ _ i j h _
  have h2 : ψ.comp (forget k p) = AlgHom.id k _ := by
    refine algHom_ext (fun g => ?_) fun i j hij a => ?_
    · rw [AlgHom.comp_apply, AlgHom.id_apply,
        show forget k p (loop k p g) = 1 from lift_loop _ _ _ _ _ _ _ _ g, map_one,
        ← loop_refl k p]
      exact congrArg (loop k p) (funext fun i => Subsingleton.elim _ _)
    · rw [AlgHom.comp_apply, AlgHom.id_apply,
        show forget k p (chord k p i j hij a) = HorizontalAlgebra.chord k i j hij from
          lift_chord _ _ _ _ _ _ _ _ i j hij a, HorizontalAlgebra.liftFamily_chord, hf i j hij a]
  exact ⟨AlgEquiv.ofAlgHom (forget k p) ψ h1 h2, fun g => lift_loop _ _ _ _ _ _ _ _ g,
    fun i j hij a => lift_chord _ _ _ _ _ _ _ _ i j hij a⟩

/-- Value. The open unit disc of the plane: for any base points, `A_n` of the disc is the
algebra of horizontal chord diagrams on `n` strands. -/
theorem exists_algEquiv_horizontalAlgebra_disc (p : Fin n → Metric.ball (0 : ℂ) 1) :
    ∃ e : SurfaceHorizontalAlgebra k p ≃ₐ[k] HorizontalAlgebra k n,
      ∀ i j hij a, e (chord k p i j hij a) = HorizontalAlgebra.chord k i j hij := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
  obtain ⟨e, -, he⟩ := exists_algEquiv_horizontalAlgebra k p
  exact ⟨e, he⟩

/-- Value. On three strings the order of the chords matters: for any space and any labels, the
chord symbols on the strings `0, 1` and on the strings `1, 2` do not commute. -/
theorem chord_mul_chord_ne [Nontrivial k] (p : Fin 3 → X)
    (a : Path.Homotopic.Quotient (p 0) (p 1)) (b : Path.Homotopic.Quotient (p 1) (p 2)) :
    chord k p 0 1 (by decide) a * chord k p 1 2 (by decide) b ≠
      chord k p 1 2 (by decide) b * chord k p 0 1 (by decide) a := by
  intro h
  have h0 := congrArg (forget k p) h
  rw [map_mul, map_mul, show forget k p (chord k p 0 1 (by decide) a) =
      HorizontalAlgebra.chord k 0 1 (by decide) from lift_chord _ _ _ _ _ _ _ _ _ _ _ _,
    show forget k p (chord k p 1 2 (by decide) b) =
      HorizontalAlgebra.chord k 1 2 (by decide) from lift_chord _ _ _ _ _ _ _ _ _ _ _ _] at h0
  let E : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 1 1
  let F : Matrix (Fin 2) (Fin 2) k := Matrix.single 1 0 1
  have hE : Commute E (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right E
  have hF : Commute F (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right F
  have h1 := congrArg (HorizontalAlgebra.liftFamily (k := k) (threeStrandFamily E F (-E - F))
    (threeStrandFamily_comm _ _ _) (threeStrandFamily_mul_add hE hF)
    (fun i j l m hij hlm h1 h2 h3 h4 =>
      (not_four_distinct_fin_three i j l m hij hlm h1 h2 h3 h4).elim)) h0
  rw [map_mul, map_mul, HorizontalAlgebra.liftFamily_chord,
    HorizontalAlgebra.liftFamily_chord] at h1
  exact single_mul_single_ne k h1

end Disc

section Labels

variable (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] {n : ℕ} (p : Fin n → X)

/-- A family `g` of loops moves a class `a` of paths from `p i` to `p j` to the class of `g i`,
then `a`, then `g j` backwards. -/
private noncomputable def act (g : ∀ i, Path.Homotopic.Quotient (p i) (p i))
    (x : Σ i j : Fin n, Path.Homotopic.Quotient (p i) (p j)) :
    Σ i j : Fin n, Path.Homotopic.Quotient (p i) (p j) :=
  ⟨x.1, x.2.1, ((g x.1).trans x.2.2).trans (g x.2.1).symm⟩

private theorem act_refl : act p (fun i => Path.Homotopic.Quotient.refl (p i)) = id := by
  funext ⟨i, j, a⟩
  simp [act, pathClass_symm_refl]

private theorem act_trans (g h : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    act p (fun i => (g i).trans (h i)) = act p g ∘ act p h := by
  funext ⟨i, j, a⟩
  simp [act, pathClass_symm_trans]

private theorem act_injective (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    Function.Injective (act p g) := by
  refine Function.LeftInverse.injective (g := act p fun i => (g i).symm) fun x => ?_
  have h := congrFun (act_trans p (fun i => (g i).symm) g) x
  rw [Function.comp_apply] at h
  rw [← h]
  simp only [Path.Homotopic.Quotient.symm_trans]
  rw [act_refl]
  rfl

private theorem commute_labelProj {L : Type*} (x y : L) :
    Commute (labelProj k x) (labelProj k y) :=
  labelProj_mul_labelProj_comm k x y

/-- The representation on the free module on the labels: a family of loops moves the labels and
a chord symbol is the projection on the lines of its label and of the reversed label. -/
private noncomputable def labelRep : SurfaceHorizontalAlgebra k p →ₐ[k]
    Module.End k ((Σ i j : Fin n, Path.Homotopic.Quotient (p i) (p j)) →₀ k) :=
  lift (fun g => labelMove k (act p g))
    (fun i j _ a => labelProj k ⟨i, j, a⟩ + labelProj k ⟨j, i, a.symm⟩)
    (by rw [act_refl, labelMove_id])
    (fun g h => by rw [act_trans, labelMove_comp])
    (fun i j hij a => by rw [pathClass_symm_symm, add_comm])
    (fun g i j hij a => by
      have h1 : labelMove k (act p g) * labelMove k (act p fun i => (g i).symm) = 1 := by
        rw [← labelMove_comp, ← act_trans]
        simp only [Path.Homotopic.Quotient.trans_symm]
        rw [act_refl, labelMove_id]
      rw [mul_add, add_mul, labelMove_mul_labelProj k (act_injective p g),
        labelMove_mul_labelProj k (act_injective p g), mul_assoc, mul_assoc, h1, mul_one, mul_one]
      congr 2
      simp [act, pathClass_symm_trans, pathClass_symm_symm])
    (fun i j l m hij hlm a b _ _ _ _ =>
      (((commute_labelProj k _ _).add_right (commute_labelProj k _ _)).add_left
        ((commute_labelProj k _ _).add_right (commute_labelProj k _ _))).eq)
    (fun i j l hij hil hjl a b =>
      ((((commute_labelProj k _ _).add_right (commute_labelProj k _ _)).add_right
        ((commute_labelProj k _ _).add_right (commute_labelProj k _ _))).add_left
        (((commute_labelProj k _ _).add_right (commute_labelProj k _ _)).add_right
        ((commute_labelProj k _ _).add_right (commute_labelProj k _ _)))).eq)

/-- Value. A chord symbol remembers its label: on the same two strings, chord symbols of
different homotopy classes of paths are different. -/
theorem chord_injective [Nontrivial k] (i j : Fin n) (hij : i ≠ j) :
    Function.Injective (chord k p i j hij) := by
  classical
  intro a b h
  have h1 := congrArg (labelRep k p) h
  rw [show labelRep k p (chord k p i j hij a) = labelProj k ⟨i, j, a⟩ + labelProj k ⟨j, i, a.symm⟩
      from lift_chord _ _ _ _ _ _ _ _ i j hij a,
    show labelRep k p (chord k p i j hij b) = labelProj k ⟨i, j, b⟩ + labelProj k ⟨j, i, b.symm⟩
      from lift_chord _ _ _ _ _ _ _ _ i j hij b] at h1
  have h2 := congrArg (fun φ : Module.End k ((Σ i j : Fin n,
    Path.Homotopic.Quotient (p i) (p j)) →₀ k) => φ (Finsupp.single ⟨i, j, a⟩ 1) ⟨i, j, a⟩) h1
  have hne : ∀ c : Path.Homotopic.Quotient (p j) (p i),
      (⟨i, j, a⟩ : Σ i j : Fin n, Path.Homotopic.Quotient (p i) (p j)) ≠ ⟨j, i, c⟩ :=
    fun c hc => hij (congrArg Sigma.fst hc)
  simp only [LinearMap.add_apply, labelProj_single, if_true, if_neg (hne _),
    Finsupp.single_eq_same, add_zero] at h2
  by_contra hab
  have hab' : (⟨i, j, a⟩ : Σ i j : Fin n, Path.Homotopic.Quotient (p i) (p j)) ≠ ⟨i, j, b⟩ := by
    intro hc
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hc
    exact hab hc
  rw [if_neg hab', Finsupp.zero_apply] at h2
  exact one_ne_zero h2

end Labels

section PuncturedPlane

open PuncturedPlanePath

variable (k : Type*) [CommRing k] {n : ℕ}

/-- Value. The plane without the origin, a surface whose fundamental group is not trivial. A
homotopy class of paths is determined there by its displacement, the end minus the start of a
lift through the exponential. A family `g` of loops passes through the chord symbol `t_ij^a` to
the left and leaves the chord symbol `t_ij^b` exactly when the displacement of `b` is that of
`a` plus the displacement of `g i` minus that of `g j`: a turn of the string `i` around the
puncture winds the chord once more around it, and a turn of the string `j` unwinds it. -/
theorem loop_mul_chord_eq_iff_disp [Nontrivial k] (p : Fin n → {z : ℂ // z ≠ 0})
    (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) (i j : Fin n) (hij : i ≠ j)
    (a b : Path.Homotopic.Quotient (p i) (p j)) :
    loop k p g * chord k p i j hij a = chord k p i j hij b * loop k p g ↔
      disp b = disp a + disp (g i) - disp (g j) := by
  have h0 : disp (((g i).trans a).trans (g j).symm) = disp a + disp (g i) - disp (g j) := by
    rw [disp_trans, disp_trans, disp_symm]
    ring
  constructor
  · intro h
    rw [loop_mul_chord] at h
    have h1 := congrArg (· * loop k p fun i => (g i).symm) h
    simp only [mul_assoc, loop_mul_loop_symm, mul_one] at h1
    rw [← chord_injective k p i j hij h1, h0]
  · intro h
    rw [loop_mul_chord, eq_of_disp_eq (h.trans h0.symm)]

/-- Value. In the punctured plane with the base points `exp (u 0)` and `exp (u 1)`, let the
string `0` run once around the puncture while the string `1` stays. This diagram does not
commute with the chord along the image of the segment from `u 0` to `u 1`: passing through it
adds one turn around the puncture to the chord. -/
theorem turn_mul_chord_arc [Nontrivial k] (u : Fin 2 → ℂ) :
    loop k (fun i => expMap (u i)) (Function.update
        (fun i => Path.Homotopic.Quotient.refl (expMap (u i))) 0 (turn (u 0))) *
        chord k (fun i => expMap (u i)) 0 1 (by decide) (arc (u 0) (u 1)) =
      chord k (fun i => expMap (u i)) 0 1 (by decide) ((turn (u 0)).trans (arc (u 0) (u 1))) *
        loop k (fun i => expMap (u i)) (Function.update
          (fun i => Path.Homotopic.Quotient.refl (expMap (u i))) 0 (turn (u 0))) ∧
    loop k (fun i => expMap (u i)) (Function.update
        (fun i => Path.Homotopic.Quotient.refl (expMap (u i))) 0 (turn (u 0))) *
        chord k (fun i => expMap (u i)) 0 1 (by decide) (arc (u 0) (u 1)) ≠
      chord k (fun i => expMap (u i)) 0 1 (by decide) (arc (u 0) (u 1)) *
        loop k (fun i => expMap (u i)) (Function.update
          (fun i => Path.Homotopic.Quotient.refl (expMap (u i))) 0 (turn (u 0))) := by
  have h0 : disp (Function.update (fun i => Path.Homotopic.Quotient.refl (expMap (u i))) 0
      (turn (u 0)) 0) = 2 * Real.pi * Complex.I := by
    rw [Function.update_self, disp_turn]
  have h1 : disp (Function.update (fun i => Path.Homotopic.Quotient.refl (expMap (u i))) 0
      (turn (u 0)) 1) = 0 := by
    rw [Function.update_of_ne (by decide), disp_refl]
  constructor
  · rw [loop_mul_chord_eq_iff_disp, h0, h1, disp_trans, disp_turn]
    ring
  · rw [Ne, loop_mul_chord_eq_iff_disp, h0, h1]
    intro h
    have h2 : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination -h
    exact Complex.two_pi_I_ne_zero h2

end PuncturedPlane

section BasePoints

variable (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] {n : ℕ} (p : Fin n → X)

/-- Moving the base points along classes of paths `c i` from `p i` to `q i`. -/
private noncomputable def move {q : Fin n → X} (c : ∀ i, Path.Homotopic.Quotient (p i) (q i)) :
    SurfaceHorizontalAlgebra k p →ₐ[k] SurfaceHorizontalAlgebra k q :=
  lift (fun g => loop k q fun i => ((c i).symm.trans (g i)).trans (c i))
    (fun i j hij a => chord k q i j hij (((c i).symm.trans a).trans (c j)))
    (by simp [loop_refl])
    (fun g h => by
      rw [loop_mul_loop]
      congr 1
      funext i
      simp [pathClass_trans_symm_trans])
    (fun i j hij a => by
      rw [chord_symm]
      congr 1
      simp [pathClass_symm_trans, pathClass_symm_symm])
    (fun g i j hij a => by
      have h := loop_mul_chord_mul_loop k (fun i => ((c i).symm.trans (g i)).trans (c i)) i j hij
        (((c i).symm.trans a).trans (c j))
      have h1 : (fun i => (((c i).symm.trans (g i)).trans (c i)).symm) =
          fun i => ((c i).symm.trans (g i).symm).trans (c i) := by
        funext i
        simp [pathClass_symm_trans, pathClass_symm_symm]
      rw [h1] at h
      rw [h]
      congr 1
      simp [pathClass_symm_trans, pathClass_symm_symm, pathClass_trans_symm_trans])
    (fun i j l m hij hlm a b h1 h2 h3 h4 =>
      chord_mul_chord_of_disjoint k i j l m hij hlm _ _ h1 h2 h3 h4)
    (fun i j l hij hil hjl a b => by
      have h := chord_mul_add k i j l hij hil hjl (((c i).symm.trans a).trans (c j))
        (((c j).symm.trans b).trans (c l))
      have h1 : (((c i).symm.trans a).trans (c j)).trans (((c j).symm.trans b).trans (c l)) =
          ((c i).symm.trans (a.trans b)).trans (c l) := by
        simp [pathClass_trans_symm_trans]
      rw [h1] at h
      exact h)

private theorem move_comp_move {q : Fin n → X} (c : ∀ i, Path.Homotopic.Quotient (p i) (q i)) :
    (move k q fun i => (c i).symm).comp (move k p c) = AlgHom.id k _ := by
  refine algHom_ext (fun g => ?_) fun i j hij a => ?_
  · rw [AlgHom.comp_apply, AlgHom.id_apply,
      show move k p c (loop k p g) = loop k q fun i => ((c i).symm.trans (g i)).trans (c i) from
        lift_loop _ _ _ _ _ _ _ _ g]
    refine (lift_loop _ _ _ _ _ _ _ _ _).trans (congrArg (loop k p) (funext fun i => ?_))
    simp [pathClass_symm_symm, pathClass_trans_symm_trans]
  · rw [AlgHom.comp_apply, AlgHom.id_apply,
      show move k p c (chord k p i j hij a) =
        chord k q i j hij (((c i).symm.trans a).trans (c j)) from
        lift_chord _ _ _ _ _ _ _ _ i j hij a]
    refine (lift_chord _ _ _ _ _ _ _ _ i j hij _).trans (congrArg (chord k p i j hij) ?_)
    simp [pathClass_symm_symm, pathClass_trans_symm_trans]

/-- Property. The base points can be moved: classes of paths `c i` from `p i` to `q i` give an
isomorphism between the algebras for the base points `p` and `q`, which conjugates the loops and
the labels of the chords by the paths. -/
theorem exists_algEquiv_of_paths {q : Fin n → X}
    (c : ∀ i, Path.Homotopic.Quotient (p i) (q i)) :
    ∃ e : SurfaceHorizontalAlgebra k p ≃ₐ[k] SurfaceHorizontalAlgebra k q,
      (∀ g, e (loop k p g) = loop k q fun i => ((c i).symm.trans (g i)).trans (c i)) ∧
        ∀ i j hij a, e (chord k p i j hij a) =
          chord k q i j hij (((c i).symm.trans a).trans (c j)) := by
  have h := move_comp_move k q fun i => (c i).symm
  simp only [pathClass_symm_symm] at h
  exact ⟨AlgEquiv.ofAlgHom (move k p c) (move k q fun i => (c i).symm) h (move_comp_move k p c),
    fun g => lift_loop _ _ _ _ _ _ _ _ g, fun i j hij a => lift_chord _ _ _ _ _ _ _ _ i j hij a⟩

/-- Property. On a path connected space, so on a connected surface, the algebra does not depend
on the base points, up to isomorphism. -/
theorem nonempty_algEquiv_of_pathConnectedSpace [PathConnectedSpace X] (q : Fin n → X) :
    Nonempty (SurfaceHorizontalAlgebra k p ≃ₐ[k] SurfaceHorizontalAlgebra k q) := by
  obtain ⟨e, -⟩ := exists_algEquiv_of_paths k p fun i =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (p i) (q i))
  exact ⟨e⟩

end BasePoints

end ChordDiagram.SurfaceHorizontalAlgebra.Sanity

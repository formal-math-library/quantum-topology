import Canon.Jacobi.Union
import Canon.RingTheory.GradedCompletion
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.GradedMonoid
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The algebra of trivalent graphs, its truncations and its completion

On the space `A(∅; R)` of uni-trivalent graphs without legs the disjoint union is a commutative
product, whose unit is the empty graph. The degree of a graph without legs is half the number of
its trivalent vertices, which is even. It is additive, so it grades this algebra, and the graphs
of degree greater than `n` span an ideal. The quotients by these ideals are the truncated
algebras, and the formal series of graphs, one term in each degree, make the completed algebra.

## Main definitions

* `Jacobi.Space.trivalentPart R L d`: the span of the graphs with legs `L` and `d` trivalent
  vertices, and `Jacobi.Space.vertexProj R L d`: the projection onto it.
* `Jacobi.Space.degreePart R d`: the part `A(∅; R)^(d)` of degree `d` of `A(∅; R)`, spanned by
  the trivalent graphs of degree `d`, that is, with `2 * d` vertices.
* `Jacobi.Space.degreeGT R n`: the ideal `D_{>n}` of the graphs of degree greater than `n`, that
  is, with more than `2 * n` trivalent vertices.
* `Jacobi.Space.Truncated R n`: the quotient `A(∅; R)/D_{>n}` of the algebra by this ideal.
* `Jacobi.Space.Completed R`: the algebra `Â(∅; R)` of formal series of trivalent graphs.

The ring structure on `Jacobi.Space R Empty` whose product is the disjoint union is the instance
`Jacobi.Space.instCommRingEmpty`; it is an `R`-algebra.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W : Type*}

/-- The disjoint union of two graphs without legs, as a graph without legs. -/
def closedSum (D : Diagram V Empty) (E : Diagram W Empty) : Diagram (V ⊕ W) Empty :=
  (D.sum E).relabelLegs (Equiv.sumEmpty Empty Empty)

/-- A half-edge of a graph without legs, as a half-edge of its union with a second graph. -/
def closedInl (V W : Type*) : HalfEdge V Empty → HalfEdge (V ⊕ W) Empty :=
  Sum.map (Prod.map Sum.inl id) id

/-- A half-edge of a graph without legs, as a half-edge of its union with a first graph. -/
def closedInr (V W : Type*) : HalfEdge W Empty → HalfEdge (V ⊕ W) Empty :=
  Sum.map (Prod.map Sum.inr id) id

theorem closedSum_pair_inl (D : Diagram V Empty) (E : Diagram W Empty) (v : V) (i : Fin 3) :
    (D.closedSum E).pair (Sum.inl (Sum.inl v, i)) = closedInl V W (D.pair (Sum.inl (v, i))) := by
  have h : (D.closedSum E).pair (Sum.inl (Sum.inl v, i)) =
      legEquiv (V ⊕ W) (Equiv.sumEmpty Empty Empty) ((D.sum E).pair (Sum.inl (Sum.inl v, i))) :=
    rfl
  rw [h, show (D.sum E).pair (Sum.inl (Sum.inl v, i)) = _ from sum_pair_inl D E (Sum.inl (v, i))]
  rcases D.pair (Sum.inl (v, i)) with ⟨v', i'⟩ | l
  · rfl
  · exact l.elim

theorem closedSum_pair_inr (D : Diagram V Empty) (E : Diagram W Empty) (w : W) (i : Fin 3) :
    (D.closedSum E).pair (Sum.inl (Sum.inr w, i)) = closedInr V W (E.pair (Sum.inl (w, i))) := by
  have h : (D.closedSum E).pair (Sum.inl (Sum.inr w, i)) =
      legEquiv (V ⊕ W) (Equiv.sumEmpty Empty Empty) ((D.sum E).pair (Sum.inl (Sum.inr w, i))) :=
    rfl
  rw [h, show (D.sum E).pair (Sum.inl (Sum.inr w, i)) = _ from sum_pair_inr D E (Sum.inl (w, i))]
  rcases E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
  · rfl
  · exact l.elim

theorem closedSum_comm (D : Diagram V Empty) (E : Diagram W Empty) :
    (D.closedSum E).relabel (Equiv.sumComm V W) = E.closedSum D := by
  ext x
  rcases x with ⟨w | v, i⟩ | l
  · rw [closedSum_pair_inl]
    have h := relabel_pair_inl (Equiv.sumComm V W) (D.closedSum E) (Sum.inr w) i
    rw [closedSum_pair_inr] at h
    rw [show (Sum.inl w : W ⊕ V) = Equiv.sumComm V W (Sum.inr w) from rfl, h]
    rcases E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · rfl
    · exact l.elim
  · rw [closedSum_pair_inr]
    have h := relabel_pair_inl (Equiv.sumComm V W) (D.closedSum E) (Sum.inl v) i
    rw [closedSum_pair_inl] at h
    rw [show (Sum.inr v : W ⊕ V) = Equiv.sumComm V W (Sum.inl v) from rfl, h]
    rcases D.pair (Sum.inl (v, i)) with ⟨v', i'⟩ | l
    · rfl
    · exact l.elim
  · exact l.elim

theorem closedSum_assoc {U : Type*} (D : Diagram V Empty) (E : Diagram W Empty)
    (F : Diagram U Empty) :
    ((D.closedSum E).closedSum F).relabel (Equiv.sumAssoc V W U) =
      D.closedSum (E.closedSum F) := by
  ext x
  rcases x with ⟨v | w | u, i⟩ | l
  · rw [closedSum_pair_inl]
    have h := relabel_pair_inl (Equiv.sumAssoc V W U) ((D.closedSum E).closedSum F)
      (Sum.inl (Sum.inl v)) i
    rw [closedSum_pair_inl, closedSum_pair_inl] at h
    rw [show (Sum.inl v : V ⊕ W ⊕ U) = Equiv.sumAssoc V W U (Sum.inl (Sum.inl v)) from rfl, h]
    rcases D.pair (Sum.inl (v, i)) with ⟨v', i'⟩ | l
    · rfl
    · exact l.elim
  · rw [closedSum_pair_inr, closedSum_pair_inl]
    have h := relabel_pair_inl (Equiv.sumAssoc V W U) ((D.closedSum E).closedSum F)
      (Sum.inl (Sum.inr w)) i
    rw [closedSum_pair_inl, closedSum_pair_inr] at h
    rw [show (Sum.inr (Sum.inl w) : V ⊕ W ⊕ U) = Equiv.sumAssoc V W U (Sum.inl (Sum.inr w))
      from rfl, h]
    rcases E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · rfl
    · exact l.elim
  · rw [closedSum_pair_inr, closedSum_pair_inr]
    have h := relabel_pair_inl (Equiv.sumAssoc V W U) ((D.closedSum E).closedSum F)
      (Sum.inr u) i
    rw [closedSum_pair_inr] at h
    rw [show (Sum.inr (Sum.inr u) : V ⊕ W ⊕ U) = Equiv.sumAssoc V W U (Sum.inr u) from rfl, h]
    rcases F.pair (Sum.inl (u, i)) with ⟨u', i'⟩ | l
    · rfl
    · exact l.elim
  · exact l.elim

theorem nil_closedSum [IsEmpty V] (E : Diagram W Empty) :
    ((nil V Empty).closedSum E).relabel (Equiv.emptySum V W) = E := by
  ext x
  rcases x with ⟨w, i⟩ | l
  · have h := relabel_pair_inl (Equiv.emptySum V W) ((nil V Empty).closedSum E) (Sum.inr w) i
    rw [closedSum_pair_inr] at h
    refine h.trans ?_
    rcases E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · rfl
    · exact l.elim
  · exact l.elim

end Diagram

variable (R : Type*) [CommRing R] {L : Type*} [DecidableEq L]

namespace Space

/-- The disjoint union of graphs without legs, as a bilinear map on `A(∅; R)`. -/
def mulHom : Space R Empty →ₗ[R] Space R Empty →ₗ[R] Space R Empty :=
  (union R).compr₂ (Space.relabelLegs R (Equiv.sumEmpty Empty Empty))

theorem mulHom_cls_cls {V W : Type*} [Fintype V] [Fintype W] (D : Diagram V Empty)
    (E : Diagram W Empty) : mulHom R (D.cls R) (E.cls R) = (D.closedSum E).cls R := by
  rw [mulHom, LinearMap.compr₂_apply, union_cls_cls, relabelLegs_cls]
  rfl

theorem mulHom_comm (x y : Space R Empty) : mulHom R x y = mulHom R y x := by
  have h : mulHom R = (mulHom R).flip := by
    refine Space.hom_ext fun n D => Space.hom_ext fun m E => ?_
    rw [LinearMap.flip_apply, ← Diagram.cls_fin, ← Diagram.cls_fin (R := R) m E, mulHom_cls_cls,
      mulHom_cls_cls, ← Diagram.closedSum_comm, Diagram.cls_relabel]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

theorem mulHom_assoc (x y z : Space R Empty) :
    mulHom R (mulHom R x y) z = mulHom R x (mulHom R y z) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | hsmul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]
    | hof m E =>
      induction z using Space.induction_on with
      | h0 => simp
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hsmul r z hz => simp only [map_smul, hz]
      | hof l F =>
        rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := R) m E, ← Diagram.cls_fin (R := R) l F,
          mulHom_cls_cls, mulHom_cls_cls, mulHom_cls_cls, mulHom_cls_cls,
          ← Diagram.closedSum_assoc, Diagram.cls_relabel]

theorem mulHom_nil (x : Space R Empty) :
    mulHom R ((Diagram.nil (Fin 0) Empty).cls R) x = x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, hx, hx']
  | hsmul r x hx => simp only [map_smul, hx]
  | hof n D =>
    rw [← Diagram.cls_fin, mulHom_cls_cls]
    conv_rhs => rw [← Diagram.nil_closedSum (V := Fin 0) D]
    rw [Diagram.cls_relabel]

/-- The ring structure on the space `A(∅; R)` of trivalent graphs in which the disjoint union of
two graphs is their product: the product is bilinear, the product of the classes of two graphs is
the class of their disjoint union (`Jacobi.Space.cls_mul_cls`), and the unit is the class of the
empty graph. The product is commutative and associative, because the disjoint union is so up to a
renaming of the vertices. -/
instance instCommRingEmpty : CommRing (Space R Empty) :=
  { (inferInstance : AddCommGroup (Space R Empty)) with
    mul := fun x y => mulHom R x y
    one := (Diagram.nil (Fin 0) Empty).cls R
    left_distrib := fun x y z => map_add (mulHom R x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (mulHom R) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (mulHom R) x
    mul_zero := fun x => map_zero (mulHom R x)
    mul_assoc := mulHom_assoc R
    one_mul := mulHom_nil R
    mul_one := fun x => (mulHom_comm R x _).trans (mulHom_nil R x)
    mul_comm := mulHom_comm R }

theorem mul_def (x y : Space R Empty) : x * y = mulHom R x y := rfl

theorem one_def : (1 : Space R Empty) = (Diagram.nil (Fin 0) Empty).cls R := rfl

instance : Algebra R (Space R Empty) :=
  Algebra.ofModule (fun r x y => by rw [mul_def, mul_def, map_smul, LinearMap.smul_apply])
    (fun r x y => by rw [mul_def, mul_def, map_smul])

/-- The product of the classes of two graphs without legs is the class of their disjoint
union. -/
theorem cls_mul_cls {V W : Type*} [Fintype V] [Fintype W] (D : Diagram V Empty)
    (E : Diagram W Empty) : D.cls R * E.cls R = (D.closedSum E).cls R :=
  mulHom_cls_cls R D E

variable (L)

/-- The span of the graphs with exactly `d` trivalent vertices in the space of diagrams with
legs `L`. The legs are not counted. -/
def trivalentPart (d : ℕ) : Submodule R (Space R L) :=
  Submodule.span R (Set.range (Space.of R (L := L) d))

/-- The projection of the space of diagrams onto its part with `d` trivalent vertices: a graph
with `d` trivalent vertices is kept, every other graph goes to zero. -/
def vertexProj (d : ℕ) : Space R L →ₗ[R] Space R L :=
  Space.lift (fun n D => if n = d then Space.of R n D else 0)
    (fun n D f => by split_ifs <;> simp [Space.of_relabel])
    (fun n D v i j hij => by
      split_ifs
      · exact Space.of_swap_slots _ _ _ hij
      · rw [neg_zero])
    (fun n D v w hvw h => by
      split_ifs
      · exact Space.of_ihx _ _ hvw h
      · rw [add_zero])

variable {L}

theorem vertexProj_of (d n : ℕ) (D : Diagram (Fin n) L) :
    vertexProj R L d (Space.of R n D) = if n = d then Space.of R n D else 0 :=
  Space.lift_of _ _ _ _ n D

theorem of_mem_trivalentPart (n : ℕ) (D : Diagram (Fin n) L) :
    Space.of R n D ∈ trivalentPart R L n :=
  Submodule.subset_span ⟨D, rfl⟩

theorem cls_mem_trivalentPart {V : Type*} [Fintype V] (D : Diagram V L) :
    D.cls R ∈ trivalentPart R L (Fintype.card V) :=
  of_mem_trivalentPart R _ _

/-- The number of trivalent vertices is additive under the disjoint union: the product of a
combination of graphs with `i` vertices and a combination of graphs with `j` vertices is a
combination of graphs with `i + j` vertices. -/
theorem mul_mem_trivalentPart {i j : ℕ} {x y : Space R Empty} (hx : x ∈ trivalentPart R Empty i)
    (hy : y ∈ trivalentPart R Empty j) : x * y ∈ trivalentPart R Empty (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, rfl⟩ := hy
      rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := R) j E, cls_mul_cls]
      have h := cls_mem_trivalentPart R (D.closedSum E)
      rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The unit, the empty graph, is a graph without trivalent vertices. -/
theorem one_mem_trivalentPart : (1 : Space R Empty) ∈ trivalentPart R Empty 0 := by
  rw [one_def, Diagram.cls_fin]
  exact of_mem_trivalentPart R 0 _

/-- The part `A(∅; R)^(d)` of degree `d` of the space `A(∅; R)` of trivalent graphs: the
submodule spanned by the graphs of degree `d`. The degree of a graph without legs is half the
number of its trivalent vertices, so these are the graphs with `2 * d` vertices. The parts are a
grading of the algebra `A(∅; R)`: the degree is additive under the disjoint union, the empty
graph has degree zero, and every element is in one way a finite sum of elements of the parts,
because a trivalent graph has an even number of vertices.

See more: le-murakami-ohtsuki p.4
See more: ohtsuki-problems-invariants p.26
Convention: this is the case `X = ∅` of the sources' `A(X)^(d)`, with no univalent vertices; for every `X` it is `Jacobi.SupportSpace.degreePart`, and the two agree at `X = ∅`. The index `d` is the degree, half the number of trivalent vertices, and not that number; the coefficients are any commutative ring `R`. -/
def degreePart (d : ℕ) : Submodule R (Space R Empty) := trivalentPart R Empty (2 * d)

/-- The degree is additive under the disjoint union: the product of an element of degree `i` and
an element of degree `j` has degree `i + j`. -/
theorem mul_mem_degreePart {i j : ℕ} {x y : Space R Empty} (hx : x ∈ degreePart R i)
    (hy : y ∈ degreePart R j) : x * y ∈ degreePart R (i + j) := by
  have h := mul_mem_trivalentPart R hx hy
  rwa [← Nat.mul_add] at h

/-- The unit lies in the part of degree zero. -/
theorem one_mem_degreePart : (1 : Space R Empty) ∈ degreePart R 0 :=
  one_mem_trivalentPart R

instance degreePart.gradedMonoid : SetLike.GradedMonoid (degreePart R) where
  one_mem := one_mem_degreePart R
  mul_mem _ _ _ _ hx hy := mul_mem_degreePart R hx hy

/-- The ideal of the algebra `A(∅; R)` generated by the graphs with more than `d` trivalent
vertices. It is their linear span. -/
def vertexGT (d : ℕ) : Ideal (Space R Empty) :=
  Ideal.span {x | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, x = Space.of R n D}

/-- The ideal `D_{>n}` of the algebra `A(∅; R)` generated by the graphs of degree greater than
`n`. The degree of a graph without legs is half the number of its trivalent vertices, so these are
the graphs with more than `2 * n` trivalent vertices. -/
def degreeGT (n : ℕ) : Ideal (Space R Empty) := vertexGT R (2 * n)

/-- The algebra `A(∅; R)/D_{>n}` of trivalent graphs under disjoint union, modulo the graphs of
degree greater than `n`. The degree of a graph without legs is half the number of its trivalent
vertices, so the graphs set to zero are those with more than `2 * n` trivalent vertices; they span
an ideal, since the numbers of vertices add up under disjoint union. The product of the classes of
two graphs is the class of their disjoint union, and the class of the empty graph is the unit.

See more: le-murakami-ohtsuki p.27
See more: le-murakami-ohtsuki p.25
See more: le-murakami-ohtsuki p.31
See more: le-murakami-ohtsuki p.27
See more: le-murakami-ohtsuki p.4
Convention: the index `n` bounds the degree, half the number of trivalent vertices, as in the source; the coefficients are any commutative ring, where the source takes the complex numbers. -/
def Truncated (n : ℕ) : Type _ := Space R Empty ⧸ degreeGT R n
deriving CommRing, Algebra R

/-- The class in the truncated algebra `A(∅; R)/D_{>n}` of a combination of graphs. -/
def Truncated.mk (n : ℕ) : Space R Empty →ₐ[R] Truncated R n :=
  Ideal.Quotient.mkₐ R (degreeGT R n)

/-- The algebra `Â(∅; R)` of formal series of trivalent graphs: the completion, for the grading by
the degree, of the algebra `A(∅; R)` of graphs without legs under disjoint union. An element is a
formal sum `x₀ + x₁ + x₂ + ⋯` in which `x_d` is a combination of graphs of degree `d`, that is,
with `2 * d` trivalent vertices, taken modulo the relations AS and IHX. Sums are formed term by
term and products by collecting the terms of equal degree, so that the product of two graphs is
their disjoint union, extended to the formal sums, and the unit is the empty graph. The algebra
is commutative.

See more: habiro-le-unified-simple-lie p.9
See more: le-murakami-ohtsuki p.3
See more: le-murakami-ohtsuki p.30
See more: ohtsuki-problems-invariants p.155
Convention: coefficients in any commutative ring, where the sources take the rational or the complex numbers; the index of a term is its degree, half its number of trivalent vertices, as in the sources. -/
abbrev Completed : Subalgebra R (PowerSeries (Space R Empty)) := GradedCompletion (degreePart R)

end Space

end Jacobi

end

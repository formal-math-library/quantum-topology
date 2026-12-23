import Canon.Jacobi.Diagram
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Spaces of Jacobi diagrams modulo AS and IHX
-/

noncomputable section

namespace Jacobi

open Finsupp

variable (R : Type*) [CommRing R] (L : Type*) [DecidableEq L]

/-- The generators of the space of diagrams: one for each graph on the standard vertex sets. -/
abbrev Gen (L : Type*) : Type _ := Σ n : ℕ, Diagram (Fin n) L

/-- The relations imposed on formal combinations of diagrams: renaming the vertices changes
nothing; exchanging two half-edges at one vertex changes the sign (AS); and IHX, for an edge that
joins slot `0` of `v` to slot `0` of a different vertex `w`:
`D = (D with (v,2), (w,1) exchanged) + (D with (v,2), (w,2) exchanged)`. -/
def relators : Set (Gen L →₀ R) :=
  {x | ∃ (n : ℕ) (D : Diagram (Fin n) L) (f : Equiv.Perm (Fin n)),
      x = single ⟨n, D.relabel f⟩ 1 - single ⟨n, D⟩ 1} ∪
  {x | ∃ (n : ℕ) (D : Diagram (Fin n) L) (v : Fin n) (i j : Fin 3), i ≠ j ∧
      x = single ⟨n, D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))⟩ 1 + single ⟨n, D⟩ 1} ∪
  {x | ∃ (n : ℕ) (D : Diagram (Fin n) L) (v w : Fin n), v ≠ w ∧
      D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) ∧
      x = single ⟨n, D⟩ 1 - single ⟨n, D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))⟩ 1
        - single ⟨n, D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))⟩ 1}

/-- The space of Jacobi diagrams on a finite set of points over `R`: formal `R`-linear
combinations of vertex-oriented uni-trivalent graphs whose univalent vertices are the given
`points`, one at each point, modulo renaming of the trivalent vertices, the antisymmetry relation
AS and the relation IHX. For `m` points, `points = Fin m`, this is the space `A(m)` of graphs
whose univalent vertices are `m` fixed points, and for no point, `points = Empty`, the space
`A(∅; R)` of vertex-oriented trivalent graphs modulo AS and IHX. Graphs need not be connected, and
components without univalent vertices are allowed. They are taken on the vertex sets `Fin n`; a
rotation of the three half-edges of a vertex is a composite of two exchanges, so that isomorphic
vertex-oriented graphs have the same class. On an infinite set of points there is no graph, and
the space is zero.

See more: le-murakami-ohtsuki p.12
Convention: one univalent vertex at each given point, on no 1-manifold, so no STU: A(m) for m points, A(∅; R) for none, zero for infinitely many. IHX at an edge from slot 0 of v to slot 0 of w: the graph is the sum of the two where slot 2 of v exchanged partners with slot 1, resp. 2, of w; with AS, I = H − X. -/
def Space (points : Type*) [DecidableEq points] : Type _ :=
  (Gen points →₀ R) ⧸ Submodule.span R (relators R points)
deriving AddCommGroup, Module R

namespace Space

variable {L}

/-- The quotient map from formal combinations of diagrams. -/
def mk : (Gen L →₀ R) →ₗ[R] Space R L := Submodule.mkQ _

theorem mk_surjective : Function.Surjective (mk R (L := L)) := Submodule.mkQ_surjective _

theorem mk_eq_zero_of_mem {x : Gen L →₀ R} (hx : x ∈ relators R L) : mk R x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)

/-- The class of a diagram on a standard vertex set. -/
def of (n : ℕ) (D : Diagram (Fin n) L) : Space R L := mk R (single ⟨n, D⟩ 1)

variable {R}

theorem of_relabel (n : ℕ) (D : Diagram (Fin n) L) (f : Equiv.Perm (Fin n)) :
    of R n (D.relabel f) = of R n D := by
  rw [of, of, ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero_of_mem R (show _ ∈ relators R L from Or.inl (Or.inl ⟨n, D, f, rfl⟩))

theorem of_swap_slots (n : ℕ) (D : Diagram (Fin n) L) (v : Fin n) {i j : Fin 3} (hij : i ≠ j) :
    of R n (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - of R n D := by
  rw [of, of, eq_neg_iff_add_eq_zero, ← map_add]
  exact mk_eq_zero_of_mem R
    (show _ ∈ relators R L from Or.inl (Or.inr ⟨n, D, v, i, j, hij, rfl⟩))

theorem of_ihx (n : ℕ) (D : Diagram (Fin n) L) {v w : Fin n} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of R n D = of R n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
      + of R n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  rw [of, of, of, ← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub]
  exact mk_eq_zero_of_mem R (show _ ∈ relators R L from Or.inr ⟨n, D, v, w, hvw, h, rfl⟩)

section lift

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A linear map out of the space of diagrams is given by a function on diagrams that respects
renaming, AS and IHX. -/
def lift (f : ∀ n, Diagram (Fin n) L → M)
    (hrel : ∀ n D (e : Equiv.Perm (Fin n)), f n (D.relabel e) = f n D)
    (has : ∀ n D (v : Fin n) (i j : Fin 3), i ≠ j →
      f n (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - f n D)
    (hihx : ∀ n D (v w : Fin n), v ≠ w → D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) →
      f n D = f n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
        + f n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))) :
    Space R L →ₗ[R] M :=
  Submodule.liftQ (Submodule.span R (relators R L))
    (Finsupp.lift M R (Gen L) fun x => f x.1 x.2) <| by
    rw [Submodule.span_le]
    rintro x ((⟨n, D, e, rfl⟩ | ⟨n, D, v, i, j, hij, rfl⟩) | ⟨n, D, v, w, hvw, h, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hrel, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, has n D v i j hij, neg_add_cancel]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      rw [hihx n D v w hvw h, add_sub_cancel_left, sub_self]

@[simp]
theorem lift_of (f : ∀ n, Diagram (Fin n) L → M) (hrel) (has) (hihx) (n : ℕ)
    (D : Diagram (Fin n) L) : lift f hrel has hihx (of R n D) = f n D := by
  change (Finsupp.lift M R (Gen L) fun x => f x.1 x.2) (single ⟨n, D⟩ 1) = f n D
  simp

end lift

theorem induction_on {P : Space R L → Prop} (x : Space R L) (h0 : P 0)
    (hof : ∀ n D, P (of R n D)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x)) : P x := by
  obtain ⟨y, rfl⟩ := mk_surjective R x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact h0
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | single a r =>
    have := hsmul r _ (hof a.1 a.2)
    rwa [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at this

/-- Two linear maps out of the space of diagrams that agree on all diagrams are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : Space R L →ₗ[R] M}
    (h : ∀ n D, f (of R n D) = g (of R n D)) : f = g := by
  ext x
  induction x using induction_on with
  | h0 => simp
  | hof n D => exact h n D
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]

end Space

namespace Diagram

variable {L} {V W : Type*} [Fintype V] [Fintype W]

/-- The class in the space of diagrams of a diagram on any finite set of vertices. -/
def cls (D : Diagram V L) : Space R L :=
  Space.of R (Fintype.card V) (D.relabel (Fintype.equivFin V))

variable {R}

theorem cls_eq_of (D : Diagram V L) {n : ℕ} (e : V ≃ Fin n) :
    D.cls R = Space.of R n (D.relabel e) := by
  have hn : Fintype.card V = n := by simpa using Fintype.card_congr e
  subst hn
  rw [cls, ← Space.of_relabel _ _ ((Fintype.equivFin V).symm.trans e), relabel_relabel]
  congr 2
  ext x; simp

@[simp]
theorem cls_fin (n : ℕ) (D : Diagram (Fin n) L) : D.cls R = Space.of R n D := by
  rw [cls_eq_of D (Equiv.refl _), relabel_refl]

/-- Renaming the vertices does not change the class of a diagram. -/
@[simp]
theorem cls_relabel (D : Diagram V L) (f : V ≃ W) : (D.relabel f).cls R = D.cls R := by
  rw [cls_eq_of (D.relabel f) (f.symm.trans (Fintype.equivFin V)), relabel_relabel, cls]
  congr 2
  ext x; simp

variable [DecidableEq V]

/-- AS: exchanging two half-edges at a vertex changes the sign of the class. -/
theorem cls_swap_slots (D : Diagram V L) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).cls R = - D.cls R := by
  rw [cls, cls, relabel_conj_swap, Space.of, Space.of, eq_neg_iff_add_eq_zero, ← map_add]
  exact Space.mk_eq_zero_of_mem R
    (show _ ∈ relators R L from Or.inl (Or.inr ⟨_, _, _, i, j, hij, rfl⟩))

/-- IHX for an edge joining slot `0` of `v` to slot `0` of another vertex `w`. -/
theorem cls_ihx (D : Diagram V L) {v w : V} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    D.cls R = (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).cls R
      + (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).cls R := by
  have h' : (D.relabel (Fintype.equivFin V)).pair (Sum.inl (Fintype.equivFin V v, 0)) =
      Sum.inl (Fintype.equivFin V w, 0) := by
    rw [relabel_pair_inl, h]; rfl
  rw [cls, cls, cls, relabel_conj_swap, relabel_conj_swap, Space.of, Space.of, Space.of,
    ← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub]
  exact Space.mk_eq_zero_of_mem R (show _ ∈ relators R L from
    Or.inr ⟨_, _, _, _, fun e => hvw ((Fintype.equivFin V).injective e), h', rfl⟩)

end Diagram

end Jacobi

end

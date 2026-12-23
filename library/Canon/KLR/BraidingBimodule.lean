/-
The bimodule of diagrams with crossing red strands modulo local relations, and its quotient by
the violated diagrams, after Webster, Knot invariants and higher representation theory, §6.1.
-/
import Canon.KLR.WStendhalSpan
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The bimodules `B̃_w` and `B_w`

`B̃_w` is the quotient of the span `B̃̃_w` of `w`-Stendhal diagrams by the local relations of
`T̃` applied inside diagrams, at any height and hence for the red labels in the order they have
at that height, and by the moves of a strand through the crossing point of two red strands.
`B_w` is its quotient by the span of the violated diagrams.

## Main definitions

* `KLR.LocalWQuotient.bimodule Q lam w ν`: the bimodule `B̃_w` with its two actions.
* `KLR.BraidingBimodule Q lam w ν`: the bimodule `B_w`, its quotient by the sub-bimodule of the
  violated diagrams.
-/

open scoped TensorProduct

universe u v

namespace KLR

namespace WStendhalDiagram

open KLRAlgebra (lo hi)
open StendhalAlgebra (Gen genTop genBottom)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I)

/-- Lists of pieces with a triple to be read at the bottom and one to be read at the top, the
terms in which the relations are written. -/
abbrev Raw (lam : Fin l → I → ℕ) (ν : Multiset I) : Type u :=
  StendhalTriple lam ν × List (Piece lam ν) × StendhalTriple lam ν

variable {lam ν}

open Classical in
/-- A linear combination of lists of pieces as an element of `B̃̃_w`: a list that is no
`w`-Stendhal diagram between the two triples counts as zero. -/
noncomputable def toSpan : (Raw lam ν →₀ k) →ₗ[k] WStendhalModule k lam w ν :=
  Finsupp.linearCombination k fun x =>
    if h : IsStack x.2.1 x.1 x.2.2 ∧ IsReducedFor w x.2.1 then
      WStendhalModule.of ⟨x.1.relabel _, x.2.2, mk x.2.1 h.1 h.2⟩
    else 0

open Classical in
/-- Putting the pieces `u` over lists of pieces, for a stack from the top of the list to `t`. -/
noncomputable def prepend (u : List (Piece lam ν)) (t : StendhalTriple lam ν) :
    (Raw lam ν →₀ k) →ₗ[k] Raw lam ν →₀ k :=
  Finsupp.linearCombination k fun x =>
    if IsStack u x.2.2 t then Finsupp.single (x.1, u ++ x.2.1, t) 1 else 0

open Classical in
/-- A generating diagram for red labels `lam'` on lists of pieces: it is put over the lists
whose top is its bottom triple. -/
noncomputable def rawGen {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    Module.End k (Raw lam ν →₀ k) :=
  Finsupp.linearCombination k fun x =>
    if x.2.2 = (genBottom g).relabel lam then
      Finsupp.single (x.1, (genPieces lam g).map Sum.inl ++ x.2.1, (genTop g).relabel lam) 1
    else 0

/-- A combination of words in the generating diagrams of `T̃` for red labels `lam'`, as an
operator on lists of pieces. -/
noncomputable def rawWord {lam' : Fin l → I → ℕ} :
    FreeAlgebra k (Gen lam' ν) →ₐ[k] Module.End k (Raw lam ν →₀ k) :=
  FreeAlgebra.lift k rawGen

/-- The moves through a crossing point of two red strands, as pairs of lists of three pieces.
In this order: a black strand slides over the crossing of two red strands, running from the
upper left to the lower right; from the upper right to the lower left; from between the red
strands at the top to between them at the bottom; the three reduced crossings of three red
strands with no black strand between them are moved as a braid. Here `u` has the black strand
between the red strands `m` and `m + 1`, `s` has it on their right and `t` on their left.

A move is a pair of lists of pieces, listed from the top; the strands away from it stay as they
are, so it is imposed inside any diagram by `localRelationSpan`.

Convention: the further local relations of B̃_w alone, as pairs of equated pictures; the relations of T̃ are those of its algebra.

See more: webster-knot-invariants-higher-rep p.63 -/
def CrossingMove (p q : List (Piece lam ν)) : Prop :=
  (∃ m, ∃ s u t : StendhalTriple lam ν, s.Step (hi m) u ∧ u.Step (lo m) t ∧
    p = [Sum.inl (StendhalDiagram.left (lo m) u t), Sum.inl (StendhalDiagram.left (hi m) s u),
      redCross m s] ∧
    q = [redCross m t, Sum.inl (StendhalDiagram.left (lo m) u t),
      Sum.inl (StendhalDiagram.left (hi m) s u)]) ∨
  (∃ m, ∃ s u t : StendhalTriple lam ν, s.Step (hi m) u ∧ u.Step (lo m) t ∧
    p = [Sum.inl (StendhalDiagram.right (hi m) s u), Sum.inl (StendhalDiagram.right (lo m) u t),
      redCross m t] ∧
    q = [redCross m s, Sum.inl (StendhalDiagram.right (hi m) s u),
      Sum.inl (StendhalDiagram.right (lo m) u t)]) ∨
  (∃ m, ∃ s u t : StendhalTriple lam ν, s.Step (hi m) u ∧ u.Step (lo m) t ∧
    p = [Sum.inl (StendhalDiagram.right (lo m) u t), redCross m t,
      Sum.inl (StendhalDiagram.left (lo m) u t)] ∧
    q = [Sum.inl (StendhalDiagram.left (hi m) s u), redCross m s,
      Sum.inl (StendhalDiagram.right (hi m) s u)]) ∨
  (∃ m m', ∃ s : StendhalTriple lam ν, hi m = lo m' ∧
    s.kappa (lo m) = s.kappa (hi m) ∧ s.kappa (lo m') = s.kappa (hi m') ∧
    p = [redCross m s, redCross m' s, redCross m s] ∧
    q = [redCross m' s, redCross m s, redCross m' s])

variable (lam ν)

/-- The submodule of `B̃̃_w` spanned by the local relations, each applied inside a diagram: the
pieces `u` above it and the list `x` below it stay in place. For a relation of `T̃` the red
labels at its height are those of the top permuted by the red crossings in `u`.

A list of pieces that is no `w`-Stendhal diagram between its two triples counts as zero. -/
noncomputable def localRelationSpan : Submodule k (WStendhalModule k lam w ν) :=
  Submodule.span k
    ({y | ∃ (u : List (Piece lam ν)) (t : StendhalTriple lam ν) (x : Raw lam ν),
        ∃ p q : FreeAlgebra k (Gen (lam ∘ ⇑(redPerm u)) ν),
          StendhalAlgebra.Rel Q (lam ∘ ⇑(redPerm u)) ν p q ∧
          y = toSpan w (prepend u t
            ((rawWord p - rawWord q : Module.End k (Raw lam ν →₀ k)) (Finsupp.single x 1)))} ∪
      {y | ∃ (u D p q : List (Piece lam ν)) (s t : StendhalTriple lam ν), CrossingMove p q ∧
          y = toSpan w (Finsupp.single (s, u ++ p ++ D, t) 1 -
            Finsupp.single (s, u ++ q ++ D, t) 1)})

variable {lam ν}

/-- A stack with bottom triple `s` is violated: at some height its leftmost strand is black. -/
def IsViolatedStack (s : StendhalTriple lam ν) (D : List (Piece lam ν)) : Prop :=
  s.IsViolated ∨ ∃ p ∈ D, p.top.IsViolated

variable (k lam ν)

/-- The span in `B̃̃_w` of the violated diagrams: those that can be drawn so that at some height
the leftmost strand is black. -/
noncomputable def violatedSubmodule : Submodule k (WStendhalModule k lam w ν) :=
  Submodule.span k {y | ∃ (s t : StendhalTriple lam ν) (D : List (Piece lam ν)),
    IsViolatedStack s D ∧ y = toSpan w (Finsupp.single (s, D, t) 1)}

end WStendhalDiagram

namespace WStendhalDiagram

open StendhalAlgebra (Gen genTop genBottom)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- The value of `toSpan` on a list of pieces. -/
theorem toSpan_single (x : Raw lam ν) [Decidable (IsStack x.2.1 x.1 x.2.2 ∧ IsReducedFor w x.2.1)] :
    toSpan (k := k) w (Finsupp.single x 1) =
      if h : IsStack x.2.1 x.1 x.2.2 ∧ IsReducedFor w x.2.1 then
        WStendhalModule.of ⟨x.1.relabel _, x.2.2, mk x.2.1 h.1 h.2⟩
      else 0 := by
  rw [toSpan, Finsupp.linearCombination_single, one_smul]
  convert rfl

/-- A valid list of pieces goes to its diagram. -/
theorem toSpan_of {a b : StendhalTriple lam ν} {D : List (Piece lam ν)} (h : IsStack D a b)
    (hw : IsReducedFor w D) : toSpan (k := k) w (Finsupp.single (a, D, b) 1) =
      WStendhalModule.of ⟨a.relabel _, b, mk D h hw⟩ := by
  classical
  rw [toSpan_single, dif_pos ⟨h, hw⟩]

/-- Any other list of pieces goes to zero. -/
theorem toSpan_of_not {x : Raw lam ν} (h : ¬ (IsStack x.2.1 x.1 x.2.2 ∧ IsReducedFor w x.2.1)) :
    toSpan (k := k) w (Finsupp.single x 1) = 0 := by
  classical
  rw [toSpan_single, dif_neg h]

open Classical in
/-- A generating diagram attached below lists of pieces. -/
noncomputable def rawGenBottom {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    Module.End k (Raw lam ν →₀ k) :=
  Finsupp.linearCombination k fun x =>
    if x.1 = (genTop g).relabel lam then
      Finsupp.single ((genBottom g).relabel lam, x.2.1 ++ (genPieces lam g).map Sum.inl, x.2.2) 1
    else 0

/-- Words in generating diagrams attached below lists of pieces. -/
noncomputable def rawWordBottom {lam' : Fin l → I → ℕ} :
    FreeAlgebra k (Gen lam' ν) →ₐ[k] (Module.End k (Raw lam ν →₀ k))ᵐᵒᵖ :=
  FreeAlgebra.lift k fun g => MulOpposite.op (rawGenBottom g)

/-- Two linear maps on lists of pieces agree if they agree on each list. -/
theorem raw_ext {M : Type*} [AddCommMonoid M] [Module k M] {f g : (Raw lam ν →₀ k) →ₗ[k] M}
    (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g :=
  Finsupp.lhom_ext fun x c => by rw [← Finsupp.smul_single_one, map_smul, map_smul, h x]

/-- Stacking a generating diagram on the top of the diagram of a list of pieces. -/
theorem topGen_comp_toSpan {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    ((WStendhalModule.topValue k lam w ν).gen g : Module.End k _) ∘ₗ toSpan w =
      toSpan w ∘ₗ rawGen g := by
  classical
  refine raw_ext fun ⟨a, D, b⟩ => ?_
  simp only [LinearMap.comp_apply, rawGen, Finsupp.linearCombination_single, one_smul]
  by_cases hD : IsStack D a b ∧ IsReducedFor w D
  · rw [toSpan_of hD.1 hD.2]
    refine (WStendhalModule.extend_of _ _).trans ?_
    by_cases hb : b = (genBottom g).relabel lam
    · subst hb
      rw [dif_pos rfl, if_pos rfl,
        toSpan_of ((isStack_genPieces lam g).append hD.1) (hD.2.black_append _)]
      rfl
    · rw [dif_neg hb, if_neg hb, map_zero]
  · rw [toSpan_of_not hD, map_zero]
    split_ifs with hb
    · rw [toSpan_of_not]
      rintro ⟨h1, h2⟩
      obtain ⟨c, hc, hc'⟩ := IsStack.split h1
      subst hb
      obtain rfl := hc.bottom_unique (isStack_genPieces lam g)
      exact hD ⟨hc', h2.of_black_append⟩
    · rw [map_zero]

/-- Attaching a generating diagram below the diagram of a list of pieces. -/
theorem bottomGen_comp_toSpan {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    ((WStendhalModule.bottomValue k lam w ν).gen g).unop ∘ₗ toSpan w =
      toSpan w ∘ₗ rawGenBottom g := by
  classical
  refine raw_ext fun ⟨a, D, b⟩ => ?_
  simp only [LinearMap.comp_apply, rawGenBottom, Finsupp.linearCombination_single, one_smul]
  by_cases hD : IsStack D a b ∧ IsReducedFor w D
  · rw [toSpan_of hD.1 hD.2]
    refine (WStendhalModule.extend_of _ _).trans ?_
    by_cases ha : a = (genTop g).relabel lam
    · subst ha
      rw [dif_pos rfl, if_pos rfl,
        toSpan_of (hD.1.append (isStack_genPieces lam g)) (hD.2.append_black _)]
      rfl
    · rw [dif_neg fun e => ha (congrArg (StendhalTriple.relabel lam) e :), if_neg ha, map_zero]
  · rw [toSpan_of_not hD, map_zero]
    split_ifs with ha
    · rw [toSpan_of_not]
      rintro ⟨h1, h2⟩
      obtain ⟨c, hc, hc'⟩ := IsStack.split h1
      subst ha
      obtain rfl := hc'.top_unique (isStack_genPieces lam g)
      exact hD ⟨hc, h2.of_append_black⟩
    · rw [map_zero]

/-- The top action is computed on lists of pieces. -/
theorem top_toSpan {lam' : Fin l → I → ℕ} (p : FreeAlgebra k (Gen lam' ν))
    (y : Raw lam ν →₀ k) :
    (FreeAlgebra.lift k (WStendhalModule.topValue k lam w ν).gen p) (toSpan w y) =
      toSpan w (rawWord p y) := by
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g =>
    rw [rawWord, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact LinearMap.congr_fun (topGen_comp_toSpan g) y
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, hb, ha]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The bottom action is computed on lists of pieces. -/
theorem bottom_toSpan {lam' : Fin l → I → ℕ} (p : FreeAlgebra k (Gen lam' ν))
    (y : Raw lam ν →₀ k) :
    (FreeAlgebra.lift k (WStendhalModule.bottomValue k lam w ν).gen p).unop (toSpan w y) =
      toSpan w ((rawWordBottom p).unop y) := by
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g =>
    rw [rawWordBottom, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact LinearMap.congr_fun (bottomGen_comp_toSpan g) y
  | mul a b ha hb => simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, hb, ha]
  | add a b ha hb => simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, ha, hb]

/-- Attaching below commutes with stacking on the top, on lists of pieces. -/
theorem rawGenBottom_rawWord {lam' lam'' : Fin l → I → ℕ} (g : Gen lam'' ν)
    (p : FreeAlgebra k (Gen lam' ν)) (y : Raw lam ν →₀ k) :
    rawGenBottom g (rawWord p y) = rawWord p (rawGenBottom g y) := by
  induction p using FreeAlgebra.induction generalizing y with
  | grade0 r => simp
  | grade1 g' =>
    classical
    rw [rawWord, FreeAlgebra.lift_ι_apply]
    refine LinearMap.congr_fun
      (raw_ext (f := rawGenBottom g ∘ₗ rawGen g') (g := rawGen g' ∘ₗ rawGenBottom g)
        fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, rawGen, rawGenBottom, Finsupp.linearCombination_single,
      one_smul]
    split_ifs with h1 h2 h2 <;>
      simp [Finsupp.linearCombination_single, h1, h2, List.append_assoc]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Attaching below commutes with putting pieces above, on lists of pieces. -/
theorem rawGenBottom_prepend {lam' : Fin l → I → ℕ} (g : Gen lam' ν) (u : List (Piece lam ν))
    (t : StendhalTriple lam ν) (y : Raw lam ν →₀ k) :
    rawGenBottom g (prepend u t y) = prepend u t (rawGenBottom g y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := rawGenBottom g ∘ₗ prepend u t)
    (g := prepend u t ∘ₗ rawGenBottom g) fun ⟨a, D, b⟩ => ?_) y
  simp only [LinearMap.comp_apply, prepend, rawGenBottom, Finsupp.linearCombination_single,
    one_smul]
  split_ifs with h1 h2 h2 <;>
    simp [Finsupp.linearCombination_single, h1, h2, List.append_assoc]

/-- Stacking a generating diagram over pieces that were put above lists of pieces. -/
theorem rawGen_prepend {lam' : Fin l → I → ℕ} (g : Gen lam' ν) (u : List (Piece lam ν))
    (t : StendhalTriple lam ν) (y : Raw lam ν →₀ k)
    [Decidable (t = (genBottom g).relabel lam)] :
    rawGen g (prepend u t y) =
      if t = (genBottom g).relabel lam then
        prepend ((genPieces lam g).map Sum.inl ++ u) ((genTop g).relabel lam) y
      else 0 := by
  classical
  split_ifs with ht
  · refine LinearMap.congr_fun (raw_ext (f := rawGen g ∘ₗ prepend u t)
      (g := prepend ((genPieces lam g).map Sum.inl ++ u) ((genTop g).relabel lam))
      fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul]
    subst ht
    by_cases hu : IsStack u b ((genBottom g).relabel lam)
    · rw [if_pos hu, if_pos ((isStack_genPieces lam g).append hu)]
      simp [rawGen, Finsupp.linearCombination_single, List.append_assoc]
    · rw [if_neg hu, if_neg, map_zero]
      intro h
      obtain ⟨c, hc, hc'⟩ := IsStack.split h
      obtain rfl := hc.bottom_unique (isStack_genPieces lam g)
      exact hu hc'
  · refine LinearMap.congr_fun (raw_ext (f := rawGen g ∘ₗ prepend u t) (g := 0)
      fun ⟨a, D, b⟩ => ?_) y
    simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul]
    split_ifs <;> simp [rawGen, Finsupp.linearCombination_single, ht]

/-- A local relation inside a diagram lies in `localRelationSpan`, for red labels given by an equal
permutation. -/
theorem mem_localRelationSpan {σ : Equiv.Perm (Fin l)} (u : List (Piece lam ν)) (hu : redPerm u = σ)
    (t : StendhalTriple lam ν) {p q : FreeAlgebra k (Gen (lam ∘ ⇑σ) ν)}
    (h : StendhalAlgebra.Rel Q (lam ∘ ⇑σ) ν p q) (y : Raw lam ν →₀ k) :
    toSpan w (prepend u t (rawWord p y)) - toSpan w (prepend u t (rawWord q y)) ∈
      localRelationSpan Q lam w ν := by
  subst hu
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add] at ha hb ⊢
    rw [add_sub_add_comm]
    exact add_mem ha hb
  | single x c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      ← smul_sub, ← map_sub, ← map_sub, ← LinearMap.sub_apply]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl ⟨u, t, x, p, q, h, rfl⟩))

/-- Stacking on the top keeps the local relations. -/
theorem localRelationSpan_le_comap_top {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    localRelationSpan Q lam w ν ≤
      (localRelationSpan Q lam w ν).comap ((WStendhalModule.topValue k lam w ν).gen g) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro y (⟨u, t, x, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩)
  · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
    rw [← LinearMap.comp_apply, topGen_comp_toSpan, LinearMap.comp_apply, rawGen_prepend]
    split_ifs
    · rw [LinearMap.sub_apply, map_sub, map_sub]
      exact mem_localRelationSpan _ (by rw [redPerm_append, redPerm_map_inl, one_mul]) _ h _
    · simp
  · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
    rw [← LinearMap.comp_apply, topGen_comp_toSpan, LinearMap.comp_apply]
    simp only [map_sub, rawGen, Finsupp.linearCombination_single, one_smul]
    split_ifs
    · refine Submodule.subset_span (Or.inr
        ⟨(genPieces lam g).map Sum.inl ++ u, D, p, q, s, (genTop g).relabel lam, h, ?_⟩)
      rw [map_sub]
      simp [List.append_assoc]
    · simp

/-- Attaching below keeps the local relations. -/
theorem localRelationSpan_le_comap_bottom {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    localRelationSpan Q lam w ν ≤
      (localRelationSpan Q lam w ν).comap ((WStendhalModule.bottomValue k lam w ν).gen g).unop := by
  classical
  refine Submodule.span_le.2 ?_
  rintro y (⟨u, t, x, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩)
  · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
    rw [← LinearMap.comp_apply, bottomGen_comp_toSpan, LinearMap.comp_apply,
      rawGenBottom_prepend, LinearMap.sub_apply, map_sub, rawGenBottom_rawWord,
      rawGenBottom_rawWord, map_sub, map_sub]
    exact mem_localRelationSpan u rfl t h _
  · refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
    rw [← LinearMap.comp_apply, bottomGen_comp_toSpan, LinearMap.comp_apply]
    simp only [map_sub, rawGenBottom, Finsupp.linearCombination_single, one_smul]
    split_ifs
    · refine Submodule.subset_span (Or.inr
        ⟨u, D ++ (genPieces lam g).map Sum.inl, p, q,
          (genBottom g).relabel lam, t, h, ?_⟩)
      rw [map_sub]
      simp [List.append_assoc]
    · simp

/-- Stacking on the top keeps the violated diagrams violated. -/
theorem violatedSubmodule_le_comap_top {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    violatedSubmodule k lam w ν ≤
      (violatedSubmodule k lam w ν).comap ((WStendhalModule.topValue k lam w ν).gen g) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro y ⟨s, t, D, h, rfl⟩
  refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
  rw [← LinearMap.comp_apply, topGen_comp_toSpan, LinearMap.comp_apply]
  simp only [rawGen, Finsupp.linearCombination_single, one_smul]
  split_ifs
  · exact Submodule.subset_span ⟨s, _, _, h.imp_right fun ⟨p, hp, hv⟩ =>
      ⟨p, List.mem_append_right _ hp, hv⟩, rfl⟩
  · simp

/-- Attaching below keeps the violated diagrams violated. -/
theorem violatedSubmodule_le_comap_bottom {lam' : Fin l → I → ℕ} (g : Gen lam' ν) :
    violatedSubmodule k lam w ν ≤
      (violatedSubmodule k lam w ν).comap
        ((WStendhalModule.bottomValue k lam w ν).gen g).unop := by
  classical
  refine Submodule.span_le.2 ?_
  rintro y ⟨s, t, D, h, rfl⟩
  refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
  rw [← LinearMap.comp_apply, bottomGen_comp_toSpan, LinearMap.comp_apply]
  simp only [rawGenBottom, Finsupp.linearCombination_single, one_smul]
  split_ifs with hs
  · refine Submodule.subset_span ⟨_, t, _, ?_, rfl⟩
    rcases h with h | ⟨p, hp, hv⟩
    · have hg := isStack_genPieces lam g
      subst hs
      cases hu : (genPieces lam g).map (Sum.inl : _ → Piece lam ν) with
      | nil =>
        rw [hu] at hg
        exact Or.inl ((show (genBottom g).relabel lam = _ from hg) ▸ h)
      | cons p0 D0 =>
        rw [hu] at hg
        exact Or.inr ⟨p0, by simp, hg.2.1 ▸ h⟩
    · exact Or.inr ⟨p, List.mem_append_left _ hp, hv⟩
  · simp

variable (k lam ν)

/-- The straight strands, all arrangements at once, as lists of pieces. -/
noncomputable def rawOne : Raw lam ν →₀ k :=
  ∑ a : StendhalTriple lam ν, Finsupp.single (a, [], a) 1

variable {k lam ν}

/-- A word attached below straight strands is the word stacked on them. -/
theorem rawWordBottom_rawOne {lam' : Fin l → I → ℕ} (p : FreeAlgebra k (Gen lam' ν)) :
    (rawWordBottom p).unop (rawOne k lam ν) = rawWord p (rawOne k lam ν) := by
  classical
  have comm : ∀ (p q : FreeAlgebra k (Gen lam' ν)) (y : Raw lam ν →₀ k),
      (rawWordBottom p).unop (rawWord q y) = rawWord q ((rawWordBottom p).unop y) := by
    intro p q
    induction p using FreeAlgebra.induction with
    | grade0 r => intro y; simp
    | grade1 g =>
      intro y
      rw [rawWordBottom, FreeAlgebra.lift_ι_apply]
      exact rawGenBottom_rawWord g q y
    | mul a b ha hb =>
      intro y
      simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ha, hb]
    | add a b ha hb =>
      intro y
      simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, ha, hb]
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 g =>
    rw [rawWordBottom, rawWord, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      MulOpposite.unop_op, rawOne, map_sum, map_sum,
      Finset.sum_eq_single ((genTop g).relabel lam),
      Finset.sum_eq_single ((genBottom g).relabel lam)]
    · simp [rawGen, rawGenBottom, Finsupp.linearCombination_single]
    all_goals intros; simp_all [rawGen, rawGenBottom, Finsupp.linearCombination_single]
  | mul a b ha hb =>
    rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ha, comm, hb, map_mul,
      Module.End.mul_apply]
  | add a b ha hb => simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, ha, hb]

/-- Lists of pieces are the sum over their tops of their parts with that top. -/
theorem sum_prepend_nil (y : Raw lam ν →₀ k) : ∑ t, prepend [] t y = y := by
  classical
  refine (LinearMap.sum_apply _ _ _).symm.trans (LinearMap.congr_fun (raw_ext
    (f := ∑ t, prepend [] t) (g := LinearMap.id) fun ⟨a, D, b⟩ => ?_) y)
  rw [LinearMap.sum_apply, Finset.sum_eq_single b]
  · simp [prepend, Finsupp.linearCombination_single, IsStack]
  · intro c _ hc
    simp [prepend, Finsupp.linearCombination_single, IsStack, hc.symm]
  · simp

/-- The local relations hold for the action at the top. -/
theorem top_sub_mem {p q : FreeAlgebra k (Gen lam ν)}
    (h : StendhalAlgebra.Rel Q lam ν p q) (x : WStendhalModule k lam w ν) :
    FreeAlgebra.lift k (WStendhalModule.topValue k lam w ν).gen p x -
      FreeAlgebra.lift k (WStendhalModule.topValue k lam w ν).gen q x ∈
        localRelationSpan Q lam w ν := by
  induction x using WStendhalModule.induction_linear with
  | zero => simp only [map_zero, sub_zero, zero_mem]
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  | smul x c =>
    obtain ⟨s, t, D⟩ := x
    induction D using Quot.ind with
    | mk D =>
      have e : (c • WStendhalModule.of ⟨s, t, Quot.mk _ D⟩ : WStendhalModule k lam w ν) = c • toSpan w (Finsupp.single (s.relabel lam, D.1, t) 1) := by
        rw [toSpan_of D.2.1 D.2.2]
        rfl
      rw [e, map_smul, map_smul, ← smul_sub, top_toSpan, top_toSpan,
        ← sum_prepend_nil (rawWord p _), ← sum_prepend_nil (rawWord q _), map_sum, map_sum,
        ← Finset.sum_sub_distrib]
      exact Submodule.smul_mem _ c (sum_mem fun t' _ =>
        mem_localRelationSpan (σ := 1) [] rfl t' h _)

/-- The local relations hold for the action at the bottom. -/
theorem bottom_sub_mem {p q : FreeAlgebra k (Gen (lam ∘ ⇑w⁻¹) ν)}
    (h : StendhalAlgebra.Rel Q (lam ∘ ⇑w⁻¹) ν p q) (x : WStendhalModule k lam w ν) :
    (FreeAlgebra.lift k (WStendhalModule.bottomValue k lam w ν).gen p).unop x -
      (FreeAlgebra.lift k (WStendhalModule.bottomValue k lam w ν).gen q).unop x ∈
        localRelationSpan Q lam w ν := by
  classical
  induction x using WStendhalModule.induction_linear with
  | zero => simp only [map_zero, sub_zero, zero_mem]
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  | smul x c =>
    obtain ⟨s, t, D⟩ := x
    induction D using Quot.ind with
    | mk D =>
      have e : (c • WStendhalModule.of ⟨s, t, Quot.mk _ D⟩ : WStendhalModule k lam w ν) = c • toSpan w (prepend D.1 t (rawOne k lam ν)) := by
        rw [rawOne, map_sum, Finset.sum_eq_single (s.relabel lam)]
        · simp only [prepend, Finsupp.linearCombination_single, one_smul, if_pos D.2.1,
            List.append_nil]
          rw [toSpan_of D.2.1 D.2.2]
          rfl
        · intro a _ ha
          simp only [prepend, Finsupp.linearCombination_single, one_smul]
          exact if_neg fun h => ha (h.bottom_unique D.2.1)
        · simp
      have comm : ∀ (r : FreeAlgebra k (Gen (lam ∘ ⇑w⁻¹) ν)) (y : Raw lam ν →₀ k),
          (rawWordBottom r).unop (prepend D.1 t y) =
            prepend D.1 t ((rawWordBottom r).unop y) := by
        intro r
        induction r using FreeAlgebra.induction with
        | grade0 z => intro y; simp
        | grade1 g =>
          intro y
          rw [rawWordBottom, FreeAlgebra.lift_ι_apply]
          exact rawGenBottom_prepend g D.1 t y
        | mul a b ha hb =>
          intro y
          simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ha, hb]
        | add a b ha hb =>
          intro y
          simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, ha, hb]
      rw [e, map_smul, map_smul, ← smul_sub, bottom_toSpan, bottom_toSpan, comm, comm,
        rawWordBottom_rawOne, rawWordBottom_rawOne]
      exact Submodule.smul_mem _ c (mem_localRelationSpan (σ := w⁻¹) D.1 D.2.2.1 t h _)

end WStendhalDiagram

namespace WStendhalDiagram

variable {I : Type u} {k : Type v} [CommRing k] {A M : Type*} [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M]

/-- An action on a module that keeps a submodule, as an action on the quotient. -/
def quotientHom (N : Submodule k M) (f : A →ₐ[k] Module.End k M)
    (h : ∀ a, N ≤ N.comap (f a)) : A →ₐ[k] Module.End k (M ⧸ N) where
  toFun a := N.mapQ N (f a) (h a)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_mul' a b := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_zero' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_add' a b := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  commutes' r := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)

/-- A right action on a module that keeps a submodule, as a right action on the quotient. -/
def quotientHomOp (N : Submodule k M) (f : A →ₐ[k] (Module.End k M)ᵐᵒᵖ)
    (h : ∀ a, N ≤ N.comap (f a).unop) : A →ₐ[k] (Module.End k (M ⧸ N))ᵐᵒᵖ :=
  AlgHom.opComm.symm (quotientHom N (AlgHom.opComm f) fun a => h a.unop)

/-- A homomorphism out of a free algebra keeps a submodule if its generators do. -/
theorem le_comap_lift {X : Type*} (N : Submodule k M) (f : X → Module.End k M)
    (h : ∀ x, N ≤ N.comap (f x)) (p : FreeAlgebra k X) :
    N ≤ N.comap (FreeAlgebra.lift k f p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => intro y hy; simpa using N.smul_mem r hy
  | grade1 x => rw [FreeAlgebra.lift_ι_apply]; exact h x
  | mul a b ha hb => intro y hy; rw [map_mul]; exact ha (hb hy)
  | add a b ha hb =>
    intro y hy
    show FreeAlgebra.lift k f (a + b) y ∈ N
    rw [map_add]
    exact N.add_mem (ha hy) (hb hy)

/-- The same for a right action. -/
theorem le_comap_lift_op {X : Type*} (N : Submodule k M) (f : X → (Module.End k M)ᵐᵒᵖ)
    (h : ∀ x, N ≤ N.comap (f x).unop) (p : FreeAlgebra k X) :
    N ≤ N.comap (FreeAlgebra.lift k f p).unop := by
  induction p using FreeAlgebra.induction with
  | grade0 r => intro y hy; simpa using N.smul_mem r hy
  | grade1 x => rw [FreeAlgebra.lift_ι_apply]; exact h x
  | mul a b ha hb => intro y hy; rw [map_mul]; exact hb (ha hy)
  | add a b ha hb =>
    intro y hy
    show (FreeAlgebra.lift k f (a + b)).unop y ∈ N
    rw [map_add]
    exact N.add_mem (ha hy) (hb hy)

end WStendhalDiagram

open WStendhalDiagram (localRelationSpan violatedSubmodule quotientHom quotientHomOp)

section Bimodules

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I)

/-- The `k`-module beneath `B̃_w`: the span `B̃̃_w` of `w`-Stendhal diagrams modulo the local
relations of `T̃` and the moves through crossings of red strands. -/
abbrev LocalWQuotient : Type (max u v) :=
  WStendhalModule k lam w ν ⧸ localRelationSpan Q lam w ν

namespace LocalWQuotient

variable {Q lam w ν}

/-- The quotient map from `B̃̃_w`. -/
noncomputable def mk : WStendhalModule k lam w ν →ₗ[k] LocalWQuotient Q lam w ν :=
  (localRelationSpan Q lam w ν).mkQ

variable (Q lam w ν)

/-- The action of `T̃` at the top. -/
noncomputable def topAction :
    StendhalAlgebra Q lam ν →ₐ[k] Module.End k (LocalWQuotient Q lam w ν) :=
  RingQuot.liftAlgHom k ⟨quotientHom (localRelationSpan Q lam w ν)
    (FreeAlgebra.lift k (WStendhalModule.topValue k lam w ν).gen)
    (WStendhalDiagram.le_comap_lift _ _ WStendhalDiagram.localRelationSpan_le_comap_top),
    fun p q h => Submodule.linearMap_qext _ <| LinearMap.ext fun x => by
      refine (Submodule.Quotient.eq _).2 ?_
      exact WStendhalDiagram.top_sub_mem h x⟩

/-- The action of `T̃` at the bottom. -/
noncomputable def bottomAction :
    StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν →ₐ[k] (Module.End k (LocalWQuotient Q lam w ν))ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨quotientHomOp (localRelationSpan Q lam w ν)
    (FreeAlgebra.lift k (WStendhalModule.bottomValue k lam w ν).gen)
    (WStendhalDiagram.le_comap_lift_op _ _ WStendhalDiagram.localRelationSpan_le_comap_bottom),
    fun p q h => congrArg MulOpposite.op <| Submodule.linearMap_qext _ <|
      LinearMap.ext fun x => by
      refine (Submodule.Quotient.eq _).2 ?_
      exact WStendhalDiagram.bottom_sub_mem h x⟩

noncomputable instance instModuleTop : Module (StendhalAlgebra Q lam ν) (LocalWQuotient Q lam w ν) :=
  Module.compHom _ (topAction Q lam w ν).toRingHom

noncomputable instance instModuleBottom :
    Module (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ (LocalWQuotient Q lam w ν) :=
  Module.compHom _ (AlgHom.opComm (bottomAction Q lam w ν)).toRingHom

variable {Q lam w ν}

/-- The action of a word at the top, on the class of an element of `B̃̃_w`. -/
theorem topAction_mk (p : FreeAlgebra k (StendhalAlgebra.Gen lam ν))
    (x : WStendhalModule k lam w ν) :
    topAction Q lam w ν (StendhalAlgebra.mk Q lam p) (mk x) =
      mk (FreeAlgebra.lift k (WStendhalModule.topValue k lam w ν).gen p x) := by
  unfold topAction StendhalAlgebra.mk
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

/-- The action of a word at the bottom, on the class of an element of `B̃̃_w`. -/
theorem bottomAction_mk (p : FreeAlgebra k (StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν))
    (x : WStendhalModule k lam w ν) :
    (bottomAction Q lam w ν (StendhalAlgebra.mk Q (lam ∘ ⇑w⁻¹) p)).unop (mk x) =
      mk ((FreeAlgebra.lift k (WStendhalModule.bottomValue k lam w ν).gen p).unop x) := by
  unfold bottomAction StendhalAlgebra.mk
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

variable (Q lam w ν)

instance : SMulCommClass (StendhalAlgebra Q lam ν) (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ
    (LocalWQuotient Q lam w ν) :=
  ⟨fun a b m => by
    obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    obtain ⟨q, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ m
    show topAction Q lam w ν (StendhalAlgebra.mk Q lam p)
        ((bottomAction Q lam w ν (StendhalAlgebra.mk Q (lam ∘ ⇑w⁻¹) q)).unop (mk x)) =
      (bottomAction Q lam w ν (StendhalAlgebra.mk Q (lam ∘ ⇑w⁻¹) q)).unop
        (topAction Q lam w ν (StendhalAlgebra.mk Q lam p) (mk x))
    rw [bottomAction_mk, topAction_mk, topAction_mk, bottomAction_mk]
    have h := WStendhalModule.topAction_mul_bottomAction (k := k) (lam := lam) (w := w) (ν := ν)
      (RingQuot.mkAlgHom k _ p) (RingQuot.mkAlgHom k _ q)
    unfold WStendhalModule.topAction WStendhalModule.bottomAction at h
    erw [RingQuot.liftAlgHom_mkAlgHom_apply, RingQuot.liftAlgHom_mkAlgHom_apply] at h
    exact congrArg mk (LinearMap.congr_fun h x)⟩

/-- The image in `B̃_w` of the span of the violated diagrams. -/
noncomputable def violated : Submodule k (LocalWQuotient Q lam w ν) :=
  (violatedSubmodule k lam w ν).map mk

/-- The action of `T̃` at the top keeps the violated diagrams. -/
theorem violated_le_comap_top (a : StendhalAlgebra Q lam ν) :
    violated Q lam w ν ≤
      (violated Q lam w ν).comap (topAction Q lam w ν a) := by
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, WStendhalDiagram.le_comap_lift _ _
    WStendhalDiagram.violatedSubmodule_le_comap_top p hx,
    (topAction_mk p x).symm⟩

/-- The action of `T̃` at the bottom keeps the violated diagrams. -/
theorem violated_le_comap_bottom (a : StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν) :
    violated Q lam w ν ≤
      (violated Q lam w ν).comap
        (bottomAction Q lam w ν a).unop := by
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, WStendhalDiagram.le_comap_lift_op _ _
    WStendhalDiagram.violatedSubmodule_le_comap_bottom p hx,
    (bottomAction_mk p x).symm⟩

/-- The two actions, as one of the tensor product. -/
noncomputable def action :
    StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ →ₐ[k]
      Module.End k (LocalWQuotient Q lam w ν) :=
  Algebra.TensorProduct.lift (topAction Q lam w ν) (AlgHom.opComm (bottomAction Q lam w ν))
    fun x y => LinearMap.ext (smul_comm x y)

/-- The two actions keep the violated diagrams. -/
theorem action_mem_violated
    (r : StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
    {x : LocalWQuotient Q lam w ν} (hx : x ∈ violated Q lam w ν) :
    action Q lam w ν r x ∈ violated Q lam w ν := by
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a b =>
    exact violated_le_comap_top Q lam w ν a (violated_le_comap_bottom Q lam w ν b.unop hx)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- Webster's bimodule `B̃_w`: the span of `w`-Stendhal diagrams modulo every local relation of
`T̃`, imposed inside diagrams with the red labels in the order they have at that height, and the
moves (6.21a–c) through crossings of red strands. It is a module over the tensor product of `T̃`
at the top, with red labels `lam`, and the opposite of `T̃` at the bottom, with `lam ∘ w⁻¹`.

Convention: a bimodule over A and B is a module over A ⊗ Bᵐᵒᵖ; one block, for the red labels λ at the top and the multiset ν of black labels, both kept by every relation and action, so that the whole of B̃_w is the direct sum of these blocks; a violating strand is not set to zero.

See more: webster-knot-invariants-higher-rep p.63 -/
noncomputable def bimodule :
    ModuleCat.{max u v} (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ) :=
  letI := Module.compHom (LocalWQuotient Q lam w ν)
    (action Q lam w ν).toRingHom
  ModuleCat.of _ (LocalWQuotient Q lam w ν)

/-- The sub-bimodule of `B̃_w` spanned over `k` by the violated diagrams. -/
noncomputable def violatedSubbimodule :
    Submodule (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
      (bimodule Q lam w ν) where
  carrier := (violated Q lam w ν : Set (LocalWQuotient Q lam w ν))
  zero_mem' := (violated Q lam w ν).zero_mem
  add_mem' := (violated Q lam w ν).add_mem
  smul_mem' r _ hx := action_mem_violated Q lam w ν r hx

end LocalWQuotient

/-- Webster's bimodule `B_w`. Its elements are combinations of `w`-Stendhal diagrams, subject to
every local relation of `T̃`, imposed inside diagrams with the red labels in the order they have
at that height, to the moves (6.21a–c) of a black or red strand through a crossing of two red
strands with their mirror images (the quotient so far is `B̃_w`), and to the vanishing of the
sub-bimodule spanned by the violated diagrams, those that have at some height a black strand
leftmost.

Convention: a bimodule over A and B is a module over A ⊗ Bᵐᵒᵖ; one block, for the red labels λ at the top and the black multiset ν, which all relations and actions keep, B_w being the sum of the blocks; the actions of T̃ are induced from B̃_w, a straight diagram with a violating strand acting as zero.

See more: webster-knot-invariants-higher-rep p.63
See more: webster-knot-invariants-higher-rep p.63 -/
noncomputable def BraidingBimodule :
    ModuleCat.{max u v} (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ) :=
  ModuleCat.of _ (LocalWQuotient.bimodule Q lam w ν ⧸
    LocalWQuotient.violatedSubbimodule Q lam w ν)

end Bimodules

end KLR

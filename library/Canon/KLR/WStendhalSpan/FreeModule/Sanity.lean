import Canon.KLR.WStendhalSpan.FreeModule
import Canon.KLR.StendhalDiagram.Sanity
import Canon.KLR.WStendhalDiagram.Sanity
import Canon.KLR.WStendhalSpan
import Canon.Lemmas.KLR.WStendhalCount
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for the span of the `w`-Stendhal diagrams

The diagrams are a basis. Without black strands there is one diagram of the identity and one of a
crossing of two neighbouring red strands; two crossings of four different red strands are one
diagram, since isotopy exchanges their heights; and there are two diagrams of the reversal of
three red strands, since the span is not yet divided by the relation that makes them equal, nor by
the one that moves a black strand through a crossing of red strands. The red strands of a diagram
cross as `w` says, and not as its inverse does. A black strand may cross the red strands and other
black strands, and with its dots the rank is infinite.

Stendhal diagrams act by composition on the top and, with the red labels `w · λ`, on the bottom.
For `w = 1` the span is the algebra `T̃̃` of Stendhal diagrams as a bimodule over itself.
-/

namespace FurtherTheory.WStendhalModuleSanity

universe u v

open KLR KLR.WStendhalModule KLR.WStendhalExamples
open KLRAlgebra (lo hi)
open StendhalAlgebra (Gen genTop genBottom)
open WStendhalDiagram (Piece redCross IsStack IsReducedFor genPieces isStack_genPieces)
open FurtherTheory.WStendhalCount

variable {I : Type u} {k : Type v} [CommRing k]

/-! ### The basis -/

/-- The diagrams are a basis: each element is a finite linear combination of diagrams, in one
way. -/
theorem exists_basis {l : ℕ} (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    ∃ b : Module.Basis (Index lam w ν) k (WStendhalModule k lam w ν), ⇑b = of :=
  ⟨⟨LinearEquiv.refl k _⟩, rfl⟩

/-- Without black strands the rank is the number of reduced words of `w`, counted up to exchanging
neighbouring letters that move different strands. -/
theorem finrank_bare [Nontrivial k] {l : ℕ} (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) :
    Module.finrank k (WStendhalModule k lam w (0 : Multiset I)) = Nat.card (WordClass w) := by
  obtain ⟨b, -⟩ := exists_basis (k := k) lam w 0
  rw [Module.finrank_eq_nat_card_basis b, card_sigma]
  exact Nat.card_congr (equivDiagram w _ _).symm

/-- Without black strands there is one diagram of the identity: the red strands do not cross. -/
theorem finrank_one [Nontrivial k] {l : ℕ} (lam : Fin l → I → ℕ) :
    Module.finrank k (WStendhalModule k lam 1 (0 : Multiset I)) = 1 :=
  (finrank_bare lam 1).trans card_wordClass_one

/-- Without black strands there is one diagram in which two neighbouring red strands cross. -/
theorem finrank_swap [Nontrivial k] {l : ℕ} (lam : Fin l → I → ℕ) (m : Fin (l - 1)) :
    Module.finrank k (WStendhalModule k lam (Equiv.swap (lo m) (hi m)) (0 : Multiset I)) = 1 :=
  (finrank_bare lam _).trans (card_wordClass_swap m)

/-- Two crossings of four different red strands are one diagram, whichever is the higher one. -/
theorem finrank_far [Nontrivial k] (lam : Fin 4 → I → ℕ) :
    Module.finrank k (WStendhalModule k lam (Equiv.swap 0 1 * Equiv.swap 2 3) (0 : Multiset I)) =
      1 :=
  (finrank_bare lam _).trans card_wordClass_far

/-- The two diagrams in which three red strands cross each other are independent. -/
theorem finrank_reversal [Nontrivial k] (lam : Fin 3 → I → ℕ) :
    Module.finrank k (WStendhalModule k lam (Equiv.swap 0 2) (0 : Multiset I)) = 2 :=
  (finrank_bare lam _).trans card_wordClass_longest

/-- The diagrams are those of `w` and not of its inverse: for the permutation that moves the first
place to the last one, the strand in the first place at the top crosses the two others on its way
down. -/
theorem exists_cycle (lam : Fin 3 → I → ℕ) :
    ∃ (x : Index lam (Equiv.swap 1 2 * Equiv.swap 0 1) (0 : Multiset I)) (h₁ : _) (h₂ : _),
      x.2.2 = WStendhalDiagram.mk
        [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam)] h₁ h₂ :=
  ⟨⟨(bare lam).relabel _, bare lam, WStendhalDiagram.mk
    [redCross (0 : Fin 2) (bare lam), redCross (1 : Fin 2) (bare lam)] ⟨rfl, rfl, rfl, rfl, rfl⟩
      (WStendhalDiagramSanity.exists_isReducedFor_cycle lam)⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    WStendhalDiagramSanity.exists_isReducedFor_cycle lam, rfl⟩

/-- A black strand may cross the red strands: here it passes from the place between two red
strands to their right, below the crossing of the red strands. -/
theorem exists_black_crossing (lam : Fin 2 → I → ℕ) (i : I) :
    ∃ x : Index lam (Equiv.swap 0 1) ({i} : Multiset I), x.1.kappa ≠ x.2.1.kappa := by
  refine ⟨⟨(middle lam i).relabel _, last lam i, WStendhalDiagram.mk
    [redCross (0 : Fin 1) (last lam i),
      Sum.inl (StendhalDiagram.right 1 (last lam i) (middle lam i))]
    ⟨rfl, rfl, ⟨rfl, rfl, fun m hm => ?_⟩, rfl, rfl⟩
    ⟨Equiv.ext fun x => by fin_cases x <;> rfl, by rfl⟩⟩, fun h => ?_⟩
  · fin_cases m
    · rfl
    · exact absurd rfl hm
  · exact absurd (congrArg Fin.val (DFunLike.congr_fun h 1)) Nat.one_ne_zero

/-- Black strands may cross each other: here two of them exchange their labels. -/
theorem exists_black_exchange (lam : Fin 0 → I → ℕ) {i j : I} (h : i ≠ j) :
    ∃ x : Index lam 1 ({i, j} : Multiset I), x.1.seq ≠ x.2.1.seq := by
  let s : StendhalTriple lam ({i, j} : Multiset I) :=
    ⟨⟨![i, j], rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩
  refine ⟨⟨s.relabel _, s.swap (0 : Fin 1), WStendhalDiagram.mk
    [Sum.inl (StendhalDiagram.cross (0 : Fin 1) s)] ⟨⟨0, 0, ?_, rfl⟩, rfl, rfl⟩ ⟨rfl, rfl⟩⟩,
    fun hs => ?_⟩
  · simp [StendhalTriple.blackBlock, StendhalTriple.blockStart]
  · exact h (congrArg (fun f => f.1 (0 : Fin 2)) hs)

variable {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- With a black strand the rank is infinite: it may carry any number of dots. -/
theorem not_moduleFinite [Nontrivial k] (hν : ν ≠ 0) (x : Index lam w ν) :
    ¬ Module.Finite k (WStendhalModule k lam w ν) := fun h => by
  obtain ⟨b, -⟩ := exists_basis (k := k) lam w ν
  have := infinite_diagram x.2.2 ⟨0, Multiset.card_pos.2 hν⟩
  have : Infinite (Index lam w ν) := Infinite.of_injective (fun D => ⟨x.1, x.2.1, D⟩)
    fun _ _ h => by simpa using h
  exact not_finite_iff_infinite.2 this (Module.Finite.finite_basis b)

/-- A black strand that passes below a crossing of two red strands and one that passes above it
give different basis vectors. -/
theorem of_left_ne [Nontrivial k] {m : Fin (l - 1)} {s r t : StendhalTriple lam ν}
    (hs : s.Step (hi m) r) (ht : r.Step (lo m) t) {s' : StendhalTriple (lam ∘ ⇑w⁻¹) ν}
    {h₁ h₂ h₃ h₄} :
    (of ⟨s', t, WStendhalDiagram.mk [Sum.inl (StendhalDiagram.left (lo m) r t),
        Sum.inl (StendhalDiagram.left (hi m) s r), redCross m s] h₁ h₂⟩ :
          WStendhalModule k lam w ν) ≠
      of ⟨s', t, WStendhalDiagram.mk [redCross m t, Sum.inl (StendhalDiagram.left (lo m) r t),
        Sum.inl (StendhalDiagram.left (hi m) s r)] h₃ h₄⟩ := by
  obtain ⟨b, hb⟩ := exists_basis (k := k) lam w ν
  rw [← hb]
  intro h
  have h' := b.injective h
  exact WStendhalDiagramSanity.mk_slide_ne hs ht (by simpa using h')

/-! ### Composition with Stendhal diagrams -/

/-- A generating Stendhal diagram acts from the left by being stacked on the top. -/
theorem gen_smul_of (g : Gen lam ν) {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {D : List (Piece lam ν)}
    (hD : IsStack D (s.relabel lam) (genBottom g)) (hw : IsReducedFor w D) :
    StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g) •
        (of ⟨s, genBottom g, WStendhalDiagram.mk D hD hw⟩ : WStendhalModule k lam w ν) =
      of ⟨s, genTop g, WStendhalDiagram.mk ((genPieces lam g).map Sum.inl ++ D)
        ((isStack_genPieces lam g).append hD) (hw.black_append _)⟩ :=
  (top_mk_smul _ _).trans ((extend_of _ _).trans (dif_pos rfl))

/-- The composition is zero when the triples at the join differ. -/
theorem gen_smul_of_ne (g : Gen lam ν) (x : Index lam w ν) (h : x.2.1 ≠ genBottom g) :
    StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g) •
      (of x : WStendhalModule k lam w ν) = 0 :=
  (top_mk_smul _ _).trans ((extend_of _ _).trans (dif_neg h))

/-- A generating Stendhal diagram with the red labels `w · λ` acts from the right by being attached
at the bottom. -/
theorem op_gen_smul_of (g : Gen (lam ∘ ⇑w⁻¹) ν) {t : StendhalTriple lam ν}
    {D : List (Piece lam ν)} (hD : IsStack D ((genTop g).relabel lam) t) (hw : IsReducedFor w D) :
    MulOpposite.op (StendhalDiagramAlgebra.mk k (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g)) •
        (of ⟨genTop g, t, WStendhalDiagram.mk D hD hw⟩ : WStendhalModule k lam w ν) =
      of ⟨genBottom g, t, WStendhalDiagram.mk (D ++ (genPieces lam g).map Sum.inl)
        (hD.append (isStack_genPieces lam g)) (hw.append_black _)⟩ :=
  (bottom_mk_smul _ _).trans ((extend_of _ _).trans (dif_pos rfl))

/-- The composition at the bottom is zero when the triples at the join differ. -/
theorem op_gen_smul_of_ne (g : Gen (lam ∘ ⇑w⁻¹) ν) (x : Index lam w ν) (h : x.1 ≠ genTop g) :
    MulOpposite.op (StendhalDiagramAlgebra.mk k (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g)) •
      (of x : WStendhalModule k lam w ν) = 0 :=
  (bottom_mk_smul _ _).trans ((extend_of _ _).trans (dif_neg h))

/-- The two compositions commute: the span is a bimodule. -/
theorem smul_op_smul (a : StendhalDiagramAlgebra.Block k lam ν)
    (b : StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν) (y : WStendhalModule k lam w ν) :
    a • MulOpposite.op b • y = MulOpposite.op b • a • y :=
  smul_comm a (MulOpposite.op b) y

/-! ### The identity permutation -/

section Identity

open StendhalDiagramSanity
open StendhalDiagramAlgebra (Block)
open WStendhalDiagramSanity (ofStendhal ofStendhal_bijective isStack_map_inl)

/-- The basis vector of a Stendhal diagram, as a diagram of the identity. -/
noncomputable def ofDiagram {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    WStendhalModule k lam 1 ν :=
  of ⟨s.relabel _, t, ofStendhal lam (s.relabel _) t D⟩

variable (k lam ν) in
/-- The sum of the diagrams with straight strands. -/
noncomputable def unit : WStendhalModule k lam 1 ν :=
  ∑ t, ofDiagram (one t)

/-- The element of `T̃̃` that a Stendhal diagram is sends the sum of the straight diagrams to the
basis vector of the diagram. -/
theorem toBlock_smul_unit {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    toBlock k D • unit k lam ν = ofDiagram D := by
  obtain ⟨L, hL, rfl⟩ := exists_mk_eq D
  induction L generalizing t with
  | nil =>
    obtain rfl : s = t := hL
    refine (congrArg (· • _) (toBlock_one k s)).trans ?_
    rw [unit, Finset.smul_sum, Finset.sum_eq_single s]
    · exact (top_mk_smul _ _).trans ((extend_of _ _).trans (dif_pos rfl))
    · exact fun t _ e => gen_smul_of_ne _ _ e
    · exact fun h => (h (Finset.mem_univ s)).elim
  | cons p L ih =>
    obtain ⟨hp, rfl, hL'⟩ := hL
    refine (congrArg (· • _) (pieceElt_mul_toBlock k p hp hL').symm).trans ?_
    refine (LinearMap.congr_fun (map_mul (topAction k lam 1 ν) (pieceElt k p) _) _).trans ?_
    refine (congrArg (pieceElt k p • ·) (ih hL')).trans ?_
    rw [pieceElt_of_isValid k hp, top_mk_smul]
    rcases p with x | x | x | x <;> exact (extend_of _ _).trans (dif_pos rfl)

/-- For `w = 1` the span is the algebra `T̃̃` of Stendhal diagrams as a left module. -/
theorem smul_unit_bijective :
    Function.Bijective fun a : Block k lam ν => a • unit k lam ν := by
  obtain ⟨b, hb⟩ := exists_basis (k := k) lam 1 ν
  let f : WStendhalModule k lam 1 ν →ₗ[k] Block k lam ν := b.constr k fun x =>
    toBlock k ((Equiv.ofBijective _ (ofStendhal_bijective x.1 x.2.1)).symm x.2.2)
  have hf {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
      f (ofDiagram D) = toBlock k D := by
    rw [ofDiagram, ← hb, Module.Basis.constr_basis]
    exact congrArg (toBlock k)
      ((Equiv.ofBijective _ (ofStendhal_bijective (s.relabel _) t)).symm_apply_apply D)
  refine Function.bijective_iff_has_inverse.2 ⟨f, fun a => ?_, fun y => ?_⟩
  · have h : a ∈ Submodule.span k {x : Block k lam ν | ∃ (s t : StendhalTriple lam ν)
        (D : StendhalDiagram lam s t), x = toBlock k D} := span_toBlock k ▸ Submodule.mem_top
    show f (a • _) = a
    induction h using Submodule.span_induction with
    | zero => rw [zero_smul, map_zero]
    | add p q _ _ hp hq => rw [add_smul, map_add, hp, hq]
    | smul r p _ hp => rw [smul_assoc, map_smul, hp]
    | mem x h =>
      obtain ⟨s, t, D, rfl⟩ := h
      rw [toBlock_smul_unit, hf]
  · show f y • _ = y
    induction y using induction_linear with
    | zero => rw [map_zero, zero_smul]
    | add a b ha hb => rw [map_add, add_smul, ha, hb]
    | smul x c =>
      obtain ⟨s, t, D⟩ := x
      obtain ⟨D, rfl⟩ := (ofStendhal_bijective s t).2 D
      rw [map_smul, smul_assoc]
      exact congrArg (c • ·) ((congrArg (· • _) (hf D)).trans (toBlock_smul_unit D))

/-- Two commuting actions of an algebra that agree on a vector for generators agree on it. -/
theorem unop_apply_eq {A V X : Type*} [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    (T : A →ₐ[k] Module.End k V) (B : A →ₐ[k] (Module.End k V)ᵐᵒᵖ)
    (h : ∀ a b, T a * (B b).unop = (B b).unop * T a) (e : V) (f : FreeAlgebra k X →ₐ[k] A)
    (hf : Function.Surjective f)
    (hg : ∀ x, (B (f (FreeAlgebra.ι k x))).unop e = T (f (FreeAlgebra.ι k x)) e) (a : A) :
    (B a).unop e = T a e := by
  obtain ⟨p, rfl⟩ := hf a
  induction p using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]; rfl
  | grade1 x => exact hg x
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ha,
      ← Module.End.mul_apply, ← h, Module.End.mul_apply, hb, Module.End.mul_apply]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, MulOpposite.unop_add, LinearMap.add_apply, ha, hb,
      LinearMap.add_apply]

/-- For `w = 1` the right action on the span is the right multiplication of `T̃̃`: the span is `T̃̃`
as a bimodule over itself. -/
theorem op_smul_unit (a : Block k lam ν) :
    (MulOpposite.op a : (Block k (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) ν)ᵐᵒᵖ) • unit k lam ν =
      a • unit k lam ν := by
  refine unop_apply_eq (topAction k lam 1 ν) (bottomAction k lam 1 ν)
    (topAction_mul_bottomAction (w := 1)) _ (RingQuot.mkAlgHom k _)
    (RingQuot.mkAlgHom_surjective k _) (fun g => ?_) a
  let D : StendhalDiagram lam (genBottom g) (genTop g) :=
    StendhalDiagram.mk (genPieces lam g) (isStack_map_inl.1 (isStack_genPieces lam g))
  have top : StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g) • unit k lam ν =
      ofDiagram D := by
    rw [unit, Finset.smul_sum, Finset.sum_eq_single (genBottom g)]
    · refine (top_mk_smul _ _).trans ((extend_of _ _).trans ((dif_pos rfl).trans ?_))
      refine congrArg (fun y => of ⟨(genBottom g).relabel _, genTop g, y⟩) ?_
      exact congrArg (Quot.mk _) (Subtype.ext (List.append_nil _))
    · exact fun t _ e => gen_smul_of_ne g _ e
    · exact fun h => (h (Finset.mem_univ _)).elim
  have bottom : MulOpposite.op (StendhalDiagramAlgebra.mk k
      (lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) (FreeAlgebra.ι k g)) • unit k lam ν = ofDiagram D := by
    rw [unit, Finset.smul_sum, Finset.sum_eq_single (genTop g)]
    · exact (bottom_mk_smul _ _).trans ((extend_of _ _).trans (dif_pos rfl))
    · exact fun t _ e => op_gen_smul_of_ne (w := 1) g _ e
    · exact fun h => (h (Finset.mem_univ _)).elim
  exact bottom.trans top.symm

end Identity

end FurtherTheory.WStendhalModuleSanity

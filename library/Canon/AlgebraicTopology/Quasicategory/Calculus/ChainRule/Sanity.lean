import Canon.AlgebraicTopology.Quasicategory.Calculus.ChainRule
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Checks for the pairs `(T, E)` of Construction 6.3.3.12

The pairs `(T, E)` in which all of `T` is one block are the nonempty subsets of `S`. Below any pair
`(T, E)`, each of them lies in exactly one block of `E`. So a functor on them, with the order
reversed, extends to all pairs by products over the blocks: for finite `S` the right Kan extension
exists as soon as there are finite products, and it is given by these products.
-/

namespace ComplementaryLemmas.PartialSetoid

universe u w v

open CategoryTheory Limits Opposite SSet

variable {S : Type u}

/-- A pair of `Equiv‾₀(S)` below `(T, E)` lies in exactly one block of `E`. -/
theorem existsUnique_block {t p : PartialSetoid S} (ht : t ∈ PartialSetoid.discrete S)
    (h : t ≤ p) : ∃! b : Quotient p.setoid, ∀ s ∈ t.carrier, ∃ hs : s ∈ p.carrier, ⟦⟨s, hs⟩⟧ = b := by
  obtain ⟨⟨s, hs⟩, ht⟩ := ht
  obtain ⟨h, hE⟩ := h
  refine ⟨⟦⟨s, h hs⟩⟧, fun x hx ↦ ⟨h hx, Quotient.sound ?_⟩, fun b hb ↦ (hb s hs).2.symm⟩
  exact hE (x := ⟨x, hx⟩) (y := ⟨s, hs⟩) (by rw [ht]; trivial)

/-- For two elements or more, `S` with every element its own block is not in `Equiv‾₀(S)`. -/
theorem univ_bot_notMem [Nontrivial S] :
    (⟨Set.univ, ⊥⟩ : PartialSetoid S) ∉ PartialSetoid.discrete S := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  rintro ⟨-, h⟩
  exact hxy (congrArg Subtype.val (Setoid.ext_iff.1 h ⟨x, trivial⟩ ⟨y, trivial⟩ |>.2 trivial))

/-- The pairs of `Equiv‾₀(S)` are the nonempty subsets of `S`, ordered by inclusion. -/
def orderIso (S : Type u) : PartialSetoid.discrete S ≃o {T : Set S // T.Nonempty} where
  toFun t := ⟨t.1.carrier, t.2.1⟩
  invFun T := ⟨⟨T.1, ⊤⟩, T.2, rfl⟩
  left_inv t := Subtype.ext (congrArg (PartialSetoid.mk t.1.carrier) t.2.2.symm)
  right_inv _ := rfl
  map_rel_iff' {t t'} := ⟨fun h ↦ ⟨h, by rw [t'.2.2]; exact le_top⟩, fun h ↦ h.1⟩

/-- A set `S` with `n` elements has `2 ^ n - 1` pairs in `Equiv‾₀(S)`. -/
theorem ncard_discrete [Finite S] : (PartialSetoid.discrete S).ncard = 2 ^ Nat.card S - 1 := by
  have := Fintype.ofFinite S
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (orderIso S).toEquiv]
  simp only [Set.nonempty_iff_ne_empty]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_set,
    Nat.card_eq_fintype_card, Fintype.card_subtype_eq]

/-- The inclusion of `Equiv‾₀(S)` in all pairs, as a functor. -/
abbrev incl (S : Type u) : PartialSetoid.discrete S ⥤ PartialSetoid S :=
  (Subtype.mono_coe (· ∈ PartialSetoid.discrete S)).functor

/-- A block `b` of `(T, E)` as a pair: the elements of `T` in `b`, all of them related. -/
def block (p : PartialSetoid S) (b : Quotient p.setoid) : PartialSetoid.discrete S :=
  ⟨⟨{s | ∃ hs : s ∈ p.carrier, ⟦⟨s, hs⟩⟧ = b}, ⊤⟩, by
    obtain ⟨⟨s, hs⟩, rfl⟩ := Quotient.exists_rep b
    exact ⟨s, hs, rfl⟩, rfl⟩

/-- Every block of `(T, E)` lies below `(T, E)`. -/
theorem block_le (p : PartialSetoid S) (b : Quotient p.setoid) : (block p b).1 ≤ p :=
  ⟨fun _ h ↦ h.1, fun {x y} _ ↦ Quotient.exact (s := p.setoid) (a := ⟨x.1, x.2.1⟩)
    (b := ⟨y.1, y.2.1⟩) (x.2.2.trans y.2.2.symm)⟩

/-- The blocks of `(T, E)` among the pairs of `Equiv‾₀(S)` below `(T, E)`. -/
def blocks (p : PartialSetoid S) :
    Discrete (Quotient p.setoid) ⥤ StructuredArrow (op p) (incl S).op :=
  Discrete.functor fun b ↦ .mk (Y := op (block p b)) (homOfLE (block_le p b)).op

/-- Among the pairs of `Equiv‾₀(S)` below `(T, E)`, the blocks of `E` suffice for limits. -/
theorem initial_blocks (p : PartialSetoid S) : (blocks p).Initial where
  out t := by
    obtain ⟨b, hb, hb'⟩ := existsUnique_block t.right.unop.2 (leOfHom t.hom.unop)
    have : Nonempty (CostructuredArrow (blocks p) t) := ⟨.mk (Y := ⟨b⟩) (StructuredArrow.homMk
      (f := (blocks p).obj ⟨b⟩) (homOfLE ⟨hb, le_top⟩ : t.right.unop ⟶ block p b).op
      (Subsingleton.elim _ _))⟩
    refine zigzag_isConnected fun x y ↦ .of_hom (CostructuredArrow.homMk (eqToHom ?_) ?_)
    · exact Discrete.ext ((hb' _ (leOfHom x.hom.right.unop).1).trans
        (hb' _ (leOfHom y.hom.right.unop).1).symm)
    · exact StructuredArrow.ext _ _ (Subsingleton.elim _ _)

variable {D : Type w} [Category.{v} D] {G : (PartialSetoid.discrete S)ᵒᵖ ⥤ D}

/-- For a finite set `S`, finite products are enough for the right Kan extension of a functor from
`Equiv‾₀(S)` to all pairs, both with the order reversed. -/
theorem hasPointwiseRightKanExtension [Finite S] [HasFiniteProducts D] :
    (incl S).op.HasPointwiseRightKanExtension G := fun p ↦ by
  have := initial_blocks p.unop
  exact Functor.Initial.hasLimit_of_comp (blocks p.unop)

/-- The right Kan extension of a functor `G` from `Equiv‾₀(S)` to all pairs, both with the order
reversed, has as its value at `(T, E)` the product of the values of `G` at the blocks of `E`. -/
theorem nonempty_isLimit_blocks (R : Functor.RightExtension (incl S).op G)
    (hR : R.IsPointwiseRightKanExtension) (p : PartialSetoid S) :
    Nonempty (IsLimit (Fan.mk (R.left.obj (op p)) fun b : Quotient p.setoid ↦
      R.left.map (homOfLE (block_le p b)).op ≫ R.hom.app (op (block p b)))) := by
  have := initial_blocks p
  have h := (Functor.Initial.isLimitWhiskerEquiv (blocks p) _).symm (hR (op p))
  exact ⟨Fan.IsLimit.mk _ (fun s ↦ h.lift ⟨s.pt, Discrete.natTrans fun b ↦ s.proj b.as⟩)
    (fun s b ↦ h.fac _ ⟨b⟩) fun s m hm ↦ h.hom_ext fun b ↦ (hm b.as).trans
      (h.fac ⟨s.pt, Discrete.natTrans fun b ↦ s.proj b.as⟩ b).symm⟩

end ComplementaryLemmas.PartialSetoid

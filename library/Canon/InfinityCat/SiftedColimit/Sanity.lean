import Canon.InfinityCat.SiftedColimit
import Canon.InfinityCat.Cofinal.Sanity
import Canon.Lemmas.FoundationalLemmas.Sifted.HomotopyCategory
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.SimplexCategoryOp
import Canon.Lemmas.FoundationalLemmas.SiftedColimit.HomotopyCategoryColimit
import Canon.Lemmas.FoundationalLemmas.SiftedColimit.Uniqueness
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.CofinalFinal
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SiftedConnected
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.Order.WithBot

/-!
# Tests for sifted colimits

* `isSiftedColimit_nerve_iff`: in the nerve of a preorder, the sifted colimits are the least
  upper bounds of the diagrams indexed by sifted simplicial sets.
* `isSiftedColimit_nerveMap_iff`: in the nerve of a category, the sifted colimits of functors on
  sifted shapes are the colimits of category theory; so two types with maps both ways are not
  both colimits of a constant diagram (`isSiftedColimit_const_bool`).
* `isSiftedColimit_simplicialObject_iff`: geometric realisations, the colimits of simplicial
  objects, are sifted colimits, although their shape is not filtered.
* `isSiftedColimit_nerveMap_coe_top`: the greatest element of `ℕ` with a top element added is
  a sifted colimit of the sequence of natural numbers.
* `isSiftedColimit_const_nerve_nat`: a constant diagram indexed by the nerve of `ℕ` has its
  value as a sifted colimit.
* `not_isSiftedColimit_of_isEmpty`: a colimit of a diagram without vertices, such as the least
  element `0` in the nerve of `ℕ`, is not a sifted colimit.
* `not_isSiftedColimit_const`: a colimit indexed by a discrete simplicial set with two
  distinct points, such as a join of two elements, is not a sifted colimit.
* `isSiftedColimit_const_nerve_freeNatSet`: a constant diagram indexed by the nerve of free
  `ℕ`-sets, which is sifted and not filtered, has its value as a sifted colimit.
* `exists_isColimitCocone_pushout_and_not_isSiftedColimit`: the union of two one-element sets
  is a pushout over the empty set, and not a sifted colimit, although the shape is connected.
* `exists_isColimitCocone_twoCocycles_and_not_isSiftedColimit`: a colimit over `K(ℤ/2, 2)`,
  whose homotopy category is sifted, is not a sifted colimit.
* `exists_isColimit_hoFunctor_and_not_isSiftedColimit`: a colimit of a sequence in the homotopy
  category of a quasi-category that is no nerve need not be a sifted colimit.
* `isConnected_of_isSiftedColimit`: the indexing simplicial set of a sifted colimit is
  connected.
* `nonempty_iso_of_isSiftedColimit`: in every quasi-category two sifted colimits of one diagram
  are equivalent.
* `eq_of_isSiftedColimit_nerve`: in the nerve of a partial order a diagram has at most one
  sifted colimit.
-/

namespace InfinityCat.SiftedColimitSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

variable {K : SSet.{u}} {P : Type u} [Preorder P]

/-- In the nerve of a preorder, `x` is a sifted colimit of a diagram `p` exactly when the
indexing simplicial set is sifted and `x` is a least upper bound of the vertices of `p`. -/
theorem isSiftedColimit_nerve_iff (p : K ⟶ nerve P) (x : P) :
    IsSiftedColimit p (nerveEquiv.symm x) ↔
      IsSifted K ∧ IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x := by
  constructor
  · rintro ⟨hK, h, rfl, hh⟩
    exact ⟨hK, ((isColimitCocone_nerve_iff h x).1 hh).2⟩
  · rintro ⟨hK, hx⟩
    exact ⟨hK, exists_isColimitCocone_nerve p x hx⟩

/-- The value of the map of nerves induced by the inclusion of `ℕ` into `ℕ` with a top
element. -/
theorem nerveMap_coe_app (k : (nerve ℕ) _⦋0⦌) :
    nerveEquiv ((nerveMap (WithTop.coe_mono (α := ℕ)).functor).app _ k) =
      ((nerveEquiv k : ℕ) : WithTop ℕ) :=
  rfl

/-- The sequence `0 ≤ 1 ≤ 2 ≤ ⋯` in `ℕ` with a top element added has the top element as a
sifted colimit. -/
theorem isSiftedColimit_nerveMap_coe_top :
    IsSiftedColimit (nerveMap (WithTop.coe_mono (α := ℕ)).functor)
      (nerveEquiv.symm (⊤ : WithTop ℕ)) := by
  rw [isSiftedColimit_nerve_iff]
  refine ⟨isSifted_nerve_of_semilatticeSup ℕ, fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
  induction b with
  | top => exact le_rfl
  | coe n =>
    have h : ((nerveEquiv (nerveEquiv.symm (n + 1) : (nerve ℕ) _⦋0⦌) : ℕ) : WithTop ℕ) ≤ n :=
      hb ⟨nerveEquiv.symm (n + 1), rfl⟩
    rw [Equiv.apply_symm_apply] at h
    have h' : n + 1 ≤ n := by exact_mod_cast h
    omega

/-- A constant diagram indexed by the nerve of `ℕ` has its value as a sifted colimit. -/
theorem isSiftedColimit_const_nerve_nat {Q : Type} [Preorder Q] (x : Q) :
    IsSiftedColimit (const (nerveEquiv.symm x) : nerve ℕ ⟶ nerve Q) (nerveEquiv.symm x) := by
  have hc : ∀ k : (nerve ℕ) _⦋0⦌,
      nerveEquiv ((const (nerveEquiv.symm x) : nerve ℕ ⟶ nerve Q).app _ k) = x := fun k ↦
    (congrArg nerveEquiv (const_app_zero (Y := nerve Q) (nerveEquiv.symm x) k)).trans
      (nerveEquiv.apply_symm_apply x)
  rw [isSiftedColimit_nerve_iff]
  refine ⟨isSifted_nerve_of_semilatticeSup ℕ, ?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (hc k).le
  · exact (hc (nerveEquiv.symm 0)).ge.trans (hb ⟨nerveEquiv.symm 0, rfl⟩)

/-- A constant diagram indexed by the nerve of the category of free `ℕ`-sets, which is sifted
and not filtered, has its value as a sifted colimit: sifted colimits are more than filtered
ones. -/
theorem isSiftedColimit_const_nerve_freeNatSet {Q : Type 1} [Preorder Q] (x : Q) :
    IsSiftedColimit (const (nerveEquiv.symm x) : nerve FreeNatSet ⟶ nerve Q) (nerveEquiv.symm x) ∧
      ¬ IsFiltered FreeNatSet := by
  refine ⟨(isSiftedColimit_nerve_iff _ x).2 ⟨CofinalSanity.isSifted_nerve_freeNatSet.1, ?_⟩,
    CofinalSanity.isSifted_nerve_freeNatSet.2⟩
  have hc : ∀ k : (nerve FreeNatSet) _⦋0⦌,
      nerveEquiv ((const (nerveEquiv.symm x) : nerve FreeNatSet ⟶ nerve Q).app _ k) = x :=
    fun k ↦ (congrArg nerveEquiv (const_app_zero (Y := nerve Q) (nerveEquiv.symm x) k)).trans
      (nerveEquiv.apply_symm_apply x)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (hc k).le
  · obtain ⟨⟨k⟩⟩ := CofinalSanity.isSifted_nerve_freeNatSet.1
    exact (hc k).ge.trans (hb ⟨k, rfl⟩)

/-- A diagram without vertices has no sifted colimit. -/
theorem not_isSiftedColimit_of_isEmpty {C : SSet.{u}} [Quasicategory C] [IsEmpty (K _⦋0⦌)]
    (p : K ⟶ C) (x : C _⦋0⦌) : ¬ IsSiftedColimit p x := fun h ↦
  h.1.1.elim fun k ↦ isEmptyElim k

/-- The least element `0` of `ℕ` is a colimit of every diagram without vertices in the nerve
of `ℕ`, but not a sifted colimit. -/
theorem exists_isColimitCocone_and_not_isSiftedColimit (K : SSet.{0}) [IsEmpty (K _⦋0⦌)]
    (p : K ⟶ nerve ℕ) :
    (∃ h : K ⊗ Δ[1] ⟶ nerve ℕ, ι₀ ≫ h = p ∧ IsColimitCocone h (nerveEquiv.symm 0)) ∧
      ¬ IsSiftedColimit p (nerveEquiv.symm 0) :=
  ⟨exists_isColimitCocone_nerve p 0
    ⟨by rintro _ ⟨k, rfl⟩; exact isEmptyElim k, fun b _ ↦ Nat.zero_le b⟩,
    not_isSiftedColimit_of_isEmpty p _⟩

/-- A diagram indexed by a discrete simplicial set with two distinct points has no sifted
colimit: coproducts are not sifted colimits. -/
theorem not_isSiftedColimit_const {C : SSet.{u}} [Quasicategory C] {A : Type u} {a b : A}
    (hab : a ≠ b) (p : (SimplicialObject.const (Type u)).obj A ⟶ C) (x : C _⦋0⦌) :
    ¬ IsSiftedColimit p x := fun h ↦
  not_isSifted_const hab h.1

/-- The span of sets with the empty set at its corner and `{true}` and `{false}` at its ends. -/
def span : WithBot (PUnit.{1} ⊕ PUnit.{1}) →o Set Bool where
  toFun x := x.recBotCoe ∅ (Sum.elim (fun _ ↦ {true}) fun _ ↦ {false})
  monotone' a b h := by
    induction a with
    | bot => exact Set.empty_subset _
    | coe x =>
      induction b with
      | bot => exact absurd h (WithBot.not_coe_le_bot _)
      | coe y =>
        rcases x with _ | _ <;> rcases y with _ | _
        · exact le_rfl
        · exact absurd (WithBot.coe_le_coe.1 h) Sum.not_inl_le_inr
        · exact absurd (WithBot.coe_le_coe.1 h) Sum.not_inr_le_inl
        · exact le_rfl

/-- The set of both truth values is the pushout of `{true}` and `{false}` over the empty set in
the nerve of the subsets of `Bool`, a colimit of connected shape, and is not a sifted
colimit. -/
theorem exists_isColimitCocone_pushout_and_not_isSiftedColimit :
    (∃ h : nerve (WithBot (PUnit.{1} ⊕ PUnit.{1})) ⊗ Δ[1] ⟶ nerve (Set Bool),
        ι₀ ≫ h = nerveMap span.monotone.functor ∧
          IsColimitCocone h (nerveEquiv.symm Set.univ)) ∧
      ¬ IsSiftedColimit (nerveMap span.monotone.functor) (nerveEquiv.symm Set.univ) := by
  refine ⟨exists_isColimitCocone_nerve _ _ ⟨fun _ _ ↦ Set.subset_univ _, fun b hb ↦ ?_⟩,
    fun h ↦ (CofinalSanity.not_isSifted_nerve_withBot_sum
      (stdSimplex.isTerminalObj₀.from _)).2 h.1⟩
  have hs (w : WithBot (PUnit.{1} ⊕ PUnit.{1})) : span w ≤ b := hb ⟨nerveEquiv.symm w, rfl⟩
  rintro (_ | _) -
  · exact hs (Sum.inr PUnit.unit : PUnit.{1} ⊕ PUnit.{1}) rfl
  · exact hs (Sum.inl PUnit.unit : PUnit.{1} ⊕ PUnit.{1}) rfl

/-- In the nerve of `ℕ` the constant diagram at `0` on the simplicial set of two-cocycles, whose
homotopy category is a sifted category, has the colimit `0`, which is not a sifted colimit:
siftedness is asked of the simplicial set and not of its homotopy category. -/
theorem exists_isColimitCocone_twoCocycles_and_not_isSiftedColimit :
    CategoryTheory.IsSifted (SSet.hoFunctor.obj (HigherCat.twoCocycles : SSet.{0})) ∧
      (∃ h : (HigherCat.twoCocycles : SSet.{0}) ⊗ Δ[1] ⟶ nerve ℕ,
        ι₀ ≫ h = const (nerveEquiv.symm 0) ∧ IsColimitCocone h (nerveEquiv.symm 0)) ∧
      ¬ IsSiftedColimit (const (nerveEquiv.symm 0) : (HigherCat.twoCocycles : SSet.{0}) ⟶ nerve ℕ)
        (nerveEquiv.symm 0) := by
  refine ⟨FoundationalLemmas.Sifted.isSifted_hoFunctor_twoCocycles,
    exists_isColimitCocone_nerve _ 0 ⟨?_, fun b _ ↦ Nat.zero_le b⟩,
    fun h ↦ FoundationalLemmas.Sifted.not_isSifted_twoCocycles h.1⟩
  rintro _ ⟨k, rfl⟩
  exact ((congrArg nerveEquiv (const_app_zero (Y := nerve ℕ) (nerveEquiv.symm 0) k)).trans
    (nerveEquiv.apply_symm_apply 0)).le

/-- In some quasi-category a sequence has a colimit in the homotopy category at a vertex that is
no sifted colimit of it: the colimit is one of quasi-categories, which sees the higher simplices
of the target. -/
theorem exists_isColimit_hoFunctor_and_not_isSiftedColimit :
    ∃ (C : SSet.{0}) (_ : Quasicategory C) (p : nerve ℕ ⟶ C) (x : C _⦋0⦌),
      IsSifted (nerve ℕ) ∧
        (∃ c : Limits.Cocone (SSet.hoFunctor.map p).toFunctor,
          c.pt = Truncated.HomotopyCategory.mk x ∧ Nonempty (Limits.IsColimit c)) ∧
        ¬ IsSiftedColimit p x :=
  FoundationalLemmas.SiftedColimit.exists_isColimit_hoFunctor_and_not_isSiftedColimit

/-- The indexing simplicial set of a sifted colimit is connected. -/
theorem isConnected_of_isSiftedColimit {C : SSet.{u}} [Quasicategory C] {p : K ⟶ C}
    {x : C _⦋0⦌} (h : IsSiftedColimit p x) : K.IsConnected :=
  isConnected_of_isSifted h.1

/-- In the nerve of a partial order a diagram has at most one sifted colimit. -/
theorem eq_of_isSiftedColimit_nerve {Q : Type u} [PartialOrder Q] (p : K ⟶ nerve Q) (x y : Q)
    (hx : IsSiftedColimit p (nerveEquiv.symm x)) (hy : IsSiftedColimit p (nerveEquiv.symm y)) :
    x = y :=
  ((isSiftedColimit_nerve_iff p x).1 hx).2.unique ((isSiftedColimit_nerve_iff p y).1 hy).2

/-- In every quasi-category two sifted colimits of one diagram are isomorphic in the homotopy
category. -/
theorem nonempty_iso_of_isSiftedColimit {C : SSet.{u}} [Quasicategory C] {p : K ⟶ C}
    {x y : C _⦋0⦌} (hx : IsSiftedColimit p x) (hy : IsSiftedColimit p y) :
    Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ≅
      Truncated.HomotopyCategory.mk y) :=
  FoundationalLemmas.SiftedColimit.nonempty_iso_of_isSiftedColimit hx hy

/-- In the nerve of a category, an object is a sifted colimit of a functor exactly when the nerve
of the shape is sifted and the object is the point of a colimit cocone in the sense of category
theory. -/
theorem isSiftedColimit_nerveMap_iff.{v, w} {J D : Type w} [Category.{v} J] [Category.{v} D]
    (F : J ⥤ D) (x : D) :
    IsSiftedColimit (nerveMap F) (nerveEquiv.symm x) ↔
      IsSifted (nerve J) ∧ ∃ c : Limits.Cocone F, c.pt = x ∧ Nonempty (Limits.IsColimit c) := by
  constructor
  · rintro ⟨hK, h, h₀, hh⟩
    obtain ⟨c, rfl, hc⟩ := exists_nerveCocone_eq h _ h₀ hh.1
    have hx : c.pt = x := nerveEquiv.symm.injective hc
    subst hx
    exact ⟨hK, c, rfl, (isColimitCocone_nerveCocone_iff c).1 hh⟩
  · rintro ⟨hK, c, rfl, hc⟩
    exact ⟨hK, nerveCocone c, ι₀_nerveCocone c, (isColimitCocone_nerveCocone_iff c).2 hc⟩

/-- In the nerve of the category of types, the constant diagram at `Bool` on free `ℕ`-sets has
`Bool` as a sifted colimit, and not the one-point type, although there are maps both ways: a
colimit is more than a least upper bound. -/
theorem isSiftedColimit_const_bool :
    IsSiftedColimit (nerveMap ((Functor.const FreeNatSet).obj Bool)) (nerveEquiv.symm Bool) ∧
      ¬ IsSiftedColimit (nerveMap ((Functor.const FreeNatSet).obj Bool))
        (nerveEquiv.symm PUnit.{1}) := by
  have hK := CofinalSanity.isSifted_nerve_freeNatSet.1
  have := InfinityCat.isSifted_of_isSifted_nerve hK
  have : IsConnected FreeNatSet := inferInstance
  have hB := Limits.isColimitConstCocone FreeNatSet Bool
  refine ⟨(isSiftedColimit_nerveMap_iff _ _).2 ⟨hK, _, rfl, ⟨hB⟩⟩, fun h ↦ ?_⟩
  obtain ⟨-, c, hc, ⟨hl⟩⟩ := (isSiftedColimit_nerveMap_iff _ _).1 h
  have e : Bool ≃ c.pt := (hB.coconePointUniqueUpToIso hl).toEquiv
  rw [hc] at e
  exact Bool.false_ne_true (e.injective (Subsingleton.elim _ _))

/-- Geometric realisations are sifted colimits: in the nerve of a category, an object is a sifted
colimit of a simplicial object exactly when it is the point of a colimit cocone of it; and the
shape is not filtered. -/
theorem isSiftedColimit_simplicialObject_iff {D : Type} [SmallCategory D]
    (F : SimplexCategoryᵒᵖ ⥤ D) (x : D) :
    (IsSiftedColimit (nerveMap F) (nerveEquiv.symm x) ↔
      ∃ c : Limits.Cocone F, c.pt = x ∧ Nonempty (Limits.IsColimit c)) ∧
    ¬ IsFiltered SimplexCategoryᵒᵖ := by
  refine ⟨(isSiftedColimit_nerveMap_iff F x).trans (and_iff_right
    FoundationalLemmas.SiftedCategory.isSifted_nerve_simplexCategory_op), fun h ↦ ?_⟩
  let f : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ (0 : Fin 2)).op
  let g : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ (1 : Fin 2)).op
  have e := congrArg (fun a : op ⦋1⦌ ⟶ IsFiltered.coeq f g ↦ a.unop.toOrderHom 0)
    (IsFiltered.coeq_condition f g)
  have e' : ∀ i : Fin 1, (SimplexCategory.δ (0 : Fin 2)).toOrderHom i ≠
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom i := by decide
  exact e' ((IsFiltered.coeqHom f g).unop.toOrderHom 0) e

end InfinityCat.SiftedColimitSanity

/-
Tests for isomorphisms in a quasi-category: an edge with an inverse edge and the two witnessing
triangles is one, identities are, and in the nerve of a category the isomorphisms are exactly
the edges of the invertible morphisms; the edge `0` of the nerve of the multiplicative monoid of
natural numbers and the edge `0 ⟶ 1` of the nerve of the ordered set `{0 < 1}` are none.  The notion agrees with the invertible edges given by
inverse edges.
-/
import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.InfinityCat.Equivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.SingleObj

namespace SSet.EdgeEquivalenceSanity

universe u

open CategoryTheory Simplicial

/-! ### Invertible edges -/

/-- The isomorphisms are the edges with an inverse edge, whether asked as one two-sided inverse
or as a left inverse and a right one. -/
theorem isEquivalence_iff_isInvertibleEdge {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (f : Edge x y) :
    (f.IsEquivalence ↔ X.IsInvertibleEdge f.edge) ∧
      (f.IsEquivalence ↔ InfinityCat.IsInvertibleEdge f) :=
  have h : f.IsEquivalence ↔ X.IsInvertibleEdge f.edge :=
    (isInvertibleEdge_iff_isIso_homMk f).symm
  ⟨h, fun hf => by
    obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk f hf
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩,
  fun ⟨_, _, ⟨s⟩, ⟨t⟩⟩ => h.2 (isInvertibleEdge_of_left_right f s t)⟩

/-! ### The witnessing triangles -/

/-- An edge `f : x ⟶ y` with an edge `g : y ⟶ x` and two triangles, one with edges `f`, `g` and
the degenerate edge at `x`, the other with edges `g`, `f` and the degenerate edge at `y`, is an
isomorphism. -/
theorem isEquivalence_of_invStruct {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    {f : Edge x y} (I : f.InvStruct) : f.IsEquivalence :=
  ⟨⟨Truncated.HomotopyCategory.homMk I.inv.toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _),
    (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)⟩⟩

/-- The degenerate edge at a vertex is an isomorphism. -/
theorem isEquivalence_id {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) :
    (Edge.id x).IsEquivalence :=
  isEquivalence_of_invStruct (Edge.InvStruct.invStructId x)

/-- The inverse edge of such a pair is an isomorphism as well. -/
theorem isEquivalence_inv {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    {f : Edge x y} (I : f.InvStruct) : I.inv.IsEquivalence :=
  isEquivalence_of_invStruct I.invStructInv

/-! ### Nerves of categories -/

/-- In the nerve of a category, an edge that is an isomorphism comes from an invertible
morphism. -/
theorem isIso_homEquiv_of_isEquivalence {C : Type u} [SmallCategory C] {x y : (nerve C) _⦋0⦌}
    {e : Edge x y} (he : e.IsEquivalence) : IsIso (nerve.homEquiv e) := by
  have h₀ : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := he
  have h := (Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve C)))).map_isIso
      (Truncated.HomotopyCategory.homMk e.toTruncated)
  have key : (Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((truncation 2).obj (nerve C)))).map (Truncated.HomotopyCategory.homMk e.toTruncated) =
        nerve.homEquiv e :=
    Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  rwa [key] at h

/-- In the nerve of a category, the edge of an invertible morphism is an isomorphism. -/
theorem isEquivalence_edgeMk_of_isIso {C : Type u} [SmallCategory C] {a b : C} (φ : a ⟶ b)
    [IsIso φ] : (nerve.edgeMk φ).IsEquivalence := by
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff φ (inv φ) (𝟙 a)).2 (IsIso.hom_inv_id φ)
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff (inv φ) φ (𝟙 b)).2 (IsIso.inv_hom_id φ)
  exact ⟨⟨Truncated.HomotopyCategory.homMk (nerve.edgeMk (inv φ)).toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk h₁.toTruncated).trans
      (by rw [nerve.edgeMk_id]; exact Truncated.HomotopyCategory.homMk_id _),
    (Truncated.HomotopyCategory.homMk_comp_homMk h₂.toTruncated).trans
      (by rw [nerve.edgeMk_id]; exact Truncated.HomotopyCategory.homMk_id _)⟩⟩

/-- In the nerve of a category the isomorphisms are exactly the edges of the invertible
morphisms. -/
theorem isEquivalence_edgeMk_iff {C : Type u} [SmallCategory C] {a b : C} (φ : a ⟶ b) :
    (nerve.edgeMk φ).IsEquivalence ↔ IsIso φ := by
  constructor
  · intro h
    have h' := isIso_homEquiv_of_isEquivalence h
    rwa [nerve.homEquiv_edgeMk] at h'
  · intro h
    exact isEquivalence_edgeMk_of_isIso φ

/-- The edge `0` of the nerve of the monoid of natural numbers under multiplication is no
isomorphism, though every edge there is a loop. -/
theorem not_isEquivalence_edgeMk_zero :
    ¬ (nerve.edgeMk (x := SingleObj.star ℕ) (y := SingleObj.star ℕ) (0 : ℕ)).IsEquivalence := by
  rw [isEquivalence_edgeMk_iff]
  rintro ⟨g, hg, -⟩
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at hg
  exact absurd hg (by simp)

/-- The edge `0 ⟶ 1` of the nerve of the ordered set `{0 < 1}` is no isomorphism: there is no
edge back. -/
theorem not_isEquivalence_edgeMk_zero_le_one :
    ¬ (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).IsEquivalence := by
  rw [isEquivalence_edgeMk_iff]
  intro h
  exact absurd (leOfHom (inv (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) (by decide)

end SSet.EdgeEquivalenceSanity

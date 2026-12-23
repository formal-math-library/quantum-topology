/-
The symmetric monoidal structure of the unoriented bordism category: disjoint union.
-/
import Canon.Bordism.CylinderCollar
import Canon.Bordism.Unoriented.Category
import Canon.Bordism.Unoriented.Gluing
import Canon.Bordism.Unoriented.Relabel
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.CollarReparam
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.Equiv
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.SumCollar
import Canon.Manifold.SumCollar
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal structure of the unoriented bordism category

The unoriented bordism category, whose objects are the closed manifolds of dimension `m` and
whose morphisms are the classes of bordisms, is symmetric monoidal: the tensor product is the
disjoint union, the unit object is the empty manifold, and the associativity, unit and symmetry
isomorphisms are the classes of the bordisms attached to the canonical diffeomorphisms
`(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)`, `∅ ⊔ X ≃ X`, `X ⊔ ∅ ≃ X` and `X ⊔ Y ≃ Y ⊔ X`.

As in the oriented case (`Canon.Bordism.Monoidal`), the structure is built from the ground: the
disjoint union of manifolds and of collared bordisms, the canonical diffeomorphisms of disjoint
unions, their behaviour under equivalence, gluing and relabelling, the disjoint union of classes,
the laws, and the two instances.

## Main definitions

* `Unoriented.BordismB.ClosedManifold.sum M N`, `Unoriented.BordismB.ClosedManifold.empty m`: the
  disjoint union of two closed manifolds and the empty manifold.
* `Unoriented.BordismB.sum W W'`: the disjoint union of two collared bordisms.
* `Unoriented.BordismB.ClosedManifold.sumCongr`, `sumAssoc`, `sumComm`, `sumEmpty`, `emptySum`:
  the canonical diffeomorphisms of disjoint unions.
* `Unoriented.BordismB.Hom.tensor f g`, `Unoriented.BordismB.Hom.ofDiffeo f`: the disjoint union
  of two classes and the class attached to a diffeomorphism.
* `Unoriented.BordismB.ClosedManifold.monoidalCategory`: the monoidal structure by disjoint union.
* `Unoriented.BordismB.ClosedManifold.symmetricCategory`: its symmetric braiding.

## Main results

* `Unoriented.BordismB.Equiv.sum`, `Unoriented.BordismB.IsGluing.sum`: disjoint union respects
  equivalence and gluing.
* `Unoriented.BordismB.Hom.tensor_comp_tensor`: the interchange law.
* `Unoriented.BordismB.Hom.ofDiffeo_tensor_ofDiffeo`,
  `Unoriented.BordismB.ClosedManifold.ofDiffeo_comp`: the classes of diffeomorphisms are closed
  under disjoint union and composition, so the coherence laws are checked on points.
-/

namespace Unoriented

noncomputable section

section Objects

/-! ### Disjoint unions of manifolds and of bordisms -/

open scoped Manifold ContDiff

namespace BordismB

namespace ClosedManifold

variable {m : ℕ}

/-- The disjoint union `M ⊔ N` of two closed manifolds of the same dimension. -/
def sum (M N : ClosedManifold m) : ClosedManifold m where
  carrier := M.carrier ⊕ N.carrier

/-- The empty set as a closed manifold of dimension `m`: the unit object for the disjoint
union. -/
def empty (m : ℕ) : ClosedManifold m :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) Empty := ChartedSpace.empty _ _
  { carrier := Empty }

instance (m : ℕ) : IsEmpty (empty m).carrier := inferInstanceAs (IsEmpty Empty)

end ClosedManifold

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- The disjoint union of two collared bordisms `W : M → N` and `W' : M' → N'`, a bordism from
`M ⊔ M'` to `N ⊔ N'`: the disjoint union of the underlying manifolds, with the disjoint unions
of the incoming and of the outgoing collars. -/
def sum (W : BordismB M N) (W' : BordismB M' N') : BordismB (M.sum M') (N.sum N') where
  carrier := W.carrier ⊕ W'.carrier
  inCollar := Manifold.sumCollar W.inCollar W'.inCollar
  outCollar := Manifold.sumCollar W.outCollar W'.outCollar
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      (Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_inCollar
          W'.isLocalDiffeomorph_inCollar)
      (Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_outCollar
          W'.isLocalDiffeomorph_outCollar)
  injective_collar := Manifold.injective_elimCollar
      (Manifold.injective_sumCollar W.injective_inCollar W'.injective_inCollar)
      (Manifold.injective_sumCollar W.injective_outCollar W'.injective_outCollar)
      (Manifold.disjoint_range_sumCollar _ _ W.disjoint_range W'.disjoint_range)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (Manifold.boundary_sum_eq (s := {t : EuclideanHalfSpace 1 | t.1 0 = 0}) W.boundary_eq
          W'.boundary_eq)

end BordismB

end Objects

section Diffeomorphisms

/-! ### Canonical diffeomorphisms of disjoint unions -/

open scoped Manifold ContDiff

namespace BordismB

namespace ClosedManifold

variable {m : ℕ}

/-- The disjoint union `f ⊔ g : M ⊔ M' ≃ N ⊔ N'` of two diffeomorphisms `f : M ≃ N` and
`g : M' ≃ N'` of closed manifolds. -/
def sumCongr {M N M' N' : ClosedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (M.sum M').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (N.sum N').carrier :=
  Diffeomorph.sumCongr f g

/-- The associativity diffeomorphism `(M ⊔ M') ⊔ M'' ≃ M ⊔ (M' ⊔ M'')` of disjoint unions of
closed manifolds. -/
def sumAssoc (M M' M'' : ClosedManifold m) :
    ((M.sum M').sum M'').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.sum (M'.sum M'')).carrier :=
  Diffeomorph.sumAssoc (𝓡 m) M.carrier ∞ M'.carrier M''.carrier

/-- The diffeomorphism `M ⊔ M' ≃ M' ⊔ M` exchanging the two summands of a disjoint union of
closed manifolds. -/
def sumComm (M M' : ClosedManifold m) :
    (M.sum M').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M'.sum M).carrier :=
  Diffeomorph.sumComm (𝓡 m) M.carrier ∞ M'.carrier

/-- The right unit diffeomorphism `M ⊔ ∅ ≃ M` of the disjoint union of closed
manifolds. -/
def sumEmpty (M : ClosedManifold m) :
    (M.sum (empty m)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier :=
  Diffeomorph.sumEmpty (𝓡 m) M.carrier ∞

/-- The left unit diffeomorphism `∅ ⊔ M ≃ M` of the disjoint union of closed
manifolds. -/
def emptySum (M : ClosedManifold m) :
    ((empty m).sum M).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier :=
  Diffeomorph.emptySum (𝓡 m) M.carrier (empty m).carrier ∞

end ClosedManifold

end BordismB

end Diffeomorphisms

section EquivSum

/-! ### Disjoint unions of equivalent bordisms

The disjoint union of collared bordisms respects the equivalence of bordisms, so it descends to
bordism classes.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- Disjoint unions of equivalent bordisms are equivalent: the disjoint union of the two
diffeomorphisms respects the collars near the boundary. -/
theorem Equiv.sum {W V : BordismB M N} {W' V' : BordismB M' N'} (h : W.Equiv V)
    (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') := by
  obtain ⟨ψ, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩⟩ := h
  obtain ⟨ψ', ⟨ε₁', hε₁', hin'⟩, ⟨ε₂', hε₂', hout'⟩⟩ := h'
  refine ⟨Diffeomorph.sumCongr ψ ψ',
    ⟨min ε₁ ε₁', lt_min hε₁ hε₁', ?_⟩, ⟨min ε₂ ε₂', lt_min hε₂ hε₂', ?_⟩⟩
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hout (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))

end BordismB

end EquivSum

section GluingSum

/-! ### Disjoint unions of gluings

The disjoint union of a gluing of `W₁` and `W₂` and a gluing of `W₁'` and `W₂'` is a gluing of
`W₁ ⊔ W₁'` and `W₂ ⊔ W₂'`.  This is the interchange law between composition and disjoint union
of bordisms, at the level of representatives.

## Main results

* `Unoriented.BordismB.bicollar_sum`: the bicollar of a disjoint union is the disjoint union of the
  bicollars.
* `Unoriented.BordismB.IsGluing.sum`: the disjoint union of two gluings is a gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace BordismB

variable {m : ℕ} {M N P M' N' P' : ClosedManifold m}

/-- The bicollar of a disjoint union of two pairs of bordisms is the disjoint union of the two
bicollars. -/
theorem bicollar_sum (W₁ : BordismB M N) (W₂ : BordismB N P) (W₁' : BordismB M' N')
    (W₂' : BordismB N' P') {X X' : Type*} (j₁ : W₁.carrier → X) (j₂ : W₂.carrier → X)
    (j₁' : W₁'.carrier → X') (j₂' : W₂'.carrier → X') :
    bicollar (W₁.sum W₁') (W₂.sum W₂') (Sum.map j₁ j₁') (Sum.map j₂ j₂') =
      Manifold.sumCollar (bicollar W₁ W₂ j₁ j₂) (bicollar W₁' W₂' j₁' j₂') := by
  funext p
  obtain ⟨s, y⟩ := p
  rcases y with y | y
  · change _ = Sum.inl (bicollar W₁ W₂ j₁ j₂ (s, y))
    unfold bicollar
    split_ifs <;> rfl
  · change _ = Sum.inr (bicollar W₁' W₂' j₁' j₂' (s, y))
    unfold bicollar
    split_ifs <;> rfl

/-- The interchange law: the disjoint union of two gluings is a gluing of the disjoint unions. -/
theorem IsGluing.sum {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {W₁' : BordismB M' N'} {W₂' : BordismB N' P'} {X' : BordismB M' P'}
    {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁' W₂' X' j₁' j₂') :
    IsGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  have hL : ∀ a, Sum.inl a ∉ (W₁.sum W₁').outCollar '' {p | p.1.1 0 = 0} →
      a ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun a ha hy => by
    obtain ⟨⟨t, y⟩, ht, hy⟩ := hy
    exact ha ⟨(t, Sum.inl y), ht, congrArg Sum.inl hy⟩
  have hL' : ∀ a, Sum.inr a ∉ (W₁.sum W₁').outCollar '' {p | p.1.1 0 = 0} →
      a ∉ W₁'.outCollar '' {p | p.1.1 0 = 0} := fun a ha hy => by
    obtain ⟨⟨t, y⟩, ht, hy⟩ := hy
    exact ha ⟨(t, Sum.inr y), ht, congrArg Sum.inr hy⟩
  have hR : ∀ a, Sum.inl a ∉ (W₂.sum W₂').inCollar '' {p | p.1.1 0 = 0} →
      a ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun a ha hy => by
    obtain ⟨⟨t, y⟩, ht, hy⟩ := hy
    exact ha ⟨(t, Sum.inl y), ht, congrArg Sum.inl hy⟩
  have hR' : ∀ a, Sum.inr a ∉ (W₂.sum W₂').inCollar '' {p | p.1.1 0 = 0} →
      a ∉ W₂'.inCollar '' {p | p.1.1 0 = 0} := fun a ha hy => by
    obtain ⟨⟨t, y⟩, ht, hy⟩ := hy
    exact ha ⟨(t, Sum.inr y), ht, congrArg Sum.inr hy⟩
  refine IsGluing.mk (h.continuous_left.sumMap h'.continuous_left)
    (h.continuous_right.sumMap h'.continuous_right)
    (Sum.map_injective.2 ⟨h.injective_left, h'.injective_left⟩)
    (Sum.map_injective.2 ⟨h.injective_right, h'.injective_right⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Set.eq_univ_of_forall ?_
    rintro (x | x)
    · have hx : x ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ x
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨Sum.inl w, rfl⟩
      · exact Or.inr ⟨Sum.inl w, rfl⟩
    · have hx : x ∈ range j₁' ∪ range j₂' := h'.range_union ▸ mem_univ x
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨Sum.inr w, rfl⟩
      · exact Or.inr ⟨Sum.inr w, rfl⟩
  · rintro (a | a) (b | b)
    · constructor
      · intro hab
        obtain ⟨y, rfl, rfl⟩ := (h.eq_iff a b).1 (Sum.inl_injective hab)
        exact ⟨Sum.inl y, rfl, rfl⟩
      · rintro ⟨y | y, h1, h2⟩
        · exact congrArg Sum.inl
            ((h.eq_iff a b).2 ⟨y, Sum.inl_injective h1, Sum.inl_injective h2⟩)
        · exact absurd h1 Sum.inl_ne_inr
    · constructor
      · intro hab
        exact absurd hab Sum.inl_ne_inr
      · rintro ⟨y | y, h1, h2⟩
        · exact absurd h2 Sum.inr_ne_inl
        · exact absurd h1 Sum.inl_ne_inr
    · constructor
      · intro hab
        exact absurd hab Sum.inr_ne_inl
      · rintro ⟨y | y, h1, h2⟩
        · exact absurd h1 Sum.inr_ne_inl
        · exact absurd h2 Sum.inl_ne_inr
    · constructor
      · intro hab
        obtain ⟨y, rfl, rfl⟩ := (h'.eq_iff a b).1 (Sum.inr_injective hab)
        exact ⟨Sum.inr y, rfl, rfl⟩
      · rintro ⟨y | y, h1, h2⟩
        · exact absurd h1 Sum.inr_ne_inl
        · exact congrArg Sum.inr
            ((h'.eq_iff a b).2 ⟨y, Sum.inr_injective h1, Sum.inr_injective h2⟩)
  · rintro (a | a) ha
    · exact isLocalDiffeomorphAt_sumMap_inl_iff.2
        (h.isLocalDiffeomorphAt_left a (hL a ha))
    · exact isLocalDiffeomorphAt_sumMap_inr_iff.2
        (h'.isLocalDiffeomorphAt_left a (hL' a ha))
  · rintro (a | a) ha
    · exact isLocalDiffeomorphAt_sumMap_inl_iff.2
        (h.isLocalDiffeomorphAt_right a (hR a ha))
    · exact isLocalDiffeomorphAt_sumMap_inr_iff.2
        (h'.isLocalDiffeomorphAt_right a (hR' a ha))
  · intro y
    have key : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (Manifold.sumCollar (bicollar W₁ W₂ j₁ j₂) (bicollar W₁' W₂' j₁' j₂')) (0, y) := by
      rcases y with y | y
      · exact Manifold.isLocalDiffeomorphAt_sumCollar_inl (h.isLocalDiffeomorphAt_bicollar y)
      · exact Manifold.isLocalDiffeomorphAt_sumCollar_inr (h'.isLocalDiffeomorphAt_bicollar y)
    exact (bicollar_sum W₁ W₂ W₁' W₂' j₁ j₂ j₁' j₂').symm ▸ key
  · obtain ⟨ε, hε, hin⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hin'⟩ := h'.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))
  · obtain ⟨ε, hε, hout⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hout'⟩ := h'.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hout (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))

end BordismB

end GluingSum

section RelabelSum

/-! ### Relabelling and disjoint unions

The disjoint union of bordisms is compatible with relabelling the ends, and it is associative,
commutative and unital up to relabelling along the canonical diffeomorphisms of the ends.  These
are the naturality squares of the symmetric monoidal structure of the bordism category, at the
level of representatives: each is an equivalence between a bordism relabelled at its outgoing end
and another relabelled at its incoming end.

## Main results

* `Unoriented.BordismB.Equiv.of_forall`: a diffeomorphism commuting with the collars everywhere is an
  equivalence.
* `Unoriented.BordismB.relabelOut_sum_equiv`: relabelling the outgoing ends commutes with disjoint
  unions.
* `Unoriented.BordismB.sum_assoc_equiv`, `Unoriented.BordismB.sum_comm_equiv`,
  `Unoriented.BordismB.sum_empty_equiv`, `Unoriented.BordismB.empty_sum_equiv`: associativity,
  commutativity and the unit laws.
-/

open scoped Manifold ContDiff

namespace BordismB

open ClosedManifold

variable {m : ℕ} {M N M' N' M'' N'' P P' : ClosedManifold m}

/-- A diffeomorphism of bordisms which commutes with both collars everywhere gives an
equivalence of bordisms. -/
theorem Equiv.of_forall {W W' : BordismB M N}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hin : ∀ p, ψ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, ψ (W.outCollar p) = W'.outCollar p) : W.Equiv W' :=
  ⟨ψ, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => hout p⟩⟩

/-- Relabelling the outgoing ends of two bordisms and then taking the disjoint union is the same
as relabelling the outgoing end of the disjoint union along the disjoint union of the two
diffeomorphisms. -/
theorem relabelOut_sum_equiv (W : BordismB M N) (W' : BordismB M' N')
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (g' : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier) :
    ((W.relabelOut g).sum (W'.relabelOut g')).Equiv
      ((W.sum W').relabelOut (sumCongr g g')) := by
  refine Equiv.of_forall (Diffeomorph.refl _ _ _)
    (fun p => rfl) ?_
  rintro ⟨t, y | y⟩ <;> rfl

/-- Naturality of the associativity of disjoint unions, on representatives: the bordisms
`(W ⊔ W') ⊔ W''` and `W ⊔ (W' ⊔ W'')` correspond under the associativity diffeomorphisms of
their ends. -/
theorem sum_assoc_equiv (W : BordismB M N) (W' : BordismB M' N') (W'' : BordismB M'' N'') :
    (((W.sum W').sum W'').relabelOut (sumAssoc N N' N'')).Equiv
      ((W.sum (W'.sum W'')).relabelIn (sumAssoc M M' M'')) := by
  refine Equiv.of_forall
    (Diffeomorph.sumAssoc (𝓡∂ (m + 1)) W.carrier ∞ W'.carrier W''.carrier) ?_ ?_
  · rintro ⟨t, (x | x) | x⟩ <;> rfl
  · rintro ⟨t, y | y | y⟩ <;> rfl

/-- Naturality of the symmetry of disjoint unions, on representatives: the bordisms `W ⊔ W'`
and `W' ⊔ W` correspond under the exchange diffeomorphisms of their ends. -/
theorem sum_comm_equiv (W : BordismB M N) (W' : BordismB M' N') :
    ((W.sum W').relabelOut (sumComm N N')).Equiv
      ((W'.sum W).relabelIn (sumComm M M')) := by
  refine Equiv.of_forall (Diffeomorph.sumComm (𝓡∂ (m + 1)) W.carrier ∞ W'.carrier) ?_ ?_
  · rintro ⟨t, x | x⟩ <;> rfl
  · rintro ⟨t, y | y⟩ <;> rfl

/-- Naturality of the right unit of disjoint unions, on representatives: for a bordism `E` of
the empty manifold with no points, the bordisms `W ⊔ E` and `W` correspond under the unit
diffeomorphisms of their ends. -/
theorem sum_empty_equiv (W : BordismB M N) (E : BordismB (empty m) (empty m))
    [IsEmpty E.carrier] :
    ((W.sum E).relabelOut (sumEmpty N)).Equiv
      (W.relabelIn (sumEmpty M)) := by
  refine Equiv.of_forall (Diffeomorph.sumEmpty (𝓡∂ (m + 1)) W.carrier ∞) ?_ ?_
  · rintro ⟨t, x | x⟩
    · rfl
    · exact isEmptyElim x
  · rintro ⟨t, y⟩
    rfl

/-- Naturality of the left unit of disjoint unions, on representatives: for a bordism `E` of
the empty manifold with no points, the bordisms `E ⊔ W` and `W` correspond under the unit
diffeomorphisms of their ends. -/
theorem empty_sum_equiv (W : BordismB M N) (E : BordismB (empty m) (empty m))
    [IsEmpty E.carrier] :
    ((E.sum W).relabelOut (emptySum N)).Equiv
      (W.relabelIn (emptySum M)) := by
  refine Equiv.of_forall (Diffeomorph.emptySum (𝓡∂ (m + 1)) W.carrier E.carrier ∞) ?_ ?_
  · rintro ⟨t, x | x⟩
    · exact isEmptyElim x
    · rfl
  · rintro ⟨t, y⟩
    rfl

end BordismB

end RelabelSum

section CylinderSum

/-! ### Disjoint unions of cylinders

A bordism `C` from `M` to itself is recognised as a cylinder by a diffeomorphism from `C` onto
`[0, 1] × M` which carries the collars of `C` to the standard collars
`BordismB.cylinderInCollar` and `BordismB.cylinderOutCollar`.  The disjoint union of two such
bordisms is recognised as a cylinder over the disjoint union of the two manifolds, through the
distributivity `[0, 1] × M ⊔ [0, 1] × M' ≃ [0, 1] × (M ⊔ M')`.  This is what makes the disjoint
union of two identity bordism classes an identity.
-/

open scoped Manifold ContDiff
open _root_.BordismB

namespace BordismB

variable {m : ℕ} {M M' : ClosedManifold m}

/-- The disjoint union of two cylinders is a cylinder: if `C` and `C'` are diffeomorphic to
`[0, 1] × M` and `[0, 1] × M'` compatibly with the standard collars, then `C ⊔ C'` is
diffeomorphic to `[0, 1] × (M ⊔ M')` compatibly with the standard collars. -/
theorem exists_cylinderDiffeo_sum {C : BordismB M M} {C' : BordismB M' M'}
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Set.Icc (0 : ℝ) 1 × M.carrier))
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar M.carrier p)
    (e' : C'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Set.Icc (0 : ℝ) 1 × M'.carrier))
    (hin' : ∀ p, e' (C'.inCollar p) = cylinderInCollar M'.carrier p)
    (hout' : ∀ p, e' (C'.outCollar p) = cylinderOutCollar M'.carrier p) :
    ∃ e'' : (C.sum C').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯
        (Set.Icc (0 : ℝ) 1 × (M.sum M').carrier),
      (∀ p, e'' ((C.sum C').inCollar p) = cylinderInCollar (M.sum M').carrier p) ∧
      ∀ p, e'' ((C.sum C').outCollar p) = cylinderOutCollar (M.sum M').carrier p := by
  let d := (Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier M'.carrier (Set.Icc (0 : ℝ) 1)
    ∞).symm
  refine ⟨(Diffeomorph.sumCongrModel e e').trans d, ?_, ?_⟩
  · rintro ⟨t, x | x⟩
    · change d (Sum.inl (e (C.inCollar (t, x)))) = _
      rw [hin]
      rfl
    · change d (Sum.inr (e' (C'.inCollar (t, x)))) = _
      rw [hin']
      rfl
  · rintro ⟨t, x | x⟩
    · change d (Sum.inl (e (C.outCollar (t, x)))) = _
      rw [hout]
      rfl
    · change d (Sum.inr (e' (C'.outCollar (t, x)))) = _
      rw [hout']
      rfl

end BordismB

end CylinderSum

section OfDiffeoSum

/-! ### Disjoint unions of cylinders and of mapping cylinders

The disjoint union of the cylinders over `M` and `M'` is equivalent to the cylinder over the
disjoint union `M ⊔ M'`, and the disjoint union of the bordisms attached to two diffeomorphisms
is equivalent to the bordism attached to their disjoint union.  In the bordism category these say
that the disjoint union of two identities is an identity, and that the disjoint union of the
morphisms induced by two diffeomorphisms is induced by the disjoint union of the
diffeomorphisms.

## Main results

* `Unoriented.BordismB.cylinder_sum_equiv`: `[0, 1] × M ⊔ [0, 1] × M'` is equivalent to
  `[0, 1] × (M ⊔ M')`.
* `Unoriented.BordismB.ofDiffeo_sum_equiv`: the disjoint union of the bordisms attached to `f` and
  `g` is equivalent to the bordism attached to `f ⊔ g`.
* `Unoriented.BordismB.isEmpty_cylinder_empty`: the cylinder over the empty manifold is empty.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- The disjoint union of the cylinders over `M` and `M'` is equivalent to the cylinder over the
disjoint union of `M` and `M'`. -/
theorem cylinder_sum_equiv (M M' : ClosedManifold m) :
    ((cylinder M).sum (cylinder M')).Equiv (cylinder (M.sum M')) := by
  obtain ⟨e, hin, hout⟩ := exists_cylinderDiffeo_sum (cylinderDiffeomorph M) (fun _ => rfl)
    (fun _ => rfl) (cylinderDiffeomorph M') (fun _ => rfl) (fun _ => rfl)
  exact equiv_cylinder_of_diffeomorph _ e hin hout

/-- The disjoint union of the bordisms attached to two diffeomorphisms `f : M ≃ N` and
`g : M' ≃ N'` is equivalent to the bordism attached to their disjoint union
`M ⊔ M' ≃ N ⊔ N'`. -/
theorem ofDiffeo_sum_equiv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    ((ofDiffeo f).sum (ofDiffeo g)).Equiv (ofDiffeo (ClosedManifold.sumCongr f g)) :=
  (relabelOut_sum_equiv (cylinder M) (cylinder M') f g).trans
    ((cylinder_sum_equiv M M').relabelOut _)

/-- The cylinder over the empty manifold is empty. -/
theorem isEmpty_cylinder_empty (m : ℕ) :
    IsEmpty (cylinder (ClosedManifold.empty m)).carrier :=
  Function.isEmpty (cylinderDiffeomorph (ClosedManifold.empty m))

end BordismB

end OfDiffeoSum

section Classes

/-! ### Disjoint union of classes -/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- The disjoint union of two classes of bordisms: the class of the disjoint union of any two
representatives.  It does not depend on the representatives, since disjoint unions of equivalent
bordisms are equivalent. -/
def Hom.tensor (f : Hom M N) (g : Hom M' N') : Hom (M.sum M') (N.sum N') :=
  Quotient.map₂ BordismB.sum (fun _ _ h _ _ h' => Equiv.sum h h') f g

/-- The class of the bordism attached to a diffeomorphism `f : M ≃ N`: the cylinder over `M`
whose outgoing end is parametrised by `N` through `f`. -/
def Hom.ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) : Hom M N :=
  Hom.mk (BordismB.ofDiffeo f)

end BordismB

end Classes

section Laws

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N P M' N' P' M'' N'' : ClosedManifold m}

namespace Hom

/-! ### Disjoint union of classes -/

/-- The disjoint union of the classes of two bordisms is the class of their disjoint union. -/
theorem mk_tensor_mk (W : BordismB M N) (W' : BordismB M' N') :
    (mk W).tensor (mk W') = mk (W.sum W') :=
  rfl

/-- The interchange law: the composite of two disjoint unions is the disjoint union of the
composites. -/
theorem tensor_comp_tensor (f : Hom M N) (g : Hom N P) (f' : Hom M' N') (g' : Hom N' P') :
    (f.tensor f').comp (g.tensor g') = (f.comp g).tensor (f'.comp g') := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₁', rfl⟩ := f'.exists_rep
  obtain ⟨W₂', rfl⟩ := g'.exists_rep
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  obtain ⟨X', j₁', j₂', h'⟩ := exists_isGluing W₁' W₂'
  rw [mk_comp_mk_eq_of_isGluing h, mk_comp_mk_eq_of_isGluing h', mk_tensor_mk, mk_tensor_mk,
    mk_tensor_mk]
  exact mk_comp_mk_eq_of_isGluing (h.sum h')

/-- The disjoint union of two identities is the identity. -/
theorem id_tensor_id (M M' : ClosedManifold m) :
    (Hom.id M).tensor (Hom.id M') = Hom.id (M.sum M') :=
  mk_eq_mk_iff.2 (cylinder_sum_equiv M M')

/-! ### Classes attached to diffeomorphisms -/

/-- The classes attached to two diffeomorphisms with the same values are equal. -/
theorem ofDiffeo_congr {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (h : ∀ x, f x = g x) : ofDiffeo f = ofDiffeo g := by
  have hfg : f = g := Diffeomorph.ext h
  subst hfg
  rfl

/-- The class attached to the identity diffeomorphism is the identity. -/
theorem ofDiffeo_refl (M : ClosedManifold m) :
    ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) = Hom.id M :=
  rfl

/-- Composing the class of a bordism with the class attached to a diffeomorphism of its target
relabels the outgoing end. -/
theorem mk_comp_ofDiffeo (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) :
    (mk W).comp (ofDiffeo g) = mk (W.relabelOut g) :=
  mk_comp_mk_ofDiffeo g W

/-- Composing the class attached to a diffeomorphism onto the source of a bordism with the class
of the bordism relabels the incoming end. -/
theorem ofDiffeo_comp_mk (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (ofDiffeo f).comp (mk W) = mk (W.relabelIn f) :=
  mk_ofDiffeo_comp_mk f W

/-- The classes attached to two composable diffeomorphisms compose to the class attached to the
composite. -/
theorem ofDiffeo_comp_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
 (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) :
    (ofDiffeo f).comp (ofDiffeo g) = ofDiffeo (f.trans g) :=
  mk_comp_ofDiffeo (BordismB.ofDiffeo f) g

/-- Naturality of the classes attached to diffeomorphisms: if `W` relabelled on the outgoing
side along `g` is equivalent to `W'` relabelled on the incoming side along `f`, then the square
formed by the classes of `W`, `W'`, `f` and `g` commutes. -/
theorem mk_comp_ofDiffeo_eq {W : BordismB M N} {W' : BordismB M' N'}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier}
    {g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier}
    (h : (W.relabelOut g).Equiv (W'.relabelIn f)) :
    (mk W).comp (ofDiffeo g) = (ofDiffeo f).comp (mk W') := by
  rw [mk_comp_ofDiffeo, ofDiffeo_comp_mk]
  exact mk_eq_mk_iff.2 h

/-- The disjoint union of the classes attached to two diffeomorphisms is the class attached to
the disjoint union of the diffeomorphisms. -/
theorem ofDiffeo_tensor_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
 (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (ofDiffeo f).tensor (ofDiffeo g) =
      ofDiffeo (ClosedManifold.sumCongr f g) :=
  mk_eq_mk_iff.2 (ofDiffeo_sum_equiv f g)

/-! ### Naturality of the structure isomorphisms -/

open ClosedManifold

/-- Naturality of the associativity isomorphism of the disjoint union. -/
theorem tensor_comp_associator (f : Hom M N) (g : Hom M' N') (h : Hom M'' N'') :
    ((f.tensor g).tensor h).comp (ofDiffeo (sumAssoc N N' N'')) =
      (ofDiffeo (sumAssoc M M' M'')).comp
        (f.tensor (g.tensor h)) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  obtain ⟨W'', rfl⟩ := h.exists_rep
  exact mk_comp_ofDiffeo_eq (sum_assoc_equiv W W' W'')

/-- Naturality of the symmetry isomorphism of the disjoint union. -/
theorem tensor_comp_braiding (f : Hom M N) (g : Hom M' N') :
    (f.tensor g).comp (ofDiffeo (sumComm N N')) =
      (ofDiffeo (sumComm M M')).comp (g.tensor f) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact mk_comp_ofDiffeo_eq (sum_comm_equiv W W')

/-- Naturality of the right unit isomorphism of the disjoint union. -/
theorem tensor_comp_rightUnitor (f : Hom M N) :
    (f.tensor (Hom.id (empty m))).comp (ofDiffeo (sumEmpty N)) =
      (ofDiffeo (sumEmpty M)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  have := isEmpty_cylinder_empty m
  exact mk_comp_ofDiffeo_eq (sum_empty_equiv W (cylinder (empty m)))

/-- Naturality of the left unit isomorphism of the disjoint union. -/
theorem tensor_comp_leftUnitor (f : Hom M N) :
    ((Hom.id (empty m)).tensor f).comp (ofDiffeo (emptySum N)) =
      (ofDiffeo (emptySum M)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  have := isEmpty_cylinder_empty m
  exact mk_comp_ofDiffeo_eq (empty_sum_equiv W (cylinder (empty m)))

/-! ### The classes of diffeomorphisms are not all identities -/

/-- The classes attached to two diffeomorphisms `f, g : M ≃ N` are equal only if `f` and `g`
carry every point into the same connected component of `N`. -/
theorem apply_mem_connectedComponent_of_ofDiffeo_eq
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (h : ofDiffeo f = ofDiffeo g) (x : M.carrier) :
    f x ∈ connectedComponent (g x) :=
  BordismB.apply_mem_connectedComponent_of_ofDiffeo_equiv (mk_eq_mk_iff.1 h) x

/-- The class attached to the exchange of the two copies of a nonempty manifold `M` in `M ⊔ M`
is not the identity. -/
theorem ofDiffeo_sumComm_ne_id (M : ClosedManifold m) [Nonempty M.carrier] :
    ofDiffeo (sumComm M M) ≠ Hom.id (M.sum M) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  have h1 := apply_mem_connectedComponent_of_ofDiffeo_eq
    (h.trans (ofDiffeo_refl (M.sum M)).symm) (Sum.inl x)
  have h2 : connectedComponent (Sum.inl x : M.carrier ⊕ M.carrier) ⊆ Set.range Sum.inl :=
    (IsClopen.connectedComponent_subset ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := h2 h1
  exact Sum.inl_ne_inr hy

end Hom

end BordismB

end Laws

section Instances

/-! ### The monoidal structure and its symmetry -/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace BordismB

namespace ClosedManifold

variable {m : ℕ}

/-- The isomorphism of the bordism category attached to a diffeomorphism `f : M ≃ N`: the class
of the bordism attached to `f`, with inverse the class of the bordism attached to the inverse of
`f`. -/
def isoOfDiffeo {M N : ClosedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) : M ≅ N where
  hom := Hom.mk (ofDiffeo f)
  inv := Hom.mk (ofDiffeo f.symm)
  hom_inv_id := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f
  inv_hom_id := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f.symm

/-- The isomorphism attached to a diffeomorphism `f` is, in its forward direction, the class of
the bordism attached to `f`. -/
theorem isoOfDiffeo_hom {M N : ClosedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    (isoOfDiffeo f).hom = Hom.ofDiffeo f :=
  rfl

/-- The inverse of the isomorphism attached to a diffeomorphism `f` is the class of the bordism
attached to the inverse of `f`. -/
theorem isoOfDiffeo_inv {M N : ClosedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    (isoOfDiffeo f).inv = Hom.ofDiffeo f.symm :=
  rfl

/-- The identity of `M` is the class attached to the identity diffeomorphism. -/
theorem id_eq_ofDiffeo (M : ClosedManifold m) :
    𝟙 M = Hom.ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) :=
  rfl

/-- The classes attached to two diffeomorphisms compose to the class attached to their
composite. -/
theorem ofDiffeo_comp {M N P : ClosedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) :
    @CategoryStruct.comp (ClosedManifold m) _ M N P (Hom.ofDiffeo f) (Hom.ofDiffeo g) =
      Hom.ofDiffeo (f.trans g) :=
  Hom.ofDiffeo_comp_ofDiffeo f g

/-- The interchange law, for composition in the bordism category. -/
theorem tensor_comp {M N P M' N' P' : ClosedManifold m} (f : M ⟶ N) (g : N ⟶ P) (f' : M' ⟶ N')
    (g' : N' ⟶ P') :
    @CategoryStruct.comp (ClosedManifold m) _ (M.sum M') (N.sum N') (P.sum P')
        (Hom.tensor f f') (Hom.tensor g g') =
      Hom.tensor (f ≫ g) (f' ≫ g') :=
  Hom.tensor_comp_tensor f g f' g'

/-- The monoidal structure of the unoriented bordism category by disjoint union.  The tensor
product of two objects is their disjoint union, the tensor product of two morphisms is the class
of the disjoint union of two bordisms representing them, and the unit object is the empty
manifold.  The associativity and unit isomorphisms are the isomorphisms of the bordism category
which the cylinder construction attaches to the canonical diffeomorphisms
`(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)`, `∅ ⊔ X ≃ X` and `X ⊔ ∅ ≃ X`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.66
Convention: objects have dimension `m`, the source's `n` being `m + 1`; the associativity and unit isomorphisms of the disjoint union are the classes of the mapping cylinders of the canonical diffeomorphisms; the symmetry is the instance `symmetricCategory`. -/
instance monoidalCategory : MonoidalCategory (ClosedManifold m) where
  tensorObj M N := M.sum N
  whiskerLeft M _ _ f := Hom.tensor (𝟙 M) f
  whiskerRight f M := Hom.tensor f (𝟙 M)
  tensorHom f g := Hom.tensor f g
  tensorUnit := empty m
  associator X Y Z := isoOfDiffeo (sumAssoc X Y Z)
  leftUnitor X := isoOfDiffeo (emptySum X)
  rightUnitor X := isoOfDiffeo (sumEmpty X)
  tensorHom_def _ _ := by simp only [tensor_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id _ _ := Hom.id_tensor_id _ _
  tensorHom_comp_tensorHom _ _ _ _ := Hom.tensor_comp_tensor _ _ _ _
  whiskerLeft_id _ _ := Hom.id_tensor_id _ _
  id_whiskerRight _ _ := Hom.id_tensor_id _ _
  associator_naturality f₁ f₂ f₃ := by
    simp only [isoOfDiffeo_hom]
    exact Hom.tensor_comp_associator f₁ f₂ f₃
  leftUnitor_naturality f := by
    simp only [isoOfDiffeo_hom]
    exact Hom.tensor_comp_leftUnitor f
  rightUnitor_naturality f := by
    simp only [isoOfDiffeo_hom]
    exact Hom.tensor_comp_rightUnitor f
  pentagon _ _ _ _ := by
    simp only [isoOfDiffeo_hom, id_eq_ofDiffeo, Hom.ofDiffeo_tensor_ofDiffeo, ofDiffeo_comp]
    refine Hom.ofDiffeo_congr fun x => ?_
    repeat' (first | rfl | rcases x with x | x)
  triangle _ _ := by
    simp only [isoOfDiffeo_hom, id_eq_ofDiffeo, Hom.ofDiffeo_tensor_ofDiffeo, ofDiffeo_comp]
    refine Hom.ofDiffeo_congr fun x => ?_
    repeat' (first | rfl | exact isEmptyElim x | rcases x with x | x)

/-- The symmetric braiding of the unoriented bordism category.  The braiding of `X` and `Y` is
the isomorphism `X ⊔ Y ≅ Y ⊔ X` of the bordism category which the cylinder construction attaches
to the canonical diffeomorphism exchanging the two summands.  It is natural in `X` and `Y`, it
satisfies the two hexagon identities, and the braiding of `Y` and `X` is its inverse.

See more: calaque-scheimbauer-infinity-n-cobordisms p.66
Convention: objects have dimension `m`, the source's `n` being `m + 1`; the symmetry is taken for the monoidal structure `monoidalCategory`, the disjoint union, and is the class of the mapping cylinder of the exchange of the two summands. -/
instance symmetricCategory : SymmetricCategory (ClosedManifold m) where
  braiding X Y := (isoOfDiffeo (sumComm X Y) : X ⊗ Y ≅ Y ⊗ X)
  braiding_naturality_right _ _ _ _ := by
    simp only [isoOfDiffeo_hom]
    exact Hom.tensor_comp_braiding _ _
  braiding_naturality_left _ _ := by
    simp only [isoOfDiffeo_hom]
    exact Hom.tensor_comp_braiding _ _
  hexagon_forward _ _ _ := by
    dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight]
    simp only [isoOfDiffeo_hom, id_eq_ofDiffeo,
      Hom.ofDiffeo_tensor_ofDiffeo, ofDiffeo_comp]
    refine Hom.ofDiffeo_congr fun x => ?_
    repeat' (first | rfl | rcases x with x | x)
  hexagon_reverse _ _ _ := by
    dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.whiskerLeft,
      MonoidalCategoryStruct.whiskerRight]
    simp only [isoOfDiffeo_hom, isoOfDiffeo_inv,
      id_eq_ofDiffeo, Hom.ofDiffeo_tensor_ofDiffeo, ofDiffeo_comp]
    refine Hom.ofDiffeo_congr fun x => ?_
    repeat' (first | rfl | rcases x with x | x)
  symmetry _ _ := by
    simp only [isoOfDiffeo_hom]
    exact Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm _

/-- The braiding of a nonempty manifold with itself is not the identity: the symmetric monoidal
structure of the bordism category is not trivial. -/
theorem braiding_hom_ne_id (M : ClosedManifold m) [Nonempty M.carrier] :
    (β_ M M).hom ≠ 𝟙 (M ⊗ M) := by
  exact Hom.ofDiffeo_sumComm_ne_id M

end ClosedManifold

end BordismB

end Instances

end

end Unoriented

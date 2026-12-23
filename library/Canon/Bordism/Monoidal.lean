/-
The symmetric monoidal structure of the bordism category: disjoint union.
-/
import Canon.Bordism.Category
import Canon.Bordism.CylinderCollar
import Canon.Bordism.Empty
import Canon.Bordism.Gluing
import Canon.Bordism.OfDiffeo
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.SumCollar
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.SumCollar
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal structure of the bordism category

The bordism category, whose objects are the closed oriented manifolds of dimension `m` and whose
morphisms are the classes of bordisms, is symmetric monoidal: the tensor product is the disjoint
union, the unit object is the empty manifold `BordismB.ClosedOrientedManifold.empty m`, and the
associativity, unit and symmetry isomorphisms are the classes of the bordisms attached to the
canonical diffeomorphisms `(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)`, `∅ ⊔ X ≃ X`, `X ⊔ ∅ ≃ X` and
`X ⊔ Y ≃ Y ⊔ X` (Carqueville–Runkel, Section 2.2, (2.17) and (2.18)).

The file builds the structure from the ground: the disjoint union of closed oriented manifolds
and of collared bordisms, its compatibility with equivalence and with gluing, the canonical
diffeomorphisms of disjoint unions, the disjoint union of classes, the laws, and the two
instances.  The morphism `BordismB.Hom.ofDiffeo` attached to a diffeomorphism, the cylinder
construction (2.17), is in `Canon.Bordism.OfDiffeo`.

## Main definitions

* `BordismB.ClosedOrientedManifold.sum M N`: the disjoint union `M ⊔ N` of two closed oriented
  manifolds of the same dimension.
* `BordismB.sum W W'`: the disjoint union of two collared bordisms `W : M → N` and `W' : M' → N'`,
  a bordism `M ⊔ M' → N ⊔ N'`.
* `BordismB.ClosedOrientedManifold.sumCongr`, `sumAssoc`, `sumComm`, `sumEmpty`, `emptySum`: the
  canonical diffeomorphisms of disjoint unions.
* `BordismB.Hom.tensor f g`: the disjoint union of two classes of bordisms.
* `BordismB.ClosedOrientedManifold.monoidalCategory`: the monoidal structure by disjoint union.
* `BordismB.ClosedOrientedManifold.symmetricCategory`: its symmetric braiding.

## Main results

* `BordismB.Equiv.sum`: disjoint unions of equivalent bordisms are equivalent.
* `BordismB.IsGluing.sum`: the interchange law, a disjoint union of gluings is a gluing of the
  disjoint unions.
* `BordismB.ClosedOrientedManifold.preserves_sumAssoc` and its companions: the canonical
  diffeomorphisms of disjoint unions preserve orientation.
* `BordismB.sum_assoc_equiv`, `BordismB.sum_comm_equiv`, `BordismB.sum_empty_equiv`,
  `BordismB.empty_sum_equiv`: naturality of the canonical diffeomorphisms, on representatives.
* `BordismB.Hom.tensor_comp_tensor`, `BordismB.Hom.id_tensor_id`: functoriality of the disjoint
  union of classes.
* `BordismB.Hom.ofDiffeo_comp_ofDiffeo`, `BordismB.Hom.ofDiffeo_tensor_ofDiffeo`: the classes of
  diffeomorphisms compose and add as the diffeomorphisms do.
* `BordismB.Hom.pentagon`, `BordismB.Hom.triangle`, `BordismB.Hom.hexagon_forward`,
  `BordismB.Hom.hexagon_reverse`: coherence.
-/

noncomputable section

section DisjointUnion

open scoped Manifold ContDiff

/-! ### Disjoint unions of closed oriented manifolds and of bordisms -/

namespace BordismB

namespace ClosedOrientedManifold

variable {m : ℕ}

/-- The disjoint union `M ⊔ N` of two closed oriented manifolds of the same dimension: the
disjoint union of the underlying manifolds, oriented by the two given orientations. -/
def sum (M N : ClosedOrientedManifold m) : ClosedOrientedManifold m where
  carrier := M.carrier ⊕ N.carrier
  orientation := M.orientation.sum N.orientation

end ClosedOrientedManifold

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- The disjoint union of two collared bordisms `W : M → N` and `W' : M' → N'`, a bordism from
`M ⊔ M'` to `N ⊔ N'`: the disjoint union of the underlying oriented manifolds, with the disjoint
unions of the incoming and of the outgoing collars. -/
def sum (W : BordismB M N) (W' : BordismB M' N') : BordismB (M.sum M') (N.sum N') where
  carrier := W.carrier ⊕ W'.carrier
  orientation := W.orientation.sum W'.orientation
  inCollar := Manifold.sumCollar W.inCollar W'.inCollar
  outCollar := Manifold.sumCollar W.outCollar W'.outCollar
  isLocalDiffeomorph_inCollar :=
    Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_inCollar
      W'.isLocalDiffeomorph_inCollar
  injective_inCollar := Manifold.injective_sumCollar W.injective_inCollar W'.injective_inCollar
  preserves_inCollar :=
    Manifold.Orientation.preserves_sumCollar W.preserves_inCollar W'.preserves_inCollar
  isLocalDiffeomorph_outCollar :=
    Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_outCollar
      W'.isLocalDiffeomorph_outCollar
  injective_outCollar := Manifold.injective_sumCollar W.injective_outCollar W'.injective_outCollar
  reverses_outCollar :=
    Manifold.Orientation.reverses_sumCollar W.reverses_outCollar W'.reverses_outCollar
  disjoint_range := Manifold.disjoint_range_sumCollar _ _ W.disjoint_range W'.disjoint_range
  boundary_eq := Manifold.boundary_sum_eq (s := {t : EuclideanHalfSpace 1 | t.1 0 = 0}) W.boundary_eq W'.boundary_eq

end BordismB

end DisjointUnion

section EquivSum

/-! ### Disjoint unions of equivalent bordisms

The disjoint union of collared bordisms respects the equivalence of bordisms, so it descends to
bordism classes.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- Disjoint unions of equivalent bordisms are equivalent: the disjoint union of the two
diffeomorphisms is orientation preserving and respects the collars near the boundary. -/
theorem Equiv.sum {W V : BordismB M N} {W' V' : BordismB M' N'} (h : W.Equiv V)
    (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') := by
  obtain ⟨ψ, hψ, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩⟩ := h
  obtain ⟨ψ', hψ', ⟨ε₁', hε₁', hin'⟩, ⟨ε₂', hε₂', hout'⟩⟩ := h'
  refine ⟨Diffeomorph.sumCongr ψ ψ', Manifold.Orientation.Preserves.sumMap hψ hψ',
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

* `BordismB.bicollar_sum`: the bicollar of a disjoint union is the disjoint union of the bicollars.
* `BordismB.IsGluing.sum`: the disjoint union of two gluings is a gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace BordismB

variable {m : ℕ} {M N P M' N' P' : ClosedOrientedManifold m}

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
    (Sum.map_injective.2 ⟨h.injective_right, h'.injective_right⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2
        (h.preservesAt_left a (hL a ha))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2
        (h'.preservesAt_left a (hL' a ha))
  · rintro (a | a) ha
    · exact isLocalDiffeomorphAt_sumMap_inl_iff.2
        (h.isLocalDiffeomorphAt_right a (hR a ha))
    · exact isLocalDiffeomorphAt_sumMap_inr_iff.2
        (h'.isLocalDiffeomorphAt_right a (hR' a ha))
  · rintro (a | a) ha
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2
        (h.preservesAt_right a (hR a ha))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2
        (h'.preservesAt_right a (hR' a ha))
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

section CanonicalDiffeomorph

open scoped Manifold ContDiff

/-! ### The canonical diffeomorphisms of disjoint unions: definitions -/

namespace BordismB

namespace ClosedOrientedManifold

variable {m : ℕ}

/-- The disjoint union `f ⊔ g : M ⊔ M' ≃ N ⊔ N'` of two diffeomorphisms `f : M ≃ N` and
`g : M' ≃ N'` of closed oriented manifolds. -/
def sumCongr {M N M' N' : ClosedOrientedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (M.sum M').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (N.sum N').carrier :=
  Diffeomorph.sumCongr f g

/-- The associativity diffeomorphism `(M ⊔ M') ⊔ M'' ≃ M ⊔ (M' ⊔ M'')` of disjoint unions of
closed oriented manifolds. -/
def sumAssoc (M M' M'' : ClosedOrientedManifold m) :
    ((M.sum M').sum M'').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.sum (M'.sum M'')).carrier :=
  Diffeomorph.sumAssoc (𝓡 m) M.carrier ∞ M'.carrier M''.carrier

/-- The diffeomorphism `M ⊔ M' ≃ M' ⊔ M` exchanging the two summands of a disjoint union of
closed oriented manifolds. -/
def sumComm (M M' : ClosedOrientedManifold m) :
    (M.sum M').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M'.sum M).carrier :=
  Diffeomorph.sumComm (𝓡 m) M.carrier ∞ M'.carrier

/-- The right unit diffeomorphism `M ⊔ ∅ ≃ M` of the disjoint union of closed oriented
manifolds. -/
def sumEmpty (M : ClosedOrientedManifold m) :
    (M.sum (empty m)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier :=
  Diffeomorph.sumEmpty (𝓡 m) M.carrier ∞

/-- The left unit diffeomorphism `∅ ⊔ M ≃ M` of the disjoint union of closed oriented
manifolds. -/
def emptySum (M : ClosedOrientedManifold m) :
    ((empty m).sum M).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier :=
  Diffeomorph.emptySum (𝓡 m) M.carrier (empty m).carrier ∞

end ClosedOrientedManifold

end BordismB

end CanonicalDiffeomorph

section SumDiffeomorph

/-! ### The canonical diffeomorphisms of disjoint unions preserve orientation

The disjoint union of two orientation-preserving diffeomorphisms, and the associativity,
symmetry and unit diffeomorphisms of the disjoint union of closed oriented manifolds, preserve
the orientations of the disjoint unions.
-/

open scoped Manifold ContDiff

namespace BordismB

namespace ClosedOrientedManifold

variable {m : ℕ}

/-- The disjoint union of two orientation-preserving diffeomorphisms preserves orientation. -/
theorem preserves_sumCongr {M N M' N' : ClosedOrientedManifold m}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} {g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier}
    (hf : M.orientation.Preserves N.orientation f)
    (hg : M'.orientation.Preserves N'.orientation g) :
    (M.sum M').orientation.Preserves (N.sum N').orientation (sumCongr f g) :=
  Manifold.Orientation.Preserves.sumMap hf hg

/-- The associativity diffeomorphism of disjoint unions preserves orientation. -/
theorem preserves_sumAssoc (M M' M'' : ClosedOrientedManifold m) :
    ((M.sum M').sum M'').orientation.Preserves (M.sum (M'.sum M'')).orientation
      (sumAssoc M M' M'') :=
  Manifold.Orientation.preserves_sumAssoc _ _ _

/-- The inverse of the associativity diffeomorphism of disjoint unions preserves orientation. -/
theorem preserves_sumAssoc_symm (M M' M'' : ClosedOrientedManifold m) :
    (M.sum (M'.sum M'')).orientation.Preserves ((M.sum M').sum M'').orientation
      (sumAssoc M M' M'').symm :=
  Manifold.Orientation.preserves_sumAssoc_symm _ _ _

/-- The exchange of the two summands of a disjoint union preserves orientation. -/
theorem preserves_sumComm (M M' : ClosedOrientedManifold m) :
    (M.sum M').orientation.Preserves (M'.sum M).orientation (sumComm M M') :=
  Manifold.Orientation.preserves_sumSwap _ _

/-- The right unit diffeomorphism `M ⊔ ∅ ≃ M` preserves orientation. -/
theorem preserves_sumEmpty (M : ClosedOrientedManifold m) :
    (M.sum (empty m)).orientation.Preserves M.orientation (sumEmpty M) :=
  Manifold.Orientation.preserves_sumEmpty _ _

/-- The left unit diffeomorphism `∅ ⊔ M ≃ M` preserves orientation. -/
theorem preserves_emptySum (M : ClosedOrientedManifold m) :
    ((empty m).sum M).orientation.Preserves M.orientation (emptySum M) :=
  Manifold.Orientation.preserves_emptySum _ _

end ClosedOrientedManifold

end BordismB

end SumDiffeomorph

section RelabelSum

/-! ### Relabelling and disjoint unions

The disjoint union of bordisms is compatible with relabelling the ends, and it is associative,
commutative and unital up to relabelling along the canonical diffeomorphisms of the ends.  These
are the naturality squares of the symmetric monoidal structure of the bordism category, at the
level of representatives: each is an equivalence between a bordism relabelled at its outgoing end
and another relabelled at its incoming end.

## Main results

* `BordismB.Equiv.of_forall`: a diffeomorphism commuting with the collars everywhere is an
  equivalence.
* `BordismB.relabelOut_sum_equiv`, `BordismB.relabelIn_sum_equiv`: relabelling commutes with
  disjoint unions.
* `BordismB.sum_assoc_equiv`, `BordismB.sum_comm_equiv`, `BordismB.sum_empty_equiv`,
  `BordismB.empty_sum_equiv`: associativity, commutativity and the unit laws.
-/

open scoped Manifold ContDiff

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N M' N' M'' N'' P P' : ClosedOrientedManifold m}

/-- A diffeomorphism of bordisms which preserves orientation and commutes with both collars
everywhere gives an equivalence of bordisms. -/
theorem Equiv.of_forall {W W' : BordismB M N}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hin : ∀ p, ψ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, ψ (W.outCollar p) = W'.outCollar p) : W.Equiv W' :=
  ⟨ψ, hψ, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => hout p⟩⟩

/-- Relabelling the outgoing ends of two bordisms and then taking the disjoint union is the same
as relabelling the outgoing end of the disjoint union along the disjoint union of the two
diffeomorphisms. -/
theorem relabelOut_sum_equiv (W : BordismB M N) (W' : BordismB M' N')
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : N.orientation.Preserves P.orientation g)
    (g' : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier)
    (hg' : N'.orientation.Preserves P'.orientation g') :
    ((W.relabelOut g hg).sum (W'.relabelOut g' hg')).Equiv
      ((W.sum W').relabelOut (sumCongr g g') (preserves_sumCongr hg hg')) := by
  refine Equiv.of_forall (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    (fun p => rfl) ?_
  rintro ⟨t, y | y⟩ <;> rfl

/-- Relabelling the incoming ends of two bordisms and then taking the disjoint union is the same
as relabelling the incoming end of the disjoint union along the disjoint union of the two
diffeomorphisms. -/
theorem relabelIn_sum_equiv (W : BordismB M N) (W' : BordismB M' N')
    (f : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) (hf : P.orientation.Preserves M.orientation f)
    (f' : P'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier)
    (hf' : P'.orientation.Preserves M'.orientation f') :
    ((W.relabelIn f hf).sum (W'.relabelIn f' hf')).Equiv
      ((W.sum W').relabelIn (sumCongr f f') (preserves_sumCongr hf hf')) := by
  refine Equiv.of_forall (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ?_ (fun p => rfl)
  rintro ⟨t, y | y⟩ <;> rfl

/-- Naturality of the associativity of disjoint unions, on representatives: the bordisms
`(W ⊔ W') ⊔ W''` and `W ⊔ (W' ⊔ W'')` correspond under the associativity diffeomorphisms of
their ends. -/
theorem sum_assoc_equiv (W : BordismB M N) (W' : BordismB M' N') (W'' : BordismB M'' N'') :
    (((W.sum W').sum W'').relabelOut (sumAssoc N N' N'') (preserves_sumAssoc N N' N'')).Equiv
      ((W.sum (W'.sum W'')).relabelIn (sumAssoc M M' M'') (preserves_sumAssoc M M' M'')) := by
  refine Equiv.of_forall
    (Diffeomorph.sumAssoc (𝓡∂ (m + 1)) W.carrier ∞ W'.carrier W''.carrier)
    (Manifold.Orientation.preserves_sumAssoc _ _ _) ?_ ?_
  · rintro ⟨t, (x | x) | x⟩ <;> rfl
  · rintro ⟨t, y | y | y⟩ <;> rfl

/-- Naturality of the symmetry of disjoint unions, on representatives: the bordisms `W ⊔ W'`
and `W' ⊔ W` correspond under the exchange diffeomorphisms of their ends. -/
theorem sum_comm_equiv (W : BordismB M N) (W' : BordismB M' N') :
    ((W.sum W').relabelOut (sumComm N N') (preserves_sumComm N N')).Equiv
      ((W'.sum W).relabelIn (sumComm M M') (preserves_sumComm M M')) := by
  refine Equiv.of_forall (Diffeomorph.sumComm (𝓡∂ (m + 1)) W.carrier ∞ W'.carrier)
    (Manifold.Orientation.preserves_sumSwap _ _) ?_ ?_
  · rintro ⟨t, x | x⟩ <;> rfl
  · rintro ⟨t, y | y⟩ <;> rfl

/-- Naturality of the right unit of disjoint unions, on representatives: for a bordism `E` of
the empty manifold with no points, the bordisms `W ⊔ E` and `W` correspond under the unit
diffeomorphisms of their ends. -/
theorem sum_empty_equiv (W : BordismB M N) (E : BordismB (empty m) (empty m))
    [IsEmpty E.carrier] :
    ((W.sum E).relabelOut (sumEmpty N) (preserves_sumEmpty N)).Equiv
      (W.relabelIn (sumEmpty M) (preserves_sumEmpty M)) := by
  refine Equiv.of_forall (Diffeomorph.sumEmpty (𝓡∂ (m + 1)) W.carrier ∞)
    (Manifold.Orientation.preserves_sumEmpty _ _) ?_ ?_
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
    ((E.sum W).relabelOut (emptySum N) (preserves_emptySum N)).Equiv
      (W.relabelIn (emptySum M) (preserves_emptySum M)) := by
  refine Equiv.of_forall (Diffeomorph.emptySum (𝓡∂ (m + 1)) W.carrier E.carrier ∞)
    (Manifold.Orientation.preserves_emptySum _ _) ?_ ?_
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

namespace BordismB

variable {m : ℕ} {M M' : ClosedOrientedManifold m}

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
disjoint union `M ⊔ M'`, and the disjoint union of the bordisms attached to two
orientation-preserving diffeomorphisms is equivalent to the bordism attached to their disjoint
union.  In the bordism category these say that the disjoint union of two identities is an
identity, and that the disjoint union of the morphisms induced by two diffeomorphisms is induced
by the disjoint union of the diffeomorphisms.

## Main results

* `BordismB.cylinder_sum_equiv`: `[0, 1] × M ⊔ [0, 1] × M'` is equivalent to `[0, 1] × (M ⊔ M')`.
* `BordismB.ofDiffeo_sum_equiv`: the disjoint union of the bordisms attached to `f` and `g` is
  equivalent to the bordism attached to `f ⊔ g`.
* `BordismB.isEmpty_cylinder_empty`: the cylinder over the empty manifold is empty.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- The disjoint union of the cylinders over `M` and `M'` is equivalent to the cylinder over the
disjoint union of `M` and `M'`. -/
theorem cylinder_sum_equiv (M M' : ClosedOrientedManifold m) :
    ((cylinder M).sum (cylinder M')).Equiv (cylinder (M.sum M')) := by
  obtain ⟨e, hin, hout⟩ := exists_cylinderDiffeo_sum (cylinderDiffeomorph M) (fun _ => rfl)
    (fun _ => rfl) (cylinderDiffeomorph M') (fun _ => rfl) (fun _ => rfl)
  exact equiv_cylinder_of_diffeomorph _ e hin hout

/-- The disjoint union of the bordisms attached to two orientation-preserving diffeomorphisms
`f : M ≃ N` and `g : M' ≃ N'` is equivalent to the bordism attached to their disjoint union
`M ⊔ M' ≃ N ⊔ N'`. -/
theorem ofDiffeo_sum_equiv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : M'.orientation.Preserves N'.orientation g) :
    ((ofDiffeo f hf).sum (ofDiffeo g hg)).Equiv
      (ofDiffeo (ClosedOrientedManifold.sumCongr f g)
        (ClosedOrientedManifold.preserves_sumCongr hf hg)) :=
  (relabelOut_sum_equiv (cylinder M) (cylinder M') f hf g hg).trans
    ((cylinder_sum_equiv M M').relabelOut _ _)

/-- The cylinder over the empty manifold is empty. -/
theorem isEmpty_cylinder_empty (m : ℕ) :
    IsEmpty (cylinder (ClosedOrientedManifold.empty m)).carrier :=
  Function.isEmpty (cylinderDiffeomorph (ClosedOrientedManifold.empty m))

end BordismB

end OfDiffeoSum

section TensorHom

open scoped Manifold ContDiff
open CategoryTheory

/-! ### Disjoint union of classes -/

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- The disjoint union of two classes of bordisms: the class of the disjoint union of any two
representatives.  It does not depend on the representatives, since disjoint unions of equivalent
bordisms are equivalent. -/
def Hom.tensor (f : Hom M N) (g : Hom M' N') : Hom (M.sum M') (N.sum N') :=
  Quotient.map₂ BordismB.sum (fun _ _ h _ _ h' => Equiv.sum h h') f g

end BordismB

end TensorHom

section Laws

open scoped Manifold ContDiff

/-! ### The laws, on classes of bordisms -/

namespace BordismB

variable {m : ℕ} {M N P M' N' P' M'' N'' : ClosedOrientedManifold m}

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
theorem id_tensor_id (M M' : ClosedOrientedManifold m) :
    (Hom.id M).tensor (Hom.id M') = Hom.id (M.sum M') :=
  mk_eq_mk_iff.2 (cylinder_sum_equiv M M')

/-! ### Classes attached to diffeomorphisms -/

/-- The classes attached to two diffeomorphisms with the same values are equal. -/
theorem ofDiffeo_congr {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (hf : M.orientation.Preserves N.orientation f) (hg : M.orientation.Preserves N.orientation g)
    (h : ∀ x, f x = g x) : ofDiffeo f hf = ofDiffeo g hg := by
  have hfg : f = g := Diffeomorph.ext h
  subst hfg
  rfl

/-- The class attached to the identity diffeomorphism is the identity. -/
theorem ofDiffeo_refl (M : ClosedOrientedManifold m) :
    ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) (preserves_refl M) = Hom.id M :=
  rfl

/-- The class of a bordism with its outgoing end relabelled along a diffeomorphism is the class
of the relabelled bordism. -/
theorem mk_relabelOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) :
    (mk W).relabelOut g hg = mk (W.relabelOut g hg) :=
  rfl

/-- The class attached to a diffeomorphism `f : M ≃ N` is the class of the cylinder over `M` with
its outgoing end relabelled along `f`. -/
theorem ofDiffeo_eq_mk (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    ofDiffeo f hf = mk (BordismB.ofDiffeo f hf) :=
  rfl

/-- Composing the class of a bordism with the class attached to a diffeomorphism of its target
relabels the outgoing end. -/
theorem mk_comp_ofDiffeo (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) :
    (mk W).comp (ofDiffeo g hg) = mk (W.relabelOut g hg) :=
  mk_comp_mk_ofDiffeo g hg W

/-- Relabelling the outgoing end of a class along a diffeomorphism is composing it with the class
attached to the diffeomorphism. -/
theorem relabelOut_eq_comp (f : Hom M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) :
    f.relabelOut g hg = f.comp (ofDiffeo g hg) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  exact (mk_comp_ofDiffeo W g hg).symm

/-- Composing the class attached to a diffeomorphism onto the source of a bordism with the class
of the bordism relabels the incoming end. -/
theorem ofDiffeo_comp_mk (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    (ofDiffeo f hf).comp (mk W) = mk (W.relabelIn f hf) :=
  mk_ofDiffeo_comp_mk f hf W

/-- The classes attached to two composable diffeomorphisms compose to the class attached to the
composite. -/
theorem ofDiffeo_comp_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) :
    (ofDiffeo f hf).comp (ofDiffeo g hg) = ofDiffeo (f.trans g) (preserves_trans hf hg) :=
  mk_comp_ofDiffeo (BordismB.ofDiffeo f hf) g hg

/-- Naturality of the classes attached to diffeomorphisms: if `W` relabelled on the outgoing
side along `g` is equivalent to `W'` relabelled on the incoming side along `f`, then the square
formed by the classes of `W`, `W'`, `f` and `g` commutes. -/
theorem mk_comp_ofDiffeo_eq {W : BordismB M N} {W' : BordismB M' N'}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier} {hf : M.orientation.Preserves M'.orientation f}
    {g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier} {hg : N.orientation.Preserves N'.orientation g}
    (h : (W.relabelOut g hg).Equiv (W'.relabelIn f hf)) :
    (mk W).comp (ofDiffeo g hg) = (ofDiffeo f hf).comp (mk W') := by
  rw [mk_comp_ofDiffeo, ofDiffeo_comp_mk]
  exact mk_eq_mk_iff.2 h

/-- The disjoint union of the classes attached to two diffeomorphisms is the class attached to
the disjoint union of the diffeomorphisms. -/
theorem ofDiffeo_tensor_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : M'.orientation.Preserves N'.orientation g) :
    (ofDiffeo f hf).tensor (ofDiffeo g hg) =
      ofDiffeo (ClosedOrientedManifold.sumCongr f g)
        (ClosedOrientedManifold.preserves_sumCongr hf hg) :=
  mk_eq_mk_iff.2 (ofDiffeo_sum_equiv f hf g hg)

/-! ### Naturality of the structure isomorphisms -/

open ClosedOrientedManifold

/-- Naturality of the associativity isomorphism of the disjoint union. -/
theorem tensor_comp_associator (f : Hom M N) (g : Hom M' N') (h : Hom M'' N'') :
    ((f.tensor g).tensor h).comp (ofDiffeo (sumAssoc N N' N'') (preserves_sumAssoc N N' N'')) =
      (ofDiffeo (sumAssoc M M' M'') (preserves_sumAssoc M M' M'')).comp
        (f.tensor (g.tensor h)) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  obtain ⟨W'', rfl⟩ := h.exists_rep
  exact mk_comp_ofDiffeo_eq (sum_assoc_equiv W W' W'')

/-- Naturality of the symmetry isomorphism of the disjoint union. -/
theorem tensor_comp_braiding (f : Hom M N) (g : Hom M' N') :
    (f.tensor g).comp (ofDiffeo (sumComm N N') (preserves_sumComm N N')) =
      (ofDiffeo (sumComm M M') (preserves_sumComm M M')).comp (g.tensor f) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact mk_comp_ofDiffeo_eq (sum_comm_equiv W W')

/-- Naturality of the right unit isomorphism of the disjoint union. -/
theorem tensor_comp_rightUnitor (f : Hom M N) :
    (f.tensor (Hom.id (empty m))).comp (ofDiffeo (sumEmpty N) (preserves_sumEmpty N)) =
      (ofDiffeo (sumEmpty M) (preserves_sumEmpty M)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  have := isEmpty_cylinder_empty m
  exact mk_comp_ofDiffeo_eq (sum_empty_equiv W (cylinder (empty m)))

/-- Naturality of the left unit isomorphism of the disjoint union. -/
theorem tensor_comp_leftUnitor (f : Hom M N) :
    ((Hom.id (empty m)).tensor f).comp (ofDiffeo (emptySum N) (preserves_emptySum N)) =
      (ofDiffeo (emptySum M) (preserves_emptySum M)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  have := isEmpty_cylinder_empty m
  exact mk_comp_ofDiffeo_eq (empty_sum_equiv W (cylinder (empty m)))

/-! ### Coherence -/

/-- The pentagon identity for the associativity isomorphisms of the disjoint union. -/
theorem pentagon (W X Y Z : ClosedOrientedManifold m) :
    ((ofDiffeo (sumAssoc W X Y) (preserves_sumAssoc W X Y)).tensor (Hom.id Z)).comp
        ((ofDiffeo (sumAssoc W (X.sum Y) Z) (preserves_sumAssoc W (X.sum Y) Z)).comp
          ((Hom.id W).tensor (ofDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)))) =
      (ofDiffeo (sumAssoc (W.sum X) Y Z) (preserves_sumAssoc (W.sum X) Y Z)).comp
        (ofDiffeo (sumAssoc W X (Y.sum Z)) (preserves_sumAssoc W X (Y.sum Z))) := by
  rw [← ofDiffeo_refl Z, ← ofDiffeo_refl W, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro (((w | x) | y) | z) <;> rfl

/-- The triangle identity for the associativity and unit isomorphisms of the disjoint union. -/
theorem triangle (X Y : ClosedOrientedManifold m) :
    (ofDiffeo (sumAssoc X (empty m) Y) (preserves_sumAssoc X (empty m) Y)).comp
        ((Hom.id X).tensor (ofDiffeo (emptySum Y) (preserves_emptySum Y))) =
      (ofDiffeo (sumEmpty X) (preserves_sumEmpty X)).tensor (Hom.id Y) := by
  rw [← ofDiffeo_refl X, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro ((x | e) | y)
  · rfl
  · exact isEmptyElim e
  · rfl

/-- The first hexagon identity for the symmetry isomorphisms of the disjoint union. -/
theorem hexagon_forward (X Y Z : ClosedOrientedManifold m) :
    (ofDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)).comp
        ((ofDiffeo (sumComm X (Y.sum Z)) (preserves_sumComm X (Y.sum Z))).comp
          (ofDiffeo (sumAssoc Y Z X) (preserves_sumAssoc Y Z X))) =
      ((ofDiffeo (sumComm X Y) (preserves_sumComm X Y)).tensor (Hom.id Z)).comp
        ((ofDiffeo (sumAssoc Y X Z) (preserves_sumAssoc Y X Z)).comp
          ((Hom.id Y).tensor (ofDiffeo (sumComm X Z) (preserves_sumComm X Z)))) := by
  rw [← ofDiffeo_refl Z, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro ((x | y) | z) <;> rfl

/-- The second hexagon identity for the symmetry isomorphisms of the disjoint union. -/
theorem hexagon_reverse (X Y Z : ClosedOrientedManifold m) :
    (ofDiffeo (sumAssoc X Y Z).symm (preserves_sumAssoc_symm X Y Z)).comp
        ((ofDiffeo (sumComm (X.sum Y) Z) (preserves_sumComm (X.sum Y) Z)).comp
          (ofDiffeo (sumAssoc Z X Y).symm (preserves_sumAssoc_symm Z X Y))) =
      ((Hom.id X).tensor (ofDiffeo (sumComm Y Z) (preserves_sumComm Y Z))).comp
        ((ofDiffeo (sumAssoc X Z Y).symm (preserves_sumAssoc_symm X Z Y)).comp
          ((ofDiffeo (sumComm X Z) (preserves_sumComm X Z)).tensor (Hom.id Y))) := by
  rw [← ofDiffeo_refl X, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro (x | y | z) <;> rfl

/-! ### The classes of diffeomorphisms are not all identities -/

/-- The classes attached to two diffeomorphisms `f, g : M ≃ N` are equal only if `f` and `g`
carry every point into the same connected component of `N`. -/
theorem apply_mem_connectedComponent_of_ofDiffeo_eq
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} {hf : M.orientation.Preserves N.orientation f}
    {hg : M.orientation.Preserves N.orientation g}
    (h : ofDiffeo f hf = ofDiffeo g hg) (x : M.carrier) :
    f x ∈ connectedComponent (g x) :=
  BordismB.apply_mem_connectedComponent_of_ofDiffeo_equiv (mk_eq_mk_iff.1 h) x

/-- The class attached to the exchange of the two copies of a nonempty manifold `M` in `M ⊔ M`
is not the identity. -/
theorem ofDiffeo_sumComm_ne_id (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    ofDiffeo (sumComm M M) (preserves_sumComm M M) ≠ Hom.id (M.sum M) := by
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

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

/-! ### The monoidal and the symmetric structure -/

namespace BordismB

namespace ClosedOrientedManifold

variable {m : ℕ}

/-- The monoidal structure of the bordism category by disjoint union.  The tensor product of two
objects is their disjoint union, the tensor product of two morphisms is the class of the disjoint
union of two bordisms representing them, and the unit object is the empty manifold.  The
associativity and unit isomorphisms are the isomorphisms of the bordism category which the
cylinder construction attaches to the canonical diffeomorphisms `(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)`,
`∅ ⊔ X ≃ X` and `X ⊔ ∅ ≃ X`.

See more: carqueville-runkel-introductory-lectures-tqft p.10
Convention: objects have dimension `m`, the source's `n` being `m + 1`; the source's identities `∅ ⊔ E = E = E ⊔ ∅` and the associativity of `⊔` are the isomorphisms attached by the cylinder construction (2.17) to the canonical diffeomorphisms; the braiding (2.18) is the instance `symmetricCategory`. -/
instance monoidalCategory : MonoidalCategory (ClosedOrientedManifold m) where
  tensorObj M N := M.sum N
  whiskerLeft M _ _ f := Hom.tensor (𝟙 M) f
  whiskerRight f M := Hom.tensor f (𝟙 M)
  tensorHom f g := Hom.tensor f g
  tensorUnit := empty m
  associator X Y Z := isoOfDiffeo (sumAssoc X Y Z) (Manifold.Orientation.preserves_sumAssoc _ _ _)
  leftUnitor X := isoOfDiffeo (emptySum X) (Manifold.Orientation.preserves_emptySum _ _)
  rightUnitor X := isoOfDiffeo (sumEmpty X) (Manifold.Orientation.preserves_sumEmpty _ _)
  tensorHom_def f g :=
    ((Hom.tensor_comp_tensor f (Hom.id _) (Hom.id _) g).trans
      (congrArg₂ Hom.tensor (Hom.comp_id f) (Hom.id_comp g))).symm
  id_tensorHom_id := Hom.id_tensor_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.tensor_comp_tensor f₁ g₁ f₂ g₂
  whiskerLeft_id := Hom.id_tensor_id
  id_whiskerRight := Hom.id_tensor_id
  associator_naturality := Hom.tensor_comp_associator
  leftUnitor_naturality := Hom.tensor_comp_leftUnitor
  rightUnitor_naturality := Hom.tensor_comp_rightUnitor
  pentagon := Hom.pentagon
  triangle := Hom.triangle

/-- The symmetric braiding of the bordism category.  The braiding of `X` and `Y` is the
isomorphism `X ⊔ Y ≅ Y ⊔ X` of the bordism category which the cylinder construction attaches to
the canonical diffeomorphism exchanging the two summands.  It is natural in `X` and `Y`, it
satisfies the two hexagon identities, and the braiding of `Y` and `X` is its inverse.

See more: carqueville-runkel-introductory-lectures-tqft p.10
Convention: objects have dimension `m`, the source's `n` being `m + 1`; the braiding (2.18) is taken for the monoidal structure `monoidalCategory`, the disjoint union. -/
instance symmetricCategory : SymmetricCategory (ClosedOrientedManifold m) where
  braiding X Y :=
    (isoOfDiffeo (sumComm _ _) (Manifold.Orientation.preserves_sumSwap _ _) : X ⊗ Y ≅ Y ⊗ X)
  braiding_naturality_right X _ _ f := Hom.tensor_comp_braiding (𝟙 X) f
  braiding_naturality_left f X := Hom.tensor_comp_braiding f (𝟙 X)
  hexagon_forward := Hom.hexagon_forward
  hexagon_reverse := Hom.hexagon_reverse
  symmetry X Y := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm (sumComm X Y) _ _

variable {M N M' N' : ClosedOrientedManifold m}

/-! ### Values of the structure -/

/-- The two directions of the isomorphism attached to a diffeomorphism `f` are the classes of
the bordisms attached to `f` and to its inverse. -/
theorem isoOfDiffeo_hom (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (isoOfDiffeo f hf).hom = Hom.ofDiffeo f hf :=
  rfl

/-- The inverse of the isomorphism attached to a diffeomorphism `f` is the class of the bordism
attached to the inverse of `f`. -/
theorem isoOfDiffeo_inv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (isoOfDiffeo f hf).inv = Hom.ofDiffeo f.symm (preserves_symm f hf) :=
  rfl

/-- The tensor product of two objects of the bordism category is their disjoint union. -/
theorem tensorObj_eq (M N : ClosedOrientedManifold m) : M ⊗ N = M.sum N :=
  rfl

/-- The unit object of the bordism category is the empty manifold. -/
theorem tensorUnit_eq (m : ℕ) : 𝟙_ (ClosedOrientedManifold m) = empty m :=
  rfl

/-- The tensor product of two morphisms of the bordism category is their disjoint union. -/
theorem tensorHom_eq (f : M ⟶ N) (g : M' ⟶ N') : f ⊗ₘ g = Hom.tensor f g :=
  rfl

/-- The tensor product of the classes of two bordisms is the class of their disjoint union. -/
theorem mk_tensorHom_mk (W : BordismB M N) (W' : BordismB M' N') :
    (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N') = Hom.mk (W.sum W') :=
  rfl

/-- Whiskering on the left is the disjoint union with an identity. -/
theorem whiskerLeft_eq (X : ClosedOrientedManifold m) (f : M ⟶ N) :
    X ◁ f = Hom.tensor (𝟙 X) f :=
  rfl

/-- Whiskering on the right is the disjoint union with an identity. -/
theorem whiskerRight_eq (f : M ⟶ N) (X : ClosedOrientedManifold m) :
    f ▷ X = Hom.tensor f (𝟙 X) :=
  rfl

/-- The associator of the bordism category is attached to the canonical diffeomorphism
`(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)`. -/
theorem associator_eq (X Y Z : ClosedOrientedManifold m) :
    α_ X Y Z = isoOfDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z) :=
  rfl

/-- The left unitor of the bordism category is attached to the canonical diffeomorphism
`∅ ⊔ X ≃ X`. -/
theorem leftUnitor_eq (X : ClosedOrientedManifold m) :
    λ_ X = isoOfDiffeo (emptySum X) (preserves_emptySum X) :=
  rfl

/-- The right unitor of the bordism category is attached to the canonical diffeomorphism
`X ⊔ ∅ ≃ X`. -/
theorem rightUnitor_eq (X : ClosedOrientedManifold m) :
    ρ_ X = isoOfDiffeo (sumEmpty X) (preserves_sumEmpty X) :=
  rfl

/-- The braiding of the bordism category is attached to the canonical diffeomorphism
`X ⊔ Y ≃ Y ⊔ X`. -/
theorem braiding_eq (X Y : ClosedOrientedManifold m) :
    β_ X Y = isoOfDiffeo (sumComm X Y) (preserves_sumComm X Y) :=
  rfl

/-- The braiding of a nonempty manifold with itself is not the identity: the symmetric monoidal
structure of the bordism category is not trivial. -/
theorem braiding_hom_ne_id (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    (β_ M M).hom ≠ 𝟙 (M ⊗ M) :=
  Hom.ofDiffeo_sumComm_ne_id M

end ClosedOrientedManifold

end BordismB

end Instances

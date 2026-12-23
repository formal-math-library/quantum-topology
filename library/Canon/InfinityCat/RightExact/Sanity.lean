import Canon.InfinityCat.RightExact
import Canon.Lemmas.InfinityCat.FiniteColimit
import Canon.Lemmas.InfinityCat.NerveTypeColimit
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Data.ENat.Lattice

/-!
# Tests for right exact functors of quasicategories

* The identity is right exact, and a composite of right exact maps is right exact.
* A right exact map carries strongly initial vertices to strongly initial vertices; the nerve
  of a right exact functor between categories preserves initial objects.
* Preorders.  The map of nerves induced by a monotone map is right exact exactly when the
  monotone map carries least upper bounds of finite sets to least upper bounds; between
  semilattices with a least element, exactly when it preserves the least element and binary
  suprema.  Lower adjoints of Galois connections are right exact.
* Non-examples.  The successor map of the natural numbers is not right exact, although it
  preserves the colimits of all shapes with a vertex; testing whether a set of truth values
  contains both of them preserves the least element and is not right exact.
* Finiteness of the shapes matters: the map from the extended natural numbers to truth values
  that tests for the top element is right exact, and does not preserve the colimit of the
  sequence of the natural numbers.
* Categories.  The nerve of a functor that preserves finite colimits is right exact, and
  between categories with finite colimits the converse holds; the nerves of left adjoints are
  right exact, for instance the nerve of the free module functor.  Adding a fixed nonempty
  type to a type is not right exact.
-/

namespace InfinityCat.RightExactSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

section General

variable {C D E : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory E]

/-- Property: the identity of a quasicategory is right exact. -/
theorem isRightExact_id (C : SSet.{u}) [Quasicategory C] : IsRightExact (𝟙 C) := by
  intro K _ h x hh
  simpa using hh

/-- Property: a composite of right exact maps is right exact. -/
theorem isRightExact_comp {F : C ⟶ D} {G : D ⟶ E} (hF : IsRightExact F)
    (hG : IsRightExact G) : IsRightExact (F ≫ G) := by
  intro K _ h x hh
  simpa using hG K _ _ (hF K h x hh)

/-- Property: a right exact map carries strongly initial vertices to strongly initial vertices;
these are the colimits of the diagram indexed by the empty simplicial set. -/
theorem isStronglyInitial_app_of_isRightExact {F : C ⟶ D} (hF : IsRightExact F) {x : C _⦋0⦌}
    (hx : IsStronglyInitial x) : IsStronglyInitial (F.app _ x) := by
  have : IsEmpty ((⊥_ SSet.{u}) _⦋0⦌) := isEmpty_initial_obj _
  let h : (⊥_ SSet.{u}) ⊗ Δ[1] ⟶ C := fst _ _ ≫ initial.to C
  have hh := hF (⊥_ SSet.{u}) h x ((isColimitCocone_iff_isStronglyInitial_of_isEmpty h x).2 hx)
  exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 hh

end General

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Characterisation: the map of nerves induced by a monotone map `g` is right exact exactly
when `g` carries a least upper bound of a finite set to a least upper bound of its image. -/
theorem isRightExact_nerveMap_iff_isLUB (g : P → Q) (hg : Monotone g) :
    IsRightExact (nerveMap hg.functor) ↔
      ∀ s : Set P, s.Finite → ∀ x : P, IsLUB s x → IsLUB (g '' s) (g x) :=
  forall_finite_preservesColimitsOfShape_nerveMap_iff g hg

/-- Example: the lower adjoint of a Galois connection between preorders is right exact. -/
theorem isRightExact_nerveMap_of_galoisConnection {l : P → Q} {r : Q → P}
    (gc : GaloisConnection l r) : IsRightExact (nerveMap gc.monotone_l.functor) :=
  (isRightExact_nerveMap_iff_isLUB l gc.monotone_l).2 fun _ _ _ hx ↦ gc.isLUB_l_image hx

end Preorder

section Semilattice

variable {P Q : Type u} [SemilatticeSup P] [OrderBot P] [SemilatticeSup Q] [OrderBot Q]

/-- Characterisation: between semilattices with a least element, the map of nerves induced by
a monotone map `g` is right exact exactly when `g` preserves the least element and binary
suprema. -/
theorem isRightExact_nerveMap_iff_sup_bot (g : P → Q) (hg : Monotone g) :
    IsRightExact (nerveMap hg.functor) ↔ g ⊥ = ⊥ ∧ ∀ a b : P, g (a ⊔ b) = g a ⊔ g b :=
  forall_finite_preservesColimitsOfShape_nerveMap_iff_sup_bot g hg

end Semilattice

section Examples

/-- Non-example: the successor map of the natural numbers is not right exact, since it does
not preserve the least element, the colimit of the empty diagram. -/
theorem not_isRightExact_nerveMap_succ (hs : Monotone fun n : ℕ ↦ n + 1) :
    ¬ IsRightExact (nerveMap hs.functor) := by
  rw [isRightExact_nerveMap_iff_sup_bot]
  rintro ⟨h, -⟩
  exact absurd h (by simp)

/-- The successor map nevertheless preserves the colimits of every shape with a vertex. -/
theorem preservesColimitsOfShape_nerveMap_succ (K : SSet.{0}) [Nonempty (K _⦋0⦌)]
    (hs : Monotone fun n : ℕ ↦ n + 1) : PreservesColimitsOfShape K (nerveMap hs.functor) :=
  InfinityCat.preservesColimitsOfShape_nerveMap_succ K hs

/-- Non-example: testing whether a set of truth values contains both of them preserves the
least element, the colimit of the empty diagram, but is not right exact: it does not preserve
binary suprema. -/
theorem not_isRightExact_nerveMap_mem_and
    (ha : Monotone fun s : Set Bool ↦ true ∈ s ∧ false ∈ s) :
    (true ∈ (⊥ : Set Bool) ∧ false ∈ (⊥ : Set Bool)) = (⊥ : Prop) ∧
      ¬ IsRightExact (nerveMap ha.functor) := by
  refine ⟨eq_false (by simp), ?_⟩
  rw [isRightExact_nerveMap_iff_sup_bot]
  rintro ⟨-, h⟩
  have h1 := h {true} {false}
  simp at h1

/-- Example: testing for the top element of the extended natural numbers, a monotone map to
truth values, is right exact. -/
theorem isRightExact_nerveMap_eq_top (ht : Monotone fun a : ℕ∞ ↦ a = ⊤) :
    IsRightExact (nerveMap ht.functor) := by
  rw [isRightExact_nerveMap_iff_sup_bot]
  exact ⟨eq_false (by simp), fun a b ↦ propext max_eq_top⟩

/-- Finiteness of the shapes matters: testing for the top element does not preserve the
colimit of the sequence `0 ≤ 1 ≤ 2 ≤ ⋯` of the extended natural numbers, which is indexed by
the nerve of the natural numbers. -/
theorem not_preservesColimitsOfShape_nerveMap_eq_top (ht : Monotone fun a : ℕ∞ ↦ a = ⊤) :
    ¬ PreservesColimitsOfShape (nerve ℕ) (nerveMap ht.functor) :=
  InfinityCat.not_preservesColimitsOfShape_nerveMap_eq_top ht

end Examples

section Categories

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']

/-- Property: the nerve of a functor between categories that preserves finite colimits is
right exact. -/
theorem isRightExact_nerveMap_of_preservesFiniteColimits (G : D ⥤ D')
    [PreservesFiniteColimits G] : IsRightExact (nerveMap G) :=
  fun K _ ↦ preservesColimitsOfShape_nerveMap_of_preservesFiniteColimits G K

/-- Characterisation: between categories with an initial object and pushouts, that is, with
finite colimits, the nerve of a functor is right exact exactly when the functor preserves
finite colimits. -/
theorem isRightExact_nerveMap_iff_preservesFiniteColimits [HasInitial D] [HasPushouts D]
    (G : D ⥤ D') : IsRightExact (nerveMap G) ↔ PreservesFiniteColimits G :=
  ⟨fun hG ↦ preservesFiniteColimits_of_forall_finite_preservesColimitsOfShape_nerveMap.{v,
    max u v} G hG, fun _ ↦ isRightExact_nerveMap_of_preservesFiniteColimits G⟩

/-- Example: the nerve of a left adjoint functor is right exact. -/
theorem isRightExact_nerveMap_of_isLeftAdjoint (G : D ⥤ D') [G.IsLeftAdjoint] :
    IsRightExact (nerveMap G) :=
  isRightExact_nerveMap_of_preservesFiniteColimits G

/-- Property: a functor between categories whose nerve is right exact preserves initial
objects. -/
theorem isInitial_obj_of_isRightExact_nerveMap (G : D ⥤ D') (hG : IsRightExact (nerveMap G))
    {a : D} (ha : IsInitial a) : Nonempty (IsInitial (G.obj a)) := by
  have hv : (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (G.obj a) :=
    nerveEquiv.injective rfl
  have h : IsStronglyInitial (X := nerve D') (nerveEquiv.symm (G.obj a)) := by
    rw [← hv]
    exact isStronglyInitial_app_of_isRightExact hG
      (fun n σ hσ ↦ nerve_boundary_extension_of_isInitial ha n σ hσ)
  exact ⟨IsInitial.ofUniqueHom
    (fun Y ↦ (nonempty_hom_of_nerve_boundary_one_extension (h 0) Y).some)
    (fun Y f ↦ hom_ext_of_nerve_boundary_two_extension (h 1) _ _)⟩

end Categories

section Types

/-- Non-example: a functor from types to types that adds a fixed nonempty type `W`,
`X ↦ W ⊕ X`, is not right exact: it does not preserve the empty colimit. -/
theorem not_isRightExact_nerveMap_sum (Γ : Type u ⥤ Type u) {W : Type u} [Nonempty W]
    (e : ∀ X : Type u, Γ.obj X ≃ W ⊕ X) : ¬ IsRightExact (nerveMap Γ) := by
  intro hΓ
  have : Nonempty (Γ.obj PEmpty) := ⟨(e PEmpty).symm (Sum.inl (Classical.arbitrary W))⟩
  have hK : ¬ (⊥_ SSet.{u + 1}).IsConnected := fun h ↦
    (isEmpty_initial_obj (op ⦋0⦌)).false h.nonempty.some
  exact not_preservesColimitsOfShape_nerveMap_of_nonempty _ hK Γ (hΓ _)

/-- Example: the free module functor from types to modules over a ring is right exact. -/
theorem isRightExact_nerveMap_free (R : Type u) [Ring R] :
    IsRightExact (nerveMap (ModuleCat.free.{u} R)) :=
  have := (ModuleCat.adj.{u} R).isLeftAdjoint
  isRightExact_nerveMap_of_isLeftAdjoint.{u, u + 1} (ModuleCat.free.{u} R)

end Types

end InfinityCat.RightExactSanity

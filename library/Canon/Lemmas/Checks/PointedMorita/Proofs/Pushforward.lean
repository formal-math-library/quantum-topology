/-
The push-forward of factorization algebras along a continuous map.
-/
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Lemmas.Checks.FactorizationHomology.Proofs.InterClosedCovers
import Canon.Lemmas.Checks.PointedMorita.LineFaces

/-!
# The push-forward of factorization algebras

The push-forward of a factorization algebra `A` on `X` along a continuous map `f : X → Y` has the
value `A(f⁻¹ U)` at an open subset `U` of `Y`. It is a factorization algebra on `Y`: preimages keep
disjoint unions, and the preimages of the members of a cover form a cover.

## Main definitions

* `FactorizationHomology.OpenFam.preimage f`: the preimages of a family of open subsets.

## Main results

* `FactorizationHomology.IsFactorizationAlgebra.pushforward`: push-forwards are factorization
  algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

namespace OpenFam

/-- The functor that takes a family of open subsets of `Y` to the family of their preimages. -/
abbrev preimage (f : C(X, Y)) : OpenFam Y ⥤ OpenFam X :=
  mapOpens (Opens.comap f) fun _ _ h => Disjoint.preimage f h

/-- A coCartesian morphism over an inert map keeps the members that it does not forget. -/
theorem mem_eq_of_isInertEdgeOver {U V : OpenFam X} {g : U ⟶ V}
    (hg : IsInertEdgeOver (proj X) (ComposableArrows.mk₁ g)) {a : Fin U.card} {b : Fin V.card}
    (h : g.1 a = some b) : V.mem b = U.mem a := by
  have hi : ∀ j : Fin V.card, ∃! i : Fin U.card, g.1 i = some j := hg.1
  choose i hi huniq using hi
  let W : OpenFam X := ⟨V.card, fun j => U.mem (i j)⟩
  let w : U ⟶ W := ⟨g.1, fun a j h => le_of_eq (congrArg U.mem (huniq j a h)),
    fun a a' j h h' hne => absurd ((huniq j a h).trans (huniq j a' h').symm) hne⟩
  obtain ⟨k, ⟨hk, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (index X) g).1 hg.2 w
    (𝟙 ((index X).obj V)) (Category.comp_id _)
  refine le_antisymm ?_ (g.2.1 a b h)
  exact (k.2.1 b b (congrFun hk b)).trans (le_of_eq (congrArg U.mem (huniq b a h).symm))

/-- Monotone maps of open subsets take inert morphisms of families to inert morphisms. -/
theorem isInertEdgeOver_mapOpens (P : Opens X →o Opens Y)
    (hP : ∀ U V : Opens X, Disjoint (U : Set X) V → Disjoint (P U : Set Y) (P V))
    {e : (nerve (OpenFam X)) _⦋1⦌} (he : IsInertEdgeOver (proj X) e) :
    IsInertEdgeOver (proj Y) ((nerveMap (mapOpens P hP)).app _ e) := by
  obtain ⟨U, V, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁]
  exact isInertEdgeOver_of_keeps _ he.1 fun a b h => congrArg P (mem_eq_of_isInertEdgeOver he h)

/-- An algebra on the open subsets of `Y` gives one on the open subsets of `X`. -/
theorem isOperadMap_mapOpens (P : Opens X →o Opens Y)
    (hP : ∀ U V : Opens X, Disjoint (U : Set X) V → Disjoint (P U : Set Y) (P V)) {V : SSet.{u}}
    {q : V ⟶ NFin.{u}} {A : nerve (OpenFam Y) ⟶ V} (hA : IsOperadMap (proj Y) q A) :
    IsOperadMap (proj X) q (nerveMap (mapOpens P hP) ≫ A) :=
  ⟨by rw [Category.assoc, hA.1]; rfl, fun e he => hA.2 _ (isInertEdgeOver_mapOpens P hP he)⟩

end OpenFam

/-- The preimages of the opens of a sieve, in the sieve that the preimages of a cover generate. -/
def preimageSieve (f : C(X, Y)) (S : Set (Opens Y)) :
    OpenFam.Sieve S ⥤ OpenFam.Sieve (Opens.comap f '' S) where
  obj W := ⟨Opens.comap f W.open', W.exists_le.elim fun W' h =>
    ⟨_, Set.mem_image_of_mem _ h.1, Opens.comap_mono f h.2⟩⟩
  map g := ⟨Opens.comap_mono f g.down⟩

/-- The preimages of the opens of a sieve are cofinal in the sieve of the preimages. -/
theorem isCofinal_preimageSieve (f : C(X, Y)) (S : Set (Opens Y)) :
    InfinityCat.IsCofinal (nerveMap (preimageSieve f S)) :=
  Checks.isCofinal_nerveMap_of_isCofiltered.{0, u} _ fun V =>
    { cone_objs := fun a b =>
        ⟨StructuredArrow.mk (Y := (⟨a.right.open' ⊓ b.right.open', a.right.exists_le.elim
            fun W' h => ⟨W', h.1, inf_le_left.trans h.2⟩⟩ : OpenFam.Sieve S))
            (PLift.up fun x hx => ⟨a.hom.down hx, b.hom.down hx⟩),
          StructuredArrow.homMk (PLift.up inf_le_left) (Subsingleton.elim _ _),
          StructuredArrow.homMk (PLift.up inf_le_right) (Subsingleton.elim _ _), trivial⟩
      cone_maps := fun a _ _ _ => ⟨a, 𝟙 a, congrArg (𝟙 a ≫ ·) (StructuredArrow.ext _ _
        (Subsingleton.elim _ _))⟩
      nonempty := by
        obtain ⟨_, ⟨W, hW, rfl⟩, h⟩ := V.exists_le
        exact ⟨StructuredArrow.mk (Y := (⟨W, W, hW, le_rfl⟩ : OpenFam.Sieve S)) (PLift.up h)⟩ }

/-- **The push-forward of a factorization algebra along a continuous map is a factorization
algebra.** -/
theorem IsFactorizationAlgebra.pushforward {C : SymmetricMonoidalInfinityCategory.{u}}
    {A : nerve (OpenFam X) ⟶ C.total} (hA : IsFactorizationAlgebra C A) (f : C(X, Y)) :
    IsFactorizationAlgebra C (nerveMap (OpenFam.preimage f) ≫ A) := by
  refine ⟨OpenFam.isOperadMap_mapOpens _ _ hA.1, fun U hU => ?_, fun U S hS h => ?_⟩
  · have hU' : Pairwise fun a a' => Disjoint (((OpenFam.preimage f).obj U).mem a : Set X)
        (((OpenFam.preimage f).obj U).mem a') := fun a a' hne => Disjoint.preimage f (hU hne)
    have key : ∀ (V : Opens X) (e : V = ⨆ a, ((OpenFam.preimage f).obj U).mem a)
        (g : (OpenFam.preimage f).obj U ⟶ OpenFam.single.obj V)
        (_ : g.1 = fun _ => some (0 : Fin 1)),
        ComposableArrows.mk₁ g = ComposableArrows.mk₁ (OpenFam.toUnion _ hU') := by
      rintro V rfl g hg
      exact congrArg _ (Subtype.ext hg)
    have := hA.2.1 _ hU'
    rw [← key (Opens.comap f (⨆ a, U.mem a)) (map_iSup (Opens.comap f) _)
      ((OpenFam.preimage f).map (U.toUnion hU)) rfl] at this
    change IsCoCartesianEdge _ (A.app _ ((nerveMap (OpenFam.preimage f)).app _ _))
    rw [nerveMap_app_mk₁]
    exact this
  · have hin := C.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre C.proj _
    classical
    have hS' : ∀ W ∈ Opens.comap f '' S, W ≤ Opens.comap f U := by
      rintro _ ⟨W, hW, rfl⟩
      exact Opens.comap_mono f (hS W hW)
    obtain ⟨k, c, h₁, h₂, h₃⟩ := hA.2.2 (Opens.comap f U) _ hS' fun t ht => by
      obtain ⟨W, hW, hW'⟩ := h (t.image f) (by
        rw [Finset.coe_image]
        exact Set.image_subset_iff.2 ht)
      rw [Finset.coe_image] at hW'
      exact ⟨_, Set.mem_image_of_mem _ hW, fun x hx => hW' (Set.mem_image_of_mem f hx)⟩
    refine ⟨nerveMap (preimageSieve f S) ▷ Δ[1] ≫ k, c, ?_, h₂.trans ?_,
      ((isCofinal_preimageSieve f S).isColimitCocone_precomp_iff h₃.1).2 h₃⟩
    · rw [Category.assoc, h₁, ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy,
        ← Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
      rfl
    · exact congrArg _ (ComposableArrows.ext₀ rfl)

end FactorizationHomology

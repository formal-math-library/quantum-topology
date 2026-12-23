/-
Operadic colimits and operadic left Kan extensions over the n-fold simplex category.
-/
import Canon.InfinityCat.CompositeAlgebra
import Canon.InfinityCat.EdgeSubcomplex
import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.OverSliceCocone

/-!
# Operadic left Kan extensions from cellular objects

For a map `p : C ⟶ N((Δⁿ)ᵒᵖ)` this file defines the operadic colimits among the cones of active
morphisms in `C`, and the algebras that are operadic left Kan extensions of their restriction to a
simplicial subset.  An algebra over `Δⁿ_{/I}` is composite, in the sense of the source, if it is the
operadic left Kan extension of its restriction to the cellular objects over `I`.

Cones and slices are taken in their alternative form: the cone on `K` is the cylinder `K × Δ[1]`
with the end over `1` collapsed to a point.

## Main definitions

* `ComparisonTheorems.CompositeAlgebra.IsWeakDeltaOperadicColimit p F`: the cone `F` is a weak operadic
  colimit.
* `ComparisonTheorems.CompositeAlgebra.IsDeltaOperadicColimit p F`: it remains one after adding an object,
  in each of the `n` directions and on either side.
* `ComparisonTheorems.CompositeAlgebra.IsDeltaOperadicLeftKanExtension π A p F`: the algebra `F` is the
  operadic left Kan extension of its restriction to `A`.
* `ComparisonTheorems.CompositeAlgebra.IsCellularKanExtension p I M`: the algebra `M` over `Δⁿ_{/I}` is
  the operadic left Kan extension of its restriction to the cellular objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {B C D K L L' : SSet.{u}}

/-! ### Weak operadic colimits -/

/-- The subcategory `C^act` of the active morphisms of `C`, for a map `p : C ⟶ N((Δⁿ)ᵒᵖ)`: the
simplices of `C` all of whose edges lie over active edges. -/
def activePart (p : C ⟶ NDelta.{u} n) : C.Subcomplex :=
  edgeSubcomplex C {e | NDelta.IsActiveEdge (p.app _ e)}

/-- The active morphisms from a diagram `F` to objects over the corolla: the simplices of the slice
of `C^act` under `F` that end in the fibre of `p` over the corolla. -/
noncomputable def activeUnder (p : C ⟶ NDelta.{u} n) (F : L ⟶ (activePart p : SSet.{u})) :
    (altSlice F).Subcomplex :=
  (deltaUnderlying n p).preimage (altSlice.forget F ≫ (activePart p).ι)

/-- Restriction of the active morphisms from a diagram `F : L ⟶ C^act` to objects over the corolla
along a map `j : L' ⟶ L`. -/
noncomputable def activeUnder.restrict (p : C ⟶ NDelta.{u} n) (j : L' ⟶ L)
    (F : L ⟶ (activePart p : SSet.{u})) :
    (activeUnder p F : SSet.{u}) ⟶ activeUnder p (j ≫ F) :=
  Subcomplex.lift ((activeUnder p F).ι ≫ altSlice.restrict j F) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2)

/-- A cone `F` of active morphisms in `C`, for a map `p : C ⟶ N((Δⁿ)ᵒᵖ)`, is a *weak operadic
colimit* of the diagram that it restricts to if restriction is an equivalence from the active
morphisms under the cone to the active morphisms under the diagram, both into objects over the
corolla `([1], …, [1])`.

Convention: for any map p and any number n of directions, where the source has an operad and n = 1; cones and slices are taken in their alternative form, which is equivalent to the usual one.

See more: gepner-haugseng-enriched p.87 -/
def IsWeakDeltaOperadicColimit (p : C ⟶ NDelta.{u} n)
    (F : cone K ⟶ (activePart p : SSet.{u})) : Prop :=
  IsEquivalence (activeUnder.restrict p (coneBase K) F)

/-! ### Operadic colimits -/

/-- The component at a vertex `l` of a natural transformation `a`, given as a map out of the
cylinder on `L`. -/
noncomputable def component (a : L ⊗ Δ[1] ⟶ C) (l : L _⦋0⦌) : C _⦋1⦌ :=
  yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ a)

/-- The morphism of the simplex category in direction `k` of an edge of `N((Δⁿ)ᵒᵖ)`, from the end of
the edge to its start. -/
def directionMap (e : (NDelta.{u} n) _⦋1⦌) (k : Fin n) :
    (ComposableArrows.right e).unop.shape k ⟶ (ComposableArrows.left e).unop.shape k :=
  (ComposableArrows.hom e).unop k

/-- Two edges of `N(Δᵒᵖ)` *cut* their start in two: both start at the same `[m]`, the first is given
by the inclusion of an initial interval `{0, …, i}`, the second by that of the final interval
`{i, …, m}`. -/
def IsCut (e e' : (NDelta.{u} 1) _⦋1⦌) : Prop :=
  ComposableArrows.left e = ComposableArrows.left e' ∧
    IsInertMap (directionMap e 0) ∧ IsInertMap (directionMap e' 0) ∧
    (directionMap e 0).toOrderHom 0 = 0 ∧
    ((directionMap e 0).toOrderHom (Fin.last _) : ℕ) = (directionMap e' 0).toOrderHom 0 ∧
    (directionMap e' 0).toOrderHom (Fin.last _) = Fin.last _

/-- A diagram `H` in `D` *is the sum* `F ⊕ G` of two diagrams, for a map `q : D ⟶ N(Δᵒᵖ)`: there are
natural transformations from `H` to `F` and to `G` whose components are `q`-coCartesian edges over
edges that cut the place of `H` in two, with `F` in front. -/
def IsSum (q : D ⟶ NDelta.{u} 1) (F G H : L ⟶ D) : Prop :=
  ∃ a b : L ⊗ Δ[1] ⟶ D, ι₀ ≫ a = H ∧ ι₁ ≫ a = F ∧ ι₀ ≫ b = H ∧ ι₁ ≫ b = G ∧
    ∀ l : L _⦋0⦌, IsCoCartesianEdge q (component a l) ∧ IsCoCartesianEdge q (component b l) ∧
      IsCut (q.app _ (component a l)) (q.app _ (component b l))

/-- A diagram `F'` in `C` *is a pushforward of* `F` *along the direction* `k`: there is a natural
transformation from `F` to `F'` whose components are `p`-coCartesian edges over active edges that
are invertible in the direction `k`. -/
def IsAxisPushforward (p : C ⟶ NDelta.{u} n) (k : Fin n) (F F' : L ⟶ C) : Prop :=
  ∃ G : L ⊗ Δ[1] ⟶ C, ι₀ ≫ G = F ∧ ι₁ ≫ G = F' ∧ IsActivePushforward p G ∧
    ∀ l : L _⦋0⦌, IsIso (directionMap (p.app _ (component G l)) k)

/-- A cone `F` of active morphisms in `C`, for a map `p : C ⟶ N((Δⁿ)ᵒᵖ)`, is an *operadic colimit*
if it is a weak operadic colimit and, for each direction `k` and each object `X`, the cones `F ⊕ X`
and `X ⊕ F` in the direction `k` are weak operadic colimits.  The sums are formed in the pullback
`r` of `p` along the `k`-th axis, after the places of `F` in the other directions have been
contracted to `[1]` by a pushforward.

Convention: for n = 1 nothing is contracted and this is the source's notion, F itself being its case of X over the one-point ordinal. The source has no other n.

See more: gepner-haugseng-enriched p.87 -/
def IsDeltaOperadicColimit (p : C ⟶ NDelta.{u} n)
    (F : cone K ⟶ (activePart p : SSet.{u})) : Prop :=
  IsWeakDeltaOperadicColimit p F ∧
    ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C)
      (F' H : cone K ⟶ (activePart r : SSet.{u})) (X : D _⦋0⦌),
      IsPullback t r p (NDelta.incl k) →
        IsAxisPushforward p k (F ≫ (activePart p).ι) (F' ≫ (activePart r).ι ≫ t) →
          IsSum r (F' ≫ (activePart r).ι) (const X) (H ≫ (activePart r).ι) ∨
              IsSum r (const X) (F' ≫ (activePart r).ι) (H ≫ (activePart r).ι) →
            IsWeakDeltaOperadicColimit r H

/-! ### Operadic left Kan extensions -/

/-- The active morphisms from objects of `A` to `b`, for a simplicial subset `A` of `B` and a map
`π : B ⟶ N((Δⁿ)ᵒᵖ)`: the simplices of the slice of `B^act` over `b` that start in `A`. -/
noncomputable def activeOver (π : B ⟶ NDelta.{u} n) (A : B.Subcomplex)
    (b : (activePart π : SSet.{u}) _⦋0⦌) : (altSliceOver (yonedaEquiv.symm b)).Subcomplex :=
  A.preimage (altSliceOver.forget _ ≫ (activePart π).ι)

/-- The cone with cone point `b` on the diagram of the objects of `A` with an active morphism
to `b`. -/
noncomputable def activeCone (π : B ⟶ NDelta.{u} n) (A : B.Subcomplex)
    (b : (activePart π : SSet.{u}) _⦋0⦌) :
    cone (activeOver π A b : SSet.{u}) ⟶ (activePart π : SSet.{u}) :=
  coneDesc ((activeOver π A b).ι ▷ Δ[1] ≫ altSliceOver.cocone b) b
    (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const])

/-- A map `F : B ⟶ C`, for maps `π : B ⟶ N((Δⁿ)ᵒᵖ)` and `p : C ⟶ N((Δⁿ)ᵒᵖ)`, *is the operadic left
Kan extension of its restriction to* a simplicial subset `A` of `B` if it is an algebra and, for
every object `b` of `B` over the corolla `([1], …, [1])`, the image under `F` of the cone with cone
point `b` on the objects of `A` with an active morphism to `b` is an operadic colimit.

Convention: for any number n of directions, where the source has n = 1. The source's correspondence is that of the inclusion of A in B.

See more: gepner-haugseng-enriched p.90 ; gepner-haugseng-enriched p.91 -/
def IsDeltaOperadicLeftKanExtension (π : B ⟶ NDelta.{u} n) (A : B.Subcomplex)
    (p : C ⟶ NDelta.{u} n) (F : B ⟶ C) : Prop :=
  IsDeltaAlg π p F ∧ ∀ b : (activePart π : SSet.{u}) _⦋0⦌, π.app _ b.1 = NDelta.corolla n →
    ∃ G : cone (activeOver π A b : SSet.{u}) ⟶ (activePart p : SSet.{u}),
      G ≫ (activePart p).ι = activeCone π A b ≫ (activePart π).ι ≫ F ∧
        IsDeltaOperadicColimit p G

/-- A map `M` from the nerve of the opposite of `Δⁿ_{/I}` to `C`, for `p : C ⟶ N((Δⁿ)ᵒᵖ)`, *is the
operadic left Kan extension of its restriction to the cellular objects* over `I`: the simplicial
subset of `N((Δⁿ_{/I})ᵒᵖ)` is that of the objects with a cellular morphism to `I`.

Convention: a morphism is cellular if it sends each elementary interval {j, j + 1} onto a vertex or an edge {i, i + 1}.

See more: haugseng-higher-morita p.63 ; gepner-haugseng-enriched p.90 -/
def IsCellularKanExtension (p : C ⟶ NDelta.{u} n) (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C) : Prop :=
  IsDeltaOperadicLeftKanExtension (NDelta.overProj I)
    (Subcomplex.range (nerveMap (DeltaN.cellular.{u} I).ι.op)) p M

end ComparisonTheorems.CompositeAlgebra

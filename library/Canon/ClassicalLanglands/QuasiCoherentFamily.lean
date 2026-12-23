import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.Localization
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The family of derived categories of quasi-coherent sheaves

The category of operators of K-flat complexes of quasi-coherent sheaves, with the quasi-isomorphisms
in its fibres inverted, is the family of derived infinity-categories of quasi-coherent sheaves with
derived tensor product and derived pullback.

## Main definitions

* `AlgebraicGeometry.Scheme.KFlatTuple.quasiIso`: the componentwise quasi-isomorphisms.
* `AlgebraicGeometry.Scheme.operatorBase`: the base of such a family.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily`: a map is the family of derived categories.
* `AlgebraicGeometry.Scheme.quasicompactSeparated`: quasi-compact separated schemes over a base.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

namespace ComplexMultilinearMap

open GradedSection

variable {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]

/-- A map of complexes is a multilinear map in one variable over the identity. -/
noncomputable def ofHom {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex X.Modules ℤ}
    (φ : K default ⟶ L) : ComplexMultilinearMap (𝟙 X) K L where
  app U x n := (φ.f n).app U ((x default).component n)
  app_eq_zero U x n h := by
    change (φ.f n).app U _ = 0
    rw [component_of_ne _ (by simpa using h)]
    exact map_zero _
  map_add U x a m v w n := by
    have h := congrArg ((φ.f n).app U) ((ofUnique K).map_add U x a m v w n)
    exact h.trans (_root_.map_add _ _ _)
  map_smul U x a m r v n := by
    have h := congrArg ((φ.f n).app U) ((ofUnique K).map_smul U x a m r v n)
    exact h.trans (Modules.Hom.app_smul (φ.f n) _ _)
  naturality {U V} i x n := by
    have h := congrArg ((φ.f n).app _) ((ofUnique K).naturality i x n)
    refine Eq.trans ?_ h
    exact (NatTrans.naturality_apply (φ.f n).mapPresheaf
      ((TopologicalSpace.Opens.map (𝟙 X : X ⟶ X).base).map i).op _).symm
  leibniz U x n := by
    have h := congrArg ((φ.f (n + 1)).app U) ((ofUnique K).leibniz U x n)
    refine Eq.trans ?_ (h.trans ?_)
    · exact (ConcreteCategory.congr_hom (congrArg (fun t => t.app U) (φ.comm n (n + 1)))
        ((x default).component n))
    · refine (_root_.map_sum ((φ.f (n + 1)).app U).hom _ _).trans ?_
      exact Finset.sum_congr rfl fun a _ => map_zsmul ((φ.f (n + 1)).app U).hom _ _

end ComplexMultilinearMap

namespace KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- The morphism of tuples given by a map of complexes for each entry, over the identity of the
scheme. -/
noncomputable def ofHoms {X : P.FullSubcategory} {n : ℕ}
    {K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory} (φ : ∀ i, K i ⟶ L i) :
    (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨X, n, L⟩ where
  base := 𝟙 X.obj
  index := some
  map j :=
    letI := uniqueFiber j
    ComplexMultilinearMap.ofHom
      (K := fun i : {i : Fin n // some i = some j} => (K i.1).obj) (φ j).hom

variable (P) in
/-- The class of morphisms of tuples that are isomorphic, as arrows, to a tuple of
quasi-isomorphisms over the identity of a scheme: the quasi-isomorphisms in the fibres of the
category of operators.

See more: standard textbooks -/
def quasiIso : MorphismProperty (KFlatTuple P) := fun _ _ f =>
  ∃ (X : P.FullSubcategory) (n : ℕ)
    (K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) (φ : ∀ i, K i ⟶ L i),
    (∀ i, QuasiIso (φ i).hom) ∧ Nonempty (Arrow.mk f ≅ Arrow.mk (ofHoms φ))

end KFlatTuple

variable (S : Scheme.{u})

/-- The schemes over `S` whose structure map is quasi-compact and separated.

See more: standard textbooks -/
def quasicompactSeparated : ObjectProperty (Over S) :=
  fun X => QuasiCompact X.hom ∧ IsSeparated X.hom

variable {S} (P : ObjectProperty (Over S))

/-- The nerve of the product of the opposite of the category of schemes over `S` with the
property `P` and the category of pointed finite sets: the base of a family of symmetric monoidal
infinity-categories over schemes.

See more: standard textbooks -/
noncomputable abbrev operatorBase : SSet.{u + 1} :=
  nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})

/-- A map `q : E ⟶ N(Schᵒᵖ × Fin_*)`, with `L : N(KFlatTuple) ⟶ E` over the base, is the *family
of derived infinity-categories of quasi-coherent sheaves* if `L` exhibits the quasicategory
`E` as a localisation at the quasi-isomorphisms in the fibres.  Over quasi-compact separated schemes
the fibres of such a map are the derived categories; derived tensor product and pullback are its
coCartesian transport.

The class `P` of schemes may be any.  Over a scheme that is not quasi-compact and separated the fibre
is, by convention, the localisation of the K-flat complexes with quasi-coherent terms, whether or not
these resolve every complex.

See more: standard textbooks
Convention: derived categories are presented by K-flat complexes with quasi-coherent terms, which resolve every complex on quasi-compact separated schemes; on others this is a default. The family has the universal property of their localisation; that it is a coCartesian fibration is a theorem, not assumed. -/
structure IsDerivedQCohFamily {E : SSet.{u + 1}}
    (L : nerve (KFlatTuple P) ⟶ E)
    (q : E ⟶ operatorBase P) : Prop where
  /-- The localisation lies over the base. -/
  comp_proj : L ≫ q = nerveMap (KFlatTuple.proj.{u} (P := P))
  /-- The map is a localisation at the fibrewise quasi-isomorphisms; in particular its target is a
  quasicategory. -/
  isLocalization :
    InfinityCat.IsLocalization L
      {e | KFlatTuple.quasiIso P (e : ComposableArrows _ 1).hom}

end AlgebraicGeometry.Scheme

import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.ClassicalLanglands.QuasiCoherentFamily

/-!
# The symmetric monoidal derived category of quasi-coherent sheaves and pullback

In a family of derived infinity-categories of quasi-coherent sheaves, the simplices over one
scheme form a symmetric monoidal infinity-category over pointed finite sets, and coCartesian
transport along a morphism of schemes is derived pullback, as a symmetric monoidal functor.

## Main definitions

* `AlgebraicGeometry.Scheme.schemeFibreProj q X`: the structure map of the simplices over `X`, for
  a family of derived categories that of `D(X)^⊗`.
* `AlgebraicGeometry.Scheme.IsSymMonPullback q f G`: symmetric monoidal derived pullback.
* `AlgebraicGeometry.Scheme.isQuasicoherentComplex X`: complexes of quasi-coherent sheaves.
* `AlgebraicGeometry.Scheme.KFlatTuple.single X`: K-flat complexes on `X` as tuples of length one.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

namespace AlgebraicGeometry.Scheme

/-- A cochain complex of `O_X`-modules is a *complex of quasi-coherent sheaves* if each of its
terms is quasi-coherent.

See more: standard textbooks -/
def isQuasicoherentComplex (X : Scheme.{u}) : ObjectProperty (CochainComplex X.Modules ℤ) :=
  fun K => ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n)

/-- K-flat complexes of quasi-coherent sheaves are complexes of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_le (X : Scheme.{u}) :
    isKFlatQuasicoherent X ≤ isQuasicoherentComplex X :=
  fun _ h => h.1

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

namespace KFlatTuple

open ComplexMultilinearMap GradedSection

/-- Composition of tuples of chain maps is composition of the chain maps. -/
theorem ofHoms_comp {X : P.FullSubcategory} {n : ℕ}
    {K L M : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (φ : ∀ i, K i ⟶ L i) (ψ : ∀ i, L i ⟶ M i) :
    ofHoms (fun i => φ i ≫ ψ i) = ofHoms φ ≫ ofHoms ψ := by
  refine Hom.ext' (Category.id_comp _).symm rfl fun j U x m => heq_of_eq ?_
  let : Unique {i : Fin n // some i = some j} := uniqueFiber j
  symm
  refine Eq.trans (congrArg₂ (fun t y => t • y)
    (congrArg Int.negOnePow (koszulExponent_eq_zero _ _ fun p q _ hlt => ?_)) rfl) ?_
  · exact (lt_irrefl _) (lt_of_lt_of_eq hlt
      ((uniqueFiber j).uniq _ |>.trans ((uniqueFiber j).uniq _).symm))
  · refine (congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans ((one_smul _ _).trans ?_)
    change ((ψ j).hom.f m).app U (GradedSection.component
      ((ComplexMultilinearMap.ofHom (K := fun i : {i : Fin n // some i = some j} => (K i.1).obj)
        (φ j).hom).out U fun a => x a.1) m) =
      ((ψ j).hom.f m).app U (((φ j).hom.f m).app U ((x j).component m))
    refine congrArg _ ?_
    by_cases h : ∑ a : {i : Fin n // some i = some j}, (x a.1).1 = m
    · rw [out_eq _ U _ h]
      exact component_self _
    · refine (component_of_ne _ h).trans ?_
      exact ((ComplexMultilinearMap.ofHom (K := fun i : {i : Fin n // some i = some j} =>
        (K i.1).obj) (φ j).hom).app_eq_zero U _ m h).symm

/-- A K-flat complex on `X` as a tuple of length one, as a functor to the category of operators.

See more: standard textbooks -/
noncomputable def single (X : P.FullSubcategory) :
    (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤ KFlatTuple P where
  obj K := ⟨X, 1, fun _ => K⟩
  map φ := ofHoms fun _ => φ
  map_id _ := Hom.ext' rfl rfl fun _ _ _ _ => heq_of_eq rfl
  map_comp φ ψ := ofHoms_comp (fun _ => φ) (fun _ => ψ)

end KFlatTuple

variable {E : SSet.{u + 1}} (q : E ⟶ operatorBase P)

/-- The structure map to pointed finite sets of the simplices over a scheme `X`, for any map `q` to
the base.  When `q` is a family of derived categories of quasi-coherent sheaves, it is the symmetric
monoidal infinity-category `D(X)^⊗`: the derived category of quasi-coherent sheaves on `X` with its
derived tensor product.  For other `q` it need not be one: the identity of the base gives the nerve
of the pointed finite sets.

See more: standard textbooks
Convention: the construction is relative to a map `q` to the base, which may be any; it gives the derived category of `X` with its derived tensor product only when `q` is a family of derived categories of quasi-coherent sheaves (`IsDerivedQCohFamily`). -/
noncomputable abbrev schemeFibreProj (X : P.FullSubcategory) :
    (schemeFibre q X : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  (schemeFibre q X).ι ≫ q ≫ operatorBase.toFinPointed

/-- A map `G` from the simplices over `X` to those over `Y` is a *symmetric monoidal derived
pullback* along `f : Y ⟶ X` if it lies over pointed finite sets and there is a transformation in
the family to it from the inclusion of the simplices over `X`, lying over the edge of schemes
given by `f` and fixing the pointed finite sets, all whose components are coCartesian edges.  The
condition makes sense for any map `q` to the base; this coCartesian transport is derived pullback,
as a symmetric monoidal functor, when `q` is a family of derived categories of quasi-coherent
sheaves.

See more: standard textbooks -/
def IsSymMonPullback {X Y : P.FullSubcategory} (f : Y ⟶ X)
    (G : (schemeFibre q X : SSet.{u + 1}) ⟶ schemeFibre q Y) : Prop :=
  G ≫ schemeFibreProj q Y = schemeFibreProj q X ∧
    ∃ h : (schemeFibre q X : SSet.{u + 1}) ⊗ Δ[1] ⟶ E,
      ι₀ ≫ h = (schemeFibre q X).ι ∧ ι₁ ≫ h = G ≫ (schemeFibre q Y).ι ∧
      h ≫ q ≫ operatorBase.toSchemes = snd _ _ ≫
        yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge ∧
      h ≫ q ≫ operatorBase.toFinPointed = fst _ _ ≫ schemeFibreProj q X ∧
      ∀ v, IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h))

end AlgebraicGeometry.Scheme

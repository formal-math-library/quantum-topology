import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Mathlib.Algebra.Homology.ShortComplex.Ab

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- `Γₑₜ X`: the global-sections functor `F ↦ F(X)` on abelian sheaves on `X_et` (evaluation at
the final object `𝟙 : X → X`), whose right derived functors are `X.etaleCohomology`. -/
local notation "Γₑₜ" X:max => sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat ⋙
  CategoryTheory.Functor.obj (CategoryTheory.evaluation _ AddCommGrpCat) (op (Etale.mk (𝟙 X)))

/-- The *Čech cohomology* `Ȟ^r(X, P) = colim_𝒰 Ȟ^r(𝒰, P)` of a presheaf `P` of abelian groups on
`X_et`: the direct limit, over the étale coverings `𝒰 = (Uᵢ → X)` of `X` ordered by refinement,
of the Čech cohomology groups `Ȟ^r(𝒰, P)` relative to `𝒰`.
Original citation: Milne, Lectures on Étale Cohomology, §10.
See more: Stacks Project, Tag 03P0; Nicolaescu, Lectures on the Geometry of Manifolds.
Catalogue: nt-con-ech-cohomology-2. -/
noncomputable def etaleCechCohomology (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (r : ℕ) :
    AddCommGrpCat.{u + 1} :=
  (smallEtaleTopology X).toPrecoverage.cechCohomology (Etale.mk (𝟙 X)) P r

/-- A *comparison map* `H¹(X_et, F) → Ȟ¹(X, F)` for a sheaf `F` of abelian groups on `X_et`,
given by Milne's recipe: for an exact `0 → F → I → G → 0` with `I` injective, `s ∈ H¹(X_et, F)`
the image of `t ∈ G(X)`, a covering `(Uᵢ → X)` on which `t|Uᵢ` lifts to `t̃ᵢ ∈ I(Uᵢ)`, the class
`s` goes to the class of the Čech `1`-cocycle `s_{ij} = t̃ⱼ|U_{ij} − t̃ᵢ|U_{ij}`. Here `I → G` is
`I⁰ → ker(I¹ → I²)` in an injective resolution `F → I^•`, `H¹(X_et, F)` is computed by it, and
`H¹(X_et, F)` is lifted to the universe of `Ȟ¹(X, F)`.
Original citation: Milne, Lectures on Étale Cohomology, §10.
See more: Stacks Project, chapter Cohomology of Sheaves.
Catalogue: nt-con-comparison-map-h-1-x-f-1-x-f. -/
structure CechComparisonOne (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) where
  /-- The map `H¹(X_et, F) → Ȟ¹(X, F)`; the target is `X.etaleCechCohomology F.obj 1`, written
  out. -/
  hom : AddCommGrpCat.uliftFunctor.{u + 1, u}.obj ((X.etaleCohomology 1).obj F) ⟶
    (smallEtaleTopology X).toPrecoverage.cechCohomology (Etale.mk (𝟙 X)) F.obj 1
  /-- Milne's recipe: for an injective resolution `R`, a `1`-cocycle `z` of `R^•(X)`, an étale
  covering `𝒰`, local lifts `yᵢ ∈ R⁰(Uᵢ)` with `d⁰yᵢ = z|Uᵢ`, and the Čech `1`-cocycle `c` of `F`
  with `c_{ij} ↦ yⱼ|U_{ij} − yᵢ|U_{ij}` in `R⁰(U_{ij})`, the class of `z` goes to that of `c`. -/
  hom_apply (R : InjectiveResolution F)
    (z : AddMonoidHom.ker (((((Γₑₜ X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      R.cocomplex).sc 1).g.hom))
    (𝒰 : X.EtaleCovering) (y : ∀ i : 𝒰.I₀, (R.cocomplex.X 0).obj.obj (op (𝒰.X i)))
    (hy : ∀ i, (R.cocomplex.d 0 1).hom.app (op (𝒰.X i)) (y i) =
      (R.cocomplex.X 1).obj.map (𝒰.f i).op z.1)
    (c : AddMonoidHom.ker ((𝒰.cechComplex F.obj).sc 1).g.hom)
    (hc : ∀ i : Fin 2 → 𝒰.I₀,
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ R.ι.f 0).hom.app _
          (Pi.π (fun i : Fin 2 → 𝒰.I₀ => F.obj.obj (op (∏ᶜ fun a => Over.mk (𝒰.f (i a))).left))
            i c.1) =
        (R.cocomplex.X 0).obj.map (Pi.π (fun a => Over.mk (𝒰.f (i a))) 1).left.op (y (i 1)) -
          (R.cocomplex.X 0).obj.map (Pi.π (fun a => Over.mk (𝒰.f (i a))) 0).left.op (y (i 0))) :
    hom (ULift.up ((R.isoRightDerivedObj (Γₑₜ X) 1).inv
      (((((Γₑₜ X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        R.cocomplex).sc 1).abHomologyIso.inv (QuotientAddGroup.mk z)))) =
      colimit.ι ((smallEtaleTopology X).toPrecoverage.cechCohomologyDiagram (Etale.mk (𝟙 X))
        F.obj 1) (op 𝒰)
        (ULift.up (((𝒰.cechComplex F.obj).sc 1).abHomologyIso.inv (QuotientAddGroup.mk c)))

end AlgebraicGeometry.Scheme

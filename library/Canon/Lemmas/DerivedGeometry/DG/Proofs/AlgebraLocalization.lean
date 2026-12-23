import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.LocalisedModules
import Canon.Lemmas.DerivedGeometry.Postnikov.Diagrams
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.Proofs.Localisation

/-!
# The infinity-category of dg algebras as a localisation of all connective algebras

Over a `ℚ`-algebra the infinity-category of connective commutative dg algebras, defined by semifree
algebras, is the localisation of the ordinary category of all connective commutative dg algebras at
the quasi-isomorphisms.  An algebra goes to its semifree resolution.

## Main definitions and results

* `DerivedGeometry.homologyBijections k`: the quasi-isomorphisms.
* `DerivedGeometry.isLocalizationAt_resolveFunctor`: the localisation, for every category of dg
  algebras without homology in negative degrees that contains the semifree ones.
* `DerivedGeometry.isLocalization_dgAlgebra`: the localisation of the connective algebras.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat CoherentNerve

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The maps of dg algebras that are bijective on homology. -/
def homologyBijections : MorphismProperty (CommDGAlgCat.{u} k) :=
  fun _ _ f => IsHomologyBijective f

/-- The connective dg algebras: those without elements of negative degree. -/
def connectiveAlgebras : ObjectProperty (CommDGAlgCat.{u} k) :=
  fun A => ∀ m < 0, A.obj.deg m = ⊥

variable [Algebra ℚ k]

/-- The maps from the resolutions of algebras. -/
def resolutionToAlgebra :
    resolveFunctor ⋙ semifreeToMaps k ⋙ inducedFunctor _ ⟶ 𝟭 (CommDGAlgCat.{u} k) where
  app A := resolutionProj A
  naturality A B f := (congrArg (· ≫ resolutionProj B) (underlyingAlgMap_homOfMap
    (X := resolvedAlgebra A) (Y := resolvedAlgebra B) (resolutionMap f))).trans
      (resolutionMap_proj f)

/-- The maps from the resolutions of semifree algebras. -/
def resolutionToSemifree :
    (semifreeToMaps k ⋙ inducedFunctor _) ⋙ resolveFunctor ⟶ 𝟭 (semifreeAlgebras k).Obj where
  app R := homOfMap (X := resolvedAlgebra R.1) (resolutionProj R.1)
  naturality R S f := (homOfMap_comp (X := resolvedAlgebra R.1) (Y := resolvedAlgebra S.1) (Z := S)
    _ _).symm.trans ((congrArg (homOfMap (X := resolvedAlgebra R.1) (Y := S))
      (resolutionMap_proj (underlyingAlgMap f))).trans
        ((homOfMap_comp (X := resolvedAlgebra R.1) (Y := R) (Z := S) _ _).trans
          (congrArg (homOfMap (X := resolvedAlgebra R.1) (Y := R) (resolutionProj R.1) ≫ ·)
            (homOfMap_underlyingAlgMap f))))

variable {k}

/-- **The infinity-category of dg algebras is the localisation at the quasi-isomorphisms** of every
category of dg algebras without homology in negative degrees that contains the semifree ones. -/
theorem isLocalizationAt_resolveFunctor {P : ObjectProperty (CommDGAlgCat.{u} k)}
    (hP : ∀ A, P A → ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, A.obj.d a = 0 → ∃ b, A.obj.d b = a)
    (hS : ∀ R, IsSemifree R → P R) :
    IsLocalizationAt (nerveEdges ((homologyBijections k).inverseImage P.ι))
      (nerveMap (P.ι ⋙ resolveFunctor) ≫ ofNerve (semifreeAlgebras k).Obj) := by
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have hp (A) (hA : P A) : IsHomologyBijective (resolutionProj A) :=
    isHomologyBijective_resolutionProj_of_exact (hP A hA)
  let s : (semifreeAlgebras k).Obj ⥤ P.FullSubcategory :=
    P.lift (semifreeToMaps k ⋙ inducedFunctor _) fun R => hS _ R.2
  let η : (P.ι ⋙ resolveFunctor) ⋙ s ⟶ 𝟭 _ :=
    { app A := P.homMk (resolutionProj A.1)
      naturality A B f := P.hom_ext ((resolutionToAlgebra k).naturality f.hom) }
  refine isLocalizationAt_nerveMap_comp_of_replacement (isLocalizationAt_semifreeAlgebras k)
    (P.ι ⋙ resolveFunctor) s (fun A B f hf => (hp _ B.2).of_trans
      (((resolutionToAlgebra k).naturality f.hom).symm ▸ (hp _ A.2).trans hf))
    (fun R S f hf => hf) η (fun A => hp _ A.2) (resolutionToSemifree k) fun R => ?_
  change IsHomologyBijective
    (underlyingAlgMap (homOfMap (X := resolvedAlgebra R.1) (Y := R) (resolutionProj R.1)))
  rw [underlyingAlgMap_homOfMap]
  exact hp _ (hS _ R.2)

variable (k) in
/-- **The infinity-category of dg algebras is the localisation of the category of connective
commutative dg algebras at the quasi-isomorphisms**: an algebra goes to its semifree resolution. -/
theorem isLocalization_dgAlgebra :
    IsLocalization (D := DGAlgebra k)
      (nerveMap ((connectiveAlgebras k).ι ⋙ resolveFunctor) ≫ ofNerve (semifreeAlgebras k).Obj)
      {e | nerveEdges ((homologyBijections k).inverseImage (connectiveAlgebras k).ι) e} := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  exact isLocalization_of_isLocalizationAt_mem (isLocalizationAt_resolveFunctor
    (fun A hA m hm a ha _ => ⟨0, (map_zero _).trans
      ((Submodule.eq_bot_iff _).1 (hA m hm) a ha).symm⟩) fun R hR => hR.deg_eq_bot)

end DerivedGeometry

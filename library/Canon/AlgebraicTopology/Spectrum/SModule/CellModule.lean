import Canon.AlgebraicTopology.Spectrum.SModule.RModule

/-!
# Cell R-modules

For an S-algebra `R` the sphere `R`-modules are the free `R`-modules `R ∧ (S ∧ 𝕃S^q)` on the sphere
spectra, `q ∈ ℤ`, and their cones are the free `R`-modules on the cones `CS^q`. A cell `R`-module
is built from the zero module in countably many rounds, each attaching cones along wedges of
maps out of sphere modules.

## Main definitions

* `CoordinateFree.LSmashStructure.sphereCell`: the inclusion of a sphere module in its cone.
* `CoordinateFree.LSmashStructure.SAlgebra.IsCellRModule`: cell `R`-modules.
-/

universe u v

open CategoryTheory Limits HomotopicalAlgebra unitInterval

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}

/-- The map of free `R`-modules of a map of spectra. -/
def LSmashStructure.freeRModuleMap (L : LSmashStructure 𝕃) (R : L.SAlgebra)
    {X Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)} (f : X ⟶ Y) :
    L.freeRModule R X ⟶ L.freeRModule R Y :=
  L.smashRModuleMap R ((L.smash.obj L.sphere).map (𝕃.free.map f))

/-- The inclusion `S_R^q → CS_R^q` of a sphere `R`-module in its cone, `q ∈ ℤ`: the free module
functor on the inclusion `S^q → CS^q = S^q ∧ I`. -/
def LSmashStructure.sphereCell (L : LSmashStructure 𝕃) (R : L.SAlgebra)
    (a : Σ q : ℤ, Σ S : IntSphereSpectrum.{u, v} (IndexingSet.univ : IndexingSet U) q,
      SmashWithSpace.{u, 0, v} S.spectrum (1 : I)) :
    L.freeRModule R a.2.1.spectrum ⟶ L.freeRModule R a.2.2.spectrum :=
  L.freeRModuleMap R a.2.2.coneInclusion

namespace LSmashStructure.SAlgebra

variable {L : LSmashStructure 𝕃} (R : L.SAlgebra)

/-- `M` is a *cell `R`-module*: it is the colimit of a sequence from an initial `R`-module, each
step of which attaches cones `CS_R^q` along a wedge of maps out of the spheres `S_R^q`.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.67.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §6, after eq.
(5) and before Theorem 6.8 -/
def IsCellRModule : ObjectProperty R.Mod := fun M =>
  ∃ (X : R.Mod) (hX : IsInitial X),
    Nonempty (RelativeCellComplex.{v} (fun _ : ℕ => L.sphereCell R) (hX.to M))

end LSmashStructure.SAlgebra

end CoordinateFree

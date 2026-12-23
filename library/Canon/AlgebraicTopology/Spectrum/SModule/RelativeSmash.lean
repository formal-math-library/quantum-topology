import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule
import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries

/-!
# The relative smash product of modules over an S-algebra

For an S-algebra `R`, a right `R`-module `M` and a left `R`-module `N`, the relative smash product
`M ∧_R N` is the coequalizer, in the category of S-modules, of the two maps from `M ∧_S R ∧_S N`
to `M ∧_S N` given by the action of `R` on `M` and by its action on `N`.

## Main definitions

* `CoordinateFree.LSmashStructure.SAlgebra.RelativeSmash M N`: a relative smash product of `M`
  and `N` over `R`, an S-module with its quotient map from `M ∧_S N`.
-/

universe u v

open CategoryTheory Limits

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

namespace LSmashStructure.SAlgebra

/-- The S-module `M ∧_S N` of a right `R`-module `M` and a left `R`-module `N`. -/
abbrev smashSModule (M : R.RightMod) (N : R.Mod) : L.SModule :=
  ⟨(L.smash.obj M.carrier).obj N.obj.carrier, L.isSModule_smash M.isSModule _⟩

/-- The S-module `M ∧_S R ∧_S N`, bracketed as `(M ∧_S R) ∧_S N`. -/
abbrev smashSModule₃ (M : R.RightMod) (N : R.Mod) : L.SModule :=
  ⟨(L.smash.obj ((L.smash.obj M.carrier).obj R.carrier.obj)).obj N.obj.carrier,
    L.isSModule_smash (L.isSModule_smash M.isSModule _) _⟩

/-- The map `μ ∧ id_N : M ∧_S R ∧_S N → M ∧_S N` of S-modules, for the action `μ` of `R`
on `M`. -/
def smashActLeft (M : R.RightMod) (N : R.Mod) : smashSModule₃ M N ⟶ smashSModule M N :=
  ObjectProperty.homMk ((L.smash.map M.ract).app N.obj.carrier)

/-- The map `id_M ∧ ν : M ∧_S R ∧_S N → M ∧_S N` of S-modules, for the action `ν` of `R` on `N`:
the associativity isomorphism followed by `M ∧ ν`. -/
def smashActRight (M : R.RightMod) (N : R.Mod) : smashSModule₃ M N ⟶ smashSModule M N :=
  ObjectProperty.homMk ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
    (L.smash.obj M.carrier).map N.obj.act)

/-- A relative smash product `M ∧_R N` of a right `R`-module `M`, with action
`μ : M ∧_S R → M`, and a left `R`-module `N`, with action `ν : R ∧_S N → N`, over an S-algebra
`R`: an S-module `obj` with a map `π : M ∧_S N → obj`, the quotient map, that is a coequalizer
in the category of S-modules of the two maps `μ ∧ id_N` and `id_M ∧ ν` from `M ∧_S R ∧_S N` to
`M ∧_S N`.

Convention: S-modules are those of any smash structure `L` on the algebras of a monad on spectra; a coequalizer is a colimit cofork of S-modules, unique up to unique isomorphism, its existence not assumed; `M ∧_S R ∧_S N` is `(M ∧ R) ∧ N`, so `id_M ∧ ν` follows the associativity isomorphism.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 7.1
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.71.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
7.1 -/
structure RelativeSmash (M : R.RightMod) (N : R.Mod) where
  /-- The S-module `M ∧_R N`. -/
  obj : L.SModule
  /-- The quotient map `M ∧_S N → M ∧_R N`. -/
  π : smashSModule M N ⟶ obj
  /-- The quotient map has the same composite with `μ ∧ id_N` and with `id_M ∧ ν`. -/
  condition : smashActLeft M N ≫ π = smashActRight M N ≫ π
  /-- The quotient map is a coequalizer of `μ ∧ id_N` and `id_M ∧ ν` among S-modules. -/
  isColimit : IsColimit (Cofork.ofπ π condition)

end LSmashStructure.SAlgebra

end CoordinateFree

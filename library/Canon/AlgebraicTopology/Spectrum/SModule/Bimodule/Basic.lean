/-
Right modules and bimodules over S-algebras, and the smash product over an S-algebra.
-/
import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries
import Canon.AlgebraicTopology.Spectrum.SModule.RModule
import Canon.Lemmas.StableHomotopy.SModuleCoequalizer

/-!
# Right modules, bimodules and the smash product over an S-algebra

Throughout, `L` is a smash structure on the algebras of a monad on spectra and `R`, `R'` are
S-algebras for `L`. A bimodule is a left and a right module on the same S-module with commuting
actions. The smash product `M ∧_R N` of a right and a left `R`-module is the coequalizer of the two
actions of `R`.

## Main definitions

* `SAlgebra.RightMod`, `SAlgebra.Bimod`: right modules and bimodules.
* `SAlgebra.relSmash`, `SAlgebra.relSmashπ`: the coequalizer `M ∧_R N` and its quotient map.

## Main results

* `SAlgebra.isSModule_relSmash`: `M ∧_R N` is an S-module.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

/-- A *right module* over an S-algebra `R`: an S-module `M` with an action `ρ : M ∧ R → M` that is
associative, `ρ ∘ (ρ ∧ 1) = ρ ∘ (1 ∧ φ) ∘ α` on `(M ∧ R) ∧ R`, and unital,
`ρ ∘ (1 ∧ η) = λ ∘ τ` on `M ∧ S`, for the product `φ` and the unit `η` of `R`.

Convention: S-modules and S-algebras are those of any smash structure `L` on the algebras of a monad on spectra; the usual case is that of the linear isometries monad.
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.50.
See more: Schwede–Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082, §3,
opening -/
structure RightMod (R : L.SAlgebra) where
  /-- The underlying object `M`. -/
  carrier : 𝕃.Algebra
  /-- The action `ρ : M ∧ R → M`. -/
  ract : (L.smash.obj carrier).obj R.carrier.obj ⟶ carrier
  /-- The action is associative. -/
  ract_assoc : (L.smash.map ract).app R.carrier.obj ≫ ract =
    (L.assoc carrier R.carrier.obj R.carrier.obj).hom ≫ (L.smash.obj carrier).map R.mul ≫ ract
  /-- The action is unital. -/
  ract_unit : (L.smash.obj carrier).map R.unit ≫ ract = (L.braid carrier L.sphere).hom ≫
    L.unitMap.app carrier
  /-- The underlying object is an S-module. -/
  isSModule : L.IsSModule carrier

/-- An *`(R, R')`-bimodule*: an S-module `M` that is a left `R`-module, with action `μ`, and a
right `R'`-module, with action `ρ`, such that the actions commute: `μ ∘ (1 ∧ ρ) ∘ α` and
`ρ ∘ (μ ∧ 1)` are the same map `(R ∧ M) ∧ R' → M`.

Convention: as for right modules, `L` is any smash structure on the algebras of a monad on spectra, and `R ∧ M ∧ R'` is bracketed from the left.
See more: Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286, Definition 11.1
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.72.
See more: Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286, Definition 11.1 -/
structure Bimod (R R' : L.SAlgebra) extends L.ModuleSpectrum R.unit R.mul, R'.RightMod where
  /-- The two actions commute. -/
  comm : (L.assoc R.carrier.obj carrier R'.carrier.obj).hom ≫
    (L.smash.obj R.carrier.obj).map ract ≫ act =
    (L.smash.map act).app R'.carrier.obj ≫
      (RightMod.mk carrier ract ract_assoc ract_unit isSModule).ract

variable {R : L.SAlgebra} [HasCoequalizers 𝕃.Algebra]

/-- The object `M ∧_R N`: the coequalizer of the two maps `(M ∧ R) ∧ N ⇉ M ∧ N` that act on `M`
and on `N`. It is an S-module by `isSModule_relSmash`. -/
def relSmash (M : R.RightMod) (N : R.Mod) : 𝕃.Algebra :=
  coequalizer ((L.smash.map M.ract).app N.obj.carrier)
    ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫ (L.smash.obj M.carrier).map N.obj.act)

/-- The quotient map `M ∧ N → M ∧_R N` from the smash product of a right `R`-module `M`, with
action `ρ`, and a left `R`-module `N`, with action `ν`, to their smash product over `R`, the
coequalizer of `ρ ∧ 1` and `1 ∧ ν` on `M ∧ R ∧ N`.

Convention: `L` is any smash structure on the algebras of a monad on spectra, the usual case being that of the linear isometries monad; coequalizers of algebras over the monad are assumed to exist; the one formed there is an S-module, so it is also the coequalizer in the category of S-modules.
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.71.
See more: May, Operadic tensor products and smash products, §10 -/
def relSmashπ (M : R.RightMod) (N : R.Mod) : (L.smash.obj M.carrier).obj N.obj.carrier ⟶
  relSmash M N :=
  coequalizer.π _ _

/-- The quotient map has equal composites with the two actions. -/
@[reassoc]
theorem relSmashπ_condition (M : R.RightMod) (N : R.Mod) :
    (L.smash.map M.ract).app N.obj.carrier ≫ relSmashπ M N =
      ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
        (L.smash.obj M.carrier).map N.obj.act) ≫
        relSmashπ M N :=
  coequalizer.condition _ _

/-- Maps out of `M ∧_R N` agree if they agree on `M ∧ N`. -/
theorem relSmash_hom_ext {M : R.RightMod} {N : R.Mod} {Z : 𝕃.Algebra} {a b : relSmash M N ⟶ Z}
    (h : relSmashπ M N ≫ a = relSmashπ M N ≫ b) : a = b :=
  coequalizer.hom_ext h

/-- The smash product over `R` of a right and a left module is an S-module. -/
theorem isSModule_relSmash (M : R.RightMod) (N : R.Mod) : L.IsSModule (relSmash M N) :=
  L.isSModule_of_isColimit_cofork (colimit.cocone (parallelPair _ _)) (colimit.isColimit _)
    (L.isSModule_smash (L.isSModule_smash M.isSModule _) _) (L.isSModule_smash M.isSModule _)

end LSmashStructure.SAlgebra

end CoordinateFree

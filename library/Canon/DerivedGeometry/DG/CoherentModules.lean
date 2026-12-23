import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.ModuleObjects

/-!
# Coherent modules and ind-coherent modules over one algebra

Inside the infinity-category of modules over a semifree algebra `R`: the coherent modules, the
connective and coconnective ones, and the Ind-category of the coherent ones, which is the
infinity-category of ind-coherent sheaves on the affine derived scheme of `R`.

## Main definitions

* `DerivedGeometry.coherentModuleObjects R`, `DerivedGeometry.coherentModules R` with
  `coherentModulesIncl R`;
* `DerivedGeometry.connectiveModuleObjects R`, `DerivedGeometry.coconnectiveModuleObjects R`;
* `DerivedGeometry.indCoherentModules R`.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The coherent modules over `R`: those with homology in finitely many degrees, finitely
generated over `H₀(R)` in each.  When `H₀(R)` is Noetherian, as for `R` almost of finite type, they
are the bounded complexes with coherent homology, the coherent sheaves on the affine derived scheme
of `R` (Gaitsgory and Rozenblyum, volume I, page 217).  Here `k` is any commutative ring; in the
source it is a field of characteristic zero.

See more: standard textbooks
Convention: finitely generated stands for coherent, which is the same over the algebras of the source: they are almost of finite type, so that H₀(R) is Noetherian. For other R, outside its domain, this is a default value. The semifree modules that present them are read. -/
def coherentModuleObjects : Set ((moduleCategory R) _⦋0⦌) :=
  {x | ∀ a, ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.IsCoherent}

/-- The infinity-category of coherent modules over `R`, the coherent sheaves on its affine derived
scheme when `R` is almost of finite type.  Here `k` is any commutative ring; in the source it is a
field of characteristic zero.

See more: standard textbooks
Convention: the full subcategory of all modules on the coherent ones. For R not almost of finite type, outside the domain of the source, coherent has its default value, finitely generated homology in finitely many degrees. -/
noncomputable abbrev coherentModules : SSet.{u + 1} :=
  InfinityCat.fullSubcomplex (moduleCategory R) (coherentModuleObjects R)

/-- The inclusion of the coherent modules in all modules, `Coh ⊂ QCoh` for the affine derived scheme
of an algebra `R` almost of finite type.  Here `k` is any commutative ring; in the source it is a
field of characteristic zero.

See more: standard textbooks
Convention: for R not almost of finite type, outside the domain of the source, coherent has its default value, finitely generated homology in finitely many degrees. -/
noncomputable abbrev coherentModulesIncl : coherentModules R ⟶ moduleCategory R :=
  (InfinityCat.fullSubcomplex (moduleCategory R) (coherentModuleObjects R)).ι

/-- The connective modules over `R`: those without homology in negative degrees.

See more: standard textbooks
Convention: homological degrees, so these are the modules of cohomological degrees at most zero. -/
def connectiveModuleObjects : Set ((moduleCategory R) _⦋0⦌) :=
  {x | ∀ a, ∀ i : ℤ, i < 0 →
    ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes i}

/-- The coconnective modules over `R`: those without homology in positive degrees.

See more: standard textbooks
Convention: homological degrees, so these are the modules of cohomological degrees at least zero. -/
def coconnectiveModuleObjects : Set ((moduleCategory R) _⦋0⦌) :=
  {x | ∀ a, ∀ i : ℤ, 0 < i →
    ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes i}

/-- The infinity-category of ind-coherent sheaves on the affine derived scheme of `R`: the
Ind-category of its coherent modules.  Here `k` is any commutative ring; in the source it is a field
of characteristic zero.

See more: standard textbooks
Convention: a full subcategory of the presheaves on the coherent modules; small means of the universe of k, the coherent modules being a category one universe up. For R not almost of finite type, outside the domain of the source, coherent has its default value. -/
noncomputable abbrev indCoherentModules : (SSet.presheaves.{u} (coherentModules R)).Subcomplex :=
  SSet.indCategory (coherentModules R) Cardinal.aleph0.{u} Cardinal.isRegular_aleph0

end DerivedGeometry

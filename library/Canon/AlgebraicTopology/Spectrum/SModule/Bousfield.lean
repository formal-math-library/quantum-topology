import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# Bousfield localisation of modules over an S-algebra

For an S-algebra `R` and a right `R`-module `E` such that `E ∧_R −` keeps weak equivalences, the
classes of maps and objects by which left `R`-modules are localised at `E`.

The source (Elmendorf–Kriz–Mandell–May, VIII.1, pages 155 and 156) localises at a cell module, for
which `E ∧_R −` keeps weak equivalences by Theorem III.3.8 there (page 60). Over a general smash
structure, which need not know any cells, that property itself is asked of `E`. For a right module
without it, weakly equivalent modules can have different `E`-homology.

## Main definitions

* `ComplementaryLemmas.FlatRightMod R`: the right `R`-modules `E` such that `E ∧_R −` keeps weak
  equivalences.
* `CoordinateFree.LSmashStructure.SAlgebra.eEquivalences`: the maps `f` with `E ∧_R f` a weak
  equivalence.
* `CoordinateFree.LSmashStructure.SAlgebra.IsEAcyclic`, `IsELocal`, `IsELocalization`: acyclic
  objects, local objects and localisations.
* `CoordinateFree.LSmashStructure.SAlgebra.eFibrations`, `eCofibrations`, `IsEFibrant`: the
  classes defined by lifting against a given class of cell inclusions that are E-equivalences.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

open CoordinateFree LSmashStructure.SAlgebra

/-- A *flat* right `R`-module `E`, one for which `E ∧_R −` keeps weak equivalences: for every weak
equivalence `f` of left `R`-modules, `E ∧_R f` is a weak equivalence of spectra. So the homotopy
groups of `E ∧_R M` depend on the weak homotopy type of `M` alone. Cell right `R`-modules have this
property (Elmendorf–Kriz–Mandell–May, Theorem III.3.8); no cell structure is asked for here.

See more: hhr-annals p.186
See more: hhr-annals p.147
Convention: modules over an S-algebra, for any smash structure, in place of orthogonal spectra; flat functors are also asked to preserve colimits, which `E ∧_R −` always does. -/
structure FlatRightMod {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
    (R : L.SAlgebra) [HasCoequalizers 𝕃.Algebra] extends R.RightMod where
  /-- `E ∧_R f` is a weak equivalence for every weak equivalence `f` of left `R`-modules. -/
  isWeakEquivalence_relSmashMap : ∀ {M N : R.Mod} (f : M ⟶ N), Mod.weakEquivalences R f →
    Spectrum.IsWeakEquivalence (relSmashMap toRightMod f).f

end ComplementaryLemmas

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

variable {R : L.SAlgebra} [HasCoequalizers 𝕃.Algebra] (E : ComplementaryLemmas.FlatRightMod R)

/-- The E-equivalences: the maps `f` of left `R`-modules for which `E ∧_R f` is a weak equivalence
of spectra. Every weak equivalence is one, since `E ∧_R −` keeps weak equivalences. -/
def eEquivalences : MorphismProperty R.Mod :=
  fun _ _ f => Spectrum.IsWeakEquivalence (relSmashMap E.toRightMod f).f

/-- A left `R`-module `W` is E-acyclic when every homotopy group of every level of `E ∧_R W`, at
every point, is trivial. -/
def IsEAcyclic (W : R.Mod) : Prop :=
  ∀ (V : 𝕌) (k : ℕ) (x : (relSmash E.toRightMod W).A.obj.space V),
    Subsingleton (HomotopyGroup (Fin k) ((relSmash E.toRightMod W).A.obj.space V) x)

/-- A left `R`-module is E-local when, in the category with the weak equivalences inverted, every
E-equivalence induces a bijection on maps into it. -/
def IsELocal (L' : R.Mod) : Prop :=
  ((eEquivalences E).map (Mod.weakEquivalences R).Q).isLocal ((Mod.weakEquivalences R).Q.obj L')

/-- A map `l : M → ME` is a localisation at `E` when it is an E-equivalence and `ME` is E-local. -/
def IsELocalization {M ME : R.Mod} (l : M ⟶ ME) : Prop :=
  eEquivalences E l ∧ IsELocal E ME

variable (cellIncl : MorphismProperty R.Mod)

/-- The E-fibrations for a class `cellIncl` of cell inclusions: the maps with the right lifting
property against the members of the class that are E-equivalences. -/
def eFibrations : MorphismProperty R.Mod :=
  MorphismProperty.rlp fun _ _ i => cellIncl i ∧ eEquivalences E i

/-- The E-cofibrations for a class `cellIncl` of cell inclusions: the maps with the left lifting
property against the E-fibrations that are E-equivalences. -/
def eCofibrations : MorphismProperty R.Mod :=
  MorphismProperty.llp fun _ _ p => eFibrations E cellIncl p ∧ eEquivalences E p

/-- A left `R`-module is E-fibrant when its map to a terminal module is an E-fibration. -/
def IsEFibrant [HasTerminal R.Mod] (L' : R.Mod) : Prop :=
  eFibrations E cellIncl (terminal.from L')

end LSmashStructure.SAlgebra

end CoordinateFree

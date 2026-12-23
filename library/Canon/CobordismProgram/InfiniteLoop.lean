import Canon.AlgebraicTopology.StableHomotopy.Smash
import Canon.HigherCat.Gamma
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# The infinite loop space of a spectrum and its Γ-space

The infinite loop space `Ω^∞ E` of a spectrum `E` is the colimit of the loop spaces `Ω^q E_q`
along the suspension maps, formed in simplicial sets from the singular sets of the loop spaces.
Its standard infinite loop space structure is the Γ-space `⟨m⟩ ↦ Ω^∞ (E ∧ ⟨m⟩)`, of Segal, whose
value at `⟨1⟩` is `Ω^∞ E`. The shift `Σ^k E` by an integer, with `q`-th space `E_{k+q}`, gives the spaces
`Ω^{∞-k} E = Ω^∞ Σ^k E`, the colimit of the loop spaces `Ω^{n-k} E_n`.

## Main definitions

* `CobordismProgram.spectrumShift E k`: the shift `Σ^k E`.
* `CobordismProgram.infiniteLoop`: the functor `E ↦ Ω^∞ E`.
* `CobordismProgram.infiniteLoopGamma E`: the Γ-space of `Ω^∞ E`.
-/

open CategoryTheory Limits HigherCat
open scoped unitInterval Topology

namespace CobordismProgram

/-- The spaces of the desuspension `Σ^{-1} E`: a point, then the spaces of `E`. -/
def desuspendSpace (E : SequentialSpectrum.{0}) : ℕ → Type
  | 0 => Unit
  | q + 1 => E.space q

instance (E : SequentialSpectrum.{0}) : ∀ q, TopologicalSpace (desuspendSpace E q)
  | 0 => inferInstanceAs (TopologicalSpace Unit)
  | q + 1 => inferInstanceAs (TopologicalSpace (E.space q))

/-- The desuspension `Σ^{-1} E` of a sequential spectrum: a point in the index `0`, the space
`E_q` in the index `q + 1`; the structure map out of the point is constant at the base point and
the others are those of `E`. -/
def desuspend (E : SequentialSpectrum.{0}) : SequentialSpectrum.{0} where
  space := desuspendSpace E
  base
    | 0 => ()
    | q + 1 => E.base q
  structMap
    | 0 => ContinuousMap.const _ (E.base 0)
    | q + 1 => E.structMap q
  structMap_zero
    | 0 => fun _ => rfl
    | q + 1 => E.structMap_zero q
  structMap_one
    | 0 => fun _ => rfl
    | q + 1 => E.structMap_one q
  structMap_base
    | 0 => fun _ => rfl
    | q + 1 => E.structMap_base q

/-- The shift suspension `Σ^k E` of a sequential spectrum `E` for an integer `k`: its `q`-th space
is the space `E_{k+q}` where `k + q` is not negative and a point otherwise, and its structure maps
are those of `E`, constant out of a point. Its homotopy groups are those of `E` moved up by `k`,
so that it is a model of the `k`-fold suspension, and `Ω^∞ Σ^k E`, the colimit over `n` of the
spaces `Ω^{n-k} E_n`, is `Ω^{∞-k} E`.

See more: schommer-pries-invertible-tft p.12
See more: hopkins-singer-quadratic-functions p.47
Convention: spectra are sequential spectra, pointed spaces with maps Σ E_q → E_{q+1}, indexed by natural numbers, whose adjoints need not be invertible, so the spaces below index 0 of a negative shift are points; the suspension is taken by shifting the index, with no sign change in the structure maps. -/
def spectrumShift (E : SequentialSpectrum.{0}) : ℤ → SequentialSpectrum.{0}
  | Int.ofNat k =>
    { space := fun q => E.space (k + q)
      base := fun q => E.base (k + q)
      structMap := fun q => E.structMap (k + q)
      structMap_zero := fun q => E.structMap_zero (k + q)
      structMap_one := fun q => E.structMap_one (k + q)
      structMap_base := fun q => E.structMap_base (k + q) }
  | Int.negSucc j => desuspend^[j + 1] E

/-- The space `Ω^q E_q` of the maps of the cube `[0, 1]^q` to `E_q` that send its boundary to the
base point, with the compact-open topology. -/
abbrev loopStage (E : SequentialSpectrum.{0}) (q : ℕ) : TopCat :=
  TopCat.of (GenLoop (Fin q) (E.space q) (E.base q))

/-- The suspension of loops is continuous in the loop. -/
theorem continuous_suspendLoop (E : SequentialSpectrum.{0}) (q : ℕ) :
    Continuous (E.suspendLoop q q) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact (E.structMap q).continuous.comp (((continuous_apply 0).comp continuous_snd).prodMk
    (continuous_eval.comp (continuous_fst.prodMk
      ((continuous_pi fun i : Fin q => continuous_apply i.succ).comp continuous_snd))))

/-- The map `Ω^q E_q → Ω^{q+1} E_{q+1}` that suspends a loop, the new coordinate being the
first. -/
noncomputable def loopStageSucc (E : SequentialSpectrum.{0}) (q : ℕ) :
    loopStage E q ⟶ loopStage E (q + 1) :=
  TopCat.ofHom ⟨E.suspendLoop q q, continuous_suspendLoop E q⟩

/-- The map `Ω^q E_q → Ω^q E'_q` induced by a map of spectra. -/
noncomputable def loopStageMap {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (q : ℕ) :
    loopStage E q ⟶ loopStage E' q :=
  TopCat.ofHom ⟨f.mapLoop q,
    Continuous.subtype_mk ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val) _⟩

/-- Maps of spectra commute with the suspension of loops. -/
theorem loopStageMap_succ {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (q : ℕ) :
    loopStageSucc E q ≫ loopStageMap f (q + 1) = loopStageMap f q ≫ loopStageSucc E' q := by
  exact ConcreteCategory.hom_ext _ _ fun γ =>
    SequentialSpectrum.Hom.mapLoop_suspendLoop f q q γ

/-- The sequence of the singular sets of the spaces `Ω^q E_q`. -/
noncomputable def loopSystem (E : SequentialSpectrum.{0}) : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun q => TopCat.toSSet.map (loopStageSucc E q)

/-- The map of sequences of loop spaces induced by a map of spectra. -/
noncomputable def loopSystemMap {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    loopSystem E ⟶ loopSystem E' :=
  NatTrans.ofSequence (fun q => TopCat.toSSet.map (loopStageMap f q)) fun q => by
    simp only [loopSystem]
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (loopStageMap_succ f q)).trans (Functor.map_comp _ _ _))

/-- The **infinite loop space** `Ω^∞ E` of a spectrum, as a functor: the colimit over `q` of the
spaces `Ω^q E_q` of based loops along the suspension maps
`Ω^q E_q → Ω^q Ω E_{q+1} = Ω^{q+1} E_{q+1}`.

See more: schommer-pries-invertible-tft p.12
See more: gmtw-homotopy-type-cobordism p.22
Convention: spaces are simplicial sets: the colimit is that of the singular sets, which is the homotopy colimit for all spectra and the singular set of the colimit space when the maps are closed embeddings of T1 spaces. -/
noncomputable def infiniteLoop : SequentialSpectrum.{0} ⥤ SSet.{0} where
  obj E := colimit (loopSystem E)
  map f := colimMap (loopSystemMap f)
  map_id E := by
    refine colimit.hom_ext fun q => ?_
    simp only [ι_colimMap, Category.comp_id]
    exact (congrArg (· ≫ _) (TopCat.toSSet.map_id (loopStage E q))).trans (Category.id_comp _)
  map_comp {E E' E''} f g := by
    refine colimit.hom_ext fun q => ?_
    simp only [ι_colimMap, ι_colimMap_assoc]
    exact (congrArg (· ≫ _) (TopCat.toSSet.map_comp (loopStageMap f q) (loopStageMap g q))).trans
      (Category.assoc _ _ _)

/-- The spectra `E ∧ ⟨m⟩`, wedges of `m` copies of `E`, as a functor of the pointed set `⟨m⟩`. -/
noncomputable def smashFiniteSet (E : SequentialSpectrum.{0}) :
    SegalGamma ⥤ SequentialSpectrum.{0} where
  obj m := E.smash (Fin ((show ℕ from m) + 1)) 0
  map f :=
    { app := fun _ => ⟨Quot.map (fun p => (p.1, f.hom.toFun p.2)) fun _ _ h =>
          ⟨h.1.imp id fun e => (congrArg f.hom.toFun e).trans f.hom.map_point,
            h.2.imp id fun e => (congrArg f.hom.toFun e).trans f.hom.map_point⟩,
        continuous_quot_lift _ (continuous_quot_mk.comp
          (continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd)))⟩
      app_base := fun _ => congrArg (Quot.mk _) (Prod.ext rfl f.hom.map_point)
      app_structMap := fun _ _ => Quot.ind fun _ => rfl }
  map_id _ := SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl
  map_comp _ _ := SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl

/-- The **Γ-space of the infinite loop space** of a spectrum `E`, its standard infinite loop space
structure: `⟨m⟩ ↦ Ω^∞ (E ∧ ⟨m⟩)`, where `E ∧ ⟨m⟩` is the wedge of `m` copies of `E`; a map of
pointed finite sets acts on the index of the copies.

See more: schommer-pries-invertible-tft p.12
Convention: E∞-spaces are modelled, after Segal, by functors from finite pointed sets to simplicial sets; being special is no part of the definition; the value at ⟨1⟩ is the infinite loop space. -/
noncomputable def infiniteLoopGamma (E : SequentialSpectrum.{0}) : SegalGamma ⥤ SSet.{0} :=
  smashFiniteSet E ⋙ infiniteLoop

end CobordismProgram

/-
The tower of total spectra of a cosimplicial spectrum.
-/
import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.Lemmas.ComplementaryLemmas.TotTower.Family

/-!
# The tower of total spectra of a cosimplicial spectrum

The total spectrum of a cosimplicial spectrum `Y` has as its `n`-th space the total space of the
`n`-th spaces of `Y`. As for spaces, only the cofaces are used, so that no fibrancy is needed.

## Main definitions

* `ComplementaryLemmas.totSpectrum`: the spectrum of families of maps from the simplices of dimension below
  `N` to a cosimplicial spectrum.
* `ComplementaryLemmas.totSpectrumTower`: the tower that these spectra form.
* `ComplementaryLemmas.toTotSpectrum`: the map to the total spectrum that a coaugmentation defines.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The functor that sends a spectrum to its `n`-th space. -/
def spectrumLevel (n : ℕ) : SequentialSpectrum.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (X.space n)
  map f := TopCat.ofHom (SequentialSpectrum.Hom.app f n)

variable (Y : CosimplicialObject SequentialSpectrum.{u})

/-- The cosimplicial space that the `n`-th spaces of a cosimplicial spectrum form. -/
abbrev cosimplicialLevel (n : ℕ) : CosimplicialObject TopCat.{u} :=
  ((CosimplicialObject.whiskering _ _).obj (spectrumLevel n)).obj Y

/-- The spectrum of families of maps `Δᵏ → Yᵏ`, `k < N`, that agree along the cofaces, of a
cosimplicial spectrum `Y`: its `n`-th space consists of the families of maps to the `n`-th spaces
of `Y`. For `N = ⊤` it is the total spectrum of `Y`, for `N = m + 1` its `m`-th stage and for
`N = 0` a point. -/
def totSpectrum (N : ℕ∞) : SequentialSpectrum.{u} where
  space n := TotFamily (cosimplicialLevel Y n) N
  base n := ⟨fun k => .const _ ((Y.obj ⦋k.1⦌).base n),
    fun k _ i _ => ((Y.δ (n := k) i).app_base n).symm⟩
  structMap n := ⟨fun p => ⟨fun k => ⟨fun z => (Y.obj ⦋k.1⦌).structMap n (p.1, p.2.1 k z),
        ((Y.obj ⦋k.1⦌).structMap n).continuous.comp
          (continuous_const.prodMk (p.2.1 k).continuous)⟩,
      fun k h i z => by
        refine (congrArg (fun y => (Y.obj ⦋k + 1⦌).structMap n (p.1, y)) (p.2.2 k h i z)).trans ?_
        exact ((Y.δ (n := k) i).app_structMap n _ _).symm⟩, by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine ((Y.obj ⦋k.1⦌).structMap n).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk ?_)
    exact continuous_eval.comp ((((continuous_apply k).comp continuous_subtype_val).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)⟩
  structMap_zero n f := Subtype.ext (funext fun k => ContinuousMap.ext fun z =>
    (Y.obj ⦋k.1⦌).structMap_zero n _)
  structMap_one n f := Subtype.ext (funext fun k => ContinuousMap.ext fun z =>
    (Y.obj ⦋k.1⦌).structMap_one n _)
  structMap_base n t := Subtype.ext (funext fun k => ContinuousMap.ext fun z =>
    (Y.obj ⦋k.1⦌).structMap_base n t)

/-- The restriction of families to fewer levels, as a map of spectra. -/
def totSpectrumMap {M N : ℕ∞} (h : M ≤ N) : totSpectrum Y N ⟶ totSpectrum Y M where
  app _ := TotFamily.restrict h
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The tower of total spectra of a cosimplicial spectrum. Its term of index `s ≥ 0` is the `s`-th
stage, which uses the levels up to `s`, and its terms of negative index are points. -/
def totSpectrumTower : ℤᵒᵖ ⥤ SequentialSpectrum.{u} where
  obj s := totSpectrum Y (s.unop + 1).toNat
  map g := totSpectrumMap Y (Nat.cast_le.2 (Int.toNat_le_toNat
    (add_le_add_left (leOfHom g.unop) 1)))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {Y}

/-- The map from `X` to the stages of the tower of `Y` that a coaugmentation `X → Y` defines: a point
of `X` goes to the constant maps at its images. -/
def toTotSpectrum {X : SequentialSpectrum.{u}} (ε : (CosimplicialObject.const _).obj X ⟶ Y)
    (N : ℕ∞) : X ⟶ totSpectrum Y N where
  app n := ⟨fun x => ⟨fun k => .const _ (SequentialSpectrum.Hom.app (ε.app ⦋k.1⦌) n x),
      fun k _ i _ => by
        have h := ε.naturality (SimplexCategory.δ (n := k) i)
        exact congrArg (fun g => SequentialSpectrum.Hom.app g n x) h⟩,
    Continuous.subtype_mk (continuous_pi fun k => ContinuousMap.continuous_const'.comp
      (SequentialSpectrum.Hom.app (ε.app ⦋k.1⦌) n).continuous) _⟩
  app_base n := Subtype.ext (funext fun k => ContinuousMap.ext fun _ => (ε.app ⦋k.1⦌).app_base n)
  app_structMap n t x := Subtype.ext (funext fun k => ContinuousMap.ext fun _ =>
    (ε.app ⦋k.1⦌).app_structMap n t x)

end ComplementaryLemmas

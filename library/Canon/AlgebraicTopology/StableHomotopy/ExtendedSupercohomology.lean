import Canon.AlgebraicTopology.StableHomotopy.BrownComenetzDual
import Canon.AlgebraicTopology.StableHomotopy.ConnectiveCover
import Canon.AlgebraicTopology.StableHomotopy.Preadditive
import Canon.AlgebraicTopology.StableHomotopy.Suspension
import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleCollapse
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Extended supercohomology

The Picard spectrum `P` of the symmetric monoidal 2-category of Karoubi complete `ℂ`-linear
supercategories has three homotopy groups: the Majorana layer `π₀ P = ℤ/2`, the two super lines
`π₁ P = ℤ/2` and the scalars `π₂ P = ℂˣ`. Its double desuspension `Σ^{-2} P` is the part of the
spectrum `I_{ℂˣ}` in the degrees `≥ -2`, the connective cover of `I_{ℂˣ}` at the level `-2`, and
extended supercohomology is the cohomology theory `SH^n X = [Σ^∞₊ X, Σ^n Σ^{-2} P]` that it
represents.

## Main definitions

* `ExtendedSupercohomology.IsExtendedSupercohomology SH σ`: the functors `SH n` on topological
  spaces, with the suspension homomorphisms `σ n`, are extended supercohomology.

## See more

* T. Johnson-Freyd, *On the classification of topological orders*, §V.B.
* D. Freed, M. Hopkins, *Reflection positivity and invertible topological phases*, §5.3.
-/

universe u

open CategoryTheory Opposite SequentialSpectrum

namespace ExtendedSupercohomology

/-- The map of spectra `f : E ⟶ I` is the universal connective cover of `I` at the level `k`: it
is a connective cover at the level `k`, and for every spectrum `B` that is its own cover at that
level, having no homotopy below `k`, composition with `f` is a bijection `[B, E] → [B, I]`. -/
def IsUniversalCover (k : ℤ) {E I : SequentialSpectrum.{u}} (f : E ⟶ I) : Prop :=
  IsConnectiveCover k f ∧
    ∀ B : SequentialSpectrum.{u}, IsConnectiveCover k (𝟙 B) →
      Function.Bijective fun g : HomotopyClasses B E => g ≫ toHomotopyCategory.map f

/-- The spectrum `E` is the double desuspension `Σ^{-2} P` of the Picard spectrum `P` of Karoubi
complete `ℂ`-linear supercategories, in its form as the connective cover of `I_{ℂˣ}` at the level
`-2`: there are a spectrum `I` with the universal property of `I_{ℂˣ}` and a map `f : E → I`
which is a connective cover at the level `-2`, so that `π_i E = 0` for `i < -2` and
`π_i E ≅ π_i I` for `i ≥ -2`, and which is universal among the maps into `I` from spectra without
homotopy below `-2`. The groups `π_0 E`, `π_{-1} E` and `π_{-2} E` are the characters of the
stable stems `π_0`, `π_1` and `π_2`: the scalars, the super lines and the Majorana layer. Any two
such spectra are isomorphic in the homotopy category. -/
def IsCoefficientSpectrum (E : SequentialSpectrum.{u}) : Prop :=
  ∃ (I : SequentialSpectrum.{u}) (ε : I.homotopyGroup 0 →* ℂˣ) (f : E ⟶ I),
    I.IsBrownComenetzDual ε ∧ IsUniversalCover (-2) f

/-- The functor `X ↦ Σ^∞₊ X` to the homotopy category of spectra: the suspension spectrum of
`X` with a disjoint base point. -/
noncomputable def suspensionPlus : TopCat.{u} ⥤ HomotopyCategory.{u} where
  obj X := toHomotopyCategory.obj
    (suspensionSpectrum (X ⊕ PUnit.{u + 1}) (Sum.inr PUnit.unit))
  map f := toHomotopyCategory.map (suspensionSpectrumMap
    ⟨Sum.map f id, f.hom.continuous.sumMap continuous_id⟩ rfl)
  map_id X := by
    refine (congrArg toHomotopyCategory.map ?_).trans (toHomotopyCategory.map_id _)
    ext n z
    induction z using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, x | x⟩ := q <;> rfl
  map_comp f g := by
    refine (congrArg toHomotopyCategory.map ?_).trans (toHomotopyCategory.map_comp _ _)
    ext n z
    induction z using Quotient.inductionOn with
    | _ q =>
      obtain ⟨v, x | x⟩ := q <;> rfl

/-- The cohomology theory `X ↦ [Σ^∞₊ X, Σ^n E]` represented by a spectrum `E`, in the degree
`n`; a negative `Σ^n` is an iterated loop spectrum. -/
noncomputable def representedCohomology (E : SequentialSpectrum.{u}) (n : ℤ) :
    TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  suspensionPlus.op ⋙ preadditiveYoneda.obj
    (toHomotopyCategory.obj (suspension^[n.toNat] (loop^[(-n).toNat] E)))

/-- The functor `X ↦ X × S¹`, where the circle `S¹` is `ℝ/ℤ`. -/
def timesCircle : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (X × UnitAddCircle)
  map f := TopCat.ofHom (f.hom.prodMap (.id _))

/-- The collapse `Σ^∞₊ (X × S¹) → ΣΣ^∞₊ X` of the product with the circle onto the suspension. It
sends the point `(x, t)` to `[x, t]`. -/
noncomputable def circleCollapse (X : TopCat.{u}) :
    suspensionPlus.obj (timesCircle.obj X) ⟶ hoSuspension.obj (suspensionPlus.obj X) :=
  toHomotopyCategory.map (FurtherTheory.CircleProduct.collapse X)

/-- The functors `SH n` with the suspension homomorphisms `σ n : SH n X → SH (n + 1) (X × S¹)` are
the cohomology theory represented by the spectrum `E`. For every integer `n` there is a natural
isomorphism `φ n` from `SH n` to `X ↦ [Σ^∞₊ X, Σ^n E]`, and these commute with suspension:
`φ (n + 1) (σ n a)` is the collapse `Σ^∞₊ (X × S¹) → ΣΣ^∞₊ X`, followed by the suspension of `φ n a`
and by an isomorphism `ε n : ΣΣ^n E ≅ Σ^{n+1} E` that is the same for all `X` and `a`. -/
def IsRepresentedBy (E : SequentialSpectrum.{u}) (SH : ℤ → TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    (σ : ∀ n, SH n ⟶ timesCircle.op ⋙ SH (n + 1)) : Prop :=
  ∃ (φ : ∀ n, SH n ≅ representedCohomology E n)
    (ε : ∀ n : ℤ, hoSuspension.obj
        (toHomotopyCategory.obj (suspension^[n.toNat] (loop^[(-n).toNat] E))) ≅
      toHomotopyCategory.obj (suspension^[(n + 1).toNat] (loop^[(-(n + 1)).toNat] E))),
    ∀ (n : ℤ) (X : TopCat.{u}ᵒᵖ) (a : (SH n).obj X),
      (φ (n + 1)).hom.app (timesCircle.op.obj X) ((σ n).app X a) =
        circleCollapse X.unop ≫ hoSuspension.map ((φ n).hom.app X a) ≫ (ε n).hom

/-- The functors `SH n`, one for each integer `n`, from topological spaces to abelian groups,
contravariant, with the suspension homomorphisms `σ n : SH n X → SH (n + 1) (X × S¹)`, form
**extended supercohomology** when they are the cohomology theory represented by the spectrum
`Σ^{-2} P`: for a spectrum `E` that is `Σ^{-2} P` and every integer `n`, the functor `SH n` is
naturally isomorphic to `X ↦ [Σ^∞₊ X, Σ^n E]`, the group of morphisms of the homotopy category of
spectra, where `Σ^∞₊ X` is the suspension spectrum of `X` with a disjoint base point and a
continuous map acts by composition, and these isomorphisms commute with suspension. This determines
the functors `SH n` up to natural isomorphisms that commute with the `σ n`.

See more: standard textbooks
See more: johnson-freyd-classification-topological-orders p.23
See more: freed-hopkins-reflection-positivity-invertible-phases p.35
Convention: `Σ^{-2} P` is given, equivalently (F–H Remark 5.16), as the connective cover of `I_{ℂˣ}` at level `-2`: both have `ℂˣ`, `ℤ/2`, `ℤ/2` in degrees `0`, `-1`, `-2` and equal k-invariants; negative `Σ^n` is an iterated loop spectrum; a theory fixed up to iso is a predicate; suspension goes to `X × S¹`. -/
def IsExtendedSupercohomology (SH : ℤ → TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    (σ : ∀ n, SH n ⟶ timesCircle.op ⋙ SH (n + 1)) : Prop :=
  ∃ E : SequentialSpectrum.{u}, IsCoefficientSpectrum E ∧ IsRepresentedBy E SH σ

end ExtendedSupercohomology

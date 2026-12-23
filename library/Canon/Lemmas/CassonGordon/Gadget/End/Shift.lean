/-
A manifold with a height and a shift of the height is a product with the line.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Shifts of a height

On a manifold `M` let `t` be a smooth height and `(x, s) ↦ σ x s` a smooth shift: `σ x s` has
height `s`, shifting twice is shifting once, and `σ x (t x) = x`.  Then `t` is a submersion, its
zero set is a manifold and `(y, s) ↦ σ y s` is a diffeomorphism of the zero set times the line
with `M`.

## Main results

* `CassonGordon.HeightShift`, `CassonGordon.HeightShift.Level`.
* `CassonGordon.HeightShift.isManifold`, `CassonGordon.HeightShift.diffeomorph`.
* `CassonGordon.HeightShift.contMDiff_map`: a smooth map of `M` keeping the level is smooth on it.
-/

open Set Function Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- A smooth height with a smooth shift of it. -/
structure HeightShift (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] where
  /-- The height. -/
  height : M → ℝ
  /-- The shift. -/
  shift : M → ℝ → M
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height
  /-- The shift is smooth. -/
  contMDiff_shift : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ fun a : M × ℝ => shift a.1 a.2
  /-- The shift has the prescribed height. -/
  height_shift : ∀ x s, height (shift x s) = s
  /-- Shifting twice is shifting once. -/
  shift_shift : ∀ x s s', shift (shift x s) s' = shift x s'
  /-- The shift to the height of a point keeps it. -/
  shift_height : ∀ x, shift x (height x) = x

namespace HeightShift

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] (S : HeightShift M)

/-- The points of height zero. -/
abbrev Level : Type := ↥(Manifold.zeroSet fun _ : Fin 1 => S.height)

omit [IsManifold (𝓡 4) ∞ M] in
/-- A point of the level has height zero. -/
theorem height_level (y : S.Level) : S.height (y : M) = 0 := y.2 0

omit [IsManifold (𝓡 4) ∞ M] in
/-- The level is regular. -/
theorem isRegularZeroSet : IsRegularZeroSet (𝓡 4) 3 fun _ : Fin 1 => S.height where
  contMDiff _ := S.contMDiff_height
  isInteriorPoint x _ := BoundarylessManifold.isInteriorPoint
  finrank_eq := by simp
  surjective x _ w := by
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => S.shift x s) (S.height x) :=
      ((S.contMDiff_shift.comp
        (contMDiff_const.prodMk contMDiff_id)) (S.height x)).mdifferentiableAt
        (by simp)
    have hh : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) S.height (S.shift x (S.height x)) :=
      (S.contMDiff_height _).mdifferentiableAt (by simp)
    have h := mfderiv_comp (S.height x) hh hc
    rw [show S.height ∘ (fun s => S.shift x s) = id from funext (S.height_shift x),
      mfderiv_id] at h
    rw [S.shift_height] at h
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s => S.shift x s) (S.height x) (w 0), fun l => ?_⟩
    obtain rfl : l = 0 := Subsingleton.elim l 0
    exact (DFunLike.congr_fun h (w 0)).symm

/-- The charts of the level. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S.Level :=
  S.isRegularZeroSet.chartedSpace

/-- The level is a manifold. -/
theorem isManifold : letI := S.chartedSpace; IsManifold (𝓡 3) ∞ S.Level :=
  S.isRegularZeroSet.isManifold

/-- The inclusion is smooth. -/
theorem contMDiff_val : letI := S.chartedSpace;
    ContMDiff (𝓡 3) (𝓡 4) ∞ (Subtype.val : S.Level → M) :=
  S.isRegularZeroSet.contMDiff_val

/-- A map into the level is smooth if it is smooth as a map into the manifold. -/
theorem contMDiff_of_val {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type} [TopologicalSpace P]
    [ChartedSpace H' P] {g : P → S.Level} (hg : ContMDiff J (𝓡 4) ∞ fun y => (g y : M)) :
    letI := S.chartedSpace; ContMDiff J (𝓡 3) ∞ g :=
  letI := S.chartedSpace
  contMDiffOn_univ.1 (S.isRegularZeroSet.contMDiffOn_of_comp_val hg.contMDiffOn)

/-- A smooth map of the manifold which keeps the level is smooth on it. -/
theorem contMDiff_map {f : M → M} (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) {g : S.Level → S.Level}
    (hg : ∀ y, (g y : M) = f y) :
    letI := S.chartedSpace; ContMDiff (𝓡 3) (𝓡 3) ∞ g :=
  letI := S.chartedSpace
  S.contMDiff_of_val ((hf.comp S.contMDiff_val).congr hg)

/-- **The manifold is the product of the level and the line.** -/
def diffeomorph :
    letI := S.chartedSpace
    (S.Level × ℝ) ≃ₘ⟮(𝓡 3).prod 𝓘(ℝ, ℝ), 𝓡 4⟯ M :=
  letI := S.chartedSpace
  { toFun := fun a => S.shift (a.1 : M) a.2
    invFun := fun x => (⟨S.shift x 0, fun _ => S.height_shift x 0⟩, S.height x)
    left_inv := fun a => by
      refine Prod.ext (Subtype.ext ?_) (S.height_shift _ _)
      show S.shift (S.shift (a.1 : M) a.2) 0 = a.1
      rw [S.shift_shift]
      conv_rhs => rw [← S.shift_height (a.1 : M), S.height_level]
    right_inv := fun x => (S.shift_shift x 0 _).trans (S.shift_height x)
    contMDiff_toFun :=
      S.contMDiff_shift.comp ((S.contMDiff_val.comp contMDiff_fst).prodMk contMDiff_snd)
    contMDiff_invFun := (S.contMDiff_of_val
      (g := fun x => (⟨S.shift x 0, fun _ => S.height_shift x 0⟩ : S.Level))
      (S.contMDiff_shift.comp (contMDiff_id.prodMk contMDiff_const))).prodMk S.contMDiff_height }

/-- The value of the diffeomorphism. -/
theorem diffeomorph_apply (y : S.Level) (s : ℝ) :
    letI := S.chartedSpace
    S.diffeomorph (y, s) = S.shift (y : M) s :=
  rfl

end HeightShift

end CassonGordon

end

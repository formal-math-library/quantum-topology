/-
Chain maps between hat complexes read structure by structure.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks
import Mathlib.Algebra.DirectSum.Module

/-!
# The components of a map on the sums over structures

Label the generators of two complexes so that the differentials join only generators of equal
labels, as `Spin^c` structures do.  A chain map of hat, such as the count of a subordinate triple,
need not keep labels; its component between two labels is a chain map, and the components give a
map between the direct sums of the homologies of the labels.

## Main definitions

* `FloerAnalysis.TwoHandle.blockMap`: the component between two labels.
* `FloerAnalysis.TwoHandle.sumMap`: the map of the direct sums.

## Main results

* `FloerAnalysis.TwoHandle.blockMap_cycleClass`, `sumMap_lof`: their values.
-/

noncomputable section

open scoped Polynomial DirectSum
open HeegaardFloer HeegaardFloer.PolynomialHomology Set

namespace FloerAnalysis.TwoHandle

open FlavourLevels

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G] [Finite G'] {ι ι' : Type*}
  {σ : G → ι} {σ' : G' → ι'} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}

/-- The hat homology of the generators of one label. -/
abbrev blockHomology (c : G → G → ℤ → R) (σ : G → ι) (s : ι) : ModuleCat R[X] :=
  levelHomology (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels

/-- What a map by counts needs in order to act on the homology of the labels. -/
structure IsLabelledMap (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) (f : G → G' → ℤ → R)
    (σ : G → ι) (σ' : G' → ι') : Prop where
  /-- The differential of the source has no negative drops. -/
  source_neg : ∀ x y n, n < 0 → c x y n = 0
  /-- That of the target has none. -/
  target_neg : ∀ x y n, n < 0 → c' x y n = 0
  /-- The map has none. -/
  map_neg : ∀ x y n, n < 0 → f x y n = 0
  /-- The differential of the source keeps the labels. -/
  source_label : ∀ x y n, c x y n ≠ 0 → σ x = σ y
  /-- That of the target keeps them. -/
  target_label : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y
  /-- The map commutes with the differentials at drop zero. -/
  comm : ∀ x y, convolve f c' x y 0 = convolve c f x y 0

omit [Finite G] [Finite G'] in
/-- A convolution with a second factor that respects a part, between parts. -/
theorem convolve_restrictCoeff_right {G'' : Type*} {g : G → G' → ℤ → R} {h : G' → G'' → ℤ → R}
    {S : Set G} {S' : Set G'} {S'' : Set G''} (hh : RespectsBlock h S' S'') :
    convolve (restrictCoeff g S S') (restrictCoeff h S' S'') =
      restrictCoeff (convolve g h) S S'' := by
  refine funext₃ fun x z n => ?_
  simp only [convolve, restrictCoeff]
  rw [finsum_set_coe_eq_finsum_mem (f := fun y => ∑ k ∈ Finset.Icc 0 n, g x.1 y k * h y z.1 (n - k))
      S', ← finsum_mem_univ (fun y => ∑ k ∈ Finset.Icc 0 n, g x.1 y k * h y z.1 (n - k))]
  refine finsum_mem_inter_support_eq' _ _ _ fun y hy => iff_of_true ?_ trivial
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact (hh y z.1 _ (right_ne_zero_of_mul hk)).2 z.2

/-- On hat an identity of convolutions at drop zero is an identity of maps. -/
theorem hat_comm_of_convolve (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (h : ∀ x y, convolve f c' x y 0 = convolve c f x y 0) (v : G × Flavour.hat.levels →₀ R) :
    levelMap c' Flavour.hat.levels (levelMap f Flavour.hat.levels v) =
      levelMap f Flavour.hat.levels (levelMap c Flavour.hat.levels v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, (levelMap_comp_hat_plus hf hc').1,
    (levelMap_comp_hat_plus hc hf).1, levelMap_hat_congr h]

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel (a : Flavour) (hs : IsSummable c a.levels)
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G a.levels) (levelDifferential c a.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G a.levels (levelMap c a.levels v) =
    levelMap c a.levels (lowerLevel R G a.levels v)
  exact lowerLevel_levelMap a hs hc v

variable (H : IsLabelledMap c c' f σ σ')

omit [Finite G] [Finite G'] in
include H in
/-- The identity of the chain map between parts. -/
theorem IsLabelledMap.restrict_comm (s : ι) (t : ι') (x : (σ ⁻¹' {s} : Set G))
    (y : (σ' ⁻¹' {t} : Set G')) :
    convolve (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t}))
        (restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t})) x y 0 =
      convolve (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s}))
        (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) x y 0 := by
  have h₁ := convolve_restrictCoeff_right (g := f) (h := c') (S := σ ⁻¹' {s})
    (respectsBlock_of_label H.target_label {t})
  have h₂ := convolve_restrictCoeff (S'' := σ' ⁻¹' {t})
    (respectsBlock_of_label H.source_label {s}) f
  exact (congrFun (congrFun (congrFun h₁ x) y) 0).trans
    ((H.comm x.1 y.1).trans (congrFun (congrFun (congrFun h₂ x) y) 0).symm)

include H in
/-- The components commute with the differentials. -/
theorem IsLabelledMap.block_comm (s : ι) (t : ι')
    (v : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ R) :
    levelMap (restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t})) Flavour.hat.levels
        (levelMap (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) Flavour.hat.levels v) =
      levelMap (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) Flavour.hat.levels
        (levelMap (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels v) :=
  hat_comm_of_convolve (c := restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s}))
    (c' := restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
    (f := restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t}))
    (fun x y => H.source_neg x.1 y.1) (fun x y => H.target_neg x.1 y.1)
    (fun x y => H.map_neg x.1 y.1)
    (H.restrict_comm s t) v

include H in
/-- The component between two labels exists. -/
theorem IsLabelledMap.exists_blockMap (s : ι) (t : ι') :
    ∃ Φ : blockHomology c σ s →ₗ[R[X]] blockHomology c' σ' t,
      ∀ (hU : Commute (lowerLevel R (σ ⁻¹' {s} : Set G) Flavour.hat.levels)
          (levelDifferential (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels))
        (hU' : Commute (lowerLevel R (σ' ⁻¹' {t} : Set G') Flavour.hat.levels)
          (levelDifferential (restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t})) Flavour.hat.levels))
        (v) (hv : levelDifferential (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s}))
          Flavour.hat.levels v = 0)
        (hv' : levelDifferential (restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
          Flavour.hat.levels
            (levelMap (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) Flavour.hat.levels v) = 0),
        Φ (cycleClass hU v hv) = cycleClass hU'
          (levelMap (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) Flavour.hat.levels v) hv' := by
  have sf := (isSummable_hat_plus (c := restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t}))
    fun x y => H.map_neg x.1 y.1).1
  have hU := commute_lowerLevel (R := R) Flavour.hat
    (c := restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s}))
    (isSummable_hat_plus (c := restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s}))
      fun x y => H.source_neg x.1 y.1).1 fun x y => H.source_neg x.1 y.1
  have hU' := commute_lowerLevel (R := R) Flavour.hat
    (c := restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
    (isSummable_hat_plus (c := restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t}))
      fun x y => H.target_neg x.1 y.1).1 fun x y => H.target_neg x.1 y.1
  obtain ⟨Φ, hΦ⟩ := PolynomialHomology.exists_map hU hU'
    (levelMap (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) Flavour.hat.levels)
    (fun v hv => by
      change levelMap _ _ (levelMap _ _ v) = 0
      rw [H.block_comm s t, show levelMap _ Flavour.hat.levels v = 0 from hv, map_zero])
    (fun v => ⟨levelMap _ _ v, H.block_comm s t v⟩)
    (fun v _ => by
      rw [lowerLevel_levelMap _ sf fun x y => H.map_neg x.1 y.1, sub_self]
      exact zero_mem _)
  exact ⟨Φ, fun _ _ v hv _ => hΦ v hv⟩

/-- The component of a labelled map between two labels. -/
def blockMap (s : ι) (t : ι') : blockHomology c σ s →ₗ[R[X]] blockHomology c' σ' t :=
  (H.exists_blockMap s t).choose

/-- The component on the class of a cycle. -/
theorem blockMap_cycleClass (s : ι) (t : ι')
    (hU : Commute (lowerLevel R (σ ⁻¹' {s} : Set G) Flavour.hat.levels)
      (levelDifferential (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s})) Flavour.hat.levels))
    (hU' : Commute (lowerLevel R (σ' ⁻¹' {t} : Set G') Flavour.hat.levels)
      (levelDifferential (restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t})) Flavour.hat.levels))
    (v) (hv : levelDifferential (restrictCoeff c (σ ⁻¹' {s}) (σ ⁻¹' {s}))
      Flavour.hat.levels v = 0)
    (hv' : levelDifferential (restrictCoeff c' (σ' ⁻¹' {t}) (σ' ⁻¹' {t})) Flavour.hat.levels
      (levelMap (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) Flavour.hat.levels v) = 0) :
    blockMap H s t (cycleClass hU v hv) = cycleClass hU'
      (levelMap (restrictCoeff f (σ ⁻¹' {s}) (σ' ⁻¹' {t})) Flavour.hat.levels v) hv' :=
  (H.exists_blockMap s t).choose_spec hU hU' v hv hv'

/-- The labels of the generators, a finite set. -/
def labels (σ' : G' → ι') : Finset ι' :=
  (Set.finite_range σ').toFinset

/-- The map of the direct sums: on each label the sum of its components. -/
def sumMap [DecidableEq ι] [DecidableEq ι'] :
    (⨁ s, blockHomology c σ s) →ₗ[R[X]] ⨁ t, blockHomology c' σ' t :=
  DirectSum.toModule R[X] ι _ fun s =>
    ∑ t ∈ labels σ', DirectSum.lof R[X] ι' (fun t => blockHomology c' σ' t) t ∘ₗ blockMap H s t

/-- The map on the summand of one label. -/
theorem sumMap_lof [DecidableEq ι] [DecidableEq ι'] (s : ι) (a : blockHomology c σ s) :
    sumMap H (DirectSum.lof R[X] ι (fun s => blockHomology c σ s) s a) =
      ∑ t ∈ labels σ', DirectSum.lof R[X] ι' (fun t => blockHomology c' σ' t) t
        (blockMap H s t a) := by
  rw [sumMap, DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

end FloerAnalysis.TwoHandle

end

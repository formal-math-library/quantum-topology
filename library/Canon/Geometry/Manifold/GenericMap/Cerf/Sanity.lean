/-
Tests for the distinguished open subset of the 1-jet bundle of a cylinder, for the maps whose
jets lie in it, and for the refined Thom–Boardman stratification of the 4-jets of maps of a
3-manifold to `ℝ² × I`.
-/
import Canon.Geometry.Manifold.GenericMap.Cerf
import Canon.Lemmas.Manifold.TimeDerivative
import Canon.Lemmas.Geometry.Manifold.NormalFormJet
import Canon.Lemmas.Geometry.Manifold.QuarticJet
import Canon.Lemmas.Geometry.Manifold.FoldJet
import Canon.Lemmas.Geometry.Manifold.StrataCongr
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests for the distinguished open subset `O` and for `M(O)`

Let `X` be a manifold and `X × [0, 1]` the cylinder over it, with its time direction `(0, 1)`.

* `Manifold.JetSpace.distinguishedOpen` is the set of the 1-jets of maps
  `F = (f, g) : X × [0, 1] → ℝ × [0, 1]` with `∂g/∂t ≠ 0`
  (`jet_mem_distinguishedOpen_iff`, `jet_mem_distinguishedOpen_iff_val`).  It is the preimage,
  under the projection of jets induced by `ℝ × [0, 1] → [0, 1]`, of the 1-jets whose differential
  does not vanish on the time direction (`distinguishedOpen_eq_preimage_postcompSnd`).
* `Manifold.mapsNearPaths` is the set of the smooth maps `F = (f, g)` with `∂g/∂t ≠ 0` at every
  point of the cylinder (`mem_mapsNearPaths_iff`).
* Examples: for `F (x, t) = (f x, φ t)` the jet at `(x, t)` lies in `O` exactly when `φ' t ≠ 0`,
  and `F` lies in `M(O)` exactly when `φ'` has no zero in `[0, 1]`.  So the product paths
  `(f x, t)` and the reversed paths `(f x, 1 - t)` lie in `M(O)`, and the maps `(f x, c)` and
  `(f x, t ^ 2)` do not; the last one fails at the time `0` only.  The maps `(t, g x)`, whose
  first component moves in time, have no jet in `O`.

# Tests for the refined Thom–Boardman stratification

`Manifold.JetSpace.strata3D` is the set of the 28 strata of the `4`-jets of maps `Σ × I → ℝ² × I`;
it is `Manifold.JetSpace.strataInCoordinates` in the coordinates `(y₀, y₁, t)` of the target, where
`p` forgets `y₀` and `p²` keeps `t`.  The computations are made for targets with such coordinates,
the normal forms for maps into `ℝ³`; `SpaceTimeSanity` carries them to maps into `ℝ² × [0, 1]`
with the same germ (`setOf_mem_strata3D_jet_id`, `setOf_mem_strata3D_jet_fold`,
`setOf_mem_strata3D_jet_cusp`, `mem_strata3D_jet_named`).

* The strata cover the jet space (`sUnion_strata3D`), each of them is one of the corank strata
  `S₀`, …, `S₃` or lies in `S₁` (`eq_or_subset_of_mem_strata3D`), and the whole jet space is not a
  stratum (`univ_notMem_strata3D`).
* A jet has one flag type `(r, s, t)` and, over `S_(0,0,1)` and `S_(0,1,1)`, one second-order type
  (`flagStratum_unique`, `foldFlagStratum_unique`, `morseFlagStratum_unique`); the strata through
  a jet of a second-order type that is not divided further are listed in
  `eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum` and
  `eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum`.
* Examples on `ℝ³`: the identity lies in `S₀` only and the zero map in `S₃` only; the linear map
  `(x₀, 0, x₂)` lies in `S₁`, `S_(0,1,1)` and `S_(0,1,1),(2,1,1)`; the fold `(± x₀², x₁, x₂)`
  lies in `S₁`, `S_(0,0,1)` and the fold stratum `S_(0,0,1),(0,0)`; the 2D Morse singularity
  `(x₀, ± x₀² ± x₁², x₂)` lies in `S₁`, `S_(0,1,1)` and `S_(0,1,1),(0,0,0)`.  The fold and the
  Morse singularity share the stratum `S₁` only, and a stratum separates the linear map
  `(x₀, 0, x₂)` from the Morse singularity with the same differential.
* Third and fourth order.  The intrinsic fourth derivative does not depend on the two preimages
  it picks: for every jet on a three-dimensional source, wherever the strata evaluate it, they
  exist and all give the same class (`intrinsicFourthDerivative_choice_free`); neither do the
  strata of fourth order through a jet (`mem_strataInCoordinates_iff_of_isFourthOrderData`).  The cusp `(x₀³ ± x₀x₁, x₁, x₂)`
  lies in four
  strata, the last one the part `(1, 1, 0)` of `S_(0,0,1),(0,1)` (`jet_cusp_mem_iff`); the
  swallowtail `(± x₀⁴ + x₁x₀ ± x₂x₀², x₁, x₂)` lies in five, the last one the swallowtail stratum
  (`jet_swallowtail_mem_iff`); the 2D Morse relation `(x₀, ± x₁² ± x₀x₂ ± x₀³, x₂)` lies in
  four, the last one the stratum of the Morse relation (`jet_morse2DRelation_mem_iff`), which it
  leaves when the cubic term is dropped (`jet_morseCubic_mem_morseRelationStratum`).
* The correction terms.  For `(x₀³ ± x₀x₁, x₁ + x₀², x₂)` and `(x₀⁴ ± x₀x₁, x₁ + x₀³, x₂)` the
  third, respectively fourth, derivative along the kernel is not in the image of the
  differential, but with the sign `+` the intrinsic derivative vanishes: these maps are
  `(x₀ y, y, x₂)` in another coordinate `y` (`jet_shearedCusp_mem_boardmanStratumThree`,
  `jet_shearedQuartic_mem_boardmanStratumFour`); the stratification tells the two signs of the
  second map apart at fourth order only (`jet_shearedQuartic_mem_iff`).
* The remaining named types: the 3D Morse singularity `(x₀, x₁, ± x₀² ± x₁² ± x₂²)` lies in
  `S₁`, `S_(1,1,1)` and `S_(1,1,1),0` (`jet_morse3D_mem_iff`); the cusp inversion
  `(x₀³ ± x₂x₀ ± x₁²x₀, x₁, x₂)` in `S₁`, `S_(0,0,1)`, `S_(0,0,1),(1,1)` and its part `(1, 1, 0)`
  (`jet_cuspInversion_mem_iff`); the cusp flip `(x₀, x₁³ ± x₁x₀ ± x₁²x₂, x₂)` in `S₁`,
  `S_(0,1,1)`, `S_(0,1,1),(0,0,1)` and its part `(1, 1, 0)` (`jet_cuspFlip_mem_iff`).
* The stratification has exactly 28 members, pairwise different (`ncard_strata3D`): each of them
  without a finer one inside, but `S_(0,1,1),(1,0,1)`, contains the jet of a polynomial map.
* Its two members at fourth order do not depend on the vectors picked in the intrinsic fourth
  derivative: they are cut out by the classes over all admissible preimages
  (`mem_strata3D_fourth_order_iff`).
* For each of the nine named types the set of the strata through the jet of the normal form is
  computed as a list of members of the stratification
  (`setOf_mem_strataInCoordinates_jet_fold` and its eight companions).
-/

namespace Manifold

namespace CerfSanity

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `(x, t) ↦ (f x, φ t)` of the cylinder to `ℝ × [0, 1]`, for a smooth `φ` which maps
the interval into itself. -/
noncomputable def timeMap (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hmem : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ).prod (𝓡∂ 1), ℝ × unitInterval⟯ :=
  ⟨fun z => (f z.1, ⟨φ z.2, hmem z.2.2⟩),
    (f.contMDiff.comp contMDiff_fst).prodMk (contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨(hφ.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _,
        hφ.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd)⟩)⟩

/-- The map `(x, t) ↦ (t, g x)` of the cylinder to `ℝ × [0, 1]`: the time is its first
component. -/
noncomputable def swapMap (g : C^∞⟮I, M; 𝓡∂ 1, unitInterval⟯) :
    C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ).prod (𝓡∂ 1), ℝ × unitInterval⟯ :=
  ⟨fun z => ((z.2 : ℝ), g z.1),
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk (g.contMDiff.comp contMDiff_fst)⟩

/-- The function `x ↦ x ^ 2` on the line. -/
noncomputable def sq : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => x ^ 2, (contDiff_id.pow 2).contMDiff⟩

/-! ### The distinguished open subset -/

/-- **The jets of `O`.**  The 1-jet of a smooth map `F = (f, g)` of the cylinder to `ℝ × [0, 1]`
lies in the distinguished open subset exactly when the differential of `g` does not vanish on
the time direction, as a tangent vector of the interval. -/
theorem jet_mem_distinguishedOpen_iff
    (F : C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ).prod (𝓡∂ 1), ℝ × unitInterval⟯)
    (z : M × unitInterval) :
    jet _ _ 1 F z ∈ JetSpace.distinguishedOpen ↔
      mfderiv (I.prod (𝓡∂ 1)) (𝓡∂ 1) (Prod.snd ∘ F) z
        ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) ≠ 0 := by
  have hF : MDifferentiableAt (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) F z :=
    F.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have key : mfderiv (I.prod (𝓡∂ 1)) (𝓡∂ 1) (Prod.snd ∘ F) z
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) =
      ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))
        (mfderiv (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) F z
          ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2))) :=
    (mfderiv_comp_apply z mdifferentiableAt_snd hF _).trans
      (DFunLike.congr_fun mfderiv_snd _)
  have h0 : ∀ w : EuclideanSpace ℝ (Fin 1), w 0 ≠ 0 ↔ w ≠ 0 := fun w =>
    not_congr ⟨fun h => by ext i; fin_cases i; exact h, fun h => by rw [h]; rfl⟩
  rw [key]
  exact h0 _

/-- **The time derivative in the line.**  With the interval read in the line, the jet of
`F = (f, g)` lies in `O` exactly when `∂g/∂t ≠ 0` there. -/
theorem jet_mem_distinguishedOpen_iff_val
    (F : C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ).prod (𝓡∂ 1), ℝ × unitInterval⟯)
    (z : M × unitInterval) :
    jet _ _ 1 F z ∈ JetSpace.distinguishedOpen ↔
      mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (fun y => ((F y).2 : ℝ)) z
        ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) ≠ 0 := by
  have hF : MDifferentiableAt (I.prod (𝓡∂ 1)) (𝓡∂ 1) (Prod.snd ∘ F) z :=
    mdifferentiableAt_snd.comp z
      (F.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
  have key : mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (fun y => ((F y).2 : ℝ)) z
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (F z).2
        (mfderiv (I.prod (𝓡∂ 1)) (𝓡∂ 1) (Prod.snd ∘ F) z
          ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2))) :=
    mfderiv_comp_apply z (mdifferentiableAt_subtypeVal_unitInterval _) hF _
  rw [jet_mem_distinguishedOpen_iff, key]
  exact not_congr (unitInterval_tangent_eq_zero_iff _ _).symm

/-- The map of jet spaces induced by the projection `ℝ × [0, 1] → [0, 1]`. -/
noncomputable def postcompSnd {k : ℕ} :
    JetSpace (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) (M × unitInterval) (ℝ × unitInterval) k →
      JetSpace (I.prod (𝓡∂ 1)) (𝓡∂ 1) (M × unitInterval) unitInterval k :=
  Quotient.lift (fun p => jet _ _ k ⟨Prod.snd ∘ p.2, contMDiff_snd.comp p.2.contMDiff⟩ p.1) <| by
    rintro ⟨x, f⟩ ⟨y, g⟩ ⟨rfl, h₁, h₂⟩
    have hs : extChartAt (I.prod (𝓡∂ 1)) x x ∈ range (I.prod (𝓡∂ 1)) :=
      extChartAt_target_subset_range x (mem_extChartAt_target x)
    have hd : ∀ (φ : C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ).prod (𝓡∂ 1), ℝ × unitInterval⟯)
        (m : ℕ), ContDiffWithinAt ℝ m
          (writtenInExtChartAt (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) x φ)
          (range (I.prod (𝓡∂ 1))) (extChartAt (I.prod (𝓡∂ 1)) x x) :=
      fun φ m => ((contMDiffAt_iff.1 (φ.contMDiff x)).2).of_le (by exact_mod_cast le_top)
    refine Quotient.sound ⟨rfl, congrArg Prod.snd h₁, fun m hm => ?_⟩
    change iteratedFDerivWithin ℝ m (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)) ∘
        writtenInExtChartAt (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) x f) (range (I.prod (𝓡∂ 1)))
          (extChartAt (I.prod (𝓡∂ 1)) x x) =
      iteratedFDerivWithin ℝ m (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)) ∘
        writtenInExtChartAt (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) x g) (range (I.prod (𝓡∂ 1)))
          (extChartAt (I.prod (𝓡∂ 1)) x x)
    rw [ContinuousLinearMap.iteratedFDerivWithin_comp_left _ (hd f m)
        (I.prod (𝓡∂ 1)).uniqueDiffOn hs le_rfl,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _ (hd g m)
        (I.prod (𝓡∂ 1)).uniqueDiffOn hs le_rfl, h₂ m hm]

/-- **`O` is a preimage.**  The distinguished open subset of `J¹(X × I, ℝ × I)` is the preimage,
under the projection to `J¹(X × I, I)`, of the 1-jets whose differential is nonzero on `∂t`. -/
theorem distinguishedOpen_eq_preimage_postcompSnd :
    (JetSpace.distinguishedOpen : Set (JetSpace (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1))
        (M × unitInterval) (ℝ × unitInterval) 1)) =
      postcompSnd ⁻¹' {σ | JetSpace.differential le_rfl σ
        ((0 : E), (1 : TangentSpace (𝓡∂ 1) σ.ends.1.2)) ≠ 0} := by
  ext σ
  induction σ using Quotient.ind with
  | _ p => exact jet_mem_distinguishedOpen_iff p.2 p.1

/-- The jet of `(x, t) ↦ (f x, φ t)` at `(x, t)` lies in `O` exactly when `φ' t ≠ 0`. -/
theorem jet_timeMap_mem_distinguishedOpen_iff (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hmem : MapsTo φ (Icc 0 1) (Icc 0 1)) (z : M × unitInterval) :
    jet _ _ 1 (timeMap f φ hφ hmem) z ∈ JetSpace.distinguishedOpen ↔ deriv φ (z.2 : ℝ) ≠ 0 := by
  rw [jet_mem_distinguishedOpen_iff_val]
  have h : mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (fun y : M × unitInterval => φ (y.2 : ℝ)) z
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) = deriv φ (z.2 : ℝ) :=
    mfderiv_comp_val_snd_apply_one z
      ((hφ.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).differentiableAt)
  exact Iff.of_eq (congrArg (· ≠ 0) h)

/-- No jet of `(x, t) ↦ (t, g x)` lies in `O`: only the time derivative of the component in
`[0, 1]` counts. -/
theorem jet_swapMap_notMem_distinguishedOpen (g : C^∞⟮I, M; 𝓡∂ 1, unitInterval⟯)
    (z : M × unitInterval) : jet _ _ 1 (swapMap g) z ∉ JetSpace.distinguishedOpen := by
  rw [jet_mem_distinguishedOpen_iff_val, not_not]
  exact mfderiv_comp_fst_apply_zero (g := fun x => (g x : ℝ)) z
    (((contMDiff_subtypeVal_Icc (n := ∞)).comp g.contMDiff).mdifferentiableAt
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) _

theorem mapsTo_sq : MapsTo (fun t : ℝ => t ^ 2) (Icc 0 1) (Icc 0 1) :=
  fun _ ht => ⟨sq_nonneg _, pow_le_one₀ ht.1 ht.2⟩

theorem mapsTo_one_sub : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
  fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The jets of the map `(x, t) ↦ (x ^ 2, t ^ 2)` of the cylinder over the line: the jet at a
point of the time `0` is not in `O`, the jet at a point of the time `1` is. -/
theorem jet_timeMap_sq_sq (x : ℝ) :
    jet _ _ 1 (timeMap sq (fun t => t ^ 2) (contDiff_id.pow 2) mapsTo_sq)
        (x, (0 : unitInterval)) ∉ JetSpace.distinguishedOpen ∧
      jet _ _ 1 (timeMap sq (fun t => t ^ 2) (contDiff_id.pow 2) mapsTo_sq)
        (x, (1 : unitInterval)) ∈ JetSpace.distinguishedOpen := by
  constructor
  · rw [jet_timeMap_mem_distinguishedOpen_iff, not_not]
    simp
  · rw [jet_timeMap_mem_distinguishedOpen_iff]
    simp

/-! ### The maps whose jets lie in the distinguished open subset -/

/-- **`M(O)` by the time derivative.**  A smooth map `F = (f, g)` of the cylinder to `ℝ × [0, 1]`
lies in `M(O)` exactly when `∂g/∂t` vanishes nowhere. -/
theorem mem_mapsNearPaths_iff
    (F : C^∞⟮I.prod (𝓡∂ 1), M × unitInterval; 𝓘(ℝ).prod (𝓡∂ 1), ℝ × unitInterval⟯) :
    F ∈ mapsNearPaths I ↔ ∀ z : M × unitInterval,
      mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (fun y => ((F y).2 : ℝ)) z
        ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) ≠ 0 :=
  forall_congr' fun z => jet_mem_distinguishedOpen_iff_val F z

/-- The map `(x, t) ↦ (f x, φ t)` of the cylinder over a nonempty manifold lies in `M(O)`
exactly when the derivative of `φ` has no zero in `[0, 1]`. -/
theorem timeMap_mem_mapsNearPaths_iff [Nonempty M] (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hmem : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    timeMap f φ hφ hmem ∈ mapsNearPaths I ↔ ∀ t ∈ Icc (0 : ℝ) 1, deriv φ t ≠ 0 := by
  constructor
  · intro h t ht
    obtain ⟨x⟩ := ‹Nonempty M›
    exact (jet_timeMap_mem_distinguishedOpen_iff f hφ hmem (x, ⟨t, ht⟩)).1 (h (x, ⟨t, ht⟩))
  · intro h z
    exact (jet_timeMap_mem_distinguishedOpen_iff f hφ hmem z).2 (h z.2 z.2.2)

/-- **Product paths.**  The map `(x, t) ↦ (f x, t)` lies in `M(O)`. -/
theorem timeMap_id_mem_mapsNearPaths (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    timeMap f id contDiff_id (mapsTo_id _) ∈ mapsNearPaths I := fun z =>
  (jet_timeMap_mem_distinguishedOpen_iff f contDiff_id (mapsTo_id _) z).2 (by simp)

/-- **Reversed time.**  The map `(x, t) ↦ (f x, 1 - t)` lies in `M(O)`: the time derivative has
to be nonzero, not positive. -/
theorem timeMap_one_sub_mem_mapsNearPaths (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    timeMap f (fun t => 1 - t) (contDiff_const.sub contDiff_id) mapsTo_one_sub ∈
      mapsNearPaths I := fun z =>
  (jet_timeMap_mem_distinguishedOpen_iff f (contDiff_const.sub contDiff_id) mapsTo_one_sub z).2
    (by simp)

/-- A map `(x, t) ↦ (f x, c)` whose component in `[0, 1]` does not depend on the time is not in
`M(O)`. -/
theorem timeMap_const_notMem_mapsNearPaths [Nonempty M] (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (c : unitInterval) :
    timeMap f (fun _ => (c : ℝ)) contDiff_const (fun _ _ => c.2) ∉ mapsNearPaths I := fun h =>
  (timeMap_mem_mapsNearPaths_iff f contDiff_const _).1 h 0 ⟨le_rfl, zero_le_one⟩ (by simp)

/-- The map `(x, t) ↦ (f x, t ^ 2)` is not in `M(O)`: its time derivative vanishes at the
time `0`, and the condition is asked at every point of the cylinder, its ends included. -/
theorem timeMap_sq_notMem_mapsNearPaths [Nonempty M] (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    timeMap f (fun t => t ^ 2) (contDiff_id.pow 2) mapsTo_sq ∉ mapsNearPaths I := by
  rw [timeMap_mem_mapsNearPaths_iff]
  intro h
  exact h 0 ⟨le_rfl, zero_le_one⟩ (by simp)

/-- The map `(x, t) ↦ (t, g x)`, whose first component is the time, is not in `M(O)`. -/
theorem swapMap_notMem_mapsNearPaths [Nonempty M] (g : C^∞⟮I, M; 𝓡∂ 1, unitInterval⟯) :
    swapMap g ∉ mapsNearPaths I := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  exact jet_swapMap_notMem_distinguishedOpen g (x, 0) (h (x, 0))

/-! ### The cylinder over the line -/

/-- The path `(x, t) ↦ (x ^ 2, t)` of functions on the line lies in `M(O)`. -/
theorem timeMap_sq_id_mem : timeMap sq id contDiff_id (mapsTo_id _) ∈ mapsNearPaths 𝓘(ℝ) :=
  timeMap_id_mem_mapsNearPaths sq

/-- The reversed path `(x, t) ↦ (x ^ 2, 1 - t)` on the line lies in `M(O)`. -/
theorem timeMap_sq_one_sub_mem :
    timeMap sq (fun t => 1 - t) (contDiff_const.sub contDiff_id) mapsTo_one_sub ∈
      mapsNearPaths 𝓘(ℝ) :=
  timeMap_one_sub_mem_mapsNearPaths sq

/-- The map `(x, t) ↦ (x ^ 2, t ^ 2)` on the line is not in `M(O)`. -/
theorem timeMap_sq_sq_notMem :
    timeMap sq (fun t => t ^ 2) (contDiff_id.pow 2) mapsTo_sq ∉ mapsNearPaths 𝓘(ℝ) :=
  timeMap_sq_notMem_mapsNearPaths sq

/-- The map `(x, t) ↦ (t, 0)` on the line is not in `M(O)`. -/
theorem swapMap_const_notMem :
    swapMap (ContMDiffMap.const (0 : unitInterval) : C^∞⟮𝓘(ℝ), ℝ; 𝓡∂ 1, unitInterval⟯) ∉ mapsNearPaths 𝓘(ℝ) :=
  swapMap_notMem_mapsNearPaths _

end CerfSanity

namespace StrataSanity

open Set JetSpace
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (Fin 3 → ℝ) H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The first-order type of the `2`-jets of a set: all of them have a differential of corank
one. -/
def IsCorankOne (T : Set (JetSpace I I' M N 2)) : Prop :=
  T ⊆ truncate one_le_two ⁻¹' thomBoardmanStratum 1

theorem isCorankOne_foldFlagStratum (a b : ℕ) :
    IsCorankOne (foldFlagStratum a b : Set (JetSpace I I' M N 2)) := fun _ h => h.1.2

theorem isCorankOne_morseFlagStratum (a b c : ℕ) :
    IsCorankOne (morseFlagStratum a b c : Set (JetSpace I I' M N 2)) := fun _ h => h.1.2

theorem isCorankOne_morse3DStratum : IsCorankOne (morse3DStratum : Set (JetSpace I I' M N 2)) :=
  fun _ h => h.1.2

/-- Every stratum of the refined stratification is one of the four corank strata `S₀`, …, `S₃`
or lies in the corank-one stratum `S₁`. -/
theorem eq_or_subset_of_mem_strataInCoordinates {S : Set (JetSpace I I' M N 4)}
    (hS : S ∈ strataInCoordinates) :
    (∃ r ≤ 3, S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum r) ∨
      S ⊆ truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 := by
  have key : ∀ T : Set (JetSpace I I' M N 2), IsCorankOne T →
      truncate (show 2 ≤ 4 by norm_num) ⁻¹' T ⊆
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 := by
    intro T hT σ hσ
    have := hT hσ
    rwa [mem_preimage, truncate_truncate] at this
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by norm_num, rfl⟩
    · exact Or.inl ⟨1, by norm_num, rfl⟩
    · exact Or.inl ⟨2, by norm_num, rfl⟩
    · exact Or.inl ⟨3, by norm_num, rfl⟩
    · exact Or.inr fun σ h => h.2
    · exact Or.inr fun σ h => h.2
    · exact Or.inr fun σ h => h.2
  · obtain ⟨T, hT, rfl⟩ := hS
    refine Or.inr (key T ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isCorankOne_foldFlagStratum _ _
    · exact isCorankOne_foldFlagStratum _ _
    · exact isCorankOne_foldFlagStratum _ _
    · exact isCorankOne_morse3DStratum
    · exact fun _ h => h.1.2
    · exact isCorankOne_morseFlagStratum _ _ _
    · exact isCorankOne_morseFlagStratum _ _ _
    · exact isCorankOne_morseFlagStratum _ _ _
    · exact isCorankOne_morseFlagStratum _ _ _
    · exact isCorankOne_morseFlagStratum _ _ _
    · exact isCorankOne_morseFlagStratum _ _ _
  · obtain ⟨A, hA, r, -, rfl⟩ := hS
    refine Or.inr (inter_subset_left.trans (key A ?_))
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact isCorankOne_foldFlagStratum _ _
    · exact isCorankOne_foldFlagStratum _ _
    · exact isCorankOne_morseFlagStratum _ _ _
  · obtain ⟨r, -, rfl⟩ := hS
    refine Or.inr fun σ h => ?_
    have h1 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h1
    exact key _ (isCorankOne_morseFlagStratum _ _ _) h1
  · obtain ⟨r, -, rfl⟩ := hS
    exact Or.inr (inter_subset_left.trans (key _ (isCorankOne_foldFlagStratum _ _)))

/-! ### Uniqueness of the types -/

/-- A `1`-jet has one flag type `(r, s, t)` only. -/
theorem flagStratum_unique {σ : JetSpace I I' M N 1} {r s t r' s' t' : ℕ}
    (h : σ ∈ flagStratum r s t) (h' : σ ∈ flagStratum r' s' t') : r = r' ∧ s = s' ∧ t = t' := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨h1', h2'⟩, h3'⟩ := h'
  simp only [thomBoardmanStratum, LinearMap.corankLocus, mem_ofPred_eq] at h1 h2 h3 h1' h2' h3'
  omega

/-- A `2`-jet over `S_(0,0,1)` has one type `(a, b)` only. -/
theorem foldFlagStratum_unique {σ : JetSpace I I' M N 2} {a b a' b' : ℕ}
    (h : σ ∈ foldFlagStratum a b) (h' : σ ∈ foldFlagStratum a' b') : a = a' ∧ b = b' := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨-, h2', h3'⟩ := h'
  simp only [LinearMap.corankLocus, mem_ofPred_eq] at h2 h3 h2' h3'
  omega

/-- A `2`-jet over `S_(0,1,1)` has one type `(a, b, c)` only. -/
theorem morseFlagStratum_unique {σ : JetSpace I I' M N 2}
    {a b c a' b' c' : ℕ} (h : σ ∈ morseFlagStratum a b c) (h' : σ ∈ morseFlagStratum a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨-, h2, h3, h4⟩ := h
  obtain ⟨-, h2', h3', h4'⟩ := h'
  simp only [LinearMap.corankLocus, mem_ofPred_eq] at h2 h3 h4 h2' h3' h4'
  omega

/-! ### The strata through a jet of Morse type -/

/-- The strata through a `4`-jet whose `2`-jet has the type `(a, b, c)` over `S_(0,1,1)`, for
`(a, b, c)` other than `(0, 0, 1)` and `(1, 0, 0)` (the two types that are divided further at
higher order): the corank-one stratum `S₁`, the stratum `S_(0,1,1)` and the stratum
`S_(0,1,1),(a,b,c)`. -/
theorem eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum {a b c : ℕ}
    (h001 : (a, b, c) ≠ (0, 0, 1))
    (h100 : (a, b, c) ≠ (1, 0, 0)) {σ : JetSpace I I' M N 4}
    (hσ : truncate (show 2 ≤ 4 by norm_num) σ ∈ morseFlagStratum a b c)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) (h : σ ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1 ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum a b c := by
  have hflag : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 0 1 1 := by
    have := hσ.1
    rwa [truncate_truncate] at this
  have h2 : ∀ {T : Set (JetSpace I I' M N 2)} {r s t : ℕ},
      T ⊆ truncate one_le_two ⁻¹' flagStratum r s t →
      truncate (show 2 ≤ 4 by norm_num) σ ∈ T → r = 0 ∧ s = 1 ∧ t = 1 := by
    intro T r s t hT hm
    have := hT hm
    rw [mem_preimage, truncate_truncate] at this
    exact flagStratum_unique this hflag
  have hfold : ∀ x y : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ foldFlagStratum x y :=
    fun x y hm => by simpa using (h2 (fun _ h => h.1) hm).2.1
  have hmorse : ∀ x y z : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∈ morseFlagStratum x y z →
      x = a ∧ y = b ∧ z = c := fun x y z hm => morseFlagStratum_unique hm hσ
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (flagStratum_unique h hflag).2.1 (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd (flagStratum_unique h hflag).1 (by norm_num)
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h
      exact Or.inr (Or.inr rfl)
  · obtain ⟨A, hA, r, -, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact absurd h.1 (hfold _ _)
    · exact absurd h.1 (hfold _ _)
    · obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h.1
      exact absurd rfl h001
  · obtain ⟨r, -, rfl⟩ := hS
    have h1 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h1
    obtain ⟨rfl, rfl, rfl⟩ := hmorse _ _ _ h1
    exact absurd rfl h100
  · obtain ⟨r, -, rfl⟩ := hS
    exact absurd h.1 (hfold _ _)

/-- The strata through a `4`-jet whose `2`-jet has the type `(a, b)` over `S_(0,0,1)`, for
`(a, b)` other than `(0, 1)` and `(1, 1)` (the two types that are divided further at higher
order): the corank-one stratum `S₁`, the stratum `S_(0,0,1)` and the stratum
`S_(0,0,1),(a,b)`. -/
theorem eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum {a b : ℕ} (h01 : (a, b) ≠ (0, 1))
    (h11 : (a, b) ≠ (1, 1)) {σ : JetSpace I I' M N 4}
    (hσ : truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum a b)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) (h : σ ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum a b := by
  have hflag : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 0 0 1 := by
    have := hσ.1
    rwa [truncate_truncate] at this
  have h2 : ∀ {T : Set (JetSpace I I' M N 2)} {r s t : ℕ},
      T ⊆ truncate one_le_two ⁻¹' flagStratum r s t →
      truncate (show 2 ≤ 4 by norm_num) σ ∈ T → r = 0 ∧ s = 0 ∧ t = 1 := by
    intro T r s t hT hm
    have := hT hm
    rw [mem_preimage, truncate_truncate] at this
    exact flagStratum_unique this hflag
  have hmorse : ∀ x y z : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ morseFlagStratum x y z :=
    fun x y z hm => by simpa using (h2 (fun _ h => h.1) hm).2.1
  have hfold : ∀ x y : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum x y →
      x = a ∧ y = b := fun x y hm => foldFlagStratum_unique hm hσ
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd (flagStratum_unique h hflag).2.1 (by norm_num)
    · exact absurd (flagStratum_unique h hflag).1 (by norm_num)
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hfold _ _ h
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl⟩ := hfold _ _ h
      exact Or.inr (Or.inr rfl)
    · obtain ⟨rfl, rfl⟩ := hfold _ _ h
      exact Or.inr (Or.inr rfl)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
  · obtain ⟨A, hA, r, -, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hfold _ _ h.1
      exact absurd rfl h01
    · obtain ⟨rfl, rfl⟩ := hfold _ _ h.1
      exact absurd rfl h11
    · exact absurd h.1 (hmorse _ _ _)
  · obtain ⟨r, -, rfl⟩ := hS
    have h1 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h1
    exact absurd h1 (hmorse _ _ _)
  · obtain ⟨r, -, rfl⟩ := hS
    obtain ⟨rfl, rfl⟩ := hfold _ _ h.1
    exact absurd rfl h01

/-! ### The strata cover -/

/-- The strata of the refined stratification cover the jet space: every `4`-jet lies in one of
the corank strata `S₀`, …, `S₃`. -/
theorem sUnion_strataInCoordinates :
    ⋃₀ (strataInCoordinates : Set (Set (JetSpace I I' M N 4))) = univ := by
  refine eq_univ_of_forall fun σ => ?_
  set φ : E →ₗ[ℝ] (Fin 3 → ℝ) :=
    (differential le_rfl (truncate (show 1 ≤ 4 by norm_num) σ) : E →ₗ[ℝ] (Fin 3 → ℝ)) with hφ
  have h1 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ E := LinearMap.finrank_range_le φ
  have h2 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (Fin 3 → ℝ) :=
    Submodule.finrank_le _
  have h3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank ℝ (LinearMap.range φ) + r =
      min (Module.finrank ℝ E) (Module.finrank ℝ (Fin 3 → ℝ)) :=
    ⟨min (Module.finrank ℝ E) (Module.finrank ℝ (Fin 3 → ℝ)) - Module.finrank ℝ (LinearMap.range φ),
      by omega⟩
  have hr3 : r ≤ 3 := by omega
  refine ⟨truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum r, ?_, hr⟩
  refine Or.inl (Or.inl (Or.inl (Or.inl ⟨thomBoardmanStratum r, ?_, rfl⟩)))
  interval_cases r <;> simp

/-! ### Criteria at second order -/

omit [FiniteDimensional ℝ E] in
/-- If the second derivative of a `2`-jet vanishes, so do its restrictions. -/
theorem secondDerivativeOn_eq_zero {σ : JetSpace I I' M N 2}
    (h0 : iteratedDerivative 2 le_rfl σ = 0) (A B : Submodule ℝ E) :
    secondDerivativeOn A B σ = 0 := by
  ext u v
  simp [secondDerivativeOn, h0]

/-- A `2`-jet of type `(0, 1, 1)` on a three-dimensional source whose second derivative vanishes
lies in the most degenerate stratum `S_(0,1,1),(2,1,1)`. -/
theorem mem_morseFlagStratum_two_one_one (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 1 1)
    (h0 : iteratedDerivative 2 le_rfl σ = 0) : σ ∈ morseFlagStratum 2 1 1 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ : Module.finrank ℝ (LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)) = 2 := by
    have h2 : Module.finrank ℝ (LinearMap.range (((ContinuousLinearMap.pi fun i : Fin 2 =>
        (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp
          (differential one_le_two σ) : E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)) + 1 =
        min (Module.finrank ℝ E) (Module.finrank ℝ (Fin 2 → ℝ)) := by
      rw [← differential_truncate le_rfl one_le_two σ]
      exact hflag.1.2
    rw [hE, Module.finrank_fin_fun] at h2
    have hn := LinearMap.finrank_range_add_finrank_ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)
    norm_num at h2
    omega
  refine ⟨hflag, ?_, ?_, ?_⟩
  · rw [secondDerivativeOn_eq_zero h0, zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₂, hL]
    rfl
  · rw [secondDerivativeOn_eq_zero h0, zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₂,
      hK₁, hL]
    rfl
  · rw [secondDerivativeOn_eq_zero h0, zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₁, hL]
    rfl

/-- The kernel `K₂` of the differential followed by the projection to `ℝ × I`, over the stratum
`S_(0,1,1)` of a three-dimensional source, is a plane. -/
theorem finrank_ker_of_mem_flagStratum_zero_one_one (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 1 1) :
    Module.finrank ℝ (LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)) = 2 := by
  have h2 : Module.finrank ℝ (LinearMap.range (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp
        (differential one_le_two σ) : E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)) + 1 =
      min (Module.finrank ℝ E) (Module.finrank ℝ (Fin 2 → ℝ)) := by
    rw [← differential_truncate le_rfl one_le_two σ]
    exact hflag.1.2
  rw [hE, Module.finrank_fin_fun] at h2
  have hn := LinearMap.finrank_range_add_finrank_ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
      E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)
  norm_num at h2
  omega

/-- The kernel `K₂` of the differential followed by the projection to `I`, over the stratum
`S_(0,0,1)` of a three-dimensional source, is a plane. -/
theorem finrank_ker_of_mem_flagStratum_zero_zero_one (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 0 1) :
    Module.finrank ℝ (LinearMap.ker (((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (differential one_le_two σ) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) = 2 := by
  have h2 : Module.finrank ℝ (LinearMap.range (((ContinuousLinearMap.proj 2 :
      (Fin 3 → ℝ) →L[ℝ] ℝ).comp (differential one_le_two σ) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) + 0 =
      min (Module.finrank ℝ E) (Module.finrank ℝ ℝ) := by
    rw [← differential_truncate le_rfl one_le_two σ]
    exact hflag.1.1
  rw [hE, Module.finrank_self] at h2
  have hn := LinearMap.finrank_range_add_finrank_ker (((ContinuousLinearMap.proj 2 :
    (Fin 3 → ℝ) →L[ℝ] ℝ).comp (differential one_le_two σ) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
  norm_num at h2
  omega

omit [FiniteDimensional ℝ E] in
/-- A restriction of the second derivative of a `2`-jet with a value outside the image of the
differential is not zero. -/
theorem secondDerivativeOn_ne_zero {σ : JetSpace I I' M N 2}
    {A B : Submodule ℝ E} {u v : E} (hu : u ∈ A) (hv : v ∈ B)
    (huv : iteratedDerivative 2 le_rfl σ ![u, v] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    secondDerivativeOn A B σ ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h ⟨u, hu⟩) ⟨v, hv⟩
  exact huv ((Submodule.Quotient.mk_eq_zero _).1 h1)

/-- **Fold jets.**  A `2`-jet of type `(0, 0, 1)` on a three-dimensional source whose second
derivative, on a vector `v` of the kernel of the differential, is not in the image of the
differential, lies in the fold stratum `S_(0,0,1),(0,0)`. -/
theorem mem_foldFlagStratum_zero_zero (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 0 1) {v : E}
    (hv : differential one_le_two σ v = 0)
    (hvv : iteratedDerivative 2 le_rfl σ ![v, v] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ foldFlagStratum 0 0 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ := finrank_ker_of_mem_flagStratum_zero_zero_one hE hflag
  have hv₁ : v ∈ kernel one_le_two σ := hv
  have hv₂ : v ∈ LinearMap.ker (((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (differential one_le_two σ) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) := by
    simp [hv]
  refine ⟨hflag, ?_, ?_⟩
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero hv₂ hv₁ hvv)
    rw [Module.finrank_linearMap, hK₂, hK₁, hL]
    rfl
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero hv₁ hv₁ hvv)
    rw [Module.finrank_linearMap, hK₁, hL]
    rfl

/-- **Morse jets.**  A `2`-jet of type `(0, 1, 1)` on a three-dimensional source lies in the
stratum `S_(0,1,1),(0,0,0)` if its second derivative is non-degenerate on the plane `K₂` modulo the
image of the differential, and does not vanish there on a vector `v` of the kernel of the
differential. -/
theorem mem_morseFlagStratum_zero_zero_zero (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 1 1)
    (hinj : ∀ u : E, (∀ i : Fin 2, differential one_le_two σ u i.succ = 0) →
      (∀ w : E, (∀ i : Fin 2, differential one_le_two σ w i.succ = 0) →
        iteratedDerivative 2 le_rfl σ ![u, w] ∈
          LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) → u = 0)
    {v : E} (hv : differential one_le_two σ v = 0)
    (hvv : iteratedDerivative 2 le_rfl σ ![v, v] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ morseFlagStratum 0 0 0 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ := finrank_ker_of_mem_flagStratum_zero_one_one hE hflag
  have hmem : ∀ u : E, u ∈ LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ) ↔
      ∀ i : Fin 2, differential one_le_two σ u i.succ = 0 := by
    intro u
    simp [funext_iff]
  have hv₁ : v ∈ kernel one_le_two σ := hv
  have hv₂ : v ∈ LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ) := (hmem v).2 fun i => by simp [hv]
  refine ⟨hflag, ?_, ?_, ?_⟩
  · refine mem_corankLocus_zero_of_injective ?_ ?_
    · rw [Module.finrank_linearMap, hK₂, hL]
    · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      refine Subtype.ext (hinj u ((hmem u).1 u.2) fun w hw => ?_)
      have h1 := LinearMap.congr_fun hu ⟨w, (hmem w).2 hw⟩
      exact (Submodule.Quotient.mk_eq_zero _).1 h1
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero hv₂ hv₁ hvv)
    rw [Module.finrank_linearMap, hK₂, hK₁, hL]
    rfl
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero hv₁ hv₁ hvv)
    rw [Module.finrank_linearMap, hK₁, hL]
    rfl

/-! ### Jets of maps of `ℝ³` -/

/-- A smooth map of `ℝ³` to itself, as a map of manifolds. -/
noncomputable def smoothMap (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (hf : ContDiff ℝ ∞ f) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨f, hf.contMDiff⟩

/-- The linear map `(x₀, x₁, x₂) ↦ (x₀, 0, x₂)` of `ℝ³`. -/
noncomputable def dropMiddle : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, 0, ContinuousLinearMap.proj 2]

/-- The map `(x₀, 0, x₂)` is the projection onto the coordinates `0` and `2`. -/
theorem dropMiddle_eq : dropMiddle = coordProj {0, 2} := by
  ext p l
  fin_cases l <;> simp [dropMiddle, coordProj_apply]

/-- The differential at the origin of the jet of `p ↦ L p + B p p` is `L`. -/
theorem differential_jet_smoothMap {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hq : ∀ p, f p = L p + B p p) {k : ℕ} (hk : 1 ≤ k) :
    differential hk (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k (smoothMap f hf) 0) = L :=
  differential_jet_zero_of_quadratic (smoothMap f hf) hq hk

/-- The second derivative at the origin of the jet of `p ↦ L p + B p p` is
`(v, w) ↦ B v w + B w v`. -/
theorem iteratedDerivative_two_jet_smoothMap {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    {L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hq : ∀ p, f p = L p + B p p) {k : ℕ} (hk : 2 ≤ k) (m : Fin 2 → Fin 3 → ℝ) :
    iteratedDerivative 2 hk (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k (smoothMap f hf) 0) m =
      B (m 0) (m 1) + B (m 1) (m 0) :=
  iteratedDerivative_two_jet_quadratic hk (smoothMap f hf) hq 0 m

/-- The differential of the jet of a linear map is the map. -/
theorem differential_jet_linear (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (a : Fin 3 → ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    differential hk (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k (smoothMap L L.contDiff) a) = L :=
  differential_jet_of_linear (smoothMap L L.contDiff) L (fun _ => rfl) a hk

/-- The second derivative of the jet of a linear map vanishes. -/
theorem iteratedDerivative_two_jet_linear (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (a : Fin 3 → ℝ)
    {k : ℕ} (hk : 2 ≤ k) :
    iteratedDerivative 2 hk
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k (smoothMap L L.contDiff) a) = 0 :=
  iteratedDerivative_two_jet_of_linear (smoothMap L L.contDiff) L (fun _ => rfl) a hk

/-- The flag type `(r, s, t)` of the `1`-jet of a map of `ℝ³` whose differential is the
projection onto the coordinates in `s`. -/
theorem mem_flagStratum_iff_of_differential
    {τ : JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 1}
    {s : Finset (Fin 3)} (hd : differential le_rfl τ = coordProj s) (r s' t : ℕ) :
    τ ∈ flagStratum r s' t ↔ (if (2 : Fin 3) ∈ s then 1 else 0) + r = 1 ∧
      (Finset.univ.filter fun i : Fin 2 => i.succ ∈ s).card + s' = 2 ∧ s.card + t = 3 := by
  simp only [flagStratum, thomBoardmanStratum, LinearMap.corankLocus, mem_inter_iff, mem_ofPred_eq]
  rw [hd, finrank_range_coordProj, finrank_range_proj_comp_coordProj,
    finrank_range_pi_comp_coordProj Fin.succ (Fin.succ_injective 2), Module.finrank_fin_fun,
    Module.finrank_fin_fun, Module.finrank_self]
  norm_num [and_assoc]

/-! ### The strata through the jets of the linear maps -/

/-- **Local diffeomorphisms.**  The `4`-jets of the identity of `ℝ³` lie in one stratum of the
refined stratification only, the stratum `S₀` of the jets with invertible differential. -/
theorem jet_id_mem_iff (a : Fin 3 → ℝ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (ContinuousLinearMap.id ℝ _).contDiff)
        a ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 0 := by
  have key := mem_thomBoardmanStratum_iff_of_differential
    ((differential_jet_linear (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) a (le_refl 1)).trans
      coordProj_univ.symm)
  constructor
  · intro h
    rcases eq_or_subset_of_mem_strataInCoordinates hS with ⟨r, -, rfl⟩ | hsub
    · have := (key r).1 ((jet_mem_preimage_truncate _ _ _ _).1 h)
      obtain rfl : r = 0 := by simpa using this
      rfl
    · have := (key 1).1 ((jet_mem_preimage_truncate _ _ _ _).1 (hsub h))
      simp at this
  · rintro rfl
    exact (jet_mem_preimage_truncate _ _ _ _).2 ((key 0).2 (by simp))

/-- **A stratum through the identity.**  The `4`-jet of the identity of `ℝ³` at the origin lies in
some stratum of the refined stratification: the local diffeomorphisms are not left out. -/
theorem exists_mem_strataInCoordinates_jet_id :
    ∃ S ∈ (strataInCoordinates : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
        (Fin 3 → ℝ) 4))),
      jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
          (ContinuousLinearMap.id ℝ _).contDiff) 0 ∈ S := by
  have h := mem_univ (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
    (smoothMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (ContinuousLinearMap.id ℝ _).contDiff) 0)
  rw [← sUnion_strataInCoordinates] at h
  exact h

/-- **The constant maps.**  The `4`-jets of the zero map of `ℝ³` lie in one stratum of the refined
stratification only, the stratum `S₃` of the jets with vanishing differential. -/
theorem jet_zero_mem_iff (a : Fin 3 → ℝ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
          (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).contDiff) a ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 3 := by
  have key := mem_thomBoardmanStratum_iff_of_differential
    ((differential_jet_linear (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) a (le_refl 1)).trans
      coordProj_empty.symm)
  constructor
  · intro h
    rcases eq_or_subset_of_mem_strataInCoordinates hS with ⟨r, -, rfl⟩ | hsub
    · have := (key r).1 ((jet_mem_preimage_truncate _ _ _ _).1 h)
      obtain rfl : r = 3 := by simpa using this
      rfl
    · have := (key 1).1 ((jet_mem_preimage_truncate _ _ _ _).1 (hsub h))
      simp at this
  · rintro rfl
    exact (jet_mem_preimage_truncate _ _ _ _).2 ((key 3).2 (by simp))

/-- **Not a stratum.**  The set of all `4`-jets of maps of `ℝ³` is not a stratum of the refined
stratification: the identity and the zero map have no stratum in common. -/
theorem univ_notMem_strataInCoordinates :
    (univ : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)) ∉
      strataInCoordinates := by
  intro h
  have h1 := (jet_id_mem_iff 0 h).1 (mem_univ _)
  have h2 := (jet_zero_mem_iff 0 h).1 (mem_univ _)
  have h3 := (jet_id_mem_iff 0 h).1 (mem_univ _)
  rw [h2] at h3
  have key := mem_thomBoardmanStratum_iff_of_differential
    ((differential_jet_linear (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 0 (le_refl 1)).trans
      coordProj_univ.symm)
  have h4 : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (ContinuousLinearMap.id ℝ _).contDiff)
      0 ∈ truncate (show 1 ≤ 4 by norm_num) ⁻¹'
        (thomBoardmanStratum 3 : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
          (Fin 3 → ℝ) 1)) := h2 ▸ mem_univ _
  have := (key 3).1 ((jet_mem_preimage_truncate _ _ _ _).1 h4)
  simp at this

/-- The `2`-jets of the linear map `(x₀, x₁, x₂) ↦ (x₀, 0, x₂)` have the flag type `(0, 1, 1)`
and the most degenerate second-order type `(2, 1, 1)`. -/
theorem jet_two_coordProj_mem_morseFlagStratum (a : Fin 3 → ℝ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap dropMiddle dropMiddle.contDiff) a ∈
      morseFlagStratum 2 1 1 := by
  refine mem_morseFlagStratum_two_one_one (Module.finrank_fin_fun ℝ) ?_
    (iteratedDerivative_two_jet_linear _ a le_rfl)
  rw [truncate_jet]
  exact (mem_flagStratum_iff_of_differential
    ((differential_jet_linear _ a le_rfl).trans dropMiddle_eq) 0 1 1).2 (by decide)

/-- **A degenerate jet.**  The `4`-jets of the linear map `(x₀, x₁, x₂) ↦ (x₀, 0, x₂)` lie in
three strata of the refined stratification: the corank-one stratum `S₁`, the stratum `S_(0,1,1)`
of its flag type and the most degenerate stratum `S_(0,1,1),(2,1,1)` over it. -/
theorem jet_coordProj_mem_iff (a : Fin 3 → ℝ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap dropMiddle dropMiddle.contDiff) a ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 2 1 1 := by
  have h2 := jet_two_coordProj_mem_morseFlagStratum a
  have h1 : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1
      (smoothMap dropMiddle dropMiddle.contDiff) a ∈ flagStratum 0 1 1 :=
    (mem_flagStratum_iff_of_differential
      ((differential_jet_linear _ a le_rfl).trans dropMiddle_eq) 0 1 1).2 (by decide)
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap dropMiddle dropMiddle.contDiff) a) ∈ morseFlagStratum 2 1 1 := by
    rw [truncate_jet]
    exact h2
  constructor
  · exact eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum (by decide) (by decide) h2' hS
  · rintro (rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2

/-! ### The fold and the 2D Morse singularity -/

/-- **The fold.**  The `2`-jet at the origin of the fold `(± x₀², x₁, x₂)` lies in the fold
stratum `S_(0,0,1),(0,0)`. -/
theorem jet_fold_mem_foldFlagStratum (ε : ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
          (contDiff_quadratic (fold_normalForm_eq ε))) 0 ∈ foldFlagStratum 0 0 := by
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.ne_zero
  have hd := differential_jet_smoothMap (contDiff_quadratic (fold_normalForm_eq ε)) (fold_normalForm_eq ε) one_le_two
  refine mem_foldFlagStratum_zero_zero (Module.finrank_fin_fun ℝ) ?_ (v := Pi.single 0 1) ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (differential_jet_smoothMap (contDiff_quadratic (fold_normalForm_eq ε)) (fold_normalForm_eq ε) le_rfl) 0 0 1).2
      (by decide)
  · rw [hd, coordProj_eq_zero_iff]
    intro i hi
    fin_cases i <;> simp_all
  · rw [hd, mem_range_coordProj]
    intro h
    have h0 := h 0 (by decide)
    rw [iteratedDerivative_two_jet_smoothMap (contDiff_quadratic (fold_normalForm_eq ε)) (fold_normalForm_eq ε)] at h0
    simp [coordMonomial_apply, hε] at h0

/-- **The 2D Morse singularity.**  The `2`-jet at the origin of the 2D Morse singularity
`(x₀, ± x₀² ± x₁², x₂)` lies in the stratum `S_(0,1,1),(0,0,0)`. -/
theorem jet_morse2D_mem_morseFlagStratum (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε)
          (contDiff_quadratic (morse2D_normalForm_eq ε))) 0 ∈ morseFlagStratum 0 0 0 := by
  have hε₁ : ((ε.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.1.ne_zero
  have hε₂ : ((ε.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.2.ne_zero
  have hd := differential_jet_smoothMap (contDiff_quadratic (morse2D_normalForm_eq ε)) (morse2D_normalForm_eq ε)
    one_le_two
  have hD := iteratedDerivative_two_jet_smoothMap (contDiff_quadratic (morse2D_normalForm_eq ε))
    (morse2D_normalForm_eq ε) (le_refl 2)
  refine mem_morseFlagStratum_zero_zero_zero (Module.finrank_fin_fun ℝ) ?_ ?_
    (v := Pi.single 1 1) ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (differential_jet_smoothMap (contDiff_quadratic (morse2D_normalForm_eq ε)) (morse2D_normalForm_eq ε) le_rfl)
      0 1 1).2 (by decide)
  · intro u hu hw
    rw [hd] at hu
    have hu2 : u 2 = 0 := by simpa [coordProj_apply] using hu 1
    have key : ∀ w : Fin 3 → ℝ, w 2 = 0 →
        ((ε.1 : ℤ) : ℝ) * (u 0 * w 0) + ((ε.2 : ℤ) : ℝ) * (u 1 * w 1) +
          (((ε.1 : ℤ) : ℝ) * (w 0 * u 0) + ((ε.2 : ℤ) : ℝ) * (w 1 * u 1)) = 0 := by
      intro w hw2
      have h1 := hw w (by
        rw [hd]
        intro i
        fin_cases i <;> simp [coordProj_apply, hw2])
      rw [hd, mem_range_coordProj] at h1
      have h2 := h1 1 (by decide)
      rw [hD] at h2
      simpa [coordMonomial_apply] using h2
    have h0 := key (Pi.single 0 1) (by simp)
    have h1 := key (Pi.single 1 1) (by simp)
    simp at h0 h1
    funext i
    fin_cases i
    · simpa [hε₁] using h0
    · simpa [hε₂] using h1
    · exact hu2
  · rw [hd, coordProj_eq_zero_iff]
    intro i hi
    fin_cases i <;> simp_all
  · rw [hd, mem_range_coordProj]
    intro h
    have h0 := h 1 (by decide)
    rw [hD] at h0
    simp [coordMonomial_apply, hε₂] at h0

/-- **The strata through a fold.**  The `4`-jet at the origin of the fold `(± x₀², x₁, x₂)` lies
in three strata of the refined stratification: the corank-one stratum `S₁`, the stratum
`S_(0,0,1)` of its flag type and the fold stratum `S_(0,0,1),(0,0)`. -/
theorem jet_fold_mem_iff (ε : ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
          (contDiff_quadratic (fold_normalForm_eq ε))) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 0 := by
  have h2 := jet_fold_mem_foldFlagStratum ε
  have h1 : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1
      (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
        (contDiff_quadratic (fold_normalForm_eq ε))) 0 ∈ flagStratum 0 0 1 :=
    (mem_flagStratum_iff_of_differential
      (differential_jet_smoothMap (contDiff_quadratic (fold_normalForm_eq ε)) (fold_normalForm_eq ε) le_rfl) 0 0 1).2
      (by decide)
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
        (contDiff_quadratic (fold_normalForm_eq ε))) 0) ∈ foldFlagStratum 0 0 := by
    rw [truncate_jet]
    exact h2
  constructor
  · exact eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum (by decide) (by decide) h2' hS
  · rintro (rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2

/-- **The strata through a 2D Morse singularity.**  The `4`-jet at the origin of the 2D Morse
singularity `(x₀, ± x₀² ± x₁², x₂)` lies in three strata of the refined stratification: the
corank-one stratum `S₁`, the stratum `S_(0,1,1)` of its flag type and the stratum
`S_(0,1,1),(0,0,0)`. -/
theorem jet_morse2D_mem_iff (ε : ℤˣ × ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε)
          (contDiff_quadratic (morse2D_normalForm_eq ε))) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 0 := by
  have h2 := jet_morse2D_mem_morseFlagStratum ε
  have h1 : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1
      (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε)
        (contDiff_quadratic (morse2D_normalForm_eq ε))) 0 ∈ flagStratum 0 1 1 :=
    (mem_flagStratum_iff_of_differential
      (differential_jet_smoothMap (contDiff_quadratic (morse2D_normalForm_eq ε)) (morse2D_normalForm_eq ε) le_rfl)
      0 1 1).2 (by decide)
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε)
        (contDiff_quadratic (morse2D_normalForm_eq ε))) 0) ∈ morseFlagStratum 0 0 0 := by
    rw [truncate_jet]
    exact h2
  constructor
  · exact eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum (by decide) (by decide) h2' hS
  · rintro (rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2

/-- **The stratification separates a degenerate jet from a Morse jet.**  The linear map
`(x₀, x₁, x₂) ↦ (x₀, 0, x₂)` and the 2D Morse singularity `(x₀, ± x₀² ± x₁², x₂)` have the same
differential at the origin, hence the same flag type `(0, 1, 1)`, but some stratum of the refined
stratification contains the jet of the first and not the jet of the second. -/
theorem exists_mem_strataInCoordinates_jet_coordProj_mem_jet_morse2D_notMem (ε : ℤˣ × ℤˣ) :
    ∃ S ∈ (strataInCoordinates : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
        (Fin 3 → ℝ) 4))),
      jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap dropMiddle dropMiddle.contDiff) 0 ∈ S ∧
        jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε)
            (contDiff_quadratic (morse2D_normalForm_eq ε))) 0 ∉ S := by
  refine ⟨truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 2 1 1,
    Or.inl (Or.inl (Or.inl (Or.inr ⟨morseFlagStratum 2 1 1, by simp, rfl⟩))),
    (jet_mem_preimage_truncate _ _ _ _).2 (jet_two_coordProj_mem_morseFlagStratum 0), fun h => ?_⟩
  have := morseFlagStratum_unique ((jet_mem_preimage_truncate _ _ _ _).1 h)
    (jet_morse2D_mem_morseFlagStratum ε)
  simp at this

/-- The fold and the 2D Morse singularity have one stratum in common only, the corank-one
stratum `S₁`. -/
theorem eq_of_jet_fold_mem_of_jet_morse2D_mem (ε : ℤˣ) (ε' : ℤˣ × ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates)
    (h : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
        (contDiff_quadratic (fold_normalForm_eq ε))) 0 ∈ S)
    (h' : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε')
        (contDiff_quadratic (morse2D_normalForm_eq ε'))) 0 ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 := by
  have h1 : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1
      (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
        (contDiff_quadratic (fold_normalForm_eq ε))) 0 ∈ flagStratum 0 0 1 :=
    (mem_flagStratum_iff_of_differential
      (differential_jet_smoothMap (contDiff_quadratic (fold_normalForm_eq ε)) (fold_normalForm_eq ε) le_rfl) 0 0 1).2
      (by decide)
  rcases (jet_morse2D_mem_iff ε' hS).1 h' with rfl | rfl | rfl
  · rfl
  · have := flagStratum_unique ((jet_mem_preimage_truncate _ _ _ _).1 h) h1
    simp at this
  · have h3 : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
          (contDiff_quadratic (fold_normalForm_eq ε))) 0 ∈ morseFlagStratum 0 0 0 :=
      (jet_mem_preimage_truncate _ _ _ _).1 h
    have h4 := h3.1
    rw [truncate_jet] at h4
    have := flagStratum_unique h4 h1
    simp at this

/-! ### The strata through a jet of cusp type -/

/-- The strata through a `4`-jet whose `2`-jet has the type `(0, 1)` over `S_(0,0,1)`: the
corank-one stratum `S₁`, the stratum `S_(0,0,1)`, the stratum `S_(0,0,1),(0,1)`, one of its two
parts at third order and, possibly, one of the two parts at fourth order. -/
theorem eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_zero_one
    {σ : JetSpace I I' M N 4}
    (hσ : truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum 0 1)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) (h : σ ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∨
      (∃ r ≤ 1, S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
        truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree r) ∨
      ∃ r ≤ 1, S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
        boardmanStratumFour r := by
  have hflag : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 0 0 1 := by
    have := hσ.1
    rwa [truncate_truncate] at this
  have h2 : ∀ {T : Set (JetSpace I I' M N 2)} {r s t : ℕ},
      T ⊆ truncate one_le_two ⁻¹' flagStratum r s t →
      truncate (show 2 ≤ 4 by norm_num) σ ∈ T → r = 0 ∧ s = 0 ∧ t = 1 := by
    intro T r s t hT hm
    have := hT hm
    rw [mem_preimage, truncate_truncate] at this
    exact flagStratum_unique this hflag
  have hmorse : ∀ x y z : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ morseFlagStratum x y z :=
    fun x y z hm => by simpa using (h2 (fun _ h => h.1) hm).2.1
  have hfold : ∀ x y : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum x y →
      x = 0 ∧ y = 1 := fun x y hm => foldFlagStratum_unique hm hσ
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd (flagStratum_unique h hflag).2.1 (by norm_num)
    · exact absurd (flagStratum_unique h hflag).1 (by norm_num)
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hfold _ _ h).2 (by norm_num)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (hfold _ _ h).1 (by norm_num)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
  · obtain ⟨A, hA, r, hr, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))
    · exact absurd (hfold _ _ h.1).1 (by norm_num)
    · exact absurd h.1 (hmorse _ _ _)
  · obtain ⟨r, -, rfl⟩ := hS
    have h1 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h1
    exact absurd h1 (hmorse _ _ _)
  · obtain ⟨r, hr, rfl⟩ := hS
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))

/-! ### The intrinsic fourth derivative -/

omit [FiniteDimensional ℝ E] in
/-- **The intrinsic fourth derivative does not depend on the choices it makes.**  Let `σ` be a
`4`-jet with symmetric second derivative whose differential has the kernel `ℝ v`.  For every `w`
with `dσ w = D²σ(v, v)` and every `b` with `dσ b = -(D³σ(v, v, v) - 3 D²σ(v, w))`, the intrinsic
fourth derivative at `v` is the class of
`D⁴σ(v, v, v, v) - 6 D³σ(v, v, w) + 3 D²σ(w, w) + 4 D²σ(v, b)`. -/
theorem intrinsicFourthDerivative_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {σ : JetSpace I I' M N 4} {v w b : E}
    (hsymm : ∀ u u', iteratedDerivative 2 (by norm_num) σ ![u, u'] =
      iteratedDerivative 2 (by norm_num) σ ![u', u])
    (hK : ∀ u, differential (by norm_num) σ u = 0 → ∃ t : ℝ, u = t • v)
    (hw : differential (by norm_num) σ w = iteratedDerivative 2 (by norm_num) σ ![v, v])
    (hb : differential (by norm_num) σ b = -(iteratedDerivative 3 (by norm_num) σ ![v, v, v] -
      (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![v, w])) :
    intrinsicFourthDerivative σ v = Submodule.mkQ _
      (iteratedDerivative 4 le_rfl σ ![v, v, v, v] -
        (6 : ℝ) • iteratedDerivative 3 (by norm_num) σ ![v, v, w] +
        (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![w, w] +
        (4 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![v, b]) := by
  have hw₀ := Classical.epsilon_spec (p := fun w => differential (by norm_num) σ w =
    iteratedDerivative 2 (by norm_num) σ ![v, v]) ⟨w, hw⟩
  set w₀ := Classical.epsilon fun w => differential (by norm_num) σ w =
    iteratedDerivative 2 (by norm_num) σ ![v, v] with hw₀_def
  obtain ⟨s, hs⟩ := hK (w₀ - w) (by rw [map_sub, hw₀, hw, sub_self])
  have hs' : w₀ = w + s • v := by rw [← hs]; abel
  have hex : ∃ b' : E, differential (by norm_num) σ b' =
      -(iteratedDerivative 3 (by norm_num) σ ![v, v, v] -
        (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![v, w₀]) := by
    refine ⟨b + (3 * s) • w, ?_⟩
    rw [map_add, map_smul, hb, hw, hs', map_vec_two_add_right, map_vec_two_smul_right]
    module
  have hb₀ := Classical.epsilon_spec hex
  set b₀ := Classical.epsilon fun b' : E => differential (by norm_num) σ b' =
    -(iteratedDerivative 3 (by norm_num) σ ![v, v, v] -
      (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![v, w₀]) with hb₀_def
  obtain ⟨r, hr⟩ := hK (b₀ - (b + (3 * s) • w)) (by
    rw [map_sub, hb₀, map_add, map_smul, hb, hw, hs', map_vec_two_add_right,
      map_vec_two_smul_right]
    module)
  have hr' : b₀ = b + (3 * s) • w + r • v := by rw [← hr]; abel
  have key : intrinsicFourthDerivative σ v = Submodule.mkQ _
      (iteratedDerivative 4 le_rfl σ ![v, v, v, v] -
        (6 : ℝ) • iteratedDerivative 3 (by norm_num) σ ![v, v, w₀] +
        (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![w₀, w₀] +
        (4 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![v, b₀]) := rfl
  rw [key, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨(6 * s) • b + (3 * s ^ 2 + 4 * r) • w, ?_⟩
  rw [ContinuousLinearMap.coe_coe, map_add, map_smul, map_smul, hb, hw, hr', hs',
    map_vec_three_add_last,
    map_vec_three_smul_last, map_vec_two_add_right, map_vec_two_add_right,
    map_vec_two_smul_right, map_vec_two_smul_right, map_vec_two_add_right,
    map_vec_two_smul_right, map_vec_two_add_left, map_vec_two_add_left, map_vec_two_smul_left,
    map_vec_two_smul_left, hsymm w v]
  module

omit [FiniteDimensional ℝ E] in
/-- At the zero vector the intrinsic fourth derivative of a `4`-jet vanishes, if the second
derivative takes its values on the kernel of the differential in the image of the differential. -/
theorem intrinsicFourthDerivative_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {σ : JetSpace I I' M N 4}
    (hK : ∀ u, differential (by norm_num) σ u = 0 →
      iteratedDerivative 2 (by norm_num) σ ![u, u] ∈
        LinearMap.range (differential (by norm_num) σ : E →ₗ[ℝ] E')) :
    intrinsicFourthDerivative σ 0 = 0 := by
  have h0 : iteratedDerivative 2 (by norm_num) σ ![(0 : E), 0] = 0 :=
    (iteratedDerivative 2 (by norm_num) σ).map_coord_zero 0 rfl
  have hw₀ := Classical.epsilon_spec (p := fun w => differential (by norm_num) σ w =
    iteratedDerivative 2 (by norm_num) σ ![(0 : E), 0]) ⟨0, by rw [map_zero, h0]⟩
  set w₀ := Classical.epsilon fun w => differential (by norm_num) σ w =
    iteratedDerivative 2 (by norm_num) σ ![(0 : E), 0] with hw₀_def
  set b₀ := Classical.epsilon fun b' : E => differential (by norm_num) σ b' =
    -(iteratedDerivative 3 (by norm_num) σ ![(0 : E), 0, 0] -
      (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![0, w₀]) with hb₀_def
  have key : intrinsicFourthDerivative σ 0 = Submodule.mkQ _
      (iteratedDerivative 4 le_rfl σ ![(0 : E), 0, 0, 0] -
        (6 : ℝ) • iteratedDerivative 3 (by norm_num) σ ![0, 0, w₀] +
        (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![w₀, w₀] +
        (4 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![0, b₀]) := rfl
  rw [key, (iteratedDerivative 4 le_rfl σ).map_coord_zero 0 rfl,
    (iteratedDerivative 3 (by norm_num) σ).map_coord_zero 0 rfl,
    (iteratedDerivative 2 (by norm_num) σ).map_coord_zero (m := ![0, b₀]) 0 rfl, smul_zero,
    smul_zero, sub_zero, zero_add, add_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem _ _ (hK w₀ (by rw [hw₀, h0]))

/-! ### Criteria at third and fourth order -/

omit [FiniteDimensional ℝ E] in
/-- If the second derivative of a `2`-jet takes its values on `A × B` in the image of the
differential, its restriction to `A × B` vanishes. -/
theorem secondDerivativeOn_eq_zero_of_mem_range
    {σ : JetSpace I I' M N 2} {A B : Submodule ℝ E}
    (h : ∀ u ∈ A, ∀ v ∈ B, iteratedDerivative 2 le_rfl σ ![u, v] ∈
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    secondDerivativeOn A B σ = 0 := by
  ext u v
  exact (Submodule.Quotient.mk_eq_zero _).2 (h u u.2 v v.2)

/-- **Cusp-type jets at second order.**  A `2`-jet of type `(0, 0, 1)` on a three-dimensional
source lies in the stratum `S_(0,0,1),(0,1)` if its second derivative takes its values on the
kernel of the differential in the image of the differential, but not at some `(u, v)` with `u` in
the plane `K₂` and `v` in the kernel. -/
theorem mem_foldFlagStratum_zero_one (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 0 1) {u v : E}
    (hu : differential one_le_two σ u 2 = 0) (hv : differential one_le_two σ v = 0)
    (huv : iteratedDerivative 2 le_rfl σ ![u, v] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
    (hK : ∀ v₁ v₂, differential one_le_two σ v₁ = 0 → differential one_le_two σ v₂ = 0 →
      iteratedDerivative 2 le_rfl σ ![v₁, v₂] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ foldFlagStratum 0 1 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ := finrank_ker_of_mem_flagStratum_zero_zero_one hE hflag
  have hv₁ : v ∈ kernel one_le_two σ := hv
  have hu₂ : u ∈ LinearMap.ker (((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (differential one_le_two σ) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) := by
    simpa using hu
  refine ⟨hflag, ?_, ?_⟩
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero hu₂ hv₁ huv)
    rw [Module.finrank_linearMap, hK₂, hK₁, hL]
    rfl
  · rw [secondDerivativeOn_eq_zero_of_mem_range fun v₁ h₁ v₂ h₂ => hK v₁ v₂ h₁ h₂,
      zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₁, hL]
    rfl

/-- A `3`-jet lies in one stratum `S_{1,1,r}` only. -/
theorem boardmanStratumThree_unique {σ : JetSpace I I' M N 3} {r r' : ℕ}
    (h : σ ∈ boardmanStratumThree r) (h' : σ ∈ boardmanStratumThree r') : r = r' := by
  have h1 := h.2
  have h2 := h'.2
  omega

/-- A `4`-jet lies in one stratum `S_{1,1,1,r}` only. -/
theorem boardmanStratumFour_unique {σ : JetSpace I I' M N 4} {r r' : ℕ}
    (h : σ ∈ boardmanStratumFour r) (h' : σ ∈ boardmanStratumFour r') : r = r' := by
  have h1 := h.2
  have h2 := h'.2
  omega

/-- **Cusp-type jets at third order.**  A `3`-jet over `S₁,₁` on a three-dimensional source lies
in `S_{1,1,0}` if its intrinsic third derivative does not vanish at a vector of the kernel of the
intrinsic second derivative. -/
theorem mem_boardmanStratumThree_zero (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 3}
    (h11 : truncate (show 2 ≤ 3 by norm_num) σ ∈ boardmanStratum 1 1) {v : E}
    (hv : differential (show 1 ≤ 3 by norm_num) σ v = 0)
    (hvu : ∀ u, differential (show 1 ≤ 3 by norm_num) σ u = 0 →
      iteratedDerivative 2 (show 2 ≤ 3 by norm_num) σ ![v, u] ∈
        LinearMap.range (differential (show 1 ≤ 3 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
    (h3 : intrinsicThirdDerivative σ v ≠ 0) : σ ∈ boardmanStratumThree 0 := by
  refine ⟨h11, ?_⟩
  have hL : Module.finrank ℝ (Cokernel (show 1 ≤ 3 by norm_num) σ) = 1 := by
    refine finrank_cokernel_of_mem_thomBoardmanStratum_one hE _ ?_
    have h1 := h11.1
    rwa [preliminaryStratum, mem_preimage, truncate_truncate] at h1
  have hmem := (mem_map_ker_intrinsicSecondDerivative (show 2 ≤ 3 by norm_num) σ v).2 ⟨hv, hvu⟩
  have hle := Submodule.finrank_le (Submodule.span ℝ (intrinsicThirdDerivative σ ''
    ((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 3 by norm_num) σ)).map
      (kernel (show 1 ≤ 3 by norm_num) σ).subtype : Set E)))
  have hge : 1 ≤ Module.finrank ℝ (Submodule.span ℝ (intrinsicThirdDerivative σ ''
      ((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 3 by norm_num) σ)).map
        (kernel (show 1 ≤ 3 by norm_num) σ).subtype : Set E))) := by
    refine Submodule.one_le_finrank_iff.2 fun h => h3 ?_
    have h4 : intrinsicThirdDerivative σ v ∈ Submodule.span ℝ (intrinsicThirdDerivative σ ''
        ((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 3 by norm_num) σ)).map
          (kernel (show 1 ≤ 3 by norm_num) σ).subtype : Set E)) :=
      Submodule.subset_span (mem_image_of_mem _ hmem)
    rw [h] at h4
    exact (Submodule.mem_bot ℝ).1 h4
  change _ + 0 = 1
  omega

omit [FiniteDimensional ℝ E] in
/-- **Jets over `S₁,₁` with vanishing third derivative.**  A `3`-jet over `S₁,₁` lies in
`S_{1,1,1}` if its intrinsic third derivative vanishes on the kernel of the intrinsic second
derivative. -/
theorem mem_boardmanStratumThree_one [FiniteDimensional ℝ E]
    {σ : JetSpace I I' M N 3}
    (h11 : truncate (show 2 ≤ 3 by norm_num) σ ∈ boardmanStratum 1 1)
    (h3 : ∀ v, differential (show 1 ≤ 3 by norm_num) σ v = 0 →
      (∀ u, differential (show 1 ≤ 3 by norm_num) σ u = 0 →
        iteratedDerivative 2 (show 2 ≤ 3 by norm_num) σ ![v, u] ∈
          LinearMap.range (differential (show 1 ≤ 3 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ))) →
      intrinsicThirdDerivative σ v = 0) : σ ∈ boardmanStratumThree 1 := by
  refine ⟨h11, ?_⟩
  have h0 : Submodule.span ℝ (intrinsicThirdDerivative σ ''
      ((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 3 by norm_num) σ)).map
        (kernel (show 1 ≤ 3 by norm_num) σ).subtype : Set E)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_map_ker_intrinsicSecondDerivative (show 2 ≤ 3 by norm_num) σ v).1 hv
    exact h3 v h1 h2
  rw [h0, finrank_bot]

/-- **Swallowtail-type jets.**  A `4`-jet over `S_{1,1,1}` on a three-dimensional source lies in
`S_{1,1,1,0}` if its intrinsic fourth derivative does not vanish at a vector of the kernel of the
intrinsic second derivative at which the intrinsic third derivative vanishes. -/
theorem mem_boardmanStratumFour_zero (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 4}
    (h31 : truncate (show 3 ≤ 4 by norm_num) σ ∈ boardmanStratumThree 1) {v : E}
    (hv : differential (show 1 ≤ 4 by norm_num) σ v = 0)
    (hvu : ∀ u, differential (show 1 ≤ 4 by norm_num) σ u = 0 →
      iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, u] ∈
        LinearMap.range (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
    (h3 : intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0)
    (h4 : intrinsicFourthDerivative σ v ≠ 0) : σ ∈ boardmanStratumFour 0 := by
  refine ⟨h31, ?_⟩
  have hL : Module.finrank ℝ (Cokernel (show 1 ≤ 4 by norm_num) σ) = 1 := by
    refine finrank_cokernel_of_mem_thomBoardmanStratum_one hE _ ?_
    have h1 := h31.1.1
    rwa [preliminaryStratum, mem_preimage, truncate_truncate, truncate_truncate] at h1
  have hmem : v ∈ ((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ)).map
      (kernel (show 1 ≤ 4 by norm_num) σ).subtype : Set E) ∩
        {v | intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0} :=
    ⟨(mem_map_ker_intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ v).2 ⟨hv, hvu⟩, h3⟩
  have hle := Submodule.finrank_le (Submodule.span ℝ (intrinsicFourthDerivative σ ''
    (((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ)).map
      (kernel (show 1 ≤ 4 by norm_num) σ).subtype : Set E) ∩
        {v | intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0})))
  have hge : 1 ≤ Module.finrank ℝ (Submodule.span ℝ (intrinsicFourthDerivative σ ''
      (((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ)).map
        (kernel (show 1 ≤ 4 by norm_num) σ).subtype : Set E) ∩
          {v | intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0}))) := by
    refine Submodule.one_le_finrank_iff.2 fun h => h4 ?_
    have h5 : intrinsicFourthDerivative σ v ∈ Submodule.span ℝ (intrinsicFourthDerivative σ ''
        (((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ)).map
          (kernel (show 1 ≤ 4 by norm_num) σ).subtype : Set E) ∩
            {v | intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0})) :=
      Submodule.subset_span (mem_image_of_mem _ hmem)
    rw [h] at h5
    exact (Submodule.mem_bot ℝ).1 h5
  change _ + 0 = 1
  omega

/-- **Jets over `S_{1,1,1}` with vanishing fourth derivative.**  A `4`-jet over `S_{1,1,1}` lies
in `S_{1,1,1,1}` if its intrinsic fourth derivative vanishes on the vectors of the kernel of the
intrinsic second derivative at which the intrinsic third derivative vanishes. -/
theorem mem_boardmanStratumFour_one {σ : JetSpace I I' M N 4}
    (h31 : truncate (show 3 ≤ 4 by norm_num) σ ∈ boardmanStratumThree 1)
    (h4 : ∀ v, differential (show 1 ≤ 4 by norm_num) σ v = 0 →
      (∀ u, differential (show 1 ≤ 4 by norm_num) σ u = 0 →
        iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, u] ∈
          LinearMap.range (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ))) →
      intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0 →
      intrinsicFourthDerivative σ v = 0) : σ ∈ boardmanStratumFour 1 := by
  refine ⟨h31, ?_⟩
  have h0 : Submodule.span ℝ (intrinsicFourthDerivative σ ''
      (((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ)).map
        (kernel (show 1 ≤ 4 by norm_num) σ).subtype : Set E) ∩
          {v | intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0})) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨v, ⟨hv, hv3⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_map_ker_intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ v).1 hv
    exact h4 v h1 h2 hv3
  rw [h0, finrank_bot]

/-! ### Jets of maps of `ℝ³` that are quartic on the lines through the origin -/

/-- The intrinsic fourth derivative at the origin of the jet of a line quartic of `ℝ³` whose
linear coefficient is a coordinate projection with kernel `ℝ v`, at a vector `v` with `A₂ v = 0`:
it vanishes exactly when `24 A₄ v + 4 (A₂ (v + b) - A₂ v - A₂ b)` lies in the image of the
projection, for any `b` which the projection takes to `-6 A₃ v`. -/
theorem intrinsicFourthDerivative_jet_eq_zero_iff {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {s : Finset (Fin 3)} {A₂ A₃ A₄ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hG : IsLineQuartic f (coordProj s) A₂ A₃ A₄) {v b : Fin 3 → ℝ}
    (hK : ∀ u : Fin 3 → ℝ, (∀ i ∈ s, u i = 0) → ∃ t : ℝ, u = t • v) (hw : A₂ v = 0)
    (hb : coordProj s b = -((6 : ℝ) • A₃ v)) :
    intrinsicFourthDerivative
        (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (smoothMap f hG.contDiff) 0) v = 0 ↔
      ∀ i, i ∉ s → ((24 : ℝ) • A₄ v + (4 : ℝ) • (A₂ (v + b) - A₂ v - A₂ b)) i = 0 := by
  have hd := IsLineQuartic.differential_jet (G := smoothMap f hG.contDiff) hG (show 1 ≤ 4 by norm_num)
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap f hG.contDiff) hG
    (show 2 ≤ 4 by norm_num)
  have key := intrinsicFourthDerivative_eq
    (σ := jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (smoothMap f hG.contDiff) 0) (v := v) (w := 0) (b := b)
    (by
      intro u u'
      rw [hD, hD, add_comm u u']
      abel)
    (by
      intro u hu
      rw [hd, coordProj_eq_zero_iff] at hu
      exact hK u hu)
    (by rw [map_zero, IsLineQuartic.iteratedDerivative_two_jet_self (G := smoothMap f hG.contDiff) hG,
      hw, smul_zero])
    (by rw [hd, hb, IsLineQuartic.iteratedDerivative_three_jet (G := smoothMap f hG.contDiff) hG,
      ContinuousMultilinearMap.map_coord_zero _ 1 rfl, smul_zero, sub_zero])
  rw [key, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hd, mem_range_coordProj,
    IsLineQuartic.iteratedDerivative_four_jet (G := smoothMap f hG.contDiff) hG,
    ContinuousMultilinearMap.map_coord_zero _ (m := ![v, v, (0 : Fin 3 → ℝ)]) 2 rfl,
    ContinuousMultilinearMap.map_coord_zero _ (m := ![(0 : Fin 3 → ℝ), 0]) 0 rfl, hD v b,
    smul_zero, smul_zero, sub_zero, add_zero]

/-- The first basis vector of `ℝ³` spans the kernel of the projection onto the last two
coordinates. -/
theorem exists_eq_smul_single_zero (u : Fin 3 → ℝ)
    (hu : ∀ i ∈ ({1, 2} : Finset (Fin 3)), u i = 0) : ∃ t : ℝ, u = t • Pi.single 0 1 := by
  refine ⟨u 0, funext fun i => ?_⟩
  fin_cases i
  · simp
  · simpa using hu 1 (by decide)
  · simpa using hu 2 (by decide)

/-- The first basis vector of `ℝ³` lies in the kernel of the projection onto the last two
coordinates. -/
theorem single_zero_apply_eq_zero :
    ∀ i ∈ ({1, 2} : Finset (Fin 3)), (Pi.single 0 1 : Fin 3 → ℝ) i = 0 := by
  intro i hi
  fin_cases i <;> simp_all

/-! ### The cusp and the swallowtail -/

/-- The cusp `(x₀³ ± x₀x₁, x₁, x₂)` is quartic on the lines through the origin. -/
theorem isLineQuartic_cusp (ε : ℤˣ) :
    IsLineQuartic (GenericMap.SingularityType.cusp.normalForm ε) (coordProj {1, 2})
      (fun v => ![((ε : ℤ) : ℝ) * v 0 * v 1, 0, 0]) (fun v => ![v 0 ^ 3, 0, 0]) (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp <;> fun_prop
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
      ring
    · simp
    · simp

/-- **The cusp at second order.**  The `2`-jet at the origin of the cusp `(x₀³ ± x₀x₁, x₁, x₂)`
lies in the stratum `S_(0,0,1),(0,1)`. -/
theorem jet_cusp_mem_foldFlagStratum (ε : ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (GenericMap.SingularityType.cusp.normalForm ε) (isLineQuartic_cusp ε).contDiff) 0 ∈
      foldFlagStratum 0 1 := by
  have hG := isLineQuartic_cusp ε
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.ne_zero
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG (le_refl 2)
  refine mem_foldFlagStratum_zero_one (Module.finrank_fin_fun ℝ) ?_ (u := Pi.single 1 1)
    (v := Pi.single 0 1) ?_ ?_ ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 0 1).2 (by decide)
  · rw [hd]
    simp [coordProj_apply]
  · rw [hd, coordProj_eq_zero_iff]
    intro i hi
    fin_cases i <;> simp_all
  · rw [hd, hD, mem_range_coordProj]
    intro h
    have h0 := h 0 (by decide)
    simp [hε] at h0
  · intro v₁ v₂ h₁ h₂
    rw [hd, coordProj_eq_zero_iff] at h₁ h₂
    rw [hd, hD, mem_range_coordProj]
    intro i hi
    have hi0 : i = 0 := by fin_cases i <;> simp_all
    subst hi0
    simp [h₁ 1 (by decide), h₂ 1 (by decide)]

/-- The polar form of the quadratic part of the cusp, on the kernel of the differential, takes
its values in the image of the differential. -/
theorem cusp_polar (ε : ℤˣ) (v u : Fin 3 → ℝ) (hv : ∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0)
    (hu : ∀ i ∈ ({1, 2} : Finset (Fin 3)), u i = 0) (i : Fin 3)
    (hi : i ∉ ({1, 2} : Finset (Fin 3))) :
    ((fun v : Fin 3 → ℝ => ![((ε : ℤ) : ℝ) * v 0 * v 1, 0, 0]) (v + u) -
      (fun v : Fin 3 → ℝ => ![((ε : ℤ) : ℝ) * v 0 * v 1, 0, 0]) v -
      (fun v : Fin 3 → ℝ => ![((ε : ℤ) : ℝ) * v 0 * v 1, 0, 0]) u) i = 0 := by
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  simp [hv 1 (by decide), hu 1 (by decide)]

/-- **The cusp at third order.**  The `3`-jet at the origin of the cusp `(x₀³ ± x₀x₁, x₁, x₂)`
lies in the stratum `S_{1,1,0}`: over `S₁,₁`, with a nonzero intrinsic third derivative. -/
theorem jet_cusp_mem_boardmanStratumThree (ε : ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
          (isLineQuartic_cusp ε).contDiff) 0 ∈ boardmanStratumThree 0 := by
  have hG := isLineQuartic_cusp ε
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 3 by norm_num)
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (show 2 ≤ 3 by norm_num)
  refine mem_boardmanStratumThree_zero (Module.finrank_fin_fun ℝ) ?_ (v := Pi.single 0 1)
    ?_ ?_ ?_
  · rw [truncate_jet]
    exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one (G := smoothMap _ hG.contDiff) hG
      (by decide) (cusp_polar ε)
  · rw [hd, coordProj_eq_zero_iff]
    exact single_zero_apply_eq_zero
  · intro u hu
    rw [hd, coordProj_eq_zero_iff] at hu
    rw [hd, hD, mem_range_coordProj]
    exact cusp_polar ε _ u single_zero_apply_eq_zero hu
  · rw [Ne, IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
      (G := smoothMap _ hG.contDiff) hG (w := 0)
      (fun u hu => cusp_polar ε _ u single_zero_apply_eq_zero hu) (by
        funext i
        fin_cases i <;> simp)]
    intro h
    have h0 := h 0 (by decide)
    simp at h0

/-- The swallowtail `(± x₀⁴ + x₁x₀ ± x₂x₀², x₁, x₂)`. -/
def swallowtail (ε : ℤˣ × ℤˣ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((ε.1 : ℤ) : ℝ) * x 0 ^ 4 + x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * x 2 * x 0 ^ 2, x 1, x 2]

/-- The swallowtail is quartic on the lines through the origin. -/
theorem isLineQuartic_swallowtail (ε : ℤˣ × ℤˣ) :
    IsLineQuartic (swallowtail ε) (coordProj {1, 2}) (fun v => ![v 1 * v 0, 0, 0])
      (fun v => ![((ε.2 : ℤ) : ℝ) * v 2 * v 0 ^ 2, 0, 0])
      (fun v => ![((ε.1 : ℤ) : ℝ) * v 0 ^ 4, 0, 0]) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp [swallowtail] <;> fun_prop
  · funext i
    simp only [swallowtail, Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
      ring
    · simp
    · simp

/-- The polar form of the quadratic part of the swallowtail, on the kernel of the differential,
takes its values in the image of the differential. -/
theorem swallowtail_polar (v u : Fin 3 → ℝ) (hv : ∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0)
    (hu : ∀ i ∈ ({1, 2} : Finset (Fin 3)), u i = 0) (i : Fin 3)
    (hi : i ∉ ({1, 2} : Finset (Fin 3))) :
    ((fun v : Fin 3 → ℝ => ![v 1 * v 0, 0, 0]) (v + u) -
      (fun v : Fin 3 → ℝ => ![v 1 * v 0, 0, 0]) v -
      (fun v : Fin 3 → ℝ => ![v 1 * v 0, 0, 0]) u) i = 0 := by
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  simp [hv 1 (by decide), hu 1 (by decide)]

/-- **The swallowtail at second order.**  The `2`-jet at the origin of the swallowtail lies in
the stratum `S_(0,0,1),(0,1)`, as the `2`-jet of the cusp. -/
theorem jet_swallowtail_mem_foldFlagStratum (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (swallowtail ε) (isLineQuartic_swallowtail ε).contDiff) 0 ∈
      foldFlagStratum 0 1 := by
  have hG := isLineQuartic_swallowtail ε
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (le_refl 2)
  refine mem_foldFlagStratum_zero_one (Module.finrank_fin_fun ℝ) ?_ (u := Pi.single 1 1)
    (v := Pi.single 0 1) ?_ ?_ ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 0 1).2
      (by decide)
  · rw [hd]
    simp [coordProj_apply]
  · rw [hd, coordProj_eq_zero_iff]
    exact single_zero_apply_eq_zero
  · rw [hd, hD, mem_range_coordProj]
    intro h
    have h0 := h 0 (by decide)
    simp at h0
  · intro v₁ v₂ h₁ h₂
    rw [hd, coordProj_eq_zero_iff] at h₁ h₂
    rw [hd, hD, mem_range_coordProj]
    exact swallowtail_polar v₁ v₂ h₁ h₂

/-- **The swallowtail at third order.**  The `3`-jet at the origin of the swallowtail lies in the
stratum `S_{1,1,1}`: its intrinsic third derivative vanishes. -/
theorem jet_swallowtail_mem_boardmanStratumThree (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (swallowtail ε) (isLineQuartic_swallowtail ε).contDiff) 0 ∈
      boardmanStratumThree 1 := by
  have hG := isLineQuartic_swallowtail ε
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 3 by norm_num)
  refine mem_boardmanStratumThree_one ?_ fun v hv _ => ?_
  · rw [truncate_jet]
    exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one (G := smoothMap _ hG.contDiff) hG
      (by decide) swallowtail_polar
  · rw [hd, coordProj_eq_zero_iff] at hv
    rw [IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
      (G := smoothMap _ hG.contDiff) hG (w := 0) (fun u hu => swallowtail_polar v u hv hu) (by
        funext i
        fin_cases i <;> simp [hv 1 (by decide)])]
    intro i hi
    have hi0 : i = 0 := by fin_cases i <;> simp_all
    subst hi0
    simp [hv 2 (by decide)]

/-- **The swallowtail at fourth order.**  The `4`-jet at the origin of the swallowtail lies in
the stratum `S_{1,1,1,0}`: over `S_{1,1,1}`, with a nonzero intrinsic fourth derivative. -/
theorem jet_swallowtail_mem_boardmanStratumFour (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (swallowtail ε) (isLineQuartic_swallowtail ε).contDiff) 0 ∈
      boardmanStratumFour 0 := by
  have hG := isLineQuartic_swallowtail ε
  have hε : ((ε.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.1.ne_zero
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 4 by norm_num)
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (show 2 ≤ 4 by norm_num)
  refine mem_boardmanStratumFour_zero (Module.finrank_fin_fun ℝ) ?_ (v := Pi.single 0 1)
    ?_ ?_ ?_ ?_
  · rw [truncate_jet]
    exact jet_swallowtail_mem_boardmanStratumThree ε
  · rw [hd, coordProj_eq_zero_iff]
    exact single_zero_apply_eq_zero
  · intro u hu
    rw [hd, coordProj_eq_zero_iff] at hu
    rw [hd, hD, mem_range_coordProj]
    exact swallowtail_polar _ u single_zero_apply_eq_zero hu
  · rw [truncate_jet, IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
      (G := smoothMap _ hG.contDiff) hG (w := 0)
      (fun u hu => swallowtail_polar _ u single_zero_apply_eq_zero hu) (by
        funext i
        fin_cases i <;> simp)]
    intro i hi
    have hi0 : i = 0 := by fin_cases i <;> simp_all
    subst hi0
    simp
  · rw [Ne, intrinsicFourthDerivative_jet_eq_zero_iff hG (b := 0) exists_eq_smul_single_zero (by
        funext i
        fin_cases i <;> simp) (by
        funext i
        fin_cases i <;> simp)]
    intro h
    have h0 := h 0 (by decide)
    simp [hε] at h0

/-- **The swallowtail stratum.**  The `4`-jet at the origin of the swallowtail lies in the
swallowtail stratum `S_(0,0,1),(0,1)` with the Boardman symbol `(1, 1, 1, 0)`. -/
theorem jet_swallowtail_mem_swallowtailStratum (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (swallowtail ε) (isLineQuartic_swallowtail ε).contDiff) 0 ∈
      swallowtailStratum :=
  ⟨(jet_mem_preimage_truncate _ _ _ _).2 (jet_swallowtail_mem_foldFlagStratum ε),
    jet_swallowtail_mem_boardmanStratumFour ε⟩

/-- The cusp lies in no stratum of fourth order: these lie over `S_{1,1,1}`, and the intrinsic
third derivative of the cusp does not vanish. -/
theorem jet_cusp_notMem_boardmanStratumFour (ε : ℤˣ) (r : ℕ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
          (isLineQuartic_cusp ε).contDiff) 0 ∉ boardmanStratumFour r := fun h => by
  have h1 := h.1
  rw [truncate_jet] at h1
  exact absurd (boardmanStratumThree_unique h1 (jet_cusp_mem_boardmanStratumThree ε)) (by decide)

/-- **The strata through a cusp.**  The `4`-jet at the origin of the cusp
`(x₀³ ± x₀x₁, x₁, x₂)` lies in four strata of the refined stratification: the corank-one stratum
`S₁`, the stratum `S_(0,0,1)` of its flag type, the stratum `S_(0,0,1),(0,1)` and the cusp
stratum, its part with the Boardman symbol `(1, 1, 0)`. -/
theorem jet_cusp_mem_iff (ε : ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
          (isLineQuartic_cusp ε).contDiff) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0 := by
  have h2 := jet_cusp_mem_foldFlagStratum ε
  have h3 := jet_cusp_mem_boardmanStratumThree ε
  have h1 := h2.1
  rw [truncate_jet] at h1
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
        (isLineQuartic_cusp ε).contDiff) 0) ∈ foldFlagStratum 0 1 := by
    rw [truncate_jet]
    exact h2
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_zero_one h2' hS h with
      rfl | rfl | rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := boardmanStratumThree_unique ((jet_mem_preimage_truncate _ _ _ _).1 h.2) h3
      exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd h.2 (jet_cusp_notMem_boardmanStratumFour ε r)
  · rintro (rfl | rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2
    · exact ⟨(jet_mem_preimage_truncate _ _ _ _).2 h2, (jet_mem_preimage_truncate _ _ _ _).2 h3⟩

/-- **The strata through a swallowtail.**  The `4`-jet at the origin of the swallowtail lies in
five strata of the refined stratification: the corank-one stratum `S₁`, the stratum `S_(0,0,1)`
of its flag type, the stratum `S_(0,0,1),(0,1)`, its part with the Boardman symbol `(1, 1, 1)`
and the swallowtail stratum, with the Boardman symbol `(1, 1, 1, 0)`. -/
theorem jet_swallowtail_mem_iff (ε : ℤˣ × ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (swallowtail ε) (isLineQuartic_swallowtail ε).contDiff) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 1 ∨
        S = swallowtailStratum := by
  have h2 := jet_swallowtail_mem_foldFlagStratum ε
  have h3 := jet_swallowtail_mem_boardmanStratumThree ε
  have h4 := jet_swallowtail_mem_boardmanStratumFour ε
  have h1 := h2.1
  rw [truncate_jet] at h1
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (swallowtail ε) (isLineQuartic_swallowtail ε).contDiff) 0) ∈
      foldFlagStratum 0 1 := by
    rw [truncate_jet]
    exact h2
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_zero_one h2' hS h with
      rfl | rfl | rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := boardmanStratumThree_unique ((jet_mem_preimage_truncate _ _ _ _).1 h.2) h3
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain rfl := boardmanStratumFour_unique h.2 h4
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2
    · exact ⟨(jet_mem_preimage_truncate _ _ _ _).2 h2, (jet_mem_preimage_truncate _ _ _ _).2 h3⟩
    · exact jet_swallowtail_mem_swallowtailStratum ε

/-- **The stratification separates the cusp from the swallowtail.**  The cusp and the
swallowtail have the same `2`-jet type `S_(0,0,1),(0,1)`; a stratum of third order contains the
`4`-jet of the cusp and not that of the swallowtail, and the swallowtail stratum, which is one of
the strata, contains the `4`-jet of the swallowtail and not that of the cusp. -/
theorem exists_mem_strataInCoordinates_jet_cusp_mem_jet_swallowtail_notMem (ε : ℤˣ) (ε' : ℤˣ × ℤˣ) :
    (∃ S ∈ (strataInCoordinates : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
        (Fin 3 → ℝ) 4))),
      jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
            (isLineQuartic_cusp ε).contDiff) 0 ∈ S ∧
        jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (swallowtail ε') (isLineQuartic_swallowtail ε').contDiff) 0 ∉ S) ∧
      (swallowtailStratum ∈ (strataInCoordinates : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ)
        𝓘(ℝ, Fin 3 → ℝ)
        (Fin 3 → ℝ) (Fin 3 → ℝ) 4))) ∧
        jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (swallowtail ε') (isLineQuartic_swallowtail ε').contDiff) 0 ∈
            swallowtailStratum ∧
        jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
            (isLineQuartic_cusp ε).contDiff) 0 ∉ swallowtailStratum) := by
  have hc : truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
      truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0 ∈
      (strataInCoordinates : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
        (Fin 3 → ℝ) 4))) :=
    Or.inl (Or.inl (Or.inr ⟨foldFlagStratum 0 1, by simp, 0, by norm_num, rfl⟩))
  have hs : swallowtailStratum ∈ (strataInCoordinates : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ)
      𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4))) :=
    Or.inr ⟨0, by norm_num, rfl⟩
  refine ⟨⟨_, hc, (jet_cusp_mem_iff ε hc).2 (Or.inr (Or.inr (Or.inr rfl))), fun h => ?_⟩, hs,
    jet_swallowtail_mem_swallowtailStratum ε', fun h => ?_⟩
  · exact absurd (boardmanStratumThree_unique ((jet_mem_preimage_truncate _ _ _ _).1 h.2)
      (jet_swallowtail_mem_boardmanStratumThree ε')) (by decide)
  · exact jet_cusp_notMem_boardmanStratumFour ε 0 h.2

/-! ### The correction terms of the intrinsic derivatives -/

/-- The cusp `(x₀³ ± x₀x₁, x₁, x₂)` in the source coordinates `(x₀, x₁ + x₀², x₂)`; with the
sign `+` this is the map `(x₀ y, y, x₂)` in the coordinate `y = x₁ + x₀²` of the target. -/
def shearedCusp (ε : ℤˣ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 ^ 3 + ((ε : ℤ) : ℝ) * x 0 * x 1, x 1 + x 0 ^ 2, x 2]

/-- The sheared cusp is quartic on the lines through the origin. -/
theorem isLineQuartic_shearedCusp (ε : ℤˣ) :
    IsLineQuartic (shearedCusp ε) (coordProj {1, 2})
      (fun v => ![((ε : ℤ) : ℝ) * v 0 * v 1, v 0 ^ 2, 0]) (fun v => ![v 0 ^ 3, 0, 0])
      (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp [shearedCusp] <;> fun_prop
  · funext i
    simp only [shearedCusp, Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp

/-- The polar form of the quadratic part of the sheared cusp, on the kernel of the differential,
takes its values in the image of the differential. -/
theorem shearedCusp_polar (ε : ℤˣ) (v u : Fin 3 → ℝ)
    (hv : ∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0)
    (hu : ∀ i ∈ ({1, 2} : Finset (Fin 3)), u i = 0) (i : Fin 3)
    (hi : i ∉ ({1, 2} : Finset (Fin 3))) :
    ((fun v : Fin 3 → ℝ => ![((ε : ℤ) : ℝ) * v 0 * v 1, v 0 ^ 2, 0]) (v + u) -
      (fun v : Fin 3 → ℝ => ![((ε : ℤ) : ℝ) * v 0 * v 1, v 0 ^ 2, 0]) v -
      (fun v : Fin 3 → ℝ => ![((ε : ℤ) : ℝ) * v 0 * v 1, v 0 ^ 2, 0]) u) i = 0 := by
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  simp [hv 1 (by decide), hu 1 (by decide)]

/-- **The correction term of the intrinsic third derivative.**  The `3`-jet at the origin of
`(x₀³ ± x₀x₁, x₁ + x₀², x₂)` has the third derivative `D³(e₀, e₀, e₀) = 6 e₀` outside the image
of the differential for both signs.  With the sign `+` the map is `(x₀ y, y, x₂)` in the
coordinate `y = x₁ + x₀²`, without cubic term: the jet lies in `S_{1,1,1}`, the correction term
`-3 D²(v, w)` cancelling the third derivative.  With the sign `-` the map is
`(2 x₀³ - x₀ y, y, x₂)`, a cusp: the jet lies in `S_{1,1,0}`. -/
theorem jet_shearedCusp_mem_boardmanStratumThree (ε : ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (shearedCusp ε) (isLineQuartic_shearedCusp ε).contDiff) 0 ∈
      boardmanStratumThree (if ε = 1 then 1 else 0) := by
  have hG := isLineQuartic_shearedCusp ε
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 3 by norm_num)
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (show 2 ≤ 3 by norm_num)
  have h11 : truncate (show 2 ≤ 3 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
      (smoothMap (shearedCusp ε) (isLineQuartic_shearedCusp ε).contDiff) 0) ∈
      boardmanStratum 1 1 := by
    rw [truncate_jet]
    exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one (G := smoothMap _ hG.contDiff) hG
      (by decide) (shearedCusp_polar ε)
  have key : ∀ v : Fin 3 → ℝ, (∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0) →
      (intrinsicThirdDerivative (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (shearedCusp ε) (isLineQuartic_shearedCusp ε).contDiff) 0) v = 0 ↔
        6 * v 0 ^ 3 - 6 * ((ε : ℤ) : ℝ) * v 0 ^ 3 = 0) := by
    intro v hv
    rw [IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
      (G := smoothMap _ hG.contDiff) hG (w := ![0, 2 * v 0 ^ 2, 0])
      (fun u hu => shearedCusp_polar ε v u hv hu) (by
        funext i
        fin_cases i <;> simp [coordProj_apply, hv 1 (by decide)])]
    constructor
    · intro h
      have h0 := h 0 (by decide)
      simp [hv 1 (by decide)] at h0
      linarith
    · intro h i hi
      have hi0 : i = 0 := by fin_cases i <;> simp_all
      subst hi0
      simp [hv 1 (by decide)]
      linarith
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl]
    refine mem_boardmanStratumThree_one h11 fun v hv _ => ?_
    rw [hd, coordProj_eq_zero_iff] at hv
    rw [key v hv]
    simp
  · rw [if_neg (by decide)]
    refine mem_boardmanStratumThree_zero (Module.finrank_fin_fun ℝ) h11 (v := Pi.single 0 1)
      ?_ ?_ ?_
    · rw [hd, coordProj_eq_zero_iff]
      exact single_zero_apply_eq_zero
    · intro u hu
      rw [hd, coordProj_eq_zero_iff] at hu
      rw [hd, hD, mem_range_coordProj]
      exact shearedCusp_polar _ _ u single_zero_apply_eq_zero hu
    · rw [Ne, key _ single_zero_apply_eq_zero]
      norm_num

/-- The map `(x₀⁴ ± x₀x₁, x₁ + x₀³, x₂)`; with the sign `+` this is the map `(x₀ y, y, x₂)` in
the coordinate `y = x₁ + x₀³` of the target. -/
def shearedQuartic (δ : ℤˣ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 ^ 4 + ((δ : ℤ) : ℝ) * x 0 * x 1, x 1 + x 0 ^ 3, x 2]

/-- The sheared quartic is quartic on the lines through the origin. -/
theorem isLineQuartic_shearedQuartic (δ : ℤˣ) :
    IsLineQuartic (shearedQuartic δ) (coordProj {1, 2})
      (fun v => ![((δ : ℤ) : ℝ) * v 0 * v 1, 0, 0]) (fun v => ![0, v 0 ^ 3, 0])
      (fun v => ![v 0 ^ 4, 0, 0]) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp [shearedQuartic] <;> fun_prop
  · funext i
    simp only [shearedQuartic, Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp

/-- The polar form of the quadratic part of the sheared quartic, on the kernel of the
differential, takes its values in the image of the differential. -/
theorem shearedQuartic_polar (δ : ℤˣ) (v u : Fin 3 → ℝ)
    (hv : ∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0)
    (hu : ∀ i ∈ ({1, 2} : Finset (Fin 3)), u i = 0) (i : Fin 3)
    (hi : i ∉ ({1, 2} : Finset (Fin 3))) :
    ((fun v : Fin 3 → ℝ => ![((δ : ℤ) : ℝ) * v 0 * v 1, 0, 0]) (v + u) -
      (fun v : Fin 3 → ℝ => ![((δ : ℤ) : ℝ) * v 0 * v 1, 0, 0]) v -
      (fun v : Fin 3 → ℝ => ![((δ : ℤ) : ℝ) * v 0 * v 1, 0, 0]) u) i = 0 := by
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  simp [hv 1 (by decide), hu 1 (by decide)]

/-- The intrinsic third derivative at the origin of the sheared quartic vanishes on the kernel of
the differential. -/
theorem intrinsicThirdDerivative_jet_shearedQuartic (δ : ℤˣ) (v : Fin 3 → ℝ)
    (hv : ∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0) :
    intrinsicThirdDerivative (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
      (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0) v = 0 := by
  have hG := isLineQuartic_shearedQuartic δ
  rw [IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
    (G := smoothMap _ hG.contDiff) hG (w := 0) (fun u hu => shearedQuartic_polar δ v u hv hu)
    (by
      funext i
      fin_cases i <;> simp [hv 1 (by decide)])]
  intro i hi
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  simp

/-- The `3`-jet at the origin of the sheared quartic lies in `S_{1,1,1}`. -/
theorem jet_shearedQuartic_mem_boardmanStratumThree (δ : ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0 ∈
      boardmanStratumThree 1 := by
  have hG := isLineQuartic_shearedQuartic δ
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 3 by norm_num)
  refine mem_boardmanStratumThree_one ?_ fun v hv _ => ?_
  · rw [truncate_jet]
    exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one (G := smoothMap _ hG.contDiff) hG
      (by decide) (shearedQuartic_polar δ)
  · rw [hd, coordProj_eq_zero_iff] at hv
    exact intrinsicThirdDerivative_jet_shearedQuartic δ v hv

/-- **The correction terms of the intrinsic fourth derivative.**  The `4`-jet at the origin of
`(x₀⁴ ± x₀x₁, x₁ + x₀³, x₂)` has the fourth derivative `D⁴(e₀, e₀, e₀, e₀) = 24 e₀` outside the
image of the differential for both signs.  With the sign `+` the map is `(x₀ y, y, x₂)` in the
coordinate `y = x₁ + x₀³`, without quartic term: the jet lies in `S_{1,1,1,1}`, the correction
term `4 D²(v, b)` cancelling the fourth derivative.  With the sign `-` the map is
`(2 x₀⁴ - x₀ y, y, x₂)`: the jet lies in `S_{1,1,1,0}`. -/
theorem jet_shearedQuartic_mem_boardmanStratumFour (δ : ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0 ∈
      boardmanStratumFour (if δ = 1 then 1 else 0) := by
  have hG := isLineQuartic_shearedQuartic δ
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 4 by norm_num)
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (show 2 ≤ 4 by norm_num)
  have h31 : truncate (show 3 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0) ∈
      boardmanStratumThree 1 := by
    rw [truncate_jet]
    exact jet_shearedQuartic_mem_boardmanStratumThree δ
  have key : ∀ v : Fin 3 → ℝ, (∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0) → v 0 ≠ 0 →
      (intrinsicFourthDerivative (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0) v = 0 ↔
        24 * v 0 ^ 4 - 24 * ((δ : ℤ) : ℝ) * v 0 ^ 4 = 0) := by
    intro v hv hv0
    rw [intrinsicFourthDerivative_jet_eq_zero_iff hG (b := ![0, -(6 * v 0 ^ 3), 0])
      (fun u hu => by
        obtain ⟨t, rfl⟩ := exists_eq_smul_single_zero u hu
        refine ⟨t / v 0, funext fun i => ?_⟩
        fin_cases i
        · simp [div_mul_cancel₀ _ hv0]
        · simp [hv 1 (by decide)]
        · simp [hv 2 (by decide)])
      (by
        funext i
        fin_cases i <;> simp [hv 1 (by decide)])
      (by
        funext i
        fin_cases i <;> simp [coordProj_apply])]
    constructor
    · intro h
      have h0 := h 0 (by decide)
      simp [hv 1 (by decide)] at h0
      linarith
    · intro h i hi
      have hi0 : i = 0 := by fin_cases i <;> simp_all
      subst hi0
      simp [hv 1 (by decide)]
      linarith
  rcases Int.units_eq_one_or δ with rfl | rfl
  · rw [if_pos rfl]
    refine mem_boardmanStratumFour_one h31 fun v hv _ _ => ?_
    rw [hd, coordProj_eq_zero_iff] at hv
    by_cases hv0 : v 0 = 0
    · have hv' : v = 0 := by
        obtain ⟨t, rfl⟩ := exists_eq_smul_single_zero v hv
        simpa using hv0
      rw [hv']
      refine intrinsicFourthDerivative_zero fun u hu => ?_
      rw [hd, coordProj_eq_zero_iff] at hu
      rw [hd, hD, mem_range_coordProj]
      exact shearedQuartic_polar 1 u u hu hu
    · rw [key v hv hv0]
      simp
  · rw [if_neg (by decide)]
    refine mem_boardmanStratumFour_zero (Module.finrank_fin_fun ℝ) h31 (v := Pi.single 0 1)
      ?_ ?_ ?_ ?_
    · rw [hd, coordProj_eq_zero_iff]
      exact single_zero_apply_eq_zero
    · intro u hu
      rw [hd, coordProj_eq_zero_iff] at hu
      rw [hd, hD, mem_range_coordProj]
      exact shearedQuartic_polar _ _ u single_zero_apply_eq_zero hu
    · rw [truncate_jet]
      exact intrinsicThirdDerivative_jet_shearedQuartic _ _ single_zero_apply_eq_zero
    · rw [Ne, key _ single_zero_apply_eq_zero (by simp)]
      norm_num

/-- The `2`-jet at the origin of `(x₀⁴ ± x₀x₁, x₁ + x₀³, x₂)` lies in the stratum
`S_(0,0,1),(0,1)`. -/
theorem jet_shearedQuartic_mem_foldFlagStratum (δ : ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0 ∈
      foldFlagStratum 0 1 := by
  have hG := isLineQuartic_shearedQuartic δ
  have hδ : ((δ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 δ.ne_zero
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG (le_refl 2)
  refine mem_foldFlagStratum_zero_one (Module.finrank_fin_fun ℝ) ?_ (u := Pi.single 1 1)
    (v := Pi.single 0 1) ?_ ?_ ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 0 1).2 (by decide)
  · rw [hd]
    simp [coordProj_apply]
  · rw [hd, coordProj_eq_zero_iff]
    exact single_zero_apply_eq_zero
  · rw [hd, hD, mem_range_coordProj]
    intro h
    have h0 := h 0 (by decide)
    simp [hδ] at h0
  · intro v₁ v₂ h₁ h₂
    rw [hd, coordProj_eq_zero_iff] at h₁ h₂
    rw [hd, hD, mem_range_coordProj]
    exact shearedQuartic_polar δ v₁ v₂ h₁ h₂

/-- **The correction term, seen by the stratification.**  The `4`-jets at the origin of the two
maps `(x₀⁴ ± x₀x₁, x₁ + x₀³, x₂)` have the same fourth derivative on the kernel of the
differential and lie in the same four strata up to third order, but in different strata of
fourth order: with the sign `+` the map is `(x₀ y, y, x₂)` in the coordinate `y = x₁ + x₀³`,
without quartic term, and its jet lies in the stratum with the Boardman symbol `(1, 1, 1, 1)`;
with the sign `-` it lies in the swallowtail stratum, with the symbol `(1, 1, 1, 0)`. -/
theorem jet_shearedQuartic_mem_iff (δ : ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          boardmanStratumFour (if δ = 1 then 1 else 0) := by
  have h2 := jet_shearedQuartic_mem_foldFlagStratum δ
  have h3 := jet_shearedQuartic_mem_boardmanStratumThree δ
  have h4 := jet_shearedQuartic_mem_boardmanStratumFour δ
  have h1 := h2.1
  rw [truncate_jet] at h1
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (shearedQuartic δ) (isLineQuartic_shearedQuartic δ).contDiff) 0) ∈
      foldFlagStratum 0 1 := by
    rw [truncate_jet]
    exact h2
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_zero_one h2' hS h with
      rfl | rfl | rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := boardmanStratumThree_unique ((jet_mem_preimage_truncate _ _ _ _).1 h.2) h3
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain rfl := boardmanStratumFour_unique h.2 h4
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2
    · exact ⟨(jet_mem_preimage_truncate _ _ _ _).2 h2, (jet_mem_preimage_truncate _ _ _ _).2 h3⟩
    · exact ⟨(jet_mem_preimage_truncate _ _ _ _).2 h2, h4⟩

/-! ### The Morse relation -/

/-- The strata through a `4`-jet whose `2`-jet has the type `(1, 0, 0)` over `S_(0,1,1)`: the
corank-one stratum `S₁`, the stratum `S_(0,1,1)`, the stratum `S_(0,1,1),(1,0,0)` and one of its
two parts at third order. -/
theorem eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum_one_zero_zero
    {σ : JetSpace I I' M N 4}
    (hσ : truncate (show 2 ≤ 4 by norm_num) σ ∈ morseFlagStratum 1 0 0)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) (h : σ ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1 ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 1 0 0 ∨
      ∃ r ≤ 1, S = truncate (show 3 ≤ 4 by norm_num) ⁻¹' morseRelationStratum r := by
  have hflag : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 0 1 1 := by
    have := hσ.1
    rwa [truncate_truncate] at this
  have h2 : ∀ {T : Set (JetSpace I I' M N 2)} {r s t : ℕ},
      T ⊆ truncate one_le_two ⁻¹' flagStratum r s t →
      truncate (show 2 ≤ 4 by norm_num) σ ∈ T → r = 0 ∧ s = 1 ∧ t = 1 := by
    intro T r s t hT hm
    have := hT hm
    rw [mem_preimage, truncate_truncate] at this
    exact flagStratum_unique this hflag
  have hfold : ∀ x y : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ foldFlagStratum x y :=
    fun x y hm => by simpa using (h2 (fun _ h => h.1) hm).2.1
  have hmorse : ∀ x y z : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∈ morseFlagStratum x y z →
      x = 1 ∧ y = 0 ∧ z = 0 := fun x y z hm => morseFlagStratum_unique hm hσ
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (flagStratum_unique h hflag).2.1 (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd (flagStratum_unique h hflag).1 (by norm_num)
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd (hmorse _ _ _ h).1 (by norm_num)
    · exact absurd (hmorse _ _ _ h).1 (by norm_num)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (hmorse _ _ _ h).2.2 (by norm_num)
    · exact absurd (hmorse _ _ _ h).2.1 (by norm_num)
    · exact absurd (hmorse _ _ _ h).1 (by norm_num)
  · obtain ⟨A, hA, r, -, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact absurd h.1 (hfold _ _)
    · exact absurd h.1 (hfold _ _)
    · exact absurd (hmorse _ _ _ h.1).1 (by norm_num)
  · obtain ⟨r, hr, rfl⟩ := hS
    exact Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))
  · obtain ⟨r, -, rfl⟩ := hS
    exact absurd h.1 (hfold _ _)

/-- A `3`-jet lies in one part of the stratum of the Morse relation only. -/
theorem morseRelationStratum_unique {σ : JetSpace I I' M N 3} {r r' : ℕ}
    (h : σ ∈ morseRelationStratum r) (h' : σ ∈ morseRelationStratum r') : r = r' := by
  have h1 : _ + r = 1 := h.2
  have h2 : _ + r' = 1 := h'.2
  omega

/-- **Jets of the type of the Morse relation at second order.**  A `2`-jet of type `(0, 1, 1)`
on a three-dimensional source lies in the stratum `S_(0,1,1),(1,0,0)` if its second derivative,
modulo the image of the differential, has a nonzero vector `u₀` of the plane `K₂` in its kernel
on `K₂`, and does not vanish on a vector `v` of the kernel of the differential. -/
theorem mem_morseFlagStratum_one_zero_zero (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 1 1) {u₀ v : E} (hu₀ : u₀ ≠ 0)
    (hu₀K : ∀ i : Fin 2, differential one_le_two σ u₀ i.succ = 0)
    (hu₀w : ∀ w : E, (∀ i : Fin 2, differential one_le_two σ w i.succ = 0) →
      iteratedDerivative 2 le_rfl σ ![u₀, w] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
    (hv : differential one_le_two σ v = 0)
    (hvv : iteratedDerivative 2 le_rfl σ ![v, v] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ morseFlagStratum 1 0 0 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ := finrank_ker_of_mem_flagStratum_zero_one_one hE hflag
  have hmem : ∀ u : E, u ∈ LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ) ↔
      ∀ i : Fin 2, differential one_le_two σ u i.succ = 0 := by
    intro u
    simp [funext_iff]
  have hv₁ : v ∈ kernel one_le_two σ := hv
  have hv₂ : v ∈ LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ) := (hmem v).2 fun i => by simp [hv]
  refine ⟨hflag, ?_, ?_, ?_⟩
  · set K₂ : Submodule ℝ E := LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ) with hK₂_def
    have hne : secondDerivativeOn K₂ K₂ σ ≠ 0 := secondDerivativeOn_ne_zero hv₂ hv₂ hvv
    have h1 : 1 ≤ Module.finrank ℝ (LinearMap.range (secondDerivativeOn K₂ K₂ σ)) :=
      Submodule.one_le_finrank_iff.2 fun h => hne (LinearMap.range_eq_bot.1 h)
    have h2 : 1 ≤ Module.finrank ℝ (LinearMap.ker (secondDerivativeOn K₂ K₂ σ)) := by
      refine Submodule.one_le_finrank_iff.2 fun h => hu₀ ?_
      have h3 : (⟨u₀, (hmem u₀).2 hu₀K⟩ : K₂) ∈ LinearMap.ker (secondDerivativeOn K₂ K₂ σ) := by
        rw [LinearMap.mem_ker]
        ext w
        exact (Submodule.Quotient.mk_eq_zero _).2 (hu₀w w ((hmem w).1 w.2))
      rw [h, Submodule.mem_bot] at h3
      exact congrArg Subtype.val h3
    have h3 := LinearMap.finrank_range_add_finrank_ker (secondDerivativeOn K₂ K₂ σ)
    simp only [LinearMap.corankLocus, mem_ofPred_eq]
    rw [Module.finrank_linearMap, hK₂, hL]
    rw [hK₂] at h3
    change Module.finrank ℝ (LinearMap.range (secondDerivativeOn K₂ K₂ σ)) + 1 = min 2 (2 * 1)
    omega
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero hv₂ hv₁ hvv)
    rw [Module.finrank_linearMap, hK₂, hK₁, hL]
    rfl
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero hv₁ hv₁ hvv)
    rw [Module.finrank_linearMap, hK₁, hL]
    rfl

omit [FiniteDimensional ℝ E] in
/-- The kernel of a restriction of the second derivative of a `2`-jet to a subspace, as a set of
vectors of the model. -/
theorem mem_map_ker_secondDerivativeOn {σ : JetSpace I I' M N 2}
    (A : Submodule ℝ E) (v : E) :
    v ∈ (LinearMap.ker (secondDerivativeOn A A σ)).map A.subtype ↔
      v ∈ A ∧ ∀ w ∈ A, iteratedDerivative 2 le_rfl σ ![v, w] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ)) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun w hw => ?_⟩
    have h1 := LinearMap.congr_fun (LinearMap.mem_ker.1 hy) ⟨w, hw⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 h1
  · rintro ⟨hv, h⟩
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext w
    exact (Submodule.Quotient.mk_eq_zero _).2 (h w w.2)

/-- **Jets of the Morse relation.**  A `3`-jet over `S_(0,1,1),(1,0,0)` on a three-dimensional
source lies in the stratum of the Morse relation if its intrinsic third derivative does not
vanish at a vector of the kernel of the second derivative on the plane `K₂`. -/
theorem mem_morseRelationStratum_zero (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 3}
    (h100 : truncate (show 2 ≤ 3 by norm_num) σ ∈ morseFlagStratum 1 0 0) {v : E}
    (hvK : ∀ i : Fin 2, differential (show 1 ≤ 3 by norm_num) σ v i.succ = 0)
    (hvw : ∀ w : E, (∀ i : Fin 2, differential (show 1 ≤ 3 by norm_num) σ w i.succ = 0) →
      iteratedDerivative 2 le_rfl (truncate (show 2 ≤ 3 by norm_num) σ) ![v, w] ∈
        LinearMap.range (differential one_le_two (truncate (show 2 ≤ 3 by norm_num) σ) :
          E →ₗ[ℝ] (Fin 3 → ℝ)))
    (h3 : intrinsicThirdDerivative σ v ≠ 0) : σ ∈ morseRelationStratum 0 := by
  refine ⟨h100, ?_⟩
  have hL : Module.finrank ℝ (Cokernel (show 1 ≤ 3 by norm_num) σ) = 1 := by
    refine finrank_cokernel_of_mem_thomBoardmanStratum_one hE _ ?_
    have h1 := h100.1.2
    rwa [truncate_truncate] at h1
  set K₂ : Submodule ℝ E := LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp
      (differential (show 1 ≤ 3 by norm_num) σ) : E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)
    with hK₂_def
  have hmem : ∀ u : E, u ∈ K₂ ↔
      ∀ i : Fin 2, differential (show 1 ≤ 3 by norm_num) σ u i.succ = 0 := by
    intro u
    simp [hK₂_def, funext_iff]
  have hv : v ∈ ((LinearMap.ker (secondDerivativeOn K₂ K₂
      (truncate (show 2 ≤ 3 by norm_num) σ))).map K₂.subtype : Set E) :=
    (mem_map_ker_secondDerivativeOn K₂ v).2 ⟨(hmem v).2 hvK, fun w hw => hvw w ((hmem w).1 hw)⟩
  have hle := Submodule.finrank_le (Submodule.span ℝ (intrinsicThirdDerivative σ ''
    ((LinearMap.ker (secondDerivativeOn K₂ K₂ (truncate (show 2 ≤ 3 by norm_num) σ))).map
      K₂.subtype : Set E)))
  have hge : 1 ≤ Module.finrank ℝ (Submodule.span ℝ (intrinsicThirdDerivative σ ''
      ((LinearMap.ker (secondDerivativeOn K₂ K₂ (truncate (show 2 ≤ 3 by norm_num) σ))).map
        K₂.subtype : Set E))) := by
    refine Submodule.one_le_finrank_iff.2 fun h => h3 ?_
    have h4 : intrinsicThirdDerivative σ v ∈ Submodule.span ℝ (intrinsicThirdDerivative σ ''
        ((LinearMap.ker (secondDerivativeOn K₂ K₂ (truncate (show 2 ≤ 3 by norm_num) σ))).map
          K₂.subtype : Set E)) :=
      Submodule.subset_span (mem_image_of_mem _ hv)
    rw [h] at h4
    exact (Submodule.mem_bot ℝ).1 h4
  change Module.finrank ℝ (Submodule.span ℝ (intrinsicThirdDerivative σ ''
    ((LinearMap.ker (secondDerivativeOn K₂ K₂ (truncate (show 2 ≤ 3 by norm_num) σ))).map
      K₂.subtype : Set E))) + 0 = 1
  omega

/-- **Jets over `S_(0,1,1),(1,0,0)` with vanishing third derivative.**  A `3`-jet over
`S_(0,1,1),(1,0,0)` lies in the degenerate part of the stratum of the Morse relation if its
intrinsic third derivative vanishes on the kernel of the second derivative on the plane `K₂`. -/
theorem mem_morseRelationStratum_one {σ : JetSpace I I' M N 3}
    (h100 : truncate (show 2 ≤ 3 by norm_num) σ ∈ morseFlagStratum 1 0 0)
    (h3 : ∀ v : E, (∀ i : Fin 2, differential (show 1 ≤ 3 by norm_num) σ v i.succ = 0) →
      (∀ w : E, (∀ i : Fin 2, differential (show 1 ≤ 3 by norm_num) σ w i.succ = 0) →
        iteratedDerivative 2 le_rfl (truncate (show 2 ≤ 3 by norm_num) σ) ![v, w] ∈
          LinearMap.range (differential one_le_two (truncate (show 2 ≤ 3 by norm_num) σ) :
            E →ₗ[ℝ] (Fin 3 → ℝ))) →
      intrinsicThirdDerivative σ v = 0) : σ ∈ morseRelationStratum 1 := by
  refine ⟨h100, ?_⟩
  set K₂ : Submodule ℝ E := LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp
      (differential (show 1 ≤ 3 by norm_num) σ) : E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ)
    with hK₂_def
  have hmem : ∀ u : E, u ∈ K₂ ↔
      ∀ i : Fin 2, differential (show 1 ≤ 3 by norm_num) σ u i.succ = 0 := by
    intro u
    simp [hK₂_def, funext_iff]
  have h0 : Submodule.span ℝ (intrinsicThirdDerivative σ ''
      ((LinearMap.ker (secondDerivativeOn K₂ K₂ (truncate (show 2 ≤ 3 by norm_num) σ))).map
        K₂.subtype : Set E)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_map_ker_secondDerivativeOn K₂ v).1 hv
    exact h3 v ((hmem v).1 h1) fun w hw => h2 w ((hmem w).2 hw)
  change Module.finrank ℝ (Submodule.span ℝ (intrinsicThirdDerivative σ ''
    ((LinearMap.ker (secondDerivativeOn K₂ K₂ (truncate (show 2 ≤ 3 by norm_num) σ))).map
      K₂.subtype : Set E))) + 1 = 1
  rw [h0, finrank_bot]

/-- The map `(x₀, ± x₁² ± x₀x₂ + c x₀³, x₂)`; for `c = ± 1` it is the normal form of the 2D Morse
relation. -/
def morseCubic (ε : ℤˣ × ℤˣ) (c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, ((ε.1 : ℤ) : ℝ) * x 1 ^ 2 + ((ε.2 : ℤ) : ℝ) * x 0 * x 2 + c * x 0 ^ 3, x 2]

/-- The normal form of the 2D Morse relation is the map `morseCubic` with `c = ± 1`. -/
theorem morse2DRelation_normalForm_eq (ε : ℤˣ × ℤˣ × ℤˣ) :
    GenericMap.SingularityType.morse2DRelation.normalForm ε =
      morseCubic (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ) := rfl

/-- The map `morseCubic` is quartic on the lines through the origin. -/
theorem isLineQuartic_morseCubic (ε : ℤˣ × ℤˣ) (c : ℝ) :
    IsLineQuartic (morseCubic ε c) (coordProj {0, 2})
      (fun v => ![0, ((ε.1 : ℤ) : ℝ) * v 1 ^ 2 + ((ε.2 : ℤ) : ℝ) * v 0 * v 2, 0])
      (fun v => ![0, c * v 0 ^ 3, 0]) (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp [morseCubic] <;> fun_prop
  · funext i
    simp only [morseCubic, Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
    · simp
      ring
    · simp

/-- **The Morse relation at second order.**  The `2`-jet at the origin of
`(x₀, ± x₁² ± x₀x₂ + c x₀³, x₂)` lies in the stratum `S_(0,1,1),(1,0,0)`. -/
theorem jet_morseCubic_mem_morseFlagStratum (ε : ℤˣ × ℤˣ) (c : ℝ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (morseCubic ε c) (isLineQuartic_morseCubic ε c).contDiff) 0 ∈
      morseFlagStratum 1 0 0 := by
  have hG := isLineQuartic_morseCubic ε c
  have hε : ((ε.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.1.ne_zero
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (le_refl 2)
  refine mem_morseFlagStratum_one_zero_zero (Module.finrank_fin_fun ℝ) ?_ (u₀ := Pi.single 0 1)
    (v := Pi.single 1 1) ?_ ?_ ?_ ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 1 1).2
      (by decide)
  · intro h
    simpa using congrFun h 0
  · intro i
    rw [hd]
    fin_cases i <;> simp [coordProj_apply]
  · intro w hw
    rw [hd] at hw
    have hw2 : w 2 = 0 := by simpa [coordProj_apply] using hw 1
    rw [hd, hD, mem_range_coordProj]
    intro i hi
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    simp [hw2]
  · rw [hd, coordProj_eq_zero_iff]
    intro i hi
    fin_cases i <;> simp_all
  · rw [hd, hD, mem_range_coordProj]
    intro h
    have h1 := h 1 (by decide)
    simp at h1
    have : ((ε.1 : ℤ) : ℝ) * 2 = 0 := by linarith
    simp [hε] at this

/-- **The Morse relation at third order.**  The `3`-jet at the origin of
`(x₀, ± x₁² ± x₀x₂ + c x₀³, x₂)` lies in the stratum of the Morse relation exactly when
`c ≠ 0`; for `c = 0` it lies in the degenerate part. -/
theorem jet_morseCubic_mem_morseRelationStratum (ε : ℤˣ × ℤˣ) (c : ℝ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (morseCubic ε c) (isLineQuartic_morseCubic ε c).contDiff) 0 ∈
      morseRelationStratum (if c = 0 then 1 else 0) := by
  have hG := isLineQuartic_morseCubic ε c
  have hε : ((ε.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.1.ne_zero
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 3 by norm_num)
  have hd₂ := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD₂ := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (le_refl 2)
  have h100 : truncate (show 2 ≤ 3 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
      (smoothMap (morseCubic ε c) (isLineQuartic_morseCubic ε c).contDiff) 0) ∈
      morseFlagStratum 1 0 0 := by
    rw [truncate_jet]
    exact jet_morseCubic_mem_morseFlagStratum ε c
  have key : ∀ v : Fin 3 → ℝ, v 1 = 0 → v 2 = 0 →
      (intrinsicThirdDerivative (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (morseCubic ε c) (isLineQuartic_morseCubic ε c).contDiff) 0) v = 0 ↔
        6 * (c * v 0 ^ 3) = 0) := by
    intro v hv1 hv2
    rw [IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
      (G := smoothMap _ hG.contDiff) hG (w := 0)
      (fun u hu i hi => by
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        simp [hv1, hv2, hu 2 (by decide)])
      (by
        funext i
        fin_cases i <;> simp [hv1, hv2])]
    constructor
    · intro h
      have h1 := h 1 (by decide)
      simpa [hv1, hv2] using h1
    · intro h i hi
      have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1
      simpa [hv1, hv2] using h
  by_cases hc : c = 0
  · rw [if_pos hc]
    refine mem_morseRelationStratum_one h100 fun v hvK hvw => ?_
    rw [hd] at hvK
    have hv2 : v 2 = 0 := by simpa [coordProj_apply] using hvK 1
    have hv1 : v 1 = 0 := by
      have h1 := hvw (Pi.single 1 1) (by
        intro i
        rw [hd]
        fin_cases i <;> simp [coordProj_apply])
      rw [truncate_jet, hd₂, hD₂, mem_range_coordProj] at h1
      have h2 := h1 1 (by decide)
      simp [hv2] at h2
      have h3 : ((ε.1 : ℤ) : ℝ) * (2 * v 1) = 0 := by linarith
      simpa [hε] using h3
    rw [key v hv1 hv2, hc]
    simp
  · rw [if_neg hc]
    refine mem_morseRelationStratum_zero (Module.finrank_fin_fun ℝ) h100 (v := Pi.single 0 1)
      ?_ ?_ ?_
    · intro i
      rw [hd]
      fin_cases i <;> simp [coordProj_apply]
    · intro w hw
      rw [hd] at hw
      have hw2 : w 2 = 0 := by simpa [coordProj_apply] using hw 1
      rw [truncate_jet, hd₂, hD₂, mem_range_coordProj]
      intro i hi
      have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1
      simp [hw2]
    · rw [Ne, key _ (by simp) (by simp)]
      simpa using hc

/-- **The 2D Morse relation.**  The `3`-jet at the origin of the normal form
`(x₀, ± x₁² ± x₀x₂ ± x₀³, x₂)` of the 2D Morse relation lies in the stratum of the Morse
relation. -/
theorem jet_morse2DRelation_mem_morseRelationStratum (ε : ℤˣ × ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (GenericMap.SingularityType.morse2DRelation.normalForm ε)
          (isLineQuartic_morseCubic (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ)).contDiff) 0 ∈
      morseRelationStratum 0 := by
  have h := jet_morseCubic_mem_morseRelationStratum (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ)
  rwa [if_neg (Int.cast_ne_zero.2 ε.2.2.ne_zero)] at h

/-- **The strata through a 2D Morse relation.**  The `4`-jet at the origin of the normal form
`(x₀, ± x₁² ± x₀x₂ ± x₀³, x₂)` of the 2D Morse relation lies in four strata of the refined
stratification: the corank-one stratum `S₁`, the stratum `S_(0,1,1)` of its flag type, the
stratum `S_(0,1,1),(1,0,0)` and the stratum of the Morse relation. -/
theorem jet_morse2DRelation_mem_iff (ε : ℤˣ × ℤˣ × ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (GenericMap.SingularityType.morse2DRelation.normalForm ε)
          (isLineQuartic_morseCubic (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ)).contDiff) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 1 0 0 ∨
        S = truncate (show 3 ≤ 4 by norm_num) ⁻¹' morseRelationStratum 0 := by
  have h2 := jet_morseCubic_mem_morseFlagStratum (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ)
  have h3 := jet_morse2DRelation_mem_morseRelationStratum ε
  have h1 := h2.1
  rw [truncate_jet] at h1
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.morse2DRelation.normalForm ε)
        (isLineQuartic_morseCubic (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ)).contDiff) 0) ∈
      morseFlagStratum 1 0 0 := by
    rw [truncate_jet]
    exact h2
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum_one_zero_zero h2' hS h with
      rfl | rfl | rfl | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := morseRelationStratum_unique ((jet_mem_preimage_truncate _ _ _ _).1 h) h3
      exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h3

/-! ### The strata through the jets of the three remaining types -/

/-- The strata through a `4`-jet whose `2`-jet has the type `(1, 1)` over `S_(0,0,1)`: the
corank-one stratum `S₁`, the stratum `S_(0,0,1)`, the stratum `S_(0,0,1),(1,1)` and one of its
two parts at third order. -/
theorem eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_one_one
    {σ : JetSpace I I' M N 4}
    (hσ : truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum 1 1)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) (h : σ ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1 ∨
      ∃ r ≤ 1, S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1 ∩
        truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree r := by
  have hflag : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 0 0 1 := by
    have := hσ.1
    rwa [truncate_truncate] at this
  have h2 : ∀ {T : Set (JetSpace I I' M N 2)} {r s t : ℕ},
      T ⊆ truncate one_le_two ⁻¹' flagStratum r s t →
      truncate (show 2 ≤ 4 by norm_num) σ ∈ T → r = 0 ∧ s = 0 ∧ t = 1 := by
    intro T r s t hT hm
    have := hT hm
    rw [mem_preimage, truncate_truncate] at this
    exact flagStratum_unique this hflag
  have hmorse : ∀ x y z : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ morseFlagStratum x y z :=
    fun x y z hm => by simpa using (h2 (fun _ h => h.1) hm).2.1
  have hfold : ∀ x y : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum x y →
      x = 1 ∧ y = 1 := fun x y hm => foldFlagStratum_unique hm hσ
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd (flagStratum_unique h hflag).2.1 (by norm_num)
    · exact absurd (flagStratum_unique h hflag).1 (by norm_num)
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hfold _ _ h).1 (by norm_num)
    · exact absurd (hfold _ _ h).1 (by norm_num)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
  · obtain ⟨A, hA, r, hr, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact absurd (hfold _ _ h.1).1 (by norm_num)
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))
    · exact absurd h.1 (hmorse _ _ _)
  · obtain ⟨r, -, rfl⟩ := hS
    have h1 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h1
    exact absurd h1 (hmorse _ _ _)
  · obtain ⟨r, -, rfl⟩ := hS
    exact absurd (hfold _ _ h.1).1 (by norm_num)

/-- The strata through a `4`-jet whose `2`-jet has the type `(0, 0, 1)` over `S_(0,1,1)`: the
corank-one stratum `S₁`, the stratum `S_(0,1,1)`, the stratum `S_(0,1,1),(0,0,1)` and one of its
two parts at third order. -/
theorem eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum_zero_zero_one
    {σ : JetSpace I I' M N 4}
    (hσ : truncate (show 2 ≤ 4 by norm_num) σ ∈ morseFlagStratum 0 0 1)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) (h : σ ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1 ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1 ∨
      ∃ r ≤ 1, S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1 ∩
        truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree r := by
  have hflag : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 0 1 1 := by
    have := hσ.1
    rwa [truncate_truncate] at this
  have h2 : ∀ {T : Set (JetSpace I I' M N 2)} {r s t : ℕ},
      T ⊆ truncate one_le_two ⁻¹' flagStratum r s t →
      truncate (show 2 ≤ 4 by norm_num) σ ∈ T → r = 0 ∧ s = 1 ∧ t = 1 := by
    intro T r s t hT hm
    have := hT hm
    rw [mem_preimage, truncate_truncate] at this
    exact flagStratum_unique this hflag
  have hfold : ∀ x y : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ foldFlagStratum x y :=
    fun x y hm => by simpa using (h2 (fun _ h => h.1) hm).2.1
  have hmorse : ∀ x y z : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∈ morseFlagStratum x y z →
      x = 0 ∧ y = 0 ∧ z = 1 := fun x y z hm => morseFlagStratum_unique hm hσ
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (thomBoardmanStratum_unique h hflag.2) (by norm_num)
    · exact absurd (flagStratum_unique h hflag).2.1 (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd (flagStratum_unique h hflag).1 (by norm_num)
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact absurd (h2 (fun _ h => h.1) h).1 (by norm_num)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (hmorse _ _ _ h).2.2 (by norm_num)
    · exact absurd (hmorse _ _ _ h).1 (by norm_num)
    · exact absurd (hmorse _ _ _ h).1 (by norm_num)
    · exact absurd (hmorse _ _ _ h).1 (by norm_num)
    · exact absurd (hmorse _ _ _ h).1 (by norm_num)
  · obtain ⟨A, hA, r, hr, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact absurd h.1 (hfold _ _)
    · exact absurd h.1 (hfold _ _)
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))
  · obtain ⟨r, -, rfl⟩ := hS
    have h1 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h1
    exact absurd (hmorse _ _ _ h1).1 (by norm_num)
  · obtain ⟨r, -, rfl⟩ := hS
    exact absurd h.1 (hfold _ _)

/-- The strata through a `4`-jet of flag type `(1, 1, 1)`: the corank-one stratum `S₁`, the
stratum `S_(1,1,1)` and one of its two parts `S_(1,1,1),0` and `S_(1,1,1),1` at second order. -/
theorem eq_of_mem_strataInCoordinates_of_mem_flagStratum_one_one_one
    {σ : JetSpace I I' M N 4}
    (hσ : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 1 1 1)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) (h : σ ∈ S) :
    S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 1 1 1 ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morse3DStratum ∨
      S = truncate (show 2 ≤ 4 by norm_num) ⁻¹'
        (truncate one_le_two ⁻¹' flagStratum 1 1 1 ∩ boardmanStratum 1 1) := by
  have h2 : ∀ {T : Set (JetSpace I I' M N 2)} {r s t : ℕ},
      T ⊆ truncate one_le_two ⁻¹' flagStratum r s t →
      truncate (show 2 ≤ 4 by norm_num) σ ∈ T → r = 1 ∧ s = 1 ∧ t = 1 := by
    intro T r s t hT hm
    have := hT hm
    rw [mem_preimage, truncate_truncate] at this
    exact flagStratum_unique this hσ
  have hfold : ∀ x y : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ foldFlagStratum x y :=
    fun x y hm => by simpa using (h2 (fun _ h => h.1) hm).1
  have hmorse : ∀ x y z : ℕ, truncate (show 2 ≤ 4 by norm_num) σ ∉ morseFlagStratum x y z :=
    fun x y z hm => by simpa using (h2 (fun _ h => h.1) hm).1
  rcases hS with (((hS | hS) | hS) | hS) | hS
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (thomBoardmanStratum_unique h hσ.2) (by norm_num)
    · exact Or.inl rfl
    · exact absurd (thomBoardmanStratum_unique h hσ.2) (by norm_num)
    · exact absurd (thomBoardmanStratum_unique h hσ.2) (by norm_num)
    · exact absurd (flagStratum_unique h hσ).1 (by norm_num)
    · exact absurd (flagStratum_unique h hσ).1 (by norm_num)
    · exact Or.inr (Or.inl rfl)
  · obtain ⟨T, hT, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact absurd h (hfold _ _)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
    · exact absurd h (hmorse _ _ _)
  · obtain ⟨A, hA, r, -, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact absurd h.1 (hfold _ _)
    · exact absurd h.1 (hfold _ _)
    · exact absurd h.1 (hmorse _ _ _)
  · obtain ⟨r, -, rfl⟩ := hS
    have h1 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h1
    exact absurd h1 (hmorse _ _ _)
  · obtain ⟨r, -, rfl⟩ := hS
    exact absurd h.1 (hfold _ _)

/-! ### Further criteria at second order -/

/-- **Jets of the type of the cusp inversion at second order.**  A `2`-jet of type `(0, 0, 1)`
on a three-dimensional source lies in the stratum `S_(0,0,1),(1,1)` if its second derivative
takes its values on `K₂ × K₁`, the plane `K₂` times the kernel of the differential, in the image
of the differential. -/
theorem mem_foldFlagStratum_one_one (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 0 1)
    (hK : ∀ u v, differential one_le_two σ u 2 = 0 → differential one_le_two σ v = 0 →
      iteratedDerivative 2 le_rfl σ ![u, v] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ foldFlagStratum 1 1 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ := finrank_ker_of_mem_flagStratum_zero_zero_one hE hflag
  refine ⟨hflag, ?_, ?_⟩
  · rw [secondDerivativeOn_eq_zero_of_mem_range fun u hu v hv => hK u v (by simpa using hu) hv,
      zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₂, hK₁, hL]
    rfl
  · rw [secondDerivativeOn_eq_zero_of_mem_range fun v₁ h₁ v₂ h₂ => hK v₁ v₂
        (by rw [show differential one_le_two σ v₁ = 0 from h₁]; rfl) h₂,
      zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₁, hL]
    rfl

/-- **Jets of the type of the cusp flip at second order.**  A `2`-jet of type `(0, 1, 1)` on a
three-dimensional source lies in the stratum `S_(0,1,1),(0,0,1)` if its second derivative is
non-degenerate on the plane `K₂` modulo the image of the differential and takes its values on the
kernel of the differential in that image. -/
theorem mem_morseFlagStratum_zero_zero_one (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (hflag : truncate one_le_two σ ∈ flagStratum 0 1 1)
    (hinj : ∀ u : E, (∀ i : Fin 2, differential one_le_two σ u i.succ = 0) →
      (∀ w : E, (∀ i : Fin 2, differential one_le_two σ w i.succ = 0) →
        iteratedDerivative 2 le_rfl σ ![u, w] ∈
          LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) → u = 0)
    {u v : E} (hu : ∀ i : Fin 2, differential one_le_two σ u i.succ = 0)
    (hv : differential one_le_two σ v = 0)
    (huv : iteratedDerivative 2 le_rfl σ ![u, v] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
    (hK : ∀ v₁ v₂, differential one_le_two σ v₁ = 0 → differential one_le_two σ v₂ = 0 →
      iteratedDerivative 2 le_rfl σ ![v₁, v₂] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ morseFlagStratum 0 0 1 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ := finrank_ker_of_mem_flagStratum_zero_one_one hE hflag
  have hmem : ∀ u : E, u ∈ LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
      (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
        E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ) ↔
      ∀ i : Fin 2, differential one_le_two σ u i.succ = 0 := by
    intro u
    simp [funext_iff]
  have hv₁ : v ∈ kernel one_le_two σ := hv
  refine ⟨hflag, ?_, ?_, ?_⟩
  · refine mem_corankLocus_zero_of_injective ?_ ?_
    · rw [Module.finrank_linearMap, hK₂, hL]
    · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      refine Subtype.ext (hinj u ((hmem u).1 u.2) fun w hw => ?_)
      have h1 := LinearMap.congr_fun hu ⟨w, (hmem w).2 hw⟩
      exact (Submodule.Quotient.mk_eq_zero _).1 h1
  · refine mem_corankLocus_zero_of_ne_zero ?_ (secondDerivativeOn_ne_zero ((hmem u).2 hu) hv₁ huv)
    rw [Module.finrank_linearMap, hK₂, hK₁, hL]
    rfl
  · rw [secondDerivativeOn_eq_zero_of_mem_range fun v₁ h₁ v₂ h₂ => hK v₁ v₂ h₁ h₂,
      zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₁, hL]
    rfl

/-- **Fold-type jets in the sense of Thom and Boardman.**  A `2`-jet with a differential of
corank one on a three-dimensional source lies in `S₁,₀` if its second derivative, on a vector of
the kernel of the differential, is not in the image of the differential. -/
theorem mem_boardmanStratum_one_zero (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2}
    (h1 : truncate one_le_two σ ∈ thomBoardmanStratum 1) {v : E}
    (hv : differential one_le_two σ v = 0)
    (hvv : iteratedDerivative 2 le_rfl σ ![v, v] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ boardmanStratum 1 0 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE h1
  refine ⟨h1, mem_corankLocus_zero_of_ne_zero ?_ fun h => ?_⟩
  · rw [Module.finrank_linearMap, hK₁, hL]
    rfl
  · have h0 := LinearMap.congr_fun (LinearMap.congr_fun h ⟨v, hv⟩) ⟨v, hv⟩
    exact hvv ((Submodule.Quotient.mk_eq_zero _).1 h0)

/-! ### The 3D Morse singularity -/

/-- The 3D Morse singularity `(x₀, x₁, ± x₀² ± x₁² ± x₂²)`: the coordinate of the interval is a
Morse function of the three variables. -/
def morse3D (ε : ℤˣ × ℤˣ × ℤˣ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, ((ε.1 : ℤ) : ℝ) * x 0 ^ 2 + ((ε.2.1 : ℤ) : ℝ) * x 1 ^ 2 +
    ((ε.2.2 : ℤ) : ℝ) * x 2 ^ 2]

/-- The 3D Morse singularity is quartic on the lines through the origin. -/
theorem isLineQuartic_morse3D (ε : ℤˣ × ℤˣ × ℤˣ) :
    IsLineQuartic (morse3D ε) (coordProj {0, 1})
      (fun v => ![0, 0, ((ε.1 : ℤ) : ℝ) * v 0 ^ 2 + ((ε.2.1 : ℤ) : ℝ) * v 1 ^ 2 +
        ((ε.2.2 : ℤ) : ℝ) * v 2 ^ 2]) (fun _ => 0) (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp [morse3D] <;> fun_prop
  · funext i
    simp only [morse3D, Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
    · simp
    · simp
      ring

/-- The `2`-jet at the origin of the 3D Morse singularity lies in `S₁,₀`: its second derivative
on the kernel of the differential is not in the image of the differential. -/
theorem jet_morse3D_mem_boardmanStratum (ε : ℤˣ × ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (morse3D ε) (isLineQuartic_morse3D ε).contDiff) 0 ∈ boardmanStratum 1 0 := by
  have hG := isLineQuartic_morse3D ε
  have hε : ((ε.2.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.2.2.ne_zero
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG (le_refl 2)
  refine mem_boardmanStratum_one_zero (Module.finrank_fin_fun ℝ) ?_ (v := Pi.single 2 1) ?_ ?_
  · rw [truncate_jet]
    exact (mem_thomBoardmanStratum_iff_of_differential
      (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 1).2 (by decide)
  · rw [hd, coordProj_eq_zero_iff]
    intro i hi
    fin_cases i <;> simp_all
  · rw [hd, hD, mem_range_coordProj]
    intro h
    have h0 := h 2 (by decide)
    simp at h0
    exact hε (by linarith)

/-- **The 3D Morse singularity at second order.**  The `2`-jet at the origin of the 3D Morse
singularity `(x₀, x₁, ± x₀² ± x₁² ± x₂²)` lies in the stratum `S_(1,1,1),0`: its flag type is
`(1, 1, 1)`, and it lies in `S₁,₀`. -/
theorem jet_morse3D_mem_morse3DStratum (ε : ℤˣ × ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (morse3D ε) (isLineQuartic_morse3D ε).contDiff) 0 ∈ morse3DStratum :=
  ⟨(mem_flagStratum_iff_of_differential (IsLineQuartic.differential_jet
    (G := smoothMap _ (isLineQuartic_morse3D ε).contDiff) (isLineQuartic_morse3D ε) le_rfl)
      1 1 1).2 (by decide), jet_morse3D_mem_boardmanStratum ε⟩

/-- **The strata through a 3D Morse singularity.**  The `4`-jet at the origin of the 3D Morse
singularity `(x₀, x₁, ± x₀² ± x₁² ± x₂²)` lies in three strata of the refined stratification: the
corank-one stratum `S₁`, the stratum `S_(1,1,1)` of its flag type and the stratum `S_(1,1,1),0`
of the Morse singularities in 3D. -/
theorem jet_morse3D_mem_iff (ε : ℤˣ × ℤˣ × ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (morse3D ε) (isLineQuartic_morse3D ε).contDiff) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 1 1 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morse3DStratum := by
  have h2 := jet_morse3D_mem_morse3DStratum ε
  have h1 : jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1
      (smoothMap (morse3D ε) (isLineQuartic_morse3D ε).contDiff) 0 ∈ flagStratum 1 1 1 := h2.1
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_flagStratum_one_one_one
      (σ := jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (morse3D ε) (isLineQuartic_morse3D ε).contDiff) 0)
      (by rw [truncate_jet]; exact h1) hS h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd ((jet_mem_preimage_truncate _ _ _ _).1 h).2
        (notMem_boardmanStratum_one_one_of_mem_one_zero h2.2)
  · rintro (rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2

/-! ### The cusp inversion -/

/-- The cusp inversion `(x₀³ ± x₂x₀ ± x₁²x₀, x₁, x₂)` is quartic on the lines through the origin. -/
theorem isLineQuartic_cuspInversion (ε : ℤˣ × ℤˣ) :
    IsLineQuartic (GenericMap.SingularityType.cuspInversion.normalForm ε) (coordProj {1, 2})
      (fun v => ![((ε.1 : ℤ) : ℝ) * v 2 * v 0, 0, 0])
      (fun v => ![v 0 ^ 3 + ((ε.2 : ℤ) : ℝ) * v 1 ^ 2 * v 0, 0, 0]) (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp <;> fun_prop
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
      ring
    · simp
    · simp

/-- The polar form of the quadratic part of the cusp inversion vanishes on the plane `K₂` times
the kernel of the differential. -/
theorem cuspInversion_polar (ε : ℤˣ × ℤˣ) (u v : Fin 3 → ℝ) (hu : u 2 = 0)
    (hv : ∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0) (i : Fin 3)
    (hi : i ∉ ({1, 2} : Finset (Fin 3))) :
    ((fun v : Fin 3 → ℝ => ![((ε.1 : ℤ) : ℝ) * v 2 * v 0, 0, 0]) (u + v) -
      (fun v : Fin 3 → ℝ => ![((ε.1 : ℤ) : ℝ) * v 2 * v 0, 0, 0]) u -
      (fun v : Fin 3 → ℝ => ![((ε.1 : ℤ) : ℝ) * v 2 * v 0, 0, 0]) v) i = 0 := by
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  simp [hu, hv 2 (by decide)]

/-- **The cusp inversion at second order.**  The `2`-jet at the origin of the cusp inversion
`(x₀³ ± x₂x₀ ± x₁²x₀, x₁, x₂)` lies in the stratum `S_(0,0,1),(1,1)`. -/
theorem jet_cuspInversion_mem_foldFlagStratum (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (GenericMap.SingularityType.cuspInversion.normalForm ε)
          (isLineQuartic_cuspInversion ε).contDiff) 0 ∈ foldFlagStratum 1 1 := by
  have hG := isLineQuartic_cuspInversion ε
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG (le_refl 2)
  refine mem_foldFlagStratum_one_one (Module.finrank_fin_fun ℝ) ?_ fun u v hu hv => ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 0 1).2 (by decide)
  · rw [hd] at hu hv
    rw [coordProj_eq_zero_iff] at hv
    rw [hd, hD, mem_range_coordProj]
    exact cuspInversion_polar ε u v (by simpa [coordProj_apply] using hu) hv

/-- **The cusp inversion at third order.**  The `3`-jet at the origin of the cusp inversion
lies in the stratum `S_{1,1,0}`: over `S₁,₁`, with a nonzero intrinsic third derivative. -/
theorem jet_cuspInversion_mem_boardmanStratumThree (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (GenericMap.SingularityType.cuspInversion.normalForm ε)
          (isLineQuartic_cuspInversion ε).contDiff) 0 ∈ boardmanStratumThree 0 := by
  have hG := isLineQuartic_cuspInversion ε
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 3 by norm_num)
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (show 2 ≤ 3 by norm_num)
  have hpol : ∀ v u : Fin 3 → ℝ, (∀ i ∈ ({1, 2} : Finset (Fin 3)), v i = 0) →
      (∀ i ∈ ({1, 2} : Finset (Fin 3)), u i = 0) → ∀ i, i ∉ ({1, 2} : Finset (Fin 3)) →
      ((fun v : Fin 3 → ℝ => ![((ε.1 : ℤ) : ℝ) * v 2 * v 0, 0, 0]) (v + u) -
        (fun v : Fin 3 → ℝ => ![((ε.1 : ℤ) : ℝ) * v 2 * v 0, 0, 0]) v -
        (fun v : Fin 3 → ℝ => ![((ε.1 : ℤ) : ℝ) * v 2 * v 0, 0, 0]) u) i = 0 :=
    fun v u hv hu => cuspInversion_polar ε v u (hv 2 (by decide)) hu
  refine mem_boardmanStratumThree_zero (Module.finrank_fin_fun ℝ) ?_ (v := Pi.single 0 1)
    ?_ ?_ ?_
  · rw [truncate_jet]
    exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one (G := smoothMap _ hG.contDiff) hG
      (by decide) hpol
  · rw [hd, coordProj_eq_zero_iff]
    exact single_zero_apply_eq_zero
  · intro u hu
    rw [hd, coordProj_eq_zero_iff] at hu
    rw [hd, hD, mem_range_coordProj]
    exact hpol _ u single_zero_apply_eq_zero hu
  · rw [Ne, IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
      (G := smoothMap _ hG.contDiff) hG (w := 0)
      (fun u hu => hpol _ u single_zero_apply_eq_zero hu) (by
        funext i
        fin_cases i <;> simp)]
    intro h
    have h0 := h 0 (by decide)
    simp at h0

/-- **The strata through a cusp inversion.**  The `4`-jet at the origin of the cusp inversion
`(x₀³ ± x₂x₀ ± x₁²x₀, x₁, x₂)` lies in four strata of the refined stratification: the corank-one
stratum `S₁`, the stratum `S_(0,0,1)` of its flag type, the stratum `S_(0,0,1),(1,1)` and the
stratum of the cusp inversions, its part with the Boardman symbol `(1, 1, 0)`. -/
theorem jet_cuspInversion_mem_iff (ε : ℤˣ × ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (GenericMap.SingularityType.cuspInversion.normalForm ε)
          (isLineQuartic_cuspInversion ε).contDiff) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0 := by
  have h2 := jet_cuspInversion_mem_foldFlagStratum ε
  have h3 := jet_cuspInversion_mem_boardmanStratumThree ε
  have h1 := h2.1
  rw [truncate_jet] at h1
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.cuspInversion.normalForm ε)
        (isLineQuartic_cuspInversion ε).contDiff) 0) ∈ foldFlagStratum 1 1 := by
    rw [truncate_jet]
    exact h2
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_one_one h2' hS h with
      rfl | rfl | rfl | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := boardmanStratumThree_unique ((jet_mem_preimage_truncate _ _ _ _).1 h.2) h3
      exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2
    · exact ⟨(jet_mem_preimage_truncate _ _ _ _).2 h2, (jet_mem_preimage_truncate _ _ _ _).2 h3⟩

/-! ### The cusp flip -/

/-- The cusp flip `(x₀, x₁³ ± x₁x₀ ± x₁²x₂, x₂)` is quartic on the lines through the origin. -/
theorem isLineQuartic_cuspFlip (ε : ℤˣ × ℤˣ) :
    IsLineQuartic (GenericMap.SingularityType.cuspFlip.normalForm ε) (coordProj {0, 2})
      (fun v => ![0, ((ε.1 : ℤ) : ℝ) * v 1 * v 0, 0])
      (fun v => ![0, v 1 ^ 3 + ((ε.2 : ℤ) : ℝ) * v 1 ^ 2 * v 2, 0]) (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp <;> fun_prop
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
    · simp
      ring
    · simp

/-- The second basis vector of `ℝ³` lies in the kernel of the projection onto the first and the
last coordinate. -/
theorem single_one_apply_eq_zero :
    ∀ i ∈ ({0, 2} : Finset (Fin 3)), (Pi.single 1 1 : Fin 3 → ℝ) i = 0 := by
  intro i hi
  fin_cases i <;> simp_all

/-- The polar form of the quadratic part of the cusp flip, on the kernel of the differential,
takes its values in the image of the differential. -/
theorem cuspFlip_polar (ε : ℤˣ × ℤˣ) (v u : Fin 3 → ℝ)
    (hv : ∀ i ∈ ({0, 2} : Finset (Fin 3)), v i = 0)
    (hu : ∀ i ∈ ({0, 2} : Finset (Fin 3)), u i = 0) (i : Fin 3)
    (hi : i ∉ ({0, 2} : Finset (Fin 3))) :
    ((fun v : Fin 3 → ℝ => ![0, ((ε.1 : ℤ) : ℝ) * v 1 * v 0, 0]) (v + u) -
      (fun v : Fin 3 → ℝ => ![0, ((ε.1 : ℤ) : ℝ) * v 1 * v 0, 0]) v -
      (fun v : Fin 3 → ℝ => ![0, ((ε.1 : ℤ) : ℝ) * v 1 * v 0, 0]) u) i = 0 := by
  have hi1 : i = 1 := by fin_cases i <;> simp_all
  subst hi1
  simp [hv 0 (by decide), hu 0 (by decide)]

/-- **The cusp flip at second order.**  The `2`-jet at the origin of the cusp flip
`(x₀, x₁³ ± x₁x₀ ± x₁²x₂, x₂)` lies in the stratum `S_(0,1,1),(0,0,1)`. -/
theorem jet_cuspFlip_mem_morseFlagStratum (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2
        (smoothMap (GenericMap.SingularityType.cuspFlip.normalForm ε)
          (isLineQuartic_cuspFlip ε).contDiff) 0 ∈ morseFlagStratum 0 0 1 := by
  have hG := isLineQuartic_cuspFlip ε
  have hε : ((ε.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.1.ne_zero
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG (le_refl 2)
  refine mem_morseFlagStratum_zero_zero_one (Module.finrank_fin_fun ℝ) ?_ ?_
    (u := Pi.single 0 1) (v := Pi.single 1 1) ?_ ?_ ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential
      (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 1 1).2 (by decide)
  · intro u hu hw
    rw [hd] at hu
    have hu2 : u 2 = 0 := by simpa [coordProj_apply] using hu 1
    have key : ∀ w : Fin 3 → ℝ, w 2 = 0 →
        ((ε.1 : ℤ) : ℝ) * (u 1 + w 1) * (u 0 + w 0) - ((ε.1 : ℤ) : ℝ) * u 1 * u 0 -
          ((ε.1 : ℤ) : ℝ) * w 1 * w 0 = 0 := by
      intro w hw2
      have h1 := hw w (by
        rw [hd]
        intro i
        fin_cases i <;> simp [coordProj_apply, hw2])
      rw [hd, hD, mem_range_coordProj] at h1
      have h2 := h1 1 (by decide)
      simpa using h2
    have h0 := key (Pi.single 0 1) (by simp)
    have h1 := key (Pi.single 1 1) (by simp)
    simp at h0 h1
    have h0' : ((ε.1 : ℤ) : ℝ) * u 1 = 0 := by linarith
    have h1' : ((ε.1 : ℤ) : ℝ) * u 0 = 0 := by linarith
    funext i
    fin_cases i
    · simpa [hε] using h1'
    · simpa [hε] using h0'
    · exact hu2
  · rw [hd]
    intro i
    fin_cases i <;> simp [coordProj_apply]
  · rw [hd, coordProj_eq_zero_iff]
    exact single_one_apply_eq_zero
  · rw [hd, hD, mem_range_coordProj]
    intro h
    have h0 := h 1 (by decide)
    simp [hε] at h0
  · intro v₁ v₂ h₁ h₂
    rw [hd, coordProj_eq_zero_iff] at h₁ h₂
    rw [hd, hD, mem_range_coordProj]
    exact cuspFlip_polar ε v₁ v₂ h₁ h₂

/-- **The cusp flip at third order.**  The `3`-jet at the origin of the cusp flip lies in the
stratum `S_{1,1,0}`: over `S₁,₁`, with a nonzero intrinsic third derivative. -/
theorem jet_cuspFlip_mem_boardmanStratumThree (ε : ℤˣ × ℤˣ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 3
        (smoothMap (GenericMap.SingularityType.cuspFlip.normalForm ε)
          (isLineQuartic_cuspFlip ε).contDiff) 0 ∈ boardmanStratumThree 0 := by
  have hG := isLineQuartic_cuspFlip ε
  have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
    (show 1 ≤ 3 by norm_num)
  have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
    (show 2 ≤ 3 by norm_num)
  refine mem_boardmanStratumThree_zero (Module.finrank_fin_fun ℝ) ?_ (v := Pi.single 1 1)
    ?_ ?_ ?_
  · rw [truncate_jet]
    exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one (G := smoothMap _ hG.contDiff) hG
      (by decide) (cuspFlip_polar ε)
  · rw [hd, coordProj_eq_zero_iff]
    exact single_one_apply_eq_zero
  · intro u hu
    rw [hd, coordProj_eq_zero_iff] at hu
    rw [hd, hD, mem_range_coordProj]
    exact cuspFlip_polar ε _ u single_one_apply_eq_zero hu
  · rw [Ne, IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
      (G := smoothMap _ hG.contDiff) hG (w := 0)
      (fun u hu => cuspFlip_polar ε _ u single_one_apply_eq_zero hu) (by
        funext i
        fin_cases i <;> simp)]
    intro h
    have h0 := h 1 (by decide)
    simp at h0

/-- **The strata through a cusp flip.**  The `4`-jet at the origin of the cusp flip
`(x₀, x₁³ ± x₁x₀ ± x₁²x₂, x₂)` lies in four strata of the refined stratification: the corank-one
stratum `S₁`, the stratum `S_(0,1,1)` of its flag type, the stratum `S_(0,1,1),(0,0,1)` and the
stratum of the cusp flips, its part with the Boardman symbol `(1, 1, 0)`. -/
theorem jet_cuspFlip_mem_iff (ε : ℤˣ × ℤˣ)
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4)}
    (hS : S ∈ strataInCoordinates) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
        (smoothMap (GenericMap.SingularityType.cuspFlip.normalForm ε)
          (isLineQuartic_cuspFlip ε).contDiff) 0 ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0 := by
  have h2 := jet_cuspFlip_mem_morseFlagStratum ε
  have h3 := jet_cuspFlip_mem_boardmanStratumThree ε
  have h1 := h2.1
  rw [truncate_jet] at h1
  have h2' : truncate (show 2 ≤ 4 by norm_num) (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (smoothMap (GenericMap.SingularityType.cuspFlip.normalForm ε)
        (isLineQuartic_cuspFlip ε).contDiff) 0) ∈ morseFlagStratum 0 0 1 := by
    rw [truncate_jet]
    exact h2
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_morseFlagStratum_zero_zero_one h2' hS h with
      rfl | rfl | rfl | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := boardmanStratumThree_unique ((jet_mem_preimage_truncate _ _ _ _).1 h.2) h3
      exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1.2
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h1
    · exact (jet_mem_preimage_truncate _ _ _ _).2 h2
    · exact ⟨(jet_mem_preimage_truncate _ _ _ _).2 h2, (jet_mem_preimage_truncate _ _ _ _).2 h3⟩

/-! ### The strata of fourth order do not depend on the choices -/

omit [FiniteDimensional ℝ E] in
/-- If the intrinsic fourth derivative of a `4`-jet vanishes at a vector `v` spanning the kernel
of the differential, it vanishes on the kernel. -/
theorem intrinsicFourthDerivative_smul_eq_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {σ : JetSpace I I' M N 4} {v w b : E}
    (hsymm : ∀ u u', iteratedDerivative 2 (by norm_num) σ ![u, u'] =
      iteratedDerivative 2 (by norm_num) σ ![u', u])
    (hK : ∀ u, differential (by norm_num) σ u = 0 → ∃ t : ℝ, u = t • v)
    (hw : differential (by norm_num) σ w = iteratedDerivative 2 (by norm_num) σ ![v, v])
    (hb : differential (by norm_num) σ b = -(iteratedDerivative 3 (by norm_num) σ ![v, v, v] -
      (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![v, w]))
    (h0 : intrinsicFourthDerivative σ v = 0) (t : ℝ) :
    intrinsicFourthDerivative σ (t • v) = 0 := by
  by_cases ht : t = 0
  · rw [ht, zero_smul]
    refine intrinsicFourthDerivative_zero fun u hu => ?_
    obtain ⟨s, rfl⟩ := hK u hu
    rw [map_vec_two_smul_left, map_vec_two_smul_right, ← hw]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨w, rfl⟩)
  · rw [intrinsicFourthDerivative_eq hsymm hK hw hb, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h0
    rw [intrinsicFourthDerivative_eq (v := t • v) (w := t ^ 2 • w) (b := t ^ 3 • b) hsymm
      (fun u hu => by
        obtain ⟨s, rfl⟩ := hK u hu
        exact ⟨s / t, by rw [smul_smul, div_mul_cancel₀ _ ht]⟩)
      (by rw [map_smul, hw, map_vec_two_smul_left, map_vec_two_smul_right, smul_smul, pow_two])
      (by
        rw [map_smul, hb, map_vec_two_smul_left, map_vec_two_smul_right, map_vec_three_smul]
        module),
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h4 : iteratedDerivative 4 le_rfl σ ![t • v, t • v, t • v, t • v] -
        (6 : ℝ) • iteratedDerivative 3 (by norm_num) σ ![t • v, t • v, t ^ 2 • w] +
        (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![t ^ 2 • w, t ^ 2 • w] +
        (4 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![t • v, t ^ 3 • b] =
        t ^ 4 • (iteratedDerivative 4 le_rfl σ ![v, v, v, v] -
          (6 : ℝ) • iteratedDerivative 3 (by norm_num) σ ![v, v, w] +
          (3 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![w, w] +
          (4 : ℝ) • iteratedDerivative 2 (by norm_num) σ ![v, b]) := by
      rw [map_vec_four_smul, map_vec_three_smul, map_vec_two_smul_left, map_vec_two_smul_right,
        map_vec_two_smul_left, map_vec_two_smul_right]
      module
    rw [h4]
    exact Submodule.smul_mem _ _ h0

/-- The data that enter the intrinsic fourth derivative of a `4`-jet `σ` with symmetric second
derivative, at a vector `v` spanning the kernel of its differential: a vector `w` with
`dσ w = D²σ(v, v)` and a vector `b` with `dσ b = -(D³σ(v, v, v) - 3 D²σ(v, w))`.  Neither is
unique: `w` and `b` are determined up to multiples of `v`. -/
def IsFourthOrderData (σ : JetSpace I I' M N 4) (v w b : E) : Prop :=
  (∀ u u', iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![u, u'] =
    iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![u', u]) ∧
  differential (show 1 ≤ 4 by norm_num) σ v = 0 ∧
  (∀ u, differential (show 1 ≤ 4 by norm_num) σ u = 0 → ∃ t : ℝ, u = t • v) ∧
  differential (show 1 ≤ 4 by norm_num) σ w =
    iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, v] ∧
  differential (show 1 ≤ 4 by norm_num) σ b =
    -(iteratedDerivative 3 (show 3 ≤ 4 by norm_num) σ ![v, v, v] -
      (3 : ℝ) • iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, w])

/-- The vector `D⁴σ(v, v, v, v) - 6 D³σ(v, v, w) + 3 D²σ(w, w) + 4 D²σ(v, b)`, whose class
modulo the image of the differential is the intrinsic fourth derivative of `σ` at `v`. -/
noncomputable def fourthOrderTerm (σ : JetSpace I I' M N 4) (v w b : E) : Fin 3 → ℝ :=
  iteratedDerivative 4 le_rfl σ ![v, v, v, v] -
    (6 : ℝ) • iteratedDerivative 3 (show 3 ≤ 4 by norm_num) σ ![v, v, w] +
    (3 : ℝ) • iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![w, w] +
    (4 : ℝ) • iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, b]

open Classical in
/-- **The strata of fourth order do not depend on the choices made by the intrinsic fourth
derivative.**  Let `σ` be a `4`-jet on a three-dimensional source of the type `S_(0,0,1),(0,1)`
at second order and with the Boardman symbol `(1, 1, 1)` at third order.  For every choice of
the vectors `w` and `b` that enter its intrinsic fourth derivative at a vector `v` spanning the
kernel of the differential, the strata of the refined stratification through `σ` are the four
strata up to third order and one stratum of fourth order: the one with the symbol
`(1, 1, 1, 1)` if `D⁴σ(v, v, v, v) - 6 D³σ(v, v, w) + 3 D²σ(w, w) + 4 D²σ(v, b)` lies in the
image of the differential, and the swallowtail stratum, with the symbol `(1, 1, 1, 0)`, if not. -/
theorem mem_strataInCoordinates_iff_of_isFourthOrderData (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 4}
    (h2 : truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum 0 1)
    (h3 : truncate (show 3 ≤ 4 by norm_num) σ ∈ boardmanStratumThree 1) {v w b : E}
    (hd : IsFourthOrderData σ v w b)
    {S : Set (JetSpace I I' M N 4)} (hS : S ∈ strataInCoordinates) :
    σ ∈ S ↔
      S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 ∨
        S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 1 ∨
        S = truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          boardmanStratumFour (if fourthOrderTerm σ v w b ∈ LinearMap.range
            (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ)) then 1 else 0) := by
  obtain ⟨hsymm, hv, hK, hw, hb⟩ := hd
  have hflag : truncate (show 1 ≤ 4 by norm_num) σ ∈ flagStratum 0 0 1 := by
    have := h2.1
    rwa [truncate_truncate] at this
  have hpair : ∀ u u', differential (show 1 ≤ 4 by norm_num) σ u = 0 →
      differential (show 1 ≤ 4 by norm_num) σ u' = 0 →
      iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![u, u'] ∈
        LinearMap.range (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ)) := by
    intro u u' hu hu'
    obtain ⟨s, rfl⟩ := hK u hu
    obtain ⟨s', rfl⟩ := hK u' hu'
    rw [map_vec_two_smul_left, map_vec_two_smul_right, ← hw]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨w, rfl⟩)
  have hthird : ∀ u, differential (show 1 ≤ 4 by norm_num) σ u = 0 →
      intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) u = 0 := by
    intro u hu
    have hbot : Submodule.span ℝ (intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) ''
        ((LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 3 by norm_num)
          (truncate (show 3 ≤ 4 by norm_num) σ))).map
            (kernel (show 1 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ)).subtype :
              Set E)) = ⊥ := by
      have h31 := h3.2
      exact Submodule.finrank_eq_zero.1 (by omega)
    have hmem := (mem_map_ker_intrinsicSecondDerivative (show 2 ≤ 3 by norm_num)
      (truncate (show 3 ≤ 4 by norm_num) σ) u).2 ⟨by rw [differential_truncate]; exact hu,
        fun u' hu' => by
          rw [differential_truncate] at hu' ⊢
          rw [iteratedDerivative_truncate]
          exact hpair u u' hu hu'⟩
    have h5 := Submodule.subset_span (s := intrinsicThirdDerivative
      (truncate (show 3 ≤ 4 by norm_num) σ) '' _) (R := ℝ) (mem_image_of_mem _ hmem)
    rw [hbot] at h5
    exact (Submodule.mem_bot ℝ).1 h5
  have hfour : intrinsicFourthDerivative σ v = 0 ↔ fourthOrderTerm σ v w b ∈
      LinearMap.range (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ)) := by
    rw [intrinsicFourthDerivative_eq hsymm hK hw hb, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hzero : ¬ intrinsicFourthDerivative σ v = 0 → σ ∈ boardmanStratumFour 0 := fun h4 =>
    mem_boardmanStratumFour_zero hE h3 hv (fun u hu => hpair v u hv hu) (hthird v hv) h4
  have hone : intrinsicFourthDerivative σ v = 0 → σ ∈ boardmanStratumFour 1 := fun h4 =>
    mem_boardmanStratumFour_one h3 fun u hu _ _ => by
      obtain ⟨t, rfl⟩ := hK u hu
      exact intrinsicFourthDerivative_smul_eq_zero hsymm hK hw hb h4 t
  constructor
  · intro h
    rcases eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_zero_one h2 hS h with
      rfl | rfl | rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := boardmanStratumThree_unique h.2 h3
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · by_cases h4 : intrinsicFourthDerivative σ v = 0
      · obtain rfl := boardmanStratumFour_unique h.2 (hone h4)
        rw [if_pos (hfour.1 h4)]
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · obtain rfl := boardmanStratumFour_unique h.2 (hzero h4)
        rw [if_neg fun hq => h4 (hfour.2 hq)]
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact hflag.2
    · exact hflag
    · exact h2
    · exact ⟨h2, h3⟩
    · by_cases hq : fourthOrderTerm σ v w b ∈ LinearMap.range
          (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ))
      · rw [if_pos hq]
        exact ⟨h2, hone (hfour.2 hq)⟩
      · rw [if_neg hq]
        exact ⟨h2, hzero fun h4 => hq (hfour.1 h4)⟩

omit [FiniteDimensional ℝ E] in
/-- The second derivative of a `4`-jet is symmetric, also at a boundary point. -/
theorem iteratedDerivative_two_comm (σ : JetSpace I I' M N 4) (u u' : E) :
    iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![u, u'] =
      iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![u', u] := by
  induction σ using Quotient.inductionOn with | _ p =>
  change iteratedFDerivWithin ℝ 2 _ _ _ _ = iteratedFDerivWithin ℝ 2 _ _ _ _
  refine IsSymmSndFDerivWithinAt.iteratedFDerivWithin_cons (hf := ?_) I.uniqueDiffOn
    (mem_range_self _)
  refine (contMDiffAt_iff.1 p.2.contMDiff.contMDiffAt).2.isSymmSndFDerivWithinAt ?_
    I.uniqueDiffOn (I.range_subset_closure_interior (mem_range_self _)) (mem_range_self _)
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.2 le_top

/-- **The choices in the intrinsic fourth derivative are harmless.**  Let `σ` be any `4`-jet on a
three-dimensional source over `S_{1,1,1}` and `v` any vector at which the stratum `S_{1,1,1,r}`
evaluates the intrinsic fourth derivative.  The two preimages exist, and every choice of them
gives the intrinsic fourth derivative. -/
theorem intrinsicFourthDerivative_choice_free (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 4}
    (h3 : truncate (show 3 ≤ 4 by norm_num) σ ∈ boardmanStratumThree 1) {v : E}
    (hv : v ∈ (LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ)).map
      (kernel (show 1 ≤ 4 by norm_num) σ).subtype)
    (hv3 : intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0) :
    (∃ w b, differential (show 1 ≤ 4 by norm_num) σ w =
        iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, v] ∧
      differential (show 1 ≤ 4 by norm_num) σ b =
        -(iteratedDerivative 3 (show 3 ≤ 4 by norm_num) σ ![v, v, v] -
          (3 : ℝ) • iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, w])) ∧
    ∀ w b, differential (show 1 ≤ 4 by norm_num) σ w =
        iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, v] →
      differential (show 1 ≤ 4 by norm_num) σ b =
        -(iteratedDerivative 3 (show 3 ≤ 4 by norm_num) σ ![v, v, v] -
          (3 : ℝ) • iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, w]) →
      intrinsicFourthDerivative σ v = Submodule.mkQ _ (fourthOrderTerm σ v w b) := by
  obtain ⟨hv0, hvu⟩ :=
    (mem_map_ker_intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ v).1 hv
  have h11 := h3.1
  rw [truncate_truncate] at h11
  obtain ⟨hK, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE h11.1
  have hker : Module.finrank ℝ
      (LinearMap.ker (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ))) = 1 := by
    rw [← differential_truncate one_le_two (show 2 ≤ 4 by norm_num) σ]
    exact hK
  -- over `S₁,₁` the second derivative vanishes on the kernel, modulo the image
  have hpair : ∀ u, differential (show 1 ≤ 4 by norm_num) σ u = 0 →
      iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![u, u] ∈
        LinearMap.range (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ)) := by
    intro u hu
    have h2 := h11.2
    simp only [LinearMap.corankLocus, mem_ofPred_eq, Module.finrank_linearMap, hK, hL] at h2
    have h0 : LinearMap.range (intrinsicSecondDerivative le_rfl
        (truncate (show 2 ≤ 4 by norm_num) σ)) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [LinearMap.range_eq_bot] at h0
    have hu' : u ∈ kernel one_le_two (truncate (show 2 ≤ 4 by norm_num) σ) := by
      change differential one_le_two (truncate (show 2 ≤ 4 by norm_num) σ) u = 0
      rw [differential_truncate]
      exact hu
    have h1 := (Submodule.Quotient.mk_eq_zero _).1
      (LinearMap.congr_fun (LinearMap.congr_fun h0 ⟨u, hu'⟩) ⟨u, hu'⟩)
    rw [iteratedDerivative_truncate, differential_truncate] at h1
    exact h1
  refine ⟨?_, fun w b hw hb => ?_⟩
  · obtain ⟨w, hw⟩ := hvu v hv0
    rw [intrinsicThirdDerivative_eq (w := w) (by
        intro u hu
        rw [differential_truncate] at hu ⊢
        rw [iteratedDerivative_truncate]
        exact hvu u hu) (by
        rw [differential_truncate, iteratedDerivative_truncate]
        exact hw), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, differential_truncate,
      iteratedDerivative_truncate, iteratedDerivative_truncate] at hv3
    obtain ⟨b, hb⟩ := Submodule.neg_mem _ hv3
    exact ⟨w, b, hw, hb⟩
  · by_cases hne : v = 0
    · subst hne
      rw [intrinsicFourthDerivative_zero hpair, eq_comm, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, fourthOrderTerm,
        (iteratedDerivative 4 le_rfl σ).map_coord_zero 0 rfl,
        (iteratedDerivative 3 _ σ).map_coord_zero (m := ![0, 0, w]) 0 rfl,
        (iteratedDerivative 2 _ σ).map_coord_zero (m := ![0, b]) 0 rfl, smul_zero, smul_zero,
        sub_zero, zero_add, add_zero]
      refine Submodule.smul_mem _ _ (hpair w ?_)
      rw [hw, (iteratedDerivative 2 _ σ).map_coord_zero (m := ![0, 0]) 0 rfl]
    · refine intrinsicFourthDerivative_eq (iteratedDerivative_two_comm σ) ?_ hw hb
      intro u hu
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv0⟩ :
        LinearMap.ker (differential (show 1 ≤ 4 by norm_num) σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
        (fun h => hne (congrArg Subtype.val h))).1 hker ⟨u, hu⟩
      exact ⟨t, (congrArg Subtype.val ht).symm⟩

/-! ### The strata through the nine named singularities

For each of the nine types of the source, the set of the strata of the refined stratification
through the jet of its normal form, as a list: no other stratum contains the jet, and each set of
the list is one of the strata. -/

/-- **The local diffeomorphisms.**  Exactly one stratum of the refined stratification contains the
`4`-jets of the identity of `ℝ³`: the stratum `S₀`, which therefore is one of the strata. -/
theorem setOf_mem_strataInCoordinates_jet_id (a : Fin 3 → ℝ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (ContinuousLinearMap.id ℝ _).contDiff)
        a ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 0} := by
  ext S
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun h => (jet_id_mem_iff a h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rw [h]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
  exact ⟨hS, (jet_id_mem_iff a hS).2 h⟩

/-- **The fold.**  The strata of the refined stratification that contain the `4`-jet at the origin
of the fold `(± x₀², x₁, x₂)` are exactly three: `S₁`, `S_(0,0,1)` and the fold stratum
`S_(0,0,1),(0,0)`; in particular these three are strata. -/
theorem setOf_mem_strataInCoordinates_jet_fold (ε : ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
          (contDiff_quadratic (fold_normalForm_eq ε))) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 0} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_fold_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
  exact ⟨hS, (jet_fold_mem_iff ε hS).2 h⟩

/-- **The 2D Morse singularity.**  The strata of the refined stratification that contain the
`4`-jet at the origin of `(x₀, ± x₀² ± x₁², x₂)` are exactly three: `S₁`, `S_(0,1,1)` and the
stratum `S_(0,1,1),(0,0,0)`; in particular these three are strata. -/
theorem setOf_mem_strataInCoordinates_jet_morse2D (ε : ℤˣ × ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε)
          (contDiff_quadratic (morse2D_normalForm_eq ε))) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 0} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_morse2D_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
  exact ⟨hS, (jet_morse2D_mem_iff ε hS).2 h⟩

/-- **The 3D Morse singularity.**  The strata of the refined stratification that contain the
`4`-jet at the origin of `(x₀, x₁, ± x₀² ± x₁² ± x₂²)` are exactly three: `S₁`, `S_(1,1,1)` and
the stratum `S_(1,1,1),0`; in particular these three are strata. -/
theorem setOf_mem_strataInCoordinates_jet_morse3D (ε : ℤˣ × ℤˣ × ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (morse3D ε) (isLineQuartic_morse3D ε).contDiff) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 1 1 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morse3DStratum} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_morse3D_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
  exact ⟨hS, (jet_morse3D_mem_iff ε hS).2 h⟩

/-- **The cusp.**  The strata of the refined stratification that contain the `4`-jet at the origin
of the cusp `(x₀³ ± x₀x₁, x₁, x₂)` are exactly four: `S₁`, `S_(0,0,1)`, `S_(0,0,1),(0,1)` and the
cusp stratum `S_(0,0,1),(0,1),0`; in particular these four are strata. -/
theorem setOf_mem_strataInCoordinates_jet_cusp (ε : ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
          (isLineQuartic_cusp ε).contDiff) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_cusp_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, by simp, _, by norm_num, rfl⟩))
  exact ⟨hS, (jet_cusp_mem_iff ε hS).2 h⟩

/-- **The cusp inversion.**  The strata of the refined stratification that contain the `4`-jet at
the origin of the cusp inversion `(x₀³ ± x₂x₀ ± x₁²x₀, x₁, x₂)` are exactly four: `S₁`,
`S_(0,0,1)`, `S_(0,0,1),(1,1)` and the stratum `S_(0,0,1),(1,1),0` of the cusp inversions; in
particular these four are strata. -/
theorem setOf_mem_strataInCoordinates_jet_cuspInversion (ε : ℤˣ × ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.cuspInversion.normalForm ε)
          (isLineQuartic_cuspInversion ε).contDiff) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_cuspInversion_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, by simp, _, by norm_num, rfl⟩))
  exact ⟨hS, (jet_cuspInversion_mem_iff ε hS).2 h⟩

/-- **The cusp flip.**  The strata of the refined stratification that contain the `4`-jet at the
origin of the cusp flip `(x₀, x₁³ ± x₁x₀ ± x₁²x₂, x₂)` are exactly four: `S₁`, `S_(0,1,1)`,
`S_(0,1,1),(0,0,1)` and the stratum `S_(0,1,1),(0,0,1),0` of the cusp flips; in particular these
four are strata. -/
theorem setOf_mem_strataInCoordinates_jet_cuspFlip (ε : ℤˣ × ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.cuspFlip.normalForm ε)
          (isLineQuartic_cuspFlip ε).contDiff) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_cuspFlip_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, by simp, _, by norm_num, rfl⟩))
  exact ⟨hS, (jet_cuspFlip_mem_iff ε hS).2 h⟩

/-- **The 2D Morse relation.**  The strata of the refined stratification that contain the `4`-jet
at the origin of `(x₀, ± x₁² ± x₀x₂ ± x₀³, x₂)` are exactly four: `S₁`, `S_(0,1,1)`,
`S_(0,1,1),(1,0,0)` and the stratum `S_(0,1,1),(1,0,0),0` of the Morse relation; in particular
these four are strata. -/
theorem setOf_mem_strataInCoordinates_jet_morse2DRelation (ε : ℤˣ × ℤˣ × ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (GenericMap.SingularityType.morse2DRelation.normalForm ε)
          (isLineQuartic_morseCubic (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ)).contDiff) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 1 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 1 0 0,
        truncate (show 3 ≤ 4 by norm_num) ⁻¹' morseRelationStratum 0} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_morse2DRelation_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inr ⟨_, by norm_num, rfl⟩)
  exact ⟨hS, (jet_morse2DRelation_mem_iff ε hS).2 h⟩

/-- **The swallowtail.**  The strata of the refined stratification that contain the `4`-jet at the
origin of the swallowtail are exactly five: `S₁`, `S_(0,0,1)`, `S_(0,0,1),(0,1)`, its part
`S_(0,0,1),(0,1),1` and the swallowtail stratum `S_(0,0,1),(0,1),1,0`; in particular these five
are strata. -/
theorem setOf_mem_strataInCoordinates_jet_swallowtail (ε : ℤˣ × ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) 4) |
        S ∈ strataInCoordinates ∧ jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
          (smoothMap (swallowtail ε) (isLineQuartic_swallowtail ε).contDiff) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 1,
        swallowtailStratum} := by
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => (jet_swallowtail_mem_iff ε h.1).1 h.2, fun h => ?_⟩
  have hS : S ∈ strataInCoordinates := by
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, by simp, _, by norm_num, rfl⟩))
    · exact Or.inr ⟨_, by norm_num, rfl⟩
  exact ⟨hS, (jet_swallowtail_mem_iff ε hS).2 h⟩

/-! ### The list of the strata -/

/-- Names for the 28 strata: by order, and at each order by the invariant that cuts them out. -/
inductive Node
  | corank (r : Fin 4)
  | flag (f : Fin 3)
  | fold (a : Fin 3)
  | morse (t : Fin 6)
  | morse3D (i : Fin 2)
  | three (f : Fin 3) (i : Fin 2)
  | relation (i : Fin 2)
  | four (i : Fin 2)
  deriving DecidableEq

namespace Node

/-- The names as a sum of finite types. -/
def equiv : Node ≃ Fin 4 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 6 ⊕ Fin 2 ⊕ (Fin 3 × Fin 2) ⊕ Fin 2 ⊕ Fin 2 where
  toFun
    | corank r => .inl r
    | flag f => .inr (.inl f)
    | fold a => .inr (.inr (.inl a))
    | morse t => .inr (.inr (.inr (.inl t)))
    | morse3D i => .inr (.inr (.inr (.inr (.inl i))))
    | three f i => .inr (.inr (.inr (.inr (.inr (.inl (f, i))))))
    | relation i => .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
    | four i => .inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))
  invFun
    | .inl r => corank r
    | .inr (.inl f) => flag f
    | .inr (.inr (.inl a)) => fold a
    | .inr (.inr (.inr (.inl t))) => morse t
    | .inr (.inr (.inr (.inr (.inl i)))) => morse3D i
    | .inr (.inr (.inr (.inr (.inr (.inl p))))) => three p.1 p.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => relation i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => four i
  left_inv n := by cases n <;> rfl
  right_inv n := by rcases n with r | r | r | r | r | r | r | r <;> rfl

instance : Fintype Node := Fintype.ofEquiv _ equiv.symm

/-- The flag types `(r, s, t)`. -/
def flagType : Fin 3 → ℕ × ℕ × ℕ := ![(0, 0, 1), (0, 1, 1), (1, 1, 1)]

/-- The types `(a, b)` over `S_(0,0,1)`. -/
def foldType : Fin 3 → ℕ × ℕ := ![(0, 0), (0, 1), (1, 1)]

/-- The types `(a, b, c)` over `S_(0,1,1)`. -/
def morseType : Fin 6 → ℕ × ℕ × ℕ :=
  ![(0, 0, 1), (0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 1), (2, 1, 1)]

/-- The three second-order sets that are divided by the symbols `S_{1,1,i}`. -/
def base : Fin 3 → Set (JetSpace I I' M N 2) :=
  ![foldFlagStratum 0 1, foldFlagStratum 1 1, morseFlagStratum 0 0 1]

/-- The set of `4`-jets with a given name. -/
def stratum : Node → Set (JetSpace I I' M N 4)
  | corank r => truncate (by norm_num) ⁻¹' thomBoardmanStratum (r : ℕ)
  | flag f => truncate (by norm_num) ⁻¹'
      flagStratum (flagType f).1 (flagType f).2.1 (flagType f).2.2
  | fold a => truncate (by norm_num) ⁻¹' foldFlagStratum (foldType a).1 (foldType a).2
  | morse t => truncate (by norm_num) ⁻¹'
      morseFlagStratum (morseType t).1 (morseType t).2.1 (morseType t).2.2
  | morse3D i => truncate (by norm_num) ⁻¹'
      (truncate one_le_two ⁻¹' flagStratum 1 1 1 ∩ boardmanStratum 1 (i : ℕ))
  | three f i => truncate (by norm_num) ⁻¹' base f ∩
      truncate (by norm_num) ⁻¹' boardmanStratumThree (i : ℕ)
  | relation i => truncate (by norm_num) ⁻¹' morseRelationStratum (i : ℕ)
  | four i => truncate (by norm_num) ⁻¹' foldFlagStratum 0 1 ∩ boardmanStratumFour (i : ℕ)

/-- A name together with the names of the coarser strata over it. -/
def path : Node → List Node
  | corank r => [corank r]
  | flag f => [corank 1, flag f]
  | fold a => [corank 1, flag 0, fold a]
  | morse t => [corank 1, flag 1, morse t]
  | morse3D i => [corank 1, flag 2, morse3D i]
  | three f i => ![[corank 1, flag 0, fold 1], [corank 1, flag 0, fold 2],
      [corank 1, flag 1, morse 0]] f ++ [three f i]
  | relation i => [corank 1, flag 1, morse 2, relation i]
  | four i => [corank 1, flag 0, fold 1, three 0 1, four i]

/-- Two different parts of one stratum. -/
def IsSibling : Node → Node → Bool
  | corank r, corank r' => r ≠ r'
  | flag f, flag f' => f ≠ f'
  | fold a, fold a' => a ≠ a'
  | morse t, morse t' => t ≠ t'
  | morse3D i, morse3D i' => i ≠ i'
  | three f i, three f' i' => f = f' && i ≠ i'
  | relation i, relation i' => i ≠ i'
  | four i, four i' => i ≠ i'
  | _, _ => false

/-- The strata without a finer stratum inside, other than the empty stratum
`S_(0,1,1),(1,0,1)`. -/
def leaves : List Node :=
  [corank 0, corank 2, corank 3, fold 0, morse 1, morse 4, morse 5, morse3D 0, morse3D 1,
    three 0 0, three 1 0, three 1 1, three 2 0, three 2 1, relation 0, relation 1, four 0, four 1]

theorem mem_of_mem_path {σ : JetSpace I I' M N 4} {n a : Node} (h : σ ∈ stratum n)
    (ha : a ∈ path n) : σ ∈ stratum a := by
  have e14 : ∀ {T : Set (JetSpace I I' M N 1)},
      truncate (show 2 ≤ 4 by norm_num) σ ∈ truncate one_le_two ⁻¹' T →
      σ ∈ truncate (show 1 ≤ 4 by norm_num) ⁻¹' T := fun {T} hh => by
    rwa [mem_preimage, truncate_truncate] at hh
  cases n with
  | corank r =>
    obtain rfl : a = corank r := by simpa [path] using ha
    exact h
  | flag f =>
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · fin_cases f <;> exact h.2
    · exact h
  | fold b =>
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (e14 h.1).2
    · exact e14 h.1
    · exact h
  | morse t =>
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (e14 h.1).2
    · exact e14 h.1
    · exact h
  | morse3D i =>
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (e14 h.1).2
    · exact e14 h.1
    · exact h
  | three f i =>
    obtain ⟨h2, h3⟩ := h
    fin_cases f <;> simp only [path, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at ha <;>
      rcases ha with (rfl | rfl | rfl) | rfl <;>
      first
        | exact ⟨h2, h3⟩
        | exact h2
        | exact e14 h2.1
        | exact (e14 h2.1).2
  | relation i =>
    have h2 : truncate (show 2 ≤ 3 by norm_num) (truncate (show 3 ≤ 4 by norm_num) σ) ∈
        morseFlagStratum 1 0 0 := h.1
    rw [truncate_truncate] at h2
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (e14 h2.1).2
    · exact e14 h2.1
    · exact h2
    · exact h
  | four i =>
    obtain ⟨h2, h4⟩ := h
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact (e14 h2.1).2
    · exact e14 h2.1
    · exact h2
    · exact ⟨h2, h4.1⟩
    · exact ⟨h2, h4⟩

/-- Two different parts of one stratum have no jet in common. -/
theorem notMem_of_isSibling {σ : JetSpace I I' M N 4} {a b : Node} (hab : IsSibling a b)
    (h : σ ∈ stratum a) : σ ∉ stratum b := by
  intro h'
  cases a <;> cases b <;>
    simp only [IsSibling, Bool.false_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hab
  case corank.corank r r' => exact hab (Fin.ext (thomBoardmanStratum_unique h h'))
  case flag.flag f f' =>
    obtain ⟨h1, h2, h3⟩ := flagStratum_unique h h'
    fin_cases f <;> fin_cases f' <;> simp_all [flagType]
  case fold.fold b b' =>
    obtain ⟨h1, h2⟩ := foldFlagStratum_unique h h'
    fin_cases b <;> fin_cases b' <;> simp_all [foldType]
  case morse.morse t t' =>
    obtain ⟨h1, h2, h3⟩ := morseFlagStratum_unique h h'
    fin_cases t <;> fin_cases t' <;> simp_all [morseType]
  case morse3D.morse3D i i' =>
    fin_cases i <;> fin_cases i' <;> first
      | exact hab rfl
      | exact notMem_boardmanStratum_one_one_of_mem_one_zero h.2 h'.2
      | exact notMem_boardmanStratum_one_one_of_mem_one_zero h'.2 h.2
  case three.three f i f' i' =>
    exact hab.2 (Fin.ext (boardmanStratumThree_unique h.2 h'.2))
  case relation.relation i i' => exact hab (Fin.ext (morseRelationStratum_unique h h'))
  case four.four i i' => exact hab (Fin.ext (boardmanStratumFour_unique h.2 h'.2))

theorem mem_path_or_sibling : ∀ l ∈ leaves, ∀ n : Node,
    n ∈ path l ∨ ∃ a ∈ path l, ∃ b ∈ path n, IsSibling a b = true := by
  decide +kernel

theorem exists_leaf_separating : ∀ m n : Node, m ≠ n →
    ∃ l ∈ leaves, (m ∈ path l ∧ n ∉ path l) ∨ (n ∈ path l ∧ m ∉ path l) := by
  decide +kernel

/-- The sets with the 28 names are pairwise different, if the finest ones are nonempty. -/
theorem stratum_injective
    (hne : ∀ l ∈ leaves, (stratum l : Set (JetSpace I I' M N 4)).Nonempty) :
    Function.Injective (stratum : Node → Set (JetSpace I I' M N 4)) := by
  intro m n hmn
  by_contra hne'
  obtain ⟨l, hl, h⟩ := exists_leaf_separating m n hne'
  obtain ⟨σ, hσ⟩ := hne l hl
  have hnot : ∀ x, x ∉ path l → σ ∉ stratum x := by
    intro x hx hx'
    obtain ⟨a, ha, b, hb, hab⟩ := (mem_path_or_sibling l hl x).resolve_left hx
    exact notMem_of_isSibling hab (mem_of_mem_path hσ ha) (mem_of_mem_path hx' hb)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hnot n h2 (hmn ▸ mem_of_mem_path hσ h1)
  · exact hnot m h2 (hmn ▸ mem_of_mem_path hσ h1)

/-- The strata are the sets with the 28 names. -/
theorem range_stratum :
    range (stratum : Node → Set (JetSpace I I' M N 4)) = strataInCoordinates := by
  ext S
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | corank r =>
      refine Or.inl (Or.inl (Or.inl (Or.inl ⟨thomBoardmanStratum (r : ℕ), ?_, rfl⟩)))
      fin_cases r <;> simp
    | flag f =>
      refine Or.inl (Or.inl (Or.inl (Or.inl ⟨_, ?_, rfl⟩)))
      fin_cases f <;> simp [flagType]
    | fold b =>
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ?_, rfl⟩)))
      fin_cases b <;> simp [foldType]
    | morse t =>
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ?_, rfl⟩)))
      fin_cases t <;> simp [morseType]
    | morse3D i =>
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ?_, rfl⟩)))
      fin_cases i <;> simp [morse3DStratum]
    | three f i =>
      refine Or.inl (Or.inl (Or.inr ⟨base f, ?_, i, Nat.lt_succ_iff.1 i.2, rfl⟩))
      fin_cases f <;> simp [base]
    | relation i => exact Or.inl (Or.inr ⟨i, Nat.lt_succ_iff.1 i.2, rfl⟩)
    | four i => exact Or.inr ⟨i, Nat.lt_succ_iff.1 i.2, rfl⟩
  · rintro ((((⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩) | ⟨A, hA, r, hr, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩)
    · simp only [mem_insert_iff, mem_singleton_iff] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨corank 0, rfl⟩, ⟨corank 1, rfl⟩, ⟨corank 2, rfl⟩, ⟨corank 3, rfl⟩, ⟨flag 0, rfl⟩,
        ⟨flag 1, rfl⟩, ⟨flag 2, rfl⟩]
    · simp only [mem_insert_iff, mem_singleton_iff] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨fold 0, rfl⟩, ⟨fold 1, rfl⟩, ⟨fold 2, rfl⟩, ⟨morse3D 0, rfl⟩, ⟨morse3D 1, rfl⟩,
        ⟨morse 0, rfl⟩, ⟨morse 1, rfl⟩, ⟨morse 2, rfl⟩, ⟨morse 3, rfl⟩, ⟨morse 4, rfl⟩,
        ⟨morse 5, rfl⟩]
    · simp only [mem_insert_iff, mem_singleton_iff] at hA
      rcases hA with rfl | rfl | rfl
      exacts [⟨three 0 ⟨r, by omega⟩, rfl⟩, ⟨three 1 ⟨r, by omega⟩, rfl⟩,
        ⟨three 2 ⟨r, by omega⟩, rfl⟩]
    · exact ⟨relation ⟨r, by omega⟩, rfl⟩
    · exact ⟨four ⟨r, by omega⟩, rfl⟩

theorem card_node : Nat.card Node = 28 := by
  rw [Nat.card_congr equiv]
  simp

end Node

/-- The `4`-jets at the origin of maps of `ℝ³` fixing the coordinate of the interval there lie in
the stratum with a given name. -/
def HasModel (n : Node) : Prop :=
  ∃ F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯, F 0 2 = 0 ∧
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 F 0 ∈ Node.stratum n

/-- A coordinate projection is quartic on the lines through the origin. -/
theorem isLineQuartic_coordProj (s : Finset (Fin 3)) :
    IsLineQuartic (coordProj s) (coordProj s) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨(coordProj s).contDiff, fun v t => by simp⟩

/-- The map `(x₀, x₁x₀, x₂)`, a cusp flip without its cubic term. -/
def flatFlip (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, x 1 * x 0, x 2]

theorem isLineQuartic_flatFlip :
    IsLineQuartic flatFlip (coordProj {0, 2}) (fun v => ![0, v 1 * v 0, 0]) (fun _ => 0)
      (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp [flatFlip] <;> fun_prop
  · funext i
    simp only [flatFlip, Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
    · simp
      ring
    · simp

theorem flatFlip_polar (v u : Fin 3 → ℝ) (hv : ∀ i ∈ ({0, 2} : Finset (Fin 3)), v i = 0)
    (hu : ∀ i ∈ ({0, 2} : Finset (Fin 3)), u i = 0) (i : Fin 3)
    (_hi : i ∉ ({0, 2} : Finset (Fin 3))) :
    ((fun v : Fin 3 → ℝ => ![0, v 1 * v 0, 0]) (v + u) - ![0, v 1 * v 0, 0] -
      ![0, u 1 * u 0, 0]) i = 0 := by
  have h1 := hv 0 (by decide)
  have h2 := hu 0 (by decide)
  fin_cases i <;> simp [h1, h2]

/-- The map `(x₀, x₀², x₂)`. -/
def flatSquare (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, x 0 ^ 2, x 2]

theorem isLineQuartic_flatSquare :
    IsLineQuartic flatSquare (coordProj {0, 2}) (fun v => ![0, v 0 ^ 2, 0]) (fun _ => 0)
      (fun _ => 0) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun v t => ?_⟩
  · fin_cases i <;> simp [flatSquare] <;> fun_prop
  · funext i
    simp only [flatSquare, Pi.add_apply, Pi.smul_apply, coordProj_apply, smul_eq_mul]
    fin_cases i
    · simp
    · simp
      ring
    · simp

/-- A `2`-jet of type `(0, 1, 1)` on a three-dimensional source lies in `S_(0,1,1),(1,1,1)` if
its second derivative on the plane `K₂` is nonzero modulo the image of the differential and
vanishes there on `K₂ × K₁`. -/
theorem mem_morseFlagStratum_one_one_one (hE : Module.finrank ℝ E = 3)
    {σ : JetSpace I I' M N 2} (hflag : truncate one_le_two σ ∈ flagStratum 0 1 1) {u : E}
    (hu : ∀ i : Fin 2, differential one_le_two σ u i.succ = 0)
    (huu : iteratedDerivative 2 le_rfl σ ![u, u] ∉
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
    (hK : ∀ w v, (∀ i : Fin 2, differential one_le_two σ w i.succ = 0) →
      differential one_le_two σ v = 0 → iteratedDerivative 2 le_rfl σ ![w, v] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ)))
    (hK' : ∀ v w, differential one_le_two σ v = 0 →
      (∀ i : Fin 2, differential one_le_two σ w i.succ = 0) →
        iteratedDerivative 2 le_rfl σ ![v, w] ∈
        LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] (Fin 3 → ℝ))) :
    σ ∈ morseFlagStratum 1 1 1 := by
  obtain ⟨hK₁, hL⟩ := finrank_of_mem_thomBoardmanStratum_one hE hflag.2
  have hK₂ := finrank_ker_of_mem_flagStratum_zero_one_one hE hflag
  set K₂ : Submodule ℝ E := LinearMap.ker (((ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential one_le_two σ) :
      E →L[ℝ] Fin 2 → ℝ) : E →ₗ[ℝ] Fin 2 → ℝ) with hK₂_def
  have hmem : ∀ u : E, u ∈ K₂ ↔ ∀ i : Fin 2, differential one_le_two σ u i.succ = 0 := by
    intro u
    simp [hK₂_def, funext_iff]
  have hsub : ∀ v ∈ kernel one_le_two σ, v ∈ K₂ := fun v hv =>
    (hmem v).2 fun i => by rw [show differential one_le_two σ v = 0 from hv]; rfl
  refine ⟨hflag, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ Module.finrank ℝ (LinearMap.range (secondDerivativeOn K₂ K₂ σ)) :=
      Submodule.one_le_finrank_iff.2 fun h =>
        secondDerivativeOn_ne_zero ((hmem u).2 hu) ((hmem u).2 hu) huu (LinearMap.range_eq_bot.1 h)
    have h2 : 1 ≤ Module.finrank ℝ (LinearMap.ker (secondDerivativeOn K₂ K₂ σ)) := by
      obtain ⟨v, hv, hv0⟩ : ∃ v ∈ kernel one_le_two σ, v ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot fun h => by rw [h, finrank_bot] at hK₁; omega
      refine Submodule.one_le_finrank_iff.2 fun h => hv0 ?_
      have h3 : (⟨v, hsub v hv⟩ : K₂) ∈ LinearMap.ker (secondDerivativeOn K₂ K₂ σ) := by
        rw [LinearMap.mem_ker]
        ext w
        exact (Submodule.Quotient.mk_eq_zero _).2 (hK' v w hv ((hmem w).1 w.2))
      rw [h, Submodule.mem_bot] at h3
      exact congrArg Subtype.val h3
    have h3 := LinearMap.finrank_range_add_finrank_ker (secondDerivativeOn K₂ K₂ σ)
    simp only [LinearMap.corankLocus, mem_ofPred_eq]
    rw [Module.finrank_linearMap, hK₂, hL]
    rw [hK₂] at h3
    change Module.finrank ℝ (LinearMap.range (secondDerivativeOn K₂ K₂ σ)) + 1 = min 2 (2 * 1)
    omega
  · rw [secondDerivativeOn_eq_zero_of_mem_range fun w hw v hv => hK w v ((hmem w).1 hw) hv,
      zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₂, hK₁, hL]
    rfl
  · rw [secondDerivativeOn_eq_zero_of_mem_range fun w hw v hv =>
        hK w v ((hmem w).1 (hsub w hw)) hv,
      zero_mem_corankLocus_iff, Module.finrank_linearMap, hK₁, hL]
    rfl

/-- Jets with the same derivatives lie in the sets with the same names. -/
theorem mem_stratum_iff_of_haveSameDerivatives {H'' : Type*} [TopologicalSpace H'']
    {J : ModelWithCorners ℝ (Fin 3 → ℝ) H''} {N' : Type*} [TopologicalSpace N']
    [ChartedSpace H'' N'] {σ : JetSpace I I' M N 4} {τ : JetSpace I J M N' 4}
    (h : HaveSameDerivatives σ τ) (n : Node) :
    σ ∈ (Node.stratum n : Set (JetSpace I I' M N 4)) ↔
      τ ∈ (Node.stratum n : Set (JetSpace I J M N' 4)) := by
  cases n with
  | corank r => exact (h.truncate _).mem_thomBoardmanStratum_iff _
  | flag f => exact (h.truncate _).mem_flagStratum_iff _ _ _
  | fold a => exact (h.truncate _).mem_foldFlagStratum_iff _ _
  | morse t => exact (h.truncate _).mem_morseFlagStratum_iff _ _ _
  | morse3D i =>
    exact and_congr (((h.truncate _).truncate _).mem_flagStratum_iff _ _ _)
      ((h.truncate _).mem_boardmanStratum_iff _ _)
  | three f i =>
    refine and_congr ?_ ((h.truncate _).mem_boardmanStratumThree_iff _)
    fin_cases f
    · exact (h.truncate _).mem_foldFlagStratum_iff 0 1
    · exact (h.truncate _).mem_foldFlagStratum_iff 1 1
    · exact (h.truncate _).mem_morseFlagStratum_iff 0 0 1
  | relation i => exact (h.truncate _).mem_morseRelationStratum_iff _
  | four i =>
    exact and_congr ((h.truncate _).mem_foldFlagStratum_iff _ _) (h.mem_boardmanStratumFour_iff _)

/-- Every stratum without a finer one inside, apart from `S_(0,1,1),(1,0,1)`, has a jet. -/
theorem hasModel_of_mem_leaves : ∀ l ∈ Node.leaves, HasModel l := by
  intro l hl
  have hP := isLineQuartic_coordProj
  simp only [Node.leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨smoothMap (coordProj Finset.univ) (coordProj _).contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 ((mem_thomBoardmanStratum_iff_of_differential
        (differential_jet_linear _ _ le_rfl) 0).2 (by simp))⟩
  · exact ⟨smoothMap (coordProj {2}) (coordProj _).contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 ((mem_thomBoardmanStratum_iff_of_differential
        (differential_jet_linear _ _ le_rfl) 2).2 (by simp))⟩
  · exact ⟨smoothMap (coordProj ∅) (coordProj _).contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 ((mem_thomBoardmanStratum_iff_of_differential
        (differential_jet_linear _ _ le_rfl) 3).2 (by simp))⟩
  · exact ⟨smoothMap _ (contDiff_quadratic (fold_normalForm_eq 1)), by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_fold_mem_foldFlagStratum 1)⟩
  · exact ⟨smoothMap _ (contDiff_quadratic (morse2D_normalForm_eq (1, 1))), by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_morse2D_mem_morseFlagStratum (1, 1))⟩
  · have hG := isLineQuartic_flatSquare
    refine ⟨smoothMap _ hG.contDiff, by simp [smoothMap, flatSquare],
      (jet_mem_preimage_truncate _ _ _ _).2 ?_⟩
    have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
    have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
      (le_refl 2)
    refine mem_morseFlagStratum_one_one_one (Module.finrank_fin_fun ℝ) ?_
      (u := Pi.single 0 1) ?_ ?_ ?_ ?_
    · rw [truncate_jet]
      exact (mem_flagStratum_iff_of_differential
        (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 1 1).2
        (by decide)
    · rw [hd]
      intro i
      fin_cases i <;> simp [coordProj_apply]
    · rw [hd, hD, mem_range_coordProj]
      intro h
      have h0 := h 1 (by decide)
      norm_num at h0
    · intro w v _ hv
      rw [hd, coordProj_eq_zero_iff] at hv
      rw [hd, hD, mem_range_coordProj]
      intro i _
      fin_cases i <;> simp [hv 0 (by decide)]
    · intro v w hv _
      rw [hd, coordProj_eq_zero_iff] at hv
      rw [hd, hD, mem_range_coordProj]
      intro i _
      fin_cases i <;> simp [hv 0 (by decide)]
  · exact ⟨smoothMap dropMiddle dropMiddle.contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_two_coordProj_mem_morseFlagStratum 0)⟩
  · exact ⟨smoothMap _ (isLineQuartic_morse3D (1, 1, 1)).contDiff, by simp [smoothMap, morse3D],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_morse3D_mem_morse3DStratum (1, 1, 1))⟩
  · refine ⟨smoothMap _ (hP {0, 1}).contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 ⟨?_, ?_⟩⟩
    · rw [mem_preimage, truncate_jet]
      exact (mem_flagStratum_iff_of_differential (differential_jet_linear _ _ le_rfl) 1 1 1).2
        (by decide)
    · exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one
        (G := smoothMap _ (hP {0, 1}).contDiff) (hP _) (by decide) fun _ _ _ _ _ _ => by simp
  · exact ⟨smoothMap _ (isLineQuartic_cusp 1).contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_cusp_mem_foldFlagStratum 1),
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_cusp_mem_boardmanStratumThree 1)⟩
  · exact ⟨smoothMap _ (isLineQuartic_cuspInversion (1, 1)).contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_cuspInversion_mem_foldFlagStratum (1, 1)),
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_cuspInversion_mem_boardmanStratumThree (1, 1))⟩
  · have hG := hP {1, 2}
    refine ⟨smoothMap _ hG.contDiff, by simp [smoothMap], (jet_mem_preimage_truncate _ _ _ _).2 ?_,
      (jet_mem_preimage_truncate _ _ _ _).2 ?_⟩
    · refine mem_foldFlagStratum_one_one (Module.finrank_fin_fun ℝ) ?_ fun u v _ _ => ?_
      · rw [truncate_jet]
        exact (mem_flagStratum_iff_of_differential (differential_jet_linear _ _ le_rfl) 0 0 1).2
          (by decide)
      · rw [iteratedDerivative_two_jet_linear]
        exact Submodule.zero_mem _
    · refine mem_boardmanStratumThree_one ?_ fun v _ _ => ?_
      · rw [truncate_jet]
        exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one
          (G := smoothMap _ hG.contDiff) hG (by decide) fun _ _ _ _ _ _ => by simp
      · rw [IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
          (G := smoothMap _ hG.contDiff) hG (w := 0) (fun _ _ _ _ => by simp) (by simp)]
        simp
  · exact ⟨smoothMap _ (isLineQuartic_cuspFlip (1, 1)).contDiff, by simp [smoothMap],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_cuspFlip_mem_morseFlagStratum (1, 1)),
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_cuspFlip_mem_boardmanStratumThree (1, 1))⟩
  · have hG := isLineQuartic_flatFlip
    refine ⟨smoothMap _ hG.contDiff, by simp [smoothMap, flatFlip],
      (jet_mem_preimage_truncate _ _ _ _).2 ?_, (jet_mem_preimage_truncate _ _ _ _).2 ?_⟩
    · have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG one_le_two
      have hD := IsLineQuartic.iteratedDerivative_two_jet (G := smoothMap _ hG.contDiff) hG
        (le_refl 2)
      refine mem_morseFlagStratum_zero_zero_one (Module.finrank_fin_fun ℝ) ?_ ?_
        (u := Pi.single 0 1) (v := Pi.single 1 1) ?_ ?_ ?_ ?_
      · rw [truncate_jet]
        exact (mem_flagStratum_iff_of_differential
          (IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG le_rfl) 0 1 1).2
          (by decide)
      · intro u hu hw
        rw [hd] at hu
        have hu2 : u 2 = 0 := by simpa [coordProj_apply] using hu 1
        have key : ∀ w : Fin 3 → ℝ, w 2 = 0 →
            (u 1 + w 1) * (u 0 + w 0) - u 1 * u 0 - w 1 * w 0 = 0 := by
          intro w hw2
          have h1 := hw w (by
            rw [hd]
            intro i
            fin_cases i <;> simp [coordProj_apply, hw2])
          rw [hd, hD, mem_range_coordProj] at h1
          simpa using h1 1 (by decide)
        have h0 := key (Pi.single 0 1) (by simp)
        have h1 := key (Pi.single 1 1) (by simp)
        simp at h0 h1
        funext i
        fin_cases i
        · show u 0 = 0
          linarith
        · show u 1 = 0
          linarith
        · exact hu2
      · rw [hd]
        intro i
        fin_cases i <;> simp [coordProj_apply]
      · rw [hd, coordProj_eq_zero_iff]
        exact single_one_apply_eq_zero
      · rw [hd, hD, mem_range_coordProj]
        intro h
        have h0 := h 1 (by decide)
        simp at h0
      · intro v₁ v₂ h₁ h₂
        rw [hd, coordProj_eq_zero_iff] at h₁ h₂
        rw [hd, hD, mem_range_coordProj]
        exact flatFlip_polar v₁ v₂ h₁ h₂
    · have hd := IsLineQuartic.differential_jet (G := smoothMap _ hG.contDiff) hG
        (show 1 ≤ 3 by norm_num)
      refine mem_boardmanStratumThree_one ?_ fun v hv _ => ?_
      · rw [truncate_jet]
        exact IsLineQuartic.jet_two_mem_boardmanStratum_one_one
          (G := smoothMap _ hG.contDiff) hG (by decide) flatFlip_polar
      · rw [hd, coordProj_eq_zero_iff] at hv
        rw [IsLineQuartic.intrinsicThirdDerivative_jet_eq_zero_iff
          (G := smoothMap _ hG.contDiff) hG (w := 0) (fun u hu => flatFlip_polar v u hv hu) (by
            funext i
            fin_cases i <;> simp [hv 0 (by decide)])]
        intro i _
        fin_cases i <;> simp
  · refine ⟨smoothMap _ (isLineQuartic_morseCubic (1, 1) 1).contDiff,
      by simp [smoothMap, morseCubic], (jet_mem_preimage_truncate _ _ _ _).2 ?_⟩
    have h := jet_morseCubic_mem_morseRelationStratum (1, 1) 1
    rwa [if_neg one_ne_zero] at h
  · refine ⟨smoothMap _ (isLineQuartic_morseCubic (1, 1) 0).contDiff,
      by simp [smoothMap, morseCubic], (jet_mem_preimage_truncate _ _ _ _).2 ?_⟩
    have h := jet_morseCubic_mem_morseRelationStratum (1, 1) 0
    rwa [if_pos rfl] at h
  · exact ⟨smoothMap _ (isLineQuartic_swallowtail (1, 1)).contDiff,
      by simp [smoothMap, swallowtail],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_swallowtail_mem_foldFlagStratum (1, 1)),
      jet_swallowtail_mem_boardmanStratumFour (1, 1)⟩
  · refine ⟨smoothMap _ (isLineQuartic_shearedQuartic 1).contDiff,
      by simp [smoothMap, shearedQuartic],
      (jet_mem_preimage_truncate _ _ _ _).2 (jet_shearedQuartic_mem_foldFlagStratum 1), ?_⟩
    have h := jet_shearedQuartic_mem_boardmanStratumFour 1
    rwa [if_pos rfl] at h

end StrataSanity

/-! ### The stratification of the jets of maps into `ℝ² × [0, 1]` -/

namespace SpaceTimeSanity

open Set Filter JetSpace StrataSanity
open scoped Manifold ContDiff Topology

noncomputable section

/-- A bump function which is `1` near `0` and vanishes off `[-1/4, 1/4]`. -/
def timeBump : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- A smooth map of the line into `[0, 1]` which is `s ↦ 1/2 + s` near `0`. -/
def halfShift (s : ℝ) : ℝ := 1 / 2 + s * timeBump s

theorem halfShift_mem (s : ℝ) : halfShift s ∈ Icc (0 : ℝ) 1 := by
  have h0 := timeBump.nonneg' s
  have h1 := timeBump.le_one (x := s)
  rcases le_or_gt (1 / 4 : ℝ) |s| with h | h
  · have : timeBump s = 0 := timeBump.zero_of_le_dist (by simpa [timeBump] using h)
    simp [halfShift, this]; norm_num
  · obtain ⟨ha, hb⟩ := abs_lt.1 h
    constructor <;> unfold halfShift <;> nlinarith

theorem contDiff_halfShift : ContDiff ℝ ∞ halfShift :=
  contDiff_const.add (contDiff_id.mul timeBump.contDiff)

theorem halfShift_eventuallyEq : halfShift =ᶠ[𝓝 0] fun s => 1 / 2 + s := by
  filter_upwards [timeBump.eventuallyEq_one] with s hs
  simp [halfShift, hs]

/-- A map of `ℝ³` into `ℝ² × [0, 1]` with the same germ at the origin, up to the shift of the
time by `1/2`, as a given map into `ℝ³` whose last coordinate vanishes there. -/
def toSpaceTime (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; spaceTimeModel, (Fin 2 → ℝ) × unitInterval⟯ :=
  ⟨fun x => (![F x 0, F x 1], ⟨halfShift (F x 2), halfShift_mem _⟩), by
    have hF : ∀ i, ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ fun x => F x i := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contMDiff.comp F.contMDiff
    refine (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right _).2
      (ContMDiff.prodMk ?_ ?_)
    · refine contMDiff_pi_space.2 fun i => ?_
      fin_cases i
      · exact hF 0
      · exact hF 1
    · exact contMDiff_iff_comp_subtypeVal_Icc.2
        ⟨(contDiff_halfShift.continuous.comp (hF 2).continuous).subtype_mk _,
          contDiff_halfShift.contMDiff.comp (hF 2)⟩⟩

theorem haveSameDerivatives_toSpaceTime
    (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (h0 : F 0 2 = 0) :
    HaveSameDerivatives (jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4 (toSpaceTime F) 0)
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 F 0) := by
  set c : Fin 3 → ℝ := ![0, 0, 1 / 2]
  have hz : ((toSpaceTime F 0).2 : ℝ) < 1 := by
    show halfShift (F 0 2) < 1
    rw [h0, halfShift]; norm_num
  have hw : writtenInExtChartAt 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 0 (toSpaceTime F) =ᶠ[𝓝 0]
      fun x => c + F x := by
    have hev : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), halfShift (F x 2) = 1 / 2 + F x 2 := by
      have hc : Tendsto (fun x => F x 2) (𝓝 0) (𝓝 0) := by
        have := ((continuous_apply (2 : Fin 3)).comp F.contMDiff.continuous).tendsto 0
        simpa [Function.comp_def, h0] using this
      exact hc.eventually halfShift_eventuallyEq
    filter_upwards [hev] with x hx
    change extChartAt
      ((𝓘(ℝ, Fin 2 → ℝ).prod (𝓡∂ 1)).transContinuousLinearEquiv spaceTimeCoordinates)
      (toSpaceTime F 0) (toSpaceTime F x) = _
    rw [ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv]
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      prodChartedSpace_chartAt, chartAt_self_eq, Icc_chartedSpaceChartAt_of_le_top hz]
    funext i
    fin_cases i
    · change F x 0 = c 0 + F x 0
      simp [c]
    · change F x 1 = c 1 + F x 1
      simp [c]
    · change halfShift (F x 2) - 0 = c 2 + F x 2
      rw [hx]; simp [c]
  have hd : ∀ n, iteratedFDeriv ℝ n (fun x => c + F x) 0 =
      if n = 0 then iteratedFDeriv ℝ n (fun x => c + F x) 0 else iteratedFDeriv ℝ n F 0 := by
    intro n
    split_ifs with hn
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, fderiv_const_add]
  refine ⟨fun hk => ?_, fun n hn h1 => ?_⟩
  · rw [differential_jet_vec]
    change mfderiv 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (toSpaceTime F) 0 = _
    rw [((toSpaceTime F).contMDiff.mdifferentiableAt
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).mfderiv]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_self_eq, id_eq]
    rw [hw.fderiv_eq, fderiv_const_add]
  · rw [iteratedDerivative_jet_vec]
    change iteratedFDerivWithin ℝ n (writtenInExtChartAt 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 0
      (toSpaceTime F)) (range 𝓘(ℝ, Fin 3 → ℝ)) (extChartAt 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ) 0) = _
    simp only [modelWithCornersSelf_coe, range_id, iteratedFDerivWithin_univ, extChartAt_self_eq,
      id_eq]
    rw [(hw.iteratedFDeriv ℝ n).eq_of_nhds, hd, if_neg (by omega)]

/-- The jets in the source and the target of a map of `ℝ³` agree after truncation. -/
theorem haveSameDerivatives_jet {k : ℕ} (hk : k ≤ 4)
    (F : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (h0 : F 0 2 = 0) :
    HaveSameDerivatives (truncate hk (jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4 (toSpaceTime F) 0))
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k F 0) :=
  (haveSameDerivatives_toSpaceTime F h0).truncate hk

/-- **The strata cover.**  Every `4`-jet of a map into `ℝ² × [0, 1]` lies in a stratum. -/
theorem sUnion_strata3D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (hE : Module.finrank ℝ E = 3) :
    ⋃₀ (strata3D hE : Set (Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 4))) =
      univ :=
  sUnion_strataInCoordinates

/-- **The source of the definition.**  The model of `Σ × [0, 1]`, for a surface `Σ` with or
without boundary, has dimension three. -/
theorem finrank_surfaceTimeModel :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- **The strata for a surface times the interval.**  The `28` strata are defined on the jets of
the maps `Σ × [0, 1] → ℝ² × [0, 1]` and cover them. -/
theorem sUnion_strata3D_surfaceTime {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] :
    ⋃₀ (strata3D finrank_surfaceTimeModel : Set (Set (JetSpace (I.prod (𝓡∂ 1)) spaceTimeModel
      (S × unitInterval) ((Fin 2 → ℝ) × unitInterval) 4))) = univ :=
  sUnion_strata3D _

/-- **The members.**  A stratum of the refined stratification is one of the four corank strata
or lies in the stratum of corank one. -/
theorem eq_or_subset_of_mem_strata3D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {hE : Module.finrank ℝ E = 3}
    {S : Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 4)} (hS : S ∈ strata3D hE) :
    (∃ r ≤ 3, S = truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum r) ∨
      S ⊆ truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 :=
  eq_or_subset_of_mem_strataInCoordinates hS

/-- **Local diffeomorphisms.**  The `4`-jet at the origin of a map into `ℝ² × [0, 1]` with the
germ `(x₀, x₁, 1/2 + x₂)` lies in exactly one stratum, `S₀`. -/
theorem setOf_mem_strata3D_jet_id :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
        ((Fin 2 → ℝ) × unitInterval) 4) |
      S ∈ strata3D (Module.finrank_fin_fun ℝ) ∧ jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
        (toSpaceTime (smoothMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
          (ContinuousLinearMap.id ℝ _).contDiff)) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 0} := by
  set F := smoothMap (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (ContinuousLinearMap.id ℝ _).contDiff
  have key : ∀ r, _ ↔ _ := fun r =>
    ((haveSameDerivatives_jet (k := 1) (by norm_num) F rfl).mem_thomBoardmanStratum_iff r).trans
      (mem_thomBoardmanStratum_iff_of_differential
        ((differential_jet_linear (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 0 (le_refl 1)).trans
          coordProj_univ.symm) r)
  ext S
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases eq_or_subset_of_mem_strata3D h.1 with ⟨r, -, rfl⟩ | hsub
    · have := (key r).1 h.2
      obtain rfl : r = 0 := by simpa using this
      rfl
    · have := (key 1).1 (hsub h.2)
      simp at this
  · subst h
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩))), (key 0).2 (by simp)⟩

/-- **The fold.**  The strata through the jet at the origin of a map into `ℝ² × [0, 1]` with the
germ `(± x₀², x₁, 1/2 + x₂)` are exactly `S₁`, `S_(0,0,1)` and `S_(0,0,1),(0,0)`. -/
theorem setOf_mem_strata3D_jet_fold (ε : ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
        ((Fin 2 → ℝ) × unitInterval) 4) |
      S ∈ strata3D (Module.finrank_fin_fun ℝ) ∧ jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
        (toSpaceTime (smoothMap (GenericMap.SingularityType.fold.normalForm ε)
          (contDiff_quadratic (fold_normalForm_eq ε)))) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 0} := by
  set F := smoothMap (GenericMap.SingularityType.fold.normalForm ε)
    (contDiff_quadratic (fold_normalForm_eq ε))
  have h0 : F 0 2 = 0 := by simp [F, smoothMap]
  have h2 := ((haveSameDerivatives_jet (k := 2) (by norm_num) F h0).mem_foldFlagStratum_iff 0 0).2
    (jet_fold_mem_foldFlagStratum ε)
  have h1 := h2.1
  rw [truncate_truncate] at h1
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum (by decide) (by decide) h2
    h.1 h.2, fun h => ?_⟩
  rcases h with rfl | rfl | rfl
  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩))), h1.2⟩
  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩))), h1⟩
  · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩))), h2⟩

/-- **The cusp.**  The strata through the jet at the origin of a map into `ℝ² × [0, 1]` with the
germ of the cusp are exactly `S₁`, `S_(0,0,1)`, `S_(0,0,1),(0,1)` and `S_(0,0,1),(0,1),0`. -/
theorem setOf_mem_strata3D_jet_cusp (ε : ℤˣ) :
    {S : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
        ((Fin 2 → ℝ) × unitInterval) 4) |
      S ∈ strata3D (Module.finrank_fin_fun ℝ) ∧ jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
        (toSpaceTime (smoothMap (GenericMap.SingularityType.cusp.normalForm ε)
          (isLineQuartic_cusp ε).contDiff)) 0 ∈ S} =
      {truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
        truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1,
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0} := by
  set F := smoothMap (GenericMap.SingularityType.cusp.normalForm ε) (isLineQuartic_cusp ε).contDiff
  have h0 : F 0 2 = 0 := by simp [F, smoothMap]
  have h2 := ((haveSameDerivatives_jet (k := 2) (by norm_num) F h0).mem_foldFlagStratum_iff 0 1).2
    (jet_cusp_mem_foldFlagStratum ε)
  have h3 := ((haveSameDerivatives_jet (k := 3) (by norm_num) F h0).mem_boardmanStratumThree_iff
    0).2 (jet_cusp_mem_boardmanStratumThree ε)
  have h1 := h2.1
  rw [truncate_truncate] at h1
  ext S
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases eq_of_mem_strataInCoordinates_of_mem_foldFlagStratum_zero_one h2 h.1 h.2 with
      rfl | rfl | rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := boardmanStratumThree_unique h.2.2 h3
      exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd (boardmanStratumThree_unique h.2.2.1 h3) one_ne_zero
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩))), h1.2⟩
    · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp, rfl⟩))), h1⟩
    · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩))), h2⟩
    · exact ⟨Or.inl (Or.inl (Or.inr ⟨_, by simp, 0, zero_le_one, rfl⟩)), h2, h3⟩

/-- **The other named types.**  In `ℝ² × [0, 1]` the named strata `S_(0,1,1),(0,0,0)` (2D Morse),
`S_(1,1,1),0` (3D Morse), `S_(0,0,1),(1,1),0` (cusp inversion), `S_(0,1,1),(0,0,1),0` (cusp flip),
`S_(0,1,1),(1,0,0),0` (2D Morse relation) and `S_(0,0,1),(0,1),1,0` (swallowtail) are strata, and
the jets of their normal forms lie in them. -/
theorem mem_strata3D_jet_named (ε₂ : ℤˣ × ℤˣ) (ε₃ : ℤˣ × ℤˣ × ℤˣ) :
    (truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 0 ∈
        (strata3D (Module.finrank_fin_fun ℝ) : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
          ((Fin 2 → ℝ) × unitInterval) 4))) ∧
      jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
          (toSpaceTime (smoothMap (GenericMap.SingularityType.morse2D.normalForm ε₂)
            (contDiff_quadratic (morse2D_normalForm_eq ε₂)))) 0 ∈
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 0) ∧
    (truncate (show 2 ≤ 4 by norm_num) ⁻¹' morse3DStratum ∈
        (strata3D (Module.finrank_fin_fun ℝ) : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
          ((Fin 2 → ℝ) × unitInterval) 4))) ∧
      jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
          (toSpaceTime (smoothMap (morse3D ε₃) (isLineQuartic_morse3D ε₃).contDiff)) 0 ∈
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morse3DStratum) ∧
    (truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1 ∩
        truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0 ∈
        (strata3D (Module.finrank_fin_fun ℝ) : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
          ((Fin 2 → ℝ) × unitInterval) 4))) ∧
      jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
          (toSpaceTime (smoothMap (GenericMap.SingularityType.cuspInversion.normalForm ε₂)
            (isLineQuartic_cuspInversion ε₂).contDiff)) 0 ∈
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 1 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0) ∧
    (truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1 ∩
        truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0 ∈
        (strata3D (Module.finrank_fin_fun ℝ) : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
          ((Fin 2 → ℝ) × unitInterval) 4))) ∧
      jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
          (toSpaceTime (smoothMap (GenericMap.SingularityType.cuspFlip.normalForm ε₂)
            (isLineQuartic_cuspFlip ε₂).contDiff)) 0 ∈
        truncate (show 2 ≤ 4 by norm_num) ⁻¹' morseFlagStratum 0 0 1 ∩
          truncate (show 3 ≤ 4 by norm_num) ⁻¹' boardmanStratumThree 0) ∧
    (truncate (show 3 ≤ 4 by norm_num) ⁻¹' morseRelationStratum 0 ∈
        (strata3D (Module.finrank_fin_fun ℝ) : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
          ((Fin 2 → ℝ) × unitInterval) 4))) ∧
      jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
          (toSpaceTime (smoothMap (GenericMap.SingularityType.morse2DRelation.normalForm ε₃)
            (isLineQuartic_morseCubic (ε₃.1, ε₃.2.1) ((ε₃.2.2 : ℤ) : ℝ)).contDiff)) 0 ∈
        truncate (show 3 ≤ 4 by norm_num) ⁻¹' morseRelationStratum 0) ∧
    swallowtailStratum ∈ (strata3D (Module.finrank_fin_fun ℝ) : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel
      (Fin 3 → ℝ) ((Fin 2 → ℝ) × unitInterval) 4))) ∧
      jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
          (toSpaceTime (smoothMap (swallowtail ε₂) (isLineQuartic_swallowtail ε₂).contDiff)) 0 ∈
        swallowtailStratum := by
  refine ⟨⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩))), ?_⟩,
    ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩))), ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr ⟨_, by simp, 0, zero_le_one, rfl⟩)), ?_⟩,
    ⟨Or.inl (Or.inl (Or.inr ⟨_, by simp, 0, zero_le_one, rfl⟩)), ?_⟩,
    ⟨Or.inl (Or.inr ⟨0, zero_le_one, rfl⟩), ?_⟩, Or.inr ⟨0, zero_le_one, rfl⟩, ?_⟩
  · exact ((haveSameDerivatives_jet _ _ (by
      simp [smoothMap])).mem_morseFlagStratum_iff 0 0 0).2
      (jet_morse2D_mem_morseFlagStratum ε₂)
  · have h0 : smoothMap (morse3D ε₃) (isLineQuartic_morse3D ε₃).contDiff 0 2 = 0 := by
      simp [smoothMap, morse3D]
    refine ⟨?_, ((haveSameDerivatives_jet _ _ h0).mem_boardmanStratum_iff 1 0).2
      (jet_morse3D_mem_boardmanStratum ε₃)⟩
    exact (((haveSameDerivatives_jet _ _ h0).truncate one_le_two).mem_flagStratum_iff 1 1 1).2
      (jet_morse3D_mem_morse3DStratum ε₃).1
  · have h0 : smoothMap (GenericMap.SingularityType.cuspInversion.normalForm ε₂)
        (isLineQuartic_cuspInversion ε₂).contDiff 0 2 = 0 := by
      simp [smoothMap]
    exact ⟨((haveSameDerivatives_jet _ _ h0).mem_foldFlagStratum_iff 1 1).2
      (jet_cuspInversion_mem_foldFlagStratum ε₂),
      ((haveSameDerivatives_jet _ _ h0).mem_boardmanStratumThree_iff 0).2
      (jet_cuspInversion_mem_boardmanStratumThree ε₂)⟩
  · have h0 : smoothMap (GenericMap.SingularityType.cuspFlip.normalForm ε₂)
        (isLineQuartic_cuspFlip ε₂).contDiff 0 2 = 0 := by
      simp [smoothMap]
    exact ⟨((haveSameDerivatives_jet _ _ h0).mem_morseFlagStratum_iff 0 0 1).2
      (jet_cuspFlip_mem_morseFlagStratum ε₂),
      ((haveSameDerivatives_jet _ _ h0).mem_boardmanStratumThree_iff 0).2
      (jet_cuspFlip_mem_boardmanStratumThree ε₂)⟩
  · exact ((haveSameDerivatives_jet _ _ (by
      simp [smoothMap])).mem_morseRelationStratum_iff 0).2
      (jet_morse2DRelation_mem_morseRelationStratum ε₃)
  · have h0 : smoothMap (swallowtail ε₂) (isLineQuartic_swallowtail ε₂).contDiff 0 2 = 0 := by
      simp [smoothMap, swallowtail]
    exact ⟨((haveSameDerivatives_jet _ _ h0).mem_foldFlagStratum_iff 0 1).2
      (jet_swallowtail_mem_foldFlagStratum ε₂),
      ((haveSameDerivatives_toSpaceTime _ h0).mem_boardmanStratumFour_iff 0).2
      (jet_swallowtail_mem_boardmanStratumFour ε₂)⟩

/-- **The whole jet space is no stratum.** -/
theorem univ_notMem_strata3D :
    (univ : Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ)
        ((Fin 2 → ℝ) × unitInterval) 4)) ∉ strata3D (Module.finrank_fin_fun ℝ) := by
  intro h
  have h1 := setOf_mem_strata3D_jet_id
  have h2 := setOf_mem_strata3D_jet_fold 1
  rw [Set.ext_iff] at h1 h2
  have e1 := (h1 univ).1 ⟨h, mem_univ _⟩
  have e2 : univ ∈ ({truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1,
      truncate (show 1 ≤ 4 by norm_num) ⁻¹' flagStratum 0 0 1,
      truncate (show 2 ≤ 4 by norm_num) ⁻¹' foldFlagStratum 0 0} : Set (Set (JetSpace
        𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel (Fin 3 → ℝ) ((Fin 2 → ℝ) × unitInterval) 4))) :=
    (h2 univ).1 ⟨h, mem_univ _⟩
  rw [mem_singleton_iff] at e1
  have hS := ((h2 _).2 (mem_insert _ _)).2
  have huniv := e1.symm ▸ mem_univ (jet 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel 4
    (toSpaceTime (smoothMap (GenericMap.SingularityType.fold.normalForm 1)
      (contDiff_quadratic (fold_normalForm_eq 1)))) 0)
  exact one_ne_zero (thomBoardmanStratum_unique hS huniv)

/-- **The stratification has 28 members.**  On the jets of the maps of `ℝ³` into `ℝ² × [0, 1]`
no two of the strata coincide: those without a finer one inside are disjoint, and all of them
but `S_(0,1,1),(1,0,1)` contain the jet of a polynomial map. -/
theorem ncard_strata3D :
    (strata3D (Module.finrank_fin_fun ℝ) : Set (Set (JetSpace 𝓘(ℝ, Fin 3 → ℝ) spaceTimeModel
      (Fin 3 → ℝ) ((Fin 2 → ℝ) × unitInterval) 4))).ncard = 28 := by
  rw [strata3D, ← Node.range_stratum, ncard_range_of_injective]
  · exact Node.card_node
  · refine Node.stratum_injective fun l hl => ?_
    obtain ⟨F, h0, hF⟩ := hasModel_of_mem_leaves l hl
    exact ⟨_, (mem_stratum_iff_of_haveSameDerivatives (haveSameDerivatives_toSpaceTime F h0) l).2
      hF⟩

/-- **The members at fourth order, without choices.**  For a surface times the interval, or any
three-dimensional source, the two strata of fourth order are members of the stratification, and
a jet lies in one of them exactly if the classes of
`D⁴σ(v,v,v,v) - 6 D³σ(v,v,w) + 3 D²σ(w,w) + 4 D²σ(v,b)`, over **all** preimages `w` and `b`,
span a space of the corank prescribed: the vectors picked by the definition do not matter. -/
theorem mem_strata3D_fourth_order_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (hE : Module.finrank ℝ E = 3) {r : ℕ}
    (hr : r ≤ 1) :
    ∃ S ∈ (strata3D hE :
        Set (Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 4))), ∀ σ, σ ∈ S ↔
      truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum 0 1 ∧
      truncate (show 3 ≤ 4 by norm_num) σ ∈ boardmanStratumThree 1 ∧
      Module.finrank ℝ (Submodule.span ℝ
        {c : Cokernel (show 1 ≤ 4 by norm_num) σ | ∃ v w b : E,
          v ∈ (LinearMap.ker (intrinsicSecondDerivative (show 2 ≤ 4 by norm_num) σ)).map
            (kernel (show 1 ≤ 4 by norm_num) σ).subtype ∧
          intrinsicThirdDerivative (truncate (show 3 ≤ 4 by norm_num) σ) v = 0 ∧
          differential (show 1 ≤ 4 by norm_num) σ w =
            iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, v] ∧
          differential (show 1 ≤ 4 by norm_num) σ b =
            -(iteratedDerivative 3 (show 3 ≤ 4 by norm_num) σ ![v, v, v] -
              (3 : ℝ) • iteratedDerivative 2 (show 2 ≤ 4 by norm_num) σ ![v, w]) ∧
          c = Submodule.mkQ _ (fourthOrderTerm σ v w b)}) + r = 1 := by
  refine ⟨_, Or.inr ⟨r, hr, rfl⟩, fun σ => ?_⟩
  change (_ ∧ _ ∧ _) ↔ _
  refine and_congr_right fun _ => and_congr_right fun h3 => ?_
  refine iff_of_eq (congrArg (fun A => Module.finrank ℝ (Submodule.span ℝ A) + r = 1) ?_)
  ext c
  constructor
  · rintro ⟨v, ⟨hv, hv3⟩, rfl⟩
    obtain ⟨⟨w, b, hw, hb⟩, h⟩ := intrinsicFourthDerivative_choice_free hE h3 hv hv3
    exact ⟨v, w, b, hv, hv3, hw, hb, h w b hw hb⟩
  · rintro ⟨v, w, b, hv, hv3, hw, hb, rfl⟩
    exact ⟨v, ⟨hv, hv3⟩, (intrinsicFourthDerivative_choice_free hE h3 hv hv3).2 w b hw hb⟩

end

end SpaceTimeSanity

end Manifold

/-
The homology of an infinite cyclic covering of the complement of a locally flat sphere of
codimension two near that sphere: a power of `t - 1` kills it.
-/
import Canon.Lemmas.CyclicCover.GermEuclidean
import Canon.Lemmas.FoxMilnor.Meridian
import Canon.Lemmas.SingularHomology.KnotComplement

/-!
# The germ of a cyclic covering along a locally flat sphere of codimension two

Let `S` be a Hausdorff space and `Z` the image of an injective continuous map from the standard
`k`-sphere to `S`, with a flat chart of codimension two at each of its points, such that the
complements of the `k`-cells in `Z` have no first integral homology; this holds when `S` is a
topological `(k + 2)`-sphere.  Let `p : E → Zᶜ` be a quotient covering map by the integers with
path-connected total space.  The meridian lemma (`FoxMilnor.liftPath_meridian_eq_vadd`) says
that the chart meridians of `Z` lift to paths from `a` to `1 +ᵥ a` or to `-1 +ᵥ a`; the rotation
in the last two coordinates runs along these meridians
(`CyclicCovering.coordRotation_flatCoord`).  Hence a power of `t - 1`, `t` the deck
transformation, kills the homology of `E` near `Z`
(`CyclicCovering.exists_isShiftNilpotentNear_range_of_forall_isZero`, and
`CyclicCovering.exists_isShiftNilpotentNear_range` for a topological sphere).  The forms
`CyclicCovering.exists_isShiftNilpotentNear_of_liftPath_meridian` and
`CyclicCovering.exists_isShiftNilpotentNear_of_surjective_tube` are for any compact set with
flat charts of codimension two in a Hausdorff space: the first takes the monodromy of the chart
meridians as a hypothesis, the second that the punctured chart tubes carry the first integral
homology of the complement.
-/

open Set Metric unitInterval AlgebraicTopology CategoryTheory Limits

namespace CyclicCovering

section Coordinates

variable {k : ℕ}

/-- The first `k` coordinates in the coordinates adapted to the coordinate `k`-plane. -/
theorem flatCoord_apply_castAdd (b : EuclideanSpace ℝ (Fin k)) (z : ℂ) (i : Fin k) :
    FoxMilnor.flatCoord k (b, z) (Fin.castAdd 2 i) = b i := by
  rw [FoxMilnor.flatCoord_apply', TopManifold.euclideanAppend_apply, Fin.append_left]

/-- The coordinate of index `k` is the real part of the complex coordinate. -/
theorem flatCoord_apply_natAdd_zero (b : EuclideanSpace ℝ (Fin k)) (z : ℂ) :
    FoxMilnor.flatCoord k (b, z) (Fin.natAdd k 0) = z.re := by
  rw [FoxMilnor.flatCoord_apply', TopManifold.euclideanAppend_apply, Fin.append_right]
  rfl

/-- The coordinate of index `k + 1` is the imaginary part of the complex coordinate. -/
theorem flatCoord_apply_natAdd_one (b : EuclideanSpace ℝ (Fin k)) (z : ℂ) :
    FoxMilnor.flatCoord k (b, z) (Fin.natAdd k 1) = z.im := by
  rw [FoxMilnor.flatCoord_apply', TopManifold.euclideanAppend_apply, Fin.append_right]
  rfl

/-- In the coordinates adapted to the coordinate `k`-plane, the rotation in the last two
coordinates by the angle `2πt` multiplies the complex coordinate by `e^{2πit}`. -/
theorem coordRotation_flatCoord (t : I) (b : EuclideanSpace ℝ (Fin k)) (ζ : ℂ) :
    coordRotation (Fin.natAdd k 0) (Fin.natAdd k 1) (t, FoxMilnor.flatCoord k (b, ζ)) =
      FoxMilnor.flatCoord k (b, ζ * (Circle.exp (2 * Real.pi * t) : ℂ)) := by
  have h01 : (Fin.natAdd k (0 : Fin 2)) ≠ Fin.natAdd k 1 := fun h => by
    simpa using congrArg Fin.val h
  have hre : ((Circle.exp (2 * Real.pi * t) : ℂ)).re = Real.cos (2 * Real.pi * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp (2 * Real.pi * t) : ℂ)).im = Real.sin (2 * Real.pi * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  ext l
  induction l using Fin.addCases with
  | left i =>
    have hi0 : Fin.castAdd 2 i ≠ Fin.natAdd k 0 := fun h => by
      have h2 := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h2
      have := i.2
      omega
    have hi1 : Fin.castAdd 2 i ≠ Fin.natAdd k 1 := fun h => by
      have h2 := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h2
      have := i.2
      omega
    rw [coordRotation_apply_of_ne hi0 hi1, flatCoord_apply_castAdd, flatCoord_apply_castAdd]
  | right j =>
    fin_cases j
    · change coordRotation (Fin.natAdd k 0) (Fin.natAdd k 1) (t, _) (Fin.natAdd k 0) =
        FoxMilnor.flatCoord k (b, _) (Fin.natAdd k 0)
      rw [coordRotation_apply_left, flatCoord_apply_natAdd_zero, flatCoord_apply_natAdd_one,
        flatCoord_apply_natAdd_zero, Complex.mul_re, hre, him]
      ring
    · change coordRotation (Fin.natAdd k 0) (Fin.natAdd k 1) (t, _) (Fin.natAdd k 1) =
        FoxMilnor.flatCoord k (b, _) (Fin.natAdd k 1)
      rw [coordRotation_apply_right h01, flatCoord_apply_natAdd_zero, flatCoord_apply_natAdd_one,
        flatCoord_apply_natAdd_one, Complex.mul_im, hre, him]
      ring

/-- The distance from a point with adapted coordinates `(b, z)` to a point of the coordinate
`k`-plane grows with the norm of `z`. -/
theorem dist_flatCoord_le (b : EuclideanSpace ℝ (Fin k)) {z ζ : ℂ} (hz : ‖z‖ ≤ ‖ζ‖)
    {c : EuclideanSpace ℝ (Fin (k + 2))} (hc : c ∈ TopManifold.coordPlane (k + 2) k) :
    dist (FoxMilnor.flatCoord k (b, z)) c ≤ dist (FoxMilnor.flatCoord k (b, ζ)) c := by
  have h0 : c (Fin.natAdd k 0) = 0 := hc _ (by simp)
  have h1 : c (Fin.natAdd k 1) = 0 := hc _ (by simp)
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ ζ.re ^ 2 + ζ.im ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rwa [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      ← sq, ← sq, ← sq, ← sq] at h2
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [flatCoord_apply_castAdd, flatCoord_apply_natAdd_zero, flatCoord_apply_natAdd_one,
    h0, h1, dist_zero_right, Real.norm_eq_abs, sq_abs]
  linarith

end Coordinates

section Meridian

variable {k : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] {Z : Set S} {E : Type}
  [TopologicalSpace E] [AddAction ℤ E] {p : E → ↥Zᶜ}

/-- **The homology of an infinite cyclic covering near a locally flat set of codimension two
whose chart meridians have monodromy a generator is killed by a power of `t - 1`.**  Let `Z` be
a compact set of a Hausdorff space `S` and `p : E → Zᶜ` a quotient covering map by the integers,
with deck transformation `t : y ↦ 1 +ᵥ y`.  Suppose that every point `x` of `Z` has a flat
chart `Φ`, carrying `Z` onto the coordinate `k`-plane of `ℝᵏ⁺²`, and an open set `T` in the
image of the chart that contains `Φ x`, such that the chart meridians in `T` lift to paths from
`y` to `1 +ᵥ y` or to `-1 +ᵥ y`: for `b` in `ℝᵏ` and a nonzero complex number `ζ` such that `T`
contains the closed normal disc of radius `‖ζ‖` at `b`, and for every loop `c` at `p y` with
`c s = Φ⁻¹ (b, ζ e^{2πis})`, the lift of `c` starting at `y` ends at `1 +ᵥ y` or at `-1 +ᵥ y`.

Then there is `m` such that every open neighbourhood `N` of `Z` contains an open neighbourhood
`N'` of `Z` for which `(t - 1) ^ m` kills the image of the homology of the part of `E` over
`N' \ Z` in the homology of the part over `N \ Z`, in every degree.

The chart meridians are the orbits of the rotation about the coordinate plane of a chart, which
lifts to a homotopy from the identity to the deck transformation or to its inverse. -/
theorem exists_isShiftNilpotentNear_of_liftPath_meridian (hZ : IsCompact Z)
    (hp : IsAddQuotientCoveringMap p ℤ)
    (hmer : ∀ x ∈ Z, ∃ Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))),
      x ∈ Φ.source ∧ Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane (k + 2) k ∧
      ∃ T : Set (EuclideanSpace ℝ (Fin (k + 2))), IsOpen T ∧ Φ x ∈ T ∧ T ⊆ Φ.target ∧
        ∀ (b : EuclideanSpace ℝ (Fin k)) (ζ : ℂ), ζ ≠ 0 →
          (∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord k (b, z) ∈ T) →
          ∀ (y : E) (c : Path (p y) (p y)),
            (∀ s : I, ((c s : ↥Zᶜ) : S) =
              Φ.symm (FoxMilnor.flatCoord k (b, ζ * (Circle.exp (2 * Real.pi * s) : ℂ)))) →
            hp.isCoveringMap.liftPath c y c.source 1 = (1 : ℤ) +ᵥ y ∨
              hp.isCoveringMap.liftPath c y c.source 1 = (-1 : ℤ) +ᵥ y) :
    ∃ m : ℕ, IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → S) Z m := by
  refine exists_isShiftNilpotentNear_of_flat hp (n := k + 2) (by omega) hZ fun x hx => ?_
  obtain ⟨Φ, hxs, hΦ, T, hT, hxT, hTΦ, hmono⟩ := hmer x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT (Φ x) hxT
  have hcP : Φ x ∈ TopManifold.coordPlane (k + 2) k :=
    (TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hx
  refine ⟨Φ, hxs, hΦ, ball (Φ x) ε, isOpen_ball, mem_ball_self hε, fun a ha hT γ' h0 hγ' => ?_⟩
  -- the adapted coordinates of the point `Φ (p a)`, which is off the coordinate plane
  obtain ⟨⟨b, ζ⟩, hbζ⟩ := (FoxMilnor.flatCoord k).surjective (Φ (p a))
  have hζ : ζ ≠ 0 := by
    rintro rfl
    have h1 : Φ (p a) ∈ TopManifold.coordPlane (k + 2) k := by
      rw [← hbζ]
      exact FoxMilnor.flatCoord_mem_coordPlane.2 rfl
    exact (p a).2 ((TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ ha).2 h1)
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord k (b, z) ∈ T := fun z hz =>
    hball (mem_ball.2 ((dist_flatCoord_le b hz hcP).trans_lt (by
      rw [hbζ]
      exact mem_ball.1 hT)))
  -- the path `p ∘ γ'` runs once around the chart meridian
  have hloop : ∀ t : I, ((p (γ' t) : ↥Zᶜ) : S) =
      Φ.symm (FoxMilnor.flatCoord k (b, ζ * (Circle.exp (2 * Real.pi * t) : ℂ))) := fun t => by
    rw [hγ' t, ← hbζ, ← coordRotation_flatCoord]
    rfl
  have h1 : p (γ' 1) = p a := by
    refine Subtype.ext ?_
    rw [hloop 1]
    have h2 : (Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) : ℂ) = 1 := by
      rw [Set.Icc.coe_one, mul_one, Circle.exp_two_pi, Circle.coe_one]
    rw [h2, mul_one, hbζ, Φ.left_inv ha]
  let c : Path (p a) (p a) :=
    { toFun := fun s => p (γ' s)
      continuous_toFun := hp.continuous.comp γ'.continuous
      source' := congrArg p h0
      target' := h1 }
  have hlift : γ' = hp.isCoveringMap.liftPath c a c.source :=
    (hp.isCoveringMap.eq_liftPath_iff' _).2 ⟨rfl, h0⟩
  have hmer' := hmono b ζ hζ hdisc a c hloop
  rw [← hlift] at hmer'
  exact hmer'

/-- **The homology of a connected infinite cyclic covering near a locally flat set of
codimension two whose chart tubes carry the first homology is killed by a power of `t - 1`.**
Let `Z` be a compact set of a Hausdorff space `S` and `p : E → Zᶜ` a quotient covering map by
the integers with path-connected total space, with deck transformation `t : y ↦ 1 +ᵥ y`.
Suppose that every point `x` of `Z` has a flat chart `Φ`, carrying `Z` onto the coordinate
`k`-plane of `ℝᵏ⁺²`, an open convex subset `T₀` of `ℝᵏ` and a radius `δ` such that the tube
`T₀ × {‖z‖ < δ}`, in the adapted coordinates, contains `Φ x` and lies in the image of the chart,
and such that the inclusion of the punctured tube `Φ⁻¹ (T₀ × {0 < ‖z‖ < δ})` into the
complement of `Z` is surjective on first integral homology.

Then there is `m` such that every open neighbourhood `N` of `Z` contains an open neighbourhood
`N'` of `Z` for which `(t - 1) ^ m` kills the image of the homology of the part of `E` over
`N' \ Z` in the homology of the part over `N \ Z`, in every degree: the chart meridians in
the tubes generate the first homology of the complement, so that their monodromy is a
generator (`FoxMilnor.liftPath_meridian_eq_vadd_of_surjective_chart_tube`). -/
theorem exists_isShiftNilpotentNear_of_surjective_tube [PathConnectedSpace E]
    (hZ : IsCompact Z) (hp : IsAddQuotientCoveringMap p ℤ)
    (hT : ∀ x ∈ Z, ∃ Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))),
      x ∈ Φ.source ∧ Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane (k + 2) k ∧
      ∃ (T₀ : Set (EuclideanSpace ℝ (Fin k))) (δ : ℝ), IsOpen T₀ ∧ Convex ℝ T₀ ∧
        Φ x ∈ FoxMilnor.flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) ∧
        FoxMilnor.flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Φ.target ∧
        ∃ hsub : Φ.symm '' (FoxMilnor.flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) \
            TopManifold.coordPlane (k + 2) k) ⊆ Zᶜ,
          Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom) :
    ∃ m : ℕ, IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → S) Z m := by
  refine exists_isShiftNilpotentNear_of_liftPath_meridian (k := k) hZ hp fun x hx => ?_
  obtain ⟨Φ, hxs, hΦ, T₀, δ, hT₀o, hT₀c, hxT, hTΦ, hsub, hsurj⟩ := hT x hx
  refine ⟨Φ, hxs, hΦ, FoxMilnor.flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ),
    (FoxMilnor.flatCoord k).isOpenMap _ (hT₀o.prod isOpen_ball), hxT, hTΦ,
    fun b ζ hζ hdisc y c hc => ?_⟩
  obtain ⟨⟨b', ζ'⟩, ⟨hb', hζ'⟩, hbζ⟩ := hdisc ζ le_rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((FoxMilnor.flatCoord k).injective hbζ)
  exact FoxMilnor.liftPath_meridian_eq_vadd_of_surjective_chart_tube Φ hΦ hT₀c hTΦ hsub hsurj
    hb' hζ (mem_ball_zero_iff.1 hζ') hp y c hc

end Meridian

section Sphere

variable {k : ℕ} {S : Type} [TopologicalSpace S] {E : Type} [TopologicalSpace E] [AddAction ℤ E]
  [PathConnectedSpace E]

/-- **The homology of a connected infinite cyclic covering of the complement of a locally flat
sphere of codimension two is killed by a power of `t - 1` near the sphere.**  Let `S` be a
Hausdorff space, `Z` the image of an injective continuous map from the standard `k`-sphere with
a flat chart of codimension two at each of its points, such that the complement of the image of
every injective continuous map from the `k`-cube to `Z` has no first integral homology, and
`p : E → Zᶜ` a quotient covering map by the integers with path-connected total space, with deck
transformation `t : y ↦ 1 +ᵥ y`.  Then there is `m` such that every open neighbourhood `N` of
`Z` contains an open neighbourhood `N'` of `Z` for which `(t - 1) ^ m` kills the image of the
homology of the part of `E` over `N' \ Z` in the homology of the part over `N \ Z`, in every
degree: by the meridian lemma (`FoxMilnor.liftPath_meridian_eq_vadd`) the chart meridians have
monodromy a generator. -/
theorem exists_isShiftNilpotentNear_range_of_forall_isZero [T2Space S]
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, S)) (hγ : Function.Injective γ)
    (hcell : ∀ j : C(Fin k → unitInterval, S), Function.Injective j → range j ⊆ range γ →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥(range j)ᶜ)))
    (hflat : ∀ x ∈ range γ, TopManifold.HasFlatChartAt (k + 2) k (range γ) x)
    {p : E → ↥(range γ)ᶜ} (hp : IsAddQuotientCoveringMap p ℤ) :
    ∃ m : ℕ, IsShiftNilpotentNear hp (Subtype.val : ↥(range γ)ᶜ → S) (range γ) m := by
  refine exists_isShiftNilpotentNear_of_liftPath_meridian (k := k) (isCompact_range γ.continuous)
    hp fun x hx => ?_
  obtain ⟨Φ, hxs, hΦ⟩ := hflat x hx
  exact ⟨Φ, hxs, hΦ, Φ.target, Φ.open_target, Φ.map_source hxs, subset_rfl,
    fun b ζ hζ hdisc y c hc =>
      FoxMilnor.liftPath_meridian_eq_vadd γ hγ hcell Φ hΦ b hζ hdisc hp y c hc⟩

/-- **The homology of a connected infinite cyclic covering of the complement of a locally flat
sphere of codimension two in a sphere is killed by a power of `t - 1` near the sphere.**  This
is `CyclicCovering.exists_isShiftNilpotentNear_range_of_forall_isZero` for a topological
`(k + 2)`-sphere `S`, in which the complement of every embedded cell is acyclic. -/
theorem exists_isShiftNilpotentNear_range
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, S)) (hγ : Function.Injective γ)
    (hflat : ∀ x ∈ range γ, TopManifold.HasFlatChartAt (k + 2) k (range γ) x)
    {p : E → ↥(range γ)ᶜ} (hp : IsAddQuotientCoveringMap p ℤ) :
    ∃ m : ℕ, IsShiftNilpotentNear hp (Subtype.val : ↥(range γ)ᶜ → S) (range γ) m :=
  have : T2Space S := e.symm.t2Space
  exists_isShiftNilpotentNear_range_of_forall_isZero γ hγ
    (fun j hj _ => (SingularHomology.isAcyclic_compl_range_of_homeomorph_cube_of_homeomorph_sphere
      (ModuleCat.of ℤ ℤ) e (Homeomorph.refl _) j hj).2 1 one_ne_zero) hflat hp

end Sphere

end CyclicCovering

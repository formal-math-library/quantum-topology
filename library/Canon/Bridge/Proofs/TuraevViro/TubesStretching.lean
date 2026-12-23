/-
The stretching of the exterior of tubes in a closed oriented 3-manifold.
-/
import Canon.Bridge.Proofs.TQFT.ClosedTubes
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides

/-!
# The stretching of the exterior of tubes

The blown up exterior of framed tubes in a closed oriented 3-manifold is the space outside the
open unit tubes, by the stretching, and in its double the two copies of a point meet exactly over
the boundary tori of the tubes.

## Main results

* `Canon.TubeExterior.continuous_tubesStretching`
* `Canon.TubeExterior.exists_homeomorph_closedTubesExterior`
* `Canon.TubeExterior.inl_eq_inr_iff_mem_torus`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

open Canon.Manifold (halfLineCoord halfLineMk)

variable {k : ℕ} [Nonempty (Fin k)]

/-- The stretching of the exterior of tubes in a closed manifold is continuous. -/
theorem continuous_tubesStretching {M : ClosedOrientedManifold 3}
    {t : Fin k → Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation t) :
    Continuous (tubesStretching h) := by
  set hB := isFramedLinkTubes_closedTubes h
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ (collarModel 2).interior (closedTubesExterior h).carrier
  · exact (isLocalDiffeomorphAt_and_preservesOrientationAt_tubesStretching h hx).1
      |>.mdifferentiableAt (by simp) |>.continuousAt
  rw [← ModelWithCorners.compl_boundary, (closedTubesExterior h).boundary_eq, mem_compl_iff,
    not_not] at hx
  rcases hx with ⟨⟨y, s⟩, hs, rfl⟩ | ⟨⟨y, -⟩, -, -⟩
  swap
  · exact isEmptyElim y
  obtain rfl : s = 0 := hs
  rw [← (closedTubesExterior h).isOpenEmbedding_inCollar.continuousAt_iff]
  have hc : Continuous fun p : (tori k).Collar =>
      (closedBordismDiffeomorph 2 M).symm (collarPoint (closedTubes t) (p.1, halfLineCoord p.2)) :=
    (isLocalDiffeomorph_collarPoint hB
      fun w _ => (closedBordismDiffeomorph 2 M).symm.isLocalDiffeomorph w).contMDiff.continuous.comp
        (continuous_fst.prodMk (Manifold.continuous_halfLineCoord.comp continuous_snd))
  refine hc.continuousAt.congr ?_
  have hopen : IsOpen {p : (tori k).Collar | halfLineCoord p.2 < 1 / 8} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_snd) continuous_const
  filter_upwards [hopen.mem_nhds (show halfLineCoord (0 : EuclideanHalfSpace 1) < 1 / 8 by
    rw [Manifold.halfLineCoord_eq_zero.2 rfl]; norm_num)] with p hp
  have e := stretchedTubesMap_inCollar hB (f := (closedBordismDiffeomorph 2 M).symm) p.1
    (Manifold.halfLineCoord_nonneg p.2) hp.le
  rw [show halfLineMk (halfLineCoord p.2) = p.2 from
    Manifold.halfLineCoord_injective (by simp)] at e
  exact e.symm

/-- The stretching of the blown up exterior sends exactly the zero section of the collar to the
boundary tori of the tubes. -/
theorem tubesStretching_mem_torus_iff {M : ClosedOrientedManifold 3}
    {t : Fin k → Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation t)
    (x : (closedTubesExterior h).carrier) :
    (∃ i, ∃ p, ‖p.2‖ = 1 ∧ t i p = tubesStretching h x) ↔
      ∃ y, (closedTubesExterior h).inCollar (y, 0) = x := by
  set hB := isFramedLinkTubes_closedTubes h
  have hzero : ∀ y, tubesStretching h ((closedTubesExterior h).inCollar (y, 0)) =
      t (toriIndex y).1 (stretchTori (y, 0)) := fun y => by
    rw [tubesStretching, ← Manifold.halfLineMk_of_nonpos le_rfl,
      stretchedTubesMap_inCollar hB y le_rfl (by norm_num)]
    exact (closedBordismDiffeomorph 2 M).symm_apply_apply _
  constructor
  · rintro ⟨i, p, hp, e⟩
    obtain ⟨q, hq⟩ := exists_tubePolar_eq (w := p) (norm_ne_zero_iff.1 (by rw [hp]; norm_num))
    refine ⟨toriIncl i q, injective_tubesStretching h ?_⟩
    rw [hzero, ← e]
    simp [stretchTori, Manifold.stretchedRadius_zero, ← hp, hq]
  · rintro ⟨y, rfl⟩
    exact ⟨_, _, by simp [Manifold.stretchedRadius_zero], (hzero y).symm⟩

/-- The blown up exterior of tubes in a closed manifold is the space outside the open unit tubes,
by the stretching. -/
theorem exists_homeomorph_closedTubesExterior {M : ClosedOrientedManifold 3}
    {t : Fin k → Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation t) :
    ∃ σ : (closedTubesExterior h).carrier ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ,
      ∀ x, (σ x).1 = tubesStretching h x := by
  let σ₀ : (closedTubesExterior h).carrier → ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun x =>
    ⟨tubesStretching h x, (range_tubesStretching h).le ⟨x, rfl⟩⟩
  have hσ₀ : Bijective σ₀ :=
    ⟨fun x y e => injective_tubesStretching h (congrArg Subtype.val e),
      fun z => ((range_tubesStretching h).ge z.2).imp fun x e => Subtype.ext e⟩
  exact ⟨((continuous_tubesStretching h).subtype_mk _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective σ₀ hσ₀), fun x => rfl⟩

/-- In the double of the exterior of tubes the two copies of a point meet exactly over the boundary
tori of the tubes. -/
theorem inl_eq_inr_iff_mem_torus {M : ClosedOrientedManifold 3}
    {t : Fin k → Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation t)
    (a b : (closedTubesExterior h).carrier) :
    ((closedTubesExterior h).reverse.gluing (closedTubesExterior h).reverse.reverse).inl a =
        ((closedTubesExterior h).reverse.gluing (closedTubesExterior h).reverse.reverse).inr b ↔
      a = b ∧ ∃ i, ∃ p, ‖p.2‖ = 1 ∧ t i p = tubesStretching h a := by
  rw [tubesStretching_mem_torus_iff]
  refine ((closedTubesExterior h).reverse.gluing
    (closedTubesExterior h).reverse.reverse).inl_eq_inr_iff.trans ⟨?_, ?_⟩
  · rintro ⟨y, rfl, rfl⟩
    exact ⟨rfl, y, rfl⟩
  · rintro ⟨rfl, y, rfl⟩
    exact ⟨y, rfl, rfl⟩

end Canon.TubeExterior

end

/-
Straight data drawn in an embedded plane of a world sheet.
-/
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.StraightSketch
import Canon.Lemmas.DefectTQFT.FRS.Sketch.PlaneNetwork

/-!
# Straight data drawn on a world sheet

Straight ribbons and upright rectangles drawn through an embedded plane of a world sheet are a
network in the slice with vertical framing, whose coupons have the shapes of the chosen kinds.

## Main results

* `FieldTheoryResults.RTDefect.exists_shownNetwork`: the network.
-/

open CategoryTheory MonoidalCategory Set DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

open DefectTQFT.Net (Plane)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace StraightData

variable (T : StraightData A)

/-- All ribbons, over all their heights, and all rectangles. -/
def selection : T.sketch.PlaneSelection where
  ribbons := univ
  coupons := univ
  lo := T.sketch.start
  hi := T.sketch.finish
  start_le _ _ := le_rfl
  lo_lt_hi r _ := T.levels_lt r
  le_finish _ _ := le_rfl
  below_mem _ _ _ _ := ⟨mem_univ _, rfl⟩
  above_mem _ _ _ _ := ⟨mem_univ _, rfl⟩
  depth_eq _ _ _ _ _ _ _ _ := rfl
  depth_rect _ _ _ _ _ _ _ _ := rfl

end StraightData

omit [RightRigidCategory C] in
/-- A positive embedded plane, with its coordinates read in the Euclidean plane, is a drawing map
taking pairs of positive area to positive pairs. -/
theorem isDrawingMap_planeChart {Ψ : ℝ × ℝ → X.carrier}
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨp : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      X.orientation Ψ q) :
    IsDrawingMap (fun z : Plane => Ψ (z 0, z 1)) univ ∧
      ∀ z : Plane, ∀ a b : Plane, 0 < area a b → IsPositivePair X.orientation (Ψ (z 0, z 1))
        (drawDeriv (fun z : Plane => Ψ (z 0, z 1)) univ z a)
        (drawDeriv (fun z : Plane => Ψ (z 0, z 1)) univ z b) := by
  let L : Plane →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).prod (EuclideanSpace.proj (1 : Fin 2))
  let Φ : Plane → X.carrier := fun z => Ψ (L z)
  let d : ℝ × ℝ → (ℝ × ℝ →L[ℝ] Plane) := fun q => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ q
  have hdraw : ∀ z w : Plane, drawDeriv Φ univ z w = d (L z) (L w) := fun z w => by
    show mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) Φ univ z w = _
    rw [mfderivWithin_univ]
    exact DFunLike.congr_fun ((hΨ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt)).mfderiv w
  have hLi : Function.Injective L := fun z w h => by
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  have hD : IsDrawingMap Φ univ :=
    ⟨convex_univ, by rw [interior_univ]; exact univ_nonempty,
      (hΨ.comp L.contDiff.contMDiff).contMDiffOn, (hΨi.comp hLi).injOn, fun z _ v w h => by
      obtain ⟨e, he, -⟩ := hΨp (L z)
      exact hLi (e.injective ((he _).trans
        (((hdraw z v).symm.trans (h.trans (hdraw z w))).trans (he _).symm)))⟩
  refine ⟨hD, fun z a b hab => ?_⟩
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign X.orientation
  have h := (hsign z (mem_univ _) !₂[1, 0] !₂[0, 1]).1 (by
    rw [hdraw, hdraw, show L !₂[1, 0] = ((1 : ℝ), (0 : ℝ)) by simp [L],
      show L !₂[0, 1] = ((0 : ℝ), (1 : ℝ)) by simp [L]]
    exact isPositivePair_of_preservesAt (hΨp (L z)))
  refine (hsign z (mem_univ _) a b).2 ?_
  rcases hσ with rfl | rfl
  · simpa using hab
  · norm_num [area] at h

/-- **Straight data drawn through an embedded plane as a network.** -/
theorem exists_shownNetwork (T : StraightData A) (kind : T.Coupon → CouponKind X)
    (hbot : ∀ d, ((T.below d).map fun _ => A) = (kind d).bottom)
    (htop : ∀ d, ((T.above d).map fun _ => A) = (kind d).top)
    (hmor : ∀ d, Arrow.mk (T.morph d) = (kind d).morphism)
    {Ψ : ℝ × ℝ → X.carrier} (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ)
    (hΨi : Function.Injective Ψ) (hΨp : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      planeOrientation).PreservesAt X.orientation Ψ q)
    (hint : ∀ q, Ψ q ∈ (𝓡∂ 2).interior X.carrier) :
    ∃ (N : Network X) (rib : T.Ribbon ≃ Fin N.graph.ribbons)
      (cou : T.Coupon ≃ Fin N.graph.coupons),
      (∀ ρ, N.strand (rib ρ) = (fun s => (Ψ (T.place ρ,
          (T.levels ρ).1 + s * ((T.levels ρ).2 - (T.levels ρ).1)), (0 : ℝ))) ∧
        N.framing (rib ρ) = (fun _ => (0, 1)) ∧ N.colouring.ribbon (rib ρ) = A) ∧
      ∀ d, N.plaque (cou d) = (fun q => Ψ
        ((T.rect d).1.1 + q.1 * ((T.rect d).1.2 - (T.rect d).1.1),
          (T.rect d).2.1 + q.2 * ((T.rect d).2.2 - (T.rect d).2.1))) ∧
        N.kind (cou d) = kind d ∧ N.HasShape (cou d) ∧
        Arrow.mk (N.colouring.coupon (cou d)) = Arrow.mk (T.morph d) ∧
        N.graph.legs (cou d) false = (T.below d).map (fun ρ => (rib ρ, true)) ∧
        N.graph.legs (cou d) true = (T.above d).map (fun ρ => (rib ρ, false)) := by
  obtain ⟨hD, hpos⟩ := isDrawingMap_planeChart hΨ hΨi hΨp
  let Φ : Plane → X.carrier := fun z => Ψ (z 0, z 1)
  have hpoint : ∀ p h : ℝ, Φ (GraphSketch.planePoint 0 1 p h) = Ψ (p, h) := fun p h => by
    simp [Φ, GraphSketch.planePoint]
  let P := T.selection
  have hU : MapsTo Φ univ ((𝓡∂ 2).interior X.carrier) := fun z _ => hint _
  let N : Network X := P.drawnNetwork kind 0 one_pos hD (fun z _ => hpos z) hU
    (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => mem_univ _)
  let ri := P.ribbonIndex kind 0 one_pos hD (fun z _ => hpos z) hU
    (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => mem_univ _)
  let ci := P.couponIndex kind 0 one_pos hD (fun z _ => hpos z) hU
    (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => mem_univ _)
  have hri : Function.Bijective fun ρ => ri ⟨ρ, mem_univ ρ⟩ :=
    ⟨fun ρ ρ' h => by
      simp only [ri, GraphSketch.PlaneSelection.ribbonIndex] at h
      exact congrArg Subtype.val
        (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective (Equiv.injective _ h))).2), fun x => by
      obtain ⟨r, hr⟩ := P.exists_ribbonIndex kind 0 one_pos hD (fun z _ => hpos z) hU
        (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => mem_univ _) x
      exact ⟨r.1, hr⟩⟩
  have hci : Function.Bijective fun d => ci ⟨d, mem_univ d⟩ :=
    ⟨fun d d' h => by
      simp only [ci, GraphSketch.PlaneSelection.couponIndex] at h
      exact congrArg Subtype.val
        (eq_of_heq (Sigma.mk.inj_iff.1 (Equiv.injective _ h)).2), fun x => by
      obtain ⟨d, hd⟩ := P.exists_couponIndex kind 0 one_pos hD (fun z _ => hpos z) hU
        (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => mem_univ _) x
      exact ⟨d.1, hd⟩⟩
  have hrib : ∀ ρ, N.colouring.ribbon (ri ⟨ρ, mem_univ ρ⟩) = A := fun ρ =>
    (P.drawnNetwork_ribbon kind 0 one_pos hD _ hU _ _ ⟨ρ, mem_univ ρ⟩).2.2
  have hlegs : ∀ d top, N.graph.legs (ci ⟨d, mem_univ d⟩) top =
      (cond top (T.above d) (T.below d)).map fun ρ => (ri ⟨ρ, mem_univ ρ⟩, !top) := fun d top => by
    rw [(P.drawnNetwork_coupon kind 0 one_pos hD _ hU _ _ ⟨d, mem_univ d⟩).2.2.2 top,
      ← P.map_baseLegs ⟨d, mem_univ d⟩ top, List.map_map]
    rfl
  refine ⟨N, Equiv.ofBijective _ hri, Equiv.ofBijective _ hci, fun ρ => ⟨?_, ?_, hrib ρ⟩,
    fun d => ?_⟩
  · exact (P.drawnNetwork_ribbon kind 0 one_pos hD _ hU _ _ ⟨ρ, mem_univ ρ⟩).1.trans
      (funext fun s => congrArg (·, (0 : ℝ)) (hpoint _ _))
  · exact (P.drawnNetwork_ribbon kind 0 one_pos hD _ hU _ _ ⟨ρ, mem_univ ρ⟩).2.1
  obtain ⟨h1, h2, h3, -⟩ := P.drawnNetwork_coupon kind 0 one_pos hD (fun z _ => hpos z) hU
    (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => mem_univ _) ⟨d, mem_univ d⟩
  refine ⟨h1.trans (funext fun q => hpoint _ _), h2, ?_, h3, hlegs d false, hlegs d true⟩
  refine ⟨(T.below d).map (Equiv.ofBijective _ hri), (T.above d).map (Equiv.ofBijective _ hri),
    ⟨(hlegs d false).trans (by rw [List.map_map]; rfl),
      (hlegs d true).trans (by rw [List.map_map]; rfl)⟩, ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact (List.map_congr_left fun ρ _ => hrib ρ).trans ((hbot d).trans (congrArg _ h2.symm))
  · rw [List.map_map]
    exact (List.map_congr_left fun ρ _ => hrib ρ).trans ((htop d).trans (congrArg _ h2.symm))
  · exact h3.trans ((hmor d).trans (congrArg _ h2.symm))

end FieldTheoryResults.RTDefect

end

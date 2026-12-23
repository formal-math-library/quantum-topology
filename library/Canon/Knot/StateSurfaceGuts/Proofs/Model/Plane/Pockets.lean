/-
Loops off the surface, the tubes and the body of a level.
-/
import Canon.Knot.StateSurface.Proofs.FibreRegions
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Label
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Loops
import Canon.Lemmas.Knot.SphereBridge

/-!
# The pockets under the bands

In the sphere less the cans and bands a loop which avoids the tubes of the undercrossing arcs and
the body of a level goes below the plane only into the layer between the plane and the body, where
the white face seen is locally constant, and far out. So each excursion below comes back through
the face by which it left, and the loop is null-homotopic.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.isCompact_underBody`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.mk_eq_refl_of_isRoom`
-/

open Real Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The tubes are compact. -/
theorem isCompact_plugs (r : ℝ) : IsCompact (X.plugs r) := by
  have e : X.plugs r = ⋃ x, (fun a : ℝ × ℂ => X.sectionPoint (1 / 4) x a.1 a.2) ''
      (Icc (-(1 / 2)) (1 / 2) ×ˢ closedBall (-1) r) := by
    ext P
    simp only [plugs, mem_ofPred, mem_iUnion, mem_image, mem_prod, Prod.exists, mem_Icc,
      mem_closedBall, dist_eq_norm, sub_neg_eq_add, abs_le]
    constructor
    · rintro ⟨x, p, ζ, hp, hζ, rfl⟩
      exact ⟨x, p, ζ, ⟨hp, hζ⟩, rfl⟩
    · rintro ⟨x, p, ζ, ⟨hp, hζ⟩, rfl⟩
      exact ⟨x, p, ζ, hp, hζ, rfl⟩
  rw [e]
  refine isCompact_iUnion fun x => (isCompact_Icc.prod (isCompact_closedBall _ _)).image ?_
  have hm : Continuous fun a : ℝ × ℂ => a.2 * ⟨a.1, 1 / 4 * profile a.1⟩ := by
    have := contDiff_profile.continuous
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  unfold sectionPoint
  have := contDiff_profile.continuous
  exact liftHomeo.continuous.comp (((X.continuous_box x).comp (by fun_prop)).prodMk
    (Complex.continuous_im.comp hm))

/-- The body of a level is compact. -/
theorem isCompact_underBody (r R s : ℝ) : IsCompact (X.underBody r R s) := by
  refine IsCompact.union ?_ (isCompact_iUnion fun x => ?_)
  · convert (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + s)).prod
      (isCompact_Icc (a := -(R + s)) (b := SkeinStructure.Guts.BoxLeaf.floor (2 + s)))).image
      liftHomeo.continuous) using 1
    ext P
    simp only [mem_ofPred, mem_image, mem_prod, Prod.exists, mem_closedBall, dist_zero_right,
      mem_Icc]
    exact ⟨fun ⟨q, z, e, h1, h2, h3⟩ => ⟨q, z, ⟨h1, h2, h3⟩, e.symm⟩,
      fun ⟨q, z, ⟨h1, h2, h3⟩, e⟩ => ⟨q, z, e.symm, h1, h2, h3⟩⟩
  · convert ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := -(2 + s))
      (b := 2 + s)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2)))).image
      ((liftHomeo.continuous.comp (((X.continuous_boxPlane x).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))).comp
        (continuous_point isHeight_bandProfile r)) using 1
    ext P
    simp only [mem_image, mem_ofPred, mem_prod, Prod.exists, Function.comp_apply]
    constructor
    · rintro ⟨a, b, c, ⟨p, hp, t, ht, l, hl, e⟩, rfl⟩
      exact ⟨p, t, l, ⟨hp, ht, hl⟩, by rw [← e]; rfl⟩
    · rintro ⟨p, t, l, ⟨hp, ht, hl⟩, rfl⟩
      exact ⟨_, _, _, ⟨p, hp, t, ht, l, hl, rfl⟩, rfl⟩

namespace StateDiscs

variable {X} (S : X.StateDiscs) {r R s : ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Loops off the tubes and the body die off the surface.** -/
theorem mk_eq_refl_of_isRoom (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hs : s ∈ Icc (-1 : ℝ) 1)
    {a : ↥(Knot.stereoInv '' S.canSurface (1 / 4) one_pos)ᶜ} (γ : Path a a)
    (hγ : ∀ t, (γ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ Knot.stereoInv ''
      (S.canSurface (1 / 4) one_pos ∪ X.underBody r R s ∪ X.plugs r)) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl a := by
  classical
  set F := S.canSurface (1 / 4) one_pos with hFdef
  have hFc : IsCompact F := S.isCompact_canSurface one_pos
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace ↥(Knot.stereoInv '' F)ᶜ :=
    (hFc.image Knot.continuous_stereoInv).isClosed.isOpen_compl.locallyPathConnectedSpace
  set W := Knot.stereoInv '' (F ∪ X.underBody r R s ∪ X.plugs r)
  set Z : Set ↥(Knot.stereoInv '' F)ᶜ := {y | (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ W}
  have hZ : IsOpen Z :=
    ((((hFc.union (X.isCompact_underBody r R s)).union (X.isCompact_plugs r)).image
      Knot.continuous_stereoInv).isClosed.isOpen_compl).preimage continuous_subtype_val
  let proj : ↥(Knot.stereoInv '' F)ᶜ → EuclideanSpace ℝ (Fin 3) := fun y => Knot.stereoProj y
  let ℓ : ↥(Knot.stereoInv '' F)ᶜ → Set (EuclideanSpace ℝ (Fin 2)) := fun y =>
    S.pocketLabel r R s (proj y)
  let ν : ↥(Knot.stereoInv '' F)ᶜ → Set (EuclideanSpace ℝ (Fin 2)) := fun y =>
    if (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.spherePole then S.outerFace R
    else S.planeFace (vertProj (proj y))
  -- every point but the pole is the image of its projection
  have hcases : ∀ y : ↥(Knot.stereoInv '' F)ᶜ,
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.spherePole ∨
        ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (proj y) ∧
          (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ Knot.spherePole) := fun y => by
    refine (em _).imp id fun h => ⟨?_, h⟩
    obtain ⟨P, hP⟩ : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv_eq_compl_pole]
      exact h
    rw [show proj y = P by simp only [proj, ← hP, Knot.stereoProj_stereoInv], hP]
  have hpole : (Knot.spherePole : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by simp [Knot.spherePole]
  -- eventual facts pulled back from space
  have hpull : ∀ {p : EuclideanSpace ℝ (Fin 3) → Prop} {y : ↥(Knot.stereoInv '' F)ᶜ},
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (proj y) →
      (∀ᶠ P in 𝓝 (proj y), p P) → ∀ᶠ y' in 𝓝 y, p (proj y') := fun {p y} hy h => by
    have h' : ∀ᶠ v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in
        𝓝 (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        p (Knot.stereoProj (v : EuclideanSpace ℝ (Fin 4))) := by
      rw [hy, ← Knot.isOpenEmbedding_stereoInv.map_nhds_eq, eventually_map]
      simpa only [Knot.stereoProj_stereoInv] using h
    exact continuous_subtype_val.continuousAt.eventually h'
  have hheight : ∀ {y : ↥(Knot.stereoInv '' F)ᶜ}, y ∈ (planarSplit hF).lower →
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (proj y) ∧ proj y 2 < 0 :=
    fun {y} hy => by
      have hy' : (y : EuclideanSpace ℝ (Fin 4)) 2 < 0 := hy
      rcases hcases y with h | ⟨h, -⟩
      · rw [h, hpole] at hy'
        exact absurd hy' (lt_irrefl 0)
      refine ⟨h, lt_of_not_ge fun h0 => hy'.not_ge ?_⟩
      rw [h, stereoInv_apply_two]
      exact div_nonneg (by linarith) (by positivity)
  have hplane : ∀ {y : ↥(Knot.stereoInv '' F)ᶜ}, y ∈ (planarSplit hF).white →
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ Knot.spherePole →
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (lift (vertProj (proj y)) 0) ∧
        proj y = lift (vertProj (proj y)) 0 ∧ vertProj (proj y) ∉ S.planeTrace :=
      fun {y} hy hne => by
    obtain ⟨h, -⟩ := (hcases y).resolve_left hne
    have h0 : proj y 2 = 0 := by
      have h2 := (mem_white_planarSplit_iff hF).1 hy
      rw [h, stereoInv_apply_two, div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · linarith
      · nlinarith [sq_nonneg ‖proj y‖]
    have hl : lift (vertProj (proj y)) (proj y 2) = proj y := liftHomeo.apply_symm_apply _
    rw [h0] at hl
    refine ⟨by rw [hl]; exact h, hl.symm, fun ht => y.2 ⟨_, ht, ?_⟩⟩
    rw [hl]
    exact h.symm
  obtain ⟨u, hu⟩ := (planarSplit hF).isSimplyConnected_upper.isPathConnected.nonempty
  refine PlanarSplit.mk_eq_refl_of_label (T := planarSplit hF) (Z := Z) (ℓ := ℓ) (ν := ν) hu hZ
    ?_ ?_ ?_ γ hγ
  · rintro y ⟨hyZ, hy⟩
    obtain ⟨h, hneg⟩ := hheight hy
    exact hpull (p := fun P => S.pocketLabel r R s P = S.pocketLabel r R s (proj y)) h
      (S.eventually_pocketLabel hr hR hs hneg fun hm => hyZ ⟨_, hm, h.symm⟩)
  · rintro y ⟨hyZ, hy⟩
    by_cases hp : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.spherePole
    · have hB : IsClosed (Knot.stereoInv '' closedBall 0 (2 * R + 4)) :=
        ((isCompact_closedBall _ _).image Knot.continuous_stereoInv).isClosed
      have hn : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
          Knot.stereoInv '' closedBall 0 (2 * R + 4) := by
        rintro ⟨P, -, e⟩
        have := Knot.range_stereoInv_eq_compl_pole ▸ mem_range_self P
        exact this (e.trans hp)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hB.isOpen_compl.mem_nhds hn)] with y' h' hlow
      obtain ⟨h, hneg⟩ := hheight hlow
      simp only [ℓ, ν, if_pos hp]
      refine S.pocketLabel_of_far hR hs (not_and_or.1 ?_ |>.imp not_le.1 not_le.1)
      rintro ⟨h1, h2⟩
      refine h' ⟨proj y', mem_closedBall_zero_iff.2 ?_, h.symm⟩
      have hsq : ‖proj y'‖ ^ 2 = ‖vertProj (proj y')‖ ^ 2 + proj y' 2 ^ 2 := by
        rw [Knot.norm_sq_eq_sum_three, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_two, vertProj]
      have h3 : proj y' 2 ^ 2 ≤ (R + s) ^ 2 := by nlinarith
      have h4 : ‖vertProj (proj y')‖ ^ 2 ≤ (R + s) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [norm_nonneg (proj y'), hR.1, hs.1, hs.2]
    · obtain ⟨h, he, ht⟩ := hplane hy hp
      have hev := S.eventually_pocketLabel_white (R := R) hr hs ht
      rw [← he] at hev
      filter_upwards [hpull ((hcases y).resolve_left hp).1 hev] with y' h' _
      simp only [ℓ, ν, if_neg hp]
      exact h'
  -- white points with one face are in one component
  have hlift : ∀ q, q ∉ S.planeTrace →
      Knot.stereoInv (lift q 0) ∈ (Knot.stereoInv '' F)ᶜ := fun q hq ⟨P, hP, e⟩ =>
    hq (show lift q 0 ∈ F from Knot.stereoInv_injective e ▸ hP)
  have hcomp : ∀ q (hq : q ∉ S.planeTrace), ∀ y ∈ (planarSplit hF).white, ν y = S.planeFace q →
      y ∈ connectedComponentIn (planarSplit hF).white ⟨_, hlift q hq⟩ := by
    intro q hq y hy hν
    let e : ↥(S.planeFace q) → ↥(Knot.stereoInv '' F)ᶜ := fun v =>
      ⟨Knot.stereoInv (lift v 0), hlift v (connectedComponentIn_subset _ _ v.2)⟩
    have he : Continuous e := Continuous.subtype_mk (Knot.continuous_stereoInv.comp
      (liftHomeo.continuous.comp (continuous_subtype_val.prodMk continuous_const))) _
    have : PreconnectedSpace ↥(S.planeFace q) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hcl : y ∈ closure (range e) := by
      by_cases hp : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.spherePole
      · simp only [ν, if_pos hp] at hν
        rw [closure_subtype]
        refine mem_closure_iff.2 fun V hV hyV => ?_
        obtain ⟨M, hM⟩ := (Knot.isOpenEmbedding_stereoInv.isEmbedding.isCompact_iff.2
          (show IsCompact (Knot.stereoInv '' (Knot.stereoInv ⁻¹' Vᶜ)) by
            rw [image_preimage_eq_of_subset (by
              rw [Knot.range_stereoInv_eq_compl_pole]
              exact fun v hv (h : v = Knot.spherePole) => hv (h ▸ hp ▸ hyV))]
            exact hV.isClosed_compl.isCompact)).isBounded.subset_closedBall 0
        set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (max M R + 1)
        have hv : R - 1 < ‖v‖ ∧ M < ‖v‖ := by
          have hn : ‖v‖ = |max M R + 1| := by simp [v, PiLp.norm_single]
          rw [hn]
          constructor <;> linarith [le_abs_self (max M R + 1), le_max_left M R, le_max_right M R]
        have hvK : v ∈ S.planeFace q := by
          rw [← hν, ← (S.planeFace_of_far hR hv.1).1]
          refine mem_connectedComponentIn fun h => ?_
          have := hR.2.1 h
          rw [mem_closedBall, dist_zero_right] at this
          linarith [hv.1]
        refine ⟨Knot.stereoInv (lift v 0), by_contra fun hn => ?_, _, ⟨⟨v, hvK⟩, rfl⟩, rfl⟩
        have := hM (a := lift v 0) hn
        rw [mem_closedBall, dist_zero_right] at this
        have h2 : ‖lift v 0‖ = ‖v‖ := by
          simp [EuclideanSpace.norm_eq, lift, Fin.sum_univ_three, Fin.sum_univ_two]
        linarith [hv.2]
      · obtain ⟨h, -, ht⟩ := hplane hy hp
        simp only [ν, if_neg hp] at hν
        refine subset_closure ⟨⟨vertProj (proj y), hν ▸ mem_connectedComponentIn ht⟩, ?_⟩
        exact Subtype.ext h.symm
    have hw : range e ⊆ (planarSplit hF).white := by
      rintro _ ⟨v, rfl⟩
      rw [mem_white_planarSplit_iff]
      show (Knot.stereoInv (lift (v : EuclideanSpace ℝ (Fin 2)) 0) : EuclideanSpace ℝ (Fin 4)) 2 = 0
      rw [stereoInv_apply_two]
      simp [lift]
    exact ((isPreconnected_range he).subset_closure (subset_insert y _)
      (insert_subset hcl subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ ⟨⟨q, mem_connectedComponentIn hq⟩, rfl⟩)
      (insert_subset hy hw) (mem_insert y _)
  rintro y ⟨-, hy⟩ y' ⟨-, hy'⟩ hνν
  obtain ⟨q, hq, hνy⟩ : ∃ q, q ∉ S.planeTrace ∧ ν y = S.planeFace q := by
    by_cases hp : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.spherePole
    · refine ⟨EuclideanSpace.single 0 (R + 2), fun h => ?_, by simp only [ν, if_pos hp]; rfl⟩
      have := hR.2.1 h
      rw [mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs] at this
      linarith [le_abs_self (R + 2)]
    · exact ⟨_, (hplane hy hp).2.2, by simp only [ν, if_neg hp]⟩
  rw [← connectedComponentIn_eq (hcomp q hq y hy hνy)]
  exact hcomp q hq y' hy' (hνν.symm.trans hνy)

end StateDiscs

end SkeinStructure.StateSurface.BoxSystem

end

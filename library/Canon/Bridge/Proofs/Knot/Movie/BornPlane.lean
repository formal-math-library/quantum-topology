/-
The plane picture of the birth of a circle between frames.
-/
import Canon.Bridge.Proofs.Knot.Movie.CircleTracks
import Canon.Bridge.Proofs.Knot.Movie.IsotopyPlane
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# The plane picture of a birth

At a birth the components of the first link are components of the last one, run through in the
same direction, and the last link has one component more, over a round circle in a disc that the
first diagram misses.

## Main results

* `Knot.Frame.sameParam_slot_of_link_eq`: darts in the same slot of one crossing.
* `Knot.IsBirthStep.exists_planeData`: the components and the circle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter Function Diagram

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- If the components of one frame are components of another, then at a crossing at one place a
slot of the first frame is at the parameter of the same slot of the second. -/
theorem Frame.sameParam_slot_of_link_eq {eC : Fin F.n → Fin G.n} (heC : Injective eC)
    {φ : Fin F.n → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    (hlink : ∀ i t, G.link (eC i) (φ i t) = F.link i t) {k : Fin X.1.numCrossings}
    {k' : Fin Y.1.numCrossings}
    (hk : G.toDrawing.crossingPoint k' = F.toDrawing.crossingPoint k) (a : Fin 4) :
    SameParam (G.comp (Y.1.slotDart Y.2 (k', a))) (eC (F.comp (X.1.slotDart X.2 (k, a))))
      (G.par (Y.1.slotDart Y.2 (k', a)))
      (φ (F.comp (X.1.slotDart X.2 (k, a))) (F.par (X.1.slotDart X.2 (k, a)))) := by
  set d := X.1.slotDart X.2 (k, a) with hd
  set d' := Y.1.slotDart Y.2 (k', a) with hd'
  have hov : Y.1.isOver d' = X.1.isOver d := by rw [hd, hd', PD.isOver_slotDart, PD.isOver_slotDart]
  have hdiag : ∀ i t, G.diagram (eC i) (φ i t) = F.diagram i t := fun i t => by
    rw [G.isProjectionOf.1, F.isProjectionOf.1, hlink]
  have hP : coordPairL (G.diagram (G.comp d') (G.par d')) =
      coordPairL (F.diagram (F.comp d) (F.par d)) :=
    (G.crossingPoint_toDrawing d').symm.trans (hk.trans (F.crossingPoint_toDrawing d))
  have hrot : F.diagram (F.comp d) (F.par d) =
      F.diagram (F.comp (X.1.rot d)) (F.par (X.1.rot d)) := coordPairL_injective
    ((F.crossingPoint_toDrawing d).symm.trans (F.crossingPoint_toDrawing (X.1.rot d)))
  have hne : ¬ SameParam (eC (F.comp d)) (eC (F.comp (X.1.rot d)))
      (φ (F.comp d) (F.par d)) (φ (F.comp (X.1.rot d)) (F.par (X.1.rot d))) := fun h =>
    F.not_sameParam_par_rot d ((sameParam_reparam_iff hφ).1 ⟨heC h.1, h.2⟩)
  rcases G.sameParam_or_of_diagram_eq d'
    ((coordPairL_injective hP).trans (hdiag _ _).symm) with h | h
  · exact h
  exfalso
  rcases G.sameParam_or_of_diagram_eq d'
    (((coordPairL_injective hP).trans hrot).trans (hdiag _ _).symm) with h' | h'
  swap
  · exact hne (h.symm.trans h')
  have hp : ∀ {i j : Fin G.n} {u v : ℝ}, SameParam i j u v → G.link i u = G.link j v := by
    rintro i j u v ⟨rfl, m, hm⟩
    exact G.link.apply_eq_of_angle_eq i (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2
      ⟨m, by linear_combination hm⟩)
  have hlow : G.link (G.comp d') (G.par d') 2 <
      G.link (G.comp (Y.1.rot d')) (G.par (Y.1.rot d')) 2 ↔ X.1.isOver d = true := by
    rw [hp h, hp h', hlink, hlink]
    exact F.height_par_lt_iff d
  rw [G.height_lt_par_rot_iff, hov] at hlow
  cases ho : X.1.isOver d <;> simp [ho] at hlow

/-- **The plane picture of a birth.**  The components of the first link are components of the
last, run through the same way; the first diagram misses a disc, and the one further component of
the last link is drawn on a circle in it. -/
theorem IsBirthStep.exists_planeData (h : IsBirthStep F G E s) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (R r : ℝ) (eC : Fin F.n → Fin G.n) (j₀ : Fin G.n)
      (φ : Fin F.n → ℝ → ℝ),
      0 < R ∧ R < r ∧ (∀ i θ, r < ‖F.diagram i θ - c‖) ∧ Injective eC ∧
      (∀ i, IsCircleReparam (φ i)) ∧ (∀ i t, G.link (eC i) (φ i t) = F.link i t) ∧
      (∀ j, j = j₀ ∨ j ∈ range eC) ∧ range (G.diagram j₀) = Metric.sphere c R := by
  classical
  obtain ⟨-, hsub⟩ := h.restsOver
  obtain ⟨c, r, a, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := h
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set V := vertCylinder (Metric.closedBall c r)
  -- the first link misses the cylinder
  have hmiss : ∀ x ∈ F.link.carrier, x ∉ V := fun x hx hV => by
    have h0 := ((hin 0 h00 x hV).1 ((mem_image_zero_iff E x).1 (by
      rwa [F.link.image_toPeriodOne]))).2
    linarith [sq_nonneg ‖Diagram.vertProj x - c‖, (hρ 0 h00).1 hτ0]
  have hfar : ∀ i θ, r < ‖F.diagram i θ - c‖ := fun i θ => by
    have hx := hmiss (F.link i θ) (mem_iUnion.2 ⟨i, θ, rfl⟩)
    rw [F.isProjectionOf.1]
    simpa [V, vertCylinder, dist_eq_norm] using hx
  obtain ⟨hρ0, hρr⟩ := (hρ 1 h01).2 hτ1
  set R := √(ρ 1)
  have hR : 0 < R := Real.sqrt_pos.2 hρ0
  have hRr : R < r := (Real.sqrt_lt' hr).2 hρr
  -- the last link
  set K := F.link.toPeriodOne
  set K' := G.link.toPeriodOne
  let lift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z 0, z 1, a]
  have hliftc : Continuous lift := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · exact continuous_const)
  have hproj : ∀ z, Diagram.vertProj (lift z) = z := fun z => by
    ext k; fin_cases k <;> simp [lift, Diagram.vertProj]
  set C := lift '' Metric.sphere c R
  have hG : ∀ x, x ∈ K'.image ↔ x ∈ F.link.carrier ∨ x ∈ C := fun x => by
    rw [mem_image_one_iff E]
    by_cases hx : x ∈ V
    · rw [hin 1 h01 x hx]
      refine ⟨fun ⟨h2, hn⟩ => .inr ⟨Diagram.vertProj x, ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hn]
      · ext k; fin_cases k <;> simp [lift, Diagram.vertProj, h2]
      · rintro (hF | ⟨z, hz, rfl⟩)
        · exact absurd hx (hmiss x hF)
        · rw [hproj, Metric.mem_sphere, dist_eq_norm] at *
          exact ⟨rfl, by rw [hz, Real.sq_sqrt hρ0.le]⟩
    · rw [hout 1 h01 x hx, iff_self_or]
      rintro ⟨z, hz, rfl⟩
      refine absurd ?_ hx
      show Diagram.vertProj (lift z) ∈ Metric.closedBall c r
      rw [hproj]
      exact Metric.mem_closedBall.2 ((Metric.mem_sphere.1 hz).le.trans hRr.le)
  -- the components of the first link, with their directions
  have hcomp : ∀ i : Fin F.n, ∃ (j : Fin G.n) (g : Canon.CircleReparam),
      ∀ t, K.curve i t = K'.curve j (g.toFun t) := fun i => by
    obtain ⟨j, hj⟩ := Canon.Link.exists_range_subset_of_image_subset hsub i
    obtain ⟨b, g, hg⟩ := Canon.exists_circleReparam (K.smooth i) (K'.smooth j) (K.periodic i)
      (K'.periodic j) (K.deriv_ne_zero i) (K'.deriv_ne_zero j)
      (fun u v e => (K.eq_imp i i u v e).2) (fun u v e => (K'.eq_imp _ _ u v e).2) hj
    refine ⟨j, g, ?_⟩
    cases b
    · exact hg
    exfalso
    have hg0 : K'.curve j (g.toFun 0) = K.curve i 0 := by simpa using (hg 0).symm
    have hP : K.curve i 0 ∉ V := hmiss _ (mem_iUnion.2 ⟨i, _, rfl⟩)
    have hV : IsClosed V := Metric.isClosed_closedBall.preimage (by
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        fin_cases k <;> exact (PiLp.continuous_apply 2 _ _)))
    have hray := E.toSlab.sameRay_deriv_of_still (i := i) (j := j) hg0 <| by
      filter_upwards [hV.isOpen_compl.mem_nhds hP] with y hy t ht
      rw [mem_toSlab_iff E ht, F.link.image_toPeriodOne]
      exact hout t ht y hy
    have hd := ((K'.smooth j).differentiable (by simp) (g.toFun 0)).hasDerivAt.scomp (0 : ℝ)
      (g.differentiable 0).hasDerivAt
    have hfun : K'.curve j ∘ g.toFun = fun t => K.curve i (-t) := funext fun t => by
      simpa using (hg t).symm
    rw [hfun] at hd
    have hd' : -deriv (K.curve i) 0 = deriv g.toFun 0 • deriv (K'.curve j) (g.toFun 0) := by
      rw [← hd.deriv, deriv_comp_neg, neg_zero]
    obtain ⟨k, hk, e⟩ := hray.exists_pos_left (K.deriv_ne_zero i 0) (K'.deriv_ne_zero j _)
    rw [← e, smul_smul] at hd'
    have h2 : (deriv g.toFun 0 * k + 1) • deriv (K.curve i) 0 = 0 := by
      rw [add_smul, one_smul, ← hd', neg_add_cancel]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · nlinarith [mul_pos (g.deriv_pos 0) hk]
    · exact K.deriv_ne_zero i 0 h3
  choose eC g hg using hcomp
  let φ : Fin F.n → ℝ → ℝ := fun i t => 2 * π * (g i).toFun (t / (2 * π))
  have hπ : (2 : ℝ) * π ≠ 0 := by positivity
  have hφ : ∀ i, IsCircleReparam (φ i) := fun i => by
    refine ⟨contDiff_const.mul ((g i).smooth.comp (contDiff_id.div_const _)), fun t => ?_,
      fun t => ?_⟩
    · show 2 * π * (g i).toFun ((t + 2 * π) / (2 * π)) = _
      rw [add_div, div_self hπ, (g i).map_add_one, mul_add, mul_one]
    · have h1 := ((((g i).differentiable (t / (2 * π))).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const (2 * π))).const_mul (2 * π)).deriv
      refine (lt_of_lt_of_eq ?_ h1.symm)
      have := (g i).deriv_pos (t / (2 * π))
      positivity
  have hlink : ∀ i t, G.link (eC i) (φ i t) = F.link i t := fun i t => by
    have h1 : F.link i (2 * π * (t / (2 * π))) = G.link (eC i) (φ i t) := hg i (t / (2 * π))
    rw [mul_div_cancel₀ _ hπ] at h1
    exact h1.symm
  have hinj : Injective eC := fun i i' e => by
    obtain ⟨u, hu⟩ := (hφ i).surjective (φ i' 0)
    exact (F.link.injective (i := i) (j := i') (s := u) (t := 0) (by
      rw [← hlink i u, ← hlink i' 0, hu, e])).1
  have hrange : ∀ (i : Fin F.n) (j : Fin G.n) (t : ℝ),
      G.link j t ∈ range (F.link i) → j = eC i := by
    rintro i j t ⟨u, hu⟩
    exact (G.link.injective (i := j) (j := eC i) (s := t) (t := φ i u)
      (hu.symm.trans (hlink i u).symm)).1
  -- the further component
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin G.n, C ⊆ range (K'.curve j) := K'.exists_subset_range (A := C)
    ((isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) c R).image _ hliftc.continuousOn)
    ((NormedSpace.sphere_nonempty.2 hR.le).image _) (fun x hx => (hG x).2 (.inr hx))
  have hnot : ∀ i, eC i ≠ j₀ := fun i e => by
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty.2 hR.le : (Metric.sphere c R).Nonempty)
    obtain ⟨t, ht⟩ := hj₀ ⟨z, hz, rfl⟩
    obtain ⟨u, hu⟩ := (hφ i).surjective (2 * π * t)
    have hF : F.link i u = lift z := by
      rw [← hlink, hu, e]
      exact ht
    have hlt := hfar i u
    rw [F.isProjectionOf.1, hF, hproj, ← dist_eq_norm, Metric.mem_sphere.1 hz] at hlt
    exact hlt.not_gt hRr
  have hsplit : ∀ j t, G.link j t ∈ C ∨ j ∈ range eC := fun j t => by
    rcases (hG (G.link j t)).1 (by
      rw [G.link.image_toPeriodOne]; exact mem_iUnion.2 ⟨j, t, rfl⟩) with hF | hC
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hF
      exact .inr ⟨i, (hrange i j t hi).symm⟩
    · exact .inl hC
  have hall : ∀ j, j = j₀ ∨ j ∈ range eC := fun j => by
    refine (hsplit j 0).imp_left fun hC => ?_
    obtain ⟨t, ht⟩ := hj₀ hC
    exact (G.link.injective (i := j₀) (j := j) (s := 2 * π * t) (t := 0) ht).1.symm
  refine ⟨c, R, r, eC, j₀, φ, hR, hRr, hfar, hinj, hφ, hlink, hall, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [G.isProjectionOf.1]
    rcases hsplit j₀ t with ⟨z, hz, hzt⟩ | ⟨i, hi⟩
    · rwa [← hzt, hproj]
    · exact absurd hi (hnot i)
  · intro z hz
    obtain ⟨t, ht⟩ := hj₀ ⟨z, hz, rfl⟩
    refine ⟨2 * π * t, ?_⟩
    rw [G.isProjectionOf.1, ← hproj z]
    exact congrArg _ ht

end Knot

end

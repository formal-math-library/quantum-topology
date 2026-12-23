/-
The band and the rays at a pushed boundary point.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BoundaryChart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Content
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Inside
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Ring
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Overlap

/-!
# Boundary points: band and crossings

Preparations for the contents of boundary discs: what lies near a pushed boundary point, what the
band of a fringe holds over a disc, and where the rays cross the horizontal sides of
thin rectangles in the coordinates at the point.

## Main results

* `DefectTQFT.FRS.Model.collarRing_reach`: over a disc away from the rings the fringe is band.
* `DefectTQFT.FRS.IsFringe.exists_nhds_push`: near a pushed boundary point.
* `DefectTQFT.FRS.IsFringe.sameAt_of_band`: curves up the collar line agree with the given network.
* `DefectTQFT.FRS.IsBoundaryChart.exists_crossing`: the crossings.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc)

/-! ### Rectangles -/

section Rectangle

variable {a b c d : ℝ}

theorem affineSquare_rectangle (a b c d : ℝ) (q : ℝ × ℝ) :
    affineSquare !₂[a, c] !₂[b - a, 0] !₂[0, d - c] q 0 = a + q.1 * (b - a) ∧
      affineSquare !₂[a, c] !₂[b - a, 0] !₂[0, d - c] q 1 = c + q.2 * (d - c) := by
  constructor <;> simp [affineSquare]

/-- The square of a rectangle. -/
theorem image_rectangle (hab : a < b) (hcd : c < d) :
    affineSquare !₂[a, c] !₂[b - a, 0] !₂[0, d - c] '' unitSquare =
      {z | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d} := by
  ext z
  refine ⟨?_, fun ⟨h0, h1⟩ => ⟨((z 0 - a) / (b - a), (z 1 - c) / (d - c)), ⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨q, ⟨hx, hy⟩, rfl⟩
    obtain ⟨e0, e1⟩ := affineSquare_rectangle a b c d q
    simp only [mem_ofPred_eq, e0, e1, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  · exact ⟨div_nonneg (by linarith [h0.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [h0.2])⟩
  · exact ⟨div_nonneg (by linarith [h1.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [h1.2])⟩
  · obtain ⟨e0, e1⟩ := affineSquare_rectangle a b c d ((z 0 - a) / (b - a), (z 1 - c) / (d - c))
    have h2 : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have h3 : d - c ≠ 0 := (sub_pos.2 hcd).ne'
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨e0.trans ?_, e1.trans ?_⟩) <;> field_simp <;> ring

/-- A rectangle is left through its upper side upwards, through its lower side downwards. -/
theorem leavesSide_rectangle (hab : a < b) (hcd : c < d) {top : Bool} {w : Plane}
    (hw : 0 < outward top * w 1) : LeavesSide !₂[b - a, 0] !₂[0, d - c] top w := by
  have h2 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h3 : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  refine ⟨w 0 / (b - a), outward top * w 1 / (d - c), div_pos hw (sub_pos.2 hcd), ?_⟩
  ext i
  fin_cases i <;> cases top <;> simp [outward] <;> field_simp

end Rectangle

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {ε : ℝ} {K₁ : Network X}

/-- A collar ring point over a disc away from the rings is in the band. -/
theorem Model.collarRing_reach (hK₁ : IsFringe P K₁ ε) {W : Disc X.carrier}
    (hfar : ∀ b, Disjoint (P.push '' W.carrier) (P.ring b (Iic ((P.zone b).radius + 2 * ε))))
    {x : X.carrier} (hx : x ∈ P.collarRing ε) (hr : x ∈ P.reach W.carrier) :
    P.depth x ≤ 1 / 2 + 2 * ε ∧ P.depth x < 1 ∧ P.proj x ∈ W.carrier := by
  have hsmall := hK₁.small
  have hε := hK₁.pos
  have key : P.depth x < 1 / 2 + 2 * ε := by
    by_contra hge
    rw [not_lt] at hge
    have hring : ∃ b, x ∈ P.ring b (Iic ((P.zone b).radius + 2 * ε)) := by
      rcases hx.1 with (h | h) | (h | h)
      · exact absurd (show P.depth x < 1 / 2 + ε from h) (by linarith)
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        exact ⟨b, P.ring_mono (fun ρ (hρ : ρ < _) => show ρ ≤ _ by linarith) hb⟩
      · exact absurd h.2 (not_lt.2 hge)
      · obtain ⟨b, hb⟩ := mem_iUnion.1 h
        exact ⟨b, P.ring_mono (fun ρ hρ => hρ.2.le) hb⟩
    obtain ⟨b, hb⟩ := hring
    rcases hr with hp | ⟨-, h1, -⟩
    · exact disjoint_left.1 (hfar b) hp hb
    · have := (hK₁.deep b hb).1
      simp only [mem_ofPred_eq] at this
      linarith
  refine ⟨key.le, by linarith, ?_⟩
  rcases hr with ⟨y, -, rfl⟩ | h
  · linarith [P.one_le_depth_push y]
  · exact h.2.2

omit [RightRigidCategory C] in
/-- A point of a star is its centre or lies on a ray. -/
theorem exists_rayCurve_of_mem {G : Set X.carrier} {W : Disc X.carrier} {n : ℕ}
    {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G W θ) {y : X.carrier} (hG : y ∈ G) (hW : y ∈ W.carrier) :
    y = W.centrePt ∨ ∃ j, ∃ ρ ∈ Ioc 0 W.radius, y = W.rayCurve θ j ρ := by
  have hy : y = W.coord.symm (W.coord y) :=
    (W.coord.left_inv (by rw [W.coord_source]; exact hW.1)).symm
  rcases mem_insert_iff.1 ((h.mem_iff hW).1 hG) with hc | hc
  · exact Or.inl (by rw [hy, hc]; rfl)
  obtain ⟨j, ρ, hρ, e⟩ := mem_iUnion.1 hc
  rcases hρ.1.eq_or_lt with h0 | h0
  · refine Or.inl ?_
    rw [hy, ← e, ← h0]
    simp [Net.polar, Disc.centrePt]
  · exact Or.inr ⟨j, ρ, ⟨h0, hρ.2⟩, by rw [hy, ← e]; rfl⟩

/-- **Near a pushed boundary point** away from the rings one is outside the fringe, deeper than
its band, and pushes come from near the point. -/
theorem IsFringe.exists_nhds_push (hK₁ : IsFringe P K₁ ε) {q : X.carrier}
    (hq : q ∈ (𝓡∂ 2).boundary X.carrier)
    (hfar : ∀ b, P.push q ∉ P.ring b (Iic ((P.zone b).radius + 2 * ε))) {N : Set X.carrier}
    (hN : N ∈ 𝓝 q) :
    ∃ O ∈ 𝓝 (P.push q), ∀ x ∈ O, 1 / 2 + 2 * ε < P.depth x ∧ x ∉ closure (P.inside ε) ∧
      (∀ b, x ∉ P.ring b (Iic ((P.zone b).radius + 2 * ε))) ∧
      ∀ y, P.push y = x → y ∈ N := by
  obtain ⟨N', hN'N, hN', hqN⟩ := mem_nhds_iff.1 hN
  have hsmall := hK₁.small
  have hε := hK₁.pos
  refine ⟨{x | 1 / 2 + 2 * ε < P.depth x} ∩
    (⋃ b, P.ring b (Iic ((P.zone b).radius + 2 * ε)))ᶜ ∩ (P.push '' N'ᶜ)ᶜ, ?_, ?_⟩
  · refine IsOpen.mem_nhds (((isOpen_lt continuous_const P.continuous_depth).inter ?_).inter ?_)
      ⟨⟨?_, ?_⟩, ?_⟩
    · exact (isClosed_iUnion_of_finite fun b =>
        (P.isCompact_ring_Iic (hK₁.target b)).isClosed).isOpen_compl
    · exact (P.isClosedEmbedding_push.isClosedMap _ hN'.isClosed_compl).isOpen_compl
    · show _ < P.depth (P.push q)
      rw [(P.push_boundary q hq).1]
      linarith
    · rw [mem_compl_iff, mem_iUnion]
      rintro ⟨b, hb⟩
      exact hfar b hb
    · rintro ⟨y, hy, e⟩
      exact hy (P.injective_push e ▸ hqN)
  rintro x ⟨⟨hd, hr⟩, hn⟩
  replace hd : 1 / 2 + 2 * ε < P.depth x := hd
  have hr' : ∀ b, x ∉ P.ring b (Iic ((P.zone b).radius + 2 * ε)) := fun b hb =>
    hr (mem_iUnion.2 ⟨b, hb⟩)
  refine ⟨hd, fun hcl => ?_, hr', fun y e => hN'N (by_contra fun hy => hn ⟨y, hy, e⟩)⟩
  rcases P.closure_inside_subset hK₁.target_half hcl with h | h
  · linarith [show P.depth x ≤ 1 / 2 + ε from h]
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact hr' b (P.ring_mono (Iic_subset_Iic.2 (by linarith)) hb)

/-- In the band the given network stays over insertions. -/
theorem IsFringe.notMem_trace_of_marks (hK₁ : IsFringe P K₁ ε) {W : Disc X.carrier}
    (hfar : ∀ b, Disjoint (P.push '' W.carrier) (P.ring b (Iic ((P.zone b).radius + 2 * ε))))
    {x : X.carrier} (hx : x ∈ P.collarRing ε) (hr : x ∈ P.reach W.carrier)
    (hmarks : ∀ b, X.bdryPt b ∈ W.carrier → P.proj x ≠ X.bdryPt b) : x ∉ K₁.trace := by
  intro htr
  obtain ⟨hd, -, hW⟩ := P.collarRing_reach hK₁ hfar hx hr
  obtain ⟨b, hb⟩ := hK₁.band x htr hx.2.1 hd
  exact hmarks b (hb ▸ hW) hb

/-- In the band no point of a coupon lies over the boundary only. -/
theorem IsFringe.plaque_depth (hK₁ : IsFringe P K₁ ε) {c : Fin K₁.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (h₁ : 1 / 2 < P.depth (K₁.plaque c q))
    (h₂ : P.depth (K₁.plaque c q) < 1 / 2 + 2 * ε) : False := by
  have hcont : ContinuousWithinAt (fun q => P.depth (K₁.plaque c q)) unitSquare q :=
    P.continuous_depth.continuousAt.comp_continuousWithinAt
      ((K₁.plaque_contMDiffOn c).continuousOn q hq)
  have hev : ∀ᶠ q' in 𝓝[unitSquare] q,
      P.depth (K₁.plaque c q') ∈ Ioo (1 / 2) (1 / 2 + 2 * ε) :=
    hcont.preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds ⟨h₁, h₂⟩)
  obtain ⟨b, hb⟩ := hK₁.band _ (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)) h₁.le h₂.le
  have hd1 : P.depth (K₁.plaque c q) ≤ 1 := by linarith [hK₁.small]
  have hπ : ContinuousWithinAt (fun q => P.proj (K₁.plaque c q)) unitSquare q :=
    (P.continuousAt_proj hd1).comp_continuousWithinAt
      ((K₁.plaque_contMDiffOn c).continuousOn q hq)
  have hne : (range X.bdryPt \ {X.bdryPt b})ᶜ ∈ 𝓝 (P.proj (K₁.plaque c q)) := by
    refine ((finite_range _).sdiff.isClosed.isOpen_compl).mem_nhds ?_
    rw [hb]
    exact fun h => h.2 rfl
  have hconst : ∀ᶠ q' in 𝓝[unitSquare] q, P.proj (K₁.plaque c q') = X.bdryPt b := by
    filter_upwards [hev, hπ.preimage_mem_nhdsWithin hne, self_mem_nhdsWithin] with q' hd hn hq'
    obtain ⟨b', hb'⟩ := hK₁.band _ (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq'⟩))
      hd.1.le hd.2.le
    by_contra hne'
    exact hn ⟨⟨b', hb'.symm⟩, hne'⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  have hg := ((K₁.plaque_contMDiffOn c q hq).mdifferentiableWithinAt (n := ∞)
    (by simp)).hasMFDerivWithinAt
  have hc := (((P.isCollar.2.1 _ hd1).mdifferentiableAt (by simp)).hasMFDerivAt
    ).comp_hasMFDerivWithinAt q hg
  have h0 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (P.proj ∘ K₁.plaque c) unitSquare q 0 := by
    have hcst := hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 2) (X.bdryPt b) unitSquare q
    exact hcst.congr_of_eventuallyEq hconst hb
  have hπ0 : ∀ v : ℝ × ℝ, mfderiv (𝓡∂ 2) (𝓡∂ 2) P.proj (K₁.plaque c q)
      (squareDeriv (K₁.plaque c) q v) = 0 := fun v =>
    congrArg (fun L => L v) (hu.eq hc h0)
  obtain ⟨bs, hbs, -⟩ := K₁.plaque_positive c q hq
  have hinj : ∀ v : ℝ × ℝ, squareDeriv (K₁.plaque c) q v =
      v.1 • squareDeriv (K₁.plaque c) q (1, 0) + v.2 • squareDeriv (K₁.plaque c) q (0, 1) := by
    intro v
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    unfold squareDeriv
    conv_lhs => rw [hv]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  set L := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (K₁.plaque c q)
  set v₁ : TangentSpace (𝓡∂ 2) (K₁.plaque c q) := squareDeriv (K₁.plaque c) q (1, 0) with hv₁
  set v₂ : TangentSpace (𝓡∂ 2) (K₁.plaque c q) := squareDeriv (K₁.plaque c) q (0, 1) with hv₂
  set l₁ : ℝ := L v₁
  set l₂ : ℝ := L v₂
  have hker : ∀ α β : ℝ, α * l₁ + β * l₂ = 0 → α • v₁ + β • v₂ = 0 := fun α β h => by
    refine P.isCollar.2.2.2.1 _ hd1 _ ?_ ?_
    · rw [map_add, map_smul, map_smul]
      exact h
    · have h1 : α • v₁ + β • v₂ = (show TangentSpace (𝓡∂ 2) (K₁.plaque c q) from
          squareDeriv (K₁.plaque c) q (α, β)) := (hinj (α, β)).symm
      rw [h1]
      exact hπ0 _
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    have h := bs.linearIndependent.comp _
      (Fin.cast_injective (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
    rw [show (![v₁, v₂] : Fin 2 → TangentSpace (𝓡∂ 2) (K₁.plaque c q)) =
      bs ∘ Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm from
        funext fun i => by simp [hbs, hv₁, hv₂]]
    exact h
  rw [LinearIndependent.pair_iff] at hli
  obtain ⟨h1, h2⟩ := hli l₂ (-l₁) (hker _ _ (by ring))
  have := (hli 1 0 (hker 1 0 (by rw [neg_eq_zero.1 h2, h1]; ring))).1
  exact one_ne_zero this

/-- A curve up the line of the collar over an insertion is, in the band, that of the given
network. -/
theorem IsFringe.sameAt_of_band (hK₁ : IsFringe P K₁ ε) {b : X.Bdry} {f : ℝ → X.carrier} {s : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1)
    (hline : ∀ s' ∈ Icc (0 : ℝ) 1, P.proj (f s') = X.bdryPt b)
    (hder : 0 < derivWithin (fun s => P.depth (f s)) (Icc 0 1) s)
    (h₁ : 1 / 2 < P.depth (f s)) (h₂ : P.depth (f s) < 1 / 2 + 2 * ε) :
    ∃ r₁, ∃ s₁ ∈ Icc (0 : ℝ) 1, X.bdryColour b = K₁.colouring.ribbon r₁ ∧
      SameAt (fun s => (f s, (0 : ℝ))) (fun _ => (0, 1)) s (K₁.strand r₁) (K₁.framing r₁) s₁ := by
  have hd1 : P.depth (f s) ≤ 1 := by linarith [hK₁.small]
  have htr := hK₁.line b (f s) ⟨hd1, hline s hs⟩ h₁.le h₂.le
  rcases htr with hp | hr
  · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hp
    exact (hK₁.plaque_depth hq (e.symm ▸ h₁) (e.symm ▸ h₂)).elim
  obtain ⟨r, s₁, hs₁, e⟩ := mem_iUnion.1 hr
  simp only at e
  obtain ⟨hz, hfr, hcol, hpos⟩ := hK₁.leg b r s₁ hs₁ (e.symm ▸ h₁.le) (e.symm ▸ h₂.le)
    (e.symm ▸ hline s hs)
  refine ⟨r, s₁, hs₁, hcol.symm, Prod.ext e.symm hz.symm, hfr.symm, ?_⟩
  set g : ℝ → X.carrier := fun u => (K₁.strand r u).1 with hg
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1) := K₁.contMDiffOn_fst_strand r
  have hge : g s₁ = f s := e
  -- the strand stays on the line of the collar
  have hconst : ∀ᶠ u in 𝓝[Icc 0 1] s₁, P.proj (g u) = X.bdryPt b := by
    have hd : ContinuousWithinAt (fun u => P.depth (g u)) (Icc 0 1) s₁ :=
      P.continuous_depth.continuousAt.comp_continuousWithinAt (hgs.continuousOn s₁ hs₁)
    have hπ : ContinuousWithinAt (fun u => P.proj (g u)) (Icc 0 1) s₁ :=
      (P.continuousAt_proj (show P.depth (g s₁) ≤ 1 by rw [hge]; exact hd1)).comp_continuousWithinAt
        (hgs.continuousOn s₁ hs₁)
    have hne : (range X.bdryPt \ {X.bdryPt b})ᶜ ∈ 𝓝 (P.proj (g s₁)) := by
      refine ((finite_range _).sdiff.isClosed.isOpen_compl).mem_nhds ?_
      rw [show g s₁ = f s from e, hline s hs]
      exact fun h => h.2 rfl
    filter_upwards [hd.preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds
      (show P.depth (g s₁) ∈ Ioo (1 / 2) (1 / 2 + 2 * ε) by rw [hge]; exact ⟨h₁, h₂⟩)),
      hπ.preimage_mem_nhdsWithin hne, self_mem_nhdsWithin] with u hu hun huI
    obtain ⟨b', hb'⟩ := hK₁.band (g u)
      (Or.inr (mem_iUnion.2 ⟨r, mem_image_of_mem _ huI⟩)) hu.1.le hu.2.le
    by_contra hne'
    exact hun ⟨⟨b', hb'.symm⟩, hne'⟩
  -- velocities of curves on the line of the collar
  have hvel : ∀ (γ : ℝ → X.carrier) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) → γ u = f s →
      (∀ᶠ u' in 𝓝[Icc 0 1] u, P.proj (γ u') = X.bdryPt b) →
      mfderiv (𝓡∂ 2) (𝓡∂ 2) P.proj (f s)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) u 1 : EuclideanSpace ℝ (Fin 2)) = 0 ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (f s)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) u 1 : EuclideanSpace ℝ (Fin 2)) =
            derivWithin (fun u => P.depth (γ u)) (Icc 0 1) u := by
    intro γ u hu hγ he hev
    have hm := ((hγ u hu).mdifferentiableWithinAt (n := ∞) (by simp)).hasMFDerivWithinAt
    have hu' := (uniqueDiffOn_Icc zero_lt_one u hu).uniqueMDiffWithinAt
    rw [← he]
    refine ⟨?_, ?_⟩
    · have h3 := ((P.isCollar.2.1 _ (he.symm ▸ hd1)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt u hm
      have h0 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.proj ∘ γ) (Icc 0 1) u 0 :=
        (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (X.bdryPt b) (Icc 0 1)
          u).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hu)
      exact congrArg (fun L => L (1 : ℝ)) (hu'.eq h3 h0)
    · have h3 := (P.isCollar.1.contMDiff.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt u hm
      have h4 := h3.mfderivWithin hu'
      refine (congrArg (fun L => L (1 : ℝ)) h4).symm.trans ?_
      exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) mfderivWithin_eq_fderivWithin).trans
        fderivWithin_derivWithin
  obtain ⟨hf0, hfd⟩ := hvel f s hs hf rfl
    (eventually_nhdsWithin_of_forall fun u hu => hline u hu)
  obtain ⟨hg0, hgd⟩ := hvel g s₁ hs₁ hgs e hconst
  set a : TangentSpace (𝓡∂ 2) (f s) :=
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1 : EuclideanSpace ℝ (Fin 2)) with ha
  set a' : TangentSpace (𝓡∂ 2) (f s) :=
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) s₁ 1 : EuclideanSpace ℝ (Fin 2)) with ha'
  set l := derivWithin (fun u => P.depth (f u)) (Icc 0 1) s
  set l' := derivWithin (fun u => P.depth (g u)) (Icc 0 1) s₁
  have hpos' : 0 < l' := hpos
  have hprop : a = (l / l') • a' := by
    rw [← sub_eq_zero]
    refine P.isCollar.2.2.2.1 _ hd1 _ ?_ ?_
    · rw [map_sub, map_smul, hfd, hgd]
      show l - (l / l') * l' = 0
      rw [div_mul_cancel₀ _ hpos'.ne', sub_self]
    · rw [map_sub, map_smul, hf0, hg0, smul_zero, sub_zero]
  refine ⟨l / l', div_pos hder hpos', ?_⟩
  have hz0 : ∀ᶠ u in 𝓝[Icc 0 1] s₁, (K₁.strand r u).2 = 0 := by
    have hc : ContinuousWithinAt g (Icc 0 1) s₁ := hgs.continuousOn s₁ hs₁
    have hU : P.depth ⁻¹' Ioo (1 / 2) (1 / 2 + 2 * ε) ∈ 𝓝 (g s₁) :=
      (isOpen_Ioo.preimage P.continuous_depth).mem_nhds
        (show P.depth (g s₁) ∈ Ioo (1 / 2) (1 / 2 + 2 * ε) by rw [hge]; exact ⟨h₁, h₂⟩)
    filter_upwards [hc.preimage_mem_nhdsWithin hU, self_mem_nhdsWithin] with u hu huI
    exact (hK₁.spliceable.band r u huI (Or.inl hu)).1
  have hgv : curveVelocity (K₁.strand r) s₁ = ((show EuclideanSpace ℝ (Fin 2) from a'), 0) := by
    refine Eq.trans ?_ (curveVelocity_slice hs₁ ((hgs s₁ hs₁).mdifferentiableWithinAt (by simp)))
    unfold curveVelocity
    rw [Filter.EventuallyEq.mfderivWithin_eq
      (hz0.mono fun u hu => Prod.ext rfl hu : K₁.strand r =ᶠ[𝓝[Icc 0 1] s₁] fun u => (g u, 0))
      (Prod.ext rfl hz)]
    rfl
  rw [hgv, curveVelocity_slice hs ((hf s hs).mdifferentiableWithinAt (by simp)), Prod.smul_mk,
    smul_zero]
  exact Prod.ext hprop rfl

namespace IsBoundaryChart

variable {G : Set X.carrier} {W : Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}
  {Φ : Plane → X.carrier} {δ r M : ℝ} {up lo : Fin n} {γ : Fin n → ℝ → Plane} {g : ℝ → ℝ}

variable (hc : IsBoundaryChart P G W θ Φ δ r M up lo γ g)
include hc

/-- Along a ray the height moves away from the line strictly. -/
theorem strictMono (j : Fin n) :
    (j ≠ lo → StrictMonoOn (fun ρ => γ j ρ 1) (Icc 0 r)) ∧
      (j = lo → StrictMonoOn (fun ρ => -γ j ρ 1) (Icc 0 r)) := by
  have hs : ContDiffOn ℝ ∞ (fun ρ => γ j ρ 1) (Icc 0 r) :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn (hc.ray j).2.1
  have hd : ∀ ρ ∈ interior (Icc 0 r),
      deriv (fun ρ => γ j ρ 1) ρ = derivWithin (γ j) (Icc 0 r) ρ 1 := fun ρ hρ => by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hρ)]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt ρ
      (((hc.ray j).2.1.differentiableOn (by simp) ρ (interior_subset hρ)).hasDerivWithinAt)
        ).derivWithin (uniqueDiffOn_Icc hc.radius.1 ρ (interior_subset hρ))
  refine ⟨fun hj => strictMonoOn_of_deriv_pos (convex_Icc _ _) hs.continuousOn fun ρ hρ => ?_,
    fun hj => strictMonoOn_of_deriv_pos (convex_Icc _ _) hs.continuousOn.neg fun ρ hρ => ?_⟩
  · rw [hd ρ hρ]
    exact hc.upwards j hj ρ (interior_subset hρ)
  · rw [deriv.fun_neg, hd ρ hρ, neg_pos]
    exact hj ▸ hc.downwards ρ (interior_subset hρ)

/-- **The crossings.** For small heights each ray crosses its level once, the half `lo` the level
below. -/
theorem exists_crossing : ∃ h₀ > 0, ∀ h : Fin n → ℝ, (∀ j, h j ∈ Ioo 0 h₀) →
    ∃ a : Fin n → ℝ, ∀ j, a j ∈ Ioo 0 r ∧
      γ j (a j) 1 = (if j = lo then -h j else h j) ∧
      (∀ ρ ∈ Icc 0 (a j), |γ j ρ 1| ≤ h j) ∧
      (∀ ρ ∈ Icc 0 r, |γ j ρ 1| ≤ h j → ρ ≤ a j) := by
  have hr := hc.radius.1
  have hr0 : (0 : ℝ) ∈ Icc 0 r := left_mem_Icc.2 hr.le
  have hr1 : r ∈ Icc 0 r := right_mem_Icc.2 hr.le
  set f : Fin n → ℝ → ℝ := fun j ρ => (if j = lo then -1 else 1) * γ j ρ 1 with hf
  have hfm : ∀ j, StrictMonoOn (f j) (Icc 0 r) := fun j => by
    by_cases hj : j = lo
    · simpa [hf, hj] using (hc.strictMono lo).2 rfl
    · simpa [hf, hj] using (hc.strictMono j).1 hj
  have hf0 : ∀ j, f j 0 = 0 := fun j => by simp [hf, (hc.ray j).1]
  have hfr : ∀ j, 0 < f j r := fun j => hf0 j ▸ hfm j hr0 hr1 hr
  have hfc : ∀ j, ContinuousOn (f j) (Icc 0 r) := fun j =>
    continuousOn_const.mul ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous
      |>.comp_continuousOn (hc.ray j).2.1.continuousOn)
  have habs : ∀ j, ∀ ρ ∈ Icc 0 r, |γ j ρ 1| = f j ρ := fun j ρ hρ => by
    have h0 : 0 ≤ f j ρ := hf0 j ▸ (hfm j).monotoneOn hr0 hρ hρ.1
    rw [← abs_of_nonneg h0]
    by_cases hj : j = lo <;> simp [hf, hj]
  have hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨up, Finset.mem_univ up⟩
  refine ⟨Finset.univ.inf' hu fun j => f j r, (Finset.lt_inf'_iff _).2 fun j _ => hfr j,
    fun h hh => ?_⟩
  have hex : ∀ j, ∃ a ∈ Icc 0 r, f j a = h j := fun j =>
    intermediate_value_Icc hr.le (hfc j) ⟨(hf0 j).trans_le (hh j).1.le,
      ((hh j).2.trans_le (Finset.inf'_le _ (Finset.mem_univ j))).le⟩
  choose a ha hae using hex
  refine ⟨a, fun j => ⟨⟨(ha j).1.lt_of_ne fun e => ?_, (ha j).2.lt_of_ne fun e => ?_⟩, ?_,
    fun ρ hρ => ?_, fun ρ hρ hle => ?_⟩⟩
  · have := hae j
    rw [← e, hf0] at this
    linarith [(hh j).1]
  · have := hae j
    rw [e] at this
    linarith [(hh j).2.trans_le (Finset.inf'_le (fun j => f j r) (Finset.mem_univ j))]
  · have := hae j
    by_cases hj : j = lo
    · simp [hf, hj] at this ⊢
      linarith
    · simpa [hf, hj] using this
  · rw [habs j ρ ⟨hρ.1, hρ.2.trans (ha j).2⟩, ← hae j]
    exact (hfm j).monotoneOn ⟨hρ.1, hρ.2.trans (ha j).2⟩ (ha j) hρ.2
  · rw [habs j ρ hρ, ← hae j] at hle
    exact ((hfm j).le_iff_le hρ (ha j)).1 hle

/-- Below a height the rays are flat. -/
theorem abs_zero_le {j : Fin n} {ρ h : ℝ} (hρ : ρ ∈ Icc 0 r) (hh : |γ j ρ 1| ≤ h) :
    |γ j ρ 0| ≤ M * h ∧ γ j ρ 0 ≤ 0 := by
  have h0 : 0 ≤ h := (abs_nonneg _).trans hh
  have hM := hc.slope
  by_cases hj : j = up ∨ j = lo
  · rw [(hc.line j hj ρ hρ).1]
    exact ⟨by simpa using mul_nonneg hM.le h0, le_rfl⟩
  rcases hρ.1.eq_or_lt with e | hpos
  · rw [← e, (hc.ray j).1]
    exact ⟨by simpa using mul_nonneg hM.le h0, le_rfl⟩
  obtain ⟨h1, h2, -⟩ := hc.inner j (fun e => hj (Or.inl e)) (fun e => hj (Or.inr e)) ρ
    ⟨hpos, hρ.2⟩
  rw [abs_of_neg h1]
  exact ⟨h2.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hM.le), h1.le⟩

/-- **The velocity of a pushed ray** in the coordinates. -/
theorem mfderivWithin_push_rayCurve {j : Fin n} {a : ℝ} (ha : a ∈ Ioo 0 r)
    (hbox : γ j a ∈ chartBox δ) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.push ∘ W.rayCurve θ j) (Icc 0 W.radius) a (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) =
      drawDeriv Φ (chartBox δ) (γ j a) (derivWithin (γ j) (Icc 0 r) a) := by
  obtain ⟨-, hs, hΦ⟩ := hc.ray j
  have hn : Icc 0 r ∈ 𝓝 a := Icc_mem_nhds ha.1 ha.2
  have hn' : Icc 0 W.radius ∈ 𝓝 a := Icc_mem_nhds ha.1 (ha.2.trans_le hc.radius.2)
  have hev : ∀ᶠ ρ in 𝓝 a, γ j ρ ∈ chartBox δ ∧ ρ ∈ Icc 0 r :=
    (show ∀ᶠ ρ in 𝓝 a, γ j ρ ∈ chartBox δ from (hs.continuousOn.continuousAt hn).preimage_mem_nhds
      ((isOpen_chartBox δ).mem_nhds hbox)).and hn
  set S : Set ℝ := {ρ | γ j ρ ∈ chartBox δ ∧ ρ ∈ Icc 0 r} with hS
  have hSn : S ∈ 𝓝 a := hev
  have hd := ((hs.differentiableOn (by simp) a (Ioo_subset_Icc_self ha)).hasDerivWithinAt.mono
    (show S ⊆ Icc 0 r from fun ρ hρ => hρ.2))
  have h1 := ((hc.drawing.hasMFDerivWithinAt hbox).comp a hd.hasFDerivWithinAt.hasMFDerivWithinAt
    fun ρ hρ => hρ.1).hasMFDerivAt hSn
  rw [mfderivWithin_of_mem_nhds hn']
  have heq : (P.push ∘ W.rayCurve θ j) =ᶠ[𝓝 a] (Φ ∘ γ j) :=
    hev.mono fun ρ hρ => ((hΦ ρ hρ.2).1 hρ.1).symm
  rw [(h1.congr_of_eventuallyEq heq).mfderiv]
  show drawDeriv Φ (chartBox δ) (γ j a)
    (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin (γ j) (Icc 0 r) a) (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- A vector which decreases the depth, followed by a vertical one upwards, is a positive pair. -/
theorem positive_vertical {z : Plane} (hz : z ∈ chartBox δ) {w : Plane} (hw0 : w 0 = 0)
    (hw1 : 0 < w 1) (v : TangentSpace (𝓡∂ 2) (Φ z))
    (hv : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Φ z) v) < 0) :
    IsPositivePair X.orientation (Φ z) v (drawDeriv Φ (chartBox δ) z w) := by
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective
    (f := (drawDeriv Φ (chartBox δ) z).toLinearMap)).1 (hc.drawing.injective_drawDeriv hz) v
  have hu := (isOpen_chartBox δ).uniqueDiffWithinAt (𝕜 := ℝ) hz
  have h1 := (P.isCollar.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    |>.comp_hasMFDerivWithinAt z (hc.drawing.hasMFDerivWithinAt hz)
  have h2 : HasFDerivWithinAt (fun y : Plane => 1 - y 0)
      (-(EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)) (chartBox δ) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivWithinAt).const_sub 1
  have h3 := h2.hasMFDerivWithinAt.congr_of_eventuallyEq (f₁ := P.depth ∘ Φ)
    (eventually_nhdsWithin_of_forall hc.depth_eq) (hc.depth_eq z hz)
  have h4 : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Φ z) v) = -(a 0) := by
    rw [← ha]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L a) (hu.uniqueMDiffWithinAt.eq h1 h3)
  rw [h4] at hv
  rw [← ha]
  refine hc.positive z hz a w ?_
  simp only [area, hw0, mul_zero, sub_zero]
  exact mul_pos (by linarith) hw1

/-- Along the line the velocities have no first coordinate. -/
theorem derivWithin_line {j : Fin n} (hj : j = up ∨ j = lo) {a : ℝ} (ha : a ∈ Icc 0 r) :
    derivWithin (γ j) (Icc 0 r) a 0 = 0 := by
  have heq : ∀ ρ ∈ Icc 0 r, γ j ρ 0 = 0 := fun ρ hρ => (hc.line j hj ρ hρ).1
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt a
    ((hc.ray j).2.1.differentiableOn (by simp) a ha).hasDerivWithinAt
  exact (uniqueDiffOn_Icc hc.radius.1 a ha).eq_deriv _ hd
    ((hasDerivWithinAt_const a (Icc 0 r) (0 : ℝ)).congr heq (heq a ha))

/-- Only the two halves of the line run along the boundary. -/
theorem eq_up_or_lo {j : Fin n} {a : ℝ} (ha : a ∈ Ioc 0 r)
    (hb : W.rayCurve θ j a ∈ (𝓡∂ 2).boundary X.carrier) : j = up ∨ j = lo := by
  by_contra hj
  rw [not_or] at hj
  rw [← ModelWithCorners.compl_interior] at hb
  exact hb (hc.inner j hj.1 hj.2 a ha).2.2

/-- Along the line the upward direction follows a descending vector positively. -/
theorem positive_line {j : Fin n} (hj : j = up ∨ j = lo) {a : ℝ} (ha : a ∈ Icc 0 r)
    (hbox : γ j a ∈ chartBox δ) (v : TangentSpace (𝓡∂ 2) (Φ (γ j a)))
    (hv : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Φ (γ j a)) v) < 0) :
    IsPositivePair X.orientation (Φ (γ j a)) v ((if decide (j ≠ lo) then (1 : ℝ) else -1) •
      drawDeriv Φ (chartBox δ) (γ j a) (derivWithin (γ j) (Icc 0 r) a)) := by
  have h0 := hc.derivWithin_line hj ha
  by_cases hjlo : j = lo
  · have h1 := hc.positive_vertical hbox (w := -derivWithin (γ j) (Icc 0 r) a) (by simp [h0])
      (by simpa [hjlo] using hc.downwards a ha) v hv
    rw [map_neg] at h1
    simpa [hjlo] using h1
  · simpa [hjlo] using hc.positive_vertical hbox h0 (hc.upwards j hjlo a ha) v hv

end IsBoundaryChart

end DefectTQFT.FRS

end

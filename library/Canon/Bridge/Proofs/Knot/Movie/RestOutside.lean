import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PresentsCurls

/-!
# Darts over the part of the plane where a family rests

If the trace of a family of links does not move the points over the complement of a closed set
of the plane and keeps the others over the set, then a dart whose crossing lies off the set is
carried to the dart at the same point with the same direction and side, and to no other, and
only darts over the set are carried to darts over it; these follow the arcs over the set.

## Main results

* `Knot.IsTrace.carriesDart_iff_of_notMem`, `Knot.IsTrace.existsUnique_dart_of_notMem`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Diagram

namespace Knot.IsTrace

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) {K : Set (EuclideanSpace ℝ (Fin 2))}
  (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
    (F.link i θ ∉ vertCylinder K → Φ t i θ = F.link i θ) ∧
      (F.link i θ ∈ vertCylinder K → Φ t i θ ∈ vertCylinder K))
  {d : X.1.Dart}
include h hfix

/-- Two moving parameters with one projection that are off the set at one time stay there. -/
theorem vertProj_eq_of_notMem (hK : IsClosed K) {i j : Fin F.n} {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1))
    (huv : ∀ τ ∈ Icc (0 : ℝ) 1, vertProj (Φ τ i (u τ)) = vertProj (Φ τ j (v τ)) ∧
      ¬ SameParam i j (u τ) (v τ))
    {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hP : vertProj (Φ τ i (u τ)) ∉ K) :
    vertProj (Φ σ i (u σ)) = vertProj (Φ τ i (u τ)) := by
  set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => vertProj (Φ τ i (u τ)) with hq
  have hqc : ContinuousOn q (Icc 0 1) := by
    have := (h.1 i).continuous.comp_continuousOn (continuousOn_id.prodMk hu)
    exact (show Continuous vertProj from vertProjL.continuous).comp_continuousOn this
  set W := ((F.diagram.crossings \ {q τ}) ∪ K)ᶜ with hW
  have hWo : IsOpen W :=
    (((F.diagram.finite_crossings.subset sdiff_subset).isClosed).union hK).isOpen_compl
  have hiso : ∀ τ' ∈ Icc (0 : ℝ) 1, q τ' ∈ W → q τ' = q τ := fun τ' hτ' hw => by
    have hK' : q τ' ∉ K := fun hm => hw (.inr hm)
    have hrest : ∀ j t, vertProj (Φ τ' j t) = q τ' → F.diagram j t = q τ' := fun j t he => by
      have hout : F.link j t ∉ vertCylinder K := fun hm =>
        hK' (he ▸ (hfix τ' hτ' j t).2 hm)
      rw [F.isProjectionOf.1, ← (hfix τ' hτ' j t).1 hout, he]
    have h₁ := hrest _ _ rfl
    have h₂ := hrest _ _ (huv τ' hτ').1.symm
    by_contra hne
    exact hw (.inl ⟨h₁ ▸ F.diagram.mem_crossings (h₁.trans h₂.symm) (huv τ' hτ').2, hne⟩)
  have hmem : q τ ∈ W := by
    rintro (⟨-, hx⟩ | hx)
    exacts [hx rfl, hP hx]
  by_contra hne
  obtain ⟨_, ⟨τ', hτ', rfl⟩, hw, hne'⟩ := (isPreconnected_Icc.image q hqc) W {q τ}ᶜ hWo
    isOpen_compl_singleton (fun x _ => by
      by_cases hx : x = q τ
      exacts [.inl (hx ▸ hmem), .inr hx])
    ⟨q τ, mem_image_of_mem q hτ, hmem⟩ ⟨q σ, mem_image_of_mem q hσ, hne⟩
  exact hne' (hiso τ' hτ' hw)

/-- A family carries darts only over the set or to darts at the same point. -/
theorem dartPoint_eq_of_carriesDart (hK : IsClosed K) {d' : Y.1.Dart}
    (hc : CarriesDart F G Φ e d d') (hd : F.dartPoint d ∉ K ∨ G.dartPoint d' ∉ K) :
    G.dartPoint d' = F.dartPoint d := by
  obtain ⟨hc₁, -, -, u, v, hu, -, hu₀, -, hu₁, -, huv⟩ := hc
  have h0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have hq₀ : vertProj (Φ 0 (F.comp d) (u 0)) = F.dartPoint d := by
    rw [Frame.dartPoint, F.isProjectionOf.1, hu₀, h.2.1]
  have hq₁ : vertProj (Φ 1 (F.comp d) (u 1)) = G.dartPoint d' := by
    rw [Frame.dartPoint, G.isProjectionOf.1, hc₁, ← G.link.apply_eq_of_angle_eq _ hu₁, ← h.2.2.1]
  rw [← hq₀, ← hq₁] at hd ⊢
  exact hd.elim (fun hd => h.vertProj_eq_of_notMem hfix hK hu huv h0 h1 hd)
    fun hd => (h.vertProj_eq_of_notMem hfix hK hu huv h1 h0 hd).symm

/-- A dart over the set is carried along the arcs of the first diagram that lie over it: its
crossing and the one of the image dart are meetings of one and the same pair of arcs, if these
arcs are disjoint. -/
theorem exists_arcs_of_carriesDart {ι : Type*} [Finite ι] {i : ι → Fin F.n} {a b : ι → ℝ}
    (hK : IsClosed K)
    (harcs : ∀ j u, F.diagram j u ∈ K ↔ ∃ m, PlaneDiagram.OnArc (i m) (a m) (b m) j u)
    (hdisj : ∀ m m', m ≠ m' → ∀ j u, PlaneDiagram.OnArc (i m) (a m) (b m) j u →
      ¬ PlaneDiagram.OnArc (i m') (a m') (b m') j u)
    {D : PlaneDiagram F.n} (hD : D.IsProjectionOf (Φ 1))
    {d' : Y.1.Dart} (hc : CarriesDart F G Φ e d d') (hd : F.dartPoint d ∈ K) :
    ∃ m m', ∃ u₀ ∈ Icc (a m) (b m), ∃ v₀ ∈ Icc (a m') (b m'), ∃ u₁ ∈ Icc (a m) (b m),
      ∃ v₁ ∈ Icc (a m') (b m'),
      (F.diagram (i m) u₀ = F.dartPoint d ∧ F.diagram (i m') v₀ = F.dartPoint d ∧
        ¬ SameParam (i m) (i m') u₀ v₀) ∧
      D (i m) u₁ = G.dartPoint d' ∧ D (i m') v₁ = G.dartPoint d' ∧
        ¬ SameParam (i m) (i m') u₁ v₁ := by
  obtain ⟨hc₁, -, -, u, v, hu, hv, hu₀, hv₀, hu₁, -, huv⟩ := hc
  have h0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have hq₀ : vertProj (Φ 0 (F.comp d) (u 0)) = F.dartPoint d := by
    rw [Frame.dartPoint, F.isProjectionOf.1, hu₀, h.2.1]
  have hq : ∀ τ ∈ Icc (0 : ℝ) 1, vertProj (Φ τ (F.comp d) (u τ)) ∈ K := fun τ hτ => by
    by_contra hn
    refine hn ?_
    rw [← h.vertProj_eq_of_notMem hfix hK hu huv hτ h0 hn, hq₀]
    exact hd
  have hover : ∀ j θ τ, τ ∈ Icc (0 : ℝ) 1 → vertProj (Φ τ j θ) ∈ K → F.diagram j θ ∈ K :=
    fun j θ τ hτ hm => by
      by_contra hn
      refine hn ?_
      rw [F.isProjectionOf.1] at hn ⊢
      rwa [← (hfix τ hτ j θ).1 hn]
  -- a moving parameter over the set stays on its arc
  have stay : ∀ j (w : ℝ → ℝ), ContinuousOn w (Icc 0 1) →
      (∀ τ ∈ Icc (0 : ℝ) 1, F.diagram j (w τ) ∈ K) →
      ∃ m, ∃ w₀ ∈ Icc (a m) (b m), ∃ w₁ ∈ Icc (a m) (b m),
        SameParam j (i m) (w 0) w₀ ∧ SameParam j (i m) (w 1) w₁ := by
    intro j w hw hin
    have hcl : ∀ m, IsClosed {θ | PlaneDiagram.OnArc (i m) (a m) (b m) j θ} := fun m => by
      by_cases hj : j = i m
      · convert (isCompact_Icc (a := a m) (b := b m)).image Real.Angle.continuous_coe |>.isClosed
          |>.preimage Real.Angle.continuous_coe using 1
        ext θ
        refine ⟨fun ⟨_, k, hk⟩ => ⟨_, hk, ?_⟩, fun ⟨z, hz, he⟩ => ⟨hj, ?_⟩⟩
        · exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by ring⟩
        · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he
          exact ⟨k, by rwa [show θ + k * (2 * π) = z by linarith]⟩
      · convert isClosed_empty using 1
        exact Set.eq_empty_iff_forall_notMem.2 fun θ hθ => hj hθ.1
    obtain ⟨m, hm⟩ := (harcs j _).1 (hin 0 h0)
    have hm₁ : PlaneDiagram.OnArc (i m) (a m) (b m) j (w 1) := by
      by_contra hn
      obtain ⟨m₁, hm₁⟩ := (harcs j _).1 (hin 1 h1)
      have hrest := isClosed_iUnion_of_finite fun m' : {m' // m' ≠ m} => hcl m'.1
      obtain ⟨_, ⟨τ, hτ, rfl⟩, he, hne⟩ := isPreconnected_closed_iff.1
        (isPreconnected_Icc.image w hw) _ _ (hcl m) hrest
        (fun x hx => by
          obtain ⟨τ, hτ, rfl⟩ := hx
          obtain ⟨m', hm'⟩ := (harcs j _).1 (hin τ hτ)
          by_cases hmm : m' = m
          exacts [.inl (hmm ▸ hm'), .inr (mem_iUnion.2 ⟨⟨m', hmm⟩, hm'⟩)])
        ⟨w 0, mem_image_of_mem w h0, hm⟩
        ⟨w 1, mem_image_of_mem w h1, mem_iUnion.2
          ⟨⟨m₁, fun e => hn (e ▸ hm₁)⟩, hm₁⟩⟩
      obtain ⟨⟨m', hm'⟩, hne⟩ := mem_iUnion.1 hne
      exact hdisj _ _ hm' _ _ hne he
    obtain ⟨w₀, hw₀, hs₀⟩ := hm.exists_sameParam
    obtain ⟨w₁, hw₁, hs₁⟩ := hm₁.exists_sameParam
    exact ⟨m, w₀, hw₀, w₁, hw₁, hs₀, hs₁⟩
  obtain ⟨m, a₀, ha₀, a₁, ha₁, hsa₀, hsa₁⟩ :=
    stay _ u hu fun τ hτ => hover _ _ τ hτ (hq τ hτ)
  obtain ⟨m', b₀, hb₀, b₁, hb₁, hsb₀, hsb₁⟩ :=
    stay _ v hv fun τ hτ => hover _ _ τ hτ ((huv τ hτ).1 ▸ hq τ hτ)
  have hend : D (F.comp d) (u 1) = G.dartPoint d' := by
    rw [hD.1, Frame.dartPoint, G.isProjectionOf.1, hc₁, ← G.link.apply_eq_of_angle_eq _ hu₁,
      ← h.2.2.1]
  refine ⟨m, m', a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁, ⟨?_, ?_, fun hs => (huv 0 h0).2 ?_⟩,
    ?_, ?_, fun hs => (huv 1 h1).2 ?_⟩
  · rw [← F.diagram.apply_eq_of_sameParam hsa₀, hu₀]; rfl
  · rw [← F.diagram.apply_eq_of_sameParam hsb₀, F.isProjectionOf.1, ← hq₀, (huv 0 h0).1, h.2.1]
  · exact hsa₀.trans (hs.trans hsb₀.symm)
  · rw [← D.apply_eq_of_sameParam hsa₁, hend]
  · rw [← D.apply_eq_of_sameParam hsb₁, ← hend, hD.1, hD.1, (huv 1 h1).1]
  · exact hsa₁.trans (hs.trans hsb₁.symm)

variable (hd : F.dartPoint d ∉ K)
include hd

/-- Over the point of a dart off the set the two links have the same points, with the components
renumbered. -/
theorem curve_eq_of_shadow_eq {i : Fin F.n} {t : ℝ}
    (ht : F.link.toPeriodOne.shadow i t = coordPairL (F.dartPoint d)) :
    G.link.toPeriodOne.curve (e i) t = F.link.toPeriodOne.curve i t := by
  show G.link (e i) (2 * π * t) = F.link i (2 * π * t)
  rw [← h.2.2.1]
  refine (hfix 1 (right_mem_Icc.2 zero_le_one) _ _).1 fun hm => hd ?_
  rw [← coordPairL_injective ((F.shadow_eq i t).symm.trans ht), F.isProjectionOf.1]
  exact hm

/-- A dart off the set is carried exactly to the darts at the same point with the same direction
and side. -/
theorem carriesDart_iff_of_notMem (hK : IsClosed K) (d' : Y.1.Dart) :
    CarriesDart F G Φ e d d' ↔ G.dartPoint d' = F.dartPoint d ∧
      Y.2.out d' = X.2.out d ∧ Y.1.isOver d' = X.1.isOver d := by
  refine ⟨fun hc => ⟨h.dartPoint_eq_of_carriesDart hfix hK hc (.inl hd), hc.2.2.1,
    h.isOver_eq_of_carriesDart hc⟩, fun ⟨hP, hout, hover⟩ => ?_⟩
  have hS : ∀ b, F.link.toPeriodOne.shadow (F.toDrawing.strand (d.1, b)).1
      (F.toDrawing.strand (d.1, b)).2 = coordPairL (F.dartPoint d) := fun b => by
    rw [← F.crossingPoint_toDrawing]
    cases b
    exacts [(F.toDrawing.meets d.1).symm, rfl]
  have hC : ∀ b, G.link.toPeriodOne.curve (e (F.toDrawing.strand (d.1, b)).1)
      (F.toDrawing.strand (d.1, b)).2 = _ := fun b => h.curve_eq_of_shadow_eq hfix hd (hS b)
  have hsh : ∀ b, G.link.toPeriodOne.shadow (e (F.toDrawing.strand (d.1, b)).1)
      (F.toDrawing.strand (d.1, b)).2 = G.toDrawing.crossingPoint d'.1 := fun b => by
    rw [G.crossingPoint_toDrawing, hP, ← hS b]
    simp only [Canon.Link.shadow, hC b]
  obtain ⟨hU, hL⟩ := G.toDrawing.sameParam_strand
    (a := (e (F.toDrawing.strand (d.1, true)).1, (F.toDrawing.strand (d.1, true)).2))
    (b := (e (F.toDrawing.strand (d.1, false)).1, (F.toDrawing.strand (d.1, false)).2))
    (hsh true) (hsh false)
    (by rw [hC, hC]; exact F.toDrawing.higher d.1)
  have hmap : ∀ {z : X.1.Dart} {z' : Y.1.Dart}, z.1 = d.1 → z'.1 = d'.1 →
      Y.1.isOver z' = X.1.isOver z →
      Canon.SameParam (G.dartParam z') (e (F.dartParam z).1, (F.dartParam z).2) := by
    intro z z' hz hz' ho
    have hGb : ∀ b, Canon.SameParam (G.toDrawing.strand (d'.1, b))
        (e (F.toDrawing.strand (d.1, b)).1, (F.toDrawing.strand (d.1, b)).2) :=
      fun b => by cases b; exacts [hL, hU]
    have hF := F.sameParam_dartParam z
    rw [hz] at hF
    have hG := G.sameParam_dartParam z'
    rw [hz', ho] at hG
    exact hG.symm.trans ((hGb _).trans ⟨congrArg e hF.1, hF.2⟩)
  obtain ⟨hc₁, ha₁⟩ := G.comp_eq_and_angle_eq (hmap rfl rfl hover)
  obtain ⟨hc₂, ha₂⟩ := G.comp_eq_and_angle_eq
    (hmap (z := X.1.rot d) (z' := Y.1.rot d') rfl rfl (by
      rw [Frame.isOver_rot_eq, Frame.isOver_rot_eq, hover]))
  have h2π : ∀ z, 2 * π * (F.dartParam z).2 = F.par z := fun z =>
    mul_div_cancel₀ _ (by positivity)
  refine ⟨hc₁, hc₂, hout, fun _ => F.par d, fun _ => F.par (X.1.rot d), continuousOn_const,
    continuousOn_const, rfl, rfl, h2π d ▸ ha₁, h2π (X.1.rot d) ▸ ha₂, fun t ht =>
      ⟨?_, F.isMarking.not_sameParam_rot d⟩⟩
  have hpt : ∀ z : X.1.Dart, z.1 = d.1 →
      vertProj (Φ t (F.comp z) (F.par z)) = F.dartPoint d := fun z hz => by
    have he : F.dartPoint z = F.dartPoint d := coordPairL_injective (by
      rw [← F.crossingPoint_toDrawing, hz, F.crossingPoint_toDrawing])
    rw [(hfix t ht _ _).1 fun hm => hd ?_, ← F.isProjectionOf.1]
    · exact he
    · rw [← he, Frame.dartPoint, F.isProjectionOf.1]
      exact hm
  rw [hpt d rfl, hpt (X.1.rot d) rfl]

/-- A dart off the set has exactly one dart of the last frame at the same point with the same
direction and side. -/
theorem existsUnique_dart_of_notMem :
    ∃! d' : Y.1.Dart, G.dartPoint d' = F.dartPoint d ∧
      Y.2.out d' = X.2.out d ∧ Y.1.isOver d' = X.1.isOver d := by
  have hS : ∀ b, G.link.toPeriodOne.shadow (e (F.toDrawing.strand (d.1, b)).1)
        (F.toDrawing.strand (d.1, b)).2 = coordPairL (F.dartPoint d) ∧
      G.link.toPeriodOne.curve (e (F.toDrawing.strand (d.1, b)).1)
        (F.toDrawing.strand (d.1, b)).2 =
      F.link.toPeriodOne.curve (F.toDrawing.strand (d.1, b)).1
        (F.toDrawing.strand (d.1, b)).2 := fun b => by
    have hb : F.link.toPeriodOne.shadow (F.toDrawing.strand (d.1, b)).1
        (F.toDrawing.strand (d.1, b)).2 = coordPairL (F.dartPoint d) := by
      rw [← F.crossingPoint_toDrawing]
      cases b
      exacts [(F.toDrawing.meets d.1).symm, rfl]
    have hC := h.curve_eq_of_shadow_eq hfix hd hb
    exact ⟨by rw [← hb]; simp only [Canon.Link.shadow, hC], hC⟩
  obtain ⟨c', h₁, -⟩ := G.toDrawing.isCrossingList.exists_of_meet
    (e (F.toDrawing.strand (d.1, true)).1, (F.toDrawing.strand (d.1, true)).2)
    (e (F.toDrawing.strand (d.1, false)).1, (F.toDrawing.strand (d.1, false)).2)
    ((hS true).1.trans (hS false).1.symm) (by
      rw [(hS true).2, (hS false).2]; exact F.toDrawing.higher d.1)
  have hc' : G.toDrawing.crossingPoint c' = coordPairL (F.dartPoint d) :=
    (G.link.toPeriodOne.shadow_eq_of_sameParam h₁).symm.trans (hS true).1
  obtain ⟨u, hu₁, hu₂⟩ : ∃ u, Y.2.out (Y.1.slotDart Y.2 (c', u)) = X.2.out d ∧
      Y.1.isOver (Y.1.slotDart Y.2 (c', u)) = X.1.isOver d := by
    have key : ∀ p x y : Bool, ∃ u : Fin 4,
        ![false, p, true, !p] u = x ∧ decide (u = 1 ∨ u = 3) = y := by decide
    simp only [PD.out_slotDart, PD.isOver_slotDart]
    exact key _ _ _
  refine ⟨Y.1.slotDart Y.2 (c', u), ⟨coordPairL_injective ?_, hu₁, hu₂⟩,
    fun z ⟨hz, hzo, hzv⟩ => ?_⟩
  · rw [← G.crossingPoint_toDrawing, PD.slotDart_fst, hc']
  obtain ⟨x, rfl⟩ := (Y.1.slotDart Y.2).surjective z
  have hc : x.1 = c' := G.toDrawing.crossingPoint_injective (by
    rw [hc', ← hz, ← G.crossingPoint_toDrawing, PD.slotDart_fst])
  exact congrArg _ (Prod.ext hc (slot_eq_of_out_of_isOver (by rw [hc]) (hzo.trans hu₁.symm)
    (hzv.trans hu₂.symm)))

end Knot.IsTrace

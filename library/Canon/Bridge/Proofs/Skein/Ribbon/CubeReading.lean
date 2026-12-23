/-
Ribbon graphs with free ends read in the cube as ribbon diagrams over the square.
-/
import Canon.Bridge.Proofs.CGP.Graph.SquaresReplaced
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reading
import Canon.Lemmas.Links2.Proofs.RibbonGraph.OpenGraph

/-!
# Ribbon graphs read in the cube

A ribbon graph in a 3-manifold is given by framed arcs and circles and by squares, a ribbon diagram
over the square by a coloured abstract ribbon graph drawn in the unit cube.  A map that embeds a
neighbourhood of the graph in space reads it as a diagram, if its free ends are read as vertical
ends on the two faces of the cube, all else inside the cube and the coupons upright.

## Main definitions

* `Canon.EmbeddedRibbonGraph.IsThroughCube f G A B`: the graph `G`, read by `f`, runs through the
  cube from the boundary `A` to the boundary `B`.
* `Canon.EmbeddedRibbonGraph.CubeMatch f G D`: the graph `G`, read by `f`, is the diagram `D`.

## Main results

* `Published2.Links.RibbonGraph.exists_normal`: normals with prescribed ends.
* `Canon.EmbeddedRibbonGraph.IsThroughCube.exists_diagram`: the diagram of a reading.
-/

universe v u

open CategoryTheory Set Function
open scoped ContDiff Topology
open RibbonGraphB (det3 cross3 level unitSquare openCube IsSameCoupon)

noncomputable section

namespace Published2.Links.RibbonGraph

/-- Along a curve with velocity `τ` and band vector `β` there is a field of normals that takes given
values near the two ends. -/
theorem exists_normal {τ β : ℝ → ℝ × ℝ × ℝ} (hτ : ContDiff ℝ ∞ τ) (hβ : ContDiff ℝ ∞ β)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![τ t, β t]) (w : Bool → ℝ × ℝ × ℝ)
    (hw : ∀ e, 0 < det3 (τ (level e)) (β (level e)) (w e)) :
    ∃ n : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ n ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (τ t) (β t) (n t)) ∧
      ∀ e, ∀ᶠ t in 𝓝 (level e), n t = w e := by
  have hc : ∀ e, Continuous fun t => det3 (τ t) (β t) (w e) := fun e => by
    have h1 := hτ.continuous
    have h2 := hβ.continuous
    unfold det3
    fun_prop
  have hδ : ∀ e, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ t, |t - level e| < δ → 0 < det3 (τ t) (β t) (w e) := fun e => by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      ((hc e).continuousAt.eventually (lt_mem_nhds (hw e)))
    exact ⟨min δ (1 / 2), by positivity, min_le_right _ _,
      fun t ht => h (lt_of_lt_of_le ht (min_le_left _ _))⟩
  choose δ hδ0 hδ1 hδ using hδ
  let χ : ∀ e : Bool, ContDiffBump (level e) := fun e =>
    ⟨δ e / 2, δ e, half_pos (hδ0 e), half_lt_self (hδ0 e)⟩
  have hχ : ∀ e, ContDiff ℝ ∞ (χ e) := fun e => (χ e).contDiff
  have hout : ∀ e t, χ e t ≠ 0 → |t - level e| < δ e := fun e t ht => by
    by_contra h
    exact ht ((χ e).zero_of_le_dist (not_lt.1 h))
  have hdisj : ∀ t, χ false t = 0 ∨ χ true t = 0 := fun t => by
    by_contra! h
    have h0 := (hout false t h.1).trans_le (hδ1 false)
    have h1 := (hout true t h.2).trans_le (hδ1 true)
    simp only [level, Bool.false_eq_true, if_false, if_true, abs_lt] at h0 h1
    linarith [h0.2, h1.1]
  refine ⟨fun t => (1 - χ false t - χ true t) • cross3 (τ t) (β t) +
    (χ false t • w false + χ true t • w true), ?_, fun t ht => ?_, fun e => ?_⟩
  · exact (((contDiff_const.sub (hχ false)).sub (hχ true)).smul
      (RibbonGraphB.ContDiff.cross3 hτ hβ)).add
        (((hχ false).smul contDiff_const).add ((hχ true).smul contDiff_const))
  · have e : det3 (τ t) (β t) ((1 - χ false t - χ true t) • cross3 (τ t) (β t) +
        (χ false t • w false + χ true t • w true)) =
        (1 - χ false t - χ true t) * det3 (τ t) (β t) (cross3 (τ t) (β t)) +
          (χ false t * det3 (τ t) (β t) (w false) + χ true t * det3 (τ t) (β t) (w true)) := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    have hp := RibbonGraphB.det3_cross3_pos (hi t ht)
    have key : ∀ e, 0 ≤ χ e t * det3 (τ t) (β t) (w e) ∧
        (χ e t ≠ 0 → 0 < χ e t * det3 (τ t) (β t) (w e)) := fun e => by
      rcases eq_or_ne (χ e t) 0 with h | h
      · simp [h]
      · have h2 := mul_pos ((χ e).nonneg.lt_of_ne' h) (hδ e t (hout e t h))
        exact ⟨h2.le, fun _ => h2⟩
    have h1 := (χ false).le_one (x := t)
    have h2 := (χ true).le_one (x := t)
    rcases hdisj t with h | h
    · rw [h, sub_zero, zero_mul, zero_add]
      rcases h2.lt_or_eq with h2 | h2
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h2) hp) (key true).1
      · exact add_pos_of_nonneg_of_pos (by rw [h2, sub_self, zero_mul])
          ((key true).2 (by simp [h2]))
    · rw [h, sub_zero, zero_mul, add_zero]
      rcases h1.lt_or_eq with h1 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hp) (key false).1
      · exact add_pos_of_nonneg_of_pos (by rw [h1, sub_self, zero_mul])
          ((key false).2 (by simp [h1]))
  · have h := (χ e).eventuallyEq_one
    filter_upwards [h] with t ht
    have h1 : χ e t = 1 := ht
    cases e
    · have h2 := (hdisj t).resolve_left (by simp [h1])
      simp [h1, h2]
    · have h2 := (hdisj t).resolve_right (by simp [h1])
      simp [h1, h2]

end Published2.Links.RibbonGraph

namespace Canon.EmbeddedRibbonGraph

open Published2.Links.RibbonGraph
open RibbonSkein.OtherBridge (labelArrow level_decide)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (f : M → ℝ × ℝ × ℝ) (G : EmbeddedRibbonGraph V (CouponColour V) I M)

/-- The arc `i` of `G`, read by `f`, ends vertically, by its end `k`, at the point `p` of the bottom
or top face of the cube, with the colour, direction and framing of `p`. -/
structure IsCubeEnd (i : Fin G.numEdges) (k : Fin 2) (top : Bool)
    (p : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) : Prop where
  colour_eq : G.edgeColour i = p.2.2.1
  upward_eq : p.2.2.2 = (decide (k = 1) == top)
  curve_eq : f (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) = (p.1.1, p.1.2, level top)
  vertical : ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ),
    (f (G.curve (Sum.inr i) t)).1 = p.1.1 ∧ (f (G.curve (Sum.inr i) t)).2.1 = p.1.2
  framing_pos : 0 < det3
    (readVec f I (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) (G.velocity (Sum.inr i) ((k : ℕ) : ℝ)))
    (readVec f I (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) (G.band (Sum.inr i) ((k : ℕ) : ℝ)).2)
    (p.2.1.1, p.2.1.2, 0)

/-- The ribbon graph `G`, read by `f`, **runs through the cube** from the boundary `A` to the
boundary `B`: its free ends are vertical ends at the points of the two boundaries, all else lies
inside the cube, and every coupon has a parametrisation for which the height grows from its bottom
base to its top base. -/
structure IsThroughCube (A B : RibbonGraphB.Boundary V) : Prop where
  curve_mem : ∀ e, ∀ t ∈ G.domain e,
    (∀ i (k : Fin 2) j, G.endpoint (i, k) = Sum.inr j → e = Sum.inr i → t ≠ ((k : ℕ) : ℝ)) →
      f (G.curve e t) ∈ openCube
  coupon_mem : ∀ c, ∀ q ∈ unitSquare, f (G.coupon c q) ∈ openCube
  exists_upward : ∀ c, ∃ K : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧
    (∀ q ∈ unitSquare, Injective (fderiv ℝ K q) ∧ 0 < (fderiv ℝ K q (0, 1)).2.2) ∧
      IsSameCoupon (fun q : unitSquare => f (G.coupon c q)) (unitSquare.domRestrict K)
  free_end : ∀ i k j, G.endpoint (i, k) = Sum.inr j →
    ∃ top, ∃ p ∈ (if top then B else A).pts, IsCubeEnd f G i k top p
  exists_free_end : ∀ top, ∀ p ∈ (if top then B else A).pts, ∃ i k j,
    G.endpoint (i, k) = Sum.inr j ∧
      f (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) = (p.1.1, p.1.2, level top)

variable {A B : RibbonGraphB.Boundary V}

/-- The ribbon graph `G`, read by `f`, **is the ribbon diagram** `D`. The strands of `G` are the
ribbons of `D`, run in their directions, and the coupons of `G` are those of `D` up to their
parametrisation, with the same colours. Velocity and band vector of `G` and framing vector of `D`
are a right-handed basis, so that the framing vectors of `D` are normals of the bands of `G` on
their front sides. -/
structure CubeMatch (D : RibbonGraphB.Diagram A B) where
  /-- The ribbon of a strand. -/
  ribbon : G.Strand ≃ Fin D.graph.ribbons
  /-- The coupon of the diagram for a coupon of the graph. -/
  coupon : Fin G.numCoupons ≃ Fin D.graph.coupons
  annular_eq : ∀ e, D.graph.annular (ribbon e) = e.isLeft
  dir_eq : ∀ e, D.graph.dir (ribbon e) = true
  colour_eq : ∀ e, D.colouring.ribbon (ribbon e) = G.strandColour e
  strand_eq : ∀ e, ∀ t ∈ G.domain e, D.strand (ribbon e) t = f (G.curve e t)
  deriv_eq : ∀ e, ∀ t ∈ G.domain e,
    deriv (D.strand (ribbon e)) t = readVec f I (G.curve e t) (G.velocity e t)
  framing_pos : ∀ e, ∀ t ∈ G.domain e, 0 < det3 (readVec f I (G.curve e t) (G.velocity e t))
    (readVec f I (G.curve e t) (G.band e t).2) (D.framing (ribbon e) t)
  arrow_eq : ∀ c, Arrow.mk (D.colouring.coupon (coupon c)) = labelArrow (G.label c)
  isSameCoupon : ∀ c, IsSameCoupon (fun q : unitSquare => f (G.coupon c q))
    (unitSquare.domRestrict (D.plaque (coupon c)))

variable {f G} {O : Set M}

/-- Normals along the strands of a graph that runs through the cube: at the places of coupons they
are on the front sides of the squares, and near the free ends they are the framing vectors of the
points of the boundaries. -/
theorem IsThroughCube.exists_framing (hr : G.IsReading f O) (hG : IsThroughCube f G A B)
    (e : G.Strand) :
    ∃ n : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ n ∧ (e.isLeft = true → Periodic n 1) ∧
      (∀ t ∈ G.domain e, 0 < det3 (deriv (hr.strand e) t) (hr.vectors e t) (n t)) ∧
      ∀ i (k : Fin 2), e = Sum.inr i →
        (∀ x, G.endpoint (i, k) = Sum.inl x →
          n ((k : ℕ) : ℝ) = hr.framing e ((k : ℕ) : ℝ)) ∧
        ∀ j, G.endpoint (i, k) = Sum.inr j → ∃ top, ∃ p ∈ (if top then B else A).pts,
          IsCubeEnd f G i k top p ∧ ∀ᶠ t in 𝓝 ((k : ℕ) : ℝ), n t = (p.2.1.1, p.2.1.2, 0) := by
  rcases e with i | i
  · refine ⟨fun t => cross3 (deriv (hr.strand (Sum.inl i)) t) (hr.vectors (Sum.inl i) t),
      RibbonGraphB.ContDiff.cross3 ((contDiff_infty_iff_deriv.1 (hr.contDiff_strand _)).2)
        (hr.contDiff_vectors _), fun _ t => ?_, fun t ht =>
          RibbonGraphB.det3_cross3_pos (hr.linearIndependent _ ht), fun j k hj => by simp at hj⟩
    have hd : deriv (hr.strand (Sum.inl i)) (t + 1) = deriv (hr.strand (Sum.inl i)) t := by
      rw [← deriv_comp_add_const (hr.strand (Sum.inl i)) 1 t]
      exact congrArg (deriv · t) (funext (hr.periodic i).1)
    simp only [hd, (hr.periodic i).2 t]
  have hmem : ∀ k : Fin 2, ((k : ℕ) : ℝ) ∈ G.domain (Sum.inr i) := Canon.arcEnd_mem_Icc
  have hw : ∀ k : Fin 2, ∃ w : ℝ × ℝ × ℝ, 0 < det3 (deriv (hr.strand (Sum.inr i)) ((k : ℕ) : ℝ))
      (hr.vectors (Sum.inr i) ((k : ℕ) : ℝ)) w ∧
      (∀ x, G.endpoint (i, k) = Sum.inl x → w = hr.framing (Sum.inr i) ((k : ℕ) : ℝ)) ∧
      ∀ j, G.endpoint (i, k) = Sum.inr j → ∃ top, ∃ p ∈ (if top then B else A).pts,
        IsCubeEnd f G i k top p ∧ w = (p.2.1.1, p.2.1.2, 0) := fun k => by
    cases hk : G.endpoint (i, k) with
    | inl x =>
      refine ⟨_, ?_, fun _ _ => rfl, fun j hj => by simp at hj⟩
      have hf : hr.framing (Sum.inr i) ((k : ℕ) : ℝ) =
          cross3 (deriv (hr.strand (Sum.inr i)) ((k : ℕ) : ℝ))
            (hr.vectors (Sum.inr i) ((k : ℕ) : ℝ)) := by
        simp [IsReading.framing, IsReading.share_attached hk]
      rw [hf]
      exact RibbonGraphB.det3_cross3_pos (hr.linearIndependent _ (hmem k))
    | inr j =>
      obtain ⟨top, p, hp, hend⟩ := hG.free_end i k j hk
      refine ⟨_, ?_, fun x hx => by simp at hx, fun _ _ => ⟨top, p, hp, hend, rfl⟩⟩
      rw [hr.deriv_strand _ (hmem k), hr.vectors_eq _ (hmem k)]
      exact hend.framing_pos
  choose w hw hatt hfree using hw
  obtain ⟨n, hn, hpos, hend⟩ := exists_normal
    ((contDiff_infty_iff_deriv.1 (hr.contDiff_strand (Sum.inr i))).2)
    (hr.contDiff_vectors (Sum.inr i)) (fun t ht => hr.linearIndependent _ ht)
    (fun e => cond e (w 1) (w 0)) fun e => by
      cases e
      · simpa [level] using hw 0
      · simpa [level] using hw 1
  have hend' : ∀ k : Fin 2, ∀ᶠ t in 𝓝 ((k : ℕ) : ℝ), n t = w k := fun k => by
    have h := hend (decide (k = 1))
    rw [level_decide] at h
    fin_cases k <;> exact h
  refine ⟨n, hn, fun he => by simp at he, hpos, fun j k hj => ?_⟩
  obtain rfl := Sum.inr_injective hj
  refine ⟨fun x hx => (hend' k).self_of_nhds.trans (hatt k x hx), fun j hj => ?_⟩
  obtain ⟨top, p, hp, he, hwp⟩ := hfree k j hj
  exact ⟨top, p, hp, he, (hend' k).mono fun t ht => ht.trans hwp⟩

/-- **Every ribbon graph that is read as running through the cube is a ribbon diagram.** -/
theorem IsThroughCube.exists_diagram (hr : G.IsReading f O) (hG : IsThroughCube f G A B) :
    ∃ D : RibbonGraphB.Diagram A B, Nonempty (CubeMatch f G D) := by
  choose n hn hper hpos hend using hG.exists_framing hr
  choose K hK hKup hKs using hG.exists_upward
  choose σ hσ hσb hσm using hKs
  have hKeq : ∀ c (q : unitSquare), K c q = f (G.coupon c (σ c q)) := fun c q => hσ c q
  have hdom := G.Icc_subset_domain'
  have hcurve : ∀ (e : G.Strand) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → G.curve e s ∈ O := fun e s hs =>
    hr.image_subset (G.curve_mem e (hdom e hs))
  have hcoupon : ∀ c (q : unitSquare), G.coupon c q ∈ O := fun c q =>
    hr.image_subset (G.coupon_mem c q.2)
  refine ⟨{
    graph := G.openGraph
    colouring := labellingEquivColouring V _ (openLabelling G)
    strand := fun ρ => hr.strand (G.ribbonEquiv.symm ρ)
    framing := fun ρ => n (G.ribbonEquiv.symm ρ)
    plaque := K
    boundary_covered := fun top p hp => by
      obtain ⟨i, k, j, hj, hc⟩ := hG.exists_free_end top p hp
      refine ⟨_, G.isFree_openGraph hj, ?_⟩
      simp only [Equiv.symm_apply_apply, level_decide]
      exact (hr.strand_eq _ (Canon.arcEnd_mem_Icc k)).trans hc
    plaque_upward := fun c q hq => (hKup c q hq).2
    strand_contDiff := fun ρ => hr.contDiff_strand _
    framing_contDiff := fun ρ => hn _
    plaque_contDiff := hK
    framing_independent := fun ρ s hs =>
      RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero (hpos _ s (hdom _ hs)).ne'
    plaque_immersion := fun c q hq => (hKup c q hq).1
    annular_periodic := fun ρ hρ => by
      obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
      rw [G.annular_openGraph] at hρ
      simp only [Equiv.symm_apply_apply]
      refine ⟨?_, hper e hρ⟩
      rcases e with i | i
      · exact (hr.periodic i).1
      · simp at hρ
    strand_injective := fun ρ ρ' s s' hs hs' he => by
      obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
      obtain ⟨e', rfl⟩ := G.ribbonEquiv.surjective ρ'
      simp only [Equiv.symm_apply_apply] at he
      rw [hr.strand_eq e (hdom e hs), hr.strand_eq e' (hdom e' hs')] at he
      obtain ⟨rfl, h⟩ := eq_of_curve_eq G hs hs' (hr.injOn (hcurve e hs) (hcurve e' hs') he)
      exact ⟨rfl, h.imp_right fun h => ⟨(G.annular_openGraph _).trans h.1, h.2⟩⟩
    plaque_injective := fun c c' q q' hq hq' he => by
      rw [hKeq c ⟨q, hq⟩, hKeq c' ⟨q', hq'⟩] at he
      have hmem : ∀ x : unitSquare, (x : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := fun x =>
        RibbonSkein.OtherBridge.unitSquare_eq ▸ x.2
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (@G.injOn_coupon (c, σ c ⟨q, hq⟩) (hmem _)
        (c', σ c' ⟨q', hq'⟩) (hmem _) (hr.injOn (hcoupon _ _) (hcoupon _ _) he))
      exact ⟨rfl, congrArg Subtype.val ((σ c).injective (Subtype.ext h2))⟩
    strand_plaque := fun ρ c s q hs hq he => by
      obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
      simp only [Equiv.symm_apply_apply] at he
      rw [hr.strand_eq e (hdom e hs), hKeq c ⟨q, hq⟩] at he
      obtain ⟨i, k, p, rfl, rfl, hp, hqp⟩ := exists_end_of_curve_eq_coupon G hs (c := c)
        (σ c ⟨q, hq⟩).2 (hr.injOn (hcurve e hs) (hcoupon _ _) he)
      refine ⟨decide (k = 1), p.isRight,
        G.mem_portBases.2 ⟨p, rfl, G.portBase_of_endpoint hp⟩, (level_decide k).symm, ?_⟩
      refine (RibbonGraphB.coupon_reparam_snd (hσb c) p.isRight ⟨q, hq⟩).1 ?_
      rw [hqp]
      exact (portPoint_mem_side p).2
    legs_attached := fun c top => by
      obtain ⟨xs, h1, h2, h3⟩ := exists_sortedLT_forall₂ G (c := c) (top := top)
        (P := fun x y => RibbonGraphB.IsLegAt (hr.strand (G.ribbonEquiv.symm x.1))
          (n (G.ribbonEquiv.symm x.1)) (hr.plaque c) x.2 top y) fun p hp => by
        obtain ⟨⟨i, k⟩, hik⟩ := G.endpoint.surjective (Sum.inl ⟨c, p⟩)
        obtain ⟨h1, h2, h3⟩ := hr.isLegAt hik
        rw [G.portBase_of_endpoint hik]
        simp only [Equiv.symm_apply_apply]
        refine ⟨hp ▸ h1, hp ▸ h2, ?_⟩
        rw [level_decide, (hend (Sum.inr i) i k rfl).1 _ hik, ← level_decide]
        exact hp ▸ h3
      refine RibbonGraphB.exists_legs_reparam (hr.contDiff_plaque c) (hK c)
        (fun q hq q' hq' he => ?_) (fun q hq => ?_) (fun q hq => (hKup c q hq).1)
        ⟨σ c, fun q => (hσ c q).trans (hr.plaque_eq c (σ c q).2).symm, hσb c, hσm c⟩
        (γ := fun x : Fin (G.numLoops + G.numEdges) × Bool => hr.strand (G.ribbonEquiv.symm x.1))
        (ν := fun x => n (G.ribbonEquiv.symm x.1)) (e := fun x => x.2) h1 h2 h3
      · have hmem : ∀ x ∈ unitSquare, x ∈ Icc (0 : ℝ × ℝ) 1 := fun x hx =>
          RibbonSkein.OtherBridge.unitSquare_eq ▸ hx
        rw [hr.plaque_eq c hq, hr.plaque_eq c hq'] at he
        exact (Prod.mk.inj (@G.injOn_coupon (c, q) (hmem q hq) (c, q') (hmem q' hq')
          (hr.injOn (hcoupon c ⟨q, hq⟩) (hcoupon c ⟨q', hq'⟩) he))).2
      · intro w w' hw
        rw [hr.fderiv_plaque c hq, hr.fderiv_plaque c hq] at hw
        exact G.immersed_coupon c q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
          (hr.injective_mfderiv _ (hcoupon c ⟨q, hq⟩) hw)
    strand_mem_openCube := fun ρ s hs hfree => by
      obtain ⟨e, rfl⟩ := G.ribbonEquiv.surjective ρ
      simp only [Equiv.symm_apply_apply]
      rw [hr.strand_eq e (hdom e hs)]
      refine hG.curve_mem e s (hdom e hs) ?_
      rintro i k j hj rfl
      rw [← level_decide k]
      exact hfree _ (G.isFree_openGraph hj)
    plaque_mem_openCube := fun c q hq => by
      rw [hKeq c ⟨q, hq⟩]
      exact hG.coupon_mem c _ (σ c ⟨q, hq⟩).2
    free_end := fun ρ hρ => by
      obtain ⟨i, k, j, rfl, hj⟩ := G.exists_end_of_isFree hρ
      obtain ⟨top, p, hp, he, hv⟩ := (hend (Sum.inr i) i k rfl).2 j hj
      have hk : ((k : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc k
      refine ⟨top, p, hp, ?_, ?_, ?_⟩
      · exact (congrArg G.strandColour (G.ribbonEquiv.symm_apply_apply (Sum.inr i))).trans
          he.colour_eq
      · refine he.upward_eq.trans ?_
        show (decide (k = 1) == top) = ((decide (k = 1) == true) == top)
        cases decide (k = 1) <;> rfl
      · simp only [Equiv.symm_apply_apply, RibbonGraphB.IsVerticalEnd, level_decide]
        refine ⟨(hr.strand_eq _ hk).trans he.curve_eq, hv.self_of_nhds, ?_⟩
        filter_upwards [he.vertical, nhdsWithin_le_nhds hv, self_mem_nhdsWithin] with t h1 h2 ht
        rw [hr.strand_eq _ ht]
        exact ⟨h1.1, h1.2, h2.trans hv.self_of_nhds.symm⟩ }, ?_⟩
  refine ⟨{
    ribbon := G.ribbonEquiv
    coupon := Equiv.refl _
    annular_eq := G.annular_openGraph
    dir_eq := fun _ => rfl
    colour_eq := fun e => congrArg G.strandColour (G.ribbonEquiv.symm_apply_apply e)
    strand_eq := fun e t ht => ?_
    deriv_eq := fun e t ht => ?_
    framing_pos := fun e t ht => ?_
    arrow_eq := fun c => arrow_labellingEquivColouring (openLabelling G) c
    isSameCoupon := fun c => ⟨σ c, hσ c, hσb c, hσm c⟩ }⟩
  · show hr.strand (G.ribbonEquiv.symm (G.ribbonEquiv e)) t = _
    rw [Equiv.symm_apply_apply]
    exact hr.strand_eq e ht
  · show deriv (hr.strand (G.ribbonEquiv.symm (G.ribbonEquiv e))) t = _
    rw [Equiv.symm_apply_apply]
    exact hr.deriv_strand e ht
  · show 0 < det3 _ _ (n (G.ribbonEquiv.symm (G.ribbonEquiv e)) t)
    rw [Equiv.symm_apply_apply, ← hr.deriv_strand e ht, ← hr.vectors_eq e ht]
    exact hpos e t ht

end Canon.EmbeddedRibbonGraph

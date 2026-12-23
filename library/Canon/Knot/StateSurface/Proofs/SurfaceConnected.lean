/-
The open all-A state surface of a connected diagram is path connected.
-/
import Canon.Knot.StateSurface
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.SkeinStructure.StateSurface.UpperRegion

/-!
# The open state surface of a connected diagram

Every disc of an all-`A` state surface, without the link, is path connected, and so is every
half-twisted band, and a band meets the discs through the middle of its corner segments. If the
discs fell into two classes with no band between them, the state circles of one class with the
boxes of their bands and those of the other class would split the plane curves of the diagram into
two disjoint closed sets. A connected code presents only connected pictures, so this does not
happen.

## Main results

* `SkeinStructure.StateSurface.isPreconnected_iUnion_range_of_presents`
* `SkeinStructure.StateSurface.isPathConnected_diff_carrier`
-/

noncomputable section

open scoped Manifold
open Set Metric Diagram Diagram.PlaneDiagram

namespace SkeinStructure.StateSurface

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The curves of a plane diagram presented by a connected code form a connected set. -/
theorem isPreconnected_iUnion_range_of_presents (h : P.Presents o D) (hc : P.IsConnected) :
    IsPreconnected (⋃ i, range (D i)) := by
  by_cases hn : P.numCrossings = 0
  · obtain ⟨rfl, -⟩ := eq_one_of_isConnected_of_numCrossings_eq_zero h hc hn
    rw [iUnion_congr fun i : Fin 1 => congrArg (fun i => range (D i)) (Subsingleton.elim i 0),
      iUnion_const]
    exact isPreconnected_range (D.contDiff 0).continuous
  obtain ⟨hl, hconn⟩ := hc.resolve_left fun h' => hn h'.1
  obtain ⟨comp, par, hm⟩ := h
  refine IsPreconnected.iUnion_of_reflTransGen
    (fun i => isPreconnected_range (D.contDiff i).continuous) fun i j => ?_
  set r : Fin n → Fin n → Prop := fun i j => (range (D i) ∩ range (D j)).Nonempty
  have hsame : ∀ c a b, Relation.ReflTransGen r (comp (c, a)) (comp (c, b)) := fun c a b =>
    .single ⟨D (comp (c, a)) (par (c, a)), mem_range_self _, par (c, b),
      (hm.apply_dart c b).trans (hm.apply_dart c a).symm⟩
  have hedge : ∀ d, comp (P.edge d) = comp d := fun d => by
    cases hd : o.out d with
    | true => exact (hm.2.2.2.2.2.1 d hd).choose_spec.2.1.1
    | false =>
      have h' : o.out (P.edge d) = true := by rw [o.out_edge, hd]; rfl
      have := (hm.2.2.2.2.2.1 _ h').choose_spec.2.1.1
      rw [P.edge_edge] at this
      exact this.symm
  have hstep : ∀ c c' a, (P.edge (c, a)).1 = c' →
      Relation.ReflTransGen r (comp (c, 0)) (comp (c', 0)) := by
    rintro c c' a rfl
    refine (hsame c 0 a).trans ?_
    rw [← hedge (c, a)]
    exact hsame (P.edge (c, a)).1 _ 0
  have key : ∀ {c c'} (_ : SimpleGraph.Walk (SimpleGraph.fromRel fun c c' : P.Crossing =>
      ∃ a, (P.edge (c, a)).1 = c') c c'),
      Relation.ReflTransGen r (comp (c, 0)) (comp (c', 0)) := by
    intro c c' p
    induction p with
    | nil => exact .refl
    | cons h p ih =>
      refine Relation.ReflTransGen.trans ?_ ih
      obtain ⟨a, ha⟩ | ⟨a, ha⟩ := ((SimpleGraph.fromRel_adj _ _ _).1 h).2
      · exact hstep _ _ a ha
      · have : Std.Symm r := ⟨fun _ _ ⟨v, hv, hv'⟩ => ⟨v, hv', hv⟩⟩
        exact Relation.ReflTransGen.stdSymm.symm _ _ (hstep _ _ a ha)
  -- every component passes through a crossing
  have hmeet : ∀ i, ∃ c a, comp (c, a) = i := fun i => by
    by_contra hi
    push Not at hi
    have hfree := hm.loops_eq
    rw [hl] at hfree
    have : Nonempty {i : Fin n // ∀ t, D i t ∉ D.crossings} := ⟨⟨i, fun t ht => by
      obtain ⟨c, -, hct⟩ := hm.bijOn.surjOn ht
      rcases D.sameParam_or_sameParam (hm.apply_eq c) hct.symm (hm.not_sameParam c) with h' | h'
      · exact hi c 0 h'.1.symm
      · exact hi c 1 h'.1.symm⟩⟩
    exact Nat.card_pos.ne hfree
  obtain ⟨c, a, rfl⟩ := hmeet i
  obtain ⟨c', b, rfl⟩ := hmeet j
  exact ((hsame c a 0).trans ((hconn.preconnected c c').elim key)).trans (hsame c' 0 b)

/-- The open all-`A` state surface of a connected diagram is path connected, in space and in the
sphere. -/
theorem isPathConnected_diff_carrier (h : P.Presents o D) (hc : P.IsConnected)
    (hF : D.IsAllAStateSurface L F) :
    IsPathConnected (F \ L.carrier) ∧
      IsPathConnected (Knot.stereoInv '' F \ L.toSphere.carrier) := by
  suffices hY : IsPathConnected (F \ L.carrier) by
    refine ⟨hY, ?_⟩
    rw [Knot.Link.carrier_toSphere, ← image_sdiff Knot.stereoInv_injective]
    exact hY.image Knot.contMDiff_stereoInv.continuous
  obtain ⟨hproj, φ, a, b, hbox, hdisj, hflat, m, Δ, hΔ, -, hdiscs, hneg, hrim, hseam, rfl⟩ := hF
  set Y := ((⋃ j, range (Δ j)) ∪ ⋃ x, band (φ x) (a x) (b x)) \ L.carrier with hY
  let bandMap : D.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x p =>
    lift (φ x ((1 - p.2) * p.1, -(p.2 * p.1))) ((1 - p.2) * a x p.1 + p.2 * b x (-p.1))
  have harc : ∀ x p, p ∈ L.carrier → vertProj p ∈ φ x '' square →
      (∃ s ∈ Icc (-1 : ℝ) 1, p = lift (φ x (s, 0)) (a x s)) ∨
        ∃ s ∈ Icc (-1 : ℝ) 1, p = lift (φ x (0, s)) (b x s) := fun x p hp hq => by
    have := ((Set.ext_iff.1 (hbox x).2.2.2.2.2.2.2.2.2.2.2 p).1 ⟨hp, hq⟩)
    rcases this with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    exacts [.inl ⟨s, hs, rfl⟩, .inr ⟨s, hs, rfl⟩]
  -- a band without the link is the image of an open strip
  have hband : ∀ x, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, bandMap x p ∈ Y := by
    rintro x ⟨s, u⟩ ⟨hs, hu0, hu1⟩
    have hsq : ((1 - u) * s, -(u * s)) ∈ square := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hs.1, hs.2]
    refine ⟨.inr (mem_iUnion.2 ⟨x, s, hs, u, ⟨hu0.le, hu1.le⟩, rfl⟩), fun hL => ?_⟩
    have hq : vertProj (bandMap x (s, u)) ∈ φ x '' square := ⟨_, hsq, (vertProj_lift _ _).symm⟩
    have hinj : InjOn (φ x) square := (hbox x).2.2.1
    have hab := (hbox x).2.2.2.2.2.2.2.2.2.2.1 0 (by norm_num)
    rcases harc x _ hL hq with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · have h1 := congrArg vertProj he
      simp only [bandMap, vertProj_lift] at h1
      have h2 := Prod.ext_iff.1 (hinj hsq ⟨ht, by norm_num⟩ h1)
      have hs0 : s = 0 := by nlinarith [h2.2]
      subst hs0
      simp only [mul_zero, neg_zero] at h2
      have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
      simp [bandMap, lift, ← h2.1] at h3
      nlinarith
    · have h1 := congrArg vertProj he
      simp only [bandMap, vertProj_lift] at h1
      have h2 := Prod.ext_iff.1 (hinj hsq ⟨by norm_num, ht⟩ h1)
      have hs0 : s = 0 := by nlinarith [h2.1]
      subst hs0
      simp only [mul_zero, neg_zero] at h2
      have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
      simp [bandMap, lift, ← h2.2] at h3
      nlinarith
  have hbandJ : ∀ x, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ∀ p' ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, JoinedIn Y (bandMap x p) (bandMap x p') := by
    intro x p hp p' hp'
    have hcont : Continuous (bandMap x) := by
      have := (hbox x).2.1.continuous
      have := (hbox x).2.2.2.2.1
      have := (hbox x).2.2.2.2.2.1
      exact liftHomeo.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    exact (((convex_Icc _ _).prod (convex_Ioo _ _)).isPathConnected
      ⟨p, hp⟩ |>.joinedIn p hp p' hp' |>.map hcont).mono (by
        rintro _ ⟨q, hq, rfl⟩; exact hband x q hq)
  -- a point of a disc off the link is joined to the middle of the disc
  let mid : Fin m → EuclideanSpace ℝ (Fin 3) := fun j => Δ j ⟨0, by simp⟩
  have hopen : ∀ j (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → Δ j z ∈ Y := fun j z hz => by
    refine ⟨.inl (mem_iUnion.2 ⟨j, z, rfl⟩), fun hL => ?_⟩
    have hz0 : Δ j z 2 ≠ 0 := fun h0 => hz.ne ((hneg j z).2.1 h0)
    obtain ⟨x, hx⟩ : ∃ x, vertProj (Δ j z) ∈ φ x '' square := by
      by_contra hne
      push Not at hne
      exact hz0 (hflat _ hL hne)
    have hmem : Δ j z ∈ band (φ x) (a x) (b x) := by
      rcases harc x _ hL hx with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
      · exact ⟨s, hs, 0, by norm_num, by rw [he]; simp⟩
      · exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1, by norm_num, by rw [he]; simp⟩
    obtain ⟨q, -, hq⟩ := hseam j x ⟨mem_range_self z, hmem⟩
    exact hz0 (by rw [← hq]; simp [lift])
  have hdiscJ : ∀ j (z : closedBall (0 : ℂ) 1), Δ j z ∉ L.carrier →
      JoinedIn Y (Δ j z) (mid j) := fun j z hz => by
    let g : ℝ → closedBall (0 : ℂ) 1 := fun t =>
      ⟨(1 - (projIcc 0 1 zero_le_one t : ℝ)) • (z : ℂ), by
        obtain ⟨h0, h1⟩ := (projIcc 0 1 zero_le_one t).2
        have := mem_closedBall_zero_iff.1 z.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_one₀ (by linarith) (norm_nonneg _) this⟩
    have hg0 : g 0 = z := Subtype.ext (by simp [g])
    have hg1 : g 1 = ⟨0, by simp⟩ := Subtype.ext (by simp [g])
    refine JoinedIn.ofLine (f := fun t => Δ j (g t)) ?_ (by rw [hg0]) (by simp only [hg1, mid]) ?_
    · exact ((hΔ j).continuous.comp (Continuous.subtype_mk (by fun_prop) _)).continuousOn
    · rintro _ ⟨t, ht, rfl⟩
      show Δ j (g t) ∈ Y
      rcases ht.1.eq_or_lt with rfl | hlt
      · rw [hg0]
        exact ⟨.inl (mem_iUnion.2 ⟨j, mem_range_self _⟩), hz⟩
      · refine hopen j _ ?_
        have := mem_closedBall_zero_iff.1 z.2
        simp only [g, projIcc_of_mem _ ht]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
        nlinarith [norm_nonneg (z : ℂ), ht.2]
  -- a seam point of a band and a disc through it
  have hseamJ : ∀ x s, (s = 1 ∨ s = -1) → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j,
      lift (φ x ((1 - u) * s, -(u * s))) 0 ∈ range (Δ j) →
        JoinedIn Y (mid j) (bandMap x (0, 1 / 2)) := by
    rintro x s hs u hu j ⟨z, hz⟩
    have hs' : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨-, -, -, -, -, -, ha1, ha2, hb1, hb2, -, -⟩ := hbox x
    have hpt : bandMap x (s, u) = Δ j z := by
      rw [hz]
      rcases hs with rfl | rfl <;> simp [bandMap, ha1, ha2, hb1, hb2]
    exact (hdiscJ j z (hpt ▸ (hband x (s, u) ⟨hs', hu⟩).2)).symm.trans
      (hpt ▸ hbandJ x (s, u) ⟨hs', hu⟩ (0, 1 / 2) ⟨by norm_num, by norm_num, by norm_num⟩)
  have hflat0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => lift q 0 :=
    liftHomeo.continuous.comp (continuous_id.prodMk continuous_const)
  -- the two classes of discs and boxes
  let rim : Fin m → Set (EuclideanSpace ℝ (Fin 2)) := fun j =>
    (fun q => lift q 0) ⁻¹' (Δ j '' {z | ‖(z : ℂ)‖ = 1})
  have hrimc : ∀ j, IsClosed (rim j) := fun j =>
    ((isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      (hΔ j).continuous).isClosed.preimage hflat0
  have hcurve : ∀ q ∈ (((⋃ i, range (D i)) \ ⋃ x, φ x '' square) ∪ ⋃ x, φ x '' cornerSegments),
      ∃ j, q ∈ rim j := fun q hq => by
    have h' : lift q 0 ∈ ⋃ j, Δ j '' {z | ‖(z : ℂ)‖ = 1} := hrim ▸ mem_image_of_mem _ hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    exact ⟨j, hj⟩
  obtain ⟨j₀⟩ : Nonempty (Fin m) := by
    obtain ⟨q, hq⟩ : ((((⋃ i, range (D i)) \ ⋃ x, φ x '' square) ∪
        ⋃ x, φ x '' cornerSegments)).Nonempty := by
      by_cases hx : Nonempty D.crossings
      · exact ⟨_, .inr (mem_iUnion.2 ⟨hx.some, (1, 0), ⟨1, 0, .inl rfl, by norm_num, by simp⟩,
          rfl⟩)⟩
      · rw [not_nonempty_iff] at hx
        obtain ⟨i⟩ : Nonempty (Fin n) := by
          by_cases hn : P.numCrossings = 0
          · exact ⟨⟨0, by linarith [(eq_one_of_isConnected_of_numCrossings_eq_zero h hc hn).1]⟩⟩
          · obtain ⟨comp, -, -⟩ := h
            exact ⟨comp (⟨0, Nat.pos_of_ne_zero hn⟩, 0)⟩
        exact ⟨D i 0, .inl ⟨mem_iUnion.2 ⟨i, mem_range_self _⟩, by simp⟩⟩
    exact ⟨(hcurve q hq).choose⟩
  let A : Fin m → Prop := fun j => JoinedIn Y (mid j₀) (mid j)
  let B : D.crossings → Prop := fun x => JoinedIn Y (mid j₀) (bandMap x (0, 1 / 2))
  let cross : D.crossings → Set (EuclideanSpace ℝ (Fin 2)) := fun x =>
    (fun s => φ x (s, 0)) '' Icc (-1) 1 ∪ (fun s => φ x (0, s)) '' Icc (-1) 1
  have hcrossc : ∀ x, IsClosed (cross x) := fun x => by
    have := (hbox x).2.1.continuous
    exact ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))).isClosed
  -- a corner of a box lies on circles of its class
  have hcorner : ∀ x, ∀ p ∈ cornerSegments, ∀ j, φ x p ∈ rim j → (A j ↔ B x) := by
    rintro x _ ⟨s, u, hs, hu, rfl⟩ j hj
    obtain ⟨k, hk, hkj⟩ : ∃ k, (A k ↔ B x) ∧ φ x ((1 - u) * s, -(u * s)) ∈ rim k := by
      have hcl : IsClosed {v : ℝ | ∃ k, (A k ↔ B x) ∧ φ x ((1 - v) * s, -(v * s)) ∈ rim k} := by
        simp only [ofPred_exists]
        refine isClosed_iUnion_of_finite fun k => ?_
        by_cases hk : A k ↔ B x
        · simp only [hk, true_and]
          have := (hbox x).2.1.continuous
          exact (hrimc k).preimage (by fun_prop)
        · simp only [hk, false_and]
          exact isClosed_empty
      have hsub : Ioo (0 : ℝ) 1 ⊆ {v : ℝ | ∃ k, (A k ↔ B x) ∧
          φ x ((1 - v) * s, -(v * s)) ∈ rim k} := fun v hv => by
        obtain ⟨k, hk⟩ := hcurve (φ x ((1 - v) * s, -(v * s)))
          (.inr (mem_iUnion.2 ⟨x, _, ⟨s, v, hs, Ioo_subset_Icc_self hv, rfl⟩, rfl⟩))
        obtain ⟨z, -, hz⟩ := id hk
        have hJ := hseamJ x s hs v hv k ⟨z, hz⟩
        exact ⟨k, ⟨fun h' => h'.trans hJ, fun h' => h'.trans hJ.symm⟩, hk⟩
      have := hcl.closure_subset_iff.2 hsub
      rw [closure_Ioo zero_ne_one] at this
      exact this hu
    obtain rfl : j = k := by
      by_contra hjk
      exact Set.disjoint_left.1 ((hdiscs hjk).mono (image_subset_range _ _)
        (image_subset_range _ _)) hj hkj
    exact hk
  have hall : ∀ j, A j := by
    let Q : Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun t =>
      (⋃ j ∈ {j | A j ↔ t = true}, rim j) ∪ ⋃ x ∈ {x | B x ↔ t = true}, cross x
    have hQc : ∀ t, IsClosed (Q t) := fun t => by
      have hfin : Finite D.crossings := by
        obtain ⟨comp, par, hm⟩ := h
        exact ((Set.finite_univ.image _).subset hm.bijOn.surjOn).to_subtype
      exact ((toFinite _).isClosed_biUnion fun j _ => hrimc j).union
        ((toFinite _).isClosed_biUnion fun x _ => hcrossc x)
    have hcross_sq : ∀ x, cross x ⊆ φ x '' square := fun x => by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      exacts [⟨_, ⟨hs, by norm_num⟩, rfl⟩, ⟨_, ⟨by norm_num, hs⟩, rfl⟩]
    -- a circle meets a box in its corners only
    have hmeet : ∀ j x q, q ∈ rim j → q ∈ φ x '' square → ∃ p ∈ cornerSegments, φ x p = q := by
      intro j x q hj hq
      have hmem : lift q 0 ∈ (fun q => lift q 0) '' (((⋃ i, range (D i)) \ ⋃ x, φ x '' square) ∪
          ⋃ x, φ x '' cornerSegments) := hrim ▸ mem_iUnion.2 ⟨j, hj⟩
      obtain ⟨q', hq', he⟩ := hmem
      obtain rfl : q' = q := by
        have := congrArg vertProj he
        rwa [vertProj_lift, vertProj_lift] at this
      rcases hq' with ⟨-, hnot⟩ | hq'
      · exact absurd (mem_iUnion.2 ⟨x, hq⟩) hnot
      · obtain ⟨y, p, hp, rfl⟩ := mem_iUnion.1 hq'
        obtain rfl : x = y := by
          by_contra hxy
          refine Set.disjoint_left.1 (hdisj hxy) hq ⟨p, ?_, rfl⟩
          obtain ⟨s, u, hs, hu, rfl⟩ := hp
          rcases hs with rfl | rfl <;> constructor <;> constructor <;> linarith [hu.1, hu.2]
        exact ⟨p, hp, rfl⟩
    by_contra hne
    push Not at hne
    obtain ⟨j₁, hj₁⟩ := hne
    have hcov : (⋃ i, range (D i)) ⊆ Q true ∪ Q false := by
      intro q hq
      by_cases hb : q ∈ ⋃ x, φ x '' square
      · obtain ⟨x, hx⟩ := mem_iUnion.1 hb
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
        have hx' : D i t ∈ cross x := by
          rw [hproj.1] at hx ⊢
          rcases harc x _ (mem_iUnion.2 ⟨i, mem_range_self t⟩) hx with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
          · exact .inl ⟨s, hs, by rw [he, vertProj_lift]⟩
          · exact .inr ⟨s, hs, by rw [he, vertProj_lift]⟩
        by_cases hB : B x
        · exact .inl (.inr (mem_biUnion (show x ∈ {x | B x ↔ true = true} by simp [hB]) hx'))
        · exact .inr (.inr (mem_biUnion (show x ∈ {x | B x ↔ false = true} by simp [hB]) hx'))
      · obtain ⟨j, hj⟩ := hcurve q (.inl ⟨hq, hb⟩)
        by_cases hA : A j
        · exact .inl (.inl (mem_biUnion (show j ∈ {j | A j ↔ true = true} by simp [hA]) hj))
        · exact .inr (.inl (mem_biUnion (show j ∈ {j | A j ↔ false = true} by simp [hA]) hj))
    have hhit : ∀ t, (∃ j, A j ↔ t = true) → ((⋃ i, range (D i)) ∩ Q t).Nonempty := by
      rintro t ⟨j, hj⟩
      have hmem : Δ j ⟨1, by simp⟩ ∈ (fun q => lift q 0) '' (((⋃ i, range (D i)) \
          ⋃ x, φ x '' square) ∪ ⋃ x, φ x '' cornerSegments) :=
        hrim ▸ mem_iUnion.2 ⟨j, ⟨1, by simp⟩, by simp, rfl⟩
      obtain ⟨q, hq, he⟩ := hmem
      have hqj : q ∈ rim j := ⟨_, by simp, he.symm⟩
      rcases hq with ⟨hq, -⟩ | hq
      · exact ⟨q, hq, .inl (mem_biUnion hj hqj)⟩
      · obtain ⟨x, p, hp, rfl⟩ := mem_iUnion.1 hq
        refine ⟨φ x (0, 0), ?_, .inr (mem_biUnion ((hcorner x p hp j hqj).symm.trans hj)
          (.inl ⟨0, by norm_num, rfl⟩))⟩
        rw [(hbox x).1]
        obtain ⟨i, -, t', -, he, -, -⟩ := x.2
        exact mem_iUnion.2 ⟨i, t', he⟩
    obtain ⟨q, -, hq₁, hq₂⟩ := isPreconnected_closed_iff.1
      (isPreconnected_iUnion_range_of_presents h hc) (Q true) (Q false) (hQc _) (hQc _) hcov
      (hhit true ⟨j₀, iff_of_true (JoinedIn.refl (hopen j₀ _ (by simp))) rfl⟩)
      (hhit false ⟨j₁, iff_of_false hj₁ Bool.false_ne_true⟩)
    have hbad : ∀ j x, q ∈ rim j → q ∈ cross x → (A j ↔ B x) := fun j x hj hx => by
      obtain ⟨p, hp, rfl⟩ := hmeet j x q hj (hcross_sq x hx)
      exact hcorner x p hp j hj
    rcases hq₁ with h₁ | h₁ <;> obtain ⟨v, hv, hqv⟩ := mem_iUnion₂.1 h₁ <;>
      rcases hq₂ with h₂ | h₂ <;> obtain ⟨w, hw, hqw⟩ := mem_iUnion₂.1 h₂ <;>
      simp only [mem_ofPred_eq, iff_true, Bool.false_eq_true, iff_false] at hv hw
    · obtain rfl : v = w := by
        by_contra hvw
        exact Set.disjoint_left.1 ((hdiscs hvw).mono (image_subset_range _ _)
          (image_subset_range _ _)) hqv hqw
      exact hw hv
    · exact hw ((hbad v w hqv hqw).1 hv)
    · exact hw ((hbad w v hqw hqv).2 hv)
    · obtain rfl : v = w := by
        by_contra hvw
        exact Set.disjoint_left.1 (hdisj hvw) (hcross_sq v hqv) (hcross_sq w hqw)
      exact hw hv
  refine ⟨mid j₀, hopen j₀ _ (by simp), fun {p} hp => ?_⟩
  obtain ⟨hp | hp, hpL⟩ := id hp
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
    exact (hall j).trans (hdiscJ j z hpL).symm
  · obtain ⟨x, s, hs, u, hu, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨-, -, -, -, -, -, -, ha2, hb1, -, -, hcar⟩ := hbox x
    have hsub : ∀ p ∈ (fun s => lift (φ x (s, 0)) (a x s)) '' Icc (-1) 1 ∪
        (fun s => lift (φ x (0, s)) (b x s)) '' Icc (-1) 1, p ∈ L.carrier :=
      fun p hp => ((Set.ext_iff.1 hcar p).2 hp).1
    rcases hu.1.eq_or_lt with rfl | h0
    · exact absurd (hsub _ (.inl ⟨s, hs, by simp⟩)) hpL
    rcases hu.2.eq_or_lt with rfl | h1
    · exact absurd (hsub _ (.inr ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp⟩)) hpL
    obtain ⟨j, hj⟩ := hcurve (φ x ((1 - 1 / 2) * 1, -(1 / 2 * 1)))
      (.inr (mem_iUnion.2 ⟨x, _, ⟨1, 1 / 2, .inl rfl, by norm_num, rfl⟩, rfl⟩))
    obtain ⟨z, -, hz⟩ := hj
    exact ((hall j).trans (hseamJ x 1 (.inl rfl) (1 / 2) ⟨by norm_num, by norm_num⟩ j
      ⟨z, hz⟩)).trans (hbandJ x _ ⟨by norm_num, by norm_num, by norm_num⟩ (s, u) ⟨hs, h0, h1⟩)

end SkeinStructure.StateSurface

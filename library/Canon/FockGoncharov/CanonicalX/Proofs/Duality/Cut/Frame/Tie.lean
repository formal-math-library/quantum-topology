import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Point

/-!
# The tie of a frame

When every main weight is large, every tie is close to a multiple of the value of its class and
the thresholds hold, the shear of the point of a frame is tied on every component, so the segment
criterion holds there.

## Main definitions

* `IsTieData`: the conditions on the main weights and ties.

## Main results

* `IsFrame.rightLeftNonpos_framePoint`: the segment criterion at such a point.
* `IsFrame.strictStates_framePoint`: strict states, given rigidity.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E} {L : List (E × E)}
  {κ s : (E → ℤ) → ℤ} {t : Branch E} {d : E × Bool}

/-- The numerical conditions on the main weights and ties of a frame at an exponent. -/
structure IsTieData (L : List (E × E)) (T : List (Tree E)) (m : E → ℤ) (κ s : (E → ℤ) → ℤ)
    (K R N B : ℤ) : Prop where
  /-- The tie is small against its multiplier. -/
  small : 60 * R * N ≤ K
  /-- The bound on the entries. -/
  two_le : 2 ≤ N
  /-- The ties of the bands. -/
  band : ∀ p ∈ L, 0 ≤ m p.1 + m p.2 ∧ m p.1 ≤ 0 ∧ m p.1 + m p.2 - m p.1 ≤ N ∧
    Tied K R (m p.1 + m p.2) (s (bandClass p.1 p.2)) ∧ |s (bandClass p.1 p.2)| ≤ B ∧
    B * (5 * N + 2 * (parts T).length + 5) ≤ κ (bandClass p.1 p.2)
  /-- The ties of the parts. -/
  tie : ∀ q ∈ parts T, Tied K R (value m q.2) (s q.2.vec) ∧ |s q.2.vec| ≤ B
  /-- The thresholds and main weights of the nodes. -/
  node : ∀ q ∈ parts T, ∀ p₁ p₂ t₁ t₂, q.2 = Branch.node p₁ p₂ t₁ t₂ →
    0 ≤ m p₁.1 ∧ m p₂.1 + value m t₂ ≤ 0 ∧ 0 ≤ value m q.2 ∧
      value m t₁ + value m t₂ + m p₁.1 - m p₂.1 + 2 ≤ N ∧ 100 * K * N + B ≤ 2 * κ q.2.vec
  /-- The bound on the ties is not negative. -/
  nonneg : 0 ≤ B

variable {T : List (Tree E)} {Nonneg : (E → ℤ) → Prop} {m : E → ℤ} {K R N B : ℤ}

/-- The shear of all the trees at the edges of a band is bounded by the ties. -/
theorem abs_shear_sum_trees_le (T : List (Tree E))
    (hT : ∀ c ∈ T, IsOffBands L c.root.1 ∧ c.left.Hangs Γ c.root ∧
      c.right.Hangs Γ (otherEnd c.root) ∧ c.left.OnBands L ∧ c.right.OnBands L)
    (hB : ∀ q ∈ parts T, |s q.2.vec| ≤ B) {e : E} (he : ¬ IsOffBands L e) :
    |shear Γ (T.map fun c => c.left.point κ s + c.right.point κ s).sum e| ≤
      2 * B * (parts T).length := by
  induction T with
  | nil => simp [parts, shear_zero]
  | cons a T ih =>
    obtain ⟨ha, h1, h2, o1, o2⟩ := hT a List.mem_cons_self
    have hmem : ∀ q, q ∈ a.parts ∨ q ∈ parts T → q ∈ parts (a :: T) := fun q hq => by
      simpa [parts] using hq
    have i1 := abs_shear_point_le (κ := κ) (s := s) (B := B) h1 ha o1
      (fun q hq => hB q (hmem q (Or.inl (List.mem_append_left _ hq)))) he
    have i2 := abs_shear_point_le (κ := κ) (s := s) (B := B) h2 ha o2
      (fun q hq => hB q (hmem q (Or.inl (List.mem_append_right _ hq)))) he
    have i3 := ih (fun c hc => hT c (List.mem_cons_of_mem _ hc))
      fun q hq => hB q (hmem q (Or.inr hq))
    rw [List.map_cons, List.sum_cons, shear_add, shear_add, Pi.add_apply, Pi.add_apply]
    simp only [parts, List.flatMap_cons, Tree.parts, List.length_append]
    push_cast
    calc _ ≤ |shear Γ (a.left.point κ s) e| + |shear Γ (a.right.point κ s) e| +
          |shear Γ (T.map fun c => c.left.point κ s + c.right.point κ s).sum e| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        simp only [parts] at i3
        linarith

/-- **The segment criterion at the point of a frame.** -/
theorem IsFrame.rightLeftNonpos_framePoint (hF : IsFrame Γ L T Nonneg)
    (hD : ∀ h, Nonneg h → 0 ≤ pairing h m) (hd : IsTieData L T m κ s K R N B) :
    RightLeftNonpos Γ m (shear Γ (framePoint L T κ s)) := by
  set v := framePoint L T κ s with hvdef
  have hL := hF.bands
  have hOn : ∀ c ∈ T, c.left.OnBands L ∧ c.right.OnBands L := fun c hc =>
    ⟨(hF.tree c hc).2.2.2.1, (hF.tree c hc).2.2.2.2.1⟩
  have hband : ∀ p ∈ L, v p.1 - v p.2 = 2 * s (bandClass p.1 p.2) := fun p hp => by
    obtain ⟨b1, b2⟩ := bandsPoint_band (κ := κ) (s := s) hL hp
    have hsym := sum_trees_band (κ := κ) (s := s) hL hp T hOn
    simp only [hvdef, framePoint, Pi.add_apply, b1, b2, hsym]
    ring
  have hN := hd.two_le
  refine rightLeftNonpos_of_tiedComponents (σ := halfDiff Γ v) (K := K) (R := R) (N := N) hL
    (fun p hp => ?_) fun e he => ?_
  · obtain ⟨hb, hz, hN', ⟨hl, hu, hzero⟩, hsB, hκ⟩ := hd.band p hp
    refine ⟨hb, hz, fun j hj => ?_⟩
    have hbd := hL.2 p hp
    obtain ⟨s1, s0⟩ := hbd.shear_eq v
    have hW0 : shear Γ v p.1 ≤ -2 * κ (bandClass p.1 p.2) + 2 * s (bandClass p.1 p.2) +
        2 * B * (parts T).length := by
      have hoff : ∀ i, IsOffBands L (Γ.rot (Γ.rot (p.2, i))).1 := fun i => by
        have e1 : Γ.rot (p.2, i) = (p.1, (Γ.rot (p.2, i)).2) := Prod.ext (hbd.rot_fst i) rfl
        rw [e1]
        exact hL.leg_isOffBands hp _
      have he : ¬ IsOffBands L p.1 := fun h => (h p hp).1 rfl
      have ht := abs_le.1 (abs_shear_sum_trees_le (κ := κ) T
        (fun c hc => ⟨(hF.tree c hc).1, (hF.tree c hc).2.1, (hF.tree c hc).2.2.1,
          (hF.tree c hc).2.2.2.1, (hF.tree c hc).2.2.2.2.1⟩)
        (fun q hq => (hd.tie q hq).2) he)
      rw [hvdef, framePoint, shear_add, Pi.add_apply, (hbd.shear_eq (bandsPoint L κ s)).2,
        pairing_beforeEnds, bandsPoint_eq_zero (hoff false), bandsPoint_eq_zero (hoff true),
        (bandsPoint_band hL hp).2]
      linarith [ht.2]
    have hsum : shear Γ v p.1 + shear Γ v p.2 = 4 * s (bandClass p.1 p.2) := by
      rw [s0, s1]
      linarith [hband p hp]
    rw [hsum]
    set σ := s (bandClass p.1 p.2)
    have hσ := abs_le.1 hsB
    have hB0 := hd.nonneg
    have hlen : (0 : ℤ) ≤ (parts T).length := by positivity
    rcases hb.eq_or_lt with h0 | h0
    · have hσ0 := hzero h0.symm
      have : (j : ℤ) * (4 * σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      nlinarith
    · have hjle : (j : ℤ) ≤ j * (m p.1 + m p.2) := le_mul_of_one_le_right (by positivity) h0
      have : (j : ℤ) * (4 * σ) ≤ 2 * N * (4 * B) := by
        calc (j : ℤ) * (4 * σ) ≤ j * (4 * B) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ 2 * N * (4 * B) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  · have hR : 0 ≤ R → 2 * R ≤ K := fun h => by
      have := hd.small
      have : R * 2 ≤ R * N := mul_le_mul_of_nonneg_left hN h
      linarith
    rcases hF.cover e he with ⟨c, hc, hec⟩ | ⟨C, hC, heC⟩
    · obtain ⟨hroot, h1, h2, o1, o2, hout⟩ := hF.tree c hc
      have hn := hF.nodup
      have hnc : c.edges.Nodup := by
        rw [List.nodup_flatMap] at hn
        exact hn.1 c hc
      simp only [Tree.edges, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnc
      obtain ⟨⟨r1, r2⟩, n1, n2, hdisj⟩ := hnc
      have val : ∀ f ∈ c.edges, IsOffBands L f →
          v f = c.left.point κ s f + c.right.point κ s f := fun f hf hfo => by
        rw [hvdef, framePoint, Pi.add_apply, bandsPoint_eq_zero hfo,
          sum_trees_apply T hOn hn hc hf hfo, zero_add]
      have vroot : v c.root.1 = 0 := by
        rw [val _ (by simp [Tree.edges]) hroot, point_eq_zero o1 hroot r1,
          point_eq_zero o2 hroot r2, add_zero]
      have v1 : ∀ f ∈ c.left.stems, v f = c.left.point κ s f + 2 * 0 := fun f hf => by
        have hfo := Branch.OnBands.isOffBands o1 hf
        rw [val f (by simp [Tree.edges, hf]) hfo,
          point_eq_zero o2 hfo fun h => hdisj f hf f h rfl]
        ring
      have v2 : ∀ f ∈ c.right.stems, v f = c.right.point κ s f + 2 * 0 := fun f hf => by
        have hfo := Branch.OnBands.isOffBands o2 hf
        rw [val f (by simp [Tree.edges, hf]) hfo,
          point_eq_zero o1 hfo fun h => hdisj f h f hf rfl]
        ring
      have mem : ∀ q, q ∈ c.left.parts c.root ∨ q ∈ c.right.parts (otherEnd c.root) →
          q ∈ parts T := fun q hq => List.mem_flatMap.2 ⟨c, hc, List.mem_append.2 hq⟩
      obtain ⟨P1, t1, x1⟩ := isTiedBranch_point (v := v) (B := B) h1 o1 n1 v1
        (by rw [vroot]; simpa using hd.nonneg) hband
        (fun q hq => hd.tie q (mem q (Or.inl hq))) (fun q hq => hd.node q (mem q (Or.inl hq)))
        hd.small
      obtain ⟨P2, t2, x2⟩ := isTiedBranch_point (v := v) (B := B) h2 o2 n2 v2
        (by rw [show (otherEnd c.root).1 = c.root.1 from rfl, vroot]; simpa using hd.nonneg)
        hband (fun q hq => hd.tie q (mem q (Or.inr hq)))
        (fun q hq => hd.node q (mem q (Or.inr hq))) hd.small
      rw [otherEnd_otherEnd_eq] at x2
      refine ⟨_, ?_, .branches hroot h1 h2 P1 P2 ?_ (hR ?_) ?_⟩
      · simpa [Tree.edges] using hec
      · have := hD _ hout
        rw [Tree.outer, pairing_add_left, pairing_add_left, Branch.pairing_vec, Branch.pairing_vec,
          pairing_comm, pairing_smul_right, pairing_single] at this
        linarith
      · obtain ⟨hl, hu, -⟩ : Tied K R (value m c.left) (s c.left.vec) := by
          cases hcl : c.left with
          | loop l => exact (hcl ▸ o1 : (Branch.loop l).OnBands L).elim
          | band a b x =>
            exact (hd.tie (c.root, .band a b x) (mem _ (Or.inl (by simp [hcl, Branch.parts])))).1
          | node p₁ p₂ u₁ u₂ =>
            exact (hd.tie (c.root, .node p₁ p₂ u₁ u₂)
              (mem _ (Or.inl (by simp [hcl, Branch.parts])))).1
        linarith
      · rw [t1, t2, shear_fst]
        rw [endShear] at x1 x2
        linarith
    · cases hC with
      | @hole d y a b x hdo hy ht hLm ht' hℓ hDd =>
        obtain ⟨-, -, -, hT, -, -⟩ := hd.band _ hLm
        obtain ⟨e1, e2, e3, e4, e5⟩ := ht
        obtain ⟨l1, l2, l3⟩ := ht'
        have r1 : Γ.rot x = otherEnd a := by rw [← e5, ← e4, Γ.rot_rot_rot]
        have hb' := hband _ hLm
        dsimp only at hb'
        rw [otherEnd_otherEnd_eq] at l1 l3
        have hh : halfDiff Γ v d = s (bandClass b.1 a.1) := by
          rw [halfDiff, endShear, e1, e2]
          omega
        refine ⟨_, ?_, .hole (t := .band a b x) hdo hy ⟨e1, e2, e3, e4, e5⟩
          ⟨by rw [otherEnd_otherEnd_eq, l1], l2, by rw [otherEnd_otherEnd_eq, l3]⟩
          ⟨hLm, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_⟩
        · simpa [Branch.stems] using heC
        · rw [hh, shear_fst, shear_fst, e2, e3, e4, e5, e1, r1]
          simp only [show (otherEnd a).1 = a.1 from rfl, show (otherEnd b).1 = b.1 from rfl,
            show (otherEnd d).1 = d.1 from rfl]
          linarith
        · rw [hh]
          exact hT
        · have := hD _ hℓ
          rwa [pairing_comm, pairing_single, mul_one] at this
        · have := hD _ hDd
          rw [pairing_add_left, IsBand.pairing_bandClass, pairing_comm, pairing_smul_right,
            pairing_single] at this
          rw [value]
          linarith
        · obtain ⟨hl, hu, -⟩ := hT
          linarith [hR (by linarith)]
        · rw [hh, shear_fst, e1, e2, l1, l2]
          simp only [show (otherEnd y).1 = y.1 from rfl]
          linarith
        · exact StableChart.shear_eq_zero_of_isLoop
            ((Reversal.isLoop_iff_rot Γ y).2 (Or.inl l2)) v
      | @pants d y y' hdo hy hy' ht ht' hℓ hℓ' hDd =>
        obtain ⟨k1, k2, k3⟩ := ht
        obtain ⟨l1, l2, l3⟩ := ht'
        rw [otherEnd_otherEnd_eq] at l1 l3
        refine ⟨_, ?_, .pants hdo hy hy' ⟨k1, k2, k3⟩
          ⟨by rw [otherEnd_otherEnd_eq, l1],
            l2, by rw [otherEnd_otherEnd_eq, l3]⟩ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simpa using heC
        · have := hD _ hℓ
          rwa [pairing_comm, pairing_single, mul_one] at this
        · have := hD _ hℓ'
          rwa [pairing_comm, pairing_single, mul_one] at this
        · have := hD _ hDd
          rw [pairing_add_left, pairing_add_left, pairing_comm, pairing_smul_right,
            pairing_single, pairing_comm, pairing_single, pairing_comm, pairing_single] at this
          linarith
        · rw [shear_fst, k1, k2, l1, l2]
          simp only [show (otherEnd y).1 = y.1 from rfl, show (otherEnd y').1 = y'.1 from rfl]
          ring
        · exact StableChart.shear_eq_zero_of_isLoop
            ((Reversal.isLoop_iff_rot Γ y).2 (Or.inl k2)) v
        · exact StableChart.shear_eq_zero_of_isLoop
            ((Reversal.isLoop_iff_rot Γ y').2 (Or.inl l2)) v

omit [Fintype E] in
/-- The sum over the nodes is linear in the weights and the ties. -/
theorem Branch.point_add (t : Branch E) (κ s κ' s' : (E → ℤ) → ℤ) :
    t.point (κ + κ') (s + s') = t.point κ s + t.point κ' s' := by
  induction t with
  | loop l => simp [Branch.point]
  | band a b x => simp [Branch.point]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.point, ih₁, ih₂, Pi.add_apply, add_smul]
    abel

omit [Fintype E] in
/-- The point of a frame is linear in the weights and the ties. -/
theorem framePoint_add (L : List (E × E)) (T : List (Tree E)) (κ s κ' s' : (E → ℤ) → ℤ) :
    framePoint L T (κ + κ') (s + s') = framePoint L T κ s + framePoint L T κ' s' := by
  have hL : bandsPoint L (κ + κ') (s + s') = bandsPoint L κ s + bandsPoint L κ' s' := by
    induction L with
    | nil => simp [bandsPoint]
    | cons p L ih =>
      simp only [bandsPoint] at ih ⊢
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih]
      simp only [Pi.add_apply, add_smul]
      abel
  have hT : (T.map fun c => c.left.point (κ + κ') (s + s') + c.right.point (κ + κ') (s + s')).sum =
      (T.map fun c => c.left.point κ s + c.right.point κ s).sum +
        (T.map fun c => c.left.point κ' s' + c.right.point κ' s').sum := by
    induction T with
    | nil => simp
    | cons c T ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih, Branch.point_add, Branch.point_add]
      abel
  rw [framePoint, hL, hT, framePoint, framePoint]
  abel

/-- **Strict states at the point of a frame.** The weights and the ties may all change by one. -/
theorem IsFrame.strictStates_framePoint (hF : IsFrame Γ L T Nonneg)
    (hD : ∀ h, Nonneg h → 0 ≤ pairing h m)
    (hnear : ∀ κ' s' : (E → ℤ) → ℤ, (∀ x, |κ' x - κ x| ≤ 1) → (∀ x, |s' x - s x| ≤ 1) →
      IsTieData L T m κ' s' K R N B)
    (hrigid : ∀ x : E → ℤ, (∀ p, (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p = 0) →
      (∀ κ' s' : (E → ℤ) → ℤ, (∀ u, |κ' u| ≤ 1) → (∀ u, |s' u| ≤ 1) →
        pairing (framePoint L T κ' s') x = 0) → x = 0) :
    SpanA.StrictStates Γ (framePoint L T κ s) m := by
  refine strictStates_of_directions
    (ι := {δ : ((E → ℤ) → ℤ) × ((E → ℤ) → ℤ) // (∀ u, |δ.1 u| ≤ 1) ∧ ∀ u, |δ.2 u| ≤ 1})
    (fun i => framePoint L T i.1.1 i.1.2)
    (hF.rightLeftNonpos_framePoint hD (hnear κ s (fun _ => by simp) fun _ => by simp))
    (fun i => ?_) (fun i => ?_)
    fun x hx _ h => hrigid x hx fun κ' s' h₁ h₂ => h ⟨(κ', s'), h₁, h₂⟩
  · rw [← framePoint_add]
    exact hF.rightLeftNonpos_framePoint hD (hnear _ _ (fun u => by simpa using i.2.1 u)
      fun u => by simpa using i.2.2 u)
  · rw [show framePoint L T κ s - framePoint L T i.1.1 i.1.2 =
      framePoint L T (κ - i.1.1) (s - i.1.2) by
        rw [sub_eq_iff_eq_add, ← framePoint_add, sub_add_cancel, sub_add_cancel]]
    exact hF.rightLeftNonpos_framePoint hD (hnear _ _ (fun u => by simpa using i.2.1 u)
      fun u => by simpa using i.2.2 u)

omit [Fintype E] in
/-- The nodes of a branch. -/
def Branch.nodes : Branch E → List (Branch E)
  | .loop _ => []
  | .band _ _ _ => []
  | .node p₁ p₂ t₁ t₂ => .node p₁ p₂ t₁ t₂ :: (t₁.nodes ++ t₂.nodes)

/-- The weight of the sum over the nodes, node by node. -/
theorem pairing_point (t : Branch E) (κ s : (E → ℤ) → ℤ) (x : E → ℤ) :
    pairing (t.point κ s) x =
      (t.nodes.map fun q =>
        κ q.vec * pairing q.vec x + s q.vec * pairing (Stable.tie q) x).sum := by
  induction t with
  | loop l => simp [Branch.point, Branch.nodes, pairing]
  | band a b h => simp [Branch.point, Branch.nodes, pairing]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    rw [Branch.point, pairing_add_left, pairing_add_left, pairing_add_left, pairing_smul_left,
      pairing_smul_left, ih₁, ih₂, Branch.nodes, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append]

omit [DecidableEq E] [Fintype E] in
/-- The nodes of a branch are in the graph, each at an oriented edge. -/
theorem exists_hangs_of_mem_nodes (ht : t.Hangs Γ d) {q : Branch E} (hq : q ∈ t.nodes) :
    ∃ d', q.Hangs Γ d' := by
  induction t generalizing d with
  | loop l => simp [Branch.nodes] at hq
  | band a b h => simp [Branch.nodes] at hq
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.nodes, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    exacts [⟨d, ht⟩, ih₁ ht.2.1 hq, ih₂ ht.2.2 hq]

/-- The classes and ties of a frame, as pairs. -/
def terms (L : List (E × E)) (T : List (Tree E)) : List ((E → ℤ) × (E → ℤ)) :=
  (L.map fun p => (bandClass p.1 p.2, Pi.single p.1 1 - Pi.single p.2 1)) ++
    T.flatMap fun c => (c.left.nodes ++ c.right.nodes).map fun q => (q.vec, Stable.tie q)

/-- The weight of the point of a frame, class by class. -/
theorem pairing_framePoint (L : List (E × E)) (T : List (Tree E)) (κ s : (E → ℤ) → ℤ)
    (x : E → ℤ) : pairing (framePoint L T κ s) x =
      ((terms L T).map fun u => κ u.1 * pairing u.1 x + s u.1 * pairing u.2 x).sum := by
  have hL : pairing (bandsPoint L κ s) x = (L.map fun p => κ (bandClass p.1 p.2) *
      pairing (bandClass p.1 p.2) x +
        s (bandClass p.1 p.2) * pairing (Pi.single p.1 1 - Pi.single p.2 1) x).sum := by
    induction L with
    | nil => simp [bandsPoint, pairing]
    | cons p L ih =>
      simp only [bandsPoint] at ih ⊢
      rw [List.map_cons, List.sum_cons, pairing_add_left, pairing_add_left, pairing_smul_left,
        pairing_smul_left, ih, List.map_cons, List.sum_cons]
  have hT : pairing (T.map fun c => c.left.point κ s + c.right.point κ s).sum x =
      ((T.flatMap fun c => (c.left.nodes ++ c.right.nodes).map fun q =>
        (q.vec, Stable.tie q)).map fun u =>
          κ u.1 * pairing u.1 x + s u.1 * pairing u.2 x).sum := by
    induction T with
    | nil => simp [pairing]
    | cons c T ih =>
      rw [List.map_cons, List.sum_cons, pairing_add_left, pairing_add_left, pairing_point,
        pairing_point, ih]
      simp [List.flatMap_cons, List.map_append, List.sum_append, Function.comp_def, add_assoc]
  rw [framePoint, pairing_add_left, hL, hT, terms, List.map_append, List.sum_append, List.map_map]
  rfl

/-- **The classes and their ties are seen by bounded weights and ties.** An exponent of weight
zero at all these points has the value zero at every class and at every tie. -/
theorem IsFrame.pairing_terms_eq_zero (hF : IsFrame Γ L T Nonneg) {x : E → ℤ}
    (h : ∀ κ' s' : (E → ℤ) → ℤ, (∀ u, |κ' u| ≤ 1) → (∀ u, |s' u| ≤ 1) →
      pairing (framePoint L T κ' s') x = 0) {u : (E → ℤ) × (E → ℤ)} (hu : u ∈ terms L T) :
    pairing u.1 x = 0 ∧ pairing u.2 x = 0 := by
  classical
  have hshear : ∀ w ∈ terms L T, shear Γ w.1 = (-2 : ℤ) • w.2 := by
    intro w hw
    simp only [terms, List.mem_append, List.mem_map, List.mem_flatMap] at hw
    rcases hw with ⟨p, hp, rfl⟩ | ⟨c, hc, q, hq, rfl⟩
    · obtain ⟨j, hj⟩ := (hF.bands.2 p hp).exists_rot_eq false
      have hb := hF.bands.2 p hp
      set a : E × Bool := (p.2, j)
      set b : E × Bool := (p.1, false)
      have e4 : Γ.rot (otherEnd a) = otherEnd b := by
        refine Prod.ext (hb.rot_fst _) ?_
        change _ = !b.2
        refine Bool.eq_not.2 fun e => ?_
        exact otherEnd_ne a (Γ.rot.injective ((Prod.ext (hb.rot_fst _) e).trans hj.symm))
      have hang : (Branch.band a b (Γ.rot (otherEnd b))).Hangs Γ (otherEnd (Γ.rot b)) :=
        ⟨by rw [otherEnd_otherEnd_eq, ← hj, Γ.rot_rot_rot], hj, (otherEnd_otherEnd_eq _).symm, e4,
          rfl⟩
      have := Stable.shear_vec hang
      rw [show (Branch.band a b (Γ.rot (otherEnd b))).vec = bandClass p.1 p.2 from add_comm _ _]
        at this
      exact this
    · obtain ⟨-, h1, h2, -, -, -⟩ := hF.tree c hc
      obtain ⟨d', hd'⟩ := hq.elim (exists_hangs_of_mem_nodes h1) (exists_hangs_of_mem_nodes h2)
      exact Stable.shear_vec hd'
  have htie : ∀ w ∈ terms L T, w.1 = u.1 → w.2 = u.2 := fun w hw e => by
    have h2 := (hshear w hw).symm.trans ((congrArg (shear Γ) e).trans (hshear u hu))
    funext f
    have := congrFun h2 f
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega
  set ind : (E → ℤ) → ℤ := fun w => if w = u.1 then 1 else 0
  have hind : ∀ w, |ind w| ≤ 1 := fun w => by
    simp only [ind]
    split_ifs <;> norm_num
  have key : ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → a * pairing u.1 x + b * pairing u.2 x = 0 := by
    intro a b ha hb
    have h0 := h (fun w => a * ind w) (fun w => b * ind w)
      (fun w => by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) (hind w))
      (fun w => by rw [abs_mul]; exact mul_le_one₀ hb (abs_nonneg _) (hind w))
    rw [pairing_framePoint] at h0
    have hterm : ∀ w ∈ terms L T,
        a * ind w.1 * pairing w.1 x + b * ind w.1 * pairing w.2 x =
          if w.1 = u.1 then a * pairing u.1 x + b * pairing u.2 x else 0 := fun w hw => by
      by_cases e : w.1 = u.1
      · simp [ind, e, htie w hw e]
      · simp [ind, e]
    rw [List.map_congr_left hterm, List.sum_map_ite, List.map_const', List.map_const',
      List.sum_replicate, List.sum_replicate, smul_zero, add_zero, nsmul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have hmem : u ∈ (terms L T).filter (fun w => decide (w.1 = u.1)) :=
        List.mem_filter.2 ⟨hu, by simp⟩
      rw [Nat.cast_eq_zero, List.length_eq_zero_iff] at h1
      rw [h1] at hmem
      exact absurd hmem List.not_mem_nil
    · exact h1
  exact ⟨by simpa using key 1 0 (by norm_num) (by norm_num),
    by simpa using key 0 1 (by norm_num) (by norm_num)⟩

end ConjectureProofs.FGDuality.Cut

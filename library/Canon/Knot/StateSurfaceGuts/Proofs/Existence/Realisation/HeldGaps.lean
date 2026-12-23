/-
The held gaps of a region on the rim of a face.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.FaceArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Rectangles

/-!
# Held gaps on the rim of a face

Where a member holds a gap, the rest of its edge from its interval to the gap, the long side of
the rectangle over the gap and the rest of the edge across lead from the end of its interval to
an end of the interval of another member, through the part of the rim that the region takes.
So an end that is no end of the chord of a gap is adjacent to another one, and every point that
the region takes is on an interval or on such a way.

## Main results

* `SkeinStructure.Guts.DiscSystem.memberArc_subset_regionRim`: the intervals are taken.
* `SkeinStructure.Guts.DiscSystem.exists_adjacent_of_not_isGapEnd`: the way from a held end.
* `SkeinStructure.Guts.DiscSystem.exists_held_of_mem_regionRim`: nothing else is taken.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {φ : ℂ → X} {F : Set X} {Φ : Set (Set X)} {t : ℝ}

/-- The intervals of the members are taken by the region. -/
theorem memberArc_subset_regionRim (hD : D.IsPrime) (p : D.Member Φ) (ht : |t| ≤ 1) (h0 : t ≤ 0) :
    D.memberArc φ p t ⊆ D.regionRim φ Φ := by
  obtain ⟨⟨⟨i, b⟩, V⟩, hV, hΦ⟩ := p
  rintro u ⟨x, hx, r, hr, h⟩
  have hxi : x.1 = i := hV.2 x hx
  subst hxi
  refine Or.inl ⟨(x.1, b), V, _, hV, hΦ, ?_, h.symm⟩
  refine rimAt_mem_cellSection hD hV.1 hx rfl (by simp) ?_
  obtain ⟨w, -⟩ := cellWidth_bounds (D := D) x.1 x.2.pos ht
  rw [abs_mul, abs_of_pos w]
  exact (mul_le_of_le_one_left w.le hr).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- The edge at an end of a gap. -/
private abbrev endEdge (s : Σ i, Fin (D.sides i)) (e : Bool) : Σ i, Fin (D.sides i) :=
  ⟨s.1, bif e then (D.nextSlot s).2 else s.2⟩

/-- The direction towards a gap from one of its ends. -/
private def endSign (e : Bool) : ℝ :=
  bif e then -1 else 1

/-- The point `d` steps from the start of the edge `x`. -/
private def edgeRim (x : Σ i, Fin (D.sides i)) (d : ℝ) : closedBall (0 : ℂ) 1 :=
  rimPoint (π * (2 * (x.2 : ℕ) + d) / D.sides x.1)

private theorem coe_edgeRim (x : Σ i, Fin (D.sides i)) (d : ℝ) :
    (edgeRim x d : ℂ) = D.rimAt x.1 (2 * (x.2 : ℕ) + d) := rfl

private theorem edgeRim_mem_edgeArc (x : Σ i, Fin (D.sides i)) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    edgeRim x d ∈ D.edgeArc x.1 x.2 :=
  ⟨_, ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hd.1]) Real.pi_pos.le)
      (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hd.2]) Real.pi_pos.le)
      (Nat.cast_nonneg _)⟩, rfl⟩

private theorem exists_edgeRim_eq {i : Fin m} {j : Fin (D.sides i)} {z : closedBall (0 : ℂ) 1}
    (hz : z ∈ D.edgeArc i j) :
    ∃ d ∈ Icc (0 : ℝ) 1, edgeRim (⟨i, j⟩ : Σ i, Fin (D.sides i)) d = z := by
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  rw [div_le_iff₀ hk] at h0
  rw [le_div_iff₀ hk] at h1
  refine ⟨θ * D.sides i / π - 2 * (j : ℕ), ⟨sub_nonneg.2 ((le_div_iff₀ Real.pi_pos).2 (by linarith)),
    sub_le_iff_le_add.2 ((div_le_iff₀ Real.pi_pos).2 (by linarith))⟩, congrArg rimPoint ?_⟩
  field_simp
  ring

private theorem cellPoint_eq_edgeRim (V : Set (Σ i, Fin (D.sides i))) (x : Σ i, Fin (D.sides i))
    (t r : ℝ) : D.cellPoint V x t r = edgeRim x (D.cellPos V x + r * D.cellWidth x.1 t) :=
  Subtype.ext (congrArg (D.rimAt x.1) (add_assoc _ _ _))

private theorem endEdge_false (s : Σ i, Fin (D.sides i)) : endEdge s false = s := rfl

/-- A point of the rim counted from the edge before. -/
private theorem rimAt_endEdge_true (s : Σ i, Fin (D.sides i)) (d : ℝ) :
    D.rimAt s.1 (2 * ((endEdge s true).2 : ℕ) + d) = D.rimAt s.1 (2 * (s.2 : ℕ) + (2 + d)) := by
  obtain ⟨i, j⟩ := s
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (((((j : ℕ) + 1) % D.sides i : ℕ) : ℝ)) + l * D.sides i = (j : ℕ) + 1 := by
    have := Nat.mod_add_div ((j : ℕ) + 1) (D.sides i)
    rw [mul_comm] at this
    exact ⟨_, by exact_mod_cast this⟩
  refine (congrArg (D.rimAt i) ?_).trans (rimAt_add_period i (2 * (j : ℕ) + (2 + d)) (-(l : ℤ)))
  simp only [endEdge, nextSlot, cond_true]
  push_cast
  linear_combination 2 * hl

private theorem gapArc_endPoint (s : Σ i, Fin (D.sides i)) (e : Bool) :
    D.gapArc s.1 s.2 (endPoint e) = edgeRim (endEdge s e) (bif e then 0 else 1) := by
  refine Subtype.ext ?_
  cases e
  · rw [endEdge_false]
    show ((Circle.exp _ : Circle) : ℂ) = Circle.exp _
    simp [endPoint]
  · refine Eq.trans ?_ (rimAt_endEdge_true s 0).symm
    show ((Circle.exp _ : Circle) : ℂ) = Circle.exp _
    congr 3
    simp [endPoint]
    ring

/-- On one edge a point has one parameter. -/
private theorem edgeRim_inj (hD : D.IsPrime) {x : Σ i, Fin (D.sides i)} {d d' : ℝ}
    (hd : d ∈ Icc (0 : ℝ) 1) (hd' : d' ∈ Icc (0 : ℝ) 1) (h : edgeRim x d = edgeRim x d') :
    d = d' := by
  have h2 : (2 : ℝ) ≤ D.sides x.1 := by exact_mod_cast hD.two_le_sides x.1
  have hv := congrArg Subtype.val h
  rw [coe_edgeRim, coe_edgeRim] at hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact rimAt_ne (by linarith) (by linarith [hd.1, hd'.2]) hv
  · exact rimAt_ne (by linarith) (by linarith [hd'.1, hd.2]) hv.symm

/-- The interval of a cell is within the edge. -/
private theorem cellPos_add_mem_Icc (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cells) {x : Σ i, Fin (D.sides i)} (hx : x ∈ V) (ht : |t| ≤ 1) {r : ℝ}
    (hr : |r| ≤ 1) : D.cellPos V x + r * D.cellWidth x.1 t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) x.1 x.2.pos ht
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV hx
  have hk : (0 : ℝ) < 1 / D.sides x.1 := div_pos one_pos (Nat.cast_pos.2 x.2.pos)
  have ek : 3 / (16 * (D.sides x.1 : ℝ)) = 3 / 16 * (1 / D.sides x.1) := by ring
  obtain ⟨h₁, h₂⟩ := abs_le.1 hr
  constructor <;> nlinarith

variable (D) in
/-- The rest of the edge at an end of a gap, from the interval of the cell to the gap. -/
private def heldPart (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) (e : Bool)
    (t : ℝ) : Set (closedBall (0 : ℂ) 1) :=
  edgeRim (endEdge s e) '' {d | d ∈ Icc (0 : ℝ) 1 ∧
    D.cellWidth s.1 t ≤ endSign e * (d - D.cellPos V (endEdge s e))}

private theorem isPreconnected_heldPart (V : Set (Σ i, Fin (D.sides i)))
    (s : Σ i, Fin (D.sides i)) (e : Bool) : IsPreconnected (D.heldPart V s e t) := by
  refine IsPreconnected.image ?_ _ ?_
  · refine Set.OrdConnected.isPreconnected ⟨fun a ha c hc d hd => ⟨⟨ha.1.1.trans hd.1,
      hd.2.trans hc.1.2⟩, ?_⟩⟩
    have ha' := ha.2
    have hc' := hc.2
    cases e <;> simp only [endSign, cond_true, cond_false] at ha' hc' ⊢ <;>
      nlinarith [hd.1, hd.2]
  · exact (continuous_rimPoint.comp (by fun_prop)).continuousOn

private theorem endEdge_mem {V : Set (Σ i, Fin (D.sides i))} {s : Σ i, Fin (D.sides i)}
    (hs : D.HoldsGap V s) (e : Bool) : endEdge s e ∈ V := by
  cases e
  exacts [hs.1, hs.2.1]

private theorem cellPoint_mem_heldPart (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cells) {s : Σ i, Fin (D.sides i)} (hs : D.HoldsGap V s) (e : Bool)
    (ht : |t| ≤ 1) :
    D.cellPoint V (endEdge s e) t (endSign e) ∈ D.heldPart V s e t ∧
      D.gapArc s.1 s.2 (endPoint e) ∈ D.heldPart V s e t := by
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) s.1 s.2.pos ht
  have hp := cellPos_bounds hD hV (endEdge_mem hs e)
  obtain ⟨p₁, p₂⟩ : 1 / (D.sides s.1 : ℝ) ≤ D.cellPos V (endEdge s e) ∧
      D.cellPos V (endEdge s e) ≤ 1 - 1 / (D.sides s.1 : ℝ) := hp
  have ek : 3 / (16 * (D.sides s.1 : ℝ)) = 3 / 16 * (1 / D.sides s.1) := by ring
  have hk : (0 : ℝ) < 1 / D.sides s.1 := div_pos one_pos (Nat.cast_pos.2 s.2.pos)
  have hsign : |endSign e| ≤ 1 := by cases e <;> simp [endSign]
  rw [cellPoint_eq_edgeRim, gapArc_endPoint]
  refine ⟨mem_image_of_mem _ ⟨cellPos_add_mem_Icc hD hV (endEdge_mem hs e) ht hsign, ?_⟩,
    mem_image_of_mem _ ⟨by cases e <;> simp, ?_⟩⟩
  · show D.cellWidth s.1 t ≤ endSign e * (D.cellPos V (endEdge s e) +
      endSign e * D.cellWidth s.1 t - D.cellPos V (endEdge s e))
    cases e <;> simp [endSign]
  · cases e <;> simp only [endSign, cond_true, cond_false] <;> linarith

/-- The rest of an edge is in the section at the parameter `0`. -/
private theorem heldPart_subset_cellSection (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cells) {s : Σ i, Fin (D.sides i)} (hs : D.HoldsGap V s) (e : Bool) (ht : |t| ≤ 1) :
    D.heldPart V s e t ⊆ (↑) ⁻¹' D.cellSection s.1 V 0 := by
  rintro _ ⟨d, ⟨⟨hd₀, hd₁⟩, hd⟩, rfl⟩
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) s.1 s.2.pos ht
  obtain ⟨w₀, w₀'⟩ := cellWidth_bounds (D := D) (t := 0) s.1 s.2.pos (by simp)
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV hs.1
  have hq := cellPos_bounds hD hV hs.2.1
  obtain ⟨q₁, q₂⟩ : 1 / (D.sides s.1 : ℝ) ≤ D.cellPos V (D.nextSlot s) ∧
      D.cellPos V (D.nextSlot s) ≤ 1 - 1 / (D.sides s.1 : ℝ) := hq
  have ek : 3 / (16 * (D.sides s.1 : ℝ)) = 3 / 16 * (1 / D.sides s.1) := by ring
  have hk : (0 : ℝ) < 1 / D.sides s.1 := div_pos one_pos (Nat.cast_pos.2 s.2.pos)
  rw [mem_preimage, coe_edgeRim]
  cases e
  · simp only [endSign, cond_false, one_mul] at hd
    have hd' : D.cellWidth s.1 t ≤ d - D.cellPos V s := hd
    exact rimAt_mem_cellSection_of_holdsGap hD hV hs (by simp) (by linarith) (by linarith)
  · simp only [endSign, cond_true] at hd
    have hd' : D.cellWidth s.1 t ≤ -1 * (d - D.cellPos V (D.nextSlot s)) := hd
    show D.rimAt s.1 _ ∈ _
    rw [rimAt_endEdge_true]
    exact rimAt_mem_cellSection_of_holdsGap hD hV hs (by simp) (by linarith) (by linarith)

/-- The rest of an edge meets the intervals of the members only at its first point. -/
private theorem eq_of_mem_memberArc (hD : D.IsPrime) (hφ : D.IsFaceChart φ F) {p p' : D.Member Φ}
    {s : Σ i, Fin (D.sides i)} (hs : D.HoldsGap p.1.2 s) {e : Bool} (ht : |t| ≤ 1) {u a : Circle}
    (ha : φ a = D.side s.1 p.1.1.2 (D.cellPoint p.1.2 (endEdge s e) t (endSign e)))
    (hu : φ u ∈ D.side s.1 p.1.1.2 '' D.heldPart p.1.2 s e t) (hu' : u ∈ D.memberArc φ p' t) :
    u = a := by
  obtain ⟨⟨⟨i, b⟩, V⟩, hV, hΦ⟩ := p
  obtain ⟨⟨⟨i', b'⟩, V'⟩, hV', hΦ'⟩ := p'
  obtain ⟨x, hx, r, hr, h⟩ := hu'
  obtain ⟨_, ⟨d, ⟨hd, hdw⟩, rfl⟩, hz⟩ := hu
  obtain ⟨hw, hpt⟩ := side_inj (hz.trans h)
  obtain ⟨rfl, rfl⟩ : i = i' ∧ b = b' :=
    ⟨(hV.2 s hs.1).symm.trans ((congrArg Prod.fst hw).trans (hV'.2 x hx)), congrArg Prod.snd hw⟩
  obtain rfl := eq_of_cellFaces_eq hD hV hV' (hΦ.trans hΦ'.symm)
  dsimp only at hs ha hz hdw hpt hx h
  have hxe : endEdge s e = x := by
    obtain ⟨j, f⟩ := x
    obtain ⟨k, g⟩ := s
    obtain rfl : k = j := congrArg Prod.fst hw
    have hmem := edgeRim_mem_edgeArc (endEdge (⟨k, g⟩ : Σ i, Fin (D.sides i)) e) hd
    rw [hpt] at hmem
    have hmem' := cellPoint_mem_edgeArc hD hV.1 hx ht hr
    have hf := eq_of_mem_edgeArc (i := k) hmem hmem'
    exact congrArg (Sigma.mk k) hf
  have hd' := edgeRim_inj hD hd (cellPos_add_mem_Icc hD hV.1 (endEdge_mem hs e) ht hr)
    (hpt.trans (by rw [← cellPoint_eq_edgeRim, hxe]))
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) s.1 s.2.pos ht
  obtain ⟨r₁, r₂⟩ := abs_le.1 hr
  replace hd' : d - D.cellPos V (endEdge s e) = r * D.cellWidth s.1 t := by
    rw [hd', add_sub_cancel_left]
  rw [hd'] at hdw
  obtain rfl : r = endSign e := by
    cases e <;> simp only [endSign, cond_true, cond_false] at hdw ⊢ <;> nlinarith
  rw [← hxe] at h
  exact hφ.eq_of_eq (h.trans ha.symm)

/-- The end beside a held gap is no end of the chord of a gap. -/
private theorem not_isGapEnd_of_holdsGap (hD : D.IsPrime) (p : D.Member Φ) (ht : |t| ≤ 1)
    {s : Σ i, Fin (D.sides i)} (hs : D.HoldsGap p.1.2 s) (e : Bool) {u : Circle}
    (hu : φ u = D.side s.1 p.1.1.2 (D.cellPoint p.1.2 (endEdge s e) t (endSign e))) :
    ¬ D.IsGapEnd φ Φ t u := by
  rintro ⟨q, e', hq, h⟩
  obtain ⟨⟨⟨i, b⟩, V⟩, hV, hΦ⟩ := p
  obtain ⟨⟨⟨i', b'⟩, V', s'⟩, hV', hs', hno⟩ := q
  obtain ⟨hw, hz⟩ := side_inj (hu.symm.trans h)
  obtain ⟨rfl, rfl⟩ : i = i' ∧ b = b' :=
    ⟨(hV.2 s hs.1).symm.trans (congrArg Prod.fst hw), congrArg Prod.snd hw⟩
  obtain rfl : V = V' := eq_of_cellFaces_eq hD hV hV' (hΦ.trans hq.symm)
  obtain ⟨-, hnext⟩ := firstStep_eq_one_of_holdsGap hD hV.1 hs
  dsimp only at hs hz
  have hmem := endEdge_mem hs e
  cases e'
  · rw [show endPoint false = (0 : I) from rfl, gapPoint_zero] at hz
    obtain ⟨h1, h2⟩ := cellPoint_inj hD hV.1 hmem hs' ht
      (by cases e <;> simp [endSign]) (by simp) hz
    cases e
    · exact hno (h1 ▸ hs)
    · norm_num [endSign] at h2
  · rw [show endPoint true = (1 : I) from rfl, gapPoint_one hD] at hz
    obtain ⟨h1, h2⟩ := cellPoint_inj hD hV.1 hmem (cellNext_spec hD hV.1 s').1 ht
      (by cases e <;> simp [endSign]) (by simp) hz
    cases e
    · norm_num [endSign] at h2
    · exact hno (cellNext_injOn hD hV.1 hs.1 hs' (hnext.trans h1) ▸ hs)

/-- A connected part of `P` in the balls through a point of a face lies in the face. -/
private theorem subset_face {K : Set X} (hK : IsPreconnected K) (hKP : K ⊆ P ∩ D.cut) {x y : X}
    (hxK : x ∈ K) (hx : x ∈ D.face y) : K ⊆ D.face y :=
  (hK.subset_connectedComponentIn hxK hKP).trans (connectedComponentIn_eq hx).superset

/-- The rest of an edge is in the face of the edge. -/
private theorem heldPart_subset_face {V : Set (Σ i, Fin (D.sides i))} (s : Σ i, Fin (D.sides i))
    (e b : Bool) :
    D.side s.1 b '' D.heldPart V s e t ⊆ D.edgeFace s.1 b (endEdge s e).2 := by
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  have hedge := edgeRim_mem_edgeArc (endEdge s e) hd.1
  refine subset_face ((isPreconnected_edgeArc _ _).image _ (continuous_side _ b).continuousOn) ?_
    (mem_image_of_mem _ (edgePoint_mem_edgeArc s.1 (endEdge s e).2))
    (mem_connectedComponentIn (side_mem b (edgePoint_mem_edges D _ _)))
    (mem_image_of_mem _ hedge)
  rintro _ ⟨z, hz, rfl⟩
  exact side_mem b (edgeArc_subset_edges _ _ hz)

/-- **The way over a held gap.**  From the interval of a member that holds a gap the rest of the
edge, the long side of the rectangle and the rest of the edge across lead to an adjacent end. -/
private theorem exists_adjacent_of_holdsGap (hX : IsPared P)
    (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime) (h2 : D.HasTwoSides)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) (p : D.Member Φ)
    {s : Σ i, Fin (D.sides i)} (hs : D.HoldsGap p.1.2 s) (e : Bool)
    (hsF : D.edgeFace s.1 p.1.1.2 (endEdge s e).2 = F)
    {across : (Σ i, Fin (D.sides i)) × Bool → (Σ i, Fin (D.sides i)) × Bool}
    {rev : (Σ i, Fin (D.sides i)) × Bool → Bool}
    {R : (Σ i, Fin (D.sides i)) × Bool → C(I × I, X)}
    (hacr : ∀ g, ((across g).1.1, (across g).2) ≠ (g.1.1, g.2) ∧
      ({D.edgeFace g.1.1 g.2 g.1.2, D.edgeFace g.1.1 g.2 (D.nextSlot g.1).2} : Set (Set X)) =
        {D.edgeFace (across g).1.1 (across g).2 (across g).1.2,
          D.edgeFace (across g).1.1 (across g).2 (D.nextSlot (across g).1).2})
    (hR : ∀ g, IsEmbedding (R g) ∧ range (R g) ⊆ parabolic P ∩ D.cut ∧
      (∀ p, R g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ p, (∃ i b z, R g p = D.side i b z) → p.1 = 0 ∨ p.1 = 1) ∧
      (∀ u, R g (0, u) = D.side g.1.1 g.2 (D.gapArc g.1.1 g.1.2 u)) ∧
      (∀ a u, R (across g) (a, u) =
        R g (unitInterval.symm a, if rev g then unitInterval.symm u else u))) :
    ∃ (a b : Circle) (S : Set Circle),
      φ a = D.side s.1 p.1.1.2 (D.cellPoint p.1.2 (endEdge s e) t (endSign e)) ∧
      D.Adjacent φ Φ t a b ∧ ¬ D.IsGapEnd φ Φ t a ∧ ¬ D.IsGapEnd φ Φ t b ∧ IsPreconnected S ∧
      a ∈ S ∧ b ∈ S ∧ (∀ p' : D.Member Φ, S ∩ D.memberArc φ p' t ⊆ {a, b}) ∧
      S ⊆ D.regionRim φ Φ ∧
      ∀ u : Circle, (φ u ∈ D.side s.1 p.1.1.2 '' D.heldPart p.1.2 s e t ∨
        φ u ∈ range fun v => R (s, p.1.1.2) (v, endPoint e)) → u ∈ S := by
  obtain ⟨hVs, hV⟩ : p.1.2 ∈ D.cellsOn s.1 ∧ p.1.2 ∈ D.cells :=
    ⟨(p.2.1.2 s hs.1).symm ▸ p.2.1, p.2.1.1⟩
  set g : (Σ i, Fin (D.sides i)) × Bool := (s, p.1.1.2)
  obtain ⟨hne, hfaces⟩ := hacr g
  obtain ⟨V', hV', hV'Φ, hs'⟩ := holdsGap_across hX hP hD h2 hne hfaces hVs hs
  obtain ⟨hemb, hRc, hRP, hRs, hR0, hR1⟩ := hR g
  obtain ⟨-, -, -, -, hR0', -⟩ := hR (across g)
  set s' := (across g).1
  set b' := (across g).2
  let p' : D.Member Φ := ⟨((s'.1, b'), V'), hV', hV'Φ.trans p.2.2⟩
  let e' : Bool := bif rev g then !e else e
  -- the three parts
  set L₁ := D.side s.1 p.1.1.2 '' D.heldPart p.1.2 s e t
  set L₂ := range fun v => R g (v, endPoint e)
  set L₃ := D.side s'.1 b' '' D.heldPart V' s' e' t
  obtain ⟨hst₁, hend₁⟩ := cellPoint_mem_heldPart hD hV hs e ht
  obtain ⟨hst₃, hend₃⟩ := cellPoint_mem_heldPart hD hV'.1 hs' e' ht
  have h12 : R g (0, endPoint e) ∈ L₁ := by
    rw [hR0]
    exact mem_image_of_mem _ hend₁
  have h23 : R g (1, endPoint e) = D.side s'.1 b' (D.gapArc s'.1 s'.2 (endPoint e')) := by
    rw [← hR0', hR1, unitInterval.symm_zero]
    cases hr : rev g <;> cases e <;> simp [e', hr, endPoint]
  have hL₂P : L₂ ⊆ P ∩ D.cut := range_subset_iff.2 fun v =>
    ⟨(hRP _).2 (by cases e <;> simp [endPoint]), (hRc (mem_range_self _)).2⟩
  have hedge : ∀ {V : Set (Σ i, Fin (D.sides i))} {s : Σ i, Fin (D.sides i)} {e b},
      D.side s.1 b '' D.heldPart V s e t ⊆ P ∩ D.cut := fun {_ _ _ _} =>
    (heldPart_subset_face _ _ _).trans (connectedComponentIn_subset _ _)
  have hpre₁ : IsPreconnected L₁ :=
    (isPreconnected_heldPart _ _ _).image _ (continuous_side _ _).continuousOn
  have hpre₂ : IsPreconnected L₂ :=
    isPreconnected_range ((R g).continuous.comp (continuous_id.prodMk continuous_const))
  have hpre₃ : IsPreconnected L₃ :=
    (isPreconnected_heldPart _ _ _).image _ (continuous_side _ _).continuousOn
  set K := L₁ ∪ L₂ ∪ L₃
  have hK : IsPreconnected K :=
    (hpre₁.union (R g (0, endPoint e)) h12 (show _ ∈ L₂ from ⟨0, rfl⟩) hpre₂).union (R g (1, endPoint e))
      (Or.inr ⟨1, rfl⟩)
      (show R g (1, endPoint e) ∈ L₃ from h23 ▸ mem_image_of_mem _ hend₃) hpre₃
  have hKP : K ⊆ P ∩ D.cut := union_subset (union_subset hedge hL₂P) hedge
  have hFeq : F = D.face (D.side s.1 p.1.1.2 (D.edgePoint s.1 (endEdge s e).2)) := hsF.symm
  have hKF : K ⊆ F := hFeq ▸ subset_face hK hKP (Or.inl (Or.inl h12))
    (heldPart_subset_face _ _ _ h12)
  -- it is on the rim
  have hKrim : ∀ x ∈ K, ∃ u : Circle, φ u = x := by
    rintro x hx
    rcases hx with (⟨z, hz, rfl⟩ | ⟨v, rfl⟩) | ⟨z, hz, rfl⟩
    · exact hφ.exists_circle _ _ _ (hKF (Or.inl (Or.inl (mem_image_of_mem _ hz))))
    · obtain ⟨w, hw, hwx⟩ := hφ.image_eq.superset (hKF (Or.inl (Or.inr ⟨v, rfl⟩)))
      have hn : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 hw).antisymm (not_lt.1 fun hlt =>
        hφ.notMem_parabolic w (mem_ball_zero_iff.2 hlt) (hwx ▸ (hRc (mem_range_self _)).1))
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hn⟩, hwx⟩
    · exact hφ.exists_circle _ _ _ (hKF (Or.inr (mem_image_of_mem _ hz)))
  have hemb' : IsEmbedding fun u : Circle => φ u := by
    have hc : Continuous fun u : Circle => φ u := hφ.continuousOn.comp_continuous
      continuous_subtype_val fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
    have := hX.t2Space
    exact (hc.isClosedEmbedding fun u v => hφ.eq_of_eq).isEmbedding
  set S : Set Circle := (fun u : Circle => φ u) ⁻¹' K
  have hS : IsPreconnected S := by
    refine hemb'.isInducing.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset fun x hx => hKrim x hx]
  obtain ⟨a, ha⟩ := hKrim _ (Or.inl (Or.inl (mem_image_of_mem _ hst₁)))
  obtain ⟨b, hb⟩ := hKrim _ (Or.inr (mem_image_of_mem _ hst₃))
  have haS : a ∈ S := show φ a ∈ K from ha ▸ Or.inl (Or.inl (mem_image_of_mem _ hst₁))
  have hbS : b ∈ S := show φ b ∈ K from hb ▸ Or.inr (mem_image_of_mem _ hst₃)
  have hsub : ∀ p'' : D.Member Φ, S ∩ D.memberArc φ p'' t ⊆ {a, b} := by
    rintro p'' u ⟨hu, hu'⟩
    have h₁ : φ u ∈ L₁ → u ∈ ({a, b} : Set Circle) := fun h =>
      Or.inl (eq_of_mem_memberArc hD hφ hs ht ha h hu')
    have h₃ : φ u ∈ L₃ → u ∈ ({a, b} : Set Circle) := fun h =>
      Or.inr (eq_of_mem_memberArc (p := p') hD hφ hs' ht hb h hu')
    rcases hu with (h | ⟨v, hv⟩) | h
    · exact h₁ h
    · obtain ⟨x, -, r, -, hx⟩ := hu'
      dsimp only at hv
      rcases hRs (v, endPoint e) ⟨_, _, _, hv.trans hx⟩ with hv0 | hv1
      · exact h₁ (hv ▸ show R g (v, endPoint e) ∈ L₁ by rw [show v = 0 from hv0]; exact h12)
      · exact h₃ (hv ▸ show R g (v, endPoint e) ∈ L₃ by
          rw [show v = 1 from hv1, h23]; exact mem_image_of_mem _ hend₃)
    · exact h₃ h
  have hab : a ≠ b := fun hab => hne <| by
    rw [hab, hb] at ha
    exact (side_inj ha).1
  have hsign : ∀ e, endSign e = 1 ∨ endSign e = -1 := fun e => by cases e <;> simp [endSign]
  refine ⟨a, b, S, ha, ⟨hab, ⟨p, _, endEdge_mem hs e, _, hsign e, ha⟩,
    ⟨p', _, endEdge_mem hs' e', _, hsign e', hb⟩, S, hS, haS, hbS, hsub⟩,
    not_isGapEnd_of_holdsGap hD p ht hs e ha, not_isGapEnd_of_holdsGap hD p' ht hs' e' hb,
    hS, haS, hbS, hsub, fun u hu => ?_, fun u hu => hu.elim (fun h => Or.inl (Or.inl h))
      fun h => Or.inl (Or.inr h)⟩
  rcases hu with (⟨z, hz, he⟩ | ⟨v, hv⟩) | ⟨z, hz, he⟩
  · exact Or.inl ⟨(s.1, p.1.1.2), p.1.2, z, hVs, p.2.2,
      heldPart_subset_cellSection hD hV hs e ht hz, he⟩
  · dsimp only at hv
    refine Or.inr ⟨hv ▸ (hRc (mem_range_self _)).1, R g (0, endPoint e), ?_,
      (s.1, p.1.1.2), p.1.2, _, hVs, p.2.2,
      heldPart_subset_cellSection hD hV hs e ht hend₁, (hR0 _).symm⟩
    exact (isPreconnected_range (R g).continuous).subset_connectedComponentIn
      (hv ▸ mem_range_self _) hRc (mem_range_self _)
  · exact Or.inl ⟨(s'.1, b'), V', z, hV', hV'Φ.trans p.2.2,
      heldPart_subset_cellSection hD hV'.1 hs' e' ht hz, he⟩

/-- **From an end that is no end of the chord of a gap** the region takes the rim up to an
adjacent end of the same kind. -/
theorem exists_adjacent_of_not_isGapEnd (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) {p : D.Member Φ} {a : Circle}
    (ha : D.IsMemberEnd φ p t a) (hg : ¬ D.IsGapEnd φ Φ t a) :
    ∃ b, D.Adjacent φ Φ t a b ∧ ¬ D.IsGapEnd φ Φ t b ∧ ∃ S : Set Circle, IsPreconnected S ∧
      a ∈ S ∧ b ∈ S ∧ (∀ p' : D.Member Φ, S ∩ D.memberArc φ p' t ⊆ {a, b}) ∧
      S ⊆ D.regionRim φ Φ := by
  obtain ⟨x, hx, r, hr, h⟩ := ha
  have hr' : |r| ≤ 1 := by rcases hr with rfl | rfl <;> simp
  have hxF := edgeFace_eq_of_chart_eq hD hφ hF p ht hx hr' h
  have hxi := p.2.1.2 x hx
  obtain ⟨s, e, hs, rfl, rfl⟩ : ∃ s e, D.HoldsGap p.1.2 s ∧ endEdge s e = x ∧ endSign e = r := by
    rcases hr with rfl | rfl
    · refine ⟨x, false, by_contra fun hno => hg ?_, rfl, rfl⟩
      refine ⟨⟨(p.1.1, p.1.2, x), p.2.1, hx, hno⟩, false, p.2.2, ?_⟩
      rw [gapSide, show endPoint false = (0 : I) from rfl, gapPoint_zero, h]
      simp only [hxi]
    · obtain ⟨s, hsV, rfl⟩ := exists_cellNext_eq hD p.2.1.1 hx
      have hs : D.HoldsGap p.1.2 s := by_contra fun hno => hg (by
        refine ⟨⟨(p.1.1, p.1.2, s), p.2.1, hsV, hno⟩, true, p.2.2, ?_⟩
        rw [gapSide, show endPoint true = (1 : I) from rfl, gapPoint_one hD, h]
        simp only [hxi])
      exact ⟨s, true, hs, (firstStep_eq_one_of_holdsGap hD p.2.1.1 hs).2.symm, rfl⟩
  obtain ⟨across, rev, R, hacr, hR, -, -⟩ := exists_gapInvolution hX hP hD h2
  obtain ⟨a', b, S, ha', hadj, -, hgb, hS, haS, hbS, hsub, hSr, -⟩ :=
    exists_adjacent_of_holdsGap hX hP hD h2 hφ ht p hs e hxF
      (fun g => ⟨(hacr g).2.1, (hacr g).2.2.2⟩) hR
  obtain rfl : a' = a := hφ.eq_of_eq (ha'.trans h.symm)
  exact ⟨b, hadj, hgb, S, hS, haS, hbS, hsub, hSr⟩

/-- A cell whose section at `0` has a point of an edge past its interval there, or of the gap
after, holds that gap. -/
private theorem holdsGap_of_mem_cellSection (hD : D.IsPrime) {i : Fin m}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) (j : Fin (D.sides i)) {d : ℝ}
    (hd₀ : 0 ≤ d) (hd₂ : d ≤ 2)
    (hd : (⟨i, j⟩ : Σ i, Fin (D.sides i)) ∈ V → D.cellPos V ⟨i, j⟩ + D.cellWidth i 0 < d)
    (hmem : D.rimAt i (2 * (j : ℕ) + d) ∈ D.cellSection i V 0) : D.HoldsGap V ⟨i, j⟩ := by
  obtain ⟨s, hs, hmin⟩ := exists_min_image V (fun s => D.slotSteps s ⟨i, j⟩) (toFinite _)
    (nonempty_of_ncard_ne_zero (by have := two_le_ncard_of_mem_cells hD hV.1; omega))
  obtain ⟨hy, hye, hya⟩ := cellNext_spec hD hV.1 s
  obtain ⟨A₁, A₂, B₁, B₂, AB, BA⟩ := gap_bounds (t := 0) hD hV.1 hs (by simp)
  obtain ⟨i', e⟩ := s
  obtain rfl : i' = i := hV.2 _ hs
  set r := D.slotSteps ⟨i', e⟩ ⟨i', j⟩ with hrdef
  have hlt : r < D.firstStep V ⟨i', e⟩ := by
    rw [← hya]
    by_contra! hle
    generalize D.cellNext V ⟨i', e⟩ = y at hy hye hle
    obtain ⟨i'', g⟩ := y
    obtain rfl : i'' = i' := hV.2 _ hy
    have h1 := hmin _ hy
    have h2 := slotSteps_pos (D := D) (f := e) (g := g) fun h => hye (h ▸ rfl)
    rw [slotSteps_sub e g j, if_pos hle] at h1
    omega
  have hr0 : r = 0 → e = j := fun h0 => by
    refine (eq_of_slotSteps_eq (D := D) (e := e) (f := j) (g := e) ?_).symm
    rw [← hrdef, h0]
    simp [slotSteps_eq]
  by_cases hh : D.HoldsGap V ⟨i', e⟩
  · obtain rfl := hr0 (by have := (firstStep_eq_one_of_holdsGap hD hV.1 hh).1; omega)
    exact hh
  exfalso
  have hneg := hmem.2 _ hs hh
  obtain ⟨l, hl⟩ := exists_steps_cast (s := (⟨i', e⟩ : Σ i, Fin (D.sides i))) (x := ⟨i', j⟩) rfl
  dsimp only at hl A₁ A₂ B₁ B₂ AB BA
  have hr1 : (r : ℝ) + 1 ≤ D.firstStep V ⟨i', e⟩ := by exact_mod_cast hlt
  obtain ⟨-, hf₂⟩ := firstStep_bounds hD hV.1 hs
  dsimp only at hf₂
  rw [show D.rimAt i' (2 * (j : ℕ) + d) = D.rimAt i' (2 * ((e : ℕ) + (r : ℝ)) + d) from
    (rimAt_add_period i' (2 * (j : ℕ) + d) (-l)).symm.trans (congrArg (D.rimAt i')
      (by rw [hl]; push_cast; ring))] at hneg
  have hstart : D.gapStart V 0 ⟨i', e⟩ < 2 * ((e : ℕ) + (r : ℝ)) + d := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · obtain rfl := hr0 h0
      simp only [gapStart, h0, Nat.cast_zero, add_zero]
      linarith [hd hs]
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h0
      linarith
  exact hneg.not_gt ((chordMap_rimAt_neg_iff AB BA hstart.le (by linarith)).2
    ⟨hstart, by linarith⟩)

/-- A point of the rim that a region takes through a section is on an interval or beside a held
gap of that section. -/
private theorem exists_held_of_mem_memberSet (hD : D.IsPrime) {i : Fin m}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) ∈ D.cellSection i V 0) (hze : z ∈ D.edges i) :
    (∃ x ∈ V, ∃ r : ℝ, |r| ≤ 1 ∧ x.1 = i ∧ D.cellPoint V x 0 r = z) ∨
      ∃ s e, s.1 = i ∧ D.HoldsGap V s ∧ z ∈ D.heldPart V s e 0 := by
  obtain ⟨j, hj⟩ := exists_mem_edgeArc hze
    (lt_of_lt_of_le two_pos (hD.two_le_sides i)).ne'
  obtain ⟨d, ⟨hd₀, hd₁⟩, rfl⟩ := exists_edgeRim_eq hj
  set x : Σ i, Fin (D.sides i) := ⟨i, j⟩
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := 0) i j.pos (by simp)
  rw [coe_edgeRim] at hz
  by_cases hcase : x ∈ V → D.cellPos V x + D.cellWidth i 0 < d
  · have hh := holdsGap_of_mem_cellSection hD hV j hd₀ (by linarith) hcase hz
    refine Or.inr ⟨x, false, rfl, hh, d, ⟨⟨hd₀, hd₁⟩, ?_⟩, rfl⟩
    have := hcase hh.1
    show D.cellWidth i 0 ≤ 1 * (d - D.cellPos V x)
    linarith
  simp only [not_forall, not_lt] at hcase
  obtain ⟨hxV, hle⟩ := hcase
  rcases le_or_gt (D.cellPos V x - D.cellWidth i 0) d with hge | hlt
  · refine Or.inl ⟨x, hxV, (d - D.cellPos V x) / D.cellWidth i 0, ?_, rfl, ?_⟩
    · rw [abs_le, le_div_iff₀ w₁, div_le_iff₀ w₁]
      constructor <;> linarith
    · rw [cellPoint_eq_edgeRim, div_mul_cancel₀ _ w₁.ne', add_sub_cancel]
  -- before the interval: the gap before the edge is held
  obtain ⟨⟨i', f⟩, hsV, hsx⟩ := exists_cellNext_eq hD hV.1 hxV
  obtain rfl : i' = i := hV.2 _ hsV
  have hh : D.HoldsGap V ⟨i', f⟩ := by_contra fun hno => by
    have hneg := hz.2 _ hsV hno
    obtain ⟨A₁, A₂, B₁, B₂, AB, BA⟩ := gap_bounds (t := 0) hD hV.1 hsV (by simp)
    obtain ⟨hf₁, hf₂⟩ := firstStep_bounds hD hV.1 hsV
    obtain ⟨l, hl⟩ := exists_steps_cast (s := (⟨i', f⟩ : Σ i, Fin (D.sides i))) (x := x) rfl
    obtain ⟨-, -, hya⟩ := cellNext_spec hD hV.1 ⟨i', f⟩
    rw [hsx] at hya
    rw [hya] at hl
    dsimp only [x] at hl A₁ A₂ B₁ B₂ AB BA hf₁ hf₂
    rw [show D.rimAt i' (2 * (j : ℕ) + d) =
        D.rimAt i' (2 * ((f : ℕ) + (D.firstStep V ⟨i', f⟩ : ℝ)) + d) from
      (rimAt_add_period i' (2 * (j : ℕ) + d) (-l)).symm.trans (congrArg (D.rimAt i')
        (by rw [hl]; push_cast; ring))] at hneg
    refine hneg.not_gt ((chordMap_rimAt_neg_iff AB BA (by linarith) (by linarith)).2
      ⟨by linarith, ?_⟩)
    simp only [gapStop, hsx]
    linarith
  have hx : endEdge (⟨i', f⟩ : Σ i, Fin (D.sides i)) true = x :=
    (firstStep_eq_one_of_holdsGap hD hV.1 hh).2.symm.trans hsx
  refine Or.inr ⟨⟨i', f⟩, true, rfl, hh, d, ⟨⟨hd₀, hd₁⟩, ?_⟩, by rw [hx]⟩
  rw [hx]
  show D.cellWidth i' 0 ≤ -1 * (d - D.cellPos V x)
  linarith

/-- A point of `P` on a rectangle that meets the sections of a region is on a long side of the
rectangle over a gap that a member holds. -/
private theorem exists_heldRectangle (hX : IsPared P) (hD : D.IsPrime)
    {across : (Σ i, Fin (D.sides i)) × Bool → (Σ i, Fin (D.sides i)) × Bool}
    {rev : (Σ i, Fin (D.sides i)) × Bool → Bool}
    {R : (Σ i, Fin (D.sides i)) × Bool → C(I × I, X)}
    (hR : ∀ g, IsEmbedding (R g) ∧ range (R g) ⊆ parabolic P ∩ D.cut ∧
      (∀ p, R g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ p, (∃ i b z, R g p = D.side i b z) → p.1 = 0 ∨ p.1 = 1) ∧
      (∀ u, R g (0, u) = D.side g.1.1 g.2 (D.gapArc g.1.1 g.1.2 u)) ∧
      (∀ a u, R (across g) (a, u) =
        R g (unitInterval.symm a, if rev g then unitInterval.symm u else u)))
    (hdis : ∀ g g', g' ≠ g → g' ≠ across g → Disjoint (range (R g)) (range (R g')))
    (hcov : (⋃ g, range (R g)) = parabolic P ∩ D.cut) {x₁ : X} (hpar : x₁ ∈ parabolic P)
    (hxP : x₁ ∈ P ∩ D.cut) {y : X} (hy : y ∈ connectedComponentIn (parabolic P ∩ D.cut) x₁)
    (hyM : y ∈ D.memberSet Φ) :
    ∃ g a e V, x₁ = R g (a, endPoint e) ∧ V ∈ D.cellsOn g.1.1 ∧ D.cellFaces g.2 V = Φ ∧
      D.HoldsGap V g.1 := by
  obtain ⟨g₀, ⟨a₀, v₀⟩, hav⟩ := mem_iUnion.1 (hcov.symm.subset ⟨hpar, hxP.2⟩)
  -- the component is one rectangle
  have hcomp : connectedComponentIn (parabolic P ∩ D.cut) x₁ ⊆ range (R g₀) := by
    have := hX.t2Space
    set O := ⋃ g ∈ {g | g ≠ g₀ ∧ g ≠ across g₀}, range (R g)
    have hO : IsClosed O := (toFinite _).isClosed_biUnion fun g _ =>
      (isCompact_range (R g).continuous).isClosed
    have hmeet : ∀ {x}, x ∈ range (R g₀) → x ∉ O := fun {x} hx hxO => by
      obtain ⟨g, ⟨h1, h2⟩, hg⟩ := mem_iUnion₂.1 hxO
      exact disjoint_left.1 (hdis g₀ g h1 h2) hx hg
    have hcover : connectedComponentIn (parabolic P ∩ D.cut) x₁ ⊆ range (R g₀) ∪ O := by
      refine (connectedComponentIn_subset _ _).trans (hcov.symm.subset.trans ?_)
      refine iUnion_subset fun g => ?_
      by_cases h1 : g = g₀
      · rw [h1]; exact subset_union_left
      by_cases h2 : g = across g₀
      · subst h2
        refine (range_subset_iff.2 fun q => ?_).trans subset_union_left
        exact ((hR g₀).2.2.2.2.2 q.1 q.2).symm ▸ mem_range_self _
      · exact (subset_biUnion_of_mem (u := fun g => range (R g))
          (show g ∈ {g | g ≠ g₀ ∧ g ≠ across g₀} from ⟨h1, h2⟩)).trans subset_union_right
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ O
      (isCompact_range (R g₀).continuous).isClosed hO hcover
      (eq_empty_of_forall_notMem fun x hx => hmeet hx.2.1 hx.2.2)).resolve_right fun h => ?_
    exact hmeet ⟨_, hav⟩ (h (mem_connectedComponentIn ⟨hpar, hxP.2⟩))
  obtain ⟨⟨a₁, w₁⟩, rfl⟩ := hcomp hy
  obtain ⟨⟨i, b⟩, V, z, hV, hVΦ, hz, he⟩ := hyM
  -- the rectangle starting at the section
  obtain ⟨g, a, e, w, hua, hgw⟩ : ∃ g a e w,
      x₁ = R g (a, endPoint e) ∧ R g (0, w) = D.side i b z := by
    obtain ⟨e, rfl⟩ : ∃ e, v₀ = endPoint e := by
      rcases ((hR g₀).2.2.1 (a₀, v₀)).1 (hav ▸ hxP.1) with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    rcases (hR g₀).2.2.2.1 (a₁, w₁) ⟨_, _, _, he.symm⟩ with h0 | h1
    · exact ⟨g₀, a₀, e, w₁, hav.symm, by rw [← show a₁ = 0 from h0]; exact he.symm⟩
    · refine ⟨across g₀, unitInterval.symm a₀, bif rev g₀ then !e else e,
        bif rev g₀ then unitInterval.symm w₁ else w₁, ?_, ?_⟩
      · rw [← hav, (hR g₀).2.2.2.2.2, unitInterval.symm_symm]
        cases hr : rev g₀ <;> cases e <;> simp [endPoint]
      · rw [(hR g₀).2.2.2.2.2, unitInterval.symm_zero, he]
        cases hr : rev g₀ <;> simp [show a₁ = 1 from h1]
  obtain ⟨⟨k, j⟩, c⟩ := g
  rw [(hR _).2.2.2.2.1] at hgw
  obtain ⟨hw, rfl⟩ := side_inj hgw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  have hh : D.HoldsGap V ⟨k, j⟩ := by
    refine holdsGap_of_mem_cellSection hD hV j (d := 1 + (w : ℝ)) (by linarith [w.2.1])
      (by linarith [w.2.2]) (fun hj => ?_) ?_
    · obtain ⟨-, p₂⟩ := cellPos_bounds hD hV.1 hj
      obtain ⟨-, w₂⟩ := cellWidth_bounds (D := D) (t := 0) k j.pos (by simp)
      have ek : 3 / (16 * (D.sides k : ℝ)) = 3 / 16 * (1 / D.sides k) := by ring
      have hk : (0 : ℝ) < 1 / D.sides k := div_pos one_pos (Nat.cast_pos.2 j.pos)
      linarith [w.2.1]
    · rw [← add_assoc]
      exact hz
  exact ⟨(⟨k, j⟩, c), a, e, V, hua, hV, hVΦ, hh⟩

/-- **A corner of a side over which a rectangle meets the sections of a region is in one of
them.** -/
theorem side_mem_memberSet_of_parabolic (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1}
    (hpar : D.side i b z ∈ parabolic P) (hzP : D.side i b z ∈ P ∩ D.cut)
    (hM : (connectedComponentIn (parabolic P ∩ D.cut) (D.side i b z) ∩
      D.memberSet Φ).Nonempty) :
    D.side i b z ∈ D.memberSet Φ := by
  obtain ⟨across, rev, R, hacr, hR, hdis, hcov⟩ := exists_gapInvolution hX hP hD h2
  obtain ⟨y, hy, hyM⟩ := hM
  obtain ⟨g, a, e, V, hx, hV, hVΦ, hh⟩ :=
    exists_heldRectangle hX hD hR hdis hcov hpar hzP hy hyM
  have key : ∀ (g : (Σ i, Fin (D.sides i)) × Bool) (e : Bool) (V : Set (Σ i, Fin (D.sides i))),
      V ∈ D.cellsOn g.1.1 → D.cellFaces g.2 V = Φ → D.HoldsGap V g.1 →
      R g (0, endPoint e) ∈ D.memberSet Φ := fun g e V hV hVΦ hh =>
    ⟨(g.1.1, g.2), V, D.gapArc g.1.1 g.1.2 (endPoint e), hV, hVΦ,
      heldPart_subset_cellSection (t := 0) hD hV.1 hh e (by simp)
        (cellPoint_mem_heldPart (t := 0) hD hV.1 hh e (by simp)).2,
      ((hR g).2.2.2.2.1 _).symm⟩
  rcases (hR g).2.2.2.1 (a, endPoint e) ⟨i, b, z, hx.symm⟩ with h | h
  · rw [hx, show a = 0 from h]
    exact key g e V hV hVΦ hh
  · obtain ⟨V', hV', hV'Φ, hh'⟩ :=
      holdsGap_across hX hP hD h2 (hacr g).2.1 (hacr g).2.2.2 hV hh
    have he : R g (a, endPoint e) = R (across g) (0, endPoint (bif rev g then !e else e)) := by
      rw [(hR g).2.2.2.2.2, unitInterval.symm_zero, show a = 1 from h]
      cases rev g <;> cases e <;> simp [endPoint]
    rw [hx, he]
    exact key _ _ V' hV' (hV'Φ.trans hVΦ) hh'

/-- **What a region takes of the rim** is its intervals and the ways over held gaps. -/
theorem exists_held_of_mem_regionRim (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) {u : Circle} (hu : u ∈ D.regionRim φ Φ) :
    (∃ p : D.Member Φ, u ∈ D.memberArc φ p 0) ∨ ∃ a b, D.Adjacent φ Φ 0 a b ∧
      ¬ D.IsGapEnd φ Φ 0 a ∧ ∃ S : Set Circle, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧ u ∈ S ∧
        ∀ p : D.Member Φ, S ∩ D.memberArc φ p 0 ⊆ {a, b} := by
  obtain ⟨across, rev, R, hacr, hR, hdis, hcov⟩ := exists_gapInvolution hX hP hD h2
  obtain ⟨x₀, hx₀⟩ : ∃ x : X, F = D.face x := by
    rcases hu with ⟨w, V, z, -, hVΦ, -, -⟩ | ⟨-, y, -, w, V, z, -, hVΦ, -, -⟩ <;>
      (obtain ⟨x, -, rfl⟩ := hVΦ.superset hF; exact ⟨_, rfl⟩)
  have huF : φ u ∈ D.face x₀ := hx₀ ▸ hφ.mem u
  have huP : φ u ∈ P ∩ D.cut := connectedComponentIn_subset _ _ huF
  have core : ∀ (p : D.Member Φ) {s e}, D.HoldsGap p.1.2 s →
      D.edgeFace s.1 p.1.1.2 (endEdge s e).2 = F →
      (φ u ∈ D.side s.1 p.1.1.2 '' D.heldPart p.1.2 s e 0 ∨
        φ u ∈ range fun v => R (s, p.1.1.2) (v, endPoint e)) →
      ∃ a b, D.Adjacent φ Φ 0 a b ∧ ¬ D.IsGapEnd φ Φ 0 a ∧ ∃ S : Set Circle, IsPreconnected S ∧
        a ∈ S ∧ b ∈ S ∧ u ∈ S ∧ ∀ p : D.Member Φ, S ∩ D.memberArc φ p 0 ⊆ {a, b} := by
    intro p s e hs hsF h
    obtain ⟨a, b, S, -, hadj, hga, -, hS, haS, hbS, hsub, -, hmem⟩ :=
      exists_adjacent_of_holdsGap (t := 0) hX hP hD h2 hφ (by simp) p hs e hsF
        (fun g => ⟨(hacr g).2.1, (hacr g).2.2.2⟩) hR
    exact ⟨a, b, hadj, hga, S, hS, haS, hbS, hmem u h, hsub⟩
  rcases hu with ⟨⟨i, b⟩, V, z, hV, hVΦ, hz, he⟩ | ⟨hpar, y, hy, hyM⟩
  · have hze : z ∈ D.edges i := (D.slab_mem_iff i (z, height b)).1
      (show D.side i b z ∈ P from he ▸ huP.1)
    rcases exists_held_of_mem_memberSet hD hV hz hze with ⟨x, hx, r, hr, rfl, rfl⟩ |
      ⟨s, e, rfl, hs, hzs⟩
    · exact Or.inl ⟨⟨((x.1, b), V), hV, hVΦ⟩, x, hx, r, hr, he.symm⟩
    · refine Or.inr (core ⟨((s.1, b), V), hV, hVΦ⟩ hs ?_ (Or.inl ⟨z, hzs, he⟩))
      rw [hx₀]
      exact (connectedComponentIn_eq (heldPart_subset_face s e b (mem_image_of_mem _ hzs))).trans
        (connectedComponentIn_eq (show D.side s.1 b z ∈ D.face x₀ from he ▸ huF)).symm
  obtain ⟨⟨⟨k, j⟩, c⟩, a, e, V, hua, hV, hVΦ, hh⟩ :=
    exists_heldRectangle hX hD hR hdis hcov hpar huP hy hyM
  refine Or.inr (core ⟨((k, c), V), hV, hVΦ⟩ hh ?_ (Or.inr ⟨a, hua.symm⟩))
  rw [hx₀]
  have hL : (range fun v => R (⟨k, j⟩, c) (v, endPoint e)) ⊆ D.face x₀ := by
    refine subset_face (isPreconnected_range ((R _).continuous.comp
      (continuous_id.prodMk continuous_const))) (range_subset_iff.2 fun v => ?_)
      ⟨a, hua.symm⟩ huF
    exact ⟨((hR _).2.2.1 _).2 (by cases e <;> simp [endPoint]),
      ((hR _).2.1 (mem_range_self _)).2⟩
  obtain ⟨-, hend⟩ := cellPoint_mem_heldPart (t := 0) hD hV.1 hh e (by simp)
  exact (connectedComponentIn_eq (heldPart_subset_face _ e c (mem_image_of_mem _ hend))).trans
    (connectedComponentIn_eq
      ((hR (⟨k, j⟩, c)).2.2.2.2.1 (endPoint e) ▸ hL ⟨0, rfl⟩)).symm

end SkeinStructure.Guts.DiscSystem

end

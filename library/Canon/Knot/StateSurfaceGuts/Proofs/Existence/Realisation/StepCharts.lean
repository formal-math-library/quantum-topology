/-
The chart of a block between two polygons.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shells

/-!
# Blocks between two polygons

A region with three faces or more has two members.  The links join their gaps, and as the faces
at the ends agree the gaps of one member come in the order of those of the other, or in the
opposite order.  With the discs in the faces as further squares the shell is a cylinder from the
one polygon to the other, rotated by whole steps and perhaps reflected, and a ball with this
shell is the product of the polygon with the interval.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_edgeMap`: the edges of the two members correspond.
* `SkeinStructure.Guts.DiscSystem.exists_hullSquare`: a disc in a face as a square.
* `SkeinStructure.Guts.DiscSystem.exists_stepChart_of_shell`: the chart of the block.
-/

open Set Metric Topology BallCut
open scoped unitInterval ComplexConjugate Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {M : Mating D} {W : WallFamily M}

/-- Of two members of a region with three faces or more every further one is one. -/
theorem eq_member_of_three_faces (hX : IsPared P) (hD : D.IsPrime) {w w' w'' : Fin m × Bool}
    {V V' V'' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1) (hV' : V' ∈ D.cellsOn w'.1)
    (hw : w ≠ w') (h3 : 3 ≤ V.ncard) (hf : D.cellFaces w'.2 V' = D.cellFaces w.2 V)
    (hV'' : V'' ∈ D.cellsOn w''.1) (hf'' : D.cellFaces w''.2 V'' = D.cellFaces w.2 V) :
    (w'' = w ∧ V'' = V) ∨ (w'' = w' ∧ V'' = V') := by
  have hc : 3 ≤ (D.cellFaces w.2 V).ncard := by rwa [ncard_cellFaces hD hV.1]
  rcases eq_or_eq_of_three_faces hX (w := ![w, w', w'']) (V := ![V, V', V''])
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> first | rfl | exact hf | exact hf'') hc with h | h | h
  · exact absurd h hw
  · obtain rfl : w = w'' := h
    exact Or.inl ⟨rfl, eq_of_cellFaces_eq hD hV'' hV hf''⟩
  · obtain rfl : w' = w'' := h
    exact Or.inr ⟨rfl, eq_of_cellFaces_eq hD hV'' hV' (hf''.trans hf.symm)⟩

/-- **The edges of the two members with one face correspond**, all squares turning the same
way. -/
theorem exists_edgeMap (hX : IsPared P) (hD : D.IsPrime) (L : Links W) {w w' : Fin m × Bool}
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1) (hV' : V' ∈ D.cellsOn w'.1)
    (hw : w ≠ w') (h3 : 3 ≤ V.ncard) (hf : D.cellFaces w'.2 V' = D.cellFaces w.2 V) :
    ∃ (r : Bool) (xp : (Σ i, Fin (D.sides i)) → Σ i, Fin (D.sides i)),
      (∀ x ∈ V, xp x ∈ V' ∧ D.edgeFace (xp x).1 w'.2 (xp x).2 = D.edgeFace x.1 w.2 x.2) ∧
      ∀ g : D.memberGaps, g.1.1 = w → g.1.2.1 = V →
        (L.opp g).1.1 = w' ∧ (L.opp g).1.2.1 = V' ∧ L.flip g = r ∧
          ∀ e, D.linkEdge (L.opp g) (xor r e) = xp (D.linkEdge g e) := by
  have hex : ∀ x : Σ i, Fin (D.sides i), ∃ y, x ∈ V →
      y ∈ V' ∧ D.edgeFace y.1 w'.2 y.2 = D.edgeFace x.1 w.2 x.2 := fun x => by
    by_cases hx : x ∈ V
    · obtain ⟨y, hy, he⟩ := hf.superset ⟨x, hx, rfl⟩
      exact ⟨y, fun _ => ⟨hy, he⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose xp hxp using hex
  have hinj : InjOn xp V := fun x hx y hy e =>
    eq_of_edgeFace_eq hD hV.1 hx hy ((hxp x hx).2.symm.trans (e ▸ (hxp y hy).2))
  have hopp : ∀ g : D.memberGaps, g.1.1 = w → g.1.2.1 = V →
      (L.opp g).1.1 = w' ∧ (L.opp g).1.2.1 = V' ∧
        ∀ e, D.linkEdge (L.opp g) (xor (L.flip g) e) = xp (D.linkEdge g e) := by
    intro g hgw hgV
    rcases eq_member_of_three_faces hX hD hV hV' hw h3 hf (L.opp g).2.1
      (by rw [L.region_opp, hgw, hgV]) with ⟨h, -⟩ | ⟨h, h'⟩
    · exact absurd (h.trans hgw.symm) (L.opp_side_ne g)
    refine ⟨h, h', fun e => ?_⟩
    have hx := hgV ▸ linkEdge_mem hD g e
    refine eq_of_edgeFace_eq hD hV'.1 (h' ▸ linkEdge_mem hD (L.opp g) _) (hxp _ hx).1
      (b := w'.2) ?_
    rw [(hxp _ hx).2, ← h, ← hgw]
    exact L.linkFace_opp hD g e
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V) (by omega)
  obtain ⟨v, -, hv, hv1, hvi, hvs⟩ := exists_cellCycle hD hV.1 hs
  let g : ℤ → D.memberGaps := fun n => ⟨(w, V, v n), hV, hv n⟩
  have hnext : ∀ n, bif L.flip (g n) then D.cellNext V' (xp (v (n + 1))) = xp (v n)
      else D.cellNext V' (xp (v n)) = xp (v (n + 1)) := fun n => by
    obtain ⟨-, hc, hl⟩ := hopp (g n) rfl rfl
    have h0 : D.linkEdge (L.opp (g n)) (L.flip (g n)) = xp (v n) := by
      have := hl false
      rwa [Bool.xor_false] at this
    have h1 : D.linkEdge (L.opp (g n)) (!L.flip (g n)) = xp (v (n + 1)) := by
      have := hl true
      rwa [Bool.xor_true, show D.linkEdge (g n) true = v (n + 1) from (hv1 n).symm] at this
    cases hr : L.flip (g n) <;>
      simp only [hr, Bool.not_true, Bool.not_false, linkEdge, cond_true, cond_false, hc]
        at h0 h1 ⊢ <;>
      rw [← h0, ← h1]
  have hne : ∀ n, xp (v n) ≠ xp (v (n + 1 + 1)) := fun n e => by
    obtain ⟨l, hl⟩ := (hvi _ _).1 (hinj (hv _) (hv _) e)
    have h3' : (3 : ℤ) ≤ V.ncard := by exact_mod_cast h3
    rcases lt_trichotomy l 0 with h | rfl | h <;> nlinarith
  have hflip : ∀ n, L.flip (g (n + 1)) = L.flip (g n) := fun n => by
    have h0 := hnext n
    have h1 := hnext (n + 1)
    cases hr : L.flip (g n) <;> cases hr' : L.flip (g (n + 1)) <;>
      simp only [hr, hr', cond_true, cond_false] at h0 h1 ⊢
    · exact absurd (cellNext_injOn hD hV'.1 (hxp _ (hv _)).1 (hxp _ (hv _)).1
        (h0.trans h1.symm)) (hne n)
    · exact absurd (h0.symm.trans h1) (hne n)
  have hall : ∀ n, L.flip (g n) = L.flip (g 0) := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hflip, ih]
    | pred i ih =>
      have := hflip (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  refine ⟨L.flip (g 0), xp, hxp, fun g' hgw hgV => ?_⟩
  obtain ⟨h, h', hl⟩ := hopp g' hgw hgV
  obtain ⟨n, hn⟩ := hvs g'.1.2.2 (hgV ▸ g'.2.2)
  obtain rfl : g' = g n :=
    Subtype.ext (Prod.ext hgw (Prod.ext hgV hn.symm))
  exact ⟨h, h', hall n, fun e => by rw [← hall n]; exact hl e⟩

/-- **The disc of a region in a face as a square** between the arcs of the two members and the
long sides of the two links there. -/
theorem exists_hullSquare (hX : IsPared P) (hD : D.IsPrime) (L : Links W) {w w' : Fin m × Bool}
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1) (hV' : V' ∈ D.cellsOn w'.1)
    (hw : w ≠ w') (hf : D.cellFaces w'.2 V' = D.cellFaces w.2 V) {r : Bool}
    {xp : (Σ i, Fin (D.sides i)) → Σ i, Fin (D.sides i)}
    (hxp : ∀ x ∈ V, xp x ∈ V' ∧ D.edgeFace (xp x).1 w'.2 (xp x).2 = D.edgeFace x.1 w.2 x.2)
    (hg : ∀ g : D.memberGaps, g.1.1 = w → g.1.2.1 = V →
      (L.opp g).1.1 = w' ∧ (L.opp g).1.2.1 = V' ∧ L.flip g = r ∧
        ∀ e, D.linkEdge (L.opp g) (xor r e) = xp (D.linkEdge g e))
    {x : Σ i, Fin (D.sides i)} (hx : x ∈ V) :
    ∃ q : C(I × I, X), IsEmbedding q ∧
      range q = range (M.hull (D.cellFaces w.2 V) (D.edgeFace x.1 w.2 x.2)) ∧
      (∀ a, q (a, 0) = D.side w.1 w.2 (D.edgeInterval V x a)) ∧
      (∀ a, q (a, 1) = D.side w'.1 w'.2 (D.edgeInterval V' (xp x) (turn r a))) ∧
      (∀ (g : D.memberGaps) (e : Bool), g.1.1 = w → g.1.2.1 = V → D.linkEdge g e = x →
        ∀ h, q (endPoint !e, h) = L.link g (h, endPoint e)) ∧
      ∀ p, q p ∈ M.hull (D.cellFaces w.2 V) (D.edgeFace x.1 w.2 x.2) '' {z | ‖(z : ℂ)‖ = 1} ↔
        p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  have := hX.t2Space
  have hΦ : D.cellFaces w.2 V ∈ D.regions := ⟨w, V, hV, rfl⟩
  have hF : D.edgeFace x.1 w.2 x.2 ∈ D.cellFaces w.2 V := ⟨x, hx, rfl⟩
  -- the gaps on the two sides of the edge
  obtain ⟨gs, hgsw, hgsV, hgse⟩ : ∃ gs : Bool → D.memberGaps, (∀ c, (gs c).1.1 = w) ∧
      (∀ c, (gs c).1.2.1 = V) ∧ ∀ c, D.linkEdge (gs c) (!c) = x := by
    obtain ⟨p, hp, hpx⟩ := exists_cellNext_eq hD hV.1 hx
    exact ⟨fun c => bif c then ⟨(w, V, x), hV, hx⟩ else ⟨(w, V, p), hV, hp⟩,
      fun c => by cases c <;> rfl, fun c => by cases c <;> rfl,
      fun c => by cases c; exacts [hpx, rfl]⟩
  have huniq : ∀ (g : D.memberGaps) e, g.1.1 = w → g.1.2.1 = V → D.linkEdge g e = x →
      g = gs (!e) := fun g e h1 h2 h3 => by
    refine Subtype.ext (Prod.ext (h1.trans (hgsw _).symm) (Prod.ext (h2.trans (hgsV _).symm) ?_))
    have h4 := hgse (!e)
    rw [Bool.not_not] at h4
    cases e <;> simp only [linkEdge, cond_true, cond_false, h2, hgsV] at h3 h4
    · exact h3.trans h4.symm
    · exact cellNext_injOn hD hV.1 (h2 ▸ g.2.2) (hgsV _ ▸ (gs _).2.2) (h3.trans h4.symm)
  -- the four arcs
  let f : Bool → C(I, X) := fun c =>
    (L.link (gs c)).comp ⟨fun h => (h, endPoint !c), by fun_prop⟩
  let g₀ : C(I, X) := ⟨fun a => D.side w.1 w.2 (D.edgeInterval V x a),
    (continuous_side _ _).comp (D.edgeInterval V x).continuous⟩
  let g₁ : C(I, X) := ⟨fun a => D.side w'.1 w'.2 (D.edgeInterval V' (xp x) (turn r a)),
    (continuous_side _ _).comp ((D.edgeInterval V' (xp x)).continuous.comp (continuous_turn r))⟩
  let g : Bool → C(I, X) := fun b => bif b then g₁ else g₀
  have hcorner : ∀ c b, f c (endPoint b) = g b (endPoint c) := fun c b => by
    change L.link (gs c) (endPoint b, endPoint !c) = _
    cases b
    · change L.link (gs c) (0, _) = D.side w.1 w.2 _
      rw [L.link_zero, gapPiece_endPoint hD, hgse, hgsw, hgsV, Bool.not_not]
    · change L.link (gs c) (1, _) = D.side w'.1 w'.2 _
      obtain ⟨ho, hoV, hfl, hle⟩ := hg (gs c) (hgsw c) (hgsV c)
      rw [L.link_one, hfl, turn_endPoint, gapPiece_endPoint hD, hle, hgse, ho, hoV, turn_endPoint]
      congr 3
      cases r <;> cases c <;> rfl
  have hfi : ∀ c, Function.Injective (f c) := fun c u v h =>
    congrArg Prod.fst (L.injective_link (gs c) h)
  have hgi : ∀ b, Function.Injective (g b) := fun b u v h => by
    cases b
    · exact (edgeInterval_inj hD hV.1 hx hx (side_inj h).2).2
    · exact turn_injective r (edgeInterval_inj hD hV'.1 (hxp x hx).1 (hxp x hx).1 (side_inj h).2).2
  have hgg : ∀ u v, g false u ≠ g true v := fun u v h => hw (side_inj h).1
  obtain ⟨q, hq, hqr, hqf, hqg, hqb⟩ := exists_square_onto (M.isEmbedding_hull hΦ hF).1 f g hfi hgi
    hcorner
    (fun u v h => by
      refine disjoint_left.1 (L.disjoint_link (gs false) (gs true) (fun e => ?_) fun e => ?_)
        ⟨_, rfl⟩ ⟨_, h.symm⟩
      · have h0 := hgse false
        have h1 := hgse true
        rw [e] at h1
        simp only [linkEdge, Bool.not_true, Bool.not_false, cond_true, cond_false] at h0 h1
        exact (cellNext_spec hD (gs false).2.1.1 _).2.1 (h0.trans h1.symm)
      · exact hw ((hgsw true).symm.trans (e ▸ (hg _ (hgsw false) (hgsV false)).1)))
    hgg
    (fun c b u v h => by
      obtain ⟨b', rfl⟩ : ∃ b', u = endPoint b' := by
        rcases L.side_mem_link (gs c) (u, endPoint !c) (by
          cases b
          exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]) with hu | hu
        exacts [⟨false, hu⟩, ⟨true, hu⟩]
      rw [hcorner] at h
      obtain rfl : b' = b := by
        cases b <;> cases b' <;>
          first | rfl | exact absurd h (hgg _ _) | exact absurd h.symm (hgg _ _)
      exact ⟨rfl, (hgi b' h).symm⟩)
    (fun c u => by
      have := L.link_mem_hull hD (gs c) (!c) u
      rwa [linkFace, hgse, hgsw, hgsV] at this)
    (fun b u => by
      cases b
      · exact side_edgeInterval_mem_hull hD M hV hx u
      · have := side_edgeInterval_mem_hull hD M hV' (hxp x hx).1 (turn r u)
        rwa [hf, (hxp x hx).2] at this)
  refine ⟨q, hq, hqr, fun a => hqg false a, fun a => hqg true a, fun g' e h1 h2 h3 h => ?_, hqb⟩
  rw [huniq g' e h1 h2 h3, hqf (!e) h]
  change L.link (gs !e) (h, endPoint !!e) = _
  rw [Bool.not_not]

/-- A side off the frontier of the section of its cell is off the boundary and the middles. -/
theorem side_notMem_of_notMem_frontier (hX : IsPared P) (hD : D.IsPrime) (L : Links W)
    {w : Fin m × Bool} {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ D.cellSection w.1 V 0)
    (hn : (z : ℂ) ∉ frontier (D.cellSection w.1 V 0)) :
    D.side w.1 w.2 z ∉ TopManifold.boundary 3 X ∧ D.side w.1 w.2 z ∉ middles W := by
  refine ⟨fun h => hn ?_, fun h => ?_⟩
  · rw [(isCompact_cellSection (i := w.1) (t := 0) V).1.isClosed.frontier_eq]
    refine ⟨hz, fun hi => ?_⟩
    have := interior_mono (show D.cellSection w.1 V 0 ⊆ closedBall 0 1 from fun _ h => h.1) hi
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    exact this.ne ((D.slab_mem_boundary_iff _ _).1 h)
  · obtain ⟨q, ⟨a, u⟩, h⟩ := mem_iUnion.1 h
    obtain ⟨g, v, hgw, -, -, rfl⟩ := exists_gap_of_middle_eq_side L h
    obtain rfl : g.1.2.1 = V := eq_of_mem_cellSection hX hD (hgw ▸ g.2.1) hV (by simp) (by simp)
      (gapPiece_mem_cellSection hD (hgw ▸ g.2.1) g.2.2 v) hz
    exact hn (pieces_subset_frontier hX hD hV g.2.2 v).2

/-- A turn by whole steps or a reflection of a point of a polygon. -/
theorem turn_pieceAngle {k : ℕ} (hk : 0 < k) (l : ℕ) (r : Bool) (j : ℤ) (a : I) :
    (Circle.exp (2 * π * l / k) : ℂ) * (bif r then conj (Circle.exp (pieceAngle k j a) : ℂ)
      else Circle.exp (pieceAngle k j a)) =
      Circle.exp (pieceAngle k (bif r then 2 * l - j else j + 2 * l) (turn r a)) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  cases r <;> simp only [turn, cond_true, cond_false]
  · rw [← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    simp only [pieceAngle]
    push_cast
    field_simp
    ring
  · rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    simp only [pieceAngle, unitInterval.coe_symm_eq]
    push_cast
    field_simp
    ring

/-- The edges and the gaps of the two members in the orders of their cycles: shifted by whole
steps, and turned over if the squares turn. -/
theorem exists_turnSteps (hD : D.IsPrime) (L : Links W) {w w' : Fin m × Bool}
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1) (hV' : V' ∈ D.cellsOn w'.1)
    {r : Bool} {xp : (Σ i, Fin (D.sides i)) → Σ i, Fin (D.sides i)}
    (hxp : ∀ x ∈ V, xp x ∈ V')
    (hg : ∀ g : D.memberGaps, g.1.1 = w → g.1.2.1 = V →
      (L.opp g).1.1 = w' ∧ (L.opp g).1.2.1 = V' ∧ L.flip g = r ∧
        ∀ e, D.linkEdge (L.opp g) (xor r e) = xp (D.linkEdge g e))
    {v v' : ℤ → Σ i, Fin (D.sides i)} (hv : ∀ n, v n ∈ V)
    (hv1 : ∀ n, v (n + 1) = D.cellNext V (v n)) (hv' : ∀ n, v' n ∈ V')
    (hv1' : ∀ n, v' (n + 1) = D.cellNext V' (v' n)) {k : ℕ} (hk : 0 < k)
    (hvi' : ∀ n n', v' n = v' n' ↔ (k : ℤ) ∣ n' - n) (hvs' : ∀ x ∈ V', ∃ n, v' n = x) :
    ∃ l : ℕ, ∀ n, xp (v n) = v' (bif r then l - n else n + l) ∧
      (L.opp ⟨(w, V, v n), hV, hv n⟩).1.2.2 = v' (bif r then l - n - 1 else n + l) := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, xp (v 0) = v' l := by
    obtain ⟨l₀, hl₀⟩ := hvs' _ (hxp _ (hv 0))
    refine ⟨(l₀ % k).toNat, hl₀.symm.trans ((hvi' _ _).2 ?_)⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact ⟨-(l₀ / k), by linarith [Int.emod_add_mul_ediv l₀ k]⟩
  let gn : ℤ → D.memberGaps := fun n => ⟨(w, V, v n), hV, hv n⟩
  have hstep : ∀ n, bif r then D.cellNext V' (xp (v (n + 1))) = xp (v n)
      else D.cellNext V' (xp (v n)) = xp (v (n + 1)) := fun n => by
    obtain ⟨-, hc, -, hle⟩ := hg (gn n) rfl rfl
    have h0 := hle false
    have h1 := hle true
    rw [show D.linkEdge (gn n) true = v (n + 1) from (hv1 n).symm,
      show D.linkEdge (gn n) false = v n from rfl] at *
    cases r <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, linkEdge, hc,
        cond_true, cond_false] at h0 h1 ⊢ <;>
      rw [← h0, ← h1]
  have hxv : ∀ n, xp (v n) = v' (bif r then l - n else n + l) := fun n => by
    induction n using Int.induction_on with
    | zero => cases r <;> simpa using hl
    | succ i ih =>
      have h := hstep i
      cases r <;> simp only [cond_true, cond_false] at ih h ⊢
      · rw [← h, ih, ← hv1']
        ring_nf
      · refine cellNext_injOn hD hV'.1 (hxp _ (hv _)) (hv' _) ?_
        rw [h, ih, ← hv1']
        ring_nf
    | pred i ih =>
      have h := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      cases r <;> simp only [cond_true, cond_false] at ih h ⊢
      · refine cellNext_injOn hD hV'.1 (hxp _ (hv _)) (hv' _) ?_
        rw [h, ih, ← hv1']
        ring_nf
      · rw [← h, ih, ← hv1']
        ring_nf
  refine ⟨l, fun n => ⟨hxv n, ?_⟩⟩
  obtain ⟨-, -, -, hle⟩ := hg (gn n) rfl rfl
  have h := hle r
  rw [Bool.xor_self] at h
  rw [show (L.opp (gn n)).1.2.2 = xp (D.linkEdge (gn n) r) from h]
  cases r <;> simp only [linkEdge, gn, cond_true, cond_false]
  · rw [hxv, cond_false]
  · rw [← hv1, hxv, cond_true]
    ring_nf

/-- **The sides of a block between two members as squares**: the discs in the faces and the links,
each from its arc on the one member to its arc on the other. -/
theorem exists_shellSquares (hX : IsPared P) (hD : D.IsPrime) (L : Links W) {w w' : Fin m × Bool}
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1) (hV' : V' ∈ D.cellsOn w'.1)
    (hw : w ≠ w') (hf : D.cellFaces w'.2 V' = D.cellFaces w.2 V) {r : Bool}
    {xp : (Σ i, Fin (D.sides i)) → Σ i, Fin (D.sides i)}
    (hxp : ∀ x ∈ V, xp x ∈ V' ∧ D.edgeFace (xp x).1 w'.2 (xp x).2 = D.edgeFace x.1 w.2 x.2)
    (hg : ∀ g : D.memberGaps, g.1.1 = w → g.1.2.1 = V →
      (L.opp g).1.1 = w' ∧ (L.opp g).1.2.1 = V' ∧ L.flip g = r ∧
        ∀ e, D.linkEdge (L.opp g) (xor r e) = xp (D.linkEdge g e)) :
    ∃ Λ : V × Bool → C(I × I, X),
      (∀ x : V, ∀ a, Λ (x, false) (a, 0) = D.side w.1 w.2 (D.edgeInterval V x a) ∧
        Λ (x, false) (a, 1) = D.side w'.1 w'.2 (D.edgeInterval V' (xp x) (turn r a))) ∧
      (∀ x : V, ∀ p, Λ (x, true) p = L.link ⟨(w, V, x.1), hV, x.2⟩ (p.2, p.1)) ∧
      (∀ k, range (Λ k) ⊆ regionShell L (D.cellFaces w.2 V)) ∧
      (∀ k, Function.Injective fun a => Λ k (a, 0)) ∧
      (∀ k k' p q, Λ k p = Λ k' q → p.2 = q.2 ∧ ∀ u, Λ k (p.1, u) = Λ k' (q.1, u)) ∧
      (∀ k p z, Λ k p = D.side w.1 w.2 z → p.2 = 0) ∧
      (∀ k p z, Λ k p = D.side w'.1 w'.2 z → p.2 = 1) ∧
      ∀ (x : V) (a u : I), a ≠ 0 → a ≠ 1 →
        Λ (x, false) (a, u) ∈ P ∧ Λ (x, false) (a, u) ∉ middles W := by
  set Φ := D.cellFaces w.2 V with hΦdef
  have hΦ : Φ ∈ D.regions := ⟨w, V, hV, rfl⟩
  have hΦ' : ∀ (x : V), D.edgeFace x.1.1 w.2 x.1.2 ∈ Φ := fun x => ⟨_, x.2, rfl⟩
  choose Q hQe hQr hQ0 hQ1 hQl hQb using fun x : V =>
    exists_hullSquare hX hD L hV hV' hw hf hxp hg x.2
  let gap : V → D.memberGaps := fun x => ⟨(w, V, x.1), hV, x.2⟩
  let tr : C(I × I, I × I) := ⟨Prod.swap, continuous_swap⟩
  let Λ : V × Bool → C(I × I, X) := fun k => bif k.2 then (L.link (gap k.1)).comp tr else Q k.1
  have hΛs : ∀ k, range (Λ k) ⊆ regionShell L Φ := by
    rintro ⟨x, _ | _⟩
    · refine (hQr x).subset.trans fun y hy => Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, ?_, hy⟩))
      exact ⟨_, x.2, rfl⟩
    · exact range_subset_iff.2 fun p => Or.inr (mem_iUnion₂.2 ⟨gap x, rfl, tr p, rfl⟩)
  have hinj : ∀ k, Function.Injective fun a => Λ k (a, 0) := by
    rintro ⟨x, _ | _⟩ a a' h
    · exact congrArg Prod.fst ((hQe x).injective h)
    · exact congrArg Prod.snd (L.injective_link (gap x) h)
  have hface : ∀ x y : V, ∀ p p', Q x p = Q y p' → x = y := by
    intro x y p p' h
    have hmem : ∀ (x : V) p, Q x p ∈ D.edgeFace x.1.1 w.2 x.1.2 := fun x p =>
      (M.isEmbedding_hull hΦ (F := D.edgeFace x.1.1 w.2 x.1.2) ⟨_, x.2, rfl⟩).2
        ((hQr x).subset (mem_range_self p))
    exact Subtype.ext (eq_of_edgeFace_eq hD hV.1 x.2 y.2
      (edgeFace_eq_of_mem (hmem x p) (h ▸ hmem y p')))
  have hcross : ∀ (x y : V) (p q : I × I), L.link (gap x) (p.2, p.1) = Q y q →
      p.2 = q.2 ∧ ∀ u, L.link (gap x) (u, p.1) = Q y (q.1, u) := by
    rintro x y ⟨a, h⟩ ⟨b, h'⟩ he
    have hm : L.link (gap x) (h, a) ∈ range (M.hull Φ (D.edgeFace y.1.1 w.2 y.1.2)) :=
      he ▸ (hQr y).subset (mem_range_self _)
    obtain ⟨e, rfl, hFe⟩ := L.eq_of_link_mem_hull hD hΦ ⟨_, y.2, rfl⟩ hm
    have hy : D.linkEdge (gap x) e = y.1 :=
      (eq_of_edgeFace_eq hD hV.1 y.2 (linkEdge_mem hD (gap x) e) hFe).symm
    have hl := hQl y (gap x) e rfl rfl hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hQe y).injective ((hl h).trans he).symm)
    exact ⟨rfl, fun u => (hl u).symm⟩
  have hmeet : ∀ k k' p q, Λ k p = Λ k' q → p.2 = q.2 ∧
      ∀ u, Λ k (p.1, u) = Λ k' (q.1, u) := by
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ p q h
    · obtain rfl := hface x y p q h
      obtain rfl := (hQe x).injective h
      exact ⟨rfl, fun _ => rfl⟩
    · obtain ⟨h1, h2⟩ := hcross y x q p h.symm
      exact ⟨h1.symm, fun u => (h2 u).symm⟩
    · exact hcross x y p q h
    · have hxy : gap x = gap y := by
        by_contra hne
        refine disjoint_left.1 (L.disjoint_link (gap x) (gap y) (Ne.symm hne) fun e => ?_)
          ⟨_, rfl⟩ ⟨_, h.symm⟩
        have hs : (gap y).1.1 = (L.opp (gap x)).1.1 := congrArg (fun g => g.1.1) e
        exact hw (hs.trans (hg (gap x) rfl rfl).1)
      obtain rfl : x = y := Subtype.ext (congrArg (fun g : D.memberGaps => g.1.2.2) hxy)
      obtain rfl : p = q := Prod.swap_injective (L.injective_link (gap x) h)
      exact ⟨rfl, fun _ => rfl⟩
  refine ⟨Λ, fun x a => ⟨hQ0 x a, hQ1 x a⟩, fun x p => rfl, hΛs, hinj, hmeet, ?_, ?_, ?_⟩
  · rintro ⟨x, _ | _⟩ ⟨a, u⟩ z hz
    · have hm : D.side w.1 w.2 z ∈ range (M.hull Φ (D.edgeFace x.1.1 w.2 x.1.2)) :=
        (show Q x (a, u) = _ from hz) ▸ (hQr x).subset (mem_range_self _)
      obtain ⟨V₂, hV₂, hf₂, y, hy, hyF, b, hb⟩ :=
        exists_edgeInterval_of_mem_hull hX hD M hΦ (hΦ' x) hm
      obtain rfl : V₂ = V := eq_of_cellFaces_eq hD hV₂ hV hf₂
      obtain rfl : y = x.1 := eq_of_edgeFace_eq hD hV.1 hy x.2 hyF
      exact (Prod.mk.inj ((hQe x).injective
        ((hQ0 x b).trans ((congrArg _ hb.symm).trans hz.symm)).symm)).2
    · rcases L.eq_of_link_eq_side (show L.link (gap x) (u, a) = _ from hz)
        with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h
      · exact absurd (h.symm.trans (hg (gap x) rfl rfl).1) hw
  · rintro ⟨x, _ | _⟩ ⟨a, u⟩ z hz
    · have hm : D.side w'.1 w'.2 z ∈ range (M.hull Φ (D.edgeFace x.1.1 w.2 x.1.2)) :=
        (show Q x (a, u) = _ from hz) ▸ (hQr x).subset (mem_range_self _)
      obtain ⟨V₂, hV₂, hf₂, y, hy, hyF, b, hb⟩ :=
        exists_edgeInterval_of_mem_hull hX hD M hΦ (hΦ' x) hm
      obtain rfl : V₂ = V' := eq_of_cellFaces_eq hD hV₂ hV' (hf₂.trans hf.symm)
      obtain rfl : y = xp x.1 :=
        eq_of_edgeFace_eq hD hV'.1 hy (hxp _ x.2).1 (hyF.trans (hxp _ x.2).2.symm)
      refine (Prod.mk.inj ((hQe x).injective (?_ : Q x (a, u) = Q x (turn r b, 1)))).2
      rw [hQ1, turn_xor, Bool.xor_self]
      exact (show Q x (a, u) = _ from hz).trans (congrArg _ hb)
    · rcases L.eq_of_link_eq_side (show L.link (gap x) (u, a) = _ from hz)
        with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact absurd (show w = w' from h) hw
      · exact h
  intro x a u ha₀ ha₁
  have hmem := (hQr x).subset (mem_range_self (a, u))
  refine ⟨(connectedComponentIn_subset _ _
    ((M.isEmbedding_hull hΦ (hΦ' x)).2 hmem)).1, fun hm => ?_⟩
  show False
  obtain ⟨q, ⟨b, c⟩, hq⟩ := mem_iUnion.1 hm
  have hq' : W.wall q ((b, c), 0) = Q x (a, u) := hq
  have hb := (middle_mem_hull hD L hΦ (hΦ' x) (hq'.symm ▸ hmem)).2
  rw [hq', hQb] at hb
  have hends : ∀ {w₁ : Fin m × Bool} {V₁ : Set (Σ i, Fin (D.sides i))} {y : Σ i, Fin (D.sides i)}
      {c : I}, V₁ ∈ D.cellsOn w₁.1 → y ∈ V₁ →
      D.side w₁.1 w₁.2 (D.edgeInterval V₁ y c) ∈ middles W → c = 0 ∨ c = 1 := by
    intro w₁ V₁ y c hV₁ hy hc
    obtain ⟨q, ⟨b, d⟩, hq⟩ := mem_iUnion.1 hc
    obtain ⟨g, e, hgw, -, -, he⟩ := exists_gap_of_middle_eq_side L hq
    obtain rfl : g.1.2.1 = V₁ := eq_of_mem_cellSection hX hD (hgw ▸ g.2.1) hV₁ (by simp) (by simp)
      (gapPiece_mem_cellSection hD (hgw ▸ g.2.1) g.2.2 e)
      (he ▸ edgeInterval_mem_cellSection hD hV₁ hy c)
    rcases edgeInterval_eq_gapPiece hD hV₁.1 hy g.2.2 he with ⟨-, h, -⟩ | ⟨-, h, -⟩
    exacts [Or.inr h, Or.inl h]
  change Q x (a, u) ∈ middles W at hm
  rcases hb with h' | h' | h' | h'
  · exact ha₀ h'
  · exact ha₁ h'
  · obtain rfl : u = 0 := h'
    rw [hQ0] at hm
    exact (hends hV x.2 hm).elim ha₀ ha₁
  · obtain rfl : u = 1 := h'
    rw [hQ1] at hm
    exact ((turn_eq_end_iff r a).1 (hends hV' (hxp _ x.2).1 hm)).elim ha₀ ha₁

/-- **The block of a region with three faces or more between its two polygons.** -/
theorem exists_stepChart_of_shell (hX : IsPared P) (hD : D.IsPrime) (L : Links W)
    {w w' : Fin m × Bool} {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1)
    (hV' : V' ∈ D.cellsOn w'.1) (hw : w ≠ w') (h3 : 3 ≤ V.ncard)
    (hf : D.cellFaces w'.2 V' = D.cellFaces w.2 V)
    {pc pc' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hpc : D.IsPolygonChart w.1 V pc) (hpc' : D.IsPolygonChart w'.1 V' pc')
    {K : Set X} (hK : IsBallPair (ℂ × ℝ) K (D.cutSphere ∪ middles W))
    (hKS : regionShell L (D.cellFaces w.2 V) ⊆ K) :
    ∃ (H : closedBall (0 : ℂ) 1 × I → X) (l : ℕ) (r : Bool), IsEmbedding H ∧ range H = K ∧
      K ∩ (D.cutSphere ∪ middles W) ⊆ regionShell L (D.cellFaces w.2 V) ∧
      (∀ z, H (z, 0) = D.side w.1 w.2 (pc z)) ∧
      (∀ z z' : closedBall (0 : ℂ) 1,
        (z' : ℂ) = Complex.exp (2 * Real.pi * l / V.ncard * Complex.I) *
          (bif r then conj (z : ℂ) else z) →
        H (z, 1) = D.side w'.1 w'.2 (pc' z')) ∧
      ∀ z u, (H (z, u) ∈ P ↔ H (z, 0) ∈ P) ∧
        (H (z, u) ∈ TopManifold.boundary 3 X ↔ H (z, 0) ∈ TopManifold.boundary 3 X) ∧
        ((∃ q a, H (z, u) = W.wall q (a, 0)) ↔ ∃ q a, H (z, 0) = W.wall q (a, 0)) := by
  classical
  have := hX.t2Space
  set Φ := D.cellFaces w.2 V with hΦdef
  set T := D.cutSphere ∪ middles W with hTdef
  have hΦ : Φ ∈ D.regions := ⟨w, V, hV, rfl⟩
  have hkk : V'.ncard = V.ncard := by
    rw [← ncard_cellFaces hD hV'.1 w'.2, hf, ncard_cellFaces hD hV.1]
  obtain ⟨hpce, hpcr, hpcf, v, hv, hv1, hvi, hvs, hpcp, hpcov⟩ := hpc
  obtain ⟨hpce', hpcr', hpcf', v', hv', hv1', hvi', hvs', hpcp', -⟩ := hpc'
  rw [hkk] at hvi' hpcp'
  set k := V.ncard with hk
  have hk0 : 0 < k := by omega
  obtain ⟨r, xp, hxp, hg⟩ := exists_edgeMap hX hD L hV hV' hw h3 hf
  obtain ⟨l, hstep⟩ :=
    exists_turnSteps hD L hV hV' (fun x hx => (hxp x hx).1) hg hv hv1 hv' hv1' hk0 hvi' hvs'
  -- the caps
  set ω : Circle := Circle.exp (2 * π * l / k) with hω
  let rot : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨(ω : ℂ) * (bif r then conj (z : ℂ) else z), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, one_mul]
      cases r
      · exact mem_closedBall_zero_iff.1 z.2
      · rw [cond_true, Complex.norm_conj]
        exact mem_closedBall_zero_iff.1 z.2)⟩
  have hrotc : Continuous rot := by
    refine Continuous.subtype_mk (continuous_const.mul ?_) _
    cases r <;> simp only [cond_true, cond_false]
    exacts [continuous_subtype_val, Complex.continuous_conj.comp continuous_subtype_val]
  have hroti : Function.Injective rot := fun z z' h => by
    have := mul_left_cancel₀ (Circle.coe_ne_zero ω) (congrArg Subtype.val h :)
    cases r <;> simp only [cond_true, cond_false] at this
    exacts [Subtype.ext this, Subtype.ext (star_injective this)]
  have hrotn : ∀ z, ‖(rot z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => by
    simp only [rot, norm_mul, Circle.norm_coe, one_mul]
    cases r <;> simp
  let e₀ : closedBall (0 : ℂ) 1 → X := fun z => D.side w.1 w.2 (pc z)
  let e₁ : closedBall (0 : ℂ) 1 → X := fun z => D.side w'.1 w'.2 (pc' (rot z))
  have he₀ : IsEmbedding e₀ := (((continuous_side _ _).comp pc.continuous).isClosedEmbedding
    fun z z' h => hpce.injective (side_inj h).2).isEmbedding
  have he₁ : IsEmbedding e₁ := (((continuous_side _ _).comp (pc'.continuous.comp
    hrotc)).isClosedEmbedding fun z z' h => hroti (hpce'.injective (side_inj h).2)).isEmbedding
  have hsec : ∀ z, (pc z : ℂ) ∈ D.cellSection w.1 V 0 := fun z => hpcr.subset (mem_range_self z)
  have hsec' : ∀ z, (pc' z : ℂ) ∈ D.cellSection w'.1 V' 0 :=
    fun z => hpcr'.subset (mem_range_self z)
  have hshell : regionShell L Φ ⊆ K ∩ T := fun x hx =>
    ⟨hKS hx, (regionShell_subset hX L hΦ hx).2⟩
  have h₀B : range e₀ ⊆ regionShell L Φ := range_subset_iff.2 fun z =>
    Or.inl (Or.inl ⟨w, V, pc z, hV, rfl, hsec z, rfl⟩)
  have h₁B : range e₁ ⊆ regionShell L Φ := range_subset_iff.2 fun z =>
    Or.inl (Or.inl ⟨w', V', _, hV', hf, hsec' (rot z), rfl⟩)
  obtain ⟨Λ, hQ, hΛl, hΛs, hinj, hmeet, hcap₀, hcap₁, hint⟩ :=
    exists_shellSquares hX hD L hV hV' hw hf hxp hg
  have hgap : ∀ n a, Λ (⟨v n, hv n⟩, true) (a, 0) = D.side w.1 w.2 (D.gapPiece V (v n) a) :=
    fun n a => (hΛl _ _).trans (L.link_zero ⟨(w, V, v n), hV, hv n⟩ a)
  have hedge : ∀ n a, Λ (⟨v n, hv n⟩, false) (a, 0) = D.side w.1 w.2 (D.edgeInterval V (v n) a) :=
    fun n a => (hQ _ a).1
  have hangle : ∀ n (a : I), ∃ z : closedBall (0 : ℂ) 1,
      (z : ℂ) = Circle.exp (pieceAngle k n a) ∧ ‖(z : ℂ)‖ = 1 := fun n a =>
    ⟨⟨(Circle.exp (pieceAngle k n a) : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
      rfl, Circle.norm_coe _⟩
  have hrim : e₀ '' {z | ‖(z : ℂ)‖ = 1} = ⋃ k, range fun a => Λ k (a, 0) := by
    refine Subset.antisymm ?_ (iUnion_subset fun kx => range_subset_iff.2 fun a => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨n, a, h | h⟩ := hpcov z hz
      · exact mem_iUnion.2 ⟨(⟨v n, hv n⟩, false), a, (hedge n a).trans
          (congrArg _ ((hpcp n a z).1 h).symm)⟩
      · exact mem_iUnion.2 ⟨(⟨v n, hv n⟩, true), a, (hgap n a).trans
          (congrArg _ ((hpcp n a z).2 h).symm)⟩
    · obtain ⟨⟨x, hx⟩, b⟩ := kx
      obtain ⟨n, rfl⟩ := hvs x hx
      cases b
      · obtain ⟨z, hz, hzn⟩ := hangle (2 * n) a
        exact ⟨z, hzn, (congrArg _ ((hpcp n a z).1 hz)).trans (hedge n a).symm⟩
      · obtain ⟨z, hz, hzn⟩ := hangle (2 * n + 1) a
        exact ⟨z, hzn, (congrArg _ ((hpcp n a z).2 hz)).trans (hgap n a).symm⟩
  have hrot : ∀ (z : closedBall (0 : ℂ) 1) (j : ℤ) (a : I),
      (z : ℂ) = Circle.exp (pieceAngle k j a) → (rot z : ℂ) =
        Circle.exp (pieceAngle k (bif r then 2 * l - j else j + 2 * l) (turn r a)) := fun z j a h =>
    by
      change (ω : ℂ) * _ = _
      rw [h]
      exact turn_pieceAngle hk0 l r j a
  have htop : ∀ k a z, e₀ z = Λ k (a, 0) → e₁ z = Λ k (a, 1) := by
    rintro ⟨⟨x, hx⟩, b⟩ a z hz
    obtain ⟨n, rfl⟩ := hvs x hx
    change D.side w'.1 w'.2 (pc' (rot z)) = _
    obtain ⟨hxn, hon⟩ := hstep n
    cases b
    · obtain ⟨z₁, hz₁, -⟩ := hangle (2 * n) a
      obtain rfl : z = z₁ := he₀.injective
        (hz.trans ((hedge n a).trans (congrArg _ ((hpcp n a z₁).1 hz₁).symm)))
      rw [(hQ _ a).2, hxn]
      refine congrArg _ ((hpcp' _ (turn r a) (rot z)).1 ((hrot z _ a hz₁).trans ?_))
      congr 3
      cases r <;> simp only [cond_true, cond_false] <;> ring
    · obtain ⟨z₁, hz₁, -⟩ := hangle (2 * n + 1) a
      obtain rfl : z = z₁ := he₀.injective
        (hz.trans ((hgap n a).trans (congrArg _ ((hpcp n a z₁).2 hz₁).symm)))
      obtain ⟨ho, hoV, hfl, -⟩ := hg ⟨(w, V, v n), hV, hv n⟩ rfl rfl
      rw [hΛl, L.link_one, ho, hoV, hfl, hon]
      refine congrArg _ ((hpcp' _ (turn r a) (rot z)).2 ((hrot z _ a hz₁).trans ?_))
      congr 3
      cases r <;> simp only [cond_true, cond_false] <;> ring
  obtain ⟨H, hH, hHr, hH0, hH1, hHΛ, hHT, hKT⟩ := exists_blockChart_of_squares hK he₀ he₁
    (h₀B.trans hshell) (h₁B.trans hshell)
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => hw (side_inj (hz.trans hz'.symm)).1)
    Λ hrim hinj (fun k => (hΛs k).trans hshell) htop hmeet
    (fun k p ⟨z, hz⟩ => hcap₀ k p _ hz.symm) fun k p ⟨z, hz⟩ => hcap₁ k p _ hz.symm
  refine ⟨H, l, r, hH, hHr, ?_, hH0, fun z z' hz' => ?_, fun z u => ?_⟩
  · rw [hKT]
    exact union_subset (union_subset h₀B h₁B) (iUnion_subset hΛs)
  · rw [hH1]
    refine congrArg (fun z => D.side w'.1 w'.2 (pc' z)) (Subtype.ext ?_)
    change (ω : ℂ) * _ = _
    rw [hz', hω, Circle.coe_exp]
    congr 1
    push_cast
    rfl
  have hmid : ∀ y, (∃ q a, y = W.wall q (a, 0)) ↔ y ∈ middles W := fun y => by
    simp only [middles, mem_iUnion, mem_range, eq_comm]
  simp only [hmid]
  suffices key : ∃ A B C : Prop, ∀ u, (H (z, u) ∈ P ↔ A) ∧
      (H (z, u) ∈ TopManifold.boundary 3 X ↔ B) ∧ (H (z, u) ∈ middles W ↔ C) by
    obtain ⟨A, B, C, h⟩ := key
    exact ⟨(h u).1.trans (h 0).1.symm, (h u).2.1.trans (h 0).2.1.symm,
      (h u).2.2.trans (h 0).2.2.symm⟩
  by_cases hzn : ‖(z : ℂ)‖ = 1
  swap
  · refine ⟨False, False, False, fun v => ?_⟩
    suffices h : H (z, v) ∉ TopManifold.boundary 3 X ∧ H (z, v) ∉ middles W from
      ⟨iff_of_false (fun h' => h.1 (hX.subset_boundary h')) id, iff_of_false h.1 id,
        iff_of_false h.2 id⟩
    by_cases h0 : v = 0
    · subst h0
      rw [hH0]
      exact side_notMem_of_notMem_frontier hX hD L hV (hsec z) fun h => hzn ((hpcf z).1 h)
    by_cases h1 : v = 1
    · subst h1
      rw [hH1]
      refine side_notMem_of_notMem_frontier hX hD L hV' (hsec' _) fun h => hzn ?_
      rw [← hrotn]
      exact (hpcf' _).1 h
    have hnT : H (z, v) ∉ T := fun h => by
      rcases (hHT _).1 h with h | h | h
      exacts [h0 h, h1 h, hzn h]
    exact ⟨fun h => hnT (Or.inl (Or.inr h)), fun h => hnT (Or.inr h)⟩
  have hgapcase : ∀ (n : ℤ) (a : I), (z : ℂ) = Circle.exp (pieceAngle k (2 * n + 1) a) →
      ∃ A B C : Prop, ∀ v, (H (z, v) ∈ P ↔ A) ∧
        (H (z, v) ∈ TopManifold.boundary 3 X ↔ B) ∧ (H (z, v) ∈ middles W ↔ C) := fun n a h => by
    refine ⟨a = 0 ∨ a = 1, D.HoldsGap V (v n) ∨ a = 0 ∨ a = 1, ¬ D.HoldsGap V (v n),
      fun u => ?_⟩
    rw [hHΛ (⟨v n, hv n⟩, true) a z u ((congrArg _ ((hpcp n a z).2 h)).trans (hgap n a).symm),
      hΛl]
    exact ⟨L.link_mem_iff _ _, L.link_mem_boundary_iff _ _, link_mem_middles_iff L _ _⟩
  obtain ⟨n, a, h | h⟩ := hpcov z hzn
  swap
  · exact hgapcase n a h
  by_cases ha : a = 0 ∨ a = 1
  · have hpa : ∀ (j : ℤ) (a b : I), (a : ℝ) = (b : ℝ) + 1 →
        pieceAngle k j a = pieceAngle k (j + 1) b := fun j a b e => by
      simp only [pieceAngle, e]
      push_cast
      ring_nf
    rcases ha with rfl | rfl
    · refine hgapcase (n - 1) 1 (h.trans ?_)
      rw [hpa (2 * (n - 1) + 1) 1 0 (by simp)]
      ring_nf
    · refine hgapcase n 0 (h.trans ?_)
      rw [hpa (2 * n) 1 0 (by simp)]
  refine ⟨True, True, False, fun u => ?_⟩
  rw [hHΛ (⟨v n, hv n⟩, false) a z u ((congrArg _ ((hpcp n a z).1 h)).trans (hedge n a).symm)]
  rw [not_or] at ha
  obtain ⟨hP, hm⟩ := hint ⟨v n, hv n⟩ a u ha.1 ha.2
  exact ⟨iff_true_intro hP, iff_true_intro (hX.subset_boundary hP), iff_of_false hm id⟩

end SkeinStructure.Guts.DiscSystem

end

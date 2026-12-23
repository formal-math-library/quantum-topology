/-
A local certificate for the strips of the upper ball to be joined.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips

/-!
# Colourings of the upper ball

The upper faces of a code are told apart by three labels at the slots, each passed on from crossing
to crossing by equations at the single crossings: one constant round the faces of the code, one
constant along the state circles, and one, for the nodes, which the first two determine.  The
strips are followed as a relation between slots: along an edge, straight over a crossing, and
across a bigon.  If slots with one pair of node labels at their two edge ends are so related, the
strips on one pair of upper faces are joined.

## Main definitions

* `SkeinStructure.Guts.StateMap.UpperColouring`: the three labels.
* `SkeinStructure.Guts.StateMap.StrandJoined`: the relation between slots.

## Main results

* `SkeinStructure.Guts.StateMap.UpperColouring.hasJoinedStrips`
-/

noncomputable section

open Equiv Equiv.Perm Relation Canon Canon.UnorientedDiagram
open SkeinStructure.StateSurface (acrossBand)

namespace SkeinStructure.Guts.StateMap

variable {D : Canon.UnorientedDiagram} {A B V : Type*}

/-- Labels of faces, circles and nodes, the last read at the slots as they leave their
crossings. -/
structure UpperColouring (D : Canon.UnorientedDiagram) (A B V : Type*) where
  /-- The label of the face on the left of the edge that leaves by a slot. -/
  face : Fin D.numCrossings × Fin 4 → A
  /-- The label of the circle through a slot. -/
  circle : Fin D.numCrossings × Fin 4 → B
  /-- The label of the node of a slot. -/
  value : Fin D.numCrossings × Fin 4 → V
  /-- The face label is constant round the faces. -/
  face_apply : ∀ x, face (facePerm D x) = face x
  /-- The circle label is constant along the edges. -/
  circle_edge : ∀ x, circle (D.edge x) = circle x
  /-- The circle label is constant along the arcs. -/
  circle_arc : ∀ x, circle (D.arcPartner false x) = circle x
  /-- Arriving by slot `1` or `3` the node goes on along the circle. -/
  value_of_not_facesBand : ∀ x, ¬D.FacesBand (D.nextSlot x) → value (D.nextSlot x) = value x
  /-- The node of an edge is joined to the far side of the circle at the other end of its band. -/
  value_band : ∀ x, D.FacesBand x → value (D.arcPartner true x) = value x
  /-- The face and the circle determine the node. -/
  value_eq : ∀ x z, D.FacesBand x → D.FacesBand z → face x = face z → circle x = circle z →
    value x = value z

variable (D) in
/-- One step between slots: along an edge, straight over a crossing, or across a bigon. -/
inductive StrandStep : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 → Prop
  | edge (x) : StrandStep x (D.edge x)
  | straightOn (x) : D.FacesBand x → StrandStep x (x.1, x.2 + 2)
  | bigon {g h : Slot D} : BigonPartner D g h →
      StrandStep (D.arcPartner true g.1) (D.arcPartner true h.1)

variable (D) in
/-- Slots on strips that are joined. -/
def StrandJoined : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 → Prop :=
  EqvGen (StrandStep D)

/-- The route of the strand that leaves by `d` comes first to an undercrossing at the band of
`g`. -/
def Reaches (d : Fin D.numCrossings × Fin 4) (g : Slot D) : Prop :=
  ∃ k, (fun a => D.edge (a.1, a.2 + 2))^[k] (D.edge d) = D.arcPartner true g.1 ∧
    ∀ j < k, D.FacesBand ((fun a => D.edge (a.1, a.2 + 2))^[j] (D.edge d))

/-- A route comes first to one undercrossing. -/
theorem Reaches.eq {d : Fin D.numCrossings × Fin 4} {g g' : Slot D} (h : Reaches d g)
    (h' : Reaches d g') : g = g' := by
  obtain ⟨k, hk, hk'⟩ := h
  obtain ⟨k', hk₁, hk₁'⟩ := h'
  have hno : ∀ g : Slot D, ¬D.FacesBand (D.arcPartner true g.1) := fun g h =>
    (facesBand_bandPartner g.1).1 h g.2
  obtain e | e | e := lt_trichotomy k k'
  · exact absurd (hk ▸ hk₁' k e) (hno g)
  · subst e
    exact Subtype.ext
      ((Function.Involutive.injective (D.arcPartner_arcPartner true)) (hk.symm.trans hk₁))
  · exact absurd (hk₁ ▸ hk' k' e) (hno g')

/-- A slot starts the route back from the undercrossing before it. -/
theorem reaches_edge_arcPartner (g : Slot D) : Reaches (D.edge (D.arcPartner true g.1)) g :=
  ⟨0, by simp [D.edge_edge], by omega⟩

/-- The first return of a permutation is the first point of the set that is met. -/
theorem firstReturnPerm_eq {σ : Perm (Fin D.numCrossings × Fin 4)} {x y : Slot D} {m : ℕ}
    (hy : (⇑σ)^[m + 1] x.1 = y.1) (hbefore : ∀ i < m, ¬D.FacesBand ((⇑σ)^[i + 1] x.1)) :
    LinkDiagram.firstReturnPerm σ D.FacesBand x = y := by
  obtain ⟨hmem, hfirst⟩ := LinkDiagram.returnTime_spec σ D.FacesBand x.2
  refine Subtype.ext ((Eq.trans ?_ hy))
  show (⇑σ)^[LinkDiagram.returnTime σ D.FacesBand x.1 + 1] x.1 = _
  congr 2
  obtain e | e | e := lt_trichotomy (LinkDiagram.returnTime σ D.FacesBand x.1) m
  · exact absurd hmem (hbefore _ e)
  · exact e
  · exact absurd (hy ▸ y.2) (hfirst m e)

/-- Two routes in opposite directions from one edge make a strip. -/
theorem Reaches.eq_upperPartner {d : Fin D.numCrossings × Fin 4} {g g' : Slot D}
    (h : Reaches d g) (h' : Reaches (D.edge d) g') : g' = upperPartner D g := by
  obtain ⟨k, hk, hk'⟩ := h
  obtain ⟨k', hk₁, hk₁'⟩ := h'
  set W := fun a : Fin D.numCrossings × Fin 4 => D.edge (a.1, a.2 + 2) with hW
  set a := fun j => W^[j] (D.edge d) with ha
  rw [D.edge_edge] at hk₁ hk₁'
  -- the route from the undercrossing at `g` runs back along the edges passed on the way to it
  have hback : ∀ i ≤ k, W^[i] (D.edge (D.arcPartner true g.1)) = D.edge (a (k - i)) := by
    intro i hi
    induction i with
    | zero => simp [ha, hk]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), show k - i = (k - (i + 1)) + 1 by omega]
      show W (D.edge (W^[k - (i + 1) + 1] (D.edge d))) = _
      rw [Function.iterate_succ_apply']
      simp only [hW, ha, D.edge_edge]
      congr 1
      obtain ⟨c, s⟩ := (fun a => D.edge (a.1, a.2 + 2))^[k - (i + 1)] (D.edge d)
      exact Prod.ext rfl (by show s + 2 + 2 = s; revert s; decide)
  have hnext : ∀ i < k, D.FacesBand (W^[i] (D.edge (D.arcPartner true g.1))) := by
    intro i hi
    have h1 : D.FacesBand (a (k - (i + 1))) := hk' _ (by omega)
    rw [hback i hi.le, show k - i = (k - (i + 1)) + 1 by omega]
    show D.FacesBand (D.edge (W^[_ + 1] (D.edge d)))
    rw [Function.iterate_succ_apply']
    simp only [hW, ha, D.edge_edge] at h1 ⊢
    exact (facesBand_add_two _).2 h1
  have hd : W^[k] (D.edge (D.arcPartner true g.1)) = d := by
    rw [hback k le_rfl]; simp [ha, D.edge_edge]
  have hall : ∀ i < k + k', D.FacesBand (W^[i] (D.edge (D.arcPartner true g.1))) := by
    intro i hi
    by_cases hik : i < k
    · exact hnext i hik
    · rw [show i = (i - k) + k by omega, Function.iterate_add_apply, hd]
      exact hk₁' _ (by omega)
  have hend : W^[k + k'] (D.edge (D.arcPartner true g.1)) = D.arcPartner true g'.1 := by
    rw [add_comm, Function.iterate_add_apply, hd, hk₁]
  -- the same route, read at the slots facing their bands
  have hconj : ∀ i, (⇑(straight D))^[i + 1] (overBand D g).1 =
      D.arcPartner true (W^[i] (D.edge (D.arcPartner true g.1))) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨⟨c, s⟩, hs⟩ := g
      obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;>
        simp [straight_apply, overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [straight_apply, hW, D.arcPartner_arcPartner]
  symm
  rw [upperPartner, mul_apply]
  refine firstReturnPerm_eq (m := k + k') ?_ fun i hi => ?_
  · rw [hconj, hend, D.arcPartner_arcPartner]
  · rw [hconj, facesBand_bandPartner, not_not]
    exact hall i hi

/-- If one route from an edge meets an undercrossing, so does the other. -/
theorem Reaches.exists_edge {d : Fin D.numCrossings × Fin 4} {g : Slot D} (h : Reaches d g) :
    ∃ g', Reaches (D.edge d) g' := by
  obtain ⟨k, hk, hk'⟩ := h
  set W := fun a : Fin D.numCrossings × Fin 4 => D.edge (a.1, a.2 + 2) with hW
  have hinj : Function.Injective W := fun u v e => by
    have := D.edge.injective e
    simp only [Prod.mk.injEq, add_left_inj] at this
    exact Prod.ext this.1 this.2
  obtain ⟨n, hn, hcyc⟩ := Function.Injective.mem_periodicPts hinj (D.edge (D.edge d))
  -- going round, the route from the other end comes to the undercrossing behind
  by_contra hnone
  have hall : ∀ j, D.FacesBand (W^[j] (D.edge (D.edge d))) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_contra hj
      exact hnone ⟨⟨D.arcPartner true (W^[j] (D.edge (D.edge d))),
        (facesBand_bandPartner _).2 hj⟩, j, (D.arcPartner_arcPartner true _).symm, ih⟩
  rw [D.edge_edge] at hall hcyc
  have hrev : ∀ j, W^[j] (D.edge d) = D.edge (W^[n * (j + 1) - j] d) := by
    intro j
    induction j with
    | zero => rw [Function.iterate_zero, id, Nat.sub_zero, zero_add, mul_one, hcyc.eq]
    | succ j ih =>
      have hle : j + 1 ≤ n * (j + 1) := Nat.le_mul_of_pos_left _ hn
      have hsum : W^[n * (j + 1 + 1) - (j + 1) + 1] d = W^[n * (j + 1) - j] d := by
        rw [show n * (j + 1 + 1) - (j + 1) + 1 = (n * (j + 1) - j) + n by
          rw [Nat.mul_succ]; omega, Function.iterate_add_apply, hcyc.eq]
      rw [Function.iterate_succ_apply', ih, ← hsum, Function.iterate_succ_apply']
      simp only [hW, D.edge_edge]
      congr 1
      obtain ⟨c, s⟩ := (fun a => D.edge (a.1, a.2 + 2))^[n * (j + 1 + 1) - (j + 1)] d
      exact Prod.ext rfl (by show s + 2 + 2 = s; revert s; decide)
  refine (facesBand_bandPartner g.1).1 ?_ g.2
  rw [← hk, hrev k]
  have hle : k ≤ n * (k + 1) := by nlinarith
  rcases hz : n * (k + 1) - k with _ | j
  · nlinarith [Nat.sub_eq_zero_iff_le.1 hz]
  · rw [Function.iterate_succ_apply']
    have := hall j
    simp only [hW, D.edge_edge] at this ⊢
    exact (facesBand_add_two _).2 this

/-- Joined slots lead to joined strips, or to none. -/
theorem exists_reaches_of_strandJoined {d e : Fin D.numCrossings × Fin 4}
    (h : StrandJoined D d e) :
    (∀ g, Reaches d g → ∃ g', Reaches e g' ∧ EqvGen (StripStep D) g g') ∧
      ∀ g, Reaches e g → ∃ g', Reaches d g' ∧ EqvGen (StripStep D) g g' := by
  have hedge : ∀ (x) (g : Slot D), Reaches x g →
      ∃ g', Reaches (D.edge x) g' ∧ EqvGen (StripStep D) g g' := fun x g hg => by
    obtain ⟨g', hg'⟩ := hg.exists_edge
    exact ⟨g', hg', .rel _ _ (Or.inl (hg.eq_upperPartner hg'))⟩
  induction h with
  | rel x y hxy =>
    cases hxy with
    | edge => exact ⟨hedge x, fun g hg => by simpa [D.edge_edge] using hedge _ g hg⟩
    | straightOn _ hx =>
      -- over the crossing the two routes agree after one step
      have hiff : ∀ g, Reaches (D.edge x) g ↔ Reaches (x.1, x.2 + 2) g := by
        intro g
        constructor
        · rintro ⟨_ | k, hk, hk'⟩
          · rw [Function.iterate_zero, id, D.edge_edge] at hk
            exact absurd (hk ▸ hx) fun h => (facesBand_bandPartner g.1).1 h g.2
          · refine ⟨k, ?_, fun j hj => ?_⟩
            · rwa [Function.iterate_succ_apply, D.edge_edge] at hk
            · have := hk' (j + 1) (by omega)
              rwa [Function.iterate_succ_apply, D.edge_edge] at this
        · rintro ⟨k, hk, hk'⟩
          refine ⟨k + 1, ?_, fun j hj => ?_⟩
          · rwa [Function.iterate_succ_apply, D.edge_edge]
          · cases j with
            | zero => simpa [D.edge_edge] using hx
            | succ j => rw [Function.iterate_succ_apply, D.edge_edge]; exact hk' j (by omega)
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · obtain ⟨g', hg', e⟩ := hedge x g hg
        exact ⟨g', (hiff g').1 hg', e⟩
      · obtain ⟨g', hg', e⟩ := hedge _ g ((hiff g).2 hg)
        exact ⟨g', by rwa [D.edge_edge] at hg', e⟩
    | @bigon g h hb =>
      have hstart : ∀ (a : Slot D) (u : Slot D), Reaches (D.arcPartner true a.1) u →
          EqvGen (StripStep D) u a := fun a u hu =>
        .symm _ _ (.rel _ _ (Or.inl ((reaches_edge_arcPartner a).eq_upperPartner
          (by rwa [D.edge_edge]))))
      have hgo : ∀ a : Slot D, ∃ u, Reaches (D.arcPartner true a.1) u :=
        fun a => by simpa [D.edge_edge] using (reaches_edge_arcPartner a).exists_edge
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · obtain ⟨v, hv⟩ := hgo h
        exact ⟨v, hv, ((hstart g u hu).trans _ _ _ (.rel _ _ (Or.inr hb))).trans _ _ _
          ((hstart h v hv).symm _ _)⟩
      · obtain ⟨v, hv⟩ := hgo g
        exact ⟨v, hv, ((hstart h u hu).trans _ _ _ (.symm _ _ (.rel _ _ (Or.inr hb)))).trans _ _ _
          ((hstart g v hv).symm _ _)⟩
  | refl x => exact ⟨fun g hg => ⟨g, hg, .refl g⟩, fun g hg => ⟨g, hg, .refl g⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ i j =>
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨g', hg', e⟩ := i.1 g hg
      obtain ⟨g'', hg'', e'⟩ := j.1 g' hg'
      exact ⟨g'', hg'', e.trans _ _ _ e'⟩
    · obtain ⟨g', hg', e⟩ := j.2 g hg
      obtain ⟨g'', hg'', e'⟩ := i.2 g' hg'
      exact ⟨g'', hg'', e.trans _ _ _ e'⟩

/-- Joined slots lead to joined strips. -/
theorem eqvGen_stripStep_of_strandJoined {g h : Slot D}
    (e : StrandJoined D (D.arcPartner true g.1) (D.arcPartner true h.1)) :
    EqvGen (StripStep D) g h := by
  obtain ⟨u, hu⟩ : ∃ u, Reaches (D.arcPartner true g.1) u := by
    simpa [D.edge_edge] using (reaches_edge_arcPartner g).exists_edge
  obtain ⟨v, hv, huv⟩ := (exists_reaches_of_strandJoined e).1 u hu
  have hg : StripStep D g u :=
    Or.inl ((reaches_edge_arcPartner g).eq_upperPartner (by rwa [D.edge_edge]))
  have hh : StripStep D h v :=
    Or.inl ((reaches_edge_arcPartner h).eq_upperPartner (by rwa [D.edge_edge]))
  exact ((EqvGen.rel _ _ hg).trans _ _ _ huv).trans _ _ _ ((EqvGen.rel _ _ hh).symm _ _)

namespace UpperColouring

variable (col : UpperColouring D A B V)

/-- The circle label is constant along a side and its opposite. -/
theorem circle_eq_of_circleAt_eq {x y : Fin D.numCrossings × Fin 4}
    (h : D.circleAt x = D.circleAt y) : col.circle x = col.circle y := by
  have hs : ∀ {u v : Fin D.numCrossings × Fin 4}, D.side u = D.side v →
      col.circle u = col.circle v := fun h => apply_eq_of_side_eq h fun z _ => by
    rw [nextSlot_apply, col.circle_arc, col.circle_edge]
  rcases circleAt_eq_iff.1 h with h | h
  · exact hs h.symm
  · exact ((col.circle_edge x).symm.trans (hs h.symm))

/-- The face label is constant on a face. -/
theorem face_eq_of_sameCycle {x y : Fin D.numCrossings × Fin 4}
    (h : (facePerm D).SameCycle x y) : col.face x = col.face y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, col.face_apply, ← ih (sameCycle_pow_right.2 SameCycle.rfl)]

/-- Slots of one face and one side have one node label. -/
theorem value_eq_of_node {x y : Fin D.numCrossings × Fin 4}
    (hf : (facePerm D).SameCycle x y) (hs : D.side x = D.side y) : col.value x = col.value y := by
  by_cases hband : ∃ k, D.FacesBand (D.nextSlot^[k] x)
  · have key : ∀ a, D.side a = D.side x → ∃ z, D.FacesBand z ∧ col.value z = col.value a ∧
        col.face z = col.face a ∧ col.circle z = col.circle a := by
      intro a ha
      obtain ⟨k, hk⟩ : ∃ k, D.FacesBand (D.nextSlot^[k] a) := by
        obtain ⟨j, hj⟩ := hband
        obtain ⟨i, rfl⟩ := exists_iterate_eq ha
        exact ⟨j + i, by rwa [Function.iterate_add_apply]⟩
      obtain ⟨b, hb⟩ : ∃ b, D.FacesBand b ∧ ∃ m, D.nextSlot^[m] b = a := by
        obtain ⟨m, hm⟩ := exists_iterate_eq (x := D.nextSlot^[k] a) (y := a) (side_iterate k a)
        exact ⟨_, hk, m, hm⟩
      obtain ⟨hb, m, rfl⟩ := hb
      clear hk k ha
      induction m with
      | zero => exact ⟨b, hb, rfl, rfl, rfl⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        by_cases hnext : D.FacesBand (D.nextSlot (D.nextSlot^[m] b))
        · exact ⟨_, hnext, rfl, rfl, rfl⟩
        · obtain ⟨z, hz, h1, h2, h3⟩ := ih
          refine ⟨z, hz, h1.trans (col.value_of_not_facesBand _ hnext).symm, ?_, ?_⟩
          · rw [h2, ← (facesBand_facePerm _).2.1 hnext, col.face_apply]
          · rw [h3, nextSlot_apply, col.circle_arc, col.circle_edge]
    obtain ⟨a, ha, ha', haf, hac⟩ := key x rfl
    obtain ⟨b, hb, hb', hbf, hbc⟩ := key y hs.symm
    rw [← ha', ← hb']
    refine col.value_eq a b ha hb ?_ ?_
    · rw [haf, hbf, col.face_eq_of_sameCycle hf]
    · rw [hac, hbc, col.circle_eq_of_circleAt_eq (circleAt_eq_of_side_eq hs)]
  · obtain ⟨k, rfl⟩ := exists_iterate_eq hs
    clear hf hs
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', col.value_of_not_facesBand _ fun h => hband ⟨k + 1, ?_⟩,
        ← ih]
      rwa [Function.iterate_succ_apply']

/-- Edges on one upper face have one node label. -/
theorem value_eq_of_upperFace {g h : Slot D} (e : upperFace D g = upperFace D h) :
    col.value g.1 = col.value h.1 := by
  let N := Quotient (SameCycle.setoid (facePerm D)) × D.Side
  have hstep : ∀ u v : N, (upperGraph D).Adj u v → ∀ x y : Fin D.numCrossings × Fin 4,
      (Quotient.mk _ x, D.side x) = u → (Quotient.mk _ y, D.side y) = v →
      col.value x = col.value y := by
    intro u v huv x y hx hy
    rw [upperGraph, SimpleGraph.fromRel_adj] at huv
    have hnode : ∀ {a b : Fin D.numCrossings × Fin 4},
        ((Quotient.mk _ a, D.side a) : N) = (Quotient.mk _ b, D.side b) →
        col.value a = col.value b := fun h =>
      col.value_eq_of_node (Quotient.exact (congrArg Prod.fst h)) (congrArg Prod.snd h)
    rcases huv.2 with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · exact (hnode hx).trans ((col.value_band a.1 a.2).symm.trans (hnode hy).symm)
    · exact (hnode hx).trans ((col.value_band a.1 a.2).trans (hnode hy).symm)
  have hwalk : ∀ u v : N, (upperGraph D).Walk u v → ∀ x y : Fin D.numCrossings × Fin 4,
      (Quotient.mk _ x, D.side x) = u → (Quotient.mk _ y, D.side y) = v →
      col.value x = col.value y := by
    intro u v p
    induction p with
    | nil =>
      intro x y hx hy
      have h := hx.trans hy.symm
      exact col.value_eq_of_node (Quotient.exact (congrArg Prod.fst h)) (congrArg Prod.snd h)
    | @cons u w v huw p ih =>
      intro x y hx hy
      obtain ⟨z, hz⟩ : ∃ z : Fin D.numCrossings × Fin 4, (Quotient.mk _ z, D.side z) = w := by
        rw [upperGraph, SimpleGraph.fromRel_adj] at huw
        rcases huw.2 with ⟨a, -, rfl⟩ | ⟨a, rfl, -⟩
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      exact (hstep u w huw x z hx hz).trans (ih z y hz hy)
  exact hwalk _ _ (SimpleGraph.ConnectedComponent.exact e).some _ _ rfl rfl

/-- The labels beside the strip at the gap after an edge. -/
theorem value_faceWalk (g : Slot D) :
    col.value (faceWalk D g).1 = col.value (D.edge (D.arcPartner true g.1)) := by
  obtain ⟨k, hk, hk'⟩ := nextOnSide_spec (faceWalk D g)
  have hnext : nextOnSide D (faceWalk D g) = overBand D g := by
    rw [faceWalk, mul_apply, ← mul_apply (nextOnSide D), mul_inv_cancel, one_apply]
  have hrun : ∀ j ≤ k,
      col.value ((⇑D.nextSlot)^[j] (faceWalk D g).1) = col.value (faceWalk D g).1 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', col.value_of_not_facesBand, ih (by omega)]
      rw [← Function.iterate_succ_apply' (f := D.nextSlot)]
      exact hk' j (by omega)
  rw [hnext, Function.iterate_succ_apply', nextSlot_apply] at hk
  have : (⇑D.nextSlot)^[k] (faceWalk D g).1 = D.edge (D.arcPartner true g.1) := by
    apply D.edge.injective
    apply (Function.Involutive.injective (D.arcPartner_arcPartner false))
    rw [← hk, D.edge_edge]
    obtain ⟨⟨c, s⟩, hs⟩ := g
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;>
      simp [overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply]
  rw [← this, hrun k le_rfl]

/-- **The criterion.** If slots with one pair of node labels at the two ends of their edges are on
joined strips, strips on one pair of upper faces are joined. -/
theorem hasJoinedStrips
    (hjoin : ∀ g h : Slot D,
      s(col.value (D.arcPartner true g.1), col.value (D.edge (D.arcPartner true g.1))) =
        s(col.value (D.arcPartner true h.1), col.value (D.edge (D.arcPartner true h.1))) →
      StrandJoined D (D.arcPartner true g.1) (D.arcPartner true h.1)) :
    HasJoinedStrips D := by
  intro g h e
  refine eqvGen_stripStep_of_strandJoined (hjoin g h ?_)
  simp only [facePair, Sym2.eq_iff] at e
  rw [col.value_band g.1 g.2, col.value_band h.1 h.2, ← col.value_faceWalk, ← col.value_faceWalk,
    Sym2.eq_iff]
  exact e.imp (fun e => ⟨col.value_eq_of_upperFace e.1, col.value_eq_of_upperFace e.2⟩)
    fun e => ⟨col.value_eq_of_upperFace e.1, col.value_eq_of_upperFace e.2⟩

end UpperColouring

end SkeinStructure.Guts.StateMap

end

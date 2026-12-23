import Canon.JonesUnknot.Proofs.Halves.MovedStrand
import Canon.JonesUnknot.Proofs.Halves.Pass

/-!
# A strand that crosses half of the arcs on the rim of a disc

A strand of a knot diagram with the least number of crossings that crosses one half of the arcs on
the rim of a disc, always above them or always below, may cross the other half instead.  The new
diagram is read off its Gauss diagram: the disc and the rest of the diagram are placed in it as
before, and the new crossings follow each other along the other side of the disc.

## Main result

* `RefinedNotions.JonesUnknot.Disc.IsGrown.passed_equiv`
-/

open Canon Diagram RefinedNotions.PassMove

namespace RefinedNotions.JonesUnknot

variable {D : LinkDiagram} {hD : D.IsPlanar} {X B : Disc} {p m : ℕ}

section Reading

variable {rest : List (Fin D.numCrossings × Bool)} {run : List (Fin D.numCrossings)}
  {F : List (Fin D.numCrossings × Fin 4)} {G : GaussDiagram} [NeZero G.numArrows]
  {e : Fin G.numArrows → Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4}
  (h : IsRun D run rest) (hF : ∀ x ∈ F, x.1 ∉ run)
  (hG : IsOfWord G (sweptWord D run rest F) (sweptSign D) e)
  {hp : G.toLinkDiagram.IsPlanar}
include h hF hG

/-- Crossings off the run and new crossings are told apart by their names. -/
theorem invFun_name_eq_iff {i j : Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4}
    (hi : (∃ x ∈ F, i = .inr x) ∨ ∃ c ∉ run, i = .inl c)
    (hj : (∃ x ∈ F, j = .inr x) ∨ ∃ c ∉ run, j = .inl c) :
    Function.invFun e i = Function.invFun e j ↔ i = j := by
  have key : ∀ {i}, ((∃ x ∈ F, i = .inr x) ∨ ∃ c ∉ run, i = .inl c) →
      e (Function.invFun e i) = i := fun {i} hi => Function.invFun_eq ((hG.mem_iff (i, true)).1
    ((h.mem_sweptWord_iff fun x hx => h.visitOfSlot_mem (hF x hx)).2 hi))
  exact ⟨fun he => by rw [← key hi, he, key hj], fun he => he ▸ rfl⟩

/-- A disc off the run is placed in the new diagram as in the old one. -/
theorem isPlaced_oldAt {A : Disc} {χ : ℕ → Fin D.numCrossings × Fin 4}
    (hA : A.IsPlaced (PD.ofUnoriented D.toUnorientedDiagram hD) χ)
    (hrun : ∀ d < 4 * A.size, (χ d).1 ∉ run)
    (hedge : ∀ d < 4 * A.size, ∀ d' < 4 * A.size, D.edge (χ d) = χ d' → χ d ∉ F) :
    A.IsPlaced (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp)
      fun d => slotAt (n := G.numArrows) e (oldAt (χ d)) where
  toIsWellFormed := hA.toIsWellFormed
  injective c hc c' hc' he := hA.injective c hc c' hc' (Sum.inl_injective
    ((invFun_name_eq_iff h hF hG (.inr ⟨_, hrun _ (by omega), rfl⟩)
      (.inr ⟨_, hrun _ (by lia), rfl⟩)).1 he))
  turn c hc i hi := by
    have e1 : χ (4 * c + i) = ((χ (4 * c)).1, (χ (4 * c)).2 + (show Fin 4 from (i : ZMod 4))) :=
      hA.turn c hc i hi
    exact congrArg (fun x => slotAt (n := G.numArrows) e (oldAt x)) e1
  isOver c b hb := hA.isOver c b hb
  edge d hd := by
    have := hA.edge_lt d hd
    have he : D.edge (χ d.1) = χ d.2 := hA.edge d hd
    exact edgeFun_oldAt h hF hG (hrun _ this.1) (hrun _ this.2) (.inl he)
      (hedge _ this.1 _ this.2 he) (hedge _ this.2 _ this.1 (by rw [← he, D.edge_edge]))

omit h hF hG in
/-- The crossings of the strand belong to none of the two discs. -/
theorem notMem_run {φ ψ : ℕ → Fin D.numCrossings × Fin 4}
    (hh : (X.passed true (p + 1)).AreHalves B (PD.ofUnoriented D.toUnorientedDiagram hD) φ ψ)
    (hX : X.IsPlaced (PD.ofUnoriented D.toUnorientedDiagram hD) φ)
    (hc : ∀ i ≤ p, X.IsCrossedAt true (PD.ofUnoriented D.toUnorientedDiagram hD) φ i)
    (hrun : ∀ c, c ∈ run ↔ ∃ i ≤ p, (φ (4 * (X.size + i))).1 = c) :
    (∀ d < 4 * X.size, (φ d).1 ∉ run) ∧ ∀ d < 4 * B.size, (ψ d).1 ∉ run := by
  have hsize := X.size_passed true (p + 1)
  refine ⟨fun d hd hm => ?_, fun d hd hm => ?_⟩ <;> obtain ⟨i, hi, e⟩ := (hrun _).1 hm
  · exact (hc i hi).ne (d / 4) (by lia) ((hX.fst_eq hd).symm.trans e.symm)
  · exact hh.fst_ne (by omega) hd e

omit hF in
/-- **The diagram of a moved strand.**  The strand crosses one half of the arcs on the rim of the
disc `X`, and the new run passes over the other half.  There it lies next to the slot `y j` of an
arc, which is a slot of `X` for all of them or for none of them. -/
theorem exists_areHalves_of_sweptWord {φ ψ : ℕ → Fin D.numCrossings × Fin 4}
    (hh : (X.passed true (p + 1)).AreHalves B (PD.ofUnoriented D.toUnorientedDiagram hD) φ ψ)
    (hX : X.IsPlaced (PD.ofUnoriented D.toUnorientedDiagram hD) φ)
    {r : ℕ → ℕ} (hr : X.rim = (List.range (2 * (p + 1))).map r)
    (hc : ∀ i ≤ p, X.IsCrossedAt true (PD.ofUnoriented D.toUnorientedDiagram hD) φ i)
    (hrun : ∀ c, c ∈ run ↔ ∃ i ≤ p, (φ (4 * (X.size + i))).1 = c)
    (hlow : ∀ i ≤ p, D.visitOfSlot (φ (4 * (X.size + i))) = ((φ (4 * (X.size + i))).1, false))
    (hn : G.numArrows = D.numCrossings) {y : ℕ → Fin D.numCrossings × Fin 4} {t : Fin 4}
    (ht : t = 0 ∨ t = 2) (hy : ∀ j ≤ p, ∀ i < j, y i ≠ y j)
    (hFy : ∀ x, x ∈ F ↔ ∃ j ≤ p, y j = x)
    (hyr : ∀ j ≤ p, y j = φ (r (p + 1 + j)) ∨ y j = D.edge (φ (r (p + 1 + j))))
    (h0 : ∀ j ≤ p, G.edgeFun (slotAt e (oldAt (φ (r (p + 1 + j))))) =
      slotAt e ((newAt (y j)).1, (newAt (y j)).2 + t))
    (h2 : ∀ j ≤ p, G.edgeFun (slotAt e ((newAt (y j)).1, (newAt (y j)).2 + t + 2)) =
      slotAt e (oldAt (D.edge (φ (r (p + 1 + j))))))
    (h3 : ∀ j < p, G.edgeFun (slotAt e ((newAt (y j)).1, (newAt (y j)).2 + t + 3)) =
      slotAt e ((newAt (y (j + 1))).1, (newAt (y (j + 1))).2 + t + 1))
    (hfirst : G.edgeFun (slotAt e ((newAt (y 0)).1, (newAt (y 0)).2 + t + 1)) =
      slotAt e (oldAt (D.edge (φ (4 * (X.size + p) + 3)))))
    (hlast : G.edgeFun (slotAt e ((newAt (y p)).1, (newAt (y p)).2 + t + 3)) =
      slotAt e (oldAt (D.edge (φ (4 * X.size + 1))))) :
    ∃ φ' ψ', (((X.rotate (p + 1)).passed true (p + 1)).rotate (p + 2)).AreHalves B
      (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp) φ' ψ' := by
  obtain ⟨hXrun, hBrun⟩ := notMem_run hh hX hc hrun
  obtain ⟨m1, m2, -, -⟩ := Disc.mem_rim_passed (b := true) hr
  have hsize := X.size_passed true (p + 1)
  have hlt : ∀ i < 2 * (p + 1), r i < 4 * X.size := fun i hi => hX.rim_lt _ (by
    rw [hr]
    exact List.mem_map_of_mem (List.mem_range.2 hi))
  have hXB : ∀ d < 4 * X.size, ∀ d' < 4 * B.size, (φ d).1 ≠ (ψ d').1 := fun d hd d' hd' =>
    hh.fst_ne (by omega) hd'
  -- the arcs under the new run lead from one disc to the other one
  have hFe : ∀ x ∈ F, ∃ a < 4 * X.size, ∃ b < 4 * B.size,
      x = φ a ∧ D.edge x = ψ b ∨ x = ψ b ∧ D.edge x = φ a := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := (hFy x).1 hx
    obtain ⟨b, hb, e⟩ := hh.exists_edge (m1 j hj)
    refine ⟨_, hlt (p + 1 + j) (by omega), b, hb, (hyr j hj).imp (fun h => ⟨h, h ▸ e⟩) fun h =>
      ⟨h.trans e, by rw [h, D.edge_edge]⟩⟩
  have hF : ∀ x ∈ F, x.1 ∉ run ∧ (D.edge x).1 ∉ run := fun x hx => by
    obtain ⟨a, ha, b, hb, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := hFe x hx <;> rw [h]
    exacts [⟨hXrun a ha, hBrun b hb⟩, ⟨hBrun b hb, hXrun a ha⟩]
  have hover : ∀ j, (decide ((newAt (y j)).2 + t + 1 = 1 ∨ (newAt (y j)).2 + t + 1 = 3) == true) =
      true := fun j => by
    have key : ∀ o : Bool, ∀ t : Fin 4, t = 0 ∨ t = 2 →
      (decide ((if o then (0 : Fin 4) else 2) + t + 1 = 1 ∨
        (if o then (0 : Fin 4) else 2) + t + 1 = 3) == true) = true := by decide
    exact key (D.isOutgoing (y j)) t ht
  have hname := fun {i j} => invFun_name_eq_iff (i := i) (j := j) h (fun x hx => (hF x hx).1) hG
  let θ : Fin D.numCrossings × Fin 4 → Fin G.numArrows × Fin 4 := fun x => slotAt e (oldAt x)
  let u : ℕ → Fin G.numArrows × Fin 4 := fun j =>
    slotAt e ((newAt (y j)).1, (newAt (y j)).2 + t)
  refine ⟨_, _, hh.moveStrand (P' := PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hp) hr hn
    (θ := θ) (u := u)
    (isPlaced_oldAt h (fun x hx => (hF x hx).1) hG hX hXrun fun d hd d' hd' he hm => ?_)
    (isPlaced_oldAt h (fun x hx => (hF x hx).1) hG hh.right hBrun fun d hd d' hd' he hm => ?_)
    (fun c hc c' hc' e => ?_) (fun j hj c hc e => ?_) (fun j hj c hc e => ?_)
    (fun j hj i hi e => ?_) (fun j hj => hover j) (fun i hi => ?_) h0 h2 h3 hfirst hlast⟩
  · obtain ⟨a, ha, b, hb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hFe _ hm
    · exact hXB d' hd' b hb (congrArg Prod.fst (he.symm.trans h2))
    · exact hXB d hd b hb (congrArg Prod.fst h1)
  · obtain ⟨a, ha, b, hb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hFe _ hm
    · exact hXB a ha d hd (congrArg Prod.fst h1.symm)
    · exact hXB a ha d' hd' (congrArg Prod.fst (h2.symm.trans he))
  · exact hXB (4 * c) (by lia) (4 * c') (by lia) (Sum.inl_injective
      ((hname (.inr ⟨_, hXrun _ (by omega), rfl⟩) (.inr ⟨_, hBrun _ (by omega), rfl⟩)).1 e))
  · exact Sum.inl_ne_inr ((hname (.inr ⟨_, hXrun _ (by lia), rfl⟩)
      (.inl ⟨_, (hFy _).2 ⟨j, hj, rfl⟩, rfl⟩)).1 e)
  · exact Sum.inr_ne_inl ((hname (.inl ⟨_, (hFy _).2 ⟨j, hj, rfl⟩, rfl⟩)
      (.inr ⟨_, hBrun _ (by omega), rfl⟩)).1 e)
  · exact hy j hj i hi (Sum.inr_injective ((hname (.inl ⟨_, (hFy _).2 ⟨i, by lia, rfl⟩, rfl⟩)
      (.inl ⟨_, (hFy _).2 ⟨j, hj, rfl⟩, rfl⟩)).1 e))
  · obtain ⟨b, hb, hb'⟩ : ∃ b < 4 * B.size, D.edge (φ (4 * (X.size + i) + 2)) = ψ b :=
      hh.exists_edge (m2 i hi)
    have h1 : D.edge (φ (r i)) = φ (4 * (X.size + i)) := (hc i hi).edge _ (by
      rw [hr, List.getElem?_map, List.getElem?_range (by lia)]
      rfl)
    have h3 : (φ (4 * (X.size + i))).1 ∈ run := (hrun _).2 ⟨i, hi, rfl⟩
    refine edgeFun_oldAt (z := D.edge (φ (4 * (X.size + i) + 2))) h (fun x hx => (hF x hx).1) hG
      (hXrun _ (hlt i (by omega))) (hb' ▸ hBrun b hb) (.inr ⟨_, h3, by rw [h1, hlow i hi], ?_⟩)
      (fun hm => ?_) fun hm => ?_
    · rw [h1, D.edge_edge]
      exact ((hc i hi).turn 2 (by norm_num)).symm
    · exact (hF _ hm).2 (h1 ▸ h3)
    · have := (hF _ hm).2
      rw [D.edge_edge] at this
      exact this (congrArg Prod.fst ((hc i hi).turn 2 (by norm_num)) ▸ h3)

end Reading

/-- A strand that crosses half of the arcs on the rim of a disc may cross the other half. -/
theorem Draws.pass {K} (hX : X.IsGrown m) (hl : X.rim.length = 2 * (p + 1))
    (hK : Draws K (X.passed true (p + 1)) B) :
    Draws K (((X.rotate (p + 1)).passed true (p + 1)).rotate (p + 2)) B := by
  have hp : p < X.rim.length := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, X.rim = (List.range (2 * (p + 1))).map r :=
    ⟨fun i => X.rim.getD i 0, List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp [h1]⟩
  obtain ⟨K', hK', D, hD, φ, ψ, ho, hKD, hh, hmin⟩ := hK.exists_linkDiagram (4 * X.size + 3)
  obtain ⟨hφ, hc⟩ := (Disc.isPlaced_passed_iff hX.isWellFormed hp).1 hh.left
  obtain ⟨rest, h⟩ := exists_isRun_of_isCrossedAt hc ho (numCircles_gaussDiagram_eq_one hKD)
  obtain ⟨hn, hs⟩ := isSwept_of_isCrossedAt hc ho hX hp hφ h
  have hF0 : ((X.rim.drop (p + 1)).map φ).reverse =
      ((List.range (p + 1)).map fun j => φ (r (p + 1 + j))).reverse := by
    rw [hr, two_mul, List.range_add, List.map_append, List.drop_left' (by simp), List.map_map,
      List.map_map]
    rfl
  rw [hF0] at hn hs
  set run := (List.range (p + 1)).map fun i => (φ (4 * (X.size + i))).1 with hrun0
  set F := ((List.range (p + 1)).map fun j => φ (r (p + 1 + j))).reverse with hF0
  obtain ⟨G, e, hG, hcard⟩ := exists_isOfWord_swept h hn hs.1
  suffices hKA : Draws K' (((X.rotate (p + 1)).passed true (p + 1)).rotate (p + 2)) B by
    rcases hK' with rfl | rfl
    · exact hKA
    · exact K.reverse_reverse ▸ hKA.reverse
  have hcard' : G.numArrows = D.numCrossings := by simpa [run, F] using hcard
  have hG0 : NeZero G.numArrows := ⟨hcard' ▸ (Fin.pos (φ 0).1).ne'⟩
  refine draws_of_isVirtuallyEquivalent hKD hmin (hs.2 G e hG) hcard'.le fun hpl => ?_
  have hrun : ∀ c, c ∈ run ↔ ∃ i ≤ p, (φ (4 * (X.size + i))).1 = c := fun c => by simp [run]
  have hFy : ∀ x, x ∈ F ↔ ∃ j ≤ p, φ (r (p + 1 + j)) = x := fun x => by simp [F]
  obtain ⟨hXrun, hBrun⟩ := notMem_run hh hφ hc hrun
  obtain ⟨m1, -, m3, m4⟩ := Disc.mem_rim_passed (b := true) hr
  have hlt : ∀ i < 2 * (p + 1), r i < 4 * X.size := fun i hi => hφ.rim_lt _ (by
    rw [hr]
    exact List.mem_map_of_mem (List.mem_range.2 hi))
  have hF : ∀ x ∈ F, x.1 ∉ run := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := (hFy x).1 hx
    exact hXrun _ (hlt _ (by omega))
  have hE : ∀ d ∈ (X.passed true (p + 1)).rim, (D.edge (φ d)).1 ∉ run ∧ D.edge (φ d) ∉ F :=
    fun d hd => by
      obtain ⟨b, hb, e⟩ : ∃ b < 4 * B.size, D.edge (φ d) = ψ b := hh.exists_edge hd
      refine e ▸ ⟨hBrun b hb, fun hm => ?_⟩
      obtain ⟨j, hj, e⟩ := (hFy _).1 hm
      exact hh.fst_ne ((hlt _ (by omega)).trans_le (by rw [X.size_passed]; lia)) hb
        (congrArg Prod.fst e)
  have hmem : ∀ j ≤ p, φ (r (p + 1 + j)) ∈ F := fun j hj => (hFy _).2 ⟨j, hj, rfl⟩
  refine exists_areHalves_of_sweptWord h hG hh hφ hr hc hrun
    (fun i hi => (slots_of_isCrossedAt hc ho hi).2.2.2) hcard' (t := 0) (.inl rfl)
    (y := fun j => φ (r (p + 1 + j))) (fun j hj i hi e => ?_) hFy (fun j hj => .inl rfl)
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_ ?_
  · exact hi.ne (List.inj_on_of_nodup_map (List.nodup_reverse.1 hn) (List.mem_range.2 (by lia))
      (List.mem_range.2 (by lia)) e)
  · rw [add_zero]
    exact edgeFun_oldAt_of_mem h hF hG (hmem j hj)
  · rw [add_zero]
    exact edgeFun_newAt_two h hF hG (hmem j hj) (hE _ (m1 j hj)).1 (.inl rfl) (hE _ (m1 j hj)).2
  · have h1 : [φ (r (p + 1 + (j + 1))), φ (r (p + 1 + j))] <:+: F := by
      have h1 : [j, j + 1] <:+: List.range (p + 1) :=
        List.infix_iff_getElem?.2 ⟨j, by simp; lia, fun i hi => by
          rw [List.getElem?_range (by simp at hi; lia)]
          have : i = 0 ∨ i = 1 := by simp at hi; lia
          rcases this with rfl | rfl <;> simp [add_comm]⟩
      exact (h1.map fun j => φ (r (p + 1 + j))).reverse
    rw [add_zero, add_zero, ← edgeFun_newAt_one hF hG h1, G.edgeFun_edgeFun]
  · have h3 := (slots_of_isCrossedAt hc ho le_rfl).1
    rw [h3]
    have := edgeFun_newAt_last h hF hG (x := φ (r (p + 1))) (by simp [F, List.range_succ_eq_map])
      (by simp [run, List.range_succ]) (h3 ▸ (hE _ m3).1) (h3 ▸ (hE _ m3).2)
    simpa only [add_zero] using this
  · have h3 : φ (4 * X.size + 1) = _ := (slots_of_isCrossedAt hc ho (Nat.zero_le p)).2.1
    rw [add_zero, h3]
    exact edgeFun_newAt_three h hF hG (by simp [F, List.range_succ])
      (by simp [run, List.range_succ_eq_map]) (h3 ▸ (hE _ m4).1) (h3 ▸ (hE _ m4).2)

/-- **A strand that crosses half of the arcs on the rim of a disc** may cross the other half
instead. -/
theorem Disc.IsGrown.passed_equiv (hX : X.IsGrown m) (h0 : 0 < p) (hl : X.rim.length = 2 * p)
    (b : Bool) : X.passed b p ≈ ((X.rotate p).passed b p).rotate (p + 1) := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
  have hlen : ∀ {X : Disc}, X.rim.length = 2 * (p + 1) → ∀ b,
      (X.passed b (p + 1)).rim.length = 2 * (p + 2) := fun {X} hl b => by
    rw [Disc.rim_passed (by omega)]
    simp
    omega
  have key : ∀ {X : Disc}, X.IsGrown m → X.rim.length = 2 * (p + 1) →
      X.passed true (p + 1) ≈ ((X.rotate (p + 1)).passed true (p + 1)).rotate (p + 2) :=
    fun {X} hX hl => by
      have hl' : (X.rotate (p + 1)).rim.length = 2 * (p + 1) := by rw [Disc.length_rim_rotate, hl]
      refine ⟨by rw [Disc.length_rim_rotate, hlen hl, hlen hl'], fun K B =>
        ⟨fun h => h.pass hX hl, fun h => ?_⟩⟩
      have h1 := (draws_rotate.1 h).pass (hX.rotate _) hl'
      rw [Disc.rotate_rotate, X.rotate_eq_self (by rw [hl]; exact dvd_of_eq (by lia)),
        draws_rotate, Disc.rotate_rotate] at h1
      have h2 := h1.length_rim
      rw [Disc.length_rim_rotate, hlen hl] at h2
      rwa [B.rotate_eq_self (by rw [h2]; exact dvd_of_eq (by omega))] at h1
  cases b
  · have := Disc.mirror_equiv (key hX.mirror hl)
    rwa [Disc.mirror_passed, Disc.mirror_rotate, Disc.mirror_passed, Disc.mirror_rotate,
      X.mirror_mirror] at this
  · exact key hX hl

end RefinedNotions.JonesUnknot

/-
Every string diagram is read as a sequence of steps.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Sweep

/-!
# Reading a string diagram

From the right to the left the lines on the vertical segments of a string diagram change at its
vertices only, and there by a step. So the diagram is read as a sequence of steps.

* `StringDiagram.IsSweep.exists_isReading`: there is a reading.
* `StringDiagram.IsReading.unique`: there is only one.
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval ContDiff

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- The labels of lines near given strata. -/
theorem Near.map_snd {ε : ℝ} {w : StratumLabel G → List (D.D2 × ℤˣ)}
    {l m : List (ℝ × StratumLabel G)} (h : Near ε w l m) :
    m.map Prod.snd = ((l.map Prod.snd).flatMap w).map .line := by
  induction h with
  | nil => rfl
  | cons hB _ _ ih =>
    rw [List.map_append, hB, ih, List.map_cons, List.flatMap_cons, List.map_append]

theorem flatMap_line {w : StratumLabel G → List (D.D2 × ℤˣ)} (hw : ∀ z, w (.line z) = [z])
    (v : List (D.D2 × ℤˣ)) : (v.map .line).flatMap w = v := by
  rw [List.flatMap_map]
  simp [hw]

/-- Strata of dimension one are lines. -/
theorem exists_lines : ∀ {l : List (StratumLabel G)}, (∀ k ∈ l, k.dim = 1) →
    ∃ v : List (D.D2 × ℤˣ), l = v.map .line
  | [], _ => ⟨[], rfl⟩
  | k :: l, h => by
    obtain ⟨v, rfl⟩ := exists_lines fun q hq => h q (List.mem_cons_of_mem k hq)
    have hk := h k List.mem_cons_self
    rcases k with _ | z | _
    · exact absurd hk (by simp [StratumLabel.dim])
    · exact ⟨z :: v, rfl⟩
    · exact absurd hk (by simp [StratumLabel.dim])

/-- The lines on a part of a segment are counted by their list. -/
theorem IsSegment.ncard_eq {l M : List (ℝ × StratumLabel G)} (h : IsSegment a b l)
    (hM : M.Pairwise fun p q => p.1 < q.1) {C : ℝ → Prop}
    (hC : ∀ q, q ∈ M ↔ q ∈ l ∧ C q.1 ∧ q.2.dim = 1) :
    {x : I | C x ∧ (paint a l x).dim = 1}.ncard = M.length := by
  have hn : (M.map Prod.fst).Nodup := (List.pairwise_map.2 hM).imp ne_of_lt
  have e : Subtype.val '' {x : I | C x ∧ (paint a l x).dim = 1} =
      ((M.map Prod.fst).toFinset : Set ℝ) := by
    ext x
    simp only [mem_image, List.coe_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
      exact ⟨_, (hC _).2 ⟨mem_of_dim_paint (by rw [hd]; exact one_lt_two), hy, hd⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, hqC, hd⟩ := (hC q).1 hq
      exact ⟨⟨q.1, Ioo_subset_Icc_self (h.mem q hq).1⟩, ⟨hqC, by rw [(h.mem_iff.1 hq).1, hd]⟩, rfl⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, e, ncard_coe_finset,
    List.toFinset_card_of_nodup hn, List.length_map]

namespace IsSweep

variable {f g : SurfaceWord D a b} {P : ℝ → List (ℝ × StratumLabel G)} (H : IsSweep f g P)
include H

/-- The labels on both sides of a segment. -/
theorem eventually_labels (y : ℝ) :
    (∀ᶠ z in 𝓝[>] y, (P z).map Prod.snd =
      (((P y).map Prod.snd).flatMap StratumLabel.source).map .line) ∧
    ∀ᶠ z in 𝓝[<] y, (P z).map Prod.snd =
      (((P y).map Prod.snd).flatMap StratumLabel.target).map .line :=
  ⟨(H.near_right y one_pos).mono fun _ h => h.map_snd,
    (H.near_left y one_pos).mono fun _ h => h.map_snd⟩

/-- Where there are no vertices the labels do not change. -/
theorem labels_eq {s : Set ℝ} (hs : _root_.IsPreconnected s)
    (h : ∀ y ∈ s, ∀ k ∈ (P y).map Prod.snd, k.dim = 1) {y z : ℝ} (hy : y ∈ s) (hz : z ∈ s) :
    (P y).map Prod.snd = (P z).map Prod.snd := by
  refine hs.induction₂ (fun y z => (P y).map Prod.snd = (P z).map Prod.snd) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hy hz
  refine nhdsWithin_le_nhds ?_
  obtain ⟨v, hv⟩ := exists_lines (h x hx)
  obtain ⟨h1, h2⟩ := H.eventually_labels x
  rw [hv, flatMap_line fun _ => rfl] at h1 h2
  rw [← nhdsLT_sup_nhdsGE, ← Ioi_insert, nhdsWithin_insert]
  simp only [mem_sup]
  exact ⟨h2.mono fun z hz => hv.trans hz.symm, rfl, h1.mono fun z hz => hv.trans hz.symm⟩

/-- The lines below and above a vertex are counted by the list of its segment. -/
theorem counts_of_vertex {q : Fin 2 → I} {k : StratumLabel G} (hk : k.dim = 0)
    {A R : List (ℝ × StratumLabel G)} (e : P (q 1) = A ++ (↑(q 0), k) :: R) :
    sweepDiagram a P q = k ∧ (∀ p ∈ A, p.2.dim = 1) ∧ (∀ p ∈ R, p.2.dim = 1) ∧
      {x | x < q 0 ∧ (sweepDiagram a P ![x, q 1]).dim = 1}.ncard = A.length ∧
      {x | q 0 < x ∧ (sweepDiagram a P ![x, q 1]).dim = 1}.ncard = R.length := by
  have hS := H.slice (q 1)
  have hm : (↑(q 0), k) ∈ P (q 1) := e ▸ List.mem_append_right _ List.mem_cons_self
  have hs := hS.sorted
  rw [e, List.pairwise_append, List.pairwise_cons] at hs
  have hd : ∀ p ∈ P (q 1), p.1 ≠ q 0 → p.2.dim = 1 := fun p hp hpq => by
    have h2 := (hS.mem p hp).2
    have h0 : p.2.dim ≠ 0 := fun h => hpq (congrArg Prod.fst (H.vertex_unique _ p hp _ hm h hk))
    omega
  have hA : ∀ p ∈ A, p.1 < q 0 := fun p hp => hs.2.2 p hp _ List.mem_cons_self
  have hR : ∀ p ∈ R, ↑(q 0) < p.1 := hs.2.1.1
  have hA' : ∀ p ∈ A, p ∈ P (q 1) := fun p hp => e ▸ List.mem_append_left _ hp
  have hR' : ∀ p ∈ R, p ∈ P (q 1) := fun p hp =>
    e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp)
  refine ⟨(hS.mem_iff.1 hm).1, fun p hp => hd p (hA' p hp) (hA p hp).ne,
    fun p hp => hd p (hR' p hp) (hR p hp).ne',
    hS.ncard_eq hs.1 (C := (· < ↑(q 0))) fun p => ⟨fun hp => ⟨hA' p hp, hA p hp,
      hd p (hA' p hp) (hA p hp).ne⟩, fun ⟨hp, hpq, _⟩ => ?_⟩,
    hS.ncard_eq hs.2.1.2 (C := (↑(q 0) < ·)) fun p => ⟨fun hp => ⟨hR' p hp, hR p hp,
      hd p (hR' p hp) (hR p hp).ne'⟩, fun ⟨hp, hpq, _⟩ => ?_⟩⟩
  · rw [e, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    exacts [hp, absurd hpq (lt_irrefl _), absurd hpq (hR p hp).not_gt]
  · rw [e, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    exacts [absurd hpq (hA p hp).not_gt, absurd hpq (lt_irrefl _), hp]

/-- The segment through a vertex consists of lines below it and lines above it. -/
theorem exists_of_vertex {q : Fin 2 → I} (hq : (sweepDiagram a P q).dim = 0) :
    ∃ A R : List (ℝ × StratumLabel G), P (q 1) = A ++ (↑(q 0), sweepDiagram a P q) :: R ∧
      (∀ p ∈ A, p.2.dim = 1) ∧ (∀ p ∈ R, p.2.dim = 1) ∧
      {x | x < q 0 ∧ (sweepDiagram a P ![x, q 1]).dim = 1}.ncard = A.length ∧
      {x | q 0 < x ∧ (sweepDiagram a P ![x, q 1]).dim = 1}.ncard = R.length := by
  have hm : (↑(q 0), sweepDiagram a P q) ∈ P (q 1) :=
    (H.slice (q 1)).mem_iff.2 ⟨rfl, hq.trans_lt two_pos⟩
  obtain ⟨A, R, e⟩ := List.append_of_mem hm
  exact ⟨A, R, e, (H.counts_of_vertex hq e).2⟩

/-- A segment without vertices consists of lines. -/
theorem dim_eq_one {y : ℝ} (h : ∀ q : Fin 2 → I, (sweepDiagram a P q).dim = 0 → (q 1 : ℝ) ≠ y) :
    ∀ k ∈ (P y).map Prod.snd, k.dim = 1 := by
  simp only [List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  have h2 := ((H.slice y).mem p hp).2
  have h0 : p.2.dim ≠ 0 := fun h0 => by
    refine h ![⟨p.1, Ioo_subset_Icc_self ((H.slice y).mem p hp).1⟩,
      ⟨y, Ioo_subset_Icc_self (H.mem_Ioo_of_vertex hp h0)⟩] ?_ rfl
    exact (congrArg _ ((H.slice y).mem_iff.1 hp).1).trans h0
  omega

/-- The part of a string diagram to the right of a segment without vertices is read as a sequence of
steps. -/
theorem exists_counts (n : ℕ) : ∀ y : ℝ,
    (∀ q : Fin 2 → I, (sweepDiagram a P q).dim = 0 → (q 1 : ℝ) ≠ y) →
    {q : Fin 2 → I | (sweepDiagram a P q).dim = 0 ∧ y < q 1}.ncard = n →
    ∃ (w : SurfaceWord D a b) (X : StepSequence G f w) (L : List (Fin 2 → I)),
      (P y).map Prod.snd = w.letters.map .line ∧ L.Pairwise (fun p q => p 1 < q 1) ∧
      (∀ q, q ∈ L ↔ (sweepDiagram a P q).dim = 0 ∧ y < q 1) ∧
      counts X = L.map fun p => ({x | x < p 0 ∧ (sweepDiagram a P ![x, p 1]).dim = 1}.ncard,
        sweepDiagram a P p, {x | p 0 < x ∧ (sweepDiagram a P ![x, p 1]).dim = 1}.ncard) := by
  have hfin : {q : Fin 2 → I | (sweepDiagram a P q).dim = 0}.Finite :=
    H.isLocallyProgressiveSquare.finite_points
  induction n with
  | zero =>
    intro y hy hn
    have hV := (ncard_eq_zero (hfin.subset fun q hq => hq.1)).1 hn
    refine ⟨f, .nil, [], ?_, .nil, fun q => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, rfl⟩
    · obtain ⟨δ, hδ, h1, -⟩ := H.ends
      rw [← H.right, ← h1 (max y 1) (by linarith [le_max_right y 1])]
      refine H.labels_eq isPreconnected_Ici (fun z hz => H.dim_eq_one fun q hq hqz => ?_)
        (self_mem_Ici) (mem_Ici.2 (le_max_left y 1))
      have : q ∈ ({q | (sweepDiagram a P q).dim = 0 ∧ y < q 1} : Set (Fin 2 → I)) :=
        ⟨hq, lt_of_le_of_ne (hqz ▸ hz) fun h => hy q hq h.symm⟩
      rw [hV] at this
      exact this
    · have : q ∈ ({q | (sweepDiagram a P q).dim = 0 ∧ y < q 1} : Set (Fin 2 → I)) := h
      rw [hV] at this
      exact absurd this (notMem_empty q)
  | succ n ih =>
    intro y hy hn
    set V : Set (Fin 2 → I) := {q | (sweepDiagram a P q).dim = 0 ∧ y < q 1} with hV
    have hVf : V.Finite := hfin.subset fun q hq => hq.1
    obtain ⟨p, ⟨hp0, hyp⟩, hpmin⟩ := exists_min_image V (fun q => q 1) hVf
      (nonempty_of_ncard_ne_zero (by omega))
    obtain ⟨A, R, e, hA, hR, hcA, hcR⟩ := H.exists_of_vertex hp0
    obtain ⟨uA, huA⟩ := exists_lines (List.forall_mem_map.2 hA)
    obtain ⟨uR, huR⟩ := exists_lines (List.forall_mem_map.2 hR)
    have hj := (H.slice (p 1)).joins
    have hlab := H.eventually_labels (p 1)
    rw [e, List.map_append, List.map_cons, huA, huR] at hj hlab
    simp only [List.flatMap_append, List.flatMap_cons,
      flatMap_line (w := StratumLabel.source (G := G)) fun _ => rfl,
      flatMap_line (w := StratumLabel.target (G := G)) fun _ => rfl] at hlab
    have hlt : ∀ q ∈ V, q ≠ p → (p 1 : ℝ) < q 1 := fun q hq hqp =>
      lt_of_le_of_ne (hpmin q hq) fun h => hqp
        (H.isStringDiagram.injOn hq.1 hp0 (Subtype.ext h.symm))
    have hgap : ∀ᶠ z : ℝ in 𝓝[>] (p 1 : ℝ), ∀ q ∈ V, q ≠ p → z < q 1 :=
      (eventually_all_finite hVf).2 fun q hq => by
        by_cases hqp : q = p
        · exact .of_forall fun z h => absurd hqp h
        · exact ((gt_mem_nhds (hlt q hq hqp)).filter_mono nhdsWithin_le_nhds).mono fun z hz _ => hz
    obtain ⟨y₁, hy₁, hgap, hpy₁⟩ := (hlab.1.and (hgap.and self_mem_nhdsWithin)).exists
    obtain ⟨y₂, hy₂, hyy₂, hpy₂⟩ := (hlab.2.and (Ioo_mem_nhdsLT hyp)).exists
    replace hpy₁ : (p 1 : ℝ) < y₁ := hpy₁
    have hV₁ : {q : Fin 2 → I | (sweepDiagram a P q).dim = 0 ∧ y₁ < q 1} = V \ {p} := by
      ext q
      refine ⟨fun hq => ⟨⟨hq.1, (hyp.trans hpy₁).trans hq.2⟩, ?_⟩, fun hq =>
        ⟨hq.1.1, hgap q hq.1 hq.2⟩⟩
      rintro rfl
      exact hpy₁.not_gt hq.2
    obtain ⟨w, X, L, hw, hL, hLV, hX⟩ := ih y₁ (fun q hq hqy => by
      have hqV : q ∈ V := ⟨hq, hqy ▸ hyp.trans hpy₁⟩
      exact (hgap q hqV fun h => hpy₁.ne (h ▸ hqy)).ne' hqy) (by
        rw [hV₁, ncard_sdiff_singleton_of_mem (show p ∈ V from ⟨hp0, hyp⟩), hn, Nat.add_sub_cancel])
    have hw' := List.map_injective_iff.2 (fun _ _ => StratumLabel.line.inj) (hw.symm.trans hy₁)
    have hy' : (P y).map Prod.snd = (P y₂).map Prod.snd := by
      refine H.labels_eq isPreconnected_Icc (fun z hz => H.dim_eq_one fun q hq hqz => ?_)
        (left_mem_Icc.2 hyy₂.le) (right_mem_Icc.2 hyy₂.le)
      have := hpmin q ⟨hq, lt_of_le_of_ne (hqz ▸ hz.1) fun h => hy q hq h.symm⟩
      exact (hz.2.trans_lt hpy₂).not_ge (hqz ▸ Subtype.coe_le_coe.2 this)
    rcases hk : sweepDiagram a P p with c | c | @⟨c, d, src, tgt, x⟩
    · rw [hk] at hp0; exact absurd hp0 two_ne_zero
    · rw [hk] at hp0; exact absurd hp0 one_ne_zero
    rw [hk] at hj hw' hy₂
    obtain ⟨_, h1, rfl, h2⟩ := hj.split
    refine ⟨_, X.cons ⟨c, d, ⟨uA, joins_line_iff.1 h1⟩, src, tgt, ⟨uR, joins_line_iff.1 h2⟩, x,
      SurfaceWord.ext' hw', rfl⟩, p :: L, hy'.trans hy₂, List.pairwise_cons.2 ⟨fun q hq =>
        Subtype.coe_lt_coe.1 (hpy₁.trans ((hLV q).1 hq).2), hL⟩, fun q => ?_, ?_⟩
    · rw [List.mem_cons, hLV]
      have := Set.ext_iff.1 hV₁ q
      refine ⟨?_, fun h => or_iff_not_imp_left.2 fun hqp => this.2 ⟨h, hqp⟩⟩
      rintro (rfl | h)
      exacts [⟨hp0, hyp⟩, (this.1 h).1]
    · have hA := congrArg List.length huA
      have hR := congrArg List.length huR
      rw [List.length_map, List.length_map] at hA hR
      rw [List.map_cons, ← hX, hcA, hcR, hk, hA, hR]
      rfl

/-- **Every string diagram is read as a sequence of steps.** -/
theorem exists_isReading : ∃ X : StepSequence G f g, IsReading X (sweepDiagram a P) := by
  obtain ⟨w, X, L, hw, hL, hLV, hX⟩ :=
    H.exists_counts _ 0 (fun q hq => (H.mem_Ioo_of_dim hq).1.ne') rfl
  obtain rfl : w = g := SurfaceWord.ext' (List.map_injective_iff.2
    (fun _ _ => StratumLabel.line.inj) (hw.symm.trans H.left))
  exact ⟨X, L, hL, fun q => (hLV q).trans ⟨fun h => h.1, fun h => ⟨h, (H.mem_Ioo_of_dim h).1⟩⟩, hX⟩

end IsSweep

/-- **A sequence of steps is determined by its counts**, even if they are only known to be at most
those of another sequence. -/
theorem eq_of_le {f : SurfaceWord D a b} : ∀ {g : SurfaceWord D a b}
    (X Y : StepSequence G f g), List.Forall₂ (fun u v => u.1 ≤ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≤ v.2.2)
      (counts X) (counts Y) → X = Y
  | _, .nil, .nil, _ => rfl
  | _, .cons X ⟨c, d, l, src, tgt, r, x, hs, ht⟩,
      .cons Y ⟨c', d', l', src', tgt', r', x', hs', ht'⟩, h => by
    rw [counts, counts, List.forall₂_cons] at h
    obtain ⟨⟨h1, h2, h3⟩, h⟩ := h
    cases h2
    have e : l.letters ++ (tgt.letters ++ r.letters) = l'.letters ++ (tgt.letters ++ r'.letters) :=
      congrArg SurfaceWord.letters (ht.symm.trans ht')
    have hlen := congrArg List.length e
    simp only [List.length_append] at hlen h1 h3
    obtain ⟨e1, e2⟩ := List.append_inj e (by omega)
    obtain rfl := SurfaceWord.ext' e1
    obtain rfl := SurfaceWord.ext' (List.append_cancel_left e2)
    obtain rfl := hs.trans hs'.symm
    rw [eq_of_le X Y h]

/-- Two diagrams have the same reading if their vertices correspond in order, with the same labels,
and those of the second have at least as many lines below and above them. -/
theorem IsReading.eq_of_bijOn {f g : SurfaceWord D a b} {X Y : StepSequence G f g}
    {φ ψ : (Fin 2 → I) → StratumLabel G} (hX : IsReading X φ) (hY : IsReading Y ψ)
    {κ : (Fin 2 → I) → Fin 2 → I} (hκ : BijOn κ {p | (φ p).dim = 0} {p | (ψ p).dim = 0})
    (hlt : ∀ p q, (φ p).dim = 0 → (φ q).dim = 0 → p 1 < q 1 → κ p 1 < κ q 1)
    (h : ∀ p, (φ p).dim = 0 →
      {x | x < p 0 ∧ (φ ![x, p 1]).dim = 1}.ncard ≤
        {x | x < κ p 0 ∧ (ψ ![x, κ p 1]).dim = 1}.ncard ∧ φ p = ψ (κ p) ∧
      {x | p 0 < x ∧ (φ ![x, p 1]).dim = 1}.ncard ≤
        {x | κ p 0 < x ∧ (ψ ![x, κ p 1]).dim = 1}.ncard) : X = Y := by
  obtain ⟨L, hL, hLφ, hX⟩ := hX
  obtain ⟨M, hM, hMψ, hY⟩ := hY
  have : Std.Antisymm fun p q : Fin 2 → I => p 1 < q 1 := ⟨fun _ _ h h' => absurd h' h.not_gt⟩
  have : Std.Irrefl fun p q : Fin 2 → I => p 1 < q 1 := ⟨fun _ => lt_irrefl _⟩
  have hκL : (L.map κ).Pairwise fun p q => p 1 < q 1 := List.pairwise_map.2
    (hL.imp_of_mem fun {p q} hp hq => hlt p q ((hLφ p).1 hp) ((hLφ q).1 hq))
  obtain rfl : L.map κ = M := by
    refine hκL.eq_of_mem_iff hM fun q => ?_
    rw [hMψ, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hκ.mapsTo ((hLφ p).1 hp)
    · intro hq
      obtain ⟨p, hp, rfl⟩ := hκ.surjOn hq
      exact ⟨p, (hLφ p).2 hp, rfl⟩
  refine eq_of_le X Y ?_
  rw [hX, hY, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun p hp => h p ((hLφ p).1 hp)

/-- A string diagram has only one reading. -/
theorem IsReading.unique {f g : SurfaceWord D a b} {X Y : StepSequence G f g}
    {φ : (Fin 2 → I) → StratumLabel G} (hX : IsReading X φ) (hY : IsReading Y φ) : X = Y :=
  hX.eq_of_bijOn hY (κ := id) (bijOn_id _) (fun _ _ _ _ h => h) fun _ _ => ⟨le_rfl, rfl, le_rfl⟩

end DefectTQFT.StringDiagram

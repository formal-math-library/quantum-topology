import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Defs
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Walk
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Branches

/-!
# The components of a normal chart

The bands of a chart form a list, and the component of a free edge of a normal chart is a tree
with band leaves only or a band with a loop or two loops. The vectors of its degrees are walks
around the faces, so they have shear zero and a constant non-negative weight on the exponents
of one non-negative degree.

## Main results

* `IsBandChart.exists_bands`: the list of the bands.
* `IsBandChart.component_cases`: the component of a free edge.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

variable {B : Finset E} {d : E × Bool} {t : Branch E}

/-- The ways down from the edge above a branch stay on it and its stems. -/
theorem Branch.Hangs.mem_of_below (ht : t.Hangs Γ d)
    (hl : ∀ e ∈ t.leafEdges, ¬ IsTreeEdge Γ B e) {y : E × Bool} (h : Below Γ B d y) :
    y = d ∨ y.1 ∈ t.stems := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨z, ⟨hzf, hz⟩, hzy⟩
  · exact Or.inl e.symm
  refine Or.inr ?_
  clear h
  induction t generalizing d z with
  | loop l =>
    refine absurd hzf (hl _ ?_)
    obtain ⟨e1, -, e3⟩ := ht
    rcases hz with e | e
    · simp [Branch.leafEdges, e, (left_eq_iff Γ d _).2 e3]
      rfl
    · simp [Branch.leafEdges, e, right_apply, e1]
  | band a b h =>
    refine absurd hzf (hl _ ?_)
    obtain ⟨e1, -, e3, -, -⟩ := ht
    rcases hz with e | e
    · simp [Branch.leafEdges, e, (left_eq_iff Γ d _).2 e3]
    · simp [Branch.leafEdges, e, right_apply, e1]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨r₁, -, r₃⟩, g₁, g₂⟩ := ht
    simp only [Branch.leafEdges, List.mem_append, or_imp, forall_and] at hl
    have hz' : z = p₁ ∨ z = p₂ := by
      rcases hz with e | e
      · exact Or.inr (e.trans ((left_eq_iff Γ d _).2 r₃))
      · exact Or.inl (e.trans ((right_apply Γ d).trans r₁))
    simp only [Branch.stems, List.mem_cons, List.mem_append]
    rcases Relation.ReflTransGen.cases_head hzy with rfl | ⟨u, ⟨huf, hu⟩, huy⟩
    · rcases hz' with rfl | rfl <;> simp
    · rcases hz' with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inl (ih₁ g₁ hl.1 u huy huf hu))),
        Or.inr (Or.inr (Or.inr (ih₂ g₂ hl.2 u huy huf hu)))]

variable [DecidableEq E]

omit [DecidableEq E] in
/-- The sides of a band beyond a free edge. -/
theorem Branch.Hangs.isBand {a b h : E × Bool} (ht : (Branch.band a b h).Hangs Γ d)
    (hne : ¬ Γ.IsLoop a.1) : IsBand Γ b.1 a.1 := by
  obtain ⟨-, e2, -, e4, -⟩ := ht
  have hfst : ∀ i, (Γ.rot (a.1, i)).1 = b.1 := fun i => by
    rcases Reversal.eq_or_eq_otherEnd (b := ((a.1, i) : E × Bool)) (c := a) rfl with e | e
    · rw [e, e2]
    · rw [e, e4]
      rfl
  exact ⟨hne, hfst⟩

/-- **The list of the bands of a band chart.** -/
theorem IsBandChart.exists_bands (hc : IsBandChart Γ B) :
    ∃ L : List (E × E), IsBands Γ L ∧ (∀ e, IsOffBands L e ↔ e ∉ B) ∧
      ∀ a ∈ B, ∀ b ∈ B, IsBand Γ a b → (a, b) ∈ L := by
  classical
  set L := ((B ×ˢ B).filter fun p => IsBand Γ p.1 p.2).toList
  have mem : ∀ {p : E × E}, p ∈ L ↔ (p.1 ∈ B ∧ p.2 ∈ B) ∧ IsBand Γ p.1 p.2 := fun {p} => by
    simp [L]
  have left : ∀ {a a' b : E}, IsBand Γ a b → IsBand Γ a' b → a = a' := fun h h' =>
    (h.rot_fst false).symm.trans (h'.rot_fst false)
  have right : ∀ {a b b' : E}, IsBand Γ a b → IsBand Γ a b' → b = b' := fun h h' => by
    obtain ⟨i, hi⟩ := h.exists_rot_eq false
    obtain ⟨j, hj⟩ := h'.exists_rot_eq false
    exact congrArg Prod.fst (Γ.rot.injective (hi.trans hj.symm))
  have chain : ∀ {a b c : E}, a ∈ B → b ∈ B → c ∈ B → IsBand Γ a b → IsBand Γ b c → False := by
    intro a b c ha hb hc' h h'
    obtain ⟨j, hj⟩ := h'.exists_rot_eq false
    refine hc.free_leg (c, j) hc' (by rw [hj]; exact hb) ?_
    rw [hj, h.rot_fst]
    exact ha
  refine ⟨L, ⟨(Finset.nodup_toList _).pairwise_of_forall_ne fun p hp q hq hne => ?_,
    fun p hp => (mem.1 hp).2⟩, fun e => ⟨fun h he => ?_, fun he p hp => ?_⟩,
    fun a ha b hb h => mem.2 ⟨⟨ha, hb⟩, h⟩⟩
  · obtain ⟨⟨p1, p2⟩, hp⟩ := mem.1 hp
    obtain ⟨⟨q1, q2⟩, hq⟩ := mem.1 hq
    refine ⟨fun e => hne (Prod.ext e (right hp (e ▸ hq))), fun e => ?_, fun e => ?_,
      fun e => hne (Prod.ext (left hp (e ▸ hq)) e)⟩
    · exact chain q1 q2 p2 hq (e ▸ hp)
    · exact chain p1 p2 q2 hp (e ▸ hq)
  · obtain ⟨e', he', hb | hb⟩ := hc.band e he
    · exact (h (e, e') (mem.2 ⟨⟨he, he'⟩, hb⟩)).1 rfl
    · exact (h (e', e) (mem.2 ⟨⟨he', he⟩, hb⟩)).2 rfl
  · exact ⟨fun e1 => he (e1 ▸ (mem.1 hp).1.1), fun e1 => he (e1 ▸ (mem.1 hp).1.2)⟩

omit [DecidableEq E] in
/-- A branch whose leaves are bands lies on the list of the bands. -/
theorem Branch.Hangs.onBands (ht : t.Hangs Γ d) (hs : Branch.Simple d t)
    (hL : ∀ a ∈ B, ∀ b ∈ B, IsBand Γ a b → (a, b) ∈ L) (hB : ∀ e ∈ B, ¬ Γ.IsLoop e)
    (hoff : ∀ e ∈ t.stems, IsOffBands L e) (hl : ∀ e ∈ t.leafEdges, e ∈ B) : t.OnBands L := by
  induction t generalizing d with
  | loop l =>
    exact hB _ (hl l.1 (by simp [Branch.leafEdges]))
      ((Reversal.isLoop_iff_rot Γ l).2 (Or.inl ht.2.1))
  | band a b h =>
    simp only [Branch.leafEdges, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at hl
    exact hL _ hl.2 _ hl.1 (ht.isBand (hB _ hl.1))
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨-, g₁, g₂⟩ := ht
    obtain ⟨⟨s₁, s₂⟩, -⟩ := hs.node
    simp only [Branch.stems, List.forall_mem_cons, List.mem_append, or_imp, forall_and] at hoff
    simp only [Branch.leafEdges, List.mem_append, or_imp, forall_and] at hl
    exact ⟨⟨hoff.1, hoff.2.1⟩, ih₁ g₁ s₁ hoff.2.2.1 hl.1, ih₂ g₂ s₂ hoff.2.2.2 hl.2⟩

omit [DecidableEq E] in
/-- The face around two branches at the ends of an edge closes up. -/
theorem left_iterate_of_branches {n n' : ℕ} (h : Γ.left^[n] (Γ.left d) = otherEnd d)
    (h' : Γ.left^[n'] (Γ.left (otherEnd d)) = d) : Γ.left^[n' + 1 + (n + 1)] d = d := by
  rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, h, h']

variable [Fintype E]

section Chart

variable {D : Γ.Hole → ℤ} {Nonneg : (E → ℤ) → Prop}
  (hN : ∀ h, shear Γ h = 0 →
    (∃ t : ℤ, 0 ≤ t ∧ ∀ m, monomialDegree Γ m = D → pairing h m = t) → Nonneg h)
  (hD : ∀ p, 0 ≤ D p)

include hN hD

/-- The vector of the outer face of two branches at the ends of an edge is not negative. -/
theorem nonneg_outer {t' : Branch E} (ht : t.Hangs Γ d) (ht' : t'.Hangs Γ (otherEnd d)) :
    Nonneg ((2 : ℤ) • Pi.single d.1 1 + t.vec + t'.vec) := by
  obtain ⟨n, c, v⟩ := ht.exists_walk
  obtain ⟨n', c', v'⟩ := ht'.exists_walk
  rw [otherEnd_otherEnd_eq] at c'
  have hs := left_iterate_of_branches c c'
  have hw : walkVec Γ d (n' + 1 + (n + 1)) = (2 : ℤ) • Pi.single d.1 1 + t.vec + t'.vec := by
    rw [add_comm (n' + 1), walkVec_add, walkVec_succ, v, Function.iterate_succ_apply, c,
      walkVec_succ, v', show (otherEnd d).1 = d.1 from rfl, two_smul]
    abel
  obtain ⟨k, hk, hm, -⟩ := exists_pairing_walkVec hs
  rw [← hw]
  exact hN _ (shear_walkVec hs) ⟨_, mul_nonneg hk (hD _), fun m hmD => by rw [hm, hmD]⟩

/-- The loop at a hole is not negative. -/
theorem nonneg_loop {y : E × Bool} (hy : Γ.rot y = otherEnd y) :
    Nonneg (Pi.single y.1 1) := by
  have hs : Γ.left^[1] y = y := (left_eq_iff Γ y y).2 hy
  have hw : walkVec Γ y 1 = Pi.single y.1 1 := by
    rw [walkVec_succ, walkVec_zero, add_zero]
  obtain ⟨k, hk, hm, -⟩ := exists_pairing_walkVec hs
  rw [← hw]
  exact hN _ (shear_walkVec hs) ⟨_, mul_nonneg hk (hD _), fun m hmD => by rw [hm, hmD]⟩

omit hD in
/-- Next to a band the outer degree exceeds the one inside the loop. -/
theorem nonneg_excess {a b h y : E × Bool} (ht : (Branch.band a b h).Hangs Γ d)
    (ht' : (Branch.loop y).Hangs Γ (otherEnd d)) (hya : d.1 ≠ y.1) (hda : d.1 ≠ a.1)
    (hdb : d.1 ≠ b.1) (hle : D (Γ.hole y) ≤ D (Γ.hole (otherEnd y))) :
    Nonneg ((2 : ℤ) • Pi.single d.1 1 + bandClass b.1 a.1) := by
  obtain ⟨e1, e2, e3, e4, -⟩ := ht
  obtain ⟨f1, f2, f3⟩ := ht'
  rw [otherEnd_otherEnd_eq] at f1 f3
  have h1 : Γ.left d = b := (left_eq_iff Γ _ _).2 e3
  have h2 : Γ.left b = otherEnd a := (left_eq_iff Γ _ _).2 e4
  have h3 : Γ.left (otherEnd a) = otherEnd d :=
    (left_eq_iff Γ _ _).2 (by rw [otherEnd_otherEnd_eq, e1])
  have h4 : Γ.left (otherEnd d) = otherEnd y :=
    (left_eq_iff Γ _ _).2 (by rw [otherEnd_otherEnd_eq, f3])
  have h5 : Γ.left (otherEnd y) = d := (left_eq_iff Γ _ _).2 (by rw [otherEnd_otherEnd_eq, f1])
  have hs : Γ.left^[5] d = d := by simp [Function.iterate_succ_apply, h1, h2, h3, h4, h5]
  have hloop : Γ.left^[1] y = y := (left_eq_iff Γ y y).2 f2
  have hw : walkVec Γ d 5 - walkVec Γ y 1 = (2 : ℤ) • Pi.single d.1 1 + bandClass b.1 a.1 := by
    simp only [walkVec_succ, walkVec_zero, h1, h2, h3, h4,
      show ∀ z : E × Bool, (otherEnd z).1 = z.1 from fun _ => rfl, two_smul, bandClass]
    abel
  rw [← hw]
  refine hN _ ?_ ⟨D (Γ.hole (otherEnd y)) - D (Γ.hole y), by linarith, fun m hmD => ?_⟩
  · rw [shear_sub, shear_walkVec hs, shear_walkVec hloop, sub_zero]
  · obtain ⟨k, -, hm, hk⟩ := exists_pairing_walkVec hs
    obtain ⟨l, -, hl, hl'⟩ := exists_pairing_walkVec hloop
    have nd : ∀ z : E × Bool, z.1 ≠ d.1 → z ≠ d := fun z hz e => hz (e ▸ rfl)
    have k1 : k = 1 := hk (fun i hi hi0 => by
      interval_cases i
      · exact absurd rfl hi0
      all_goals simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2, h3,
        h4]
      exacts [nd _ hdb.symm, nd _ hda.symm, otherEnd_ne d, nd _ hya.symm]) (by omega)
    have l1 : l = 1 := hl' (fun i hi hi0 => by omega) (by omega)
    rw [pairing_comm, pairing_sub_right, pairing_comm m, pairing_comm m, hm, hl, k1, l1, hmD,
      ← h5, hole_left_eq]
    linarith

/-- **The component of a free edge**: a tree with band leaves or a fixed component. -/
theorem IsBandChart.component_cases (hc : IsBandChart Γ B) (hn : IsNormal Γ B D)
    (hoff : ∀ e, IsOffBands L e ↔ e ∉ B) (hL : ∀ a ∈ B, ∀ b ∈ B, IsBand Γ a b → (a, b) ∈ L)
    (hd : IsTreeEdge Γ B d.1) :
    (∃ c : Tree E, c.root = d ∧ c.left.Hangs Γ d ∧ c.right.Hangs Γ (otherEnd d) ∧
      c.left.OnBands L ∧ c.right.OnBands L ∧ Nonneg c.outer ∧
      Branch.Simple d c.left ∧ Branch.Simple (otherEnd d) c.right ∧
      (∀ e ∈ c.left.stems, IsTreeEdge Γ B e) ∧ (∀ e ∈ c.right.stems, IsTreeEdge Γ B e) ∧
      (∀ e ∈ c.left.leafEdges, e ∈ B) ∧ ∀ e ∈ c.right.leafEdges, e ∈ B) ∨
    ∃ C, FixedComponent Γ L Nonneg C ∧ d.1 ∈ C := by
  have hd' : IsTreeEdge Γ B (otherEnd d).1 := hd
  obtain ⟨t, ht, hs, hp, hl⟩ := hc.exists_branch hd
  obtain ⟨t', ht', hs', hp', hl'⟩ := hc.exists_branch hd'
  have hBl : ∀ e ∈ B, ¬ Γ.IsLoop e := fun e he => hc.not_isLoop he
  by_cases hband : (∀ e ∈ t.leafEdges, e ∈ B) ∧ ∀ e ∈ t'.leafEdges, e ∈ B
  · refine Or.inl ⟨⟨d, t, t'⟩, rfl, ht, ht', ht.onBands hs hL hBl
      (fun e he => (hoff e).2 (hp e he).2) hband.1, ht'.onBands hs' hL hBl
      (fun e he => (hoff e).2 (hp' e he).2) hband.2, nonneg_outer hN hD ht ht', hs, hs',
      hp, hp', hband⟩
  -- a side with a loop is that loop, and the other side is a loop or a band
  right
  suffices key : ∀ (d : E × Bool) (t t' : Branch E), IsTreeEdge Γ B d.1 → t.Hangs Γ d →
      t'.Hangs Γ (otherEnd d) → (∀ e ∈ t.stems, IsTreeEdge Γ B e) →
      (∀ e ∈ t'.stems, IsTreeEdge Γ B e) → Branch.Simple d t → Branch.Simple (otherEnd d) t' →
      (∀ e ∈ t.leafEdges, Γ.IsLoop e ∨ e ∈ B) → (∀ e ∈ t'.leafEdges, Γ.IsLoop e ∨ e ∈ B) →
      ¬ (∀ e ∈ t'.leafEdges, e ∈ B) → ∃ C, FixedComponent Γ L Nonneg C ∧ d.1 ∈ C by
    by_cases hb : ∀ e ∈ t'.leafEdges, e ∈ B
    · exact key (otherEnd d) t' t hd' ht' (by rwa [otherEnd_otherEnd_eq]) hp' hp hs'
        (by rwa [otherEnd_otherEnd_eq]) hl' hl fun h => hband ⟨h, hb⟩
    · exact key d t t' hd ht ht' hp hp' hs hs' hl hl' hb
  intro d t t' hd ht ht' hst hst' hs hs' hl hl' hnb
  obtain ⟨y, rfl⟩ : ∃ y, t' = Branch.loop y := by
    match t', hnb with
    | .loop y, _ => exact ⟨y, rfl⟩
    | .band a b h, hnb =>
      refine absurd (fun e he => (hl' e he).resolve_left fun hloop => ?_) hnb
      obtain ⟨e1, e2, e3, e4, -⟩ := ht'
      have no : b ≠ otherEnd a := fun e => Γ.rot_ne (otherEnd (otherEnd d))
        (by rw [e1, ← e3, e, e4, e, otherEnd_otherEnd_eq])
      simp only [Branch.leafEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rcases (Reversal.isLoop_iff_rot Γ a).1 hloop with e | e
        · exact no (e2.symm.trans e)
        · exact no (by rw [← otherEnd_otherEnd_eq b, ← e4, e])
      · rcases (Reversal.isLoop_iff_rot Γ b).1 hloop with e | e
        · exact hd.1 (show Γ.IsLoop (otherEnd d).1 by
            rwa [otherEnd.injective (e3.symm.trans e)])
        · exact no (by rw [← Γ.rot.injective (e.trans e2.symm), otherEnd_otherEnd_eq])
    | .node p₁ p₂ u₁ u₂, hnb =>
      exact absurd (hn.leafEdges_mem ht' hd hst' hl') hnb
  have hy := ht'.2.1
  have hdy : d.1 ≠ y.1 := fun e => hd.1 (e ▸ (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy))
  have hyB : y.1 ∉ B := fun h => hc.not_isLoop h ((Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy))
  have hq : Γ.rot (otherEnd (Γ.rot (otherEnd y))) = Γ.rot (otherEnd d) := by
    rw [ht'.2.2, otherEnd_otherEnd_eq]
  have hny := hn y hy
  rw [hq] at hny
  match t, ht, hl with
  | .loop z, ht, _ =>
    exact ⟨_, FixedComponent.pants ((hoff _).2 hd.2)
      ((hoff _).2 fun h => hc.not_isLoop h ((Reversal.isLoop_iff_rot Γ z).2 (Or.inl ht.2.1)))
      ((hoff _).2 hyB) ht ht' (nonneg_loop hN hD ht.2.1) (nonneg_loop hN hD hy)
      (nonneg_outer hN hD ht ht'), by simp⟩
  | .band a b h, ht, hl =>
    have hab : a.1 ∈ B ∧ D (Γ.hole y) ≤ D (Γ.hole (otherEnd y)) := by
      rw [ht.1] at hny
      rcases hny with hloop | hle
      · exfalso
        obtain ⟨e1, e2, e3, e4, -⟩ := ht
        have no : b ≠ otherEnd a := fun e => Γ.rot_ne (otherEnd d)
          (by rw [e1, ← e3, e, e4, e, otherEnd_otherEnd_eq])
        rcases (Reversal.isLoop_iff_rot Γ a).1 hloop with e | e
        · exact no (e2.symm.trans e)
        · exact no (by rw [← otherEnd_otherEnd_eq b, ← e4, e])
      · exact hle
    have hbB : b.1 ∈ B := by
      obtain ⟨e', he', hb | hb⟩ := hc.band _ hab.1
      · obtain ⟨j, hj⟩ := hb.exists_rot_eq a.2
        have e : ((e', j) : E × Bool) = otherEnd d := Γ.rot.injective (hj.trans ht.1.symm)
        exact absurd ((congrArg Prod.fst e : e' = d.1) ▸ he') hd.2
      · have e : b.1 = e' := by rw [← ht.2.1]; exact hb.rot_fst a.2
        exact e ▸ he'
    have hda : d.1 ≠ a.1 := fun e => hd.2 (e ▸ hab.1)
    have hdb : d.1 ≠ b.1 := fun e => hd.2 (e ▸ hbB)
    exact ⟨_, FixedComponent.hole ((hoff _).2 hd.2) ((hoff _).2 hyB) ht
      (hL _ hbB _ hab.1 (ht.isBand (hc.not_isLoop hab.1))) ht'
      (nonneg_loop hN hD hy) (nonneg_excess hN ht ht' hdy hda hdb hab.2), by simp⟩
  | .node p₁ p₂ u₁ u₂, ht, _ =>
    rw [ht.1.1] at hny
    simp only [Branch.stems, List.forall_mem_cons] at hst
    rcases hny with h | ⟨h, -⟩
    exacts [absurd h hst.1.1, absurd h hst.1.2]

end Chart

end ConjectureProofs.FGDuality.Cut

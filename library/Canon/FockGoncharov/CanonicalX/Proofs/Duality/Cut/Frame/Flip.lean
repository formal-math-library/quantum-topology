import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.BranchFlip

/-!
# One flip inside a tree of a frame, and the change of the root

The flip at the child edge above an inner node exchanges its class for one other class and keeps
the other classes. At the root a node is exchanged by choosing another root edge, without a flip.

## Main results

* `IsFrame.exists_flip_left`, `IsFrame.exists_flip_right`: the flip at the first, resp. the second
  child of a node.
* `IsFrame.exists_reroot`: the two other roots next to a node at the root.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [DecidableEq E] {Γ Γ' : TrivalentRibbonGraph E} {L : List (E × E)}

/-- A part may be replaced by one with the same class and the same stems, in a graph with the same
turns outside it. -/
theorem Branch.exists_replace {t : Branch E} {d : E × Bool} (ht : t.Hangs Γ d)
    (hb : t.OnBands L) (hd : IsOffBands L d.1) (hn : (d.1 :: t.stems).Nodup) {q : E × Bool}
    {s s' : Branch E} (hs : (q, s) ∈ t.parts d) (hs' : s'.Hangs Γ' q) (hb' : s'.OnBands L)
    (hst : s'.stems.Perm s.stems) (hvec : s'.vec = s.vec)
    (hkeep : ∀ z : E × Bool, z.1 ∉ s.stems → z ≠ otherEnd q → Γ'.rot z = Γ.rot z) :
    ∃ t' : Branch E, t'.Hangs Γ' d ∧ t'.OnBands L ∧ t'.stems.Perm t.stems ∧ t'.vec = t.vec ∧
      (∀ p ∈ s'.parts q, p ∈ t'.parts d) ∧
      ∀ p ∈ t.parts d, p ∈ s.parts q ∨ ∃ p' ∈ t'.parts d, p'.2.vec = p.2.vec := by
  induction t generalizing d with
  | loop l => exact hb.elim
  | band a b h =>
    obtain ⟨rfl, rfl⟩ : q = d ∧ s = .band a b h := by simpa [Branch.parts] using hs
    exact ⟨s', hs', hb', hst, hvec, fun p hp => hp, fun p hp => Or.inl hp⟩
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    rw [Branch.parts, List.mem_cons, List.mem_append] at hs
    rcases hs with e | hs | hs
    · obtain ⟨rfl, rfl⟩ : q = d ∧ s = .node p₁ p₂ t₁ t₂ := by simpa using e
      exact ⟨s', hs', hb', hst, hvec, fun p hp => hp, fun p hp => Or.inl hp⟩
    all_goals
      obtain ⟨⟨e1, e2, e3⟩, g1, g2⟩ := ht
      obtain ⟨⟨o1, o2⟩, b1, b2⟩ := hb
      simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append,
        List.nodup_append, not_or] at hn
      obtain ⟨⟨hd1, hd2, hd3, hd4⟩, ⟨h12, h11, h21⟩, ⟨h12', h22⟩, n1, n2, hdis⟩ := hn
    · obtain ⟨hsh, hsb, hsub, hq⟩ := Branch.part_spec g1 b1 hs
      obtain ⟨t', i1, i2, i3, i4, i5, i6⟩ :=
        ih₁ g1 b1 o1 (List.nodup_cons.2 ⟨h11, n1⟩) hs
      have hq' : q.1 = p₁.1 ∨ q.1 ∈ t₁.stems := hq.imp_left (congrArg Prod.fst)
      have keep : ∀ z : E × Bool, z.1 ∉ t₁.stems → z.1 ≠ p₁.1 → Γ'.rot z = Γ.rot z :=
        fun z hz hz' => hkeep z (fun h => hz (hsub.subset h)) fun e => by
          have : z.1 = q.1 := by rw [e]; rfl
          rcases hq' with h | h
          exacts [hz' (this.trans h), hz (this ▸ h)]
      refine ⟨.node p₁ p₂ t' t₂, ⟨⟨(keep (otherEnd d) hd3 hd1).trans e1, ?_,
          (keep _ h12' (Ne.symm h12)).trans e3⟩,
        i1, g2.congr (keep (otherEnd p₂) h12' (Ne.symm h12)) fun z hz => ?_⟩, ⟨⟨o1, o2⟩, i2, b2⟩,
        List.Perm.cons _ (List.Perm.cons _ (i3.append_right _)), ?_,
        fun p hp => List.mem_cons_of_mem _ (List.mem_append_left _ (i5 p hp)), fun p hp => ?_⟩
      · refine (hkeep p₁ (fun h => h11 (hsub.subset h)) fun e => ?_).trans e2
        rcases hq with h | h
        · exact otherEnd_ne q (e.symm.trans h.symm)
        · exact h11 (e ▸ h)
      · rcases List.mem_append.1 hz with hz | hz
        · exact keep z (fun h => hdis _ h _ hz rfl) fun e => h21 (e ▸ hz)
        · have hoff := b2.not_isOffBands hz
          exact keep z (fun h => hoff (b1.isOffBands h)) fun e => hoff (e ▸ o1)
      · simp only [Branch.vec, i4]
      · simp only [Branch.parts, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hp | hp
        · exact Or.inr ⟨(d, .node p₁ p₂ t' t₂), List.mem_cons_self, by simp only [Branch.vec, i4]⟩
        · exact (i6 p hp).imp_right fun ⟨p', hp', h⟩ =>
            ⟨p', List.mem_cons_of_mem _ (List.mem_append_left _ hp'), h⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ (List.mem_append_right _ hp), rfl⟩
    · obtain ⟨hsh, hsb, hsub, hq⟩ := Branch.part_spec g2 b2 hs
      obtain ⟨t', i1, i2, i3, i4, i5, i6⟩ :=
        ih₂ g2 b2 o2 (List.nodup_cons.2 ⟨h22, n2⟩) hs
      have hq' : q.1 = p₂.1 ∨ q.1 ∈ t₂.stems := hq.imp_left (congrArg Prod.fst)
      have keep : ∀ z : E × Bool, z.1 ∉ t₂.stems → z.1 ≠ p₂.1 → Γ'.rot z = Γ.rot z :=
        fun z hz hz' => hkeep z (fun h => hz (hsub.subset h)) fun e => by
          have : z.1 = q.1 := by rw [e]; rfl
          rcases hq' with h | h
          exacts [hz' (this.trans h), hz (this ▸ h)]
      refine ⟨.node p₁ p₂ t₁ t', ⟨⟨(keep (otherEnd d) hd4 hd2).trans e1,
          (keep _ h21 h12).trans e2, ?_⟩,
        g1.congr (keep (otherEnd p₁) h21 h12) fun z hz => ?_, i1⟩, ⟨⟨o1, o2⟩, b1, i2⟩,
        List.Perm.cons _ (List.Perm.cons _ (i3.append_left _)), ?_,
        fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _ (i5 p hp)), fun p hp => ?_⟩
      · refine (hkeep p₂ (fun h => h22 (hsub.subset h)) fun e => ?_).trans e3
        rcases hq with h | h
        · exact otherEnd_ne q (e.symm.trans h.symm)
        · exact h22 (e ▸ h)
      · rcases List.mem_append.1 hz with hz | hz
        · exact keep z (fun h => hdis _ hz _ h rfl) fun e => h12' (e ▸ hz)
        · have hoff := b1.not_isOffBands hz
          exact keep z (fun h => hoff (b2.isOffBands h)) fun e => hoff (e ▸ o2)
      · simp only [Branch.vec, i4]
      · simp only [Branch.parts, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hp | hp
        · exact Or.inr ⟨(d, .node p₁ p₂ t₁ t'), List.mem_cons_self, by simp only [Branch.vec, i4]⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl⟩
        · exact (i6 p hp).imp_right fun ⟨p', hp', h⟩ =>
            ⟨p', List.mem_cons_of_mem _ (List.mem_append_right _ hp'), h⟩

/-- The vector of the outer face off the bands. -/
theorem Tree.outer_apply {c : Tree E} (bl : c.left.OnBands L) (br : c.right.OnBands L) {e : E}
    (he : IsOffBands L e) : c.outer e = 2 * (c.edges.count e : ℤ) := by
  simp only [Tree.outer, Tree.edges, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    bl.vec_apply he, br.vec_apply he, List.count_cons, List.count_append, beq_iff_eq, smul_eq_mul,
    eq_comm (a := e)]
  split_ifs <;> push_cast <;> ring

/-- A band class vanishes off the bands. -/
theorem bandClass_apply_of_isOffBands {p : E × E} (hp : p ∈ L) {e : E} (he : IsOffBands L e) :
    bandClass p.1 p.2 e = 0 := by
  simp [bandClass, (he p hp).1, (he p hp).2]

/-- A part of a frame may be replaced. -/
theorem IsFrame.exists_replace {T₁ T₂ : List (Tree E)} {c : Tree E} {N N' : (E → ℤ) → Prop}
    (hF : IsFrame Γ L (T₁ ++ c :: T₂) N) {q : E × Bool} {s s' : Branch E}
    (hq : (q, s) ∈ c.left.parts c.root) (hs' : s'.Hangs Γ' q) (hb' : s'.OnBands L)
    (hst : s'.stems.Perm s.stems) (hvec : s'.vec = s.vec)
    (hkeep : ∀ z : E × Bool, z.1 ∉ s.stems → z ≠ otherEnd q → Γ'.rot z = Γ.rot z)
    (hN : ∀ h, N h → IsTwoOrZero h (q.1 :: s.stems) → N' h) :
    ∃ T', IsFrame Γ' L T' N' ∧ (∀ p ∈ s'.parts q, p ∈ parts T') ∧
      (∀ p ∈ parts (T₁ ++ c :: T₂), p ∈ s.parts q ∨
        (IsTwoOrZero p.2.vec (q.1 :: s.stems) ∧ p.2.vec ∈ classes L T')) ∧
      ∀ p ∈ L, IsTwoOrZero (bandClass p.1 p.2) (q.1 :: s.stems) ∧
        bandClass p.1 p.2 ∈ classes L T' := by
  obtain ⟨ho, hl, hr, bl, br, hout⟩ := hF.tree c (by simp)
  obtain ⟨hsh, hsb, hsub, hqd⟩ := Branch.part_spec hl bl hq
  have hcn := nodup_edges_of_mem hF.nodup (show c ∈ T₁ ++ c :: T₂ by simp)
  have hcn' := hcn
  simp only [Tree.edges, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hcn'
  obtain ⟨⟨r1, r2⟩, r3, r4, rdis⟩ := hcn'
  obtain ⟨t', i1, i2, i3, i4, i5, i6⟩ :=
    Branch.exists_replace hl bl ho (List.nodup_cons.2 ⟨r1, r3⟩) hq hs' hb' hst hvec hkeep
  have hl' : ∀ e ∈ q.1 :: s.stems, e ∈ c.root.1 :: c.left.stems := fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · rcases hqd with rfl | h
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ h]
    · exact List.mem_cons_of_mem _ (hsub.subset he)
  have hin : ∀ e ∈ q.1 :: s.stems, e ∈ c.edges := fun e he => by
    rcases List.mem_cons.1 (hl' e he) with h | h <;> simp [Tree.edges, h]
  have hoff : ∀ e ∈ q.1 :: s.stems, IsOffBands L e := fun e he => by
    rcases List.mem_cons.1 (hl' e he) with rfl | h
    exacts [ho, bl.isOffBands h]
  have hout2 : ∀ x ∈ T₁ ++ T₂, ∀ e ∈ q.1 :: s.stems, e ∉ x.edges := by
    intro x hx e he h
    have hp : List.Perm ((T₁ ++ c :: T₂).flatMap Tree.edges)
        (c.edges ++ (T₁ ++ T₂).flatMap Tree.edges) :=
      (List.perm_middle.flatMap_right _).trans (by simp)
    exact (List.nodup_append.1 (hp.nodup_iff.1 hF.nodup)).2.2 e (hin e he) e
      (List.mem_flatMap.2 ⟨x, hx, h⟩) rfl
  have keep : ∀ z : E × Bool, z.1 ∉ q.1 :: s.stems → Γ'.rot z = Γ.rot z := fun z hz =>
    hkeep z (fun h => hz (List.mem_cons_of_mem _ h)) fun e => hz (by simp [e, otherEnd])
  have keepOn : ∀ z : E × Bool, ¬ IsOffBands L z.1 → Γ'.rot z = Γ.rot z := fun z hz =>
    keep z fun h => hz (hoff _ h)
  set c' : Tree E := ⟨c.root, t', c.right⟩
  have hedge : List.Perm c'.edges c.edges := List.Perm.cons _ (i3.append_right _)
  have hmem : ∀ e, (∃ x ∈ T₁ ++ c' :: T₂, e ∈ x.edges) ↔ ∃ x ∈ T₁ ++ c :: T₂, e ∈ x.edges :=
    fun e => by simp [hedge.mem_iff, or_and_right, exists_or]
  have hnod : ((T₁ ++ c' :: T₂).flatMap Tree.edges).Nodup := by
    refine (List.Perm.nodup_iff ?_).2 hF.nodup
    simp only [List.flatMap_append, List.flatMap_cons]
    exact (hedge.append_right _).append_left _
  have hrR : c.right.Hangs Γ' (otherEnd c.root) := by
    refine hr.congr ?_ fun z hz => ?_
    · rw [otherEnd_otherEnd_eq]
      refine hkeep _ (fun h => r1 (hsub.subset h)) fun e => ?_
      rcases hqd with h | h
      · exact otherEnd_ne q (e.symm.trans h.symm)
      · exact r1 (e ▸ h)
    · rcases List.mem_append.1 hz with hz | hz
      · refine keep z fun h => ?_
        rcases List.mem_cons.1 (hl' _ h) with h | h
        exacts [r2 (h ▸ hz), rdis _ h _ hz rfl]
      · exact keepOn z (br.not_isOffBands hz)
  have hcomp : ∀ {C : Set E}, FixedComponent Γ L N C → FixedComponent Γ' L N' C := by
    intro C hC
    have hout : ∀ e ∈ q.1 :: s.stems, e ∉ C := fun e he =>
      fixedComponent_apart ho hl hr bl br hcn hC (hin e he)
    have single : ∀ {y : E}, y ∈ C → ∀ e ∈ q.1 :: s.stems, (Pi.single y 1 : E → ℤ) e = 0 :=
      fun {y} hy e he => Pi.single_eq_of_ne (fun e' : e = y => hout e he (e'.symm ▸ hy)) 1
    have kC : ∀ z : E × Bool, z.1 ∈ C → Γ'.rot z = Γ.rot z :=
      fun z hz => keep z fun h => hout _ h hz
    cases hC with
    | @hole d y a b h hd hy ht hL ht' hℓ hD =>
      refine .hole hd hy (ht.congr (kC _ (Or.inl rfl)) fun z hz => ?_) hL
        (ht'.congr (kC _ (Or.inl (by simp [otherEnd_otherEnd_eq]))) fun z hz => kC z ?_)
        (hN _ hℓ (Or.inr (single (Or.inr rfl)))) (hN _ hD (Or.inr fun e he => ?_))
      · refine keepOn z fun hz' => ?_
        rcases (by simpa [Branch.edges_band] using hz : z.1 = a.1 ∨ z.1 = b.1) with e | e
        exacts [(hz' _ hL).2 e, (hz' _ hL).1 e]
      · exact Or.inr (by simpa [Branch.edges_loop] using hz)
      · simp only [Pi.add_apply, Pi.smul_apply, single (Or.inl rfl) e he,
          bandClass_apply_of_isOffBands hL (hoff e he)]
        simp
    | @pants d y y' hd hy hy' ht ht' hℓ hℓ' hD =>
      refine .pants hd hy hy' (ht.congr (kC _ (Or.inl rfl)) fun z hz => kC z ?_)
        (ht'.congr (kC _ (Or.inl (by simp [otherEnd_otherEnd_eq]))) fun z hz => kC z ?_)
        (hN _ hℓ (Or.inr (single (Or.inr (Or.inl rfl)))))
        (hN _ hℓ' (Or.inr (single (Or.inr (Or.inr rfl))))) (hN _ hD (Or.inr fun e he => ?_))
      · exact Or.inr (Or.inl (by simpa [Branch.edges_loop] using hz))
      · exact Or.inr (Or.inr (by simpa [Branch.edges_loop] using hz))
      · simp [single (Or.inl rfl) e he, single (Or.inr (Or.inl rfl)) e he,
          single (Or.inr (Or.inr rfl)) e he]
  have other : ∀ x ∈ T₁ ++ T₂, IsOffBands L x.root.1 ∧ x.left.Hangs Γ' x.root ∧
      x.right.Hangs Γ' (otherEnd x.root) ∧ x.left.OnBands L ∧ x.right.OnBands L ∧ N' x.outer := by
    intro x hx
    obtain ⟨g0, g1, g2, b1, b2, hD⟩ := hF.tree x
      (by rcases List.mem_append.1 hx with h | h <;> simp [h])
    have k : ∀ z : E × Bool, z.1 ∈ x.edges → Γ'.rot z = Γ.rot z :=
      fun z hz => keep z fun h => hout2 x hx _ h hz
    refine ⟨g0, g1.congr (k _ (by simp [Tree.edges, otherEnd])) fun z hz => ?_,
      g2.congr (k _ (by simp [Tree.edges, otherEnd])) fun z hz => ?_, b1, b2,
      hN _ hD (Or.inr fun e he => ?_)⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact k z (by simp [Tree.edges, hz])
      · exact keepOn z (b1.not_isOffBands hz)
    · rcases List.mem_append.1 hz with hz | hz
      · exact k z (by simp [Tree.edges, hz])
      · exact keepOn z (b2.not_isOffBands hz)
    · rw [Tree.outer_apply b1 b2 (hoff e he), List.count_eq_zero_of_not_mem (hout2 x hx e he)]
      rfl
  have htree : ∀ x ∈ T₁ ++ c' :: T₂, IsOffBands L x.root.1 ∧ x.left.Hangs Γ' x.root ∧
      x.right.Hangs Γ' (otherEnd x.root) ∧ x.left.OnBands L ∧ x.right.OnBands L ∧ N' x.outer := by
    intro x hx
    rcases (by simpa using hx : x ∈ T₁ ∨ x = c' ∨ x ∈ T₂) with h | rfl | h
    · exact other x (List.mem_append_left _ h)
    · refine ⟨ho, i1, hrR, i2, br, ?_⟩
      rw [show c'.outer = c.outer by simp only [Tree.outer, c', i4]]
      refine hN _ hout (Or.inl fun e he => ?_)
      rw [Tree.outer_apply bl br (hoff e he), List.count_eq_one_of_mem hcn (hin e he)]
      rfl
    · exact other x (List.mem_append_right _ h)
  refine ⟨T₁ ++ c' :: T₂, ⟨⟨hF.bands.1, fun p hp => ⟨fun h => ?_, fun i => ?_⟩⟩, htree, hnod,
    fun e he => ?_, fun C hC x hx e he => ?_⟩, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine (hF.bands.2 p hp).not_isLoop ?_
    have hz : ∀ i, Γ'.rot (p.2, i) = Γ.rot (p.2, i) := fun i =>
      keepOn _ fun h => (h p hp).2 rfl
    unfold TrivalentRibbonGraph.IsLoop at h ⊢
    rwa [hz, hz] at h
  · rw [keepOn _ fun h => (h p hp).2 rfl]
    exact (hF.bands.2 p hp).rot_fst i
  · rw [hmem]
    exact (hF.cover e he).imp_right fun ⟨C, hC, he⟩ => ⟨C, hcomp hC, he⟩
  · obtain ⟨g1, g2, g3, g4, g5, -⟩ := htree x hx
    exact fixedComponent_apart g1 g2 g3 g4 g5 (nodup_edges_of_mem hnod hx) hC he
  · exact mem_parts.2 ⟨c', by simp, List.mem_append_left _ (i5 p hp)⟩
  · obtain ⟨x, hx, hpx⟩ := mem_parts.1 hp
    have two : ∀ {d : E × Bool} {t : Branch E}, t.Hangs Γ d → t.OnBands L → t.stems.Nodup →
        p ∈ t.parts d → ∀ e ∈ q.1 :: s.stems, e ∈ p.2.stems → p.2.vec e = 2 := by
      intro d t g b n h e he hep
      obtain ⟨-, hpb, hps, -⟩ := Branch.part_spec g b h
      rw [hpb.vec_apply (hoff e he), List.count_eq_one_of_mem (hps.nodup n) hep]
      rfl
    have zero : ∀ {d : E × Bool} {t : Branch E}, t.Hangs Γ d → t.OnBands L → p ∈ t.parts d →
        ∀ e ∈ q.1 :: s.stems, e ∉ p.2.stems → p.2.vec e = 0 := by
      intro d t g b h e he hep
      rw [(Branch.part_spec g b h).2.1.vec_apply (hoff e he), List.count_eq_zero_of_not_mem hep]
      rfl
    rcases (by simpa using hx : x ∈ T₁ ∨ x = c ∨ x ∈ T₂) with h | rfl | h
    rotate_left
    · rcases List.mem_append.1 hpx with hpl | hpr
      · rcases i6 p hpl with h | ⟨p', hp', hv⟩
        · exact Or.inl h
        rcases Branch.parts_cases (List.nodup_cons.2 ⟨r1, r3⟩) hl bl hq hpl with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl fun e he => two hl bl r3 hpl e he (h e he),
            hv ▸ List.mem_append_left _ (List.mem_map.2
              ⟨p', mem_parts.2 ⟨c', by simp, List.mem_append_left _ hp'⟩, rfl⟩)⟩
        · exact Or.inr ⟨Or.inr fun e he => zero hl bl hpl e he (h e he),
            hv ▸ List.mem_append_left _ (List.mem_map.2
              ⟨p', mem_parts.2 ⟨c', by simp, List.mem_append_left _ hp'⟩, rfl⟩)⟩
      · refine Or.inr ⟨Or.inr fun e he => zero hr br hpr e he fun hep => ?_,
          List.mem_append_left _ (List.mem_map.2
            ⟨p, mem_parts.2 ⟨c', by simp, List.mem_append_right _ hpr⟩, rfl⟩)⟩
        have hep := (Branch.part_spec hr br hpr).2.2.1.subset hep
        rcases List.mem_cons.1 (hl' e he) with rfl | h
        exacts [r2 hep, rdis _ h _ hep rfl]
    all_goals
      obtain ⟨-, g1, g2, b1, b2, -⟩ := hF.tree x hx
      refine Or.inr ⟨Or.inr fun e he => ?_, List.mem_append_left _ (List.mem_map.2
        ⟨p, mem_parts.2 ⟨x, by simp [h], hpx⟩, rfl⟩)⟩
      have hx' := hout2 x (by simp [h]) e he
      simp only [Tree.edges, List.mem_cons, List.mem_append, not_or] at hx'
      rcases List.mem_append.1 hpx with hp | hp
      · exact zero g1 b1 hp e he fun h => hx'.2.1 ((Branch.part_spec g1 b1 hp).2.2.1.subset h)
      · exact zero g2 b2 hp e he fun h => hx'.2.2 ((Branch.part_spec g2 b2 hp).2.2.1.subset h)
  · exact ⟨Or.inr fun e he => bandClass_apply_of_isOffBands hp (hoff e he),
      List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)⟩

variable {T : List (Tree E)} {N N' : (E → ℤ) → Prop}

/-- The hypotheses at a part of a frame on the left of its tree. -/
theorem IsFrame.spec_of_mem_left {T₁ T₂ : List (Tree E)} {c : Tree E}
    (hF : IsFrame Γ L (T₁ ++ c :: T₂) N) {p : (E × Bool) × Branch E}
    (hp : p ∈ c.left.parts c.root) :
    p.2.Hangs Γ p.1 ∧ p.2.OnBands L ∧ IsOffBands L p.1.1 ∧ (p.1.1 :: p.2.stems).Nodup := by
  obtain ⟨h1, h2, h3⟩ := hF.part (mem_parts.2 ⟨c, by simp, List.mem_append_left _ hp⟩)
  refine ⟨h1, h2, h3, ?_⟩
  have hcn := nodup_edges_of_mem hF.nodup (show c ∈ T₁ ++ c :: T₂ by simp)
  simp only [Tree.edges, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hcn
  exact Branch.nodup_of_mem_parts (List.nodup_cons.2 ⟨hcn.1.1, hcn.2.1⟩) hp

/-- **The flip at the first child.** The class of the first child of `node x y (node a b A B) ty`
is exchanged for one with shear zero at `x`; the other classes have non-negative shear there and
do not change. -/
theorem IsFrame.exists_flip_left (hF : IsFrame Γ L T N) {q x y a b : E × Bool}
    {A B ty : Branch E} (hp : (q, Branch.node x y (.node a b A B) ty) ∈ parts T)
    (hN : ∀ h, N h → N' (tropAFlip Γ x.1 h)) :
    ∃ T', IsFrame (Γ.flip x.1) L T' N' ∧
      (∀ v ∈ classes L T, v ≠ (Branch.node a b A B).vec →
        v ∈ classes L T' ∧ 0 ≤ shear Γ v x.1 ∧ tropAFlip Γ x.1 v = v) ∧
      ∀ s₀ : E → ℤ,
        s₀ = B.vec + ty.vec + (2 : ℤ) • (Pi.single b.1 1 + Pi.single x.1 1 + Pi.single y.1 1) →
        shear Γ s₀ x.1 = 0 ∧ tropAFlip Γ x.1 s₀ ∈ classes L T' := by
  obtain ⟨T₁, T₂, c, hF', hq, hparts⟩ := hF.exists_tree_of_mem_parts hp
  obtain ⟨hsh, hsb, hqo, hn⟩ := hF'.spec_of_mem_left hq
  obtain ⟨hH, hx, hkeep⟩ := Branch.hangs_flip_left hsh hsb hqo hn
  have hfive : [q.1, x.1, y.1, a.1, b.1] ⊆
      q.1 :: (Branch.node x y (.node a b A B) ty).stems := fun e he => by
    simp [Branch.stems] at he ⊢
    tauto
  have fixed := fun {v : E → ℤ} (hv : IsTwoOrZero v (q.1 :: _)) =>
    Branch.fixed_flip_left hsh hx (hv.mono hfive)
  obtain ⟨T', hT', hnew, hold, hband⟩ := hF'.exists_replace (N' := N') hq hH
    ⟨⟨hsb.2.1.1.1, hsb.1.1⟩, hsb.2.1.2.1, ⟨hsb.2.1.1.2, hsb.1.2⟩, hsb.2.1.2.2, hsb.2.2⟩
    (List.perm_iff_count.2 fun e => by
      simp only [Branch.stems, List.count_cons, List.count_append]; omega)
    (by simp only [Branch.vec]; abel) hkeep fun h hh h2 => (fixed h2).2 ▸ hN h hh
  refine ⟨T', hT', fun v hv hne => ?_, fun s₀ hs₀ => ?_⟩
  · rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      rcases hold p ((hparts p).2 hp) with h | ⟨h2, h⟩
      · rcases Branch.classes_flip_left hsh hsb hqo hn hx h with e | ⟨hf, p', hp', e⟩
        exacts [absurd e hne,
          ⟨List.mem_append_left _ (List.mem_map.2 ⟨p', hnew p' hp', e⟩), hf⟩]
      · exact ⟨h, fixed h2⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      exact ⟨(hband p hp).2, fixed (hband p hp).1⟩
  · obtain ⟨h1, h2⟩ := Branch.new_flip_left hsh hsb hqo hn hx (s₀ := s₀) (by
      rw [hs₀, Branch.vec]
      module)
    refine ⟨h1, List.mem_append_left _
      (List.mem_map.2 ⟨(x, .node b y B ty), hnew _ ?_, h2.symm⟩)⟩
    simp [Branch.parts]

/-- **The flip at the second child.** The class of the second child of
`node x y tx (node a b B C)` is exchanged for one with shear zero at `y`; the other classes have
non-positive shear there and do not change. -/
theorem IsFrame.exists_flip_right (hF : IsFrame Γ L T N) {q x y a b : E × Bool}
    {tx B C : Branch E} (hp : (q, Branch.node x y tx (.node a b B C)) ∈ parts T)
    (hN : ∀ h, N h → N' (tropAFlip Γ y.1 h)) :
    ∃ T', IsFrame (Γ.flip y.1) L T' N' ∧
      (∀ v ∈ classes L T, v ≠ (Branch.node a b B C).vec →
        v ∈ classes L T' ∧ shear Γ v y.1 ≤ 0 ∧ tropAFlip Γ y.1 v = v) ∧
      ∀ r₀ : E → ℤ,
        r₀ = tx.vec + B.vec + (2 : ℤ) • (Pi.single x.1 1 + Pi.single y.1 1 + Pi.single a.1 1) →
        shear Γ r₀ y.1 = 0 ∧ tropAFlip Γ y.1 r₀ ∈ classes L T' := by
  obtain ⟨T₁, T₂, c, hF', hq, hparts⟩ := hF.exists_tree_of_mem_parts hp
  obtain ⟨hsh, hsb, hqo, hn⟩ := hF'.spec_of_mem_left hq
  obtain ⟨hH, hy, hkeep⟩ := Branch.hangs_flip_right hsh hsb hqo hn
  have hfive : [q.1, x.1, y.1, a.1, b.1] ⊆
      q.1 :: (Branch.node x y tx (.node a b B C)).stems := fun e he => by
    simp [Branch.stems] at he ⊢
    tauto
  have fixed := fun {v : E → ℤ} (hv : IsTwoOrZero v (q.1 :: _)) =>
    Branch.fixed_flip_right hsh hy (hv.mono hfive)
  obtain ⟨T', hT', hnew, hold, hband⟩ := hF'.exists_replace (N' := N') hq hH
    ⟨⟨hsb.1.2, hsb.2.2.1.2⟩, ⟨⟨hsb.1.1, hsb.2.2.1.1⟩, hsb.2.1, hsb.2.2.2.1⟩, hsb.2.2.2.2⟩
    (List.perm_iff_count.2 fun e => by
      simp only [Branch.stems, List.count_cons, List.count_append,
        show (otherEnd y).1 = y.1 from rfl]
      omega)
    (by simp only [Branch.vec, show (otherEnd y).1 = y.1 from rfl]; abel) hkeep
    fun h hh h2 => (fixed h2).2 ▸ hN h hh
  refine ⟨T', hT', fun v hv hne => ?_, fun r₀ hr₀ => ?_⟩
  · rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      rcases hold p ((hparts p).2 hp) with h | ⟨h2, h⟩
      · rcases Branch.classes_flip_right hsh hsb hqo hn hy h with e | ⟨hf, p', hp', e⟩
        exacts [absurd e hne,
          ⟨List.mem_append_left _ (List.mem_map.2 ⟨p', hnew p' hp', e⟩), hf⟩]
      · exact ⟨h, fixed h2⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      exact ⟨(hband p hp).2, fixed (hband p hp).1⟩
  · obtain ⟨h1, h2⟩ := Branch.new_flip_right hsh hsb hqo hn hy (r₀ := r₀) (by
      rw [hr₀, Branch.vec]
      module)
    refine ⟨h1, List.mem_append_left _
      (List.mem_map.2 ⟨(otherEnd y, .node x a tx B), hnew _ ?_, h2.symm⟩)⟩
    simp [Branch.parts]

/-- **The change of the root.** A node at the root edge is exchanged for a class at either of
the two other roots next to it, in the same chart. -/
theorem IsFrame.exists_reroot {T₁ T₂ : List (Tree E)} {c : Tree E}
    (hF : IsFrame Γ L (T₁ ++ c :: T₂) N) {p₁ p₂ : E × Bool} {t₁ t₂ : Branch E}
    (hc : c.left = .node p₁ p₂ t₁ t₂) :
    (∃ T', IsFrame Γ L T' N ∧
      (∀ v ∈ classes L (T₁ ++ c :: T₂), v ≠ c.left.vec → v ∈ classes L T') ∧
      (Branch.node p₂ (otherEnd c.root) t₂ c.right).vec ∈ classes L T') ∧
    ∃ T', IsFrame Γ L T' N ∧
      (∀ v ∈ classes L (T₁ ++ c :: T₂), v ≠ c.left.vec → v ∈ classes L T') ∧
      (Branch.node (otherEnd c.root) p₁ c.right t₁).vec ∈ classes L T' := by
  obtain ⟨ho, hl, hr, bl, br, hD⟩ := hF.tree c (by simp)
  rw [hc] at hl bl
  obtain ⟨⟨e1, e2, e3⟩, g1, g2⟩ := hl
  obtain ⟨⟨o1, o2⟩, b1, b2⟩ := bl
  have hor : (otherEnd c.root).1 = c.root.1 := rfl
  have main : ∀ c' : Tree E, IsOffBands L c'.root.1 → c'.left.Hangs Γ c'.root →
      c'.right.Hangs Γ (otherEnd c'.root) → c'.left.OnBands L → c'.right.OnBands L →
      c'.outer = c.outer → List.Perm c'.edges c.edges →
      (∀ p ∈ c.parts, p.2.vec = c.left.vec ∨ p ∈ c'.parts) →
      IsFrame Γ L (T₁ ++ c' :: T₂) N ∧ (∀ p ∈ c'.parts, p.2.vec ∈ classes L (T₁ ++ c' :: T₂)) ∧
        ∀ v ∈ classes L (T₁ ++ c :: T₂), v ≠ c.left.vec → v ∈ classes L (T₁ ++ c' :: T₂) := by
    intro c' h0 h1 h2 h3 h4 houter hedge hparts
    have hmem : ∀ e, (∃ x ∈ T₁ ++ c' :: T₂, e ∈ x.edges) ↔ ∃ x ∈ T₁ ++ c :: T₂, e ∈ x.edges :=
      fun e => by simp [hedge.mem_iff, or_and_right, exists_or]
    refine ⟨⟨hF.bands, fun x hx => ?_, ?_, fun e he => ?_, fun C hC x hx e he => ?_⟩,
      fun p hp => List.mem_append_left _ (List.mem_map.2 ⟨p, mem_parts.2 ⟨c', by simp, hp⟩, rfl⟩),
      fun v hv hne => ?_⟩
    · rcases (by simpa using hx : x ∈ T₁ ∨ x = c' ∨ x ∈ T₂) with h | rfl | h
      exacts [hF.tree x (by simp [h]), ⟨h0, h1, h2, h3, h4, houter ▸ hD⟩, hF.tree x (by simp [h])]
    · refine (List.Perm.nodup_iff ?_).2 hF.nodup
      simp only [List.flatMap_append, List.flatMap_cons]
      exact (hedge.append_right _).append_left _
    · rw [hmem]
      exact hF.cover e he
    · obtain ⟨y, hy, he⟩ := (hmem e).1 ⟨x, hx, he⟩
      exact hF.apart C hC y hy e he
    · rcases List.mem_append.1 hv with hv | hv
      swap
      · exact List.mem_append_right _ hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      obtain ⟨x, hx, hpx⟩ := mem_parts.1 hp
      rcases (by simpa using hx : x ∈ T₁ ∨ x = c ∨ x ∈ T₂) with h | rfl | h
      · exact List.mem_append_left _ (List.mem_map.2 ⟨p, mem_parts.2 ⟨x, by simp [h], hpx⟩, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2
          ⟨p, mem_parts.2 ⟨c', by simp, (hparts p hpx).resolve_left hne⟩, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨p, mem_parts.2 ⟨x, by simp [h], hpx⟩, rfl⟩)
  constructor
  · obtain ⟨h, hnew, hold⟩ := main ⟨p₁, t₁, .node p₂ (otherEnd c.root) t₂ c.right⟩ o1 g1
      ⟨⟨by rw [otherEnd_otherEnd_eq]; exact e2, e3, by rw [otherEnd_otherEnd_eq]; exact e1⟩, g2, hr⟩
      b1 ⟨⟨o2, ho⟩, b2, br⟩ (by simp only [Tree.outer, hc, Branch.vec, hor]; module)
      (List.perm_iff_count.2 fun e => by
        simp only [Tree.edges, hc, Branch.stems, List.count_cons, List.count_append, hor]; omega)
      fun p hp => by
        simp only [Tree.parts, hc, Branch.parts, List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with (rfl | h | h) | h
        exacts [Or.inl rfl, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inl h))),
          Or.inr (Or.inr (Or.inr (Or.inr h)))]
    exact ⟨_, h, hold, hnew (otherEnd p₁, _) (by simp [Tree.parts, Branch.parts])⟩
  · obtain ⟨h, hnew, hold⟩ := main ⟨p₂, t₂, .node (otherEnd c.root) p₁ c.right t₁⟩ o2 g2
      ⟨⟨by rw [otherEnd_otherEnd_eq]; exact e3, e1, by rw [otherEnd_otherEnd_eq]; exact e2⟩, hr, g1⟩
      b2 ⟨⟨ho, o1⟩, br, b1⟩ (by simp only [Tree.outer, hc, Branch.vec, hor]; module)
      (List.perm_iff_count.2 fun e => by
        simp only [Tree.edges, hc, Branch.stems, List.count_cons, List.count_append, hor]; omega)
      fun p hp => by
        simp only [Tree.parts, hc, Branch.parts, List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with (rfl | h | h) | h
        exacts [Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr h))), Or.inr (Or.inl h),
          Or.inr (Or.inr (Or.inr (Or.inl h)))]
    exact ⟨_, h, hold, hnew (otherEnd p₂, _) (by simp [Tree.parts, Branch.parts])⟩

end ConjectureProofs.FGDuality.Cut

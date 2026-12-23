import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Compat
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Flip
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Node

/-!
# The values of the classes and of the degree vectors

At a node every class takes one value on the children, not less than above them, and the same one
above them unless it is the class of the node. The vectors of the degrees have no shear and one
value at the three edges of each node. Such vectors are balanced on the branches of a frame.

## Main results

* `IsFrame.nested`: a node is below a part or apart from it.
* `IsFrame.class_values`, `IsFrame.degree_values`: the values at nodes and bands.
* `IsFrame.balanced_of`: balanced vectors from these values.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

/-- The vector of two branches at the ends of an edge has no shear. -/
theorem shear_outer [Fintype E] {d : E × Bool} {l r : Branch E} (hl : l.Hangs Γ d)
    (hr : r.Hangs Γ (otherEnd d)) :
    shear Γ ((2 : ℤ) • Pi.single d.1 1 + l.vec + r.vec) = 0 := by
  have h₁ := headEnd_eq_tie hl
  have h₂ := headEnd_eq_tie hr
  rw [otherEnd_otherEnd_eq] at h₂
  rw [shear_add, shear_add, shear_smul, shear_single, shear_vec hl, shear_vec hr, ← h₁, ← h₂]
  module

namespace IsFrame

variable {T : List (Tree E)} {N : (E → ℤ) → Prop}

/-- The edges of a node are edges of its tree. -/
theorem node_edges (hF : IsFrame Γ L T N) {c : Tree E} (hc : c ∈ T) {q x y : E × Bool}
    {tx ty : Branch E} (h : (q, Branch.node x y tx ty) ∈ c.parts) :
    q.1 ∈ c.edges ∧ x.1 ∈ c.edges ∧ y.1 ∈ c.edges := by
  obtain ⟨-, hl, hr, hL, hR, -⟩ := hF.tree c hc
  simp only [Tree.edges, List.mem_cons, List.mem_append]
  rcases List.mem_append.1 h with h | h
  · obtain ⟨h0, h1, h2⟩ := Branch.node_spec hl hL h
    exact ⟨h0.elim (fun e => Or.inl (congrArg Prod.fst e)) (Or.inr ∘ Or.inl),
      Or.inr (Or.inl h1), Or.inr (Or.inl h2)⟩
  · obtain ⟨h0, h1, h2⟩ := Branch.node_spec hr hR h
    exact ⟨h0.elim (fun e => Or.inl ((congrArg Prod.fst e).trans rfl)) (Or.inr ∘ Or.inr),
      Or.inr (Or.inr h1), Or.inr (Or.inr h2)⟩

/-- **A node is a part, below it or apart from it.** -/
theorem nested (hF : IsFrame Γ L T N) {f : E × Bool} {s : Branch E} (hs : (f, s) ∈ parts T)
    {q x y : E × Bool} {tx ty : Branch E} (hq : (q, Branch.node x y tx ty) ∈ parts T) :
    (f, s) = (q, Branch.node x y tx ty) ∨
      (q.1 ∈ s.stems ∧ x.1 ∈ s.stems ∧ y.1 ∈ s.stems) ∨
      (q.1 ∉ s.stems ∧ x.1 ∉ s.stems ∧ y.1 ∉ s.stems) := by
  obtain ⟨T₁, T₂, c, hF', hq', hparts⟩ := hF.exists_tree_of_mem_parts hq
  obtain ⟨hqH, hqL, -, hqn⟩ := hF'.spec_of_mem_left hq'
  obtain ⟨-, hl, hr, bl, br, -⟩ := hF'.tree c (by simp)
  have hn := List.nodup_flatMap.1 hF'.nodup
  obtain ⟨d, hd, hsd⟩ := mem_parts.1 ((hparts _).2 hs)
  by_cases hdc : d = c
  · subst hdc
    have hcn := hn.1 d hd
    simp only [Tree.edges, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hcn
    obtain ⟨⟨r1, r2⟩, n1, -, dis⟩ := hcn
    obtain ⟨h0, hx, hy⟩ := Branch.node_spec hl bl hq'
    rcases List.mem_append.1 hsd with hsd | hsd
    · rcases Branch.parts_cases (List.nodup_cons.2 ⟨r1, n1⟩) hl bl hq' hsd with h | h | h
      · rw [Branch.parts, List.mem_cons, List.mem_append] at h
        obtain ⟨-, g1, g2⟩ := hqH
        obtain ⟨-, l1, l2⟩ := hqL
        simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
          List.nodup_append] at hqn
        obtain ⟨⟨-, -, q1, q2⟩, ⟨-, x1, x2⟩, ⟨y1, y2⟩, -⟩ := hqn
        rcases h with h | h | h
        · exact Or.inl h
        · have h := (Branch.part_spec g1 l1 h).2.2.1.subset
          exact Or.inr (Or.inr ⟨fun e => q1 (h e), fun e => x1 (h e), fun e => y1 (h e)⟩)
        · have h := (Branch.part_spec g2 l2 h).2.2.1.subset
          exact Or.inr (Or.inr ⟨fun e => q2 (h e), fun e => x2 (h e), fun e => y2 (h e)⟩)
      · exact Or.inr (Or.inl ⟨h _ List.mem_cons_self, h _ (by simp [Branch.stems]),
          h _ (by simp [Branch.stems])⟩)
      · exact Or.inr (Or.inr ⟨h _ List.mem_cons_self, h _ (by simp [Branch.stems]),
          h _ (by simp [Branch.stems])⟩)
    · have h := (Branch.part_spec hr br hsd).2.2.1.subset
      exact Or.inr (Or.inr ⟨fun e => h0.elim (fun e' => r2 ((congrArg Prod.fst e' :) ▸ h e))
        fun h' => dis _ h' _ (h e) rfl, fun e => dis _ hx _ (h e) rfl,
        fun e => dis _ hy _ (h e) rfl⟩)
  · have : Std.Symm (Function.onFun List.Disjoint (Tree.edges (E := E))) :=
      ⟨fun _ _ h => h.symm⟩
    have hc : c ∈ T₁ ++ c :: T₂ := by simp
    obtain ⟨-, hl', hr', bl', br', -⟩ := hF'.tree d hd
    have hdis : ∀ e ∈ c.edges, e ∉ s.stems := fun e he h => by
      refine hn.2.forall hd hc hdc ?_ he
      simp only [Tree.edges, List.mem_cons, List.mem_append]
      rcases List.mem_append.1 hsd with hs | hs
      · exact Or.inr (Or.inl ((Branch.part_spec hl' bl' hs).2.2.1.subset h))
      · exact Or.inr (Or.inr ((Branch.part_spec hr' br' hs).2.2.1.subset h))
    obtain ⟨m0, m1, m2⟩ := hF'.node_edges hc (List.mem_append_left _ hq')
    exact Or.inr (Or.inr ⟨hdis _ m0, hdis _ m1, hdis _ m2⟩)

/-- The band classes and the classes of the parts take one value on the two edges of a band. -/
theorem band_values (hF : IsFrame Γ L T N) {v : E → ℤ} (hv : v ∈ classes L T) {p : E × E}
    (hp : p ∈ L) : v p.1 = v p.2 := by
  rcases hF.classes_cases hv with ⟨q, x, y, tx, ty, hs, rfl⟩ | ⟨p', hp', rfl⟩
  · exact (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands (hF.part hs).2.1 hp).1
  by_cases h : p = p'
  · subst h
    have := (hF.bands.2 p hp).ne
    simp [bandClass, this, this.symm]
  · have n : ∀ {i j : E}, (i = p.1 ∨ i = p.2) → (j = p'.1 ∨ j = p'.2) → i ≠ j := fun hi hj e =>
      h (hF.bands.eq_of_mem hp hp' (by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [e]))
    simp [bandClass, n (Or.inl rfl) (Or.inl rfl), n (Or.inl rfl) (Or.inr rfl),
      n (Or.inr rfl) (Or.inl rfl), n (Or.inr rfl) (Or.inr rfl)]

/-- **The values of a class at a node.** -/
theorem class_values (hF : IsFrame Γ L T N) {v : E → ℤ} (hv : v ∈ classes L T) {q x y : E × Bool}
    {tx ty : Branch E} (hq : (q, Branch.node x y tx ty) ∈ parts T) :
    v x.1 = v y.1 ∧ v q.1 ≤ v x.1 ∧
      (v ≠ (Branch.node x y tx ty).vec → v q.1 = v x.1) := by
  obtain ⟨-, ⟨⟨ox, oy⟩, -⟩, oq⟩ := hF.part hq
  rcases hF.classes_cases hv with ⟨f, a, b, A, B, hs, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨-, hb, -⟩ := hF.part hs
    have hn := (List.nodup_cons.1 (hF.nodup_part hs))
    rcases hF.nested hs hq with e | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · simp only [Prod.mk.injEq, Branch.node.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      rw [vec_eq_zero hb oq hn.1, vec_eq_two hb hn.2 (by simp [Branch.stems]),
        vec_eq_two hb hn.2 (by simp [Branch.stems])]
      exact ⟨rfl, by decide, fun h => absurd rfl h⟩
    · rw [vec_eq_two hb hn.2 h0, vec_eq_two hb hn.2 h1, vec_eq_two hb hn.2 h2]
      exact ⟨rfl, le_rfl, fun _ => rfl⟩
    · rw [vec_eq_zero hb oq h0, vec_eq_zero hb ox h1, vec_eq_zero hb oy h2]
      exact ⟨rfl, le_rfl, fun _ => rfl⟩
  · simp [bandClass, oq p hp, ox p hp, oy p hp]

/-- The shear of a class at the first edge of a band is not positive. -/
theorem shear_class_nonpos [Fintype E] (hF : IsFrame Γ L T N) {v : E → ℤ}
    (hv : v ∈ classes L T) {p : E × E} (hp : p ∈ L) : shear Γ v p.1 ≤ 0 := by
  rcases hF.classes_cases hv with ⟨q, x, y, tx, ty, hs, rfl⟩ | ⟨p', hp', rfl⟩
  · obtain ⟨hh, ⟨⟨ox, oy⟩, -⟩, -⟩ := hF.part hs
    rw [shear_vec hh]
    simp [tie, Ne.symm (ox p hp).1, Ne.symm (oy p hp).1]
  rw [(hF.bands.2 p' hp').shear_bandClass_eq_sub]
  by_cases h : p = p'
  · subst h
    simp [(hF.bands.2 p hp).ne]
  · have n : ∀ {j : E}, (j = p'.1 ∨ j = p'.2) → p.1 ≠ j := fun hj e =>
      h (hF.bands.eq_of_mem hp hp' (by rcases hj with rfl | rfl <;> simp [e]))
    simp [n (Or.inl rfl), n (Or.inr rfl)]

/-- **The vectors of the degrees.** They have no shear and one value on each band and at each
node. -/
theorem degree_values [Fintype E] (hF : IsFrame Γ L T N) :
    IsFrame Γ L T fun v => N v ∧ shear Γ v = 0 ∧ (∀ p ∈ L, v p.1 = v p.2) ∧
      ∀ (q x y : E × Bool) (tx ty : Branch E), (q, Branch.node x y tx ty) ∈ parts T →
        v x.1 = v y.1 ∧ v q.1 = v x.1 := by
  have hn := List.nodup_flatMap.1 hF.nodup
  -- the values of a vector supported on the edges of a fixed component and on the bands
  have fixedNode : ∀ {C : Set E}, FixedComponent Γ L N C → ∀ {v : E → ℤ},
      (∀ e, IsOffBands L e → e ∉ C → v e = 0) → ∀ (q x y : E × Bool) (tx ty : Branch E),
        (q, Branch.node x y tx ty) ∈ parts T → v x.1 = v y.1 ∧ v q.1 = v x.1 := by
    intro C hC v hv q x y tx ty hq
    obtain ⟨-, ⟨⟨ox, oy⟩, -⟩, oq⟩ := hF.part hq
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨m0, m1, m2⟩ := hF.node_edges hc hq
    rw [hv _ oq (hF.apart C hC c hc _ m0), hv _ ox (hF.apart C hC c hc _ m1),
      hv _ oy (hF.apart C hC c hc _ m2)]
    exact ⟨rfl, rfl⟩
  have bandEq : ∀ {p p' : E × E}, p ∈ L → p' ∈ L →
      bandClass p'.1 p'.2 p.1 = bandClass p'.1 p'.2 p.2 := fun hp hp' =>
    hF.band_values (List.mem_append_right _ (List.mem_map.2 ⟨_, hp', rfl⟩)) hp
  refine ⟨hF.bands, fun c hc => ?_, hF.nodup, fun e he => ?_,
    fun C _ c hc e he h => ?_⟩
  · obtain ⟨hroot, hl, hr, hL, hR, hout⟩ := hF.tree c hc
    refine ⟨hroot, hl, hr, hL, hR, hout, shear_outer hl hr, fun p hp => ?_,
      fun q x y tx ty hq => ?_⟩
    · simp [Tree.outer, Ne.symm (hroot p hp).1, Ne.symm (hroot p hp).2,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands hL hp).1,
        (point_band (κ := fun _ => 0) (s := fun _ => 0) hF.bands hR hp).1]
    · obtain ⟨-, ⟨⟨ox, oy⟩, -⟩, oq⟩ := hF.part hq
      obtain ⟨c', hc', hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨m0, m1, m2⟩ := hF.node_edges hc' hq
      have hcn := hn.1 c hc
      simp only [Tree.edges, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hcn
      obtain ⟨⟨r1, r2⟩, n1, n2, dis⟩ := hcn
      have val : ∀ {e : E}, IsOffBands L e →
          (e ∈ c.edges → c.outer e = 2) ∧ (e ∉ c.edges → c.outer e = 0) := fun {e} oe => by
        simp only [Tree.edges, Tree.outer, List.mem_cons, List.mem_append, not_or, Pi.add_apply,
          Pi.smul_apply]
        refine ⟨fun h => ?_, fun ⟨h0, h1, h2⟩ => ?_⟩
        · rcases h with rfl | h | h
          · simp [vec_eq_zero hL oe r1, vec_eq_zero hR oe r2]
          · have : e ≠ c.root.1 := fun e' => r1 (e' ▸ h)
            simp [this, vec_eq_two hL n1 h,
              vec_eq_zero hR oe fun h' => dis _ h _ h' rfl]
          · have : e ≠ c.root.1 := fun e' => r2 (e' ▸ h)
            simp [this, vec_eq_two hR n2 h,
              vec_eq_zero hL oe fun h' => dis _ h' _ h rfl]
        · simp [h0, vec_eq_zero hL oe h1, vec_eq_zero hR oe h2]
      by_cases hne : c = c'
      · subst hne
        rw [(val oq).1 m0, (val ox).1 m1, (val oy).1 m2]
        exact ⟨rfl, rfl⟩
      · have : Std.Symm (Function.onFun List.Disjoint (Tree.edges (E := E))) :=
          ⟨fun _ _ h => h.symm⟩
        have hd := hn.2.forall hc' hc (Ne.symm hne)
        rw [(val oq).2 (hd m0), (val ox).2 (hd m1), (val oy).2 (hd m2)]
        exact ⟨rfl, rfl⟩
  · refine (hF.cover e he).imp_right fun ⟨C, hC, heC⟩ => ⟨C, ?_, heC⟩
    have node := @fixedNode C hC
    cases hC with
    | @hole d z a b g hd hy ht hLt ht' hℓ hD =>
      have s1 : shear Γ (Pi.single z.1 1) = 0 := by
        simpa [Branch.vec, tie] using shear_vec ht'
      have s2 : shear Γ ((2 : ℤ) • Pi.single d.1 1 + bandClass b.1 a.1) = 0 := by
        have := shear_outer ht ht'
        simp only [Branch.vec, shear_add, s1, add_zero] at this
        rw [← this, bandClass_comm, bandClass, shear_add, shear_add]
      refine .hole hd hy ht hLt ht' ⟨hℓ, s1, fun p hp => ?_, node fun e _ h => ?_⟩
        ⟨hD, s2, fun p hp => ?_, node fun e oe h => ?_⟩
      · simp [Ne.symm (hy p hp).1, Ne.symm (hy p hp).2]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        simp [h.2]
      · simp [Ne.symm (hd p hp).1, Ne.symm (hd p hp).2, bandEq hp hLt]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        simp [h.1, bandClass, (oe _ hLt).1, (oe _ hLt).2]
    | @pants d z z' hd hy hy' ht ht' hℓ hℓ' hD =>
      have s1 : shear Γ (Pi.single z.1 1) = 0 := by simpa [Branch.vec, tie] using shear_vec ht
      have s2 : shear Γ (Pi.single z'.1 1) = 0 := by simpa [Branch.vec, tie] using shear_vec ht'
      refine .pants hd hy hy' ht ht' ⟨hℓ, s1, fun p hp => ?_, node fun e _ h => ?_⟩
        ⟨hℓ', s2, fun p hp => ?_, node fun e _ h => ?_⟩
        ⟨hD, shear_outer ht ht', fun p hp => ?_, node fun e _ h => ?_⟩
      · simp [Ne.symm (hy p hp).1, Ne.symm (hy p hp).2]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        simp [h.2.1]
      · simp [Ne.symm (hy' p hp).1, Ne.symm (hy' p hp).2]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        simp [h.2.2]
      · simp [Ne.symm (hd p hp).1, Ne.symm (hd p hp).2, Ne.symm (hy p hp).1,
          Ne.symm (hy p hp).2, Ne.symm (hy' p hp).1, Ne.symm (hy' p hp).2]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        simp [h.1, h.2.1, h.2.2]
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hF.tree c hc
    exact fixedComponent_apart h1 h2 h3 h4 h5 (hn.1 c hc) ‹_› he h

/-- **Balanced branches.** -/
theorem balanced_of [Fintype E] (hF : IsFrame Γ L T N) {f : E × Bool} {t : Branch E}
    (ht : (f, t) ∈ parts T) {v : E → ℤ}
    (hnode : ∀ (q x y : E × Bool) (tx ty : Branch E), (q, Branch.node x y tx ty) ∈ t.parts f →
      v x.1 = v y.1 ∧ v q.1 ≤ v x.1)
    (hband : ∀ p ∈ L, v p.1 = v p.2) (hshear : ∀ p ∈ L, shear Γ v p.1 ≤ 0) :
    t.Balanced v f := by
  induction t generalizing f with
  | loop l => trivial
  | band a b h =>
    obtain ⟨⟨e1, e2, e3, e4, e5⟩, hb, -⟩ := hF.part ht
    have hB := hF.bands.2 _ hb
    refine ⟨(hband _ hb).symm, ?_⟩
    have hs := hshear _ hb
    rw [(hB.shear_eq v).2] at hs
    have r1 : Γ.rot (Γ.rot a) = otherEnd f := by rw [e2, e3]
    have r2 : Γ.rot (Γ.rot (otherEnd a)) = h := by rw [e4, e5]
    obtain ⟨k, i⟩ := a
    rw [show otherEnd ((k, i) : E × Bool) = (k, !i) from rfl] at r2
    have hd : (otherEnd f).1 = f.1 := rfl
    cases i <;> simp only [Bool.not_false, Bool.not_true] at r2 <;>
      simp [beforeEnds, pairing_add_right, pairing_single, r1, r2, hd] at hs ⊢ <;> omega
  | node x y tx ty ihx ihy =>
    obtain ⟨hx, hy⟩ := hF.children_mem_parts ht
    refine ⟨hnode f x y tx ty List.mem_cons_self,
      ihx hx fun q a b A B h => hnode q a b A B
        (List.mem_cons_of_mem _ (List.mem_append_left _ h)),
      ihy hy fun q a b A B h => hnode q a b A B
        (List.mem_cons_of_mem _ (List.mem_append_right _ h))⟩

end IsFrame

end ConjectureProofs.FGDuality.Cut

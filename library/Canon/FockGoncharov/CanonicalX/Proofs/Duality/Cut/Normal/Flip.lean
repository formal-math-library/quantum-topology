import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Chart

/-!
# Local changes of a band chart

A flip inside a tree of a band chart gives a band chart with the same bands, and so does any
change of a few vertices after which each of them has a single free end.

## Main results

* `IsVertex.flip`: the vertices after a flip.
* `IsBandChart.flip`: a flip inside a tree.
* `IsBandChart.of_local`: a chart changed at a few vertices.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {B : Finset E}

/-- An end away from the two vertices of an edge. -/
theorem outside_of_isVertex {a p q r s x : E × Bool} (h₁ : IsVertex Γ a p q)
    (h₂ : IsVertex Γ (otherEnd a) r s) (ha : x ≠ a) (hp : x ≠ p) (hq : x ≠ q)
    (hoa : x ≠ otherEnd a) (hr : x ≠ r) (hs : x ≠ s) : Outside Γ a x :=
  ⟨fun h => by rcases h₁.of_sameVertex h with e | e | e <;> contradiction,
    fun h => by rcases h₂.of_sameVertex h with e | e | e <;> contradiction⟩

/-- An edge with both ends at one vertex is a loop. -/
theorem isLoop_of_sameVertex {z : E × Bool} (h : SameVertex Γ z (otherEnd z)) : Γ.IsLoop z.1 :=
  (Reversal.isLoop_iff_rot Γ z).2 (by
    rcases h with e | e | e
    · exact absurd e (otherEnd_ne z)
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, Γ.rot_rot_rot]))

variable [DecidableEq E]

/-- The two new vertices of a flip. -/
theorem IsVertex.flip {a p q r s : E × Bool} (h₁ : IsVertex Γ a p q)
    (h₂ : IsVertex Γ (otherEnd a) r s) (hk : ¬ Γ.IsLoop a.1) :
    IsVertex (Γ.flip a.1) a q r ∧ IsVertex (Γ.flip a.1) (otherEnd a) s p := by
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  refine ⟨⟨((flip_vertices Γ _ rfl hk).1).1, ((flip_vertices Γ _ rfl hk).1).2.1⟩, ?_⟩
  obtain ⟨g1, g2, -⟩ : (Γ.flip a.1).rot _ = _ ∧ (Γ.flip a.1).rot _ = _ ∧
    (Γ.flip a.1).rot _ = _ := (flip_vertices Γ _ (u := otherEnd a) rfl hk).1
  rw [otherEnd_otherEnd_eq] at g2
  exact ⟨g1, g2⟩

/-- A vertex away from a flip. -/
theorem IsVertex.flip_outside {a x y z : E × Bool} (h : IsVertex Γ x y z) (ho : Outside Γ a x) :
    IsVertex (Γ.flip a.1) x y z :=
  ⟨ho.flip_rot.trans h.1, (ho.of_sameVertex (Or.inr (Or.inl h.1.symm))).flip_rot.trans h.2⟩

omit [DecidableEq E] in
/-- A turn at an untouched vertex is the turn before the change. -/
theorem turn_iff_of_rot_eq {Γ' : TrivalentRibbonGraph E} {d d' : E × Bool}
    (he : ∀ z, SameVertex Γ (otherEnd d) z → Γ'.rot z = Γ.rot z)
    (ht : d' = Γ'.left d ∨ d' = Γ'.right d) : d' = Γ.left d ∨ d' = Γ.right d := by
  have h0 := he _ (SameVertex.refl Γ _)
  have h1 := he _ (Or.inr (Or.inl rfl))
  obtain ⟨hs, hne⟩ := sameVertex_of_turn ht
  refine turn_of_sameVertex ?_ hne
  rcases hs with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl (by rw [e, h0]))
  · exact Or.inr (Or.inr (by rw [e, h0, h1]))

/-- A flip next to free edges only does not change the loops. -/
theorem isLoop_flip_iff (hc : IsBandChart Γ B) {a p q r s : E × Bool} (h₁ : IsVertex Γ a p q)
    (h₂ : IsVertex Γ (otherEnd a) r s) (ha : IsTreeEdge Γ B a.1) (hp : IsTreeEdge Γ B p.1)
    (hq : IsTreeEdge Γ B q.1) (hr : IsTreeEdge Γ B r.1) (hs : IsTreeEdge Γ B s.1) (l : E) :
    (Γ.flip a.1).IsLoop l ↔ Γ.IsLoop l := by
  have haway : LoopsAway Γ a.1 := by
    obtain ⟨k, c⟩ := a
    refine ⟨ha.1, fun b => ?_⟩
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl⟩ := h₂
    cases b <;> cases c <;> first | exact ⟨hp.1, hq.1⟩ | exact ⟨hr.1, hs.1⟩
  refine ⟨fun hl => ?_, haway.isLoop_flip⟩
  by_contra hn
  by_cases hla : l = a.1
  · subst hla
    exact not_isLoop_flip Γ _ ha.1 hl
  obtain ⟨h, hh⟩ := hc.exists_height
  obtain ⟨na1, -, na3⟩ := h₁.ne
  obtain ⟨nb1, -, nb3⟩ := h₂.ne
  have six : ∀ b, ((l, b) = p ∨ (l, b) = q) ∨ ((l, b) = r ∨ (l, b) = s) := fun b => by
    by_contra hcon
    simp only [not_or] at hcon
    exact (outside_of_isVertex h₁ h₂ (fun e => hla (congrArg Prod.fst e)) hcon.1.1 hcon.1.2
      (fun e => hla (congrArg Prod.fst e)) hcon.2.1 hcon.2.2).not_isLoop_flip (d := (l, b)) hn hl
  have hN : ∀ y, y = p ∨ y = q → y ≠ a ∧ SameVertex Γ a y ∧ IsTreeEdge Γ B y.1 := by
    rintro y (rfl | rfl)
    · exact ⟨na1.symm, Or.inr (Or.inl h₁.1.symm), hp⟩
    · exact ⟨na3, Or.inr (Or.inr (by rw [h₁.1, h₁.2])), hq⟩
  have hM : ∀ y, y = r ∨ y = s → y ≠ otherEnd a ∧ SameVertex Γ (otherEnd a) y := by
    rintro y (rfl | rfl)
    · exact ⟨nb1.symm, Or.inr (Or.inl h₂.1.symm)⟩
    · exact ⟨nb3, Or.inr (Or.inr (by rw [h₂.1, h₂.2]))⟩
  have same : ∀ b, ¬ SameVertex Γ (l, b) (l, !b) := by
    intro b hv
    refine hn ?_
    rcases hv with e | e | e
    · exact absurd (congrArg Prod.snd e) (by simp)
    · cases b
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · have e' : Γ.rot (l, !b) = (l, b) := by rw [e, Γ.rot_rot_rot]
      cases b
      · exact Or.inr e'
      · exact Or.inl e'
  have split : ∀ b, ((l, b) = p ∨ (l, b) = q) → ((l, !b) = r ∨ (l, !b) = s) → False := by
    intro b hy hz
    obtain ⟨nya, hay, hfy⟩ := hN _ hy
    obtain ⟨nza, haz⟩ := hM _ hz
    have s1 : Γ.left (otherEnd a) = (l, b) ∨ Γ.right (otherEnd a) = (l, b) :=
      (turn_of_sameVertex (d := otherEnd a) (by rwa [otherEnd_otherEnd_eq])
        (by rwa [otherEnd_otherEnd_eq])).imp Eq.symm Eq.symm
    have hfa : IsTreeEdge Γ B (otherEnd a).1 := ha
    have t1 := hh _ _ hfa hfy (s1.imp Eq.symm Eq.symm)
    have s2 : otherEnd a = Γ.left (l, b) ∨ otherEnd a = Γ.right (l, b) := by
      have eo : otherEnd ((l, b) : E × Bool) = (l, !b) := rfl
      exact turn_of_sameVertex (eo ▸ haz.symm) (eo ▸ nza.symm)
    have t2 := hh _ _ hfy hfa s2
    omega
  rcases six false with h0 | h0 <;> rcases six true with h1 | h1
  · exact same false ((hN _ h0).2.1.symm.trans (hN _ h1).2.1)
  · exact split false h0 h1
  · exact split true h1 h0
  · exact same false ((hM _ h0).2.symm.trans (hM _ h1).2)

/-- **A flip inside a tree gives a band chart with the same bands.** -/
theorem IsBandChart.flip (hc : IsBandChart Γ B) {a p q r s : E × Bool} (h₁ : IsVertex Γ a p q)
    (h₂ : IsVertex Γ (otherEnd a) r s) (ha : IsTreeEdge Γ B a.1) (hp : IsTreeEdge Γ B p.1)
    (hq : IsTreeEdge Γ B q.1) (hr : IsTreeEdge Γ B r.1) (hs : IsTreeEdge Γ B s.1) :
    IsBandChart (Γ.flip a.1) B ∧ ∀ e, IsTreeEdge (Γ.flip a.1) B e ↔ IsTreeEdge Γ B e := by
  have hloop := isLoop_flip_iff hc h₁ h₂ ha hp hq hr hs
  have hfree : ∀ e, IsTreeEdge (Γ.flip a.1) B e ↔ IsTreeEdge Γ B e := fun e =>
    and_congr_left' (not_congr (hloop e))
  obtain ⟨g₁, g₂⟩ := h₁.flip h₂ ha.1
  -- bands avoid the two vertices
  have band_out : ∀ x : E × Bool, x.1 ∈ B → Outside Γ a x := fun x hx =>
    outside_of_isVertex h₁ h₂ (fun e => ha.2 (e ▸ hx)) (fun e => hp.2 (e ▸ hx))
      (fun e => hq.2 (e ▸ hx)) (fun e => ha.2 (by rw [e] at hx; exact hx))
      (fun e => hr.2 (e ▸ hx)) (fun e => hs.2 (e ▸ hx))
  refine ⟨⟨fun e he => ?_, fun x hx hrx => ?_, ?_⟩, hfree⟩
  · obtain ⟨e', he', hb⟩ := hc.band e he
    have carry : ∀ u v, v ∈ B → IsBand Γ u v → IsBand (Γ.flip a.1) u v := fun u v hv huv =>
      ⟨fun hl => huv.not_isLoop ((hloop v).1 hl),
        fun i => by rw [(band_out (v, i) hv).flip_rot]; exact huv.rot_fst i⟩
    exact ⟨e', he', hb.imp (carry _ _ he') (carry _ _ he)⟩
  · rw [(band_out x hx).flip_rot] at hrx ⊢
    rw [(band_out _ hrx).flip_rot]
    exact hc.free_leg x hx hrx
  · obtain ⟨h, hh⟩ := hc.exists_height
    set H : E × Bool → ℕ := fun d => if d = a then 2 * max (h s) (h p) + 1
      else if d = otherEnd a then 2 * max (h q) (h r) + 1 else 2 * h d with hH
    have Ha : H a = 2 * max (h s) (h p) + 1 := by simp [hH]
    have Hoa : H (otherEnd a) = 2 * max (h q) (h r) + 1 := by simp [hH, otherEnd_ne]
    have Hother : ∀ d, d ≠ a → d ≠ otherEnd a → H d = 2 * h d := fun d e e' => by simp [hH, e, e']
    refine ⟨H, fun d d' hd hd' ht => ?_⟩
    rw [hfree] at hd hd'
    by_cases hout : Outside Γ a (otherEnd d)
    · have ht' := turn_iff_of_rot_eq (fun z hz => (hout.of_sameVertex hz).flip_rot) ht
      have hne : ∀ y, SameVertex Γ (otherEnd d) y → y ≠ a ∧ y ≠ otherEnd a := fun y hy =>
        ⟨fun e => (hout.of_sameVertex hy).1 (e ▸ SameVertex.refl Γ a),
          fun e => (hout.of_sameVertex hy).2 (e ▸ SameVertex.refl Γ _)⟩
      obtain ⟨n1, n2⟩ := hne _ (SameVertex.refl Γ _)
      obtain ⟨m1, m2⟩ := hne _ (sameVertex_of_turn ht').1
      rw [Hother d (fun e => n2 (e ▸ rfl)) (fun e => n1 (by rw [e, otherEnd_otherEnd_eq])),
        Hother d' m1 m2]
      have := hh d d' hd hd' ht'
      omega
    -- the turns of the old graph used below
    have step : ∀ y z : E × Bool, SameVertex Γ y z → z ≠ y → IsTreeEdge Γ B y.1 →
        IsTreeEdge Γ B z.1 → h z < h (otherEnd y) := fun y z hv hne hy hz =>
      hh _ _ hy hz
        (turn_of_sameVertex (by rwa [otherEnd_otherEnd_eq]) (by rwa [otherEnd_otherEnd_eq]))
    obtain ⟨nap, npq, nqa⟩ := h₁.ne
    obtain ⟨nbr, nrs, nsb⟩ := h₂.ne
    have sp : SameVertex Γ a p := Or.inr (Or.inl h₁.1.symm)
    have sq : SameVertex Γ a q := Or.inr (Or.inr (by rw [h₁.1, h₁.2]))
    have sr : SameVertex Γ (otherEnd a) r := Or.inr (Or.inl h₂.1.symm)
    have ss : SameVertex Γ (otherEnd a) s := Or.inr (Or.inr (by rw [h₂.1, h₂.2]))
    have hoa : IsTreeEdge Γ B (otherEnd a).1 := ha
    have A1 := step p q (sp.symm.trans sq) npq.symm hp hq
    have A2 := step q p (sq.symm.trans sp) npq hq hp
    have A3 := step p a sp.symm nap hp ha
    have A4 := step q a sq.symm nqa.symm hq ha
    have A5 := step r s (sr.symm.trans ss) nrs.symm hr hs
    have A6 := step s r (ss.symm.trans sr) nrs hs hr
    have A7 := step r (otherEnd a) sr.symm nbr hr hoa
    have A8 := step s (otherEnd a) ss.symm nsb.symm hs hoa
    have A9 := step a p sp nap.symm ha hp
    have A10 := step a q sq nqa ha hq
    have A11 := step (otherEnd a) r sr nbr.symm hoa hr
    have A12 := step (otherEnd a) s ss nsb hoa hs
    rw [otherEnd_otherEnd_eq] at A11 A12
    have hX : ∀ y, y = p ∨ y = q ∨ y = r ∨ y = s → y ≠ a ∧ y ≠ otherEnd a := by
      intro y hy
      have h5 : ∀ z, SameVertex Γ a z → z ≠ a → z ≠ otherEnd a := fun z hz _ e =>
        ha.1 ((Reversal.isLoop_iff_rot Γ a).2 (by
          rcases h₁.of_sameVertex (e ▸ hz) with e' | e' | e'
          · exact absurd e' (otherEnd_ne a)
          · exact Or.inl (h₁.1.trans e'.symm)
          · exact Or.inr ((congrArg Γ.rot e').trans h₁.rot_last)))
      have h6 : ∀ z, SameVertex Γ (otherEnd a) z → z ≠ otherEnd a → z ≠ a := fun z hz hz' e =>
        ha.1 ((Reversal.isLoop_iff_rot Γ a).2 (by
          rcases h₂.of_sameVertex (e ▸ hz) with e' | e' | e'
          · exact absurd e'.symm (otherEnd_ne a)
          · exact Or.inr (h₂.1.trans e'.symm)
          · exact Or.inl ((congrArg Γ.rot e').trans h₂.rot_last)))
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨nap.symm, h5 _ sp nap.symm⟩
      · exact ⟨nqa, h5 _ sq nqa⟩
      · exact ⟨h6 _ sr nbr.symm, nbr.symm⟩
      · exact ⟨h6 _ ss nsb, nsb⟩
    have Hout : ∀ y, y = p ∨ y = q ∨ y = r ∨ y = s →
        H (otherEnd y) = 2 * h (otherEnd y) ∧ H y = 2 * h y := fun y hy => by
      obtain ⟨n1, n2⟩ := hX y hy
      exact ⟨Hother _ (fun e => n2 (by rw [← e, otherEnd_otherEnd_eq]))
        (fun e => n1 (otherEnd.injective e)), Hother _ n1 n2⟩
    obtain ⟨Hop, Hp⟩ := Hout p (by simp)
    obtain ⟨Hoq, Hq⟩ := Hout q (by simp)
    obtain ⟨Hor, Hr⟩ := Hout r (by simp)
    obtain ⟨Hos, Hs⟩ := Hout s (by simp)
    have m1 := le_max_left (h s) (h p)
    have m2 := le_max_right (h s) (h p)
    have m3 := le_max_left (h q) (h r)
    have m4 := le_max_right (h q) (h r)
    obtain ⟨hs', hne'⟩ := sameVertex_of_turn ht
    have hy : otherEnd d = a ∨ otherEnd d = p ∨ otherEnd d = q ∨ otherEnd d = otherEnd a ∨
        otherEnd d = r ∨ otherEnd d = s := by
      by_contra hcon
      simp only [not_or] at hcon
      exact hout (outside_of_isVertex h₁ h₂ hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2.1
        hcon.2.2.2.2.2)
    rw [show d = otherEnd (otherEnd d) from (otherEnd_otherEnd_eq d).symm]
    have mem₁ : ∀ y, y = a ∨ y = q ∨ y = r → SameVertex (Γ.flip a.1) a y := by
      rintro y (rfl | rfl | rfl)
      · exact SameVertex.refl _ _
      · exact Or.inr (Or.inl g₁.1.symm)
      · exact Or.inr (Or.inr (by rw [g₁.1, g₁.2]))
    have mem₂ : ∀ y, y = otherEnd a ∨ y = s ∨ y = p → SameVertex (Γ.flip a.1) (otherEnd a) y := by
      rintro y (rfl | rfl | rfl)
      · exact SameVertex.refl _ _
      · exact Or.inr (Or.inl g₂.1.symm)
      · exact Or.inr (Or.inr (by rw [g₂.1, g₂.2]))
    rcases hy with e | e | e | e | e | e <;> rw [e] at hs' hne' ⊢
    · rcases g₁.of_sameVertex hs' with rfl | rfl | rfl
      · exact absurd rfl hne'
      all_goals omega
    · rcases g₂.of_sameVertex ((mem₂ p (by simp)).trans hs') with rfl | rfl | rfl
      · omega
      · omega
      · exact absurd rfl hne'
    · rcases g₁.of_sameVertex ((mem₁ q (by simp)).trans hs') with rfl | rfl | rfl
      · omega
      · exact absurd rfl hne'
      · omega
    · rw [otherEnd_otherEnd_eq]
      rcases g₂.of_sameVertex hs' with rfl | rfl | rfl
      · exact absurd rfl hne'
      all_goals omega
    · rcases g₁.of_sameVertex ((mem₁ r (by simp)).trans hs') with rfl | rfl | rfl
      · omega
      · omega
      · exact absurd rfl hne'
    · rcases g₂.of_sameVertex ((mem₂ s (by simp)).trans hs') with rfl | rfl | rfl
      · omega
      · exact absurd rfl hne'
      · omega

/-- **A chart changed at a few vertices.** The set `S` of ends is closed under the turn around a
vertex, nothing changes outside of it, and afterwards each vertex in it has one free end. -/
theorem IsBandChart.of_local {Γ' : TrivalentRibbonGraph E} {B' : Finset E} (hc : IsBandChart Γ B)
    {S : Set (E × Bool)} (hout : ∀ z, z ∉ S → Γ'.rot z = Γ.rot z ∧ Γ.rot z ∉ S)
    (hmem : ∀ z, z ∉ S → (z.1 ∈ B' ↔ z.1 ∈ B))
    (hclosed : ∀ z, z ∉ S → z.1 ∈ B' → otherEnd z ∉ S)
    (hband : ∀ e ∈ B', (∀ i, (e, i) ∈ S) → ∃ e' ∈ B', IsBand Γ' e e' ∨ IsBand Γ' e' e)
    (hvert : ∀ z ∈ S, ∃ f, SameVertex Γ' z f ∧ IsTreeEdge Γ' B' f.1 ∧
      ∀ y, SameVertex Γ' f y → y ≠ f → ¬ IsTreeEdge Γ' B' y.1) :
    IsBandChart Γ' B' ∧ ∀ z, z ∉ S → (IsTreeEdge Γ' B' z.1 ↔ IsTreeEdge Γ B z.1) := by
  have hout' : ∀ z, z ∉ S → Γ'.rot z = Γ.rot z ∧ Γ'.rot z ∉ S := fun z hz =>
    ⟨(hout z hz).1, (hout z hz).1 ▸ (hout z hz).2⟩
  have hsame : ∀ z y, z ∉ S → SameVertex Γ z y → y ∉ S ∧ SameVertex Γ' z y := by
    intro z y hz hy
    obtain ⟨e, h1⟩ := hout z hz
    rcases hy with rfl | rfl | rfl
    · exact ⟨hz, SameVertex.refl _ _⟩
    · exact ⟨h1, Or.inr (Or.inl e.symm)⟩
    · exact ⟨(hout _ h1).2, Or.inr (Or.inr (by rw [e, (hout _ h1).1]))⟩
  have hsame' : ∀ z y, z ∉ S → SameVertex Γ' z y → y ∉ S ∧ SameVertex Γ z y := by
    intro z y hz hy
    obtain ⟨e, h1⟩ := hout z hz
    rcases hy with rfl | rfl | rfl
    · exact ⟨hz, SameVertex.refl _ _⟩
    · exact ⟨e.symm ▸ h1, Or.inr (Or.inl e)⟩
    · rw [e, (hout _ h1).1]
      exact ⟨(hout _ h1).2, Or.inr (Or.inr rfl)⟩
  have loop_of : ∀ (Δ : TrivalentRibbonGraph E) (z : E × Bool), SameVertex Δ z (otherEnd z) →
      Δ.IsLoop z.1 := fun _ _ => isLoop_of_sameVertex
  have hfree : ∀ z, z ∉ S → (IsTreeEdge Γ' B' z.1 ↔ IsTreeEdge Γ B z.1) := fun z hz =>
    and_congr (not_congr ⟨fun hl => loop_of Γ z (hsame' z _ hz (sameVertex_otherEnd hl)).2,
      fun hl => loop_of Γ' z (hsame z _ hz (sameVertex_otherEnd hl)).2⟩) (not_congr (hmem z hz))
  refine ⟨⟨fun e he => ?_, fun x hx hrx hrrx => ?_, ?_⟩, hfree⟩
  · by_cases hS : ∀ i, (e, i) ∈ S
    · exact hband e he hS
    push Not at hS
    obtain ⟨i, hi⟩ := hS
    have hall : ∀ j, (e, j) ∉ S := fun j => by
      by_cases hji : j = i
      · exact hji ▸ hi
      · rw [Bool.eq_not.2 hji]
        exact hclosed (e, i) hi he
    obtain ⟨e', he', hb⟩ := hc.band e ((hmem _ hi).1 he)
    rcases hb with hb | hb
    · have hout₁ : ∀ j, (e', j) ∉ S := fun j hj => by
        obtain ⟨y, hy⟩ : ∃ y, Γ.rot (e', j) = (e, y) := ⟨_, Prod.ext (hb.rot_fst j) rfl⟩
        exact (hsame (e, y) (e', j) (hall y) (SameVertex.symm (Or.inr (Or.inl hy.symm)))).1 hj
      refine ⟨e', (hmem _ (hout₁ false)).2 he', Or.inl ⟨fun hl => hb.not_isLoop ?_, fun j => ?_⟩⟩
      · exact loop_of Γ (e', false) (hsame' _ _ (hout₁ false) (sameVertex_otherEnd hl)).2
      · rw [(hout _ (hout₁ j)).1]
        exact hb.rot_fst j
    · refine ⟨e', ?_, Or.inr ⟨fun hl => hb.not_isLoop ?_, fun j => ?_⟩⟩
      · have h1 := (hout (e, i) hi).2
        exact hb.rot_fst i ▸ (hmem _ h1).2 ((hb.rot_fst i).symm ▸ he')
      · exact loop_of Γ (e, false) (hsame' _ _ (hall false) (sameVertex_otherEnd hl)).2
      · rw [(hout _ (hall j)).1]
        exact hb.rot_fst j
  · by_cases hxS : x ∈ S
    · obtain ⟨f, hxf, hf, -⟩ := hvert x hxS
      rcases hxf with rfl | rfl | rfl
      · exact hf.2 hx
      · exact hf.2 hrx
      · exact hf.2 hrrx
    obtain ⟨e1, h1⟩ := hout x hxS
    obtain ⟨e2, h2⟩ := hout _ h1
    rw [e1] at hrx
    rw [e1, e2] at hrrx
    exact hc.free_leg x ((hmem x hxS).1 hx) ((hmem _ h1).1 hrx) ((hmem _ h2).1 hrrx)
  · obtain ⟨h, hh⟩ := hc.exists_height
    refine ⟨h, fun d d' hd hd' ht => ?_⟩
    obtain ⟨hs, hne⟩ := sameVertex_of_turn ht
    by_cases hS : otherEnd d ∈ S
    · obtain ⟨f, hf, -, honly⟩ := hvert _ hS
      by_cases hdf : otherEnd d = f
      · exact absurd hd' (honly d' (hdf ▸ hs) (hdf ▸ hne))
      · exact absurd hd (honly (otherEnd d) hf.symm hdf)
    · exact hh d d' ((hfree _ hS).1 hd) ((hfree _ (hsame' _ _ hS hs).1).1 hd')
        (turn_iff_of_rot_eq (fun z hz => (hout z (hsame _ _ hS hz).1).1) ht)

end ConjectureProofs.FGDuality.Cut

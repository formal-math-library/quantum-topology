/-
The cells of the sections that realise the chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Loops

/-!
# Cells of chords

Crossing chords are pure and lie in the polygons of one cylinder.  The chords that are pure and
lie in a polygon are absorbed.  A cell is the pair of ends of a chord not absorbed, or a polygon.
Two cells do not cross and share two edges at most, a gap is held by one cell, and the faces of a
cell on either side are the faces of a cell on a further side of the ball.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.Absorbed`, `SkeinStructure.Guts.DiscSystem.cells`,
  `SkeinStructure.Guts.DiscSystem.cellFaces`, `SkeinStructure.Guts.DiscSystem.HoldsGap`.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_cylinder_of_crosses`: crossing chords lie in a cylinder.
* `SkeinStructure.Guts.DiscSystem.not_crosses_of_cells`: different cells do not cross.
* `SkeinStructure.Guts.DiscSystem.exists_cell_next`: cells continue on both sides.
-/

open Set Metric Topology

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Crossing is symmetric. -/
theorem Crosses.symm {c d : D.Chord} (h : Crosses c d) : Crosses d c := by
  obtain ⟨i, f, g, hn⟩ := c
  obtain ⟨i', f', g', hn'⟩ := d
  obtain rfl : i = i' := h.1
  obtain ⟨-, n₁, n₂, n₃, n₄, halt⟩ := h
  have := fun e : (f : ℕ) = g => hn (Fin.ext e)
  have := fun e : (f' : ℕ) = g' => hn' (Fin.ext e)
  simp only at n₁ n₂ n₃ n₄ halt
  refine ⟨rfl, n₁.symm, n₃.symm, n₂.symm, n₄.symm, ?_⟩
  simp only [min_def, max_def] at halt ⊢
  split_ifs at halt ⊢ <;> omega

/-- Crossing does not see the order of the ends. -/
theorem Crosses.swap_left {c d : D.Chord} (h : Crosses c d) : Crosses c.swap d := by
  obtain ⟨h0, n₁, n₂, n₃, n₄, halt⟩ := h
  refine ⟨h0, n₃, n₄, n₁, n₂, ?_⟩
  simpa [Chord.swap, min_comm, max_comm] using halt

variable (D) in
/-- A chord of the greatest set that crosses another one. -/
def IsCrossed (c : D.Chord) : Prop :=
  c ∈ D.chords ∧ ∃ e ∈ D.chords, Crosses c e

/-- A crossed chord has one partner side on each side. -/
theorem IsCrossed.subsingleton (hX : IsPared P) (hD : D.IsPrime) {c : D.Chord}
    (h : D.IsCrossed c) (b : Bool) : (partners c b).Subsingleton := by
  obtain ⟨-, e, he, hce⟩ := h
  obtain ⟨w, hw⟩ := partners_nonempty he b
  exact fun u hu u' hu' => (partners_eq_of_crosses hX hD hce b hu hw).trans
    (partners_eq_of_crosses hX hD hce b hu' hw).symm

/-- Partners of crossing chords cross. -/
theorem exists_crosses_partner (hX : IsPared P) (hD : D.IsPrime) {c e : D.Chord}
    (hc : c ∈ D.chords) (he : e ∈ D.chords) (h : Crosses c e) (b : Bool) :
    ∃ c' e' : D.Chord, ∃ v : Bool, c' ∈ D.chords ∧ e' ∈ D.chords ∧ Crosses c' e' ∧
      Partner c b c' v ∧ Partner e b e' v := by
  obtain ⟨c', hc', v, hp⟩ := isPartnerClosed_chords c hc b
  obtain ⟨e', he', v', hp'⟩ := isPartnerClosed_chords e he b
  have hside : (c'.disc, v) = (e'.disc, v') :=
    partners_eq_of_crosses hX hD h b ⟨c', hc', hp, rfl⟩ ⟨e', he', hp', rfl⟩
  obtain rfl : v = v' := congrArg Prod.snd hside
  exact ⟨c', e', v, hc', he', crosses_of_partner hX hD h hp hp' (congrArg Prod.fst hside).symm,
    hp, hp'⟩

/-- A step from a crossed chord ends at a crossed chord. -/
theorem IsCrossed.of_step (hX : IsPared P) (hD : D.IsPrime) {c d : D.Chord}
    (h : D.IsCrossed c) (hs : d = c.swap ∨ ∃ b b', Partner c b d b') (hd : d ∈ D.chords) :
    D.IsCrossed d := by
  obtain ⟨hc, e, he, hce⟩ := h
  rcases hs with rfl | ⟨b, b', hp⟩
  · exact ⟨hd, e, he, hce.swap_left⟩
  · obtain ⟨c', e', v, hc', he', hx, hp', -⟩ := exists_crosses_partner hX hD hc he hce b
    obtain ⟨rfl, -⟩ := hp.eq_of_subsingleton hD (IsCrossed.subsingleton hX hD ⟨hc, e, he, hce⟩ b)
      hd hc' hp'
    exact ⟨hd, e', he', hx⟩

/-- A crossed chord is pure. -/
theorem IsCrossed.pure (hX : IsPared P) (hD : D.IsPrime) {c : D.Chord} (h : D.IsCrossed c) :
    D.Pure c := by
  intro d hd b
  refine IsCrossed.subsingleton hX hD (?_ : D.IsCrossed d) b
  suffices key : ∀ x y, D.Joined x y → (D.IsCrossed x ↔ D.IsCrossed y) from (key c d hd).1 h
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, hy, hs⟩ := hxy
    refine ⟨fun h => h.of_step hX hD hs hy, fun h => h.of_step hX hD ?_ hx⟩
    rcases hs with rfl | ⟨b, b', hp⟩
    exacts [Or.inl x.swap_swap.symm, Or.inr ⟨b', b, hp.symm⟩]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The slots of the two ends of a chord. -/
def Chord.ends (c : D.Chord) : Set (Σ i, Fin (D.sides i)) :=
  {⟨c.disc, c.fst⟩, ⟨c.disc, c.snd⟩}

/-- Exchanging the ends keeps their set. -/
theorem Chord.ends_swap (c : D.Chord) : c.swap.ends = c.ends :=
  Set.pair_comm _ _

/-- The ends determine a chord up to their order. -/
theorem Chord.eq_or_eq_swap_of_ends {c d : D.Chord} (h : c.ends = d.ends) :
    c = d ∨ c = d.swap := by
  obtain ⟨i, f, g, hn⟩ := c
  obtain ⟨i', f', g', hn'⟩ := d
  rcases pair_eq_pair_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h₁ <;>
    obtain rfl := eq_of_heq h₁ <;>
    obtain rfl := sigma_mk_injective h₂
  exacts [Or.inl rfl, Or.inr rfl]

/-- A chord has two ends. -/
theorem Chord.ncard_ends (c : D.Chord) : c.ends.ncard = 2 :=
  ncard_pair fun h => c.ne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- The ends of crossing chords are four. -/
theorem Crosses.disjoint_ends {c d : D.Chord} (h : Crosses c d) : Disjoint c.ends d.ends := by
  obtain ⟨i, f, g, hn⟩ := c
  obtain ⟨i', f', g', hn'⟩ := d
  obtain ⟨rfl, n₁, n₂, n₃, n₄, -⟩ := h
  simp only at n₁ n₂ n₃ n₄
  rw [disjoint_left]
  rintro _ (rfl | rfl) (he | he)
  all_goals have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
  exacts [n₁ hv, n₂ hv, n₃ hv, n₄ hv]

/-- **Crossing chords lie in the polygons of one cylinder.** -/
theorem exists_cylinder_of_crosses (hX : IsPared P) (hD : D.IsPrime) {c e : D.Chord}
    (hc : c ∈ D.chords) (he : e ∈ D.chords) (h : Crosses c e) :
    ∃ γ n, D.IsCylinder γ ∧ c.ends ⊆ D.slots γ n ∧ e.ends ⊆ D.slots γ n := by
  classical
  let T := {p : (D.Chord × D.Chord) × Bool //
    p.1.1 ∈ D.chords ∧ p.1.2 ∈ D.chords ∧ Crosses p.1.1 p.1.2}
  choose c' e' v hc' he' hx hp hp' using fun p : T =>
    exists_crosses_partner hX hD p.2.1 p.2.2.1 p.2.2.2 p.1.2
  let next : T → T := fun p => ⟨((c' p, e' p), !(v p)), hc' p, he' p, hx p⟩
  have hinj : Function.Injective next := fun p q hpq => by
    have e₁ : c' p = c' q := congrArg (fun r : T => r.1.1.1) hpq
    have e₂ : e' p = e' q := congrArg (fun r : T => r.1.1.2) hpq
    have e₃ : v p = v q := Bool.not_inj (congrArg (fun r : T => r.1.2) hpq)
    have h₁ := (hp p).symm
    have h₂ := (hp' p).symm
    rw [e₁, e₃] at h₁
    rw [e₂, e₃] at h₂
    have hcr : D.IsCrossed (c' q) := ⟨hc' q, _, he' q, hx q⟩
    have hcr' : D.IsCrossed (e' q) := ⟨he' q, _, hc' q, (hx q).symm⟩
    obtain ⟨f₁, f₂⟩ := h₁.eq_of_subsingleton hD (hcr.subsingleton hX hD _) p.2.1 q.2.1 (hp q).symm
    obtain ⟨g₁, -⟩ :=
      h₂.eq_of_subsingleton hD (hcr'.subsingleton hX hD _) p.2.2.1 q.2.2.1 (hp' q).symm
    exact Subtype.ext (Prod.ext (Prod.ext f₁ g₁) f₂)
  have : Finite T := inferInstance
  let σ : Equiv.Perm T := Equiv.ofBijective next (Finite.injective_iff_bijective.1 hinj)
  let s : ℤ → T := fun k => (σ ^ k) ⟨((c, e), true), hc, he, h⟩
  have hs : ∀ k, s (k + 1) = next (s k) := fun k => by
    simp only [s, add_comm k 1, zpow_one_add, Equiv.Perm.mul_apply]
    rfl
  let γ : ℤ → Fin m × Bool := fun k => ((s k).1.1.1.disc, (s k).1.2)
  have hγ : ∀ k, γ (k + 1) = ((c' (s k)).disc, !(v (s k))) := fun k => by
    simp only [γ, hs, next]
  have hloop : IsLoop γ := by
    refine ⟨⟨orderOf σ, orderOf_pos σ, fun k => ?_⟩, fun k hk => ?_⟩
    · have : s (k + orderOf σ) = s k := by
        simp only [s, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
      simp only [γ, this]
    · rw [hγ, Bool.not_not] at hk
      exact (hp (s k)).1 hk.symm
  have hmem : ∀ (f : ∀ p : T, Σ i, Fin (D.sides i)),
      (∀ p, (f p).1 = p.1.1.1.disc) →
      (∀ p, D.edgeFace (f p).1 p.1.2 (f p).2 = D.edgeFace (f (next p)).1 (v p) (f (next p)).2) →
      f (s 0) ∈ D.slots γ 0 := fun f hf hface =>
    mem_slots_iff.2 ⟨fun k => f (s k), rfl, fun k => hf _, fun k => by
      simp only [hγ, Bool.not_not]
      rw [hs]
      exact hface _⟩
  have hdisc : ∀ p : T, p.1.1.2.disc = p.1.1.1.disc := fun p => p.2.2.2.1.symm
  have hs0 : s 0 = ⟨((c, e), true), hc, he, h⟩ := by simp [s]
  have m₁ := hmem (fun p => ⟨_, p.1.1.1.fst⟩) (fun _ => rfl) fun p => (hp p).2.1
  have m₂ := hmem (fun p => ⟨_, p.1.1.1.snd⟩) (fun _ => rfl) fun p => (hp p).2.2
  have m₃ := hmem (fun p => ⟨_, p.1.1.2.fst⟩) hdisc fun p => (hp' p).2.1
  have m₄ := hmem (fun p => ⟨_, p.1.1.2.snd⟩) hdisc fun p => (hp' p).2.2
  rw [hs0] at m₁ m₂ m₃ m₄
  have hcs : c.ends ⊆ D.slots γ 0 := pair_subset m₁ m₂
  have hes : e.ends ⊆ D.slots γ 0 := pair_subset m₃ m₄
  refine ⟨γ, 0, ⟨hloop, ?_⟩, hcs, hes⟩
  rw [← ncard_slots hD γ 0]
  refine le_trans ?_ (ncard_le_ncard (union_subset hcs hes))
  rw [ncard_union_eq h.disjoint_ends, c.ncard_ends, e.ncard_ends]
  norm_num

/-- The reverse of a cylinder is one. -/
theorem IsCylinder.reverse (hD : D.IsPrime) {γ : ℤ → Fin m × Bool} (h : D.IsCylinder γ) :
    D.IsCylinder (reverseLoop γ) := by
  refine ⟨h.1.reverse, ?_⟩
  rw [← ncard_slots hD _ 0, slots_reverseLoop, ncard_slots hD]
  exact h.2

variable (D) in
/-- A pure chord with its ends in one polygon of a cylinder is absorbed by it. -/
def Absorbed (c : D.Chord) : Prop :=
  D.Pure c ∧ ∃ γ n, D.IsCylinder γ ∧ c.ends ⊆ D.slots γ n

/-- A crossed chord is absorbed. -/
theorem IsCrossed.absorbed (hX : IsPared P) (hD : D.IsPrime) {c : D.Chord} (h : D.IsCrossed c) :
    D.Absorbed c := by
  obtain ⟨hc, e, he, hce⟩ := h
  obtain ⟨γ, n, hγ, h1, -⟩ := exists_cylinder_of_crosses hX hD hc he hce
  exact ⟨IsCrossed.pure hX hD ⟨hc, e, he, hce⟩, γ, n, hγ, h1⟩

/-- Exchanging the ends keeps absorption. -/
theorem Absorbed.swap {c : D.Chord} (h : D.Absorbed c) (hc : c ∈ D.chords) :
    D.Absorbed c.swap :=
  ⟨fun d hd => h.1 d (.trans _ _ _ (Joined.swap hc) hd), by rw [Chord.ends_swap]; exact h.2⟩

/-- A partner of an absorbed chord is absorbed. -/
theorem Absorbed.of_partner (hD : D.IsPrime) {c d : D.Chord} (h : D.Absorbed c)
    (hc : c ∈ D.chords) (hd : d ∈ D.chords) {b b' : Bool} (hp : Partner c b d b') :
    D.Absorbed d := by
  obtain ⟨hpure, γ, n, hγ, hn⟩ := h
  refine ⟨hpure.of_partner hc hd hp, ?_⟩
  suffices key : ∀ (γ : ℤ → Fin m × Bool) (n : ℤ), D.IsCylinder γ → c.ends ⊆ D.slots γ n →
      (γ n).2 = b → ∃ γ n, D.IsCylinder γ ∧ d.ends ⊆ D.slots γ n by
    by_cases hb : (γ n).2 = b
    · exact key γ n hγ hn hb
    · refine key (reverseLoop γ) (-n) (hγ.reverse hD) (by rwa [slots_reverseLoop, neg_neg]) ?_
      simp only [reverseLoop, neg_neg]
      revert hb
      cases b <;> cases (γ n).2 <;> simp
  rintro γ n hγ hn rfl
  obtain ⟨d', -, hp', hf, hg⟩ := exists_partner_next hD hγ.1 (hn (Or.inl rfl)) (hn (Or.inr rfl))
  obtain ⟨rfl, -⟩ := hp.eq_of_subsingleton hD (hpure c (.refl c) _) hd
    (mk_mem_chords_of_polygon hD hγ.1 hf hg) hp'
  exact ⟨γ, _, hγ, pair_subset hf hg⟩

variable (D) in
/-- The cells: the ends of the chords not absorbed, and the polygons of the cylinders. -/
def cells : Set (Set (Σ i, Fin (D.sides i))) :=
  {V | (∃ c ∈ D.chords, ¬ D.Absorbed c ∧ c.ends = V) ∨ ∃ γ n, D.IsCylinder γ ∧ D.slots γ n = V}

/-- A cell lies on one disc. -/
theorem fst_eq_of_mem_cells {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    {s t : Σ i, Fin (D.sides i)} (hs : s ∈ V) (ht : t ∈ V) : s.1 = t.1 := by
  rcases hV with ⟨c, -, -, rfl⟩ | ⟨γ, n, -, rfl⟩
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rfl
  · exact (fst_eq_of_mem_slots hs).trans (fst_eq_of_mem_slots ht).symm

/-- A cell has two edges or more. -/
theorem two_le_ncard_of_mem_cells (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cells) : 2 ≤ V.ncard := by
  rcases hV with ⟨c, -, -, rfl⟩ | ⟨γ, n, hγ, rfl⟩
  · rw [c.ncard_ends]
  · rw [ncard_slots hD]
    exact hγ.2.trans' (by norm_num)

/-- Two edges of a cell make a chord of the greatest set. -/
theorem mem_chords_of_ends_subset (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cells) {c : D.Chord} (hc : c.ends ⊆ V) : c ∈ D.chords := by
  rcases hV with ⟨d, hd, -, rfl⟩ | ⟨γ, n, hγ, rfl⟩
  · rcases Chord.eq_or_eq_swap_of_ends
      (eq_of_subset_of_ncard_le hc (by rw [c.ncard_ends, d.ncard_ends]) (toFinite _)) with rfl | rfl
    exacts [hd, swap_mem_chords hd]
  · exact mk_mem_chords_of_polygon hD hγ.1 (hc (Or.inl rfl)) (hc (Or.inr rfl))

/-- An absorbed chord is no cell, so it lies in polygons only. -/
theorem exists_slots_eq_of_absorbed {V : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cells) {c : D.Chord} (hcV : c.ends ⊆ V) (hc : D.Absorbed c) :
    ∃ γ n, D.IsCylinder γ ∧ D.slots γ n = V := by
  refine hV.resolve_left ?_
  rintro ⟨d, hd, hda, rfl⟩
  rcases Chord.eq_or_eq_swap_of_ends
    (eq_of_subset_of_ncard_le hcV (by rw [c.ncard_ends, d.ncard_ends]) (toFinite _)) with rfl | rfl
  exacts [hda hc, hda (by simpa using hc.swap (swap_mem_chords hd))]

/-- An absorbed chord lies in one cell. -/
theorem eq_of_absorbed (hD : D.IsPrime) {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    (hV' : V' ∈ D.cells) {c : D.Chord} (hc : D.Absorbed c) (h : c.ends ⊆ V) (h' : c.ends ⊆ V') :
    V = V' := by
  obtain ⟨γ, n, hγ, rfl⟩ := exists_slots_eq_of_absorbed hV h hc
  obtain ⟨δ, k, hδ, rfl⟩ := exists_slots_eq_of_absorbed hV' h' hc
  exact slots_eq_of_pure hD hγ.1 hδ.1 hc.1 ⟨h (Or.inl rfl), h' (Or.inl rfl)⟩
    ⟨h (Or.inr rfl), h' (Or.inr rfl)⟩

/-- **Different cells do not cross.** -/
theorem not_crosses_of_cells (hX : IsPared P) (hD : D.IsPrime)
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) (hV' : V' ∈ D.cells) (hne : V ≠ V')
    {c d : D.Chord} (hc : c.ends ⊆ V) (hd : d.ends ⊆ V') : ¬ Crosses c d := by
  intro hx
  have hcc := mem_chords_of_ends_subset hD hV hc
  have hdc := mem_chords_of_ends_subset hD hV' hd
  have hca : D.Absorbed c := IsCrossed.absorbed hX hD ⟨hcc, d, hdc, hx⟩
  have hda : D.Absorbed d := IsCrossed.absorbed hX hD ⟨hdc, c, hcc, hx.symm⟩
  obtain ⟨δ, k, hδ, h1, h2⟩ := exists_cylinder_of_crosses hX hD hcc hdc hx
  exact hne ((eq_of_absorbed hD hV (Or.inr ⟨δ, k, hδ, rfl⟩) hca hc h1).trans
    (eq_of_absorbed hD hV' (Or.inr ⟨δ, k, hδ, rfl⟩) hda hd h2).symm)

/-- Different cells share two edges at most. -/
theorem ncard_inter_le_two (hX : IsPared P) (hD : D.IsPrime)
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) (hV' : V' ∈ D.cells) (hne : V ≠ V') :
    (V ∩ V').ncard ≤ 2 := by
  by_contra! h
  rcases hV with ⟨c, -, -, rfl⟩ | ⟨γ, n, hγ, rfl⟩
  · exact absurd (h.trans_le (ncard_le_ncard inter_subset_left)) (by rw [c.ncard_ends]; omega)
  rcases hV' with ⟨c, -, -, rfl⟩ | ⟨δ, k, hδ, rfl⟩
  · exact absurd (h.trans_le (ncard_le_ncard inter_subset_right)) (by rw [c.ncard_ends]; omega)
  · exact hne (slots_eq_of_three hX hD hγ.1 hδ.1 h)

variable (D) in
/-- The faces of a cell on the side `b` of its disc. -/
def cellFaces (b : Bool) (V : Set (Σ i, Fin (D.sides i))) : Set (Set X) :=
  (fun s => D.edgeFace s.1 b s.2) '' V

/-- The faces of a cell are as many as its edges. -/
theorem ncard_cellFaces (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    (b : Bool) : (D.cellFaces b V).ncard = V.ncard := by
  refine InjOn.ncard_image ?_
  rintro ⟨i, f⟩ hs ⟨i', g⟩ ht he
  obtain rfl : i = i' := fst_eq_of_mem_cells hV hs ht
  obtain rfl := hD.edgeFace_injective i b he
  rfl

/-- **A cell continues on both sides.** -/
theorem exists_cell_next (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    (b : Bool) : ∃ V' ∈ D.cells, ∃ b', (∀ s ∈ V, ∀ t ∈ V', (s.1, b) ≠ (t.1, b')) ∧
      D.cellFaces b' V' = D.cellFaces b V := by
  rcases hV with ⟨c, hc, hca, rfl⟩ | ⟨γ, n, hγ, rfl⟩
  · obtain ⟨d, hd, b', hp⟩ := isPartnerClosed_chords c hc b
    refine ⟨d.ends, Or.inl ⟨d, hd, fun h => hca (h.of_partner hD hd hc hp.symm), rfl⟩, b', ?_, ?_⟩
    · rintro s (rfl | rfl) t (rfl | rfl) <;> exact hp.1
    · simp only [cellFaces, Chord.ends, image_pair, hp.2.1, hp.2.2]
  · have key : ∀ (γ : ℤ → Fin m × Bool) (n : ℤ), D.IsCylinder γ → (γ n).2 = b →
        ∃ V' ∈ D.cells, ∃ b', (∀ s ∈ D.slots γ n, ∀ t ∈ V', (s.1, b) ≠ (t.1, b')) ∧
          D.cellFaces b' V' = D.cellFaces b (D.slots γ n) := by
      rintro γ n hγ rfl
      refine ⟨D.slots γ (n + 1), Or.inr ⟨γ, n + 1, hγ, rfl⟩, !(γ (n + 1)).2, fun s hs t ht => ?_, ?_⟩
      · rw [fst_eq_of_mem_slots hs, fst_eq_of_mem_slots ht]
        exact (hγ.1.2 n).symm
      · refine Subset.antisymm ?_ ?_
        · rintro _ ⟨t, ht, rfl⟩
          obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := ht
          exact ⟨⟨_, e n⟩, ⟨_, ⟨e, he, rfl⟩, rfl⟩, he n⟩
        · rintro _ ⟨s, hs, rfl⟩
          obtain ⟨t, ht, hst⟩ := exists_slot_next hs
          exact ⟨t, ht, hst.symm⟩
    by_cases hb : (γ n).2 = b
    · exact key γ n hγ hb
    · obtain ⟨V', hV', h⟩ := key (reverseLoop γ) (-n) (hγ.reverse hD) (by
        simp only [reverseLoop, neg_neg]
        revert hb
        cases b <;> cases (γ n).2 <;> simp)
      rw [slots_reverseLoop, neg_neg] at h
      exact ⟨V', hV', h⟩

variable (D) in
/-- The edge after an edge. -/
def nextSlot (s : Σ i, Fin (D.sides i)) : Σ i, Fin (D.sides i) :=
  ⟨s.1, ⟨((s.2 : ℕ) + 1) % D.sides s.1, Nat.mod_lt _ s.2.pos⟩⟩

variable (D) in
/-- A cell holds the gap after an edge when it has both edges beside it and is a pair or the
facial chord there is pure. -/
def HoldsGap (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) : Prop :=
  s ∈ V ∧ D.nextSlot s ∈ V ∧
    (V.ncard = 2 ∨ ∀ c : D.Chord, c.ends = {s, D.nextSlot s} → D.Pure c)

/-- The chord across a gap. -/
theorem exists_chord_ends (hD : D.IsPrime) (s : Σ i, Fin (D.sides i)) :
    ∃ c : D.Chord, c.ends = {s, D.nextSlot s} := by
  refine ⟨⟨s.1, s.2, (D.nextSlot s).2, fun h => ?_⟩, rfl⟩
  have h' := congrArg Fin.val h
  simp only [nextSlot] at h'
  have := hD.two_le_sides s.1
  have := s.2.isLt
  rcases (show (s.2 : ℕ) + 1 ≤ D.sides s.1 by omega).lt_or_eq with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at h'
    omega
  · rw [hl, Nat.mod_self] at h'
    omega

/-- A gap is held by one cell. -/
theorem eq_of_holdsGap (hD : D.IsPrime) {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    (hV' : V' ∈ D.cells) {s : Σ i, Fin (D.sides i)} (h : D.HoldsGap V s) (h' : D.HoldsGap V' s) :
    V = V' := by
  obtain ⟨c, hc⟩ := exists_chord_ends hD s
  have hcV : c.ends ⊆ V := hc ▸ pair_subset h.1 h.2.1
  have hcV' : c.ends ⊆ V' := hc ▸ pair_subset h'.1 h'.2.1
  have key : ∀ {V V'}, V ∈ D.cells → V' ∈ D.cells → c.ends ⊆ V → c.ends ⊆ V' → D.Pure c →
      (∃ γ n, D.IsCylinder γ ∧ D.slots γ n = V) → V = V' := by
    rintro V V' hV hV' hcV hcV' hp ⟨γ, n, hγ, rfl⟩
    exact eq_of_absorbed hD hV hV' ⟨hp, γ, n, hγ, hcV⟩ hcV hcV'
  rcases eq_or_ne V.ncard 2 with hcard | hcard
  · have eV : c.ends = V := eq_of_subset_of_ncard_le hcV (by rw [c.ncard_ends, hcard]) (toFinite _)
    rcases eq_or_ne V'.ncard 2 with hcard' | hcard'
    · exact eV.symm.trans
        (eq_of_subset_of_ncard_le hcV' (by rw [c.ncard_ends, hcard']) (toFinite _))
    · refine (key hV' hV hcV' hcV ((h'.2.2.resolve_left hcard') c hc) ?_).symm
      refine hV'.resolve_left ?_
      rintro ⟨d, -, -, rfl⟩
      exact hcard' d.ncard_ends
  · refine key hV hV' hcV hcV' ((h.2.2.resolve_left hcard) c hc) (hV.resolve_left ?_)
    rintro ⟨d, -, -, rfl⟩
    exact hcard d.ncard_ends

end SkeinStructure.Guts.DiscSystem

end

/-
The two halves of a union of faces of a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Glued

/-!
# Halves

A union of faces of a glued code is the same as a union of faces of each piece, the two having
opposite labels at the extra points: the square that is left by the corner `j` is made of two
triangles.

## Main definitions

* `BorderedFloer.CodeGluing.leftHalf`: the part in the first piece, with its corners at the extra
  point.
* `BorderedFloer.CodeGluing.joinHalves`: the set of corners with two given parts.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.isFaceUnion_leftHalf`,
  `BorderedFloer.CodeGluing.IsGluedCode.isFaceUnion_joinHalves`: both are unions of faces.
* `BorderedFloer.CodeGluing.IsGluedCode.mem_rightHalf_iff`: the labels of the halves are opposite.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {S : Finset (Fin n × ZMod 4)}

/-- The corner of the first piece is a corner away from its extra point that lies in `S`. -/
def InFirst (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (S : Finset (Fin n × ZMod 4))
    (d : Fin m₁ × ZMod 4) : Prop :=
  ∃ h : d.1 ≠ p₁, (e (Sum.inl ⟨d.1, h⟩), d.2) ∈ S

instance (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (S : Finset (Fin n × ZMod 4))
    (d : Fin m₁ × ZMod 4) : Decidable (InFirst e S d) := by
  unfold InFirst
  infer_instance

/-- The part of `S` in the first piece, with the corners at the extra point before it. -/
def leftHalf (edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4)
    (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (S : Finset (Fin n × ZMod 4)) :
    Finset (Fin m₁ × ZMod 4) :=
  Finset.univ.filter fun d => InFirst e S d ∨ d.1 = p₁ ∧ InFirst e S (faceNext edge₁ d)

/-- The part of `S` in the second piece. -/
def rightHalf (edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4)
    (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (S : Finset (Fin n × ZMod 4)) :
    Finset (Fin m₂ × ZMod 4) :=
  leftHalf edge₂ ((Equiv.sumComm _ _).trans e) S

/-- The set of corners with the given parts away from the extra points. -/
def joinHalves (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (S₁ : Finset (Fin m₁ × ZMod 4))
    (S₂ : Finset (Fin m₂ × ZMod 4)) : Finset (Fin n × ZMod 4) :=
  Finset.univ.filter fun d =>
    Sum.elim (fun p => decide ((p.1, d.2) ∈ S₁)) (fun q => decide ((q.1, d.2) ∈ S₂))
      (e.symm d.1) = true

variable {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}

/-- The first half away from the extra point. -/
theorem mem_leftHalf (p : {p // p ≠ p₁}) (k : ZMod 4) :
    (p.1, k) ∈ leftHalf edge₁ e S ↔ (e (Sum.inl p), k) ∈ S := by
  simp [leftHalf, InFirst, p.2]

/-- The first half at the extra point. -/
theorem mem_leftHalf_point (j : ZMod 4) :
    (p₁, j) ∈ leftHalf edge₁ e S ↔ InFirst e S (faceNext edge₁ (p₁, j)) := by
  simp [leftHalf, InFirst]

/-- The second half away from the extra point. -/
theorem mem_rightHalf (q : {q // q ≠ p₂}) (k : ZMod 4) :
    (q.1, k) ∈ rightHalf edge₂ e S ↔ (e (Sum.inr q), k) ∈ S :=
  mem_leftHalf (e := (Equiv.sumComm _ _).trans e) q k

/-- The first part of a joined set. -/
theorem mem_joinHalves_left {S₁ : Finset (Fin m₁ × ZMod 4)} {S₂ : Finset (Fin m₂ × ZMod 4)}
    (p : {p // p ≠ p₁}) (k : ZMod 4) :
    (e (Sum.inl p), k) ∈ joinHalves e S₁ S₂ ↔ (p.1, k) ∈ S₁ := by
  simp [joinHalves]

/-- The second part of a joined set. -/
theorem mem_joinHalves_right {S₁ : Finset (Fin m₁ × ZMod 4)} {S₂ : Finset (Fin m₂ × ZMod 4)}
    (q : {q // q ≠ p₂}) (k : ZMod 4) :
    (e (Sum.inr q), k) ∈ joinHalves e S₁ S₂ ↔ (q.1, k) ∈ S₂ := by
  simp [joinHalves]

/-- Exchanging the pieces exchanges the parts. -/
theorem joinHalves_comm (S₁ : Finset (Fin m₁ × ZMod 4)) (S₂ : Finset (Fin m₂ × ZMod 4)) :
    joinHalves ((Equiv.sumComm _ _).trans e) S₂ S₁ = joinHalves e S₁ S₂ := by
  ext ⟨r, k⟩
  obtain ⟨p | q, rfl⟩ := e.surjective r <;> simp [joinHalves]

namespace IsLoopCode

variable {low : Fin m₁ → Fin g₁ ⊕ Fin 2}

/-- The face of an unmarked corner at the extra point is a triangle. -/
theorem triangle (h : IsLoopCode p₁ edge₁ low P₁) {j : ZMod 4} (hj : (p₁, j) ∉ P₁) :
    (faceNext edge₁ (p₁, j)).1 ≠ p₁ ∧ (faceNext edge₁ (faceNext edge₁ (p₁, j))).1 ≠ p₁ ∧
      faceNext edge₁ (faceNext edge₁ (faceNext edge₁ (p₁, j))) = (p₁, j) ∧
      faceNext edge₁ (faceNext edge₁ (p₁, j)) ≠ faceNext edge₁ (p₁, j) := by
  have hcard := (h.faceOf_filter hj (mem_faceOf_self h.edge_edge _)).1
  rw [card_faceOf h.edge_edge] at hcard
  have hper := isPeriodicPt_minimalPeriod (faceNext edge₁) (p₁, j)
  rw [hcard] at hper
  refine ⟨h.faceNext_fst_ne hj, fun e => ?_, hper, fun e => ?_⟩
  · have hfix : IsPeriodicPt (faceNext edge₁) 2 (p₁, j) := by
      refine Prod.ext e (h.eq_of_mem_faceOf hj ?_)
      show (p₁, (faceNext edge₁ (faceNext edge₁ (p₁, j))).2) ∈ faceOf edge₁ (p₁, j)
      rw [show (p₁, (faceNext edge₁ (faceNext edge₁ (p₁, j))).2) =
        faceNext edge₁ (faceNext edge₁ (p₁, j)) from Prod.ext e.symm rfl]
      exact (mem_faceOf_iff h.edge_edge).2 ⟨2, rfl⟩
    have := Nat.le_of_dvd two_pos hfix.minimalPeriod_dvd
    omega
  · have h1 := faceNext_injective h.edge_edge e
    rw [← IsFixedPt, ← minimalPeriod_eq_one_iff_isFixedPt] at h1
    omega

end IsLoopCode

namespace IsGluedCode

variable {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}
  (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
  (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  (hS : IsFaceUnion edge P S)

include H h₁ hS in
/-- The first half meets no face that is marked or leads to one. -/
theorem notMem_of_marked {j : ZMod 4} (hm : (p₁, j) ∈ P₁ ∨ (p₂, -j) ∈ P₂)
    {d : Fin m₁ × ZMod 4} (hd : d ∈ faceOf edge₁ (p₁, j)) : ¬ InFirst e S d := by
  rintro ⟨h, hmem⟩
  refine hS.2 _ hmem ((H.mem_left ⟨d.1, h⟩ d.2).2 ?_)
  rcases hm with hm | hm
  · exact Or.inl ((h₁.mem_iff_of_mem_faceOf hd).2 hm)
  · exact Or.inr ⟨j, by rw [faceOf_eq_of_mem h₁.edge_edge hd]; exact mem_faceOf_self h₁.edge_edge _,
      hm⟩

include H h₁ hS in
/-- The four corners of the square made of the triangles at `j` and `-j`. -/
theorem square {j : ZMod 4} (hj : (p₁, j) ∉ P₁)
    {p p' : {p // p ≠ p₁}} {q q' : {q // q ≠ p₂}} {k k' i i' : ZMod 4}
    (hp : faceNext edge₁ (p₁, j) = (p.1, k)) (hp' : faceNext edge₁ (p.1, k) = (p'.1, k'))
    (hq : faceNext edge₂ (p₂, -j) = (q.1, i)) (hq' : faceNext edge₂ (q.1, i) = (q'.1, i')) :
    ((e (Sum.inl p), k) ∈ S ↔ (e (Sum.inl p'), k') ∈ S) ∧
      ((e (Sum.inl p), k) ∈ S ↔ (e (Sum.inr q), i) ∈ S) ∧
      ((e (Sum.inl p), k) ∈ S ↔ (e (Sum.inr q'), i') ∈ S) := by
  have t₁ := (h₁.triangle hj).2.2.1
  rw [hp, hp'] at t₁
  have h1 := H.faceNext_left p p' hp'
  have h2 := H.faceNext_left_right p' q t₁ hq
  have h3 : faceNext edge (e (Sum.inr q), i) = (e (Sum.inr q'), i') :=
    H.symm.faceNext_left q q' hq'
  rw [← h3, ← h2, ← h1]
  simp only [hS.1, and_self]

include H h₁ h₂ hS in
/-- **The two halves have opposite labels.** -/
theorem mem_rightHalf_iff (j : ZMod 4) :
    (p₂, j) ∈ rightHalf edge₂ e S ↔ (p₁, -j) ∈ leftHalf edge₁ e S := by
  rw [rightHalf, mem_leftHalf_point, mem_leftHalf_point]
  by_cases hm : (p₁, -j) ∈ P₁ ∨ (p₂, j) ∈ P₂
  · refine iff_of_false (H.symm.notMem_of_marked (j := j) h₂ hS hm.symm ?_)
      (H.notMem_of_marked (j := -j) h₁ hS (by rwa [neg_neg]) ?_) <;>
      exact (mem_faceOf_iff (by first | exact h₁.edge_edge | exact h₂.edge_edge)).2 ⟨1, rfl⟩
  obtain ⟨hj, hj'⟩ := not_or.1 hm
  obtain ⟨ha, ha', -, -⟩ := h₁.triangle hj
  obtain ⟨hb, hb', -, -⟩ := h₂.triangle hj'
  have hsq := H.square h₁ hS hj (p := ⟨_, ha⟩) (p' := ⟨_, ha'⟩)
    (q := ⟨_, hb⟩) (q' := ⟨_, hb'⟩) rfl rfl (by rw [neg_neg]; rfl) rfl
  exact ⟨fun ⟨_, h⟩ => ⟨ha, hsq.2.1.2 h⟩, fun ⟨_, h⟩ => ⟨hb, hsq.2.1.1 h⟩⟩

include H h₁ h₂ hS in
/-- **The first half is a union of faces.** -/
theorem isFaceUnion_leftHalf : IsFaceUnion edge₁ P₁ (leftHalf edge₁ e S) := by
  have hnext : ∀ d, faceNext edge₁ d ∈ faceOf edge₁ d := fun d =>
    (mem_faceOf_iff h₁.edge_edge).2 ⟨1, rfl⟩
  refine ⟨fun d => ?_, fun d hd hP => ?_⟩
  · obtain ⟨r, k⟩ := d
    obtain ⟨⟨r', k'⟩, hc⟩ : ∃ c, faceNext edge₁ (r, k) = c := ⟨_, rfl⟩
    rw [hc]
    by_cases hr : r = p₁
    · subst hr
      rw [mem_leftHalf_point (j := k), hc]
      by_cases hr' : r' = r
      · subst hr'
        rw [mem_leftHalf_point]
        have hP : (r', k) ∈ P₁ := by_contra fun h => h₁.faceNext_fst_ne h (by rw [hc])
        refine iff_of_false (H.notMem_of_marked (j := k') h₁ hS (Or.inl ?_) (hnext _)) ?_
        · rw [← hc]
          exact (h₁.faceNext_mem _).2 hP
        · exact fun ⟨h, _⟩ => h rfl
      · rw [show (r', k') ∈ leftHalf edge₁ e S ↔ _ from mem_leftHalf ⟨r', hr'⟩ k']
        exact ⟨fun h => ⟨hr', h⟩, fun ⟨_, h⟩ => h⟩
    · rw [show (r, k) ∈ leftHalf edge₁ e S ↔ _ from mem_leftHalf ⟨r, hr⟩ k]
      by_cases hr' : r' = p₁
      · subst hr'
        rw [mem_leftHalf_point]
        have hback : (r, k) ∈ faceOf edge₁ (r', k') :=
          (mem_faceOf_comm h₁.edge_edge).1 (hc ▸ hnext (r, k))
        by_cases hm : (r', k') ∈ P₁ ∨ (p₂, -k') ∈ P₂
        · exact iff_of_false (H.notMem_of_marked h₁ hS hm (hnext _))
            fun h => H.notMem_of_marked h₁ hS hm hback ⟨hr, h⟩
        obtain ⟨hj, hj'⟩ := not_or.1 hm
        obtain ⟨ha, ha', t, -⟩ := h₁.triangle hj
        obtain ⟨hb, hb', -, -⟩ := h₂.triangle hj'
        have heq : faceNext edge₁ (faceNext edge₁ (r', k')) = (r, k) :=
          faceNext_injective h₁.edge_edge (t.trans hc.symm)
        have hsq := H.square h₁ hS hj (p := ⟨_, ha⟩) (p' := ⟨r, hr⟩) (q := ⟨_, hb⟩)
          (q' := ⟨_, hb'⟩) rfl heq rfl rfl
        exact ⟨fun ⟨_, h⟩ => hsq.1.1 h, fun h => ⟨ha, hsq.1.2 h⟩⟩
      · rw [show (r', k') ∈ leftHalf edge₁ e S ↔ _ from mem_leftHalf ⟨r', hr'⟩ k',
          ← H.faceNext_left ⟨r, hr⟩ ⟨r', hr'⟩ hc, hS.1]
  · obtain ⟨r, k⟩ := d
    by_cases hr : r = p₁
    · subst hr
      exact H.notMem_of_marked h₁ hS (Or.inl hP) (hnext _) ((mem_leftHalf_point k).1 hd)
    · exact hS.2 _ ((mem_leftHalf ⟨r, hr⟩ k).1 hd) ((H.mem_left ⟨r, hr⟩ k).2 (Or.inl hP))

include H h₁ h₂ in
/-- A corner of a joined set in the first piece is unmarked and so is the next one. -/
theorem joinHalves_left_closed {S₁ : Finset (Fin m₁ × ZMod 4)} {S₂ : Finset (Fin m₂ × ZMod 4)}
    (hS₁ : IsFaceUnion edge₁ P₁ S₁) (hS₂ : IsFaceUnion edge₂ P₂ S₂)
    (hlab : ∀ j, (p₂, j) ∈ S₂ ↔ (p₁, -j) ∈ S₁) (p : {p // p ≠ p₁}) (k : ZMod 4)
    (hd : (p.1, k) ∈ S₁) :
    (e (Sum.inl p), k) ∉ P ∧ faceNext edge (e (Sum.inl p), k) ∈ joinHalves e S₁ S₂ := by
  constructor
  · rw [H.mem_left]
    rintro (h | ⟨j, hj, hj'⟩)
    · exact hS₁.2 _ hd h
    · exact hS₂.2 _ ((hlab (-j)).2 (by rw [neg_neg]; exact faceOf_subset h₁.edge_edge hS₁.1 hd hj))
        hj'
  · obtain ⟨⟨r, k'⟩, hc⟩ : ∃ c, faceNext edge₁ (p.1, k) = c := ⟨_, rfl⟩
    have hmem : (r, k') ∈ S₁ := hc ▸ (hS₁.1 _).2 hd
    by_cases hr : r = p₁
    · subst hr
      have hj : (p₂, -k') ∈ S₂ := (hlab _).2 (by rwa [neg_neg])
      obtain ⟨⟨q, i⟩, hq⟩ : ∃ c, faceNext edge₂ (p₂, -k') = c := ⟨_, rfl⟩
      have hne : q ≠ p₂ := fun h => h₂.faceNext_fst_ne (hS₂.2 _ hj) (by rw [hq]; exact h)
      rw [H.faceNext_left_right p ⟨q, hne⟩ hc hq, mem_joinHalves_right]
      exact hq ▸ (hS₂.1 _).2 hj
    · rw [H.faceNext_left p ⟨r, hr⟩ hc, mem_joinHalves_left]
      exact hmem

include H h₁ h₂ in
/-- **Two unions of faces with opposite labels join to a union of faces.** -/
theorem isFaceUnion_joinHalves {S₁ : Finset (Fin m₁ × ZMod 4)} {S₂ : Finset (Fin m₂ × ZMod 4)}
    (hS₁ : IsFaceUnion edge₁ P₁ S₁) (hS₂ : IsFaceUnion edge₂ P₂ S₂)
    (hlab : ∀ j, (p₂, j) ∈ S₂ ↔ (p₁, -j) ∈ S₁) :
    IsFaceUnion edge P (joinHalves e S₁ S₂) := by
  have hall : ∀ d ∈ joinHalves e S₁ S₂, d ∉ P ∧ faceNext edge d ∈ joinHalves e S₁ S₂ := by
    rintro ⟨r, k⟩ hd
    obtain ⟨p | q, rfl⟩ := e.surjective r
    · exact H.joinHalves_left_closed h₁ h₂ hS₁ hS₂ hlab p k ((mem_joinHalves_left p k).1 hd)
    · have := H.symm.joinHalves_left_closed h₂ h₁ hS₂ hS₁
        (fun j => by rw [hlab (-j), neg_neg]) q k ((mem_joinHalves_right q k).1 hd)
      rwa [joinHalves_comm] at this
  refine ⟨fun d => ⟨fun h => ?_, fun h => (hall d h).2⟩, fun d h => (hall d h).1⟩
  have hper := (faceNext_injective H.edge_edge).mem_periodicPts d
  have hit : ∀ i, (faceNext edge)^[i + 1] d ∈ joinHalves e S₁ S₂ := fun i => by
    induction i with
    | zero => exact h
    | succ i ih => rw [iterate_succ_apply']; exact (hall _ ih).2
  have := hit (minimalPeriod (faceNext edge) d - 1)
  rwa [Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts hper),
    isPeriodicPt_minimalPeriod _ d] at this

include h₁ in
/-- The first half of a joined set. -/
theorem leftHalf_joinHalves {S₁ : Finset (Fin m₁ × ZMod 4)} (S₂ : Finset (Fin m₂ × ZMod 4))
    (hS₁ : IsFaceUnion edge₁ P₁ S₁) : leftHalf edge₁ e (joinHalves e S₁ S₂) = S₁ := by
  ext ⟨r, k⟩
  by_cases hr : r = p₁
  · subst hr
    rw [mem_leftHalf_point, InFirst]
    simp only [mem_joinHalves_left]
    exact ⟨fun ⟨_, h⟩ => (hS₁.1 _).1 h,
      fun h => ⟨h₁.faceNext_fst_ne (hS₁.2 _ h), (hS₁.1 _).2 h⟩⟩
  · exact (mem_leftHalf ⟨r, hr⟩ k).trans (mem_joinHalves_left ⟨r, hr⟩ k)

include h₂ in
/-- The second half of a joined set. -/
theorem rightHalf_joinHalves (S₁ : Finset (Fin m₁ × ZMod 4)) {S₂ : Finset (Fin m₂ × ZMod 4)}
    (hS₂ : IsFaceUnion edge₂ P₂ S₂) : rightHalf edge₂ e (joinHalves e S₁ S₂) = S₂ := by
  rw [rightHalf, ← joinHalves_comm]
  exact leftHalf_joinHalves h₂ S₁ hS₂

/-- A set of corners is joined from its halves. -/
theorem joinHalves_halves :
    joinHalves e (leftHalf edge₁ e S) (rightHalf edge₂ e S) = S := by
  ext ⟨r, k⟩
  obtain ⟨p | q, rfl⟩ := e.surjective r
  · rw [mem_joinHalves_left, mem_leftHalf]
  · rw [mem_joinHalves_right, mem_rightHalf]

end IsGluedCode

end BorderedFloer.CodeGluing

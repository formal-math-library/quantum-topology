/-
The marked points joined by a flat tangle form a crossingless diagram.
-/
import Canon.Lemmas.FlatTangle.SymmetricTangle
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Regions
import Canon.TemperleyLieb.Diagram

/-!
# The crossingless diagram of a flat tangle

The arcs of a flat tangle join its marked points in pairs, and no two pairs cross.  For an arc
divides the plane into regions which are shaded alternately, and any other arc runs in one of them.
So at both of its ends it has evenly many ends of the first arc on its left, or oddly many.

## Main definitions

* `FlatTangle.boundaryPoint w`: the marked point `w`.

## Main results

* `FlatTangleEmbedding.bodd_eq`: the ends of an arc on the left of the ends of another one.
* `FlatTangleEmbedding.exists_diagram`: the crossingless diagram.
-/

open Set Filter Topology ShadedPlanar FurtherNotions.PlanarIsotopy

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- An arc with half lines at its ends is a smooth curve. -/
theorem isCurveAt_thread_arc {i : Fin p.nA} {z : ℂ} (hz : z ∈ thread (p.arc i '' Icc 0 1)) :
    FurtherNotions.PlanarIsotopy.IsCurveAt (thread (p.arc i '' Icc 0 1)) z := by
  obtain ⟨c, u, hc, hu, hcu, h⟩ := p.isCurveAt_thread (z := z)
    ((p.hasStrings le_rfl).eq_iUnion ▸ mem_iUnion_of_mem i hz)
  refine ⟨c, u, hc, hu, hcu, h.trans (nhdsWithin_eq_iff_eventuallyEq.2 ?_)⟩
  filter_upwards [(p.hasStrings le_rfl).eventually_mem hz] with z' hz'
  exact propext ⟨hz', fun h => (p.hasStrings le_rfl).eq_iUnion ▸ mem_iUnion_of_mem i h⟩

/-- **The ends of an arc on the left of the ends of another one** are evenly many at both ends, or
oddly many at both ends. -/
theorem bodd_eq {i j : Fin p.nA} (hij : i ≠ j) {P Q : ℝ × ℝ} (hP : P ∈ p.arc j '' Icc 0 1)
    (hQ : Q ∈ p.arc j '' Icc 0 1) (hP' : P.2 = 0 ∨ P.2 = 1) (hQ' : Q.2 = 0 ∨ Q.2 = 1) :
    ({x : ℝ | (x, P.2) ∈ p.arc i '' Icc 0 1} ∩ Iio P.1).ncard.bodd =
      ({x : ℝ | (x, Q.2) ∈ p.arc i '' Icc 0 1} ∩ Iio Q.1).ncard.bodd := by
  obtain ⟨δ, hδ, hδ₀, hδ₁⟩ := (p.eventually_vertical.and
    (Ioo_mem_nhdsGT (one_half_pos (α := ℝ)))).exists
  obtain ⟨r, hr⟩ := p.exists_abs_re_lt
  let K (i : Fin p.nA) : Set ℂ := thread (p.arc i '' Icc 0 1)
  have hK (i : Fin p.nA) : K i ⊆ thread p.arcs := fun z hz =>
    (p.hasStrings le_rfl).eq_iUnion ▸ mem_iUnion_of_mem i hz
  obtain ⟨w, φ, hφ, -, hD, -⟩ := exists_isDrawing_image (ι := Empty) (X := Empty.elim)
    (v := Empty.elim) (A := {x | (x, (0 : ℝ)) ∈ p.arc i '' Icc 0 1})
    (B := {x | (x, (1 : ℝ)) ∈ p.arc i '' Icc 0 1}) ((p.hasStrings le_rfl).isClosed i)
    (fun z hz => hr z (hK i hz)) (fun z hz => (hδ i z).1 hz) (fun z hz => (hδ i z).2 hz)
    (fun i => i.elim) (fun i => i.elim) fun z hz => Or.inr (p.isCurveAt_thread_arc hz)
  have hfix {z : ℂ} (hz : z.im ≤ δ ∨ 1 - δ ≤ z.im) : φ z = z := by
    by_contra h₃
    obtain ⟨-, h₄, h₅⟩ := hφ.mem_of_ne h₃
    exact hz.elim h₄.not_ge h₅.not_ge
  -- the shading at the ends of the second arc
  have key {R : ℝ × ℝ} (hR : R ∈ p.arc j '' Icc 0 1) (hR' : R.2 = 0 ∨ R.2 = 1) :
      ∃ z ∈ φ '' K j, (IsShadedAt false (φ '' K i) z ↔
        ({x : ℝ | (x, R.2) ∈ p.arc i '' Icc 0 1} ∩ Iio R.1).ncard.bodd = true) := by
    obtain ⟨y₀, h₀⟩ : ∃ y₀ : ℝ, ∀ y ∈ Ico y₀ (y₀ + 1), (y ≤ δ ∨ 1 - δ ≤ y) ∧
        ∀ x, ((⟨x, y⟩ : ℂ) ∈ K j ↔ (x, R.2) ∈ p.arc j '' Icc 0 1) ∧
          ((⟨x, y⟩ : ℂ) ∈ φ '' K i ↔ (x, R.2) ∈ p.arc i '' Icc 0 1) := by
      rcases hR' with h | h <;> rw [h]
      · refine ⟨-1, fun y hy => ?_⟩
        have h₁ : y ≤ δ := by linarith [hy.2]
        exact ⟨Or.inl h₁, fun x => ⟨(hδ j ⟨x, y⟩).1 h₁, hD.below ⟨x, y⟩ h₁⟩⟩
      · refine ⟨1, fun y hy => ?_⟩
        have h₁ : 1 - δ ≤ y := by linarith [hy.1]
        exact ⟨Or.inr h₁, fun x => ⟨(hδ j ⟨x, y⟩).2 h₁, hD.above ⟨x, y⟩ h₁⟩⟩
    have h₁ := h₀ y₀ (left_mem_Ico.2 (lt_add_one y₀))
    refine ⟨⟨R.1, y₀⟩, ⟨⟨R.1, y₀⟩, (h₁.2 R.1).1.2 hR, hfix h₁.1⟩, ?_⟩
    have h₂ : ∀ᶠ y in 𝓝[>] y₀, leftCount (φ '' K i) ⟨R.1, y⟩ =
        ({x : ℝ | (x, R.2) ∈ p.arc i '' Icc 0 1} ∩ Iio R.1).ncard := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one y₀)] with y hy
      rw [leftCount_eq]
      congr 2
      exact Set.ext fun x => ((h₀ y ⟨hy.1.le, hy.2⟩).2 x).2
    rw [IsShadedAt, eventually_congr (h₂.mono fun y hy => by rw [hy]), eventually_const, shade,
      Bool.false_xor]
  obtain ⟨z, hz, h₁⟩ := key hP hP'
  obtain ⟨z', hz', h₂⟩ := key hQ hQ'
  -- the second arc runs in one region
  have h₃ : Disjoint (φ '' K j) (φ '' K i) := disjoint_left.2 fun z h h' => by
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨b, hb, h'⟩ := h'
    rw [φ.injective h'] at hb
    exact hij ((p.hasStrings le_rfl).eq_of_mem i j a hb ha)
  have h₄ : z' ∈ connectedComponentIn (φ '' K j) z := by
    rwa [(((p.hasStrings le_rfl).isPreconnected j).image φ
      φ.continuous.continuousOn).connectedComponentIn hz]
  exact Bool.eq_iff_iff.2 (h₁.symm.trans ((hD.isShadedAt_iff (fun _ _ i => i.elim) h₃ h₄).trans h₂))

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ}

/-- The marked points, numbered from the left on the lower line and on the upper line. -/
def boundaryPoint : Fin (2 * n) ⊕ Fin (2 * m) → ℝ × ℝ :=
  Sum.elim (fun i => ((i : ℕ) + 1, 0)) fun j => ((j : ℕ) + 1, 1)

/-- These are marked points. -/
theorem boundaryPoint_mem (w : Fin (2 * n) ⊕ Fin (2 * m)) : boundaryPoint w ∈ markedPoints m n := by
  rcases w with i | j
  · exact ⟨i, Or.inl ⟨i.2, rfl⟩⟩
  · exact ⟨j, Or.inr ⟨j.2, rfl⟩⟩

/-- Every marked point is one of them. -/
theorem exists_boundaryPoint_eq {P : ℝ × ℝ} (hP : P ∈ markedPoints m n) :
    ∃ w : Fin (2 * n) ⊕ Fin (2 * m), boundaryPoint w = P := by
  obtain ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := hP
  · exact ⟨Sum.inl ⟨k, hk⟩, rfl⟩
  · exact ⟨Sum.inr ⟨k, hk⟩, rfl⟩

/-- Different marked points have different numbers. -/
theorem boundaryPoint_injective : Function.Injective (boundaryPoint (m := m) (n := n)) := by
  rintro (i | i) (j | j) h <;> simp [boundaryPoint, Fin.val_inj] at h <;> simp [h]

/-- The number of the points `a` and `b` on the left of the point `R`, at the same height. -/
theorem bodd_ncard_inter {a b R : ℝ × ℝ} (hab : a ≠ b) :
    ({x : ℝ | (x, R.2) = a ∨ (x, R.2) = b} ∩ Iio R.1).ncard.bodd =
      (decide (a.2 = R.2 ∧ a.1 < R.1) ^^ decide (b.2 = R.2 ∧ b.1 < R.1)) := by
  have h : {x : ℝ | (x, R.2) = a ∨ (x, R.2) = b} ∩ Iio R.1 =
      {x | x = a.1 ∧ a.2 = R.2 ∧ a.1 < R.1} ∪ {x | x = b.1 ∧ b.2 = R.2 ∧ b.1 < R.1} := by
    ext x
    simp only [Prod.ext_iff, mem_inter_iff, mem_ofPred_eq, mem_Iio, mem_union]
    constructor
    · rintro ⟨⟨rfl, h⟩ | ⟨rfl, h⟩, h'⟩
      · exact Or.inl ⟨rfl, h.symm, h'⟩
      · exact Or.inr ⟨rfl, h.symm, h'⟩
    · rintro (⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩)
      · exact ⟨Or.inl ⟨rfl, h.symm⟩, h'⟩
      · exact ⟨Or.inr ⟨rfl, h.symm⟩, h'⟩
  rw [h]
  by_cases h₁ : a.2 = R.2 ∧ a.1 < R.1 <;> by_cases h₂ : b.2 = R.2 ∧ b.1 < R.1
  · have h₃ : a.1 ≠ b.1 := fun h₃ => hab (Prod.ext h₃ (h₁.1.trans h₂.1.symm))
    simp [h₁, h₂, ncard_pair h₃.symm]
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

end FlatTangle

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- **The marked points joined by a flat tangle form a crossingless diagram.** -/
theorem exists_diagram : ∃ D : TemperleyLiebB.Diagram (2 * n) (2 * m),
    ∀ w, boundaryPoint (D.1 w) ∈ connectedComponentIn p.image (boundaryPoint w) := by
  have h₁ (w : Fin (2 * n) ⊕ Fin (2 * m)) : ∃ v : Fin (2 * n) ⊕ Fin (2 * m),
      w ≠ v ∧ boundaryPoint v ∈ connectedComponentIn p.image (boundaryPoint w) := by
    obtain ⟨Q, hQ, h, h'⟩ := p.exists_joined (boundaryPoint_mem w)
    obtain ⟨v, rfl⟩ := exists_boundaryPoint_eq hQ
    exact ⟨v, fun h₁ => h (congrArg boundaryPoint h₁), h'⟩
  choose f hf hf' using h₁
  have hone {w v u : Fin (2 * n) ⊕ Fin (2 * m)} (hv : w ≠ v) (hu : w ≠ u)
      (hv' : boundaryPoint v ∈ connectedComponentIn p.image (boundaryPoint w))
      (hu' : boundaryPoint u ∈ connectedComponentIn p.image (boundaryPoint w)) : v = u :=
    boundaryPoint_injective (p.eq_of_joined (boundaryPoint_mem w) (boundaryPoint_mem v)
      (boundaryPoint_mem u) (boundaryPoint_injective.ne hv) (boundaryPoint_injective.ne hu) hv' hu')
  have hsymm {w v : Fin (2 * n) ⊕ Fin (2 * m)}
      (h : boundaryPoint v ∈ connectedComponentIn p.image (boundaryPoint w)) :
      boundaryPoint w ∈ connectedComponentIn p.image (boundaryPoint v) :=
    connectedComponentIn_eq h ▸ mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  have hinv (w) : f (f w) = w := hone (hf _) (hf w).symm (hf' _) (hsymm (hf' w))
  refine ⟨⟨f, hinv, fun w => (hf w).symm, fun w v h₁ h₂ h₃ => ?_⟩, hf'⟩
  have hwv : w ≠ v := fun h => h₁.ne (by rw [h])
  have hwv' : f w ≠ v := fun h => h₂.ne (by rw [h])
  obtain ⟨i, hi, hi'⟩ := (p.exists_mem_arc_iff (boundaryPoint_mem w)).2 (hf' w)
  obtain ⟨j, hj, hj'⟩ := (p.exists_mem_arc_iff (boundaryPoint_mem v)).2 (hf' v)
  have hij : i ≠ j := by
    rintro rfl
    exact hwv' (hone (hf w) hwv (hf' w)
      ((p.exists_mem_arc_iff (boundaryPoint_mem w)).1 ⟨i, hi, hj⟩))
  have hset (u : ℝ) (hu : u = 0 ∨ u = 1) : {x : ℝ | (x, u) ∈ p.arc i '' Icc 0 1} =
      {x | (x, u) = boundaryPoint w ∨ (x, u) = boundaryPoint (f w)} := by
    ext x
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := exists_boundaryPoint_eq ((p.mem_arcs_iff hu).1 (mem_iUnion_of_mem i h))
      rw [mem_ofPred_eq, ← hv] at h ⊢
      by_cases hwv : w = v
      · exact Or.inl (by rw [hwv])
      · exact Or.inr (by rw [hone (hf w) hwv (hf' w)
          ((p.exists_mem_arc_iff (boundaryPoint_mem w)).1 ⟨i, hi, h⟩)])
    · rintro (h | h) <;> rw [mem_ofPred_eq, h]
      exacts [hi, hi']
  have h := p.bodd_eq hij hj hj' (snd_eq_of_mem_markedPoints (boundaryPoint_mem v))
    (snd_eq_of_mem_markedPoints (boundaryPoint_mem (f v)))
  rw [hset _ (snd_eq_of_mem_markedPoints (boundaryPoint_mem v)),
    hset _ (snd_eq_of_mem_markedPoints (boundaryPoint_mem (f v))),
    bodd_ncard_inter (boundaryPoint_injective.ne (hf w)),
    bodd_ncard_inter (boundaryPoint_injective.ne (hf w))] at h
  generalize f w = w' at *
  generalize f v = v' at *
  rcases w with a | a <;> rcases v with b | b <;> rcases w' with c | c <;> rcases v' with d | d <;>
    simp [boundaryPoint, TemperleyLiebB.boundaryPos] at h h₁ h₂ h₃ <;> try omega
  · simp [h₁, h₂.not_gt, h₁.trans (h₂.trans h₃), h₃] at h
  · have h₄ : c < b := Fin.lt_def.2 (by omega)
    have h₅ : ¬ a < b ∧ ¬ a < d ∧ ¬ c < d := by
      simp only [Fin.lt_def]
      omega
    simp [h₄, h₅] at h

end FlatTangleEmbedding

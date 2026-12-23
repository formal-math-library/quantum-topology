/-
Diagonal exchanges in two edges of an ideal triangulation: the square and the pentagon.
-/
import Canon.Lemmas.FareySet.CombingConfluence
import Canon.Lemmas.FareySet.FlipAdjacency

/-!
# Diagonal exchanges in two edges

Let `T` be an ideal triangulation on a Farey set in which the edges `α` and `β` can be
exchanged, giving `Tα` and `Tβ`.

* If no corner of a face lies between `α` and `β`, the edge `β` of `Tα` and the edge `α` of `Tβ`
  can be exchanged and the results agree: the four triangulations form a square of diagonal
  exchanges.
* If exactly one corner lies between `α` and `β`, the lifts of the two edges are the two
  diagonals from one vertex of a pentagon.  The edge `β` of `Tα` and the edge `α` of `Tβ` can be
  exchanged, and the two results differ by one more diagonal exchange followed by the
  transposition of the two indices: five diagonal exchanges close up.

Both statements are proved here from the existence of diagonal exchanges in the diagonal of a
square no side of which is a lift of the same edge, which enters as the hypothesis `hSE`.

## Main results

* `FareySet.IdealTriangulation.IsFlip.exists_isFlip_of_cornerCount_eq_zero`: the square.
* `FareySet.IdealTriangulation.IsFlip.exists_isFlip_of_cornerCount_add_eq_one`: the pentagon.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
variable {T Tα Tβ : IdealTriangulation G p cusp ι} {α β : ι}

omit [IsFareyAction G C] in
/-- The index of a pair of cusps does not depend on the order of its ends. -/
private theorem label_comm (U : IdealTriangulation G p cusp ι) (x y : C) :
    U.label s(x, y) = U.label s(y, x) := by
  rw [Sym2.eq_swap]

/-- If two indicators add up to zero, both conditions fail. -/
private theorem not_and_not_of_ite_add_ite {P Q : Prop} [Decidable P] [Decidable Q]
    (h : 0 = (if P then 1 else 0 : ℕ) + (if Q then 1 else 0)) : ¬ P ∧ ¬ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

/-- If two indicators add up to one and the first condition holds, the second fails. -/
private theorem not_of_ite_add_ite {P Q : Prop} [Decidable P] [Decidable Q] (hP : P)
    (h : 1 = (if P then 1 else 0 : ℕ) + (if Q then 1 else 0)) : ¬ Q := by
  by_cases hQ : Q <;> simp_all

/-- If two indicators add up to one and the first condition fails, the second holds. -/
private theorem of_ite_add_ite {P Q : Prop} [Decidable P] [Decidable Q] (hP : ¬ P)
    (h : 1 = (if P then 1 else 0 : ℕ) + (if Q then 1 else 0)) : Q := by
  by_cases hQ : Q <;> simp_all

/-- **The square of diagonal exchanges.**  Let the edges `α ≠ β` of `T` be exchanged to `Tα` and
`Tβ`, with no corner of a face between them.  Then one triangulation is obtained both from `Tβ`
by the diagonal exchange in `α` and from `Tα` by the diagonal exchange in `β`. -/
theorem IsFlip.exists_isFlip_of_cornerCount_eq_zero
    (hSE : ∀ (U : IdealTriangulation G p cusp ι) (k : ι) (v₁ v₂ v₃ v₄ : C),
      U.IsLiftedSquare v₁ v₂ v₃ v₄ → U.label s(v₂, v₄) = some k →
      U.label s(v₁, v₂) ≠ some k → U.label s(v₂, v₃) ≠ some k → U.label s(v₃, v₄) ≠ some k →
      U.label s(v₄, v₁) ≠ some k → ∃ U' : IdealTriangulation G p cusp ι, U.IsFlip U' k)
    (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h0 : T.cornerCount α β = 0) (h0' : T.cornerCount β α = 0) :
    ∃ Tαβ : IdealTriangulation G p cusp ι, Tβ.IsFlip Tαβ α ∧ Tα.IsFlip Tαβ β := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hβ.exists_square
  -- no side of the square of `β` is a lift of `α`
  have r := hq.cornerCount_right hi hb hd α
  have l := hq.cornerCount_left hi ha hc α
  rw [h0] at r
  rw [h0'] at l
  obtain ⟨hαa, hαc⟩ := not_and_not_of_ite_add_ite l
  obtain ⟨hαb, hαd⟩ := not_and_not_of_ite_add_ite r
  obtain ⟨k1, k2, k3, k4⟩ := hβ.label_side_ne hq hi
  -- so it is a square of `Tα`, with the same indices
  have ha' : Tα.label s(v₁, v₂) = some a := (hα.2 _ a (Ne.symm hαa)).mp ha
  have hb' : Tα.label s(v₂, v₃) = some b := (hα.2 _ b (Ne.symm hαb)).mp hb
  have hc' : Tα.label s(v₃, v₄) = some c := (hα.2 _ c (Ne.symm hαc)).mp hc
  have hd' : Tα.label s(v₄, v₁) = some d := (hα.2 _ d (Ne.symm hαd)).mp hd
  have hi' : Tα.label s(v₂, v₄) = some β := (hα.2 _ β (Ne.symm hne)).mp hi
  have hq' : Tα.IsLiftedSquare v₁ v₂ v₃ v₄ :=
    ⟨hq.1, hq.2.1, Tα.isEdge_of_label_eq_some ha', Tα.isEdge_of_label_eq_some hb',
      Tα.isEdge_of_label_eq_some hc', Tα.isEdge_of_label_eq_some hd',
      Tα.isEdge_of_label_eq_some hi'⟩
  obtain ⟨Tαβ, hαβ⟩ := hSE Tα β v₁ v₂ v₃ v₄ hq' hi'
    (fun h => k1 (by rw [ha, ← ha', h])) (fun h => k2 (by rw [hb, ← hb', h]))
    (fun h => k3 (by rw [hc, ← hc', h])) (fun h => k4 (by rw [hd, ← hd', h]))
  exact ⟨Tαβ, isFlip_of_square hα hβ hαβ (Ne.symm hne) (hβ.label_diagonal hq hi)
    (hαβ.label_diagonal hq' hi'), hαβ⟩

/-- The pentagon of diagonal exchanges, when the square of `β` in `T` is given and the side
after the first end of its diagonal is a lift of `α`. -/
private theorem IsFlip.exists_isFlip_pentagon_aux [DecidableEq ι]
    (hSE : ∀ (U : IdealTriangulation G p cusp ι) (k : ι) (v₁ v₂ v₃ v₄ : C),
      U.IsLiftedSquare v₁ v₂ v₃ v₄ → U.label s(v₂, v₄) = some k →
      U.label s(v₁, v₂) ≠ some k → U.label s(v₂, v₃) ≠ some k → U.label s(v₃, v₄) ≠ some k →
      U.label s(v₄, v₁) ≠ some k → ∃ U' : IdealTriangulation G p cusp ι, U.IsFlip U' k)
    (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h1 : T.cornerCount α β = 1) (h0 : T.cornerCount β α = 0) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some β)
    (hb : T.label s(v₂, v₃) = some α) :
    ∃ Tβα Tαβ : IdealTriangulation G p cusp ι, Tα.IsFlip Tβα β ∧ Tβ.IsFlip Tαβ α ∧
      Tβα.IsFlip (Tαβ.reindex (Equiv.swap α β)) α := by
  -- the indices of the sides of the square of `β`
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  have r := hq.cornerCount_right hi hb hd α
  have l := hq.cornerCount_left hi ha hc α
  rw [h1] at r
  rw [h0] at l
  obtain ⟨hαa, hαc⟩ := not_and_not_of_ite_add_ite l
  have hαd : α ≠ d := not_of_ite_add_ite rfl r
  obtain ⟨k1, -, k3, k4⟩ := hβ.label_side_ne hq hi
  have hβa : β ≠ a := fun h => k1 (by rw [ha, h])
  have hβd : β ≠ d := fun h => k4 (by rw [hd, h])
  -- the square of `α`: one of its faces is a face of the square of `β`
  obtain ⟨w₁, w, hqα, -, hl⟩ := hα.exists_isLiftedSquare hb
  obtain ⟨f1, -⟩ := hq.sbtw_faces
  obtain ⟨g1, g2⟩ := hqα.sbtw_faces
  have e42 : T.IsEdge s(v₄, v₂) := by
    rw [Sym2.eq_swap]
    exact hq.2.2.2.2.2.2
  have hw₁ : w₁ = v₄ :=
    T.face_unique g2 f1.cyclic_left hqα.2.2.2.2.2.1 hqα.2.2.1 hq.2.2.2.2.1 e42
  subst hw₁
  obtain ⟨e, he⟩ := T.isEdge_iff_exists.mp hqα.2.2.2.1
  obtain ⟨f, hf⟩ := T.isEdge_iff_exists.mp hqα.2.2.2.2.1
  have hi₂ : T.label s(w₁, v₂) = some β := by
    rw [label_comm]
    exact hi
  have rα := hqα.cornerCount_right hb he hc β
  have lα := hqα.cornerCount_left hb hi₂ hf β
  rw [h0] at rα
  rw [h1] at lα
  have hβe : β ≠ e := (not_and_not_of_ite_add_ite rα).1
  have hβf : β ≠ f := not_of_ite_add_ite rfl lα
  obtain ⟨-, j2, j3, -⟩ := hα.label_side_ne hqα hb
  have hαe : α ≠ e := fun h => j2 (by rw [he, h])
  have hαf : α ≠ f := fun h => j3 (by rw [hf, h])
  -- the cyclic order of the five cusps
  have ord : sbtw v₁ v₂ w ∧ sbtw w w₁ v₁ ∧ sbtw w v₃ v₁ ∧ sbtw v₁ w v₃ := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
    have b2 := hbot v₂
    have b3 := hbot v₃
    have b4 := hbot w₁
    have b5 := hbot w
    have q1 := hq.1
    have q2 := hq.2.1
    simp only [hL] at q1 q2 g1 ⊢
    grind
  obtain ⟨o1, o2, o3, o4⟩ := ord
  -- the triangulation `Tα` and its diagonal exchange in `β`
  have A_a : Tα.label s(v₁, v₂) = some a := (hα.2 _ a (Ne.symm hαa)).mp ha
  have A_e : Tα.label s(v₂, w) = some e := (hα.2 _ e (Ne.symm hαe)).mp he
  have A_d : Tα.label s(w₁, v₁) = some d := (hα.2 _ d (Ne.symm hαd)).mp hd
  have A_β : Tα.label s(v₂, w₁) = some β := (hα.2 _ β (Ne.symm hne)).mp hi
  have A_α : Tα.label s(w, w₁) = some α := by
    rw [label_comm]
    exact hl
  have hqA : Tα.IsLiftedSquare v₁ v₂ w w₁ :=
    ⟨o1, o2, Tα.isEdge_of_label_eq_some A_a, Tα.isEdge_of_label_eq_some A_e,
      Tα.isEdge_of_label_eq_some A_α, Tα.isEdge_of_label_eq_some A_d,
      Tα.isEdge_of_label_eq_some A_β⟩
  obtain ⟨Tβα, hβα⟩ := hSE Tα β v₁ v₂ w w₁ hqA A_β
    (fun h => hβa (by rw [A_a] at h; exact (Option.some.inj h).symm))
    (fun h => hβe (by rw [A_e] at h; exact (Option.some.inj h).symm))
    (fun h => hne (by rw [A_α] at h; exact Option.some.inj h))
    (fun h => hβd (by rw [A_d] at h; exact (Option.some.inj h).symm))
  have dβα : Tβα.label s(v₁, w) = some β := hβα.label_diagonal hqA A_β
  -- the triangulation `Tβ` and its diagonal exchange in `α`
  have B_a : Tβ.label s(v₁, v₂) = some a := (hβ.2 _ a (Ne.symm hβa)).mp ha
  have B_e : Tβ.label s(v₂, w) = some e := (hβ.2 _ e (Ne.symm hβe)).mp he
  have B_f : Tβ.label s(w, v₃) = some f := (hβ.2 _ f (Ne.symm hβf)).mp hf
  have B_α : Tβ.label s(v₂, v₃) = some α := (hβ.2 _ α hne).mp hb
  have B_β : Tβ.label s(v₁, v₃) = some β := hβ.label_diagonal hq hi
  have B_β' : Tβ.label s(v₃, v₁) = some β := by
    rw [label_comm]
    exact B_β
  have hqB : Tβ.IsLiftedSquare v₁ v₂ w v₃ :=
    ⟨o1, o3, Tβ.isEdge_of_label_eq_some B_a, Tβ.isEdge_of_label_eq_some B_e,
      Tβ.isEdge_of_label_eq_some B_f, Tβ.isEdge_of_label_eq_some B_β',
      Tβ.isEdge_of_label_eq_some B_α⟩
  obtain ⟨Tαβ, hαβ⟩ := hSE Tβ α v₁ v₂ w v₃ hqB B_α
    (fun h => hαa (by rw [B_a] at h; exact (Option.some.inj h).symm))
    (fun h => hαe (by rw [B_e] at h; exact (Option.some.inj h).symm))
    (fun h => hαf (by rw [B_f] at h; exact (Option.some.inj h).symm))
    (fun h => hne (by rw [B_β'] at h; exact (Option.some.inj h).symm))
  have dαβ : Tαβ.label s(v₁, w) = some α := hαβ.label_diagonal hqB B_α
  -- the last diagonal exchange
  have l1 : Tβα.label s(w, w₁) = some α := (hβα.2 _ α hne).mp A_α
  have l2 : Tαβ.label s(v₁, v₃) = some β := (hαβ.2 _ β (Ne.symm hne)).mp B_β
  have hcr : Tαβ.label s(w, w₁) ≠ some β := by
    intro h
    refine (Tαβ.isEdge_of_label_eq_some l2).not_crosses (Tαβ.isEdge_of_label_eq_some h) ?_
    exact crosses_iff.mpr (Or.inl ⟨o4, hq.2.1⟩)
  exact ⟨Tβα, Tαβ, hβα, hαβ, isFlip_reindex_swap hα hβ hβα (Ne.symm hne) hαβ dαβ dβα l1 hcr⟩

/-- The pentagon of diagonal exchanges, when the corner between the two edges has `α` first. -/
private theorem IsFlip.exists_isFlip_pentagon_of_eq_one [DecidableEq ι]
    (hSE : ∀ (U : IdealTriangulation G p cusp ι) (k : ι) (v₁ v₂ v₃ v₄ : C),
      U.IsLiftedSquare v₁ v₂ v₃ v₄ → U.label s(v₂, v₄) = some k →
      U.label s(v₁, v₂) ≠ some k → U.label s(v₂, v₃) ≠ some k → U.label s(v₃, v₄) ≠ some k →
      U.label s(v₄, v₁) ≠ some k → ∃ U' : IdealTriangulation G p cusp ι, U.IsFlip U' k)
    (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h1 : T.cornerCount α β = 1) (h0 : T.cornerCount β α = 0) :
    ∃ Tβα Tαβ : IdealTriangulation G p cusp ι, Tα.IsFlip Tβα β ∧ Tβ.IsFlip Tαβ α ∧
      Tβα.IsFlip (Tαβ.reindex (Equiv.swap α β)) α := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hβ.exists_square
  have r := hq.cornerCount_right hi hb hd α
  rw [h1] at r
  by_cases hαb : α = b
  · subst hαb
    exact IsFlip.exists_isFlip_pentagon_aux hSE hα hβ hne h1 h0 hq hi hb
  · have hαd : α = d := of_ite_add_ite hαb r
    subst hαd
    have hi' : T.label s(v₄, v₂) = some β := by
      rw [label_comm]
      exact hi
    exact IsFlip.exists_isFlip_pentagon_aux hSE hα hβ hne h1 h0 hq.rotate hi' hd

/-- **The pentagon of diagonal exchanges.**  Let the edges `α ≠ β` of `T` be exchanged to `Tα`
and `Tβ`, with exactly one corner of a face between them.  Then the edge `β` of `Tα` and the
edge `α` of `Tβ` can be exchanged, to `Tβα` and `Tαβ`, and `Tβα` becomes `Tαβ` by one more
diagonal exchange, in its edge `α`, after which the indices `α` and `β` are exchanged. -/
theorem IsFlip.exists_isFlip_of_cornerCount_add_eq_one [DecidableEq ι]
    (hSE : ∀ (U : IdealTriangulation G p cusp ι) (k : ι) (v₁ v₂ v₃ v₄ : C),
      U.IsLiftedSquare v₁ v₂ v₃ v₄ → U.label s(v₂, v₄) = some k →
      U.label s(v₁, v₂) ≠ some k → U.label s(v₂, v₃) ≠ some k → U.label s(v₃, v₄) ≠ some k →
      U.label s(v₄, v₁) ≠ some k → ∃ U' : IdealTriangulation G p cusp ι, U.IsFlip U' k)
    (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h1 : T.cornerCount α β + T.cornerCount β α = 1) :
    ∃ Tβα Tαβ : IdealTriangulation G p cusp ι, Tα.IsFlip Tβα β ∧ Tβ.IsFlip Tαβ α ∧
      Tβα.IsFlip (Tαβ.reindex (Equiv.swap α β)) α := by
  have h : (T.cornerCount α β = 1 ∧ T.cornerCount β α = 0) ∨
      (T.cornerCount α β = 0 ∧ T.cornerCount β α = 1) := by omega
  rcases h with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · exact IsFlip.exists_isFlip_pentagon_of_eq_one hSE hα hβ hne h1 h0
  · obtain ⟨X, Y, hX, hY, hXY⟩ :=
      IsFlip.exists_isFlip_pentagon_of_eq_one hSE hβ hα (Ne.symm hne) h1 h0
    refine ⟨Y, X, hY, hX, ?_⟩
    have h2 := (hXY.reindex (Equiv.swap β α)).symm
    rw [reindex_reindex, Equiv.swap_mul_self, reindex_one, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_comm] at h2
    exact h2

end IdealTriangulation

end FareySet

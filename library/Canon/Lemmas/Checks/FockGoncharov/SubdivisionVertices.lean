/-
The coordinates of a chart and the vertices of the subdivided triangulation.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.QuantumTrace.SLn.SmallVertexCount

/-!
# Chart indices are vertices of the subdivided triangulation

Every triangle of an ideal triangulation is cut into `m²` small ones. The coordinates of a chart
belong to the vertices of these, the punctures left out.

## Main result

* `Checks.SubdivisionVertices.exists_equiv`: the bijection.
-/

open FockGoncharov Surface Function

namespace Checks.SubdivisionVertices

variable {S F E : Type*} [TopologicalSpace S] {m : ℕ}

/-- The coordinates of an index of a triangle are those of a vertex inside the triangle. -/
theorem exists_smallVertex
    (a : {a // a ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0}) :
    ∃ b : SmallVertex m, ∀ i, (b.1 i : ℕ) = a.1 i := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 a.2
  rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at h1
  have h3 := h2 0
  have h4 := h2 1
  have h5 := h2 2
  exact ⟨⟨fun i => ⟨a.1 i, by fin_cases i <;> simp <;> omega⟩, h1⟩, fun i => rfl⟩

/-- **Chart indices are the vertices of the subdivided triangulation**: `(a, b, c)` is the vertex
inside its triangle with these coordinates, and `a` is the vertex on its edge with the coordinate
`a` at the tail. -/
theorem exists_equiv [Finite F] [Finite E] (T : IdealTriangulation S F E) {σ : E → F × Fin 3}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (m : ℕ) :
    ∃ φ : ChartIndex F E m ≃ T.smallVertices m,
      (∀ f a (b : SmallVertex m), (∀ i, (b.1 i : ℕ) = a.1 i) →
        φ (.inl (f, a)) = T.smallVertex f b) ∧
      ∀ e (a : Finset.Ioo 0 m) (b : SmallVertex m), (b.1 (σ e).2 : ℕ) = a →
        (b.1 ((σ e).2 + 2) : ℕ) = 0 → φ (.inr (e, a)) = T.smallVertex (σ e).1 b := by
  choose v hv using exists_smallVertex (m := m)
  have hext : ∀ b c : SmallVertex m, (∀ i, (b.1 i : ℕ) = c.1 i) → b = c := fun b c h =>
    Subtype.ext (funext fun i => Fin.ext (h i))
  let w (k : Fin 3) (a : Finset.Ioo 0 m) : SmallVertex m := .alongSide k ⟨a - 1, by
    have := Finset.mem_Ioo.1 a.2
    omega⟩
  have hw : ∀ k (a : Finset.Ioo 0 m) (b : SmallVertex m), (b.1 k : ℕ) = a →
      (b.1 (k + 2) : ℕ) = 0 → w k a = b := fun k a b h h' => by
    obtain ⟨j, rfl⟩ := SmallVertex.exists_eq_alongSide k b h'
    rw [(SmallVertex.alongSide_apply k j).1] at h
    exact congrArg (SmallVertex.alongSide k) (Fin.ext (by simp [← h]))
  let φ : ChartIndex F E m → T.smallVertices m :=
    Sum.elim (fun p => T.smallVertex p.1 (v p.2)) fun p => T.smallVertex (σ p.1).1 (w (σ p.1).2 p.2)
  have hsurj : Surjective φ := by
    rintro ⟨_, ⟨f, b⟩, rfl⟩
    by_cases hb : ∀ i, (b.1 i : ℕ) ≠ 0
    · refine ⟨.inl (f, ⟨fun i => b.1 i, Finset.mem_filter.2 ⟨?_, hb⟩⟩),
        congrArg (T.smallVertex f) (hext _ _ fun i => hv _ i)⟩
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      exact b.2
    · obtain ⟨i, hi⟩ := not_forall_not.1 hb
      obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k + 2 = i :=
        ⟨i + 1, (by decide : ∀ i : Fin 3, i + 1 + 2 = i) i⟩
      have hs : (b.1 k : ℕ) + b.1 (k + 1) = m := by
        have := b.2
        fin_cases k <;> simp at hi ⊢ <;> omega
      have h1 := (b.1 k).2
      have h2 := (b.1 (k + 1)).2
      by_cases h : σ (T.side f k) = (f, k)
      · refine ⟨.inr (T.side f k, ⟨b.1 k, Finset.mem_Ioo.2 ⟨by omega, h1⟩⟩), ?_⟩
        simp only [φ, Sum.elim_inr, h]
        exact congrArg (T.smallVertex f) (hw k _ b rfl hi)
      · obtain ⟨h3, h4, h5⟩ := SmallVertex.alongSide_apply (σ (T.side f k)).2
          (⟨b.1 (k + 1) - 1, by omega⟩ : Fin (m - 1))
        dsimp only at h3 h4
        refine ⟨.inr (T.side f k, ⟨b.1 (k + 1), Finset.mem_Ioo.2 ⟨by omega, h2⟩⟩),
          Subtype.ext (T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨_, k, h, hσ _,
            (SmallVertex.point_apply_eq_zero_iff _ _).2 h5,
            (SmallVertex.point_apply_eq_zero_iff _ _).2 hi,
            congrArg (fun x : ℕ => (x : ℝ) / m) ?_, congrArg (fun x : ℕ => (x : ℝ) / m) ?_⟩))⟩
        · exact .trans (by dsimp only; omega) h4.symm
        · exact .trans (by dsimp only; omega) h3.symm
  have hcard : Nat.card (ChartIndex F E m) ≤ Nat.card (T.smallVertices m) := by
    have h : Nat.card {a // a ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0} ≤
        Nat.card {b : SmallVertex m // ∀ k, 0 < (b.1 k : ℕ)} := by
      refine Nat.card_le_card_of_injective (fun a => ⟨v a, fun k => ?_⟩) fun a a' h => ?_
      · rw [hv]
        exact Nat.pos_of_ne_zero ((Finset.mem_filter.1 a.2).2 k)
      · have h : v a = v a' := congrArg Subtype.val h
        exact Subtype.ext (funext fun i => by rw [← hv a, ← hv a', h])
    rw [Nat.card_coe_set_eq, T.ncard_smallVertices, Nat.card_sum, Nat.card_prod, Nat.card_prod,
      ← SmallVertex.card_interior]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ioo, Nat.sub_zero]
  exact ⟨Equiv.ofBijective φ (hsurj.bijective_of_nat_card_le hcard),
    fun f a b h => congrArg (T.smallVertex f) (hext _ _ fun i => by rw [hv, h]),
    fun e a b h h' => congrArg (T.smallVertex _) (hw _ _ _ h h')⟩

end Checks.SubdivisionVertices

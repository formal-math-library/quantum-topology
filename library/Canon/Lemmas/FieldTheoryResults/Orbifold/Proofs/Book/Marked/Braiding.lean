/-
Alexander's argument with a marked set at rest.
-/
import Canon.Lemmas.Knot.Polygon.Realises
import Canon.Lemmas.PLAlexander.Avoiding
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Mollified
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Slide

/-!
# Braiding with a marked set at rest

Let a polygonal link miss a thin set `B`, such as a disc with holes about the points where the
link crosses its plane, and let no clockwise edge of it lie over or under a compact set `Q` that
contains `B`.
Alexander's moves can then avoid that compact set, and the smoothings of the link are carried to
braided ones by ambient isotopies that fix the frontier of `B`: every point of a thin `B`.

## Main definitions

* `FieldTheoryResults.Orbifold.IsRestEquiv B q q'`: the small smoothings differ by an isotopy fixing `B`.

## Main results

* `FieldTheoryResults.Orbifold.exists_restEquiv_negMove`: one move.
* `FieldTheoryResults.Orbifold.exists_restEquiv_braided`: the braiding.
-/

open Set Function
open PolyLink Knot IsotopyExtension

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The mollifications by small bumps of `q` and `q'` differ by an ambient isotopy that fixes the
frontier of `B`. -/
def IsRestEquiv (B : Set R3) (q q' : Fin n → ℝ → R3) : Prop :=
  ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η → ∃ ψ : ℝ → R3 → R3,
    IsAmbientIsotopyRel B ψ ∧ ∀ i t, ψ 1 (mollify φ (q i) t) = mollify φ (q' i) t

/-- Every family is equivalent to itself. -/
theorem IsRestEquiv.refl (B : Set R3) (q : Fin n → ℝ → R3) : IsRestEquiv B q q :=
  ⟨1, one_pos, fun _ _ => ⟨_, IsAmbientIsotopyRel.refl B, fun _ _ => rfl⟩⟩

/-- The equivalence is transitive. -/
theorem IsRestEquiv.trans {B : Set R3} {q q' q'' : Fin n → ℝ → R3} (h : IsRestEquiv B q q')
    (h' : IsRestEquiv B q' q'') : IsRestEquiv B q q'' := by
  obtain ⟨η, hη, H⟩ := h
  obtain ⟨η', hη', H'⟩ := h'
  refine ⟨min η η', lt_min hη hη', fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, h1⟩ := H φ (hφ.trans_le (min_le_left _ _))
  obtain ⟨ψ', hψ', h1'⟩ := H' φ (hφ.trans_le (min_le_right _ _))
  exact ⟨_, hψ.comp hψ', fun i t => by simp [h1, h1']⟩

variable {B Q : Set R3}

/-- A move on a clockwise edge that avoids `Q` moves the smoothings with `B` at rest. -/
theorem exists_restEquiv_negMove (hB : IsClosed B) (hBQ : B ⊆ Q)
    {P P' : PolyLink n} (hP : P.Embedded) (hmove : NegMove Q P P')
    {Bk : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3} (h : Realises P Bk γ q)
    (hq : ∀ i t, q i t ∉ B) :
    ∃ Bk' γ' q', Realises P' Bk' γ' q' ∧ (∀ i t, q' i t ∉ B) ∧
      (∀ i t, q i t ∈ Q ∨ q' i t ∈ Q → q' i t = q i t) ∧ IsRestEquiv B q q' := by
  obtain ⟨i, A, Bv, C, l, hrot, rfl, -, hC | ⟨hC, hT, hTQ⟩⟩ := hmove
  · -- subdivision of an edge: the path is not changed
    have hAB : (A, Bv) ∈ edgeList (P i) :=
      (mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons])
    obtain ⟨a, b, hg, hqa, hqb⟩ := h.edge_mem i _ hAB
    have hba : 0 < b - a := sub_pos.2 hg.2.2.1
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hC
    have hat : a < a + s * (b - a) := by nlinarith
    have htb : a + s * (b - a) < b := by nlinarith
    obtain ⟨B₁, γ₁, hR, -, -⟩ := h.insert_time hP hrot hg hqa hqb hat htb
    have hqt : q i (a + s * (b - a)) = A + s • (Bv - A) := by
      rw [h.apply_of_gap hg hat.le htb.le, hqa, hqb]
      congr 2
      field_simp
      ring
    rw [hqt] at hR
    exact ⟨B₁, γ₁, q, hR, hq, fun _ _ _ => rfl, IsRestEquiv.refl B q⟩
  · -- a triangle that avoids `Q`
    obtain ⟨B₁, γ₁, q', hR, δ', hδ', hu, hloc⟩ := exists_slide h hP hrot hC hT
    have hoff : ∀ a ∈ Icc (0 : ℝ) 1, ∀ j x, (1 - a) • q j x + a • q' j x ∉ B := by
      intro a ha j x
      rcases hloc j x with hjx | ⟨-, htri⟩
      · rw [hjx, ← add_smul, sub_add_cancel, one_smul]
        exact hq j x
      · exact fun hx => hTQ _ (htri a ha) (hBQ hx)
    have hrest : ∀ j x, q j x ∈ Q ∨ q' j x ∈ Q → q' j x = q j x := fun j x hx => by
      refine (hloc j x).resolve_right fun ⟨_, htri⟩ => ?_
      rcases hx with hx | hx
      · exact hTQ _ (by simpa using htri 0 (left_mem_Icc.2 zero_le_one)) hx
      · exact hTQ _ (by simpa using htri 1 (right_mem_Icc.2 zero_le_one)) hx
    exact ⟨B₁, γ₁, q', hR, fun j x => by simpa using hoff 1 (right_mem_Icc.2 zero_le_one) j x,
      hrest, exists_isotopyRel_mollify hB (fun j => h.continuous j) (fun j => hR.continuous j)
        h.periodic hR.periodic hδ' (fun a ha => (hu a ha).1) (fun a ha => (hu a ha).2) hoff⟩

/-- **Braiding with `B` at rest.**  If no clockwise edge lies over or under the compact set `Q`,
moves make every edge counterclockwise while the smoothings move by isotopies that fix `B`, and
every component meets `Q` at the same times in the same points as before. -/
theorem exists_restEquiv_braided (hB : IsClosed B) (hBQ : B ⊆ Q)
    (hQ : IsCompact Q) {P : PolyLink n} (hE : P.Embedded) (hG : P.Generic)
    (hneg : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 →
      ∀ x ∈ segment ℝ e.1 e.2, ∀ y ∈ Q, ¬ SameProj x y)
    {Bk : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3} (h : Realises P Bk γ q)
    (hq : ∀ i t, q i t ∉ B) :
    ∃ (P' : PolyLink n) (Bk' : Fin n → Set ℝ) (γ' : ℝ) (q' : Fin n → ℝ → R3),
      Realises P' Bk' γ' q' ∧ P'.Embedded ∧ (∀ e ∈ P'.edges, 0 < cross2 e.1 e.2) ∧
        (∀ i t, q i t ∈ Q ∨ q' i t ∈ Q → q' i t = q i t) ∧ (∀ i t, q' i t ∉ B) ∧
        IsRestEquiv B q q' := by
  obtain ⟨P', hmoves, hE', -, hpos, -, -, -⟩ := exists_braided_avoiding P hE hG hQ hneg
  have key : ∀ P₁ : PolyLink n, Relation.ReflTransGen (NegMove Q) P P₁ → P₁.Embedded ∧
      ∃ Bk' γ' q', Realises P₁ Bk' γ' q' ∧ (∀ i t, q' i t ∉ B) ∧
        (∀ i t, q i t ∈ Q ∨ q' i t ∈ Q → q' i t = q i t) ∧ IsRestEquiv B q q' := by
    intro P₁ hP₁
    induction hP₁ with
    | refl => exact ⟨hE, Bk, γ, q, h, hq, fun _ _ _ => rfl, IsRestEquiv.refl B q⟩
    | tail _ hm ih =>
      obtain ⟨hEb, Bb, γb, qb, hRb, hqb, hsb, heb⟩ := ih
      obtain ⟨B₁, γ₁, q₁, hR₁, hq₁, hs₁, he₁⟩ :=
        exists_restEquiv_negMove hB hBQ hEb hm hRb hqb
      refine ⟨hm.move.embedded hEb, B₁, γ₁, q₁, hR₁, hq₁, fun i t hit => ?_, heb.trans he₁⟩
      rcases hit with hit | hit
      · have e := hsb i t (Or.inl hit)
        rw [hs₁ i t (Or.inl (e ▸ hit)), e]
      · have e := hs₁ i t (Or.inr hit)
        rw [e, hsb i t (Or.inr (e ▸ hit))]
  obtain ⟨-, Bk', γ', q', hR', hq', hs', he'⟩ := key P' hmoves
  exact ⟨P', Bk', γ', q', hR', hE', hpos, hs', hq', he'⟩

end FieldTheoryResults.Orbifold

end

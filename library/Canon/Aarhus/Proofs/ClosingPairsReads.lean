/-
Chord diagrams on strands as diagrams on intervals, with their closures.
-/
import Canon.Aarhus.Proofs.FramingLiftPairs
import Canon.Lemmas.StrandChord.ClosuresBead
import Canon.Lemmas.StrandChord.StrandLettersRaw

/-!
# Chord diagrams on strands as diagrams on intervals

A diagram of chords on `m` intervals reads a chord diagram on `m` strands if, along every
interval, its legs run through the letters of the strand from the top, the two ends of each edge
having the same letter. The pairs formed in this way span a subspace of the product of the space
of diagrams on intervals and the algebra of chord diagrams on strands. It is closed under products,
and the closure of every strand to its own circle carries it to the pairs of closures.

## Main definitions and results

* `Aarhus.Reads D E`: the diagram `E` reads the chord diagram `D`.
* `Aarhus.Reads.mul`: stacking.
* `Aarhus.strandPairs m`: the subspace of the pairs.
* `Aarhus.mul_mem_strandPairs`, `Aarhus.closures_mem_closurePairs`: products and closures.
-/

noncomputable section

namespace Aarhus

open Jacobi StrandChord ChordDiagram

variable {m : ℕ}

/-- The legs of `E` on every interval run through the letters of the strand of `D` from the top,
two legs having the same letter exactly when they are the ends of one chord. -/
structure Reads (D : StrandChord.Diagram (Fin m)) (E : TangleDiagram (Fin m)) : Prop where
  isEmpty : IsEmpty E.V
  exists_letter : ∃ κ : E.L → Finset (Sym2 (Fin m × ℕ)),
    (∀ l l', l ≠ l' → (κ l = κ l' ↔ E.graph.pair (Sum.inr l) = Sum.inr l')) ∧
      ∀ i, (E.legs i).map κ = D.strandLetters i

theorem mem_singleton_comp_iff (s i : Fin m) : s ∈ [i] ↔ id s = i := by simp

/-- A diagram that reads a chord diagram is paired with the closure of the chord diagram. -/
theorem Reads.mem_closurePairs {D : StrandChord.Diagram (Fin m)} {E : TangleDiagram (Fin m)}
    (h : Reads D E) :
    (TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) E,
      ChordAlgebra.closures ℂ (id : Fin m → Fin m) (fun i => [i])
        (ChordAlgebra.of ℂ (Fin m) D)) ∈ closurePairs m := by
  obtain ⟨hV, κ, hκ, hlegs⟩ := h
  set e : Sym2 (Fin m × ℕ) → ℕ := D.chords.toList.idxOf with he
  have hinj : Set.InjOn e (D.chords : Set (Sym2 (Fin m × ℕ))) := fun c hc _ _ h =>
    (List.idxOf_inj (Finset.mem_toList.mpr hc)).1 h
  set a : Finset (Sym2 (Fin m × ℕ)) → ℕ := fun L => (L.image e).sup id with ha
  have hsingle : ∀ l, ∃ c ∈ D.chords, κ l = {c} := fun l => by
    obtain ⟨i, hi⟩ := E.legs_cover l
    exact Diagram.exists_eq_singleton_of_mem_strandLetters D
      (hlegs i ▸ List.mem_map_of_mem hi)
  have hc : IsChordNaming E fun l => a (κ l) := by
    intro l l' hne
    rw [← hκ l l' hne]
    obtain ⟨c, hc, hl⟩ := hsingle l
    obtain ⟨c', hc', hl'⟩ := hsingle l'
    simp only [ha, hl, hl', Finset.image_singleton, Finset.sup_singleton, id,
      Finset.singleton_inj]
    exact ⟨fun h => hinj hc hc' h, fun h => h ▸ rfl⟩
  rw [ChordAlgebra.closures_of_eq_of ℂ mem_singleton_comp_iff (fun i => List.nodup_singleton i) D
    hinj, ← ChordDiagram.Space.ofWords_of_isCode]
  convert of_mem_closurePairs (hV := hV) E (fun l => a (κ l)) hc using 3
  funext i
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hlegs i, List.map_map]
  rfl

/-- Letters of two chord diagrams with no letter in common give letters of their union. -/
theorem letter_sum {V W L M α : Type*} (G : Jacobi.Diagram V L) (H : Jacobi.Diagram W M)
    (hV : IsEmpty V) (hW : IsEmpty W) {κ : L → α} {κ' : M → α}
    (hκ : ∀ l l', l ≠ l' → (κ l = κ l' ↔ G.pair (Sum.inr l) = Sum.inr l'))
    (hκ' : ∀ l l', l ≠ l' → (κ' l = κ' l' ↔ H.pair (Sum.inr l) = Sum.inr l'))
    (hne : ∀ l l', κ l ≠ κ' l') (x y : L ⊕ M) (hxy : x ≠ y) :
    Sum.elim κ κ' x = Sum.elim κ κ' y ↔ (G.sum H).pair (Sum.inr x) = Sum.inr y := by
  have hl : ∀ a, (G.sum H).pair (Sum.inr (Sum.inl a))
      = Jacobi.Diagram.sumEquiv V W L M (Sum.inl (G.pair (Sum.inr a))) :=
    fun a => Jacobi.Diagram.sum_pair_inl G H (Sum.inr a)
  have hr : ∀ a, (G.sum H).pair (Sum.inr (Sum.inr a))
      = Jacobi.Diagram.sumEquiv V W L M (Sum.inr (H.pair (Sum.inr a))) :=
    fun a => Jacobi.Diagram.sum_pair_inr G H (Sum.inr a)
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [hl, hr, Sum.elim_inl, Sum.elim_inr]
  · rw [hκ a b fun h => hxy (congrArg _ h)]
    rcases G.pair (Sum.inr a) with ⟨v, -⟩ | x
    · exact hV.elim v
    · simp [Jacobi.Diagram.sumEquiv]
  · refine iff_of_false (hne a b) ?_
    rcases G.pair (Sum.inr a) with ⟨v, -⟩ | x
    · exact hV.elim v
    · simp [Jacobi.Diagram.sumEquiv]
  · refine iff_of_false (hne b a).symm ?_
    rcases H.pair (Sum.inr a) with ⟨v, -⟩ | x
    · exact hW.elim v
    · simp [Jacobi.Diagram.sumEquiv]
  · rw [hκ' a b fun h => hxy (congrArg _ h)]
    rcases H.pair (Sum.inr a) with ⟨v, -⟩ | x
    · exact hW.elim v
    · simp [Jacobi.Diagram.sumEquiv]

/-- Stacking diagrams that read chord diagrams reads their product. -/
theorem Reads.mul {D D' : StrandChord.Diagram (Fin m)} {E E' : TangleDiagram (Fin m)}
    (h : Reads D E) (h' : Reads D' E') : Reads (D * D') (E.stack E') := by
  obtain ⟨hV, κ, hκ, hlegs⟩ := h
  obtain ⟨hV', κ', hκ', hlegs'⟩ := h'
  set σ : Fin m × ℕ → Fin m × ℕ := fun z => (z.1, z.2 + D'.count z.1) with hσ
  have hσi : Function.Injective σ := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    simp only [hσ, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact Prod.ext rfl (Nat.add_right_cancel h2)
  have hne : ∀ l l', (κ l).image (Sym2.map σ) ≠ κ' l' := by
    intro l l' he
    obtain ⟨i, hi⟩ := E.legs_cover l
    obtain ⟨i', hi'⟩ := E'.legs_cover l'
    obtain ⟨c, hc, hl⟩ := Diagram.exists_eq_singleton_of_mem_strandLetters D
      (hlegs i ▸ List.mem_map_of_mem hi)
    obtain ⟨c', hc', hl'⟩ := Diagram.exists_eq_singleton_of_mem_strandLetters D'
      (hlegs' i' ▸ List.mem_map_of_mem hi')
    rw [hl, hl', Finset.image_singleton, Finset.singleton_inj] at he
    subst he
    induction c using Sym2.ind with
    | _ u v =>
      have := (D'.mem_points_iff u.1 (u.2 + D'.count u.1)).1
        (Raw.mem_points.2 ⟨_, hc', Sym2.mem_mk_left (σ u) (σ v)⟩)
      omega
  refine ⟨inferInstanceAs (IsEmpty (E.V ⊕ E'.V)),
    Sum.elim (fun l => (κ l).image (Sym2.map σ)) κ', ?_, ?_⟩
  · exact letter_sum E.graph E'.graph hV hV'
      (fun l l' h => (Finset.image_injective (Sym2.map.injective hσi)).eq_iff.trans (hκ l l' h))
      hκ' hne
  · intro i
    change ((E.legs i).map Sum.inl ++ (E'.legs i).map Sum.inr).map _ = _
    rw [Diagram.strandLetters_mul, ← hlegs i, ← hlegs' i, List.map_append, List.map_map,
      List.map_map, List.map_map]
    rfl

/-- The pairs of a diagram on intervals and the chord diagram on strands that it reads. -/
def strandPairs (m : ℕ) : Submodule ℂ
    (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) × ChordAlgebra ℂ (Fin m)) :=
  Submodule.span ℂ {p | ∃ (D : StrandChord.Diagram (Fin m)) (E : TangleDiagram (Fin m)),
    Reads D E ∧ p = (TangleSpace.of ℂ _ E, ChordAlgebra.of ℂ (Fin m) D)}

theorem Reads.mem_strandPairs {D : StrandChord.Diagram (Fin m)} {E : TangleDiagram (Fin m)}
    (h : Reads D E) :
    (TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) E, ChordAlgebra.of ℂ (Fin m) D)
      ∈ strandPairs m :=
  Submodule.subset_span ⟨D, E, h, rfl⟩

/-- **The closure of every strand to its own circle carries the pairs to pairs.** -/
theorem closures_mem_closurePairs {t x} (h : (t, x) ∈ strandPairs m) :
    (t, ChordAlgebra.closures ℂ (id : Fin m → Fin m) (fun i => [i]) x) ∈ closurePairs m := by
  suffices ∀ p ∈ strandPairs m, (p.1, ChordAlgebra.closures ℂ (id : Fin m → Fin m)
      (fun i => [i]) p.2) ∈ closurePairs m from this _ h
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨D, E, hR, rfl⟩ := hp
    exact hR.mem_closurePairs
  | zero => simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; exact (closurePairs m).zero_mem
  | add p q _ _ hp hq =>
    simp only [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk]
    exact add_mem hp hq
  | smul a p _ hp =>
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← Prod.smul_mk]
    exact Submodule.smul_mem _ a hp

/-- **The pairs are closed under products.** -/
theorem mul_mem_strandPairs {t x u y} (h : (t, x) ∈ strandPairs m) (h' : (u, y) ∈ strandPairs m) :
    (t * u, x * y) ∈ strandPairs m := by
  suffices ∀ p ∈ strandPairs m, ∀ q ∈ strandPairs m, (p.1 * q.1, p.2 * q.2) ∈ strandPairs m from
    this _ h _ h'
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨D, E, hR, rfl⟩ := hp
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨D', E', hR', rfl⟩ := hq
      rw [TangleSpace.of_mul_of_eq_of_stack, ← map_mul]
      exact (hR.mul hR').mem_strandPairs
    | zero =>
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero]; exact (strandPairs m).zero_mem
    | add a b _ _ ha hb =>
      simp only [Prod.fst_add, Prod.snd_add, mul_add, ← Prod.mk_add_mk]
      exact add_mem ha hb
    | smul c a _ ha =>
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← Prod.smul_mk]
      exact Submodule.smul_mem _ c ha
  | zero =>
    intro q _
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul]
    exact (strandPairs m).zero_mem
  | add a b _ _ ha hb =>
    intro q hq
    simp only [Prod.fst_add, Prod.snd_add, add_mul, ← Prod.mk_add_mk]
    exact add_mem (ha q hq) (hb q hq)
  | smul c a _ ha =>
    intro q hq
    simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, ← Prod.smul_mk]
    exact Submodule.smul_mem _ c (ha q hq)

end Aarhus

end

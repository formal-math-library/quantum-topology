import Canon.Geometry.Tetrahedron
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# The edges of a tetrahedron and the triples of a 6j-symbol

Costantino calls six half-integers admissible when four of the triples among them are.  These are
the triples of edges of the four faces of a tetrahedron whose edges are numbered by
`Tetrahedron.edgeEnds`, and this determines the numbering up to the names of the vertices.

* `Checks.TetrahedronEdges.isAdmissibleSpinTuple_iff`: six colours are admissible exactly when the
  three colours of every face are.
* `Checks.TetrahedronEdges.forall_iff_exists_perm`: a numbering of the six edges has this property
  exactly when it is that of `edgeEnds` with the vertices renamed.
-/

namespace Checks.TetrahedronEdges

open Tetrahedron QuantumGroup

/-- The colours `b` of the edges `f 0, …, f 5` of a tetrahedron are admissible on its faces: three
edges that miss a common vertex have an admissible triple of colours. -/
def AdmissibleOnFaces (f : Fin 6 → Finset (Fin 4)) (b : Fin 6 → ℚ) : Prop :=
  ∀ i j k, i < j → j < k → (∃ v, v ∉ f i ∧ v ∉ f j ∧ v ∉ f k) →
    IsAdmissibleSpinTriple (b i) (b j) (b k)

/-- The edge with the number `e`, as the set of its two ends. -/
def edge (e : Fin 6) : Finset (Fin 4) := {(edgeEnds e).1, (edgeEnds e).2}

/-- An admissible triple stays one when its first two members are exchanged. -/
theorem swap {x y z : ℚ} : IsAdmissibleSpinTriple x y z ↔ IsAdmissibleSpinTriple y x z := by
  suffices H : ∀ {x y z : ℚ}, IsAdmissibleSpinTriple x y z → IsAdmissibleSpinTriple y x z from
    ⟨H, H⟩
  rintro x y z ⟨⟨l, m, n, hl, hm, hn⟩, h₁, h₂, h₃, N, hN⟩
  exact ⟨⟨m, l, n, hm, hl, hn⟩, by linarith, h₃, h₂, N, by linarith⟩

/-- An admissible triple stays one when its members are exchanged cyclically. -/
theorem rotate {x y z : ℚ} : IsAdmissibleSpinTriple x y z ↔ IsAdmissibleSpinTriple z x y := by
  suffices H : ∀ {x y z : ℚ}, IsAdmissibleSpinTriple x y z → IsAdmissibleSpinTriple z x y from
    ⟨H, fun h => H (H h)⟩
  rintro x y z ⟨⟨l, m, n, hl, hm, hn⟩, h₁, h₂, h₃, N, hN⟩
  exact ⟨⟨n, l, m, hn, hl, hm⟩, by linarith, by linarith, by linarith, N, by linarith⟩

/-- **Six colours are admissible exactly when the three colours of every face are.** -/
theorem isAdmissibleSpinTuple_iff (b : Fin 6 → ℚ) :
    IsAdmissibleSpinTuple b ↔ AdmissibleOnFaces edge b := by
  constructor
  · rintro ⟨h₃, h₀, h₁, h₂⟩ i j k hij hjk h
    have key : ∀ i j k : Fin 6, i < j → j < k → (∃ v, v ∉ edge i ∧ v ∉ edge j ∧ v ∉ edge k) →
        (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (0, 4, 5) ∨ (i, j, k) = (1, 3, 5) ∨
          (i, j, k) = (2, 3, 4) := by decide
    rcases key i j k hij hjk h with e | e | e | e <;> cases e
    exacts [h₃, h₀, swap.1 h₁, rotate.1 h₂]
  · intro h
    exact ⟨h 0 1 2 (by decide) (by decide) ⟨3, by decide⟩,
      h 0 4 5 (by decide) (by decide) ⟨0, by decide⟩,
      swap.1 (h 1 3 5 (by decide) (by decide) ⟨1, by decide⟩),
      rotate.2 (h 2 3 4 (by decide) (by decide) ⟨2, by decide⟩)⟩

/-- The colours `1/2` and `0` make an admissible triple exactly when `1/2` comes never or twice. -/
theorem isAdmissibleSpinTriple_half {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] :
    IsAdmissibleSpinTriple (if p then 1 / 2 else 0) (if q then 1 / 2 else 0)
      (if r then 1 / 2 else 0) ↔ ((p ↔ q) ↔ ¬ r) := by
  have zero : IsAdmissibleSpinTriple 0 0 0 :=
    ⟨⟨0, 0, 0, by simp⟩, by simp, by simp, by simp, 0, by simp⟩
  have two : IsAdmissibleSpinTriple (1 / 2) (1 / 2) 0 :=
    ⟨⟨1, 1, 0, by simp⟩, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  have one : ¬ IsAdmissibleSpinTriple (1 / 2) 0 0 := fun h => absurd h.2.2.2.1 (by norm_num)
  have three : ¬ IsAdmissibleSpinTriple (1 / 2) (1 / 2) (1 / 2) := by
    rintro ⟨-, -, -, -, N, hN⟩
    have h : (3 : ℚ) = (2 * N : ℕ) := by push_cast; linarith
    have h' : 3 = 2 * N := by exact_mod_cast h
    omega
  split_ifs
  · exact iff_of_false three (by tauto)
  · exact iff_of_true two (by tauto)
  · exact iff_of_true (rotate.1 (rotate.1 two)) (by tauto)
  · exact iff_of_false one (by tauto)
  · exact iff_of_true (rotate.1 two) (by tauto)
  · exact iff_of_false (fun h => one (swap.1 h)) (by tauto)
  · exact iff_of_false (fun h => one (rotate.1 h)) (by tauto)
  · exact iff_of_true zero (by tauto)

/-- Three edges of a tetrahedron are those of a face exactly when an even number of them ends at
every vertex. -/
theorem exists_missed_iff : ∀ a ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ b ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ c ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, a ≠ b → a ≠ c → b ≠ c →
    ((∃ v, v ∉ a ∧ v ∉ b ∧ v ∉ c) ↔ ∀ v, ((v ∈ a ↔ v ∈ b) ↔ v ∉ c)) := by
  decide

/-- **The numbering of the edges is determined up to the names of the vertices.**  Let `f 0, …, f 5`
be the six edges of a tetrahedron.  The six colours `b` are admissible exactly when those of every
face are, for all `b`, if and only if `f` is the numbering of `edgeEnds` with the vertices
renamed. -/
theorem forall_iff_exists_perm {f : Fin 6 → Finset (Fin 4)} (hf : Function.Injective f)
    (hcard : ∀ e, (f e).card = 2) :
    (∀ b, IsAdmissibleSpinTuple b ↔ AdmissibleOnFaces f b) ↔
      ∃ σ : Equiv.Perm (Fin 4), ∀ e, f e = (edge e).map σ.toEmbedding := by
  have hmem : ∀ e, f e ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 := fun e =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard e⟩
  have missed : ∀ {i j k : Fin 6}, i ≠ j → i ≠ k → j ≠ k →
      ((∃ v, v ∉ f i ∧ v ∉ f j ∧ v ∉ f k) ↔ ∀ v, ((v ∈ f i ↔ v ∈ f j) ↔ v ∉ f k)) :=
    fun hij hik hjk => exists_missed_iff _ (hmem _) _ (hmem _) _ (hmem _) (hf.ne hij) (hf.ne hik)
      (hf.ne hjk)
  constructor
  · intro h
    have hv : ∀ v, IsAdmissibleSpinTuple fun e => if v ∈ f e then 1 / 2 else 0 := fun v =>
      (h _).2 fun i j k hij hjk hm => isAdmissibleSpinTriple_half.2
        ((missed hij.ne (hij.trans hjk).ne hjk.ne).1 hm v)
    obtain ⟨v₃, h₃⟩ := (missed (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)).2
      fun v => isAdmissibleSpinTriple_half.1 (hv v).1
    obtain ⟨v₀, h₀⟩ := (missed (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide)).2
      fun v => isAdmissibleSpinTriple_half.1 (hv v).2.1
    obtain ⟨v₁, h₁⟩ := (missed (i := 3) (j := 1) (k := 5) (by decide) (by decide) (by decide)).2
      fun v => isAdmissibleSpinTriple_half.1 (hv v).2.2.1
    obtain ⟨v₂, h₂⟩ := (missed (i := 3) (j := 4) (k := 2) (by decide) (by decide) (by decide)).2
      fun v => isAdmissibleSpinTriple_half.1 (hv v).2.2.2
    -- `w u` is missed by the edges of the face opposite to `u`
    obtain ⟨w, hw⟩ : ∃ w : Fin 4 → Fin 4, ∀ u e, u ∉ edge e → w u ∉ f e := by
      refine ⟨![v₀, v₁, v₂, v₃], fun u e => ?_⟩
      fin_cases u <;> fin_cases e <;> simp [edge, edgeEnds, h₀, h₁, h₂, h₃]
    have hinj : Function.Injective w := by
      intro u u' huu
      by_contra hne
      have h5 : ∀ u u' : Fin 4, u ≠ u' →
          3 < (Finset.univ.filter fun e => u ∉ edge e ∨ u' ∉ edge e).card := by decide
      refine (h5 u u' hne).not_ge ((Finset.card_le_card_of_injOn f (fun e he => ?_)
        hf.injOn).trans (b := ((Finset.univ.erase (w u)).powersetCard 2).card) ?_)
      · refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun x hx => ?_, hcard e⟩)
        refine Finset.mem_erase.2 ⟨fun hxw => ?_, Finset.mem_univ _⟩
        rcases (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2 with h' | h'
        exacts [hw u e h' (hxw ▸ hx), hw u' e h' (huu ▸ hxw ▸ hx)]
      · simp
    refine ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.1 hinj), fun e => ?_⟩
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨u, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) x
      refine Finset.mem_map.2 ⟨u, ?_, rfl⟩
      by_contra hu
      exact hw u e hu hx
    · rw [Finset.card_map, hcard]
      revert e
      decide
  · rintro ⟨σ, hσ⟩ b
    rw [isAdmissibleSpinTuple_iff]
    refine forall₅_congr fun i j k _ _ => imp_congr_left ⟨?_, ?_⟩
    · exact fun ⟨v, hv⟩ => ⟨σ v, by simpa [hσ] using hv⟩
    · exact fun ⟨v, hv⟩ => ⟨σ.symm v, by simpa [hσ] using hv⟩

end Checks.TetrahedronEdges

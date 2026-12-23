/-
The triangles of a flag complex round one of its vertices.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagComplex
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The triangles round a vertex

The triangles with a given vertex of a given colour follow one another across their two edges
through that vertex, in a single cycle in which the signs alternate.  The cycle has at least four
triangles, since two triangles with the same three vertices are one.

## Main definitions

* `FieldTheoryResults.Orbifold.FlagComplex.Turns`: the places of the triangles round a vertex in the cycle.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.nonempty_turns`: every vertex of a finite complex has them.
-/

open Function
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold.FlagComplex

variable {X : Type} [TopologicalSpace X] {F : Type} (K : FlagComplex X F)

/-- A neighbour across an edge through a point has the same point. -/
theorem tri_adj {f : F} {y : stdSimplex ℝ (Fin 3)} {j : Fin 3} (hj : y j = 0) :
    K.tri (K.adj j f) y = K.tri f y :=
  (K.eq_iff _ _ _ _).2 ⟨rfl, .symm _ _ (.rel _ _ ⟨j, hj, rfl⟩)⟩

/-- A neighbour across an edge through a vertex has the same vertex. -/
theorem tri_adj_vertex {f : F} {a j : Fin 3} (hj : j ≠ a) :
    K.tri (K.adj j f) (stdSimplex.vertex a) = K.tri f (stdSimplex.vertex a) :=
  K.tri_adj (by simp [stdSimplex.vertex, hj])

/-- The point with equal weights at the three corners. -/
def middle : stdSimplex ℝ (Fin 3) :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩

/-- Neighbours across two edges at a vertex are different triangles. -/
theorem adj_ne_adj (f : F) {a : Fin 3} : K.adj (a + 1) f ≠ K.adj (a + 2) f := by
  intro h
  set g := K.adj (a + 1) f
  have hv : ∀ l, K.tri g (stdSimplex.vertex l) = K.tri f (stdSimplex.vertex l) := fun l => by
    by_cases hl : a + 1 = l
    · rw [h]
      exact K.tri_adj_vertex (hl ▸ (show ∀ a : Fin 3, a + 2 ≠ a + 1 by decide) a)
    · exact K.tri_adj_vertex hl
  have hmid : K.tri g middle = K.tri f middle := K.simplicial g f middle fun l _ => hv l
  have hgf : g = f := by
    have key : ∀ p q, EqvGen (fun p q => ∃ j, (middle : Fin 3 → ℝ) j = 0 ∧ K.adj j p = q) p q →
        p = q := fun p q hgen => by
      induction hgen with
      | rel p q hpq =>
        obtain ⟨j, hj, -⟩ := hpq
        exact absurd (show (1 / 3 : ℝ) = 0 from hj) (by norm_num)
      | refl => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih ih' => exact ih.trans ih'
    exact key _ _ ((K.eq_iff _ _ _ _).1 hmid).2
  have hs := K.positive_adj (a + 1) f
  rw [show K.adj (a + 1) f = f from hgf] at hs
  simp at hs

/-- The next triangle round a vertex of colour `a`. -/
def turnStep (a : Fin 3) (f : F) : F :=
  K.adj (if K.positive f then a + 1 else a + 2) f

/-- A step changes the sign. -/
theorem positive_turnStep (a : Fin 3) (f : F) :
    K.positive (K.turnStep a f) = !K.positive f :=
  K.positive_adj _ f

/-- Steps do not identify triangles. -/
theorem turnStep_injective (a : Fin 3) : Injective (K.turnStep a) := fun f g h => by
  have hs : K.positive f = K.positive g := by
    have := congrArg K.positive h
    rw [positive_turnStep, positive_turnStep] at this
    simpa using this
  have h' := congrArg (K.adj (if K.positive f then a + 1 else a + 2)) h
  unfold turnStep at h'
  rwa [← hs, K.adj_adj, K.adj_adj] at h'

/-- A step keeps the vertex. -/
theorem tri_turnStep_vertex (a : Fin 3) (f : F) :
    K.tri (K.turnStep a f) (stdSimplex.vertex a) = K.tri f (stdSimplex.vertex a) :=
  K.tri_adj_vertex
    ((show ∀ (b : Bool) (a : Fin 3), (if b then a + 1 else a + 2) ≠ a by decide) _ a)

/-- The places of the triangles round the vertex `x` of colour `a` in their cycle of
`2 * number`: even for positive triangles, and one more for the triangle one step on. -/
structure Turns (a : Fin 3) (x : X) where
  /-- Half the number of triangles round the vertex. -/
  number : ℕ
  /-- There are at least four triangles. -/
  two_le : 2 ≤ number
  /-- The place of a triangle. -/
  place : F → ℕ
  /-- Places are below the number of triangles. -/
  place_lt : ∀ f, K.tri f (stdSimplex.vertex a) = x → place f < 2 * number
  /-- The positive triangles have the even places. -/
  even_place : ∀ f, K.tri f (stdSimplex.vertex a) = x → (Even (place f) ↔ K.positive f = true)
  /-- Different triangles have different places. -/
  place_inj : ∀ f g, K.tri f (stdSimplex.vertex a) = x → K.tri g (stdSimplex.vertex a) = x →
    place f = place g → f = g
  /-- A step goes to the next place. -/
  place_turnStep : ∀ f, K.tri f (stdSimplex.vertex a) = x →
    place (K.turnStep a f) = (place f + 1) % (2 * number)

/-- The triangles round a vertex form one cycle. -/
theorem nonempty_turns [Finite F] (a : Fin 3) {x : X}
    (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x) : Nonempty (K.Turns a x) := by
  classical
  obtain ⟨f₀, hf₀, hpos⟩ : ∃ f₀, K.tri f₀ (stdSimplex.vertex a) = x ∧ K.positive f₀ = true := by
    obtain ⟨f, hf⟩ := hx
    cases h : K.positive f
    · exact ⟨K.adj (a + 1) f, (K.tri_adj_vertex
          ((show ∀ a : Fin 3, a + 1 ≠ a by decide) a)).trans hf,
        by rw [K.positive_adj, h]; rfl⟩
    · exact ⟨f, hf, h⟩
  set σ := K.turnStep a with hσ
  set q := minimalPeriod σ f₀
  have hq0 : 0 < q :=
    minimalPeriod_pos_of_mem_periodicPts ((K.turnStep_injective a).mem_periodicPts f₀)
  have hsign : ∀ n, (Even n ↔ K.positive (σ^[n] f₀) = true) := fun n => by
    induction n with
    | zero => simp [hpos]
    | succ n ih =>
      rw [iterate_succ_apply', hσ, positive_turnStep, Nat.even_add_one, ih, ← hσ]
      cases K.positive (σ^[n] f₀) <;> simp
  have hqev : Even q := (hsign q).2 (by rw [iterate_minimalPeriod]; exact hpos)
  obtain ⟨p, hp⟩ := hqev
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have hq2 : q = 2 := by omega
    have h2 : σ (σ f₀) = f₀ := by
      have := iterate_minimalPeriod (f := σ) (x := f₀)
      rwa [show minimalPeriod σ f₀ = 2 from hq2] at this
    have h1 : σ f₀ = K.adj (a + 1) f₀ := by simp [hσ, turnStep, hpos]
    have h3 : σ (σ f₀) = K.adj (a + 2) (σ f₀) := by
      rw [h1, hσ, turnStep, K.positive_adj, hpos]
      rfl
    rw [h3, h1] at h2
    exact K.adj_ne_adj f₀ (by rw [← h2, K.adj_adj, h2])
  have hround : ∀ n, K.tri (σ^[n] f₀) (stdSimplex.vertex a) = x := fun n => by
    induction n with
    | zero => exact hf₀
    | succ n ih => rw [iterate_succ_apply', hσ, tri_turnStep_vertex, ← hσ, ih]
  have hclosed : ∀ n j, j ≠ a → ∃ m, σ^[m] f₀ = K.adj j (σ^[n] f₀) := fun n j hj => by
    by_cases hd : j = if K.positive (σ^[n] f₀) then a + 1 else a + 2
    · exact ⟨n + 1, by rw [iterate_succ_apply', hd]; rfl⟩
    · obtain ⟨m, hm⟩ : ∃ m, σ^[m + 1] f₀ = σ^[n] f₀ :=
        ⟨n + q - 1, by rw [show n + q - 1 + 1 = n + q by omega, iterate_add_apply,
          iterate_minimalPeriod]⟩
      refine ⟨m, ?_⟩
      have hs := K.positive_turnStep a (σ^[m] f₀)
      rw [← hσ, ← iterate_succ_apply' σ, hm] at hs
      have hj' : j = if K.positive (σ^[m] f₀) then a + 1 else a + 2 := by
        rw [hs] at hd
        exact (show ∀ (b : Bool) (a j : Fin 3), j ≠ a →
            ¬(j = if !b then a + 1 else a + 2) → j = if b then a + 1 else a + 2 by decide)
          _ a j hj hd
      rw [← hm, iterate_succ_apply']
      show _ = K.adj j (K.adj _ (σ^[m] f₀))
      rw [← hj', K.adj_adj]
  have hall : ∀ f, K.tri f (stdSimplex.vertex a) = x → ∃ n, n < q ∧ σ^[n] f₀ = f := by
    intro f hf
    have hgen := ((K.eq_iff _ _ _ _).1 (hf₀.trans hf.symm)).2
    have key : ∀ g h, EqvGen (fun g h => ∃ j, (stdSimplex.vertex a : Fin 3 → ℝ) j = 0 ∧
        K.adj j g = h) g h → ((∃ n, σ^[n] f₀ = g) ↔ ∃ n, σ^[n] f₀ = h) := by
      intro g h hgh
      induction hgh with
      | rel g h hgh =>
        obtain ⟨j, hj, rfl⟩ := hgh
        have hja : j ≠ a := by rintro rfl; simp [stdSimplex.vertex] at hj
        refine ⟨fun ⟨n, hn⟩ => hn ▸ hclosed n j hja, fun ⟨n, hn⟩ => ?_⟩
        obtain ⟨m, hm⟩ := hclosed n j hja
        exact ⟨m, by rw [hm, hn, K.adj_adj]⟩
      | refl => exact Iff.rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih ih' => exact ih.trans ih'
    obtain ⟨n, hn⟩ := (key _ _ hgen).1 ⟨0, rfl⟩
    exact ⟨n % q, Nat.mod_lt _ hq0, by rw [iterate_mod_minimalPeriod_eq, hn]⟩
  let place : F → ℕ := fun f =>
    if hf : ∃ n, n < q ∧ σ^[n] f₀ = f then hf.choose else 0
  have hplace : ∀ f, K.tri f (stdSimplex.vertex a) = x →
      place f < q ∧ σ^[place f] f₀ = f := fun f hf => by
    simp only [place, dif_pos (hall f hf)]
    exact (hall f hf).choose_spec
  refine ⟨⟨p, hp2, place, fun f hf => by have := (hplace f hf).1; omega, fun f hf => ?_,
    fun f g hf hg h => by rw [← (hplace f hf).2, h, (hplace g hg).2], fun f hf => ?_⟩⟩
  · rw [hsign, (hplace f hf).2]
  · have hg : K.tri (σ f) (stdSimplex.vertex a) = x := (K.tri_turnStep_vertex a f).trans hf
    rw [show 2 * p = q by omega]
    refine iterate_injOn_Iio_minimalPeriod (hplace _ hg).1 (Nat.mod_lt _ hq0) ?_
    show σ^[place (σ f)] f₀ = σ^[(place f + 1) % minimalPeriod σ f₀] f₀
    rw [(hplace _ hg).2, iterate_mod_minimalPeriod_eq, iterate_succ_apply', (hplace f hf).2]

end FieldTheoryResults.Orbifold.FlagComplex

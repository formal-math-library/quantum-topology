/-
Chord diagrams representing the series `Δν · Z(T)`.
-/
import Canon.Aarhus.Proofs.FramingLift
import Mathlib.Data.Fintype.List

/-!
# Representatives of the series `Δν · Z(T)`

The series `Δν` is a combination of chord diagrams on the strands, so it is the first entry of
pairs of a diagram and its closure.  The integral `Z(T)` without framing is the deframing of the
raw sum of the chord diagrams with their coefficients, so any closure of `Δν` times the raw sum
may be used to compute the reduced closure.

## Main results

* `Aarhus.exists_parallelNu_mem_closurePairs`: a closure of `Δν`.
* `Aarhus.rawTerm T d`: the raw sum, with `Aarhus.deframe_rawTerm`.
* `Aarhus.IsReducedClosure.of_deframe`: the reduced closure from any series of pairs that deframes
  to `Δν · Z(T)`.
-/

open scoped Manifold

noncomputable section

open Jacobi Jacobi.TangleDiagram Finset

namespace Aarhus

open Kontsevich Kontsevich.stringLinkIntegral

variable {m : ℕ}

/-- The span of the diagrams on a skeleton without trivalent vertices. -/
def vertexless {S : Type} (κ : S → SiteKind) : Submodule ℂ (TangleSpace ℂ κ) :=
  Submodule.span ℂ {x | ∃ D : TangleDiagram S, IsEmpty D.V ∧ x = TangleSpace.of ℂ κ D}

/-- A combination of diagrams without trivalent vertices has a closure. -/
theorem exists_mem_closurePairs_of_mem_vertexless
    {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hx : x ∈ vertexless fun _ : Fin m => SiteKind.interval) :
    ∃ X, (x, X) ∈ closurePairs m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hV, rfl⟩ := hx
    have hp : ∀ l, ∃ l', D.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
      rcases h : D.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
      · exact hV.elim v
      · exact ⟨l', rfl⟩
    choose p hp using hp
    have hpp : ∀ l, p (p l) = l := fun l =>
      Sum.inr_injective (by rw [← hp, ← hp, D.graph.pair_pair])
    set e := Fintype.equivFin D.L
    refine ⟨_, of_mem_closurePairs D (fun l => min (e l : ℕ) (e (p l) : ℕ)) fun l l' hne => ?_⟩
    beta_reduce
    rw [hp, Sum.inr.injEq]
    constructor
    · intro h
      rcases min_choice (e l : ℕ) (e (p l) : ℕ) with h1 | h1 <;>
        rcases min_choice (e l' : ℕ) (e (p l') : ℕ) with h2 | h2 <;>
          rw [h1, h2] at h <;> have := e.injective (Fin.val_injective h)
      · exact absurd this hne
      · rw [this, hpp]
      · exact this
      · rw [← hpp l, ← hpp l', this] at hne
        exact absurd rfl hne
    · rintro rfl
      rw [hpp, min_comm]
  | zero => exact ⟨0, (closurePairs m).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨X, hX⟩ := hx
    obtain ⟨Y, hY⟩ := hy
    exact ⟨X + Y, by rw [← Prod.mk_add_mk]; exact add_mem hX hY⟩
  | smul r x _ hx =>
    obtain ⟨X, hX⟩ := hx
    exact ⟨r • X, by rw [← Prod.smul_mk]; exact Submodule.smul_mem _ r hX⟩

/-- **The parallels of `ν` have a closure**: they are combinations of chord diagrams. -/
theorem exists_parallelNu_mem_closurePairs (m d : ℕ) :
    ∃ U, (GradedCompletion.component _ d (parallelNu m), U) ∈ closurePairs m := by
  refine exists_mem_closurePairs_of_mem_vertexless ?_
  rw [parallelNu, GradedCompletion.component_mk]
  change parallelStrands ℂ m (checkedStringLinkIntegral.lineNu d) ∈ _
  unfold checkedStringLinkIntegral.lineNu humpPower
  induction ((Ring.inverse (framedIntegral.toFramed (integral hump)) ^ 1) d : ChordDiagram.Space ℂ 1)
      using Submodule.Quotient.induction_on with
  | _ a =>
  set φ := ((parallelStrands ℂ m).comp ((TangleSpace.connSum ℂ (fun _ : Unit => SiteKind.interval)
      () (Or.inl rfl)).flip (TangleSpace.of ℂ _ (TangleDiagram.empty Unit)))).comp (ofChordSpace ℂ)
  suffices hφ : (vertexless fun _ : Fin m => SiteKind.interval).mkQ.comp φ = 0 from
    (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hφ _)
  refine ChordDiagram.Space.hom_ext fun A => (Submodule.Quotient.mk_eq_zero _).2 ?_
  obtain ⟨u, hu, rfl⟩ := A.exists_mk
  change parallelStrands ℂ m (TangleSpace.connSum ℂ _ () _ (ofChordSpace ℂ _)
    (TangleSpace.of ℂ _ (TangleDiagram.empty Unit))) ∈ _
  rw [ofChordSpace_of_mk, TangleSpace.connSum_of_of]
  erw [TangleSpace.lift_of]
  exact Submodule.sum_mem _ fun f _ => Submodule.subset_span
    ⟨_, inferInstanceAs (IsEmpty (Fin 0 ⊕ Empty)), rfl⟩

/-- The raw term of degree `d` of the integral `Z(T)`: the chord diagrams with their
coefficients, before deframing. -/
def rawTerm (T : TangleB m 0) (d : ℕ) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  ∑ᶠ W : Fin m → List (Fin d × Bool), coefficient T d W • ofFeet W

theorem finite_setOf_isFeetCode (m d : ℕ) :
    {W : Fin m → List (Fin d × Bool) | IsFeetCode W}.Finite :=
  (Set.Finite.pi fun _ : Fin m =>
    (Set.finite_coe_iff.1 (inferInstanceAs (Finite {l : List (Fin d × Bool) // l.Nodup}))
      : {l : List (Fin d × Bool) | l.Nodup}.Finite)).subset fun _ hW i _ => hW.1 i

/-- The deframing of the raw term is the term without framing. -/
theorem deframe_rawTerm (T : TangleB m 0) (d : ℕ) :
    TangleSpace.deframe ℂ (Set.univ : Set (Fin m)) (rawTerm T d) = unframedTerm T d := by
  have hsub : (Function.support fun W : Fin m → List (Fin d × Bool) =>
      coefficient T d W • ofFeet W) ⊆ {W | IsFeetCode W} := fun W hW => by
    by_contra hc
    exact hW (by simp [coefficient_eq_zero_of_not_isFeetCode T hc])
  rw [rawTerm, map_finsum _ ((finite_setOf_isFeetCode m d).subset hsub), unframedTerm]
  refine finsum_congr fun W => ?_
  by_cases hW : IsFeetCode W
  · rw [map_smul, deframe_ofFeet hW]
  · rw [coefficient_eq_zero_of_not_isFeetCode T hW, zero_smul, zero_smul, map_zero]

/-- **Any representatives compute the reduced closure**: it is enough that some series of pairs
deframes to `Δν · Z(T)`. -/
theorem IsReducedClosure.of_deframe {T : TangleB m 0}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (x : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    (Y : ChordDiagram.Space.Completed ℂ m)
    (hx : ∀ d, (x d, (Y d : ChordDiagram.Space ℂ m)) ∈ closurePairs m)
    (hd : ∀ d, TangleSpace.deframe ℂ (Set.univ : Set (Fin m)) (x d) = unframedClosing T d)
    (hL : (List.finRange m).foldr
        (fun i z => ChordDiagram.Completed.connectedSum i
          (Ring.inverse (integral hump) ^ numMaxima T i) z)
        (ChordDiagram.Space.Completed.toReduced ℂ m Y) = finalIntegral L) :
    IsReducedClosure T L := by
  refine ⟨framedIntegral.toFramed (ChordDiagram.Space.Completed.toReduced ℂ m Y), fun d => ?_, ?_⟩
  · rw [← hd d, show ((framedIntegral.toFramed (ChordDiagram.Space.Completed.toReduced ℂ m Y)) d
        : ChordDiagram.Space ℂ m) = ChordDiagram.deframe ℂ m (Y d : ChordDiagram.Space ℂ m) from
      ChordDiagram.unframedSection_toReduced ℂ (Y d : ChordDiagram.Space ℂ m)]
    exact deframe_mem_closurePairs (hx d)
  · rwa [show ChordDiagram.Space.Completed.toReduced ℂ m
      (framedIntegral.toFramed (ChordDiagram.Space.Completed.toReduced ℂ m Y))
        = ChordDiagram.Space.Completed.toReduced ℂ m Y from funext fun d => Subtype.ext
      (ChordDiagram.toReduced_unframedSection ℂ _)]

/-- The series `Δν` times the raw integral deframes to `Δν · Z(T)`. -/
theorem deframe_sum_parallelNu_mul_rawTerm (T : TangleB m 0) (d : ℕ) :
    TangleSpace.deframe ℂ (Set.univ : Set (Fin m)) (∑ p ∈ antidiagonal d,
      GradedCompletion.component _ p.1 (parallelNu m) * rawTerm T p.2) = unframedClosing T d := by
  rw [map_sum, unframedClosing]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TangleSpace.deframe_mul, deframe_parallelNu, deframe_rawTerm]

end Aarhus

end

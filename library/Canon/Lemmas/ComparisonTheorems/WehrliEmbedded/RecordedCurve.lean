/-
Every smoothing is recorded by a curve, up to the names of its loops.
-/
import Canon.Khovanov.Mutation.EmbeddedType
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ChordSmoothing
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.GradedFunctor

/-!
# Curves with a given record

For every smoothing there is a curve in the disc all of whose records are this smoothing, up to the
names of the loops.  So a functor that forgets the embedding is essentially surjective.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_isSmoothing_nonempty_iso`
* `ComparisonTheorems.WehrliEmbedded.ForgetsEmbedding.essSurj`
-/

open Set Metric Function CategoryTheory FurtherNotions BarNatan BarNatan.CylinderCobordism
open KhovanovB.Wehrli

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {p : Fin k → ℂ}

/-- Points of the unit circle at increasing angles within one turn are different, and they are
numbered counterclockwise. -/
theorem injective_exp_angles {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    (∀ i, ‖Complex.exp (θ i * Complex.I)‖ = 1) ∧
      Injective (fun i => Complex.exp (θ i * Complex.I)) ∧ ∀ i j l, i < j → j < l →
        0 < side (Complex.exp (θ i * Complex.I)) (Complex.exp (θ j * Complex.I))
          (Complex.exp (θ l * Complex.I)) := by
  refine ⟨fun i => Complex.norm_exp_ofReal_mul_I _, fun i j h => ?_, fun i j l hij hjl =>
    side_exp_pos (hθ hij) (hθ hjl) (hθ' l i)⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : θ i = θ j + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 := Real.pi_pos
  have h3 : (n : ℝ) < 1 := by nlinarith [hθ' i j]
  have h4 : (-1 : ℝ) < n := by nlinarith [hθ' j i]
  obtain rfl : n = 0 := by
    have h3 : n < 1 := by exact_mod_cast h3
    have h4 : -1 < n := by exact_mod_cast h4
    omega
  exact hθ.injective (by simpa using h1)

/-- **Every smoothing comes from a curve**: there is a curve in the disc such that every smoothing
that records it is the given one up to the names of the loops. -/
theorem exists_isSmoothing_nonempty_iso (hp : ∀ i, ‖p i‖ = 1) (hinj : Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) (O : Smoothing k) :
    ∃ T, IsSmoothing (range p) T ∧
      ∀ (X : Smoothing k) (γ : X.Loop → Set ℂ), RecordsCurve p T X γ → Nonempty (X.Iso O) := by
  obtain ⟨T, c, hT, hc, hc1, hpc⟩ := exists_isSmoothing hp hinj h O
  refine ⟨T, hT, fun X γ hX => ?_⟩
  have hends : ∀ i, p i ≠ p (O.pair i) := fun i e => O.pair_ne i (hinj e).symm
  have hseg : ∀ i, segment ℝ (p i) (p (O.pair i)) ∈ pieces T := fun i =>
    hpc.ge (Or.inl ⟨i, rfl⟩)
  have hcomp : ∀ i, connectedComponentIn T (p i) = segment ℝ (p i) (p (O.pair i)) := fun i => by
    obtain ⟨x, hx, hxi⟩ := hseg i
    have hi : p i ∈ connectedComponentIn T x := hxi.ge (left_mem_segment ℝ _ _)
    rw [← hxi, connectedComponentIn_eq hi]
  have hpair : ∀ i, X.pair i = O.pair i := fun i => by
    have h1 := hX.2.1 i
    rw [hcomp] at h1
    by_contra hne
    have h2 : p (X.pair i) ∈ ball (0 : ℂ) 1 := openSegment_subset_ball_of_ne
      (mem_closedBall_zero_iff.2 (hp _).le) (mem_closedBall_zero_iff.2 (hp _).le) (hends i)
      (mem_openSegment_of_ne_left_right (fun e => X.pair_ne i (hinj e).symm)
        (fun e => hne (hinj e).symm) h1)
    exact (mem_ball_zero_iff.1 h2).ne (hp _)
  have hcirc : {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1} = range c := by
    ext K
    constructor
    · rintro ⟨hK, hK1⟩
      rcases hpc.le hK with ⟨i, rfl⟩ | hK
      · exact absurd (hp i) (mem_ball_zero_iff.1 (hK1 (left_mem_segment ℝ _ _))).ne
      · exact hK
    · rintro ⟨l, rfl⟩
      exact ⟨hpc.ge (Or.inr ⟨l, rfl⟩), (hc1 l).1⟩
  have h2 := hX.2.2
  rw [hcirc] at h2
  exact ⟨⟨hpair, ((Equiv.Set.univ X.Loop).symm.trans h2.equiv).trans (Equiv.ofInjective c hc).symm⟩⟩

/-- **A functor that forgets the embedding is essentially surjective.** -/
theorem ForgetsEmbedding.essSurj {F : EmbeddedCobEll (range p) ⥤ CobEll k}
    (hF : ForgetsEmbedding p F) (hp : ∀ i, ‖p i‖ = 1) (hinj : Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) : F.EssSurj where
  mem_essImage Y := by
    obtain ⟨T, hT, hTX⟩ := exists_isSmoothing_nonempty_iso hp hinj h (smoothing Y)
    obtain ⟨-, γ, hγ, -⟩ := hF
    obtain ⟨a⟩ := hTX _ _ (hγ (.of T hT))
    exact ⟨.of T hT, ⟨(ShiftedEll.forget k).mapIso (shiftedIso a 0)⟩⟩

end ComparisonTheorems.WehrliEmbedded

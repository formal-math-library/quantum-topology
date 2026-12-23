/-
Every smoothing is that of a curve in the disc.
-/
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.Underlying.Functor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ChordSmoothing

/-!
# Every smoothing is drawn in the disc

Let `b 0, …, b (k - 1)` be points of the unit circle in counterclockwise order.  Every crossingless
pairing of these points with finitely many loops is that of a curve in the disc, made of chords and
of small circles.  So the functor that forgets how a surface lies in the cylinder is essentially
surjective.

## Main results

* `BarNatan.Underlying.exists_iso_smoothing`: every smoothing is that of a curve, up to the names of
  its loops.
* `BarNatan.Underlying.essSurj_forget`: the functor is essentially surjective.
-/

open CategoryTheory Set Metric Function FurtherNotions

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3 ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg) (hn : ∀ i, ‖b i‖ = 1)
include hn

/-- **Every smoothing is drawn in the disc**: it is that of a curve, up to the names of its
loops. -/
theorem exists_iso_smoothing (O : BarNatan.Smoothing k) :
    ∃ (S : Set ℂ) (hS : IsSmoothing (range b) S), Nonempty ((smoothing hb hS).Iso O) := by
  have he : ∀ i, Complex.exp ((b i).arg * Complex.I) = b i := fun i => by
    simpa [hn i] using Complex.norm_mul_exp_arg_mul_I (b i)
  have hinj := injective_of_strictMono_arg hb
  obtain ⟨S, c, hS, hc, hcb, hpS⟩ := exists_isSmoothing hn hinj (fun i j l hij hjl => by
    rw [← he i, ← he j, ← he l]
    exact side_exp_pos (hb hij) (hb hjl) (by
      linarith [Complex.neg_pi_lt_arg (b i), Complex.arg_le_pi (b l)])) O
  refine ⟨S, hS, ⟨⟨fun i => ?_, ?_⟩⟩⟩
  · have h : connectedComponentIn S (b i) = segment ℝ (b i) (b (O.pair i)) := by
      obtain ⟨x, -, hx⟩ : segment ℝ (b i) (b (O.pair i)) ∈ pieces S := hpS ▸ Or.inl ⟨i, rfl⟩
      rw [← hx]
      exact (connectedComponentIn_eq (hx ▸ left_mem_segment ℝ _ _)).symm
    have h2 := (mem_component_iff hinj hS (i := i) (j := O.pair i)).1
      (h ▸ right_mem_segment ℝ _ _)
    exact (h2.resolve_left (O.pair_ne i)).symm
  · have hmem : ∀ l, c l ∈ pieces S ∧ Disjoint (c l) (sphere 0 1) := fun l =>
      ⟨hpS ▸ Or.inr ⟨l, rfl⟩, disjoint_left.2 fun z hz hz1 =>
        (mem_ball.1 ((hcb l).1 hz)).ne (mem_sphere.1 hz1)⟩
    refine (Equiv.ofBijective (fun l => (⟨c l, hmem l⟩ : (smoothing hb hS).Loop))
      ⟨fun l l' h => hc (Subtype.ext_iff.1 h), ?_⟩).symm
    rintro ⟨K, hK, hK'⟩
    rcases hpS ▸ hK with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · exact absurd (mem_sphere_zero_iff_norm.2 (hn i))
        (disjoint_left.1 hK' (left_mem_segment ℝ _ _))
    · exact ⟨l, rfl⟩

/-- **The functor that forgets the embedding is essentially surjective.** -/
theorem essSurj_forget {B : Set ℂ} (hB : range b = B) : (forget hb hB).EssSurj where
  mem_essImage O := by
    subst hB
    obtain ⟨S, hS, ⟨e⟩⟩ := exists_iso_smoothing hb hn (Cob3.smoothing O)
    exact ⟨EmbeddedCob3.of S hS, ⟨Cob3.homMk (Cobordism.ofIso e),
      Cob3.homMk (Cobordism.ofIso e.symm), congrArg Cob3.homMk (Cobordism.ofIso_comp_ofIso_symm e),
      congrArg Cob3.homMk (Cobordism.ofIso_symm_comp_ofIso e)⟩⟩

end BarNatan.Underlying

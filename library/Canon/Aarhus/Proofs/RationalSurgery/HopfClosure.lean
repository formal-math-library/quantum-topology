/-
The Kontsevich integral of the Hopf link as a closure of diagrams on two intervals.
-/
import Canon.Aarhus.Proofs.ClosingPairs
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Kontsevich.ClosedBraid.Drinfeld
import Canon.Lemmas.KZAssociator.Rescale
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking
import Canon.Lemmas.StrandChord.JucysMurphy
import Canon.StrandChord.Associator.Proofs.KnizhnikZamolodchikov

/-!
# The Kontsevich integral of the Hopf link

The Hopf link is the closed braid of `σ₁²` on two strands. Both components are unknots and their
linking number is `1`. With framing zero its framed Kontsevich integral is the closure of the
exponential of the chord between two intervals times the parallels of `ν`.

## Main results

* `Aarhus.hopfLink`: the Hopf link.
* `Aarhus.linkingNumber_hopfLink`, `Aarhus.isotopicB_component_hopfLink`: its linking number and
  its components.
* `Aarhus.framedLinkIntegral_hopfLink_mem_closurePairs`: its framed Kontsevich integral.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi StrandChord Kontsevich
open GradedCompletion (component)

/-- The word `σ₁²` on two strands. -/
def hopfWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)]

theorem strandPerm_hopfWord : Braid.strandPerm hopfWord = 1 := by decide

theorem existsUnique_sameCycle_hopfWord (k : Fin 2) :
    ∃! c : Fin 2, (Braid.strandPerm hopfWord).SameCycle (id c) k := by
  simp only [strandPerm_hopfWord, Equiv.Perm.sameCycle_one, id_eq]
  exact ⟨k, rfl, fun _ h => h⟩

/-- The Hopf link: the closed braid of `σ₁²`, each component starting in its own slot. -/
def hopfLink : Link3 2 :=
  Braid.ClosedBraid.closedBraid hopfWord id existsUnique_sameCycle_hopfWord

theorem isClosedBraidFrom_hopfLink : Braid.IsClosedBraidFrom hopfWord id hopfLink :=
  Braid.ClosedBraid.isClosedBraidFrom_closedBraid _ _ _

/-- The two components of the Hopf link have linking number `1`. -/
theorem linkingNumber_hopfLink : hopfLink.linkingNumber 0 1 = 1 := by
  rw [ReshetikhinTuraev.linkingNumber_eq_linkingMatrix isClosedBraidFrom_hopfLink (by decide)]
  decide

/-- Each component of the Hopf link is an unknot. -/
theorem isotopicB_component_hopfLink (i : Fin 2) :
    (hopfLink.component i).IsotopicB Knot.unknot := by
  set r : Fin 1 → ℝ → ℝ := fun _ θ => (Braid.ClosedBraid.strandPos hopfWord i θ).1 with hr
  set z : Fin 1 → ℝ → ℝ := fun _ θ => (Braid.ClosedBraid.strandPos hopfWord i θ).2 with hz
  have hc := Braid.ClosedBraid.contDiff_strandPos hopfWord i
  have hp : ∀ θ, 0 < (Braid.ClosedBraid.strandPos hopfWord i θ).1 := fun θ =>
    lt_of_lt_of_le one_pos (Braid.ClosedBraid.one_le_strandPos_fst hopfWord i θ)
  have hper : ∀ θ, Braid.ClosedBraid.strandPos hopfWord i (θ + 2 * Real.pi) =
      Braid.ClosedBraid.strandPos hopfWord i θ := fun θ => by
    rw [Braid.ClosedBraid.strandPos_add_two_pi, strandPerm_hopfWord, Equiv.Perm.one_apply]
  have hh : Braid.ConfHomotopic (1 : Equiv.Perm (Fin 1)) r z (fun _ _ => 1) (fun _ _ => 0) := by
    refine ⟨fun u a θ => (1 - u) * r a θ + u, fun u a θ => (1 - u) * z a θ, fun a => ?_,
      fun a => ?_, fun u hu => ⟨fun a => ?_, fun a => ?_, fun a θ => ?_, fun θ a b _ _ => ?_,
        fun a θ => ?_, fun a θ => ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact ((contDiff_const.sub contDiff_fst).mul (hc.fst.comp contDiff_snd)).add contDiff_fst
    · exact (contDiff_const.sub contDiff_fst).mul (hc.snd.comp contDiff_snd)
    · exact (contDiff_const.mul hc.fst).add contDiff_const
    · exact contDiff_const.mul hc.snd
    · have h1 := Braid.ClosedBraid.one_le_strandPos_fst hopfWord i θ
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hu.2)
      simp only [hr]
      linarith
    · exact Subsingleton.elim a b
    · simp only [hr, hper]
    · simp only [hz, hper]
    · simp
    · simp
    · simp
    · simp
  refine Braid.ClosedBraid.isotopic_of_confHomotopic hh (fun _ => 0)
    (fun k => ⟨0, by rw [Subsingleton.elim k 0], fun c _ => Subsingleton.elim _ _⟩) _ _
    (fun c t => ?_) fun c t => ?_
  · have hd : Function.minimalPeriod (Braid.strandPerm hopfWord) i = 1 := by
      rw [strandPerm_hopfWord, Equiv.Perm.coe_one, Function.minimalPeriod_id]
    rw [Knot.Link.component_apply, hopfLink, Braid.ClosedBraid.closedBraid_apply]
    simp only [id_eq, hd, Equiv.Perm.coe_one, Function.minimalPeriod_id, hr, hz]
  · rw [Subsingleton.elim c 0]
    simp [Knot.unknot, Knot.unknotCurve, Braid.ClosedBraid.cyl, Function.minimalPeriod_id]

/-- The chord between the two intervals. -/
def hopfChord : TangleDiagram (Fin 2) :=
  SmallDiagram.strandChord 0 1

theorem degree_hopfChord : hopfChord.degree = 1 := by
  rfl

/-- The exponential of the chord between the two intervals. -/
def chordExp : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin 2 => SiteKind.interval)) :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨TangleSpace.of ℂ _ hopfChord, Submodule.subset_span ⟨hopfChord, degree_hopfChord, rfl⟩⟩)

theorem reads_hopfChord : Reads (StrandChord.Diagram.chord (0 : Fin 2) 1) hopfChord := by
  obtain ⟨g, -, -, hg⟩ := StrandChord.Diagram.exists_strandLetters_prod_chord
    [((0 : Fin 1), (0 : Fin 2), (1 : Fin 2))] (by simp) (by simp)
  refine ⟨inferInstanceAs (IsEmpty Empty), fun _ => g 0, fun l l' h => ?_, fun i => ?_⟩
  · change g 0 = g 0 ↔ Sum.inr (Equiv.swap (0 : Fin 2) 1 l) = Sum.inr l'
    have hs : ∀ a b : Fin 2, a ≠ b → Equiv.swap (0 : Fin 2) 1 a = b := by decide
    exact iff_of_true rfl (congrArg Sum.inr (hs l l' h))
  · have h := hg i
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [h]
    fin_cases i <;> simp [hopfChord, SmallDiagram.strandChord]

theorem one_mem_strandPairs :
    ((1 : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval)), (1 : ChordAlgebra ℂ (Fin 2))) ∈
      strandPairs 2 := by
  have h : Reads (1 : StrandChord.Diagram (Fin 2)) (TangleDiagram.empty (Fin 2)) :=
    ⟨inferInstanceAs (IsEmpty Empty), fun l => l.elim, fun l => l.elim, fun i => by
      simp [TangleDiagram.empty, StrandChord.Diagram.strandLetters]⟩
  rw [← map_one (ChordAlgebra.of ℂ (Fin 2))]
  exact h.mem_strandPairs

/-- The exponential of the chord between the intervals and that of the chord between the strands
are pairs, degree by degree. -/
theorem chordExp_mem_strandPairs (d : ℕ) :
    (component _ d chordExp, component (ChordAlgebra.degreePart ℂ (Fin 2)) d
      (GradedCompletion.exp (CompletedChordAlgebra.ofDiagram ℂ
        (StrandChord.Diagram.chord (0 : Fin 2) 1)))) ∈ strandPairs 2 := by
  have hc : CompletedChordAlgebra.ofDiagram ℂ (StrandChord.Diagram.chord (0 : Fin 2) 1) =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℂ (Fin 2)) 1
        ⟨ChordAlgebra.of ℂ (Fin 2) (StrandChord.Diagram.chord 0 1), by
          simpa [StrandChord.Diagram.degree_chord] using ChordAlgebra.of_mem_degreePart ℂ (Fin 2)
            (StrandChord.Diagram.chord (0 : Fin 2) 1)⟩ := by
    apply GradedCompletion.ext
    intro e
    rw [GradedCompletion.component_ofHomogeneous, CompletedChordAlgebra.component_ofDiagram]
    simp [StrandChord.Diagram.degree_chord]
  rw [hc, chordExp, GradedCompletion.component_exp_ofHomogeneous_one,
    GradedCompletion.component_exp_ofHomogeneous_one, ← Prod.smul_mk]
  refine Submodule.smul_mem _ _ ?_
  induction d with
  | zero => simpa using one_mem_strandPairs
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact mul_mem_strandPairs ih reads_hopfChord.mem_strandPairs

/-- The Knizhnik–Zamolodchikov series scaled to parameter `1`, at the two chords, is the
Knizhnik–Zamolodchikov associator. -/
theorem evalChords_rescale_phi :
    CompletedChordAlgebra.evalChords ℂ 1
        (Associator.rescale (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (Fin 2) KZ.phi) =
      kzAssociator := by
  apply Subtype.ext
  unfold kzAssociator
  rw [CompletedChordAlgebra.coe_evalChords, CompletedChordAlgebra.coe_evalChords,
    Associator.eval_rescale]
  simp

/-- The first component of the image of `σ₁²`: the exponential of the chord. -/
theorem val_left_braidRep_hopfWord {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (h : IsAssociator ℂ Φ) :
    (StrandChord.braidRep h 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk hopfWord))).left.val =
      GradedCompletion.exp (CompletedChordAlgebra.ofDiagram ℂ
        (StrandChord.Diagram.chord (0 : Fin 2) 1)) := by
  have hw : Braid.BraidGroup.mk 2 (FreeGroup.mk hopfWord) = BraidRep.coil 1 ^ (1 + 1) := by
    rw [BraidRep.coil_succ, BraidRep.coil_zero, map_one, one_mul, pow_succ, pow_one]
    rfl
  rw [hw, BraidRep.left_braidRep_coil_pow h 1]
  simp [BraidRep.allChords, Fin.sum_univ_two]

/-- **The Kontsevich integral of the Hopf link.** With framing zero it is the closure of the
exponential of the chord between two intervals times the parallels of `ν`. -/
theorem framedLinkIntegral_hopfLink_mem_closurePairs
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (hL : L.toLink.IsotopicB hopfLink) (h0 : ∀ c, L.framing c = 0) (d : ℕ) :
    (component _ d (chordExp * parallelNu 2),
      (framedLinkIntegral L d : ChordDiagram.Space ℂ 2)) ∈ closurePairs 2 := by
  have hKZ : IsAssociator ℂ kzAssociator := isAssociator_kzAssociator_proved.1
  have hw : ∀ c, L.framing c = ReshetikhinTuraev.linkingMatrix hopfWord
      (ReshetikhinTuraev.Component.mk hopfWord (id c))
      (ReshetikhinTuraev.Component.mk hopfWord (id c)) := by
    intro c
    rw [h0]
    fin_cases c <;> decide
  rw [framedLinkIntegral_eq_closures_evalChords hKZ
    Associator.isDrinfeldAssociator_one_rescale_phi isClosedBraidFrom_hopfLink L hL hw
    (comp := id) (o := fun i => [i]) (fun s i => mem_singleton_comp_iff s i)
    (fun i => List.nodup_singleton i) (fun i => List.mem_singleton_self i)
    (fun i => by simp [strandPerm_hopfWord]) d,
    val_left_braidRep_hopfWord, evalChords_rescale_phi]
  refine closures_mem_closurePairs ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, prod_mk_sum]
  exact Submodule.sum_mem _ fun q _ =>
    mul_mem_strandPairs (chordExp_mem_strandPairs q.1) (parallelNu_mem_strandPairs q.2)

end Aarhus

end

import Canon.Lemmas.FiniteTypeFoundations.Associator.DegreeOne
import Canon.Lemmas.Kontsevich.ClosedBraid.BraidSeries
import Canon.Lemmas.Kontsevich.Combinatorial.FramingLift
import Canon.Lemmas.Kontsevich.Combinatorial.NormalizedFraming
import Canon.Lemmas.Kontsevich.Combinatorial.NuReduced
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll
import Canon.Lemmas.StrandChord.ClosureBijective

/-!
# The zigzag does not see the orientation of its strand

Turning all strands of an associator upside down gives the inverse of an associator, and turning
the zigzag of the first gives that of the second. Without framing the closed zigzag does not
depend on the associator; neither zigzag has a term of degree one, and closing one strand loses
nothing. So the zigzag is its own turned image.

## Main results

* `FiniteTypeFoundations.isAssociator_turned`: the associator of the turned strands.
* `FiniteTypeFoundations.turn_zigzag`: the zigzag is its own turned image.
* `FiniteTypeFoundations.glue_zigzag_turned`: the zigzag of a strand directed downwards.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix addStrand double delete permute)
open GradedCompletion (component)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The image of `Φ` with its strands in the opposite order under turning all of them. -/
def turned (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 3) :=
  glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) (pull R ![some 2, some 1, some 0] Φ)

omit [Algebra ℚ R] in
/-- A cabled copy of the turned series is a turned cabled copy. -/
theorem pull_turned {ι : Type*} [DecidableEq ι] [Fintype ι] (f g : ι → Option (Fin 3))
    (hg : ∀ c, (f c).bind ![some 2, some 1, some 0] = g c) :
    pull R f (turned Φ) = glue R (fun a : ι => (a, 0)) (fun _ => true) (pull R g Φ) := by
  rw [turned, ← CompletedChordAlgebra.glue_turnAll_pull, CompletedChordAlgebra.pull_pull]
  exact congrArg (fun h => glue R _ _ (pull R h Φ)) (funext hg)

/-- **Turning the strands of an associator gives an associator.** -/
theorem isAssociator_turned (h : IsAssociator R Φ) : IsAssociator R (turned Φ) := by
  have hone : ∀ {ι : Type} [DecidableEq ι],
      glue R (fun a : ι => (a, 0)) (fun _ => true) (1 : CompletedChordAlgebra R ι) = 1 :=
    fun {ι} _ => CompletedChordAlgebra.glue_turnAll_one
  have hdel : ∀ j : Fin 3, delete R j (turned Φ) = 1 := by
    intro j
    have e : ∃ f : Fin 2 → Option (Fin 3), (∀ c, f c ≠ some j) ∧
        delete R j (turned Φ) = pull R f (turned Φ) :=
      ⟨fun c => some (j.succAbove c), fun c => by simp [Fin.succAbove_ne], rfl⟩
    obtain ⟨f, hf, e⟩ := e
    rw [e, pull_turned f (fun c => (f c).bind ![some 2, some 1, some 0]) fun _ => rfl]
    rw [h.pull_eq_one (fun c => (f c).bind ![some 2, some 1, some 0]) (Fin.rev j) ?_, hone]
    have key : ∀ (j : Fin 3) (v : Option (Fin 3)),
        v ≠ some j → v.bind ![some 2, some 1, some 0] ≠ some (Fin.rev j) := by decide
    exact fun c => key j _ (hf c)
  have hperm : permute R (Equiv.swap 0 2) (turned Φ) =
      glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ := by
    refine (pull_turned _ some ?_).trans (by rw [CompletedChordAlgebra.pull_some])
    decide
  have hid : turned Φ = glue R (fun a : Fin 3 => (a, 0)) (fun _ => true)
      (pull R ![some 2, some 1, some 0] Φ) := rfl
  have hskew : pull R ![some 2, some 1, some 0] Φ = permute R (Equiv.swap 0 2) Φ :=
    congrArg (fun f => pull R f Φ) (by decide)
  refine ⟨hdel 0, hdel 1, hdel 2, ?_, ?_, ?_, ?_⟩
  · rw [hperm, hid, ← CompletedChordAlgebra.glue_turnAll_mul, hskew, h.mul_permute, hone]
  · rw [hperm, hid, ← CompletedChordAlgebra.glue_turnAll_mul, hskew, h.permute_mul, hone]
  · have hpent := congrArg
      (fun x => glue R (fun a : Fin 4 => (a, 0)) (fun _ => true)
        (pull R ![some 3, some 2, some 1, some 0] x)) h.pentagon
    simp only [map_mul, CompletedChordAlgebra.glue_turnAll_mul] at hpent
    have e : ∀ (f g k : Fin 4 → Option (Fin 3)),
        (∀ c, (f c).bind ![some 2, some 1, some 0] = g c) →
        (∀ c, (![some 3, some 2, some 1, some 0] c : Option (Fin 4)).bind k = g c) →
        glue R (fun a : Fin 4 => (a, 0)) (fun _ => true)
          (pull R ![some 3, some 2, some 1, some 0] (pull R k Φ)) = pull R f (turned Φ) := by
      intro f g k hf hk
      rw [pull_turned f g hf, CompletedChordAlgebra.pull_pull]
      exact congrArg (fun h => glue R _ _ (pull R h Φ)) (funext hk)
    simp only [addStrand, double] at hpent ⊢
    rw [e _ _ _ (fun _ => rfl) ?_, e _ _ _ (fun _ => rfl) ?_, e _ _ _ (fun _ => rfl) ?_,
      e _ _ _ (fun _ => rfl) ?_, e _ _ _ (fun _ => rfl) ?_] at hpent
    · rw [← mul_assoc] at hpent
      exact hpent
    all_goals decide
  · have hex := congrArg
      (fun x => glue R (fun a : Fin 3 => (a, 0)) (fun _ => true)
        (pull R ![some 0, some 2, some 1] x)) h.hexagon
    simp only [map_mul, CompletedChordAlgebra.glue_turnAll_mul, permute, double,
      CompletedChordAlgebra.pull_pull] at hex ⊢
    have er : ∀ i j a b : Fin 3, i ≠ j → a ≠ b →
        Finset.univ.filter (fun c => (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3)) c =
          some i) = {a} →
        Finset.univ.filter (fun c => (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3)) c =
          some j) = {b} →
        glue R (fun a : Fin 3 => (a, 0)) (fun _ => true)
          (pull R ![some 0, some 2, some 1] (rMatrix R i j).val) = (rMatrix R a b).val :=
      fun i j a b hij hab ha hb => by
        rw [show pull R ![some 0, some 2, some 1] (rMatrix R i j).val = (rMatrix R a b).val from
          congrArg Units.val (pullU_rMatrix_of_filter R ![some 0, some 2, some 1] hij ha hb),
          CompletedChordAlgebra.glue_turnAll_rMatrix hab]
    rw [er 0 2 0 1 (by decide) (by decide) (by decide) (by decide),
      er 0 1 0 2 (by decide) (by decide) (by decide) (by decide),
      CompletedChordAlgebra.glue_turnAll_pull _ (rMatrix R (0 : Fin 2) 1).val,
      CompletedChordAlgebra.glue_turnAll_rMatrix (by decide)] at hex
    rw [pull_turned _ _ fun _ => rfl, pull_turned _ _ fun _ => rfl, hid]
    have et : ∀ (f g : Fin 3 → Option (Fin 3)), (∀ c, f c = g c) →
        glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) (pull R f Φ) =
          glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) (pull R g Φ) := fun f g hfg => by
      rw [funext hfg]
    have ed : ∀ (f g : Fin 3 → Option (Fin 2)), (∀ c, f c = g c) →
        pull R f (rMatrix R (0 : Fin 2) 1).val = pull R g (rMatrix R (0 : Fin 2) 1).val :=
      fun f g hfg => by rw [funext hfg]
    simp only [← mul_assoc] at hex
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (et _ _ ?_) (ed _ _ ?_)) (et _ _ ?_)).trans
      (hex.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (et _ _ ?_)) rfl))
    all_goals decide

/-- Turning all strands of `Φ` gives the inverse of the turned associator. -/
theorem turn_eq_inverse (h : IsAssociator R Φ) :
    glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ = Ring.inverse (turned Φ) := by
  have h₂ := isAssociator_turned h
  rw [← h₂.val_unit, Ring.inverse_unit]
  show _ = permute R (Equiv.swap 0 2) (turned Φ)
  refine Eq.symm ((pull_turned _ some ?_).trans (by rw [CompletedChordAlgebra.pull_some]))
  decide

/-- The closed zigzag without framing does not depend on the associator, and so neither does
the zigzag. -/
theorem zigzag_congr {K : Type*} [Field K] [Algebra ℚ K] {Φ Φ' : CompletedChordAlgebra K (Fin 3)}
    (h : IsAssociator K Φ) (h' : IsAssociator K Φ')
    (hc : CompletedChordAlgebra.IsComulSquare K Φ)
    (hc' : CompletedChordAlgebra.IsComulSquare K Φ') :
    StrandChord.zigzag K Φ = StrandChord.zigzag K Φ' := by
  have := algebraRat.charZero K
  obtain rfl : ‹Algebra ℚ K› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hred : ChordDiagram.Space.Completed.toReduced K 1
      (circleClosure K (StrandChord.zigzag K Φ)) =
      ChordDiagram.Space.Completed.toReduced K 1 (circleClosure K (StrandChord.zigzag K Φ')) := by
    rw [← Kontsevich.ParenthesizedDiagram.toReduced_humpValue_eq_zigzag,
      ← Kontsevich.ParenthesizedDiagram.toReduced_humpValue_eq_zigzag]
    exact Kontsevich.ParenthesizedDiagram.toReduced_humpValue_eq h' h
  have ho : ∀ s i : Fin 1, s ∈ (fun _ : Fin 1 => [(0 : Fin 1)]) i ↔ (fun _ => 0) s = i :=
    fun s i => by simp [Subsingleton.elim s 0, Subsingleton.elim i 0]
  have hcl : ∀ (Ψ : CompletedChordAlgebra K (Fin 3)) d,
      (circleClosure K (StrandChord.zigzag K Ψ) d : ChordDiagram.Space K 1) =
      ChordAlgebra.closures K (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => [0])
        (component (ChordAlgebra.degreePart K (Fin 1)) d (StrandChord.zigzag K Ψ)) := by
    intro Ψ d
    rw [circleClosure_apply, ← ChordAlgebra.closures_eq_closure K
      (comp := fun _ : Fin 1 => (0 : Fin 1)) (o := fun _ : Fin 1 => [(0 : Fin 1)])
      (fun s => List.mem_singleton.2 (Subsingleton.elim s 0))]
  have key : circleClosure K (StrandChord.zigzag K Φ) =
      circleClosure K (StrandChord.zigzag K Φ') := by
    refine ChordDiagram.Space.Completed.eq_of_toReduced_eq_of_comul _ _ ?_ ?_ ?_ ?_ ?_ hred
    · rw [hcl, component_zero_zigzag h]
      exact ChordAlgebra.closures_one K ho fun _ => List.nodup_singleton 0
    · rw [hcl, component_zero_zigzag h']
      exact ChordAlgebra.closures_one K ho fun _ => List.nodup_singleton 0
    · intro d
      simp only [hcl]
      exact (isComulSquare_zigzag hc).comul_closures _ _ d
    · intro d
      simp only [hcl]
      exact (isComulSquare_zigzag hc').comul_closures _ _ d
    · intro c
      rw [hcl, hcl, component_one_zigzag (component_one_of_isAssociator h),
        component_one_zigzag (component_one_of_isAssociator h')]
  refine GradedCompletion.ext fun d => (ChordAlgebra.closure_single_bijective (R := K)).injective ?_
  rw [← circleClosure_apply, ← circleClosure_apply, key]

/-- **The zigzag does not see the orientation of its strand.** -/
theorem turn_zigzag {K : Type*} [Field K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}
    (h : IsAssociator K Φ) (hG : IsGroupLike Φ) :
    glue K (fun a : Fin 1 => (a, 0)) (fun _ => true) (StrandChord.zigzag K Φ) =
      StrandChord.zigzag K Φ := by
  rw [glue_turnAll_zigzag (isAssociator_turned h) (turn_eq_inverse h)]
  exact (zigzag_congr h (isAssociator_turned h) hG.isComulSquare
    ((hG.isComulSquare.pull _).glue _ _)).symm

/-- The strand directed downwards at both ends has the zigzag too. -/
theorem glue_zigzag_turned {K : Type*} [Field K] [Algebra ℚ K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (h : IsAssociator K Φ) (hG : IsGroupLike Φ) :
    glue K ![((0 : Fin 1), 0), (0, 1), (0, 2)] ![true, false, true] Φ =
      StrandChord.zigzag K Φ := by
  conv_rhs => rw [← turn_zigzag h hG]
  exact (CompletedChordAlgebra.glue_glue K (by decide) (fun _ _ hab => (Prod.mk.inj hab).1) _ _
    (by decide) (fun _ => Subsingleton.elim _ _) (by decide) (by decide) Φ).symm

end FiniteTypeFoundations

end

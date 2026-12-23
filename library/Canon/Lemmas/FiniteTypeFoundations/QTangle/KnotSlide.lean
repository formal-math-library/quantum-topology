import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# A series on one strand slides along the component

An element of the chord algebra of one strand, placed on a piece of a component, is after gluing
the same element placed on the component, above everything else.

## Main results

* `FiniteTypeFoundations.commute_pull_single`: an element on one strand is central.
* `FiniteTypeFoundations.glue_pull_single_mul`: it slides out of a gluing.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]

/-- The strand of a one-strand element placed on `t`. -/
def singleStrand (t : ι) : ι → Option (Fin 1) := fun a => if a = t then some 0 else none

omit [Fintype ι] in
theorem singleStrand_eq_some_iff (t a : ι) (i : Fin 1) :
    singleStrand t a = some i ↔ t = a := by
  rw [Fin.eq_zero i, singleStrand]
  split_ifs with h
  · simp [h]
  · simp [Ne.symm h]

/-- An element on one strand lies on that strand. -/
theorem pull_single_mem_supportedOn (t : ι) (x : ChordAlgebra R (Fin 1)) :
    ChordAlgebra.pull R (singleStrand t) x ∈ ChordAlgebra.supportedOn R {t} :=
  ChordAlgebra.supportedOn_mono (fun a ha => by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp ha
    exact ((singleStrand_eq_some_iff t a i).mp hi).symm)
    (ChordAlgebra.pull_mem_supportedOn (singleStrand t) x)

/-- An element on one strand commutes with every element. -/
theorem commute_pull_single (t : ι) (x : ChordAlgebra R (Fin 1)) (u : ChordAlgebra R ι) :
    Commute (ChordAlgebra.pull R (singleStrand t) x) u := by
  have h := ChordAlgebra.commute_pull_of_mem_supportedOn (R := R) (some : ι → Option ι) t u
    (ChordAlgebra.supportedOn_mono (fun a ha => by
      simp only [Set.mem_singleton_iff] at ha
      simp [ha]) (pull_single_mem_supportedOn t x))
  rw [ChordAlgebra.pull_some] at h
  exact h.symm

variable [Fintype κ] {p : ι → κ × ℕ} (hp : Function.Injective p)
include hp

/-- An element on one piece glues to the element on the component. -/
theorem glue_pull_single (t : ι) (x : ChordAlgebra R (Fin 1)) :
    ChordAlgebra.glue R p (fun _ => false) (ChordAlgebra.pull R (singleStrand t) x) =
      ChordAlgebra.pull R (singleStrand (p t).1) x := by
  rw [ChordAlgebra.glue_pull_of_injective (e := fun _ => t)
      (fun a i => singleStrand_eq_some_iff t a i) hp,
    ChordAlgebra.pull_eq_glue_of_injective (e := fun _ => (p t).1)
      (fun a i => singleStrand_eq_some_iff (p t).1 a i)]
  exact ChordAlgebra.glue_congr_of_mem_supportedOn (p := fun _ : Fin 1 => ((p t).1, 0))
    (q := fun _ : Fin 1 => p t) (fun a b _ => Subsingleton.elim a b)
    (fun a b _ => Subsingleton.elim a b) (S := Set.univ) (fun _ _ => rfl)
    (fun a _ b _ _ hlt => absurd hlt (lt_irrefl _)) (fun _ _ => rfl)
    (ChordAlgebra.mem_supportedOn_univ x)

/-- **An element on one piece slides to the top of the component.** -/
theorem glue_pull_single_mul (t : ι) (x : ChordAlgebra R (Fin 1)) (u : ChordAlgebra R ι) :
    ChordAlgebra.glue R p (fun _ => false) (ChordAlgebra.pull R (singleStrand t) x * u) =
      ChordAlgebra.pull R (singleStrand (p t).1) x *
        ChordAlgebra.glue R p (fun _ => false) u := by
  let q : ι → ι × ℕ := fun a =>
    if (p a).1 = (p t).1 ∧ (p a).2 ≤ (p t).2 then (t, (p a).2) else (a, 0)
  have hq : Function.Injective q := by
    intro a b hab
    simp only [q] at hab
    split_ifs at hab with ha hb hb <;> rw [Prod.mk.injEq] at hab
    · exact hp (Prod.ext (ha.1.trans hb.1.symm) hab.2)
    · exact absurd ⟨by rw [← hab.1], by rw [← hab.1]⟩ hb
    · exact absurd ⟨by rw [hab.1], by rw [hab.1]⟩ ha
    · exact hab.1
  have hsite : ∀ a, (p (q a).1).1 = (p a).1 := fun a => by
    simp only [q]
    split_ifs with ha
    · exact ha.1.symm
    · rfl
  have hglue : ∀ v, ChordAlgebra.glue R p (fun _ => false) v = ChordAlgebra.glue R p
      (fun _ => false) (ChordAlgebra.glue R q (fun _ => false) v) := fun v => by
    refine (ChordAlgebra.glue_glue R hq hp (fun _ => false) (fun _ => false) (q := p)
      (t := fun _ => false) hp (fun a => (hsite a).symm) ?_ (fun _ => rfl) v).symm
    intro a b hab hlt
    by_cases ha : (p a).1 = (p t).1 ∧ (p a).2 ≤ (p t).2
    · by_cases hb : (p b).1 = (p t).1 ∧ (p b).2 ≤ (p t).2
      · refine Or.inr ?_
        simp only [q, if_pos ha, if_pos hb]
        exact ⟨trivial, hlt⟩
      · refine Or.inl ?_
        simp only [q, if_pos ha, if_neg hb]
        have : ¬ (p b).2 ≤ (p t).2 := fun hle => hb ⟨hab.symm.trans ha.1, hle⟩
        omega
    · by_cases hb : (p b).1 = (p t).1 ∧ (p b).2 ≤ (p t).2
      · exact absurd ⟨hab.trans hb.1, by omega⟩ ha
      · exact Or.inl (by simpa only [q, if_neg ha, if_neg hb] using hlt)
  set w := ChordAlgebra.glue R q (fun _ => false) u with hw
  have h1 : ChordAlgebra.glue R q (fun _ => false) (ChordAlgebra.pull R (singleStrand t) x * u) =
      ChordAlgebra.pull R (singleStrand t) x * w := by
    rw [ChordAlgebra.glue_mul_of_last hq (S := {t}) (fun b hb => ⟨rfl, fun a hne hab => ?last⟩)
      (pull_single_mem_supportedOn t x) u,
      ChordAlgebra.glue_eq_self_of_mem_supportedOn hq (S := {t}) (fun a ha => ?self)
      (pull_single_mem_supportedOn t x)]
    case last =>
      rw [Set.mem_singleton_iff] at hb
      subst hb
      simp only [q, le_refl, and_self, if_true] at hab ⊢
      split_ifs with ha
      · exact lt_of_le_of_ne ha.2 fun e => hne (hp (Prod.ext ha.1 e))
      · simp only [if_neg ha] at hab
        exact absurd hab hne
    case self =>
      rw [Set.mem_singleton_iff] at ha
      subst ha
      simp [q]
  have hsupp : w ∈ ChordAlgebra.supportedOn R
      {a | a = t ∨ ¬ ((p a).1 = (p t).1 ∧ (p a).2 ≤ (p t).2)} := by
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hq _ (ChordAlgebra.mem_supportedOn_univ u))
    rintro a ⟨b, -, rfl⟩
    simp only [q]
    split_ifs with hb
    · exact Or.inl rfl
    · exact Or.inr hb
  rw [hglue, h1, (commute_pull_single t x w).eq,
    ChordAlgebra.glue_mul_of_supportedOn hp ?_ hsupp (pull_single_mem_supportedOn t x),
    ← (hglue u), glue_pull_single hp, (commute_pull_single _ x _).symm.eq]
  rintro a (rfl | ha) b hb hab <;> rw [Set.mem_singleton_iff] at hb <;> subst hb
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl (not_le.mp fun hle => ha ⟨hab, hle⟩)

/-- A series on one piece slides to the top of the component. -/
theorem completed_glue_pull_single_mul (t : ι) (x : CompletedChordAlgebra R (Fin 1))
    (u : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.glue R p (fun _ => false)
        (CompletedChordAlgebra.pull R (singleStrand t) x * u) =
      CompletedChordAlgebra.pull R (singleStrand (p t).1) x *
        CompletedChordAlgebra.glue R p (fun _ => false) u := by
  apply GradedCompletion.ext
  intro d
  rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_pull, glue_pull_single_mul hp]

end FiniteTypeFoundations

end

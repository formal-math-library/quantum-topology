/-
Chords, discs and signs of a link with one component are those of the knot.
-/
import Canon.KnotContact.ConormalDGA.Links
import Canon.Lemmas.KnotContact.OrientedSigns

/-!
# Discs of links with one component

Chords and discs of a link with one component are those of the knot.  If the chords are
nondegenerate, the discs have the same signs.

## Main definitions

* `KnotContact.Links.chordEquiv K`, `KnotContact.Links.discEquiv`: the chords and discs.
* `KnotContact.Links.knotCap`: the capping operators.

## Main results

* `KnotContact.Links.hasSign_discEquiv`: the signs are the same.
-/

noncomputable section

namespace KnotContact

open scoped ContDiff
open SingularInstanton

namespace Links

variable (K : SpaceKnot)

/-- The chords of a knot are those of the link with this one component. -/
def chordEquiv : ReebChord K ≃ Chord (n := 1) K where
  toFun c := ⟨0, 0, c.start, c.length, c.length_pos, c.start_mem, c.finish_mem⟩
  invFun c := ⟨c.start, c.length, c.length_pos,
    by have h := c.start_mem; rwa [Subsingleton.elim c.source 0] at h,
    by have h := c.finish_mem; rwa [Subsingleton.elim c.target 0] at h⟩
  left_inv _ := rfl
  right_inv c := Chord.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl rfl

/-- The cylinders over the chords are the same. -/
theorem cylinder_chordEquiv (c : ReebChord K) : (chordEquiv K c).cylinder = chordCylinder c := rfl

/-- The asymptotic conditions at a puncture are the same. -/
theorem isAsymptoticTo_iff (u : ℂ → Phase) (x σ : ℝ) (c : ReebChord K) :
    IsAsymptoticTo u x σ c ↔ IsAsymptoticToCylinder u x σ (chordEquiv K c).cylinder := by
  have hc : ‖c.start.2‖ = 1 := by
    obtain ⟨-, -, h, -⟩ := c.start_mem
    exact h
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have e : ∀ (w : ℂ) (v : Space), ‖(chordCylinder c w).2‖⁻¹ • (v - a • (chordCylinder c w).2) =
      (Real.exp (c.length / Real.pi * w.re))⁻¹ • v - a • c.start.2 := fun w v => by
    have h : ‖(chordCylinder c w).2‖ = Real.exp (c.length / Real.pi * w.re) := by
      simp [chordCylinder, norm_smul, hc]
    rw [h, smul_sub, smul_comm _ a, chordCylinder, inv_smul_smul₀ (Real.exp_ne_zero _)]
  simp only [cylinder_chordEquiv, e]

variable {K} {J : Phase → Phase →L[ℝ] Phase}

/-- The discs of a knot are those of the link with this one component. -/
def discEquiv : ConeDisc K J ≃ Disc (n := 1) K J where
  toFun D := ⟨D.arity, D.puncture, D.puncture_strictMono, D.toFun, chordEquiv K D.positive,
    fun i => chordEquiv K (D.negative i), D.contDiffOn, D.fibre_ne_zero, D.holomorphic,
    fun s hs => ⟨0, D.boundary s hs⟩, (isAsymptoticTo_iff K _ _ _ _).1 D.asymptotic_positive,
    fun i => (isAsymptoticTo_iff K _ _ _ _).1 (D.asymptotic_negative i), D.cylindrical⟩
  invFun D := ⟨D.arity, D.puncture, D.puncture_strictMono, D.toFun, (chordEquiv K).symm D.positive,
    fun i => (chordEquiv K).symm (D.negative i), D.contDiffOn, D.fibre_ne_zero, D.holomorphic,
    fun s hs => by
      obtain ⟨j, hj⟩ := D.boundary s hs
      rwa [Subsingleton.elim j 0] at hj,
    (isAsymptoticTo_iff K _ _ _ _).2 (by simpa using D.asymptotic_positive),
    fun i => (isAsymptoticTo_iff K _ _ _ _).2 (by simpa using D.asymptotic_negative i),
    D.cylindrical⟩
  left_inv _ := rfl
  right_inv D := by simp

/-- Families over the chords of the link are families over those of the knot. -/
theorem surjective_comp_chordEquiv (Z : Chord (n := 1) K → Sort*) :
    Function.Surjective fun (f : ∀ c, Z c) (c : ReebChord K) => f (chordEquiv K c) := fun g =>
  ⟨Equiv.piCongrLeft Z (chordEquiv K) g, funext fun c => Equiv.piCongrLeft_apply_apply _ _ _ c⟩

/-- The capping operators of a chord are the same. -/
def capEquiv (c : ReebChord K) :
    CappingOperator J (chordEquiv K c) ≃ KnotContact.CappingOperator J c where
  toFun C := ⟨C.frame, C.potential, C.orientation, C.contDiff_frame, C.lagrangian,
    C.contDiffOn_potential, C.cylindrical, C.static, C.surjective, C.finrank_eq⟩
  invFun C := ⟨C.frame, C.potential, C.orientation, C.contDiff_frame, C.lagrangian,
    C.contDiffOn_potential, C.cylindrical, C.static, C.surjective, C.finrank_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (D : ConeDisc K J)

/-- The linearised equations have the same boundary conditions. -/
theorem boundaryFrame_discEquiv : (discEquiv D).boundaryFrame = D.boundaryFrame :=
  funext fun _ => Fin.sum_univ_one _

/-- The linearised equations have the same unknowns. -/
theorem sections_discEquiv : (discEquiv D).sections = D.sections :=
  congrArg (fun F => discSections D.puncture F (radialVector J D.positive))
    (boundaryFrame_discEquiv D)

/-- The same discs are regular. -/
theorem isRegular_discEquiv : (discEquiv D).IsRegular ↔ D.IsRegular := by
  rw [Disc.IsRegular, sections_discEquiv]
  rfl

/-- The same equations orient a rigid disc. -/
theorem isSymmetryFraming_discEquiv (Q : Fin 3 → (ℂ → Vec) → ℝ) :
    (discEquiv D).IsSymmetryFraming Q ↔ D.IsSymmetryFraming Q := by
  rw [Disc.IsSymmetryFraming, sections_discEquiv]
  rfl

variable (cap : ∀ c : Chord (n := 1) K, CappingOperator J c)

/-- The capping operators of the chords of a knot. -/
def knotCap (c : ReebChord K) : KnotContact.CappingOperator J c :=
  capEquiv c (cap (chordEquiv K c))

/-- The boundary conditions of a capped disc are the same. -/
theorem cappedFrame_discEquiv (ε s : ℝ) :
    (discEquiv D).cappedFrame cap ε s = D.cappedFrame (knotCap cap) ε s := by
  rw [Disc.cappedFrame, boundaryFrame_discEquiv]
  rfl

/-- The sign of a disc of the link is that for all equations that carry the orientations. -/
theorem hasSign_discEquiv_iff (σ : ℤˣ) : (discEquiv D).HasSign cap σ ↔
    ∀ (P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ)
      (hP : ∀ c, (knotCap cap c).IsPositive (P c)),
        D.HasFramedSign (fun c => (knotCap cap c).framed (hP c)) σ := by
  have e {P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
      (hP : ∀ c, (knotCap cap c).IsPositive (P c)) (ε Φ) : (discEquiv D).IsGauge cap ε Φ ↔
      ((knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)).IsGauge
        ((knotCap cap D.positive).framed (hP _)).toEndOperator
        (fun i => ((knotCap cap (D.negative i)).framed (hP _)).toEndOperator) ε Φ := by
    rw [Disc.IsGauge]
    simp only [cappedFrame_discEquiv]
    rfl
  have hs := isSymmetryFraming_discEquiv D
  have hsurj := (chordEquiv K).surjective
  constructor
  · rintro ⟨h, H⟩ P hP
    refine ⟨h.imp fun Q => (hs Q).1, fun Q hQ => ?_⟩
    obtain ⟨P, rfl⟩ := surjective_comp_chordEquiv (K := K)
      (fun c => Fin (c.degree + 2) → (ℂ → Vec) → ℝ) P
    have H := H Q ((hs Q).2 hQ) P (hsurj.forall.2 hP)
    simp only [e hP] at H
    exact H
  · intro H
    choose P hP using fun c => (knotCap cap c).exists_isPositive
    refine ⟨(H P hP).1.imp fun Q => (hs Q).2, fun Q hQ P hP => ?_⟩
    have hP := hsurj.forall.1 hP
    have H := (H (fun c => P (chordEquiv K c)) hP).2 Q ((hs Q).1 hQ)
    simp only [e hP]
    exact H

/-- The signs of the discs are the same, if the chords are nondegenerate. -/
theorem hasSign_discEquiv (h : HasMorseChords K) (σ : ℤˣ) :
    (discEquiv D).HasSign cap σ ↔ D.HasSign (knotCap cap) σ := by
  choose P hP using fun c => (knotCap cap c).exists_isPositive
  simp only [hasSign_discEquiv_iff, ← ConeDisc.hasSign_iff_framed h]
  exact ⟨fun H => H P hP, fun H _ _ => H⟩

end Links

end KnotContact

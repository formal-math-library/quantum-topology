/-
The sign of an exact turn does not change along the gluings at the three corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnGlue
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.GluedPotential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel

/-!
# The sign of a turn along gluing

Where orientations after an exact turn are a sign times the orientations before it, gluing at any
of the three corners relates the signs for the two triples of ends by the two signs of gluing.

## Main results

* `FarFloer.Signs.IsExactTurn.exists_static`: a static model of a turned static potential.
* `FarFloer.Signs.IsExactTurn.mul_incomingSign`, `FarFloer.Signs.IsExactTurn.mul_outgoingSign`,
  `FarFloer.Signs.IsExactTurn.mul_cornerSign`: the relation at each corner.
-/

open scoped Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate)
open FarFloer.ContactIndependence.TriangleOrientation (incomingBorder outgoingBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A static potential on the strip with a framing seen in a window. -/
theorem exists_static_framed_windowed {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) :
    ∃ (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) (ρ : ℝ),
      IsPotential a b S ∧ IsStatic a b 1 S ∧ IsModelFraming f S ∧ IsWindowed f ρ := by
  obtain ⟨S, hS, hR⟩ := exists_static_potential a b
  obtain ⟨f, ρ, hf, hw⟩ := exists_framing_windowed
    ((stripModel d).realises a b S ha hb hS) ((stripModel d).isFredholm a b S ha hb hS)
  exact ⟨S, f, ρ, hS, hR, hf, hw⟩

namespace IsExactTurn

variable {φ : ℝ × ℝ → ℝ} {l m r : ℤ × ℤ} {R : ℝ} {k : ℤ} {a b c a' b' c' : Fin d → ℝ}

/-- **A turned static potential is a static potential**, off the triangle by a choice. -/
theorem exists_static (h : IsExactTurn φ l m r R)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsTrianglePotential a b c S) {R' : ℝ}
    (hR : IsTriangleStaticPotential a b c R' S) :
    ∃ S₁, EqOn S₁ (phasePotential φ k S) triangleStrip ∧
      IsTrianglePotential (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b) (shiftEnd (k * r.1) c) S₁ ∧
      IsTriangleStaticPotential (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
        (shiftEnd (k * r.1) c) (max R' (R + 1)) S₁ := by
  classical
  let S₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    if p ∈ triangleStrip then phasePotential φ k S p
    else if p.2 ≤ 0 then diagI (shiftEnd (k * l.1) a) else diagI (shiftEnd (k * r.1) c)
  have he : EqOn S₁ (phasePotential φ k S) triangleStrip := fun p hp => by simp [S₁, hp]
  have hR1 : 1 ≤ max R' (R + 1) := hR.1.trans (le_max_left _ _)
  have hst := h.static (k := k) hR
  refine ⟨S₁, he, (h.isTrianglePotential hS).congr he, hR1, fun s t =>
    ⟨fun ht => ?_, fun ht => ?_, fun hs ht => ?_⟩⟩
  · by_cases hp : ((s, t) : ℝ × ℝ) ∈ triangleStrip
    · rw [he hp]
      exact ((hst s hp.1.1 t (by rw [abs_of_nonpos (by linarith)]; linarith)).1 (by linarith)).1
    · simp [S₁, hp, show t ≤ 0 by linarith]
  · by_cases hp : ((s, t) : ℝ × ℝ) ∈ triangleStrip
    · rw [he hp]
      exact (hst s hp.1.1 t (by rw [abs_of_nonneg (by linarith)]; linarith)).2 (by linarith)
    · simp [S₁, hp, show ¬t ≤ 0 by linarith]
  · have hτ : ((s, t) : ℝ × ℝ).2 < 0 := show t < 0 by linarith
    have hp := (cornerPoint_mem (show ((s, t) : ℝ × ℝ) ∈ strip from ⟨hs, mem_univ _⟩) hτ).1
    rw [cornerPotential, he hp]
    exact ((hst s hs t (by rw [abs_of_nonpos (by linarith)]; linarith)).1 (by linarith)).2

variable (h : IsExactTurn φ l m r R) {s s' : SignFunction d} {sgn₀ sgn₁ τ₀ τ₁ : SignFunction d}
  {η₀ η₁ κ κ' : ℤ}
include h

/-- **The sign of a turn along the first corner.** -/
theorem mul_incomingSign (ha' : IsGeneric a') (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (hs₁ : IsModelSign a' a s)
    (hturn : ∀ (S) (f : StripBorder d), IsPotential a' a S → IsModelFraming f S →
      s' (turnPotential (k * l.1) S)
        (f.transport (turnSection (k * l.1)) (turnSection (-(k * l.1)))) = s S f)
    (hsgn₀ : IsTriangleModelSign a b c sgn₀)
    (hτ₀ : IsTriangleModelSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) τ₀)
    (hτ₁ : IsTriangleModelSign (shiftEnd (k * l.1) a') (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) τ₁)
    (hκ : IsIncomingSign a' a b c s sgn₀ sgn₁ κ)
    (hκ' : IsIncomingSign (shiftEnd (k * l.1) a') (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) s' τ₀ τ₁ κ')
    (hη₀ : ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
      τ₀ (phasePotential φ k S) (changeBorder (phaseField φ k) (phaseField φ (-k)) f) =
        η₀ * sgn₀ S f)
    (hη₁ : ∀ S f, IsTrianglePotential a' b c S → IsTriangleFraming f S →
      τ₁ (phasePotential φ k S) (changeBorder (phaseField φ k) (phaseField φ (-k)) f) =
        η₁ * sgn₁ S f) : η₁ * κ = κ' * η₀ := by
  obtain ⟨R₀, S, hS, hR₀⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', ρ, hS', hR', hf', hw⟩ := exists_static_framed_windowed ha' ha
  set R₁ := max R₀ (R + 1)
  have h1 : 1 ≤ R₁ := hR₀.1.trans (le_max_left _ _)
  obtain ⟨S₁, he, hS₁, hR₁⟩ := h.exists_static (k := k) hS hR₀
  have hf₂ : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) f)
      (phasePotential φ k S) :=
    (h.change k).isFraming (h.intertwines hS ha hb hc) hf
  have hf₁ : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) f) S₁ := by
    unfold IsTriangleFraming
    rw [triangleModelOperator_congr he]
    exact hf₂
  obtain ⟨T₁, hT₁⟩ := hκ R₁ S' S f' f hS' (hR'.mono h1) hS (hR₀.mono (le_max_left _ _)) hf' hf
  obtain ⟨T₂, hT₂⟩ := hκ' R₁ _ S₁ _ _ (hS'.turn (k * l.1)) ((hR'.mono h1).turn (k * l.1)) hS₁ hR₁
    (hf'.turn ha' ha hS' (k * l.1)) hf₁
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_incoming a' a b c R₁
  set T := max (max T₁ T₂) (max L (max ρ (R + 1)))
  have hLT : L ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hρT : ρ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hRT : R < T := by
    linarith [((le_max_right ρ (R + 1)).trans (le_max_right L _)).trans
      (le_max_right (max T₁ T₂) _)]
  have hX := (hL T hLT S' S hS' (hR'.mono h1) hS (hR₀.mono (le_max_left _ _))).1
  rw [sideField_neg_one] at hX
  obtain ⟨hF, hv⟩ := hT₁ T ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨-, hv'⟩ := hT₂ T ((le_max_right _ _).trans (le_max_left _ _))
  have e := hη₁ _ _ hX hF
  have hY := h.isTrianglePotential (k := k) hX
  have hE : EqOn (incomingField (turnPotential (k * l.1) S') S₁ T)
      (phasePotential φ k (incomingField S' S T)) triangleStrip := fun p hp => by
    rw [h.incomingField_eq hRT S' S hp, incomingField, incomingField]
    split_ifs
    exacts [rfl, he hp]
  have hG : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) _) _ :=
    (h.change k).isFraming (h.intertwines hX ha' hb hc) hF
  rw [← hτ₁.congr (ha'.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _) hY hE hG,
    changeBorder_append, h.changeBorder_incoming hf'.1 hw hρT hRT
      (admitted_of_isFraming_append hF).1.2, hv, hv',
    hτ₀.congr (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _) (h.isTrianglePotential hS) he hf₂,
    hη₀ S f hS hf, hturn S' f' hS' hf'] at e
  have hu : IsUnit (((-1 : ℤ) ^ (f'.m * (f.m + f.n))) * (s S' f' * sgn₀ S f)) :=
    (isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2 (hs₁.eq_one_or _ _ hS' hf')).mul
      (Int.isUnit_iff.2 (hsgn₀.eq_one_or _ _ hS hf)))
  refine (mul_right_cancel₀ hu.ne_zero ?_).symm
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨m₀, n₀, ψ, Q, M⟩ := f
  simp only [changeBorder, Border.transport, Border.m, Border.n] at e ⊢
  linear_combination e

/-- **The sign of a turn along the last corner.** -/
theorem mul_outgoingSign (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hc' : IsGeneric c') (hs₁ : IsModelSign c c' s)
    (hturn : ∀ (S) (f : StripBorder d), IsPotential c c' S → IsModelFraming f S →
      s' (turnPotential (k * r.1) S)
        (f.transport (turnSection (k * r.1)) (turnSection (-(k * r.1)))) = s S f)
    (hsgn₀ : IsTriangleModelSign a b c sgn₀)
    (hτ₀ : IsTriangleModelSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) τ₀)
    (hτ₁ : IsTriangleModelSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c') τ₁)
    (hκ : IsOutgoingSign a b c c' sgn₀ s sgn₁ κ)
    (hκ' : IsOutgoingSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) (shiftEnd (k * r.1) c') τ₀ s' τ₁ κ')
    (hη₀ : ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
      τ₀ (phasePotential φ k S) (changeBorder (phaseField φ k) (phaseField φ (-k)) f) =
        η₀ * sgn₀ S f)
    (hη₁ : ∀ S f, IsTrianglePotential a b c' S → IsTriangleFraming f S →
      τ₁ (phasePotential φ k S) (changeBorder (phaseField φ k) (phaseField φ (-k)) f) =
        η₁ * sgn₁ S f) : η₁ * κ = κ' * η₀ := by
  obtain ⟨R₀, S, hS, hR₀⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', ρ, hS', hR', hf', hw⟩ := exists_static_framed_windowed hc hc'
  set R₁ := max R₀ (R + 1)
  have h1 : 1 ≤ R₁ := hR₀.1.trans (le_max_left _ _)
  obtain ⟨S₁, he, hS₁, hR₁⟩ := h.exists_static (k := k) hS hR₀
  have hf₂ : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) f)
      (phasePotential φ k S) :=
    (h.change k).isFraming (h.intertwines hS ha hb hc) hf
  have hf₁ : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) f) S₁ := by
    unfold IsTriangleFraming
    rw [triangleModelOperator_congr he]
    exact hf₂
  obtain ⟨T₁, hT₁⟩ := hκ R₁ S S' f f' hS (hR₀.mono (le_max_left _ _)) hS' (hR'.mono h1) hf hf'
  obtain ⟨T₂, hT₂⟩ := hκ' R₁ S₁ _ _ _ hS₁ hR₁ (hS'.turn (k * r.1)) ((hR'.mono h1).turn (k * r.1))
    hf₁ (hf'.turn hc hc' hS' (k * r.1))
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_outgoing a b c c' R₁
  set T := max (max T₁ T₂) (max L (max ρ (R + 1)))
  have hLT : L ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hρT : ρ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hRT : R < T := by
    linarith [((le_max_right ρ (R + 1)).trans (le_max_right L _)).trans
      (le_max_right (max T₁ T₂) _)]
  have hX := (hL T hLT S S' hS (hR₀.mono (le_max_left _ _)) hS' (hR'.mono h1)).1
  rw [sideField_one] at hX
  obtain ⟨hF, hv⟩ := hT₁ T ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨-, hv'⟩ := hT₂ T ((le_max_right _ _).trans (le_max_left _ _))
  have e := hη₁ _ _ hX hF
  have hY := h.isTrianglePotential (k := k) hX
  have hE : EqOn (outgoingField S₁ (turnPotential (k * r.1) S') T)
      (phasePotential φ k (outgoingField S S' T)) triangleStrip := fun p hp => by
    rw [h.outgoingField_eq hRT S S' hp, outgoingField, outgoingField]
    split_ifs
    exacts [rfl, he hp]
  have hG : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) _) _ :=
    (h.change k).isFraming (h.intertwines hX ha hb hc') hF
  rw [← hτ₁.congr (ha.shiftEnd _) (hb.shiftEnd _) (hc'.shiftEnd _) hY hE hG,
    changeBorder_append, h.changeBorder_outgoing hf'.1 hw hρT hRT
      (admitted_of_isFraming_append hF).2.2, hv, hv',
    hτ₀.congr (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _) (h.isTrianglePotential hS) he hf₂,
    hη₀ S f hS hf, hturn S' f' hS' hf'] at e
  have hu : IsUnit (((-1 : ℤ) ^ (f.m * (f'.m + f'.n))) * (sgn₀ S f * s S' f')) :=
    (isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2 (hsgn₀.eq_one_or _ _ hS hf)).mul
      (Int.isUnit_iff.2 (hs₁.eq_one_or _ _ hS' hf')))
  refine (mul_right_cancel₀ hu.ne_zero ?_).symm
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨m₀, n₀, ψ, Q, M⟩ := f
  simp only [changeBorder, Border.transport, Border.m, Border.n] at e ⊢
  linear_combination e

/-- **The sign of a turn along the middle corner.** -/
theorem mul_cornerSign (hb' : IsGeneric b') (hb : IsGeneric b) (ha : IsGeneric a)
    (hc : IsGeneric c) (hs₁ : IsModelSign b' b s)
    (hturn : ∀ (S) (f : StripBorder d), IsPotential b' b S → IsModelFraming f S →
      s' (turnPotential (k * m.1) S)
        (f.transport (turnSection (k * m.1)) (turnSection (-(k * m.1)))) = s S f)
    (hsgn₀ : IsTriangleModelSign a b c sgn₀)
    (hτ₀ : IsTriangleModelSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) τ₀)
    (hτ₁ : IsTriangleModelSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b')
      (shiftEnd (k * r.1) c) τ₁)
    (hκ : IsCornerSign b' b a c s sgn₀ sgn₁ κ)
    (hκ' : IsCornerSign (shiftEnd (k * m.1) b') (shiftEnd (k * m.1) b) (shiftEnd (k * l.1) a)
      (shiftEnd (k * r.1) c) s' τ₀ τ₁ κ')
    (hη₀ : ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
      τ₀ (phasePotential φ k S) (changeBorder (phaseField φ k) (phaseField φ (-k)) f) =
        η₀ * sgn₀ S f)
    (hη₁ : ∀ S f, IsTrianglePotential a b' c S → IsTriangleFraming f S →
      τ₁ (phasePotential φ k S) (changeBorder (phaseField φ k) (phaseField φ (-k)) f) =
        η₁ * sgn₁ S f) : η₁ * κ = κ' * η₀ := by
  obtain ⟨R₀, S, hS, hR₀⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', ρ, hS', hR', hf', hw⟩ := exists_static_framed_windowed hb' hb
  set R₁ := max R₀ (R + 1)
  have h1 : 1 ≤ R₁ := hR₀.1.trans (le_max_left _ _)
  obtain ⟨S₁, he, hS₁, hR₁⟩ := h.exists_static (k := k) hS hR₀
  have hf₂ : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) f)
      (phasePotential φ k S) :=
    (h.change k).isFraming (h.intertwines hS ha hb hc) hf
  have hf₁ : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) f) S₁ := by
    unfold IsTriangleFraming
    rw [triangleModelOperator_congr he]
    exact hf₂
  obtain ⟨T₁, hT₁⟩ := hκ R₁ S S' f f' hS (hR₀.mono (le_max_left _ _)) hS' (hR'.mono h1) hf hf'
  obtain ⟨T₂, hT₂⟩ := hκ' R₁ S₁ _ _ _ hS₁ hR₁ (hS'.turn (k * m.1)) ((hR'.mono h1).turn (k * m.1))
    hf₁ (hf'.turn hb' hb hS' (k * m.1))
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_cornerGlueField hS (hR₀.mono (le_max_left _ _)) hS'
    (hR'.mono h1)
  obtain ⟨T₃, hT₃⟩ := h.exists_changeBorder_corner (k := k) hw
  obtain ⟨Rs, -, hRs⟩ := exists_forall_cornerCoordinate_small
  set T := max (max (max T₁ T₂) (max L T₃)) (max Rs (R + 1))
  have hT₁T : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hT₂T : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hLT : L ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT₃T : T₃ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hRsT : Rs ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hRT : R < T := by
    linarith [(le_max_right Rs (R + 1)).trans (le_max_right (max (max T₁ T₂) (max L T₃)) _)]
  have hX := hL T hLT
  obtain ⟨hF, hv⟩ := hT₁ T hT₁T
  obtain ⟨-, hv'⟩ := hT₂ T hT₂T
  have e := hη₁ _ _ hX hF
  have hY := h.isTrianglePotential (k := k) hX
  have hE : EqOn (cornerGlueField S₁ (turnPotential (k * m.1) S') T)
      (phasePotential φ k (cornerGlueField S S' T)) triangleStrip := fun p hp => by
    rw [h.cornerGlueField_eq (fun x hx hx' => ⟨(hRs x hx hx').1, (hRs x hx hx').2.1⟩) hRT hRsT S S'
      hp, cornerGlueField, cornerGlueField]
    split_ifs
    exacts [rfl, he hp]
  have hG : IsTriangleFraming (changeBorder (phaseField φ k) (phaseField φ (-k)) _) _ :=
    (h.change k).isFraming (h.intertwines hX ha hb' hc) hF
  rw [← hτ₁.congr (ha.shiftEnd _) (hb'.shiftEnd _) (hc.shiftEnd _) hY hE hG,
    changeBorder_append, hT₃ T hT₃T, hv, hv',
    hτ₀.congr (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _) (h.isTrianglePotential hS) he hf₂,
    hη₀ S f hS hf, hturn S' f' hS' hf',
    endParity_shiftEnd] at e
  have hu : IsUnit (((-1 : ℤ) ^ (f'.m * (f.m + f.n))) *
      ((-1) ^ ((endParity a).val * (f'.m + f'.n)) * (s S' f' * sgn₀ S f))) :=
    (isUnit_one.neg.pow _).mul ((isUnit_one.neg.pow _).mul
      ((Int.isUnit_iff.2 (hs₁.eq_one_or _ _ hS' hf')).mul
        (Int.isUnit_iff.2 (hsgn₀.eq_one_or _ _ hS hf))))
  refine (mul_right_cancel₀ hu.ne_zero ?_).symm
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨m₀, n₀, ψ, Q, M⟩ := f
  simp only [changeBorder, Border.transport, Border.m, Border.n] at e ⊢
  linear_combination e

end IsExactTurn

end FarFloer.Signs

/-
Framings that avoid finitely many points, and their lifts through insertions.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Functorial
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Framings away from the zeros

A normal form has a framing by evaluations at points off any finite set.  Off the zeros of an
insertion such evaluations are read through the inverse of the insertion, so the framing has a
lift, and the sign of the insertion is defined.

## Main definitions

* `FloerAnalysis.Orientation.Avoids`: the equations of a border are evaluations off a set.
* `FloerAnalysis.Orientation.avoidingRealisation`: the realisation with forms off a finite set.
* `FloerAnalysis.Orientation.IsInsertionSign`: the sign of an insertion for two orientations.

## Main results

* `FloerAnalysis.Orientation.exists_framing_avoiding`: framings off a finite set.
* `FloerAnalysis.Orientation.IsInsertion.exists_isInsertionSign`: every insertion has one sign.
-/

open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The equations of the border are forms on the values at the points `q`, which are points of
the strip outside `P`. -/
structure Avoids (f : StripBorder d) (P : Set (ℝ × ℝ)) (q : Fin f.n → ℝ × ℝ)
    (ℓ : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ) : Prop where
  mem : ∀ i, q i ∈ strip \ P
  eq : ∀ u i, f.Q u i = ℓ i (u (q i))

/-- The equations `ℓ` at the points `q` read through the inverse of `M`. -/
def liftForms {N : ℕ} (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : Fin N → ℝ × ℝ)
    (ℓ : Fin N → (Fin d → ℂ) →L[ℝ] ℝ) (u : ℝ × ℝ → Fin d → ℂ) (i : Fin N) : ℝ :=
  ℓ i (Ring.inverse (M (q i)) (u (q i)))

/-- Off finitely many points the strip is dense. -/
theorem strip_subset_closure_diff {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    strip ⊆ closure (strip \ P) := by
  intro x hx
  have hU : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hcl : x ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact ⟨hx.1, mem_univ _⟩
  have hd : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ Pᶜ) :=
    (hP.countable.dense_compl ℝ).open_subset_closure_inter hU
  refine closure_mono ?_ (closure_minimal hd isClosed_closure hcl)
  exact fun y hy => ⟨⟨Ioo_subset_Icc_self hy.1.1, mem_univ _⟩, hy.2⟩

/-- The forms on the values at the points of the strip outside `P`. -/
def avoidingForms (d : ℕ) (P : Set (ℝ × ℝ)) : Set ((ℝ × ℝ → Fin d → ℂ) → ℝ) :=
  {φ | ∃ x ∈ strip \ P, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, φ = fun u => ℓ (u x)}

/-- They are forms of the sections. -/
theorem avoidingForms_subset (P : Set (ℝ × ℝ)) : avoidingForms d P ⊆ stripForms d := by
  rintro _ ⟨x, hx, ℓ, rfl⟩
  exact ⟨x, ℓ, hx.1, rfl⟩

/-- The realisation with forms off a finite set. -/
def avoidingRealisation {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    Realisation (sectionSubmodule d) (targetSubmodule d) (avoidingForms d P) (StripW d)
      (StripE d) where
  emb := (realisation d).emb
  tgt := (realisation d).tgt
  emb_injective := (realisation d).emb_injective
  tgt_injective := (realisation d).tgt_injective
  denseRange_tgt := (realisation d).denseRange_tgt
  exists_form φ hφ := (realisation d).exists_form φ (avoidingForms_subset P hφ)
  forms_separate u hu := (realisation d).forms_separate u fun φ hφ => by
    obtain ⟨x, ℓ, hx, rfl⟩ := hφ
    have hzero : EqOn (fun y => ℓ ((u : ℝ × ℝ → Fin d → ℂ) y)) (fun _ => (0 : ℝ)) strip := by
      refine Set.EqOn.of_subset_closure (fun y hy => hu _ ⟨y, hy, ℓ, rfl⟩)
        (ℓ.continuous.comp_continuousOn u.2.1.2.1.continuousOn) continuousOn_const
        sdiff_subset (strip_subset_closure_diff hP)
    exact hzero hx

/-- What is realised is realised with forms off a finite set. -/
theorem realises_avoiding {P : Set (ℝ × ℝ)} (hP : P.Finite)
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {L : StripW d →L[ℝ] StripE d}
    (hR : (realisation d).Realises D L) : (avoidingRealisation hP).Realises D L :=
  ⟨hR.isLinearMap, hR.mapsTo, hR.comm, hR.regular⟩

/-- A framing by forms off `P` is a framing, and avoids `P`. -/
theorem exists_avoids_of_isFraming {P : Set (ℝ × ℝ)}
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {f : StripBorder d}
    (hf : f.IsFraming D (stripSections d) (stripTargets d) (avoidingForms d P)) :
    f.IsFraming D (stripSections d) (stripTargets d) (stripForms d) ∧
      ∃ (q : Fin f.n → ℝ × ℝ) (ℓ : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ), Avoids f P q ℓ := by
  choose x hx ℓ hℓ using hf.2.1
  exact ⟨⟨hf.1, fun i => avoidingForms_subset P (hf.2.1 i), hf.2.2⟩, x, ℓ, hx,
    fun u i => congrFun (hℓ i) u⟩

/-- **Framings off a finite set.** -/
theorem exists_framing_avoiding {a b : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : IsGeneric a) (hb : IsGeneric b)
    (hS : IsPotential a b S) {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    ∃ (f : StripBorder d) (q : Fin f.n → ℝ × ℝ) (ℓ : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ),
      IsModelFraming f S ∧ Avoids f P q ℓ := by
  obtain ⟨f, hf⟩ := (avoidingRealisation hP).exists_framing
    (realises_avoiding hP ((stripModel d).realises a b S ha hb hS))
    ((stripModel d).isFredholm a b S ha hb hS)
  obtain ⟨hf', q, ℓ, hq⟩ := exists_avoids_of_isFraming hf
  exact ⟨f, q, ℓ, hf', hq⟩

/-- Equations off the zeros of a field have a lift. -/
theorem IsZeroMap.isLift_liftForms {n : ℕ} {D D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsZeroMap D D' M p v) {f : StripBorder d}
    {q : Fin f.n → ℝ × ℝ} {ℓ : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ} (hq : Avoids f (range p) q ℓ) :
    IsLift M f (liftForms M q ℓ) where
  mem i := ⟨q i, (ℓ i).comp (Ring.inverse (M (q i))), (hq.mem i).1, rfl⟩
  eq ξ _ := funext fun i => by
    rw [hq.eq]
    exact congrArg (ℓ i) (DFunLike.congr_fun
      (Ring.inverse_mul_cancel _ (h.isUnit (hq.mem i).1 (hq.mem i).2)) (ξ (q i)))

/-- The sign `η` carries the one orientation to the other along the insertion, for every framing
and every lift of it. -/
def IsInsertionSign {n : ℕ}
    (sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (η : ℤ) : Prop :=
  ∀ (f : StripBorder d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ), IsModelFraming f S →
    IsLift M f Q → sgn' S' (StripRep.sphereSumBorder f M Q p v) = η * sgn S f

namespace IsInsertion

variable {n : ℕ} {a b : Fin d → ℝ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
  {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- Equations off the zeros have a lift. -/
theorem isLift_liftForms (h : IsInsertion a b S S' M p v) {f : StripBorder d}
    {q : Fin f.n → ℝ × ℝ} {ℓ : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ} (hq : Avoids f (range p) q ℓ) :
    IsLift M f (liftForms M q ℓ) :=
  h.isZeroMap.isLift_liftForms hq

/-- Every insertion has a framing before it with a lift. -/
theorem exists_framing_isLift (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b) : ∃ (f : StripBorder d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ),
      IsModelFraming f S ∧ IsLift M f Q := by
  obtain ⟨f, q, ℓ, hf, hq⟩ := exists_framing_avoiding ha hb h.potential (finite_range p)
  exact ⟨f, _, hf, h.isLift_liftForms hq⟩

/-- One framing with a lift determines the sign of an insertion. -/
theorem isInsertionSign_of_eq (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b) (hs : IsModelSign a b sgn) (hs' : IsModelSign a (shiftEnd n b) sgn')
    {f : StripBorder d} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hf : IsModelFraming f S)
    (hQ : IsLift M f Q) {η : ℤ}
    (he : sgn' S' (StripRep.sphereSumBorder f M Q p v) = η * sgn S f) :
    IsInsertionSign sgn sgn' S S' M p v η := by
  intro g R hg hR
  have e := h.mul_eq_of_isLift ha hb hs hs' hf hg hQ hR
  rw [he] at e
  rcases hs.eq_one_or _ _ h.potential hg with e1 | e1 <;>
    rcases hs.eq_one_or _ _ h.potential hf with e2 | e2 <;> simp [e1, e2] at e ⊢ <;> linarith

/-- **Every insertion has a sign.** -/
theorem exists_isInsertionSign (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b) (hs : IsModelSign a b sgn) (hs' : IsModelSign a (shiftEnd n b) sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ IsInsertionSign sgn sgn' S S' M p v η := by
  obtain ⟨f, Q, hf, hQ⟩ := h.exists_framing_isLift ha hb
  refine ⟨sgn' S' (StripRep.sphereSumBorder f M Q p v) * sgn S f, ?_,
    h.isInsertionSign_of_eq ha hb hs hs' hf hQ ?_⟩
  · rcases hs.eq_one_or _ _ h.potential hf with e | e <;>
      rcases hs'.eq_one_or _ _ h.potential' (h.isFraming_of_isLift ha hb hf hQ) with e' | e' <;>
      simp [e, e']
  · rcases hs.eq_one_or _ _ h.potential hf with e | e <;> simp [e]

/-- The sign of an insertion is unique. -/
theorem isInsertionSign_unique (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b) (hs : IsModelSign a b sgn) {η θ : ℤ}
    (hη : IsInsertionSign sgn sgn' S S' M p v η) (hθ : IsInsertionSign sgn sgn' S S' M p v θ) :
    η = θ := by
  obtain ⟨f, Q, hf, hQ⟩ := h.exists_framing_isLift ha hb
  have e := (hη f Q hf hQ).symm.trans (hθ f Q hf hQ)
  rcases hs.eq_one_or _ _ h.potential hf with e1 | e1 <;> simpa [e1] using e

end IsInsertion

end FloerAnalysis.Orientation

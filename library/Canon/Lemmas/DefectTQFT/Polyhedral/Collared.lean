/-
Spaces with an open collar attached to their ends.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Tube

/-!
# Open collars at the ends

With an open collar attached to its ends `E`, a space has tubes also at the end points of a line
that ends in `E`.

## Main definitions

* `CutOpen.Collared E`: the space with the half-open collar `E × (-∞, 0]`.

## Main results

* `CutOpen.Collared.isTube_incl`, `CutOpen.Collared.isTube_extend`: tubes off the ends and at them.
-/

open Set Filter Topology

namespace CutOpen

universe u

variable {X : Type u} [TopologicalSpace X] {E K : Set X}

/-- The space `X` with the half-open collar `E × (-∞, 0]` attached to its ends `E`. -/
abbrev Collared (E : Set X) : Type u := {q : X × ℝ // q.2 ≤ 0 ∧ (q.2 = 0 ∨ q.1 ∈ E)}

namespace Collared

/-- The points of the space itself. -/
def incl (x : X) : Collared E := ⟨(x, 0), le_rfl, Or.inl rfl⟩

theorem continuous_incl : Continuous (incl : X → Collared E) := by
  unfold incl
  fun_prop

omit [TopologicalSpace X] in
theorem eq_incl {q : Collared E} (hq : q.1.1 ∉ E) : q = incl q.1.1 :=
  Subtype.ext (Prod.ext rfl (q.2.2.resolve_right hq))

/-- Off the ends the collar adds nothing. -/
def offEnds (hE : IsClosed E) : OpenPartialHomeomorph (Collared E) X where
  toFun q := q.1.1
  invFun := incl
  source := {q | q.1.1 ∉ E}
  target := Eᶜ
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ h := (eq_incl h).symm
  right_inv' _ _ := rfl
  open_source := hE.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := hE.isOpen_compl
  continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := continuous_incl.continuousOn

/-- Tubes off the ends. -/
theorem isTube_incl {f : ℂ × ℝ → X} (hf : IsOpenEmbedding f) (hE : ∀ p, f p ∉ E)
    (hK : ∀ p, f p ∈ K ↔ p.1 = 0) : IsTube {q : Collared E | q.1.1 ∈ K} fun p => incl (f p) := by
  have hc : Continuous fun q : Collared E => q.1.1 := by fun_prop
  refine ⟨⟨.of_comp (continuous_incl.comp hf.continuous) hc hf.isEmbedding, ?_⟩, hK⟩
  convert hf.isOpen_range.preimage hc using 1
  ext q
  refine ⟨fun ⟨p, hp⟩ => ⟨p, congrArg (fun q => q.1.1) hp⟩, fun ⟨p, hp⟩ => ⟨p, ?_⟩⟩
  exact (congrArg incl hp).trans (eq_incl fun h => hE p (hp.symm ▸ h)).symm

/-- The part of a number that is not negative. -/
def posPart (t : ℝ) : (Ici 0 : Set ℝ) := ⟨max t 0, mem_Ici.2 (le_max_right _ _)⟩

@[fun_prop]
theorem continuous_posPart : Continuous posPart := by
  unfold posPart
  fun_prop

/-- A tube of a line at its end goes on in the collar. -/
def extend (f : ℂ × (Ici 0 : Set ℝ) → X) (hE : ∀ p, f p ∈ E ↔ p.2.1 = 0) (p : ℂ × ℝ) :
    Collared E :=
  ⟨(f (p.1, posPart p.2), min p.2 0), min_le_right _ _, by
    rcases le_total 0 p.2 with h | h
    · exact Or.inl (min_eq_right h)
    · exact Or.inr ((hE _).2 (max_eq_right h))⟩

omit [TopologicalSpace X] in
theorem extend_of_nonneg {f : ℂ × (Ici 0 : Set ℝ) → X} (hE : ∀ p, f p ∈ E ↔ p.2.1 = 0)
    (p : ℂ × (Ici 0 : Set ℝ)) : extend f hE (p.1, p.2) = incl (f p) :=
  Subtype.ext (Prod.ext (congrArg f (Prod.ext (Eq.refl p.1) (Subtype.ext (max_eq_left p.2.2))))
    (min_eq_right p.2.2))

theorem isTube_extend {f : ℂ × (Ici 0 : Set ℝ) → X} (hf : IsOpenEmbedding f)
    (hE : ∀ p, f p ∈ E ↔ p.2.1 = 0) (hK : ∀ p, f p ∈ K ↔ p.1 = 0) :
    IsTube {q : Collared E | q.1.1 ∈ K} (extend f hE) := by
  let j (p : ℂ × ℝ) : (ℂ × (Ici 0 : Set ℝ)) × ℝ := ((p.1, posPart p.2), min p.2 0)
  have hj : IsEmbedding j := by
    refine .of_leftInverse (f := fun q => (q.1.1, (q.1.2 : ℝ) + q.2)) (fun p => ?_) (by fun_prop)
      (by fun_prop)
    exact Prod.ext rfl ((max_add_min p.2 0).trans (add_zero _))
  have he : IsEmbedding (extend f hE) := by
    refine .of_comp ?_ continuous_subtype_val ((hf.isEmbedding.prodMap .id).comp hj)
    exact ((hf.continuous.prodMap continuous_id).comp hj.continuous).subtype_mk _
  refine ⟨⟨he, ?_⟩, fun p => hK _⟩
  convert hf.isOpen_range.preimage
    (continuous_fst.comp continuous_subtype_val : Continuous fun q : Collared E => q.1.1) using 1
  ext q
  refine ⟨fun ⟨p, hp⟩ => ⟨_, congrArg (fun q => q.1.1) hp⟩, fun ⟨p, hp⟩ => ?_⟩
  have h : posPart (p.2 + q.1.2) = p.2 ∧ min ((p.2 : ℝ) + q.1.2) 0 = q.1.2 := by
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2
    rcases q.2.2 with h | h
    · rw [h, add_zero]
      exact ⟨Subtype.ext (max_eq_left h0), min_eq_right h0⟩
    · have h1 : (p.2 : ℝ) = 0 := (hE p).1 (hp.symm ▸ h)
      rw [h1, zero_add]
      exact ⟨Subtype.ext ((max_eq_right q.2.1).trans h1.symm), min_eq_left q.2.1⟩
  exact ⟨(p.1, p.2 + q.1.2), Subtype.ext (Prod.ext
    ((congrArg (fun s => f (p.1, s)) h.1).trans hp) h.2)⟩

end Collared

end CutOpen

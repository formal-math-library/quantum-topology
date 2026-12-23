/-
Twisted domains in the mirror of a code.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexDomains
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The mirror of a twisted domain

In the mirror of a code a domain runs backwards and the two crossings of a pair change places.
So a twisted domain keeps its twist and its index and the excess changes its sign: the two
resolutions of every pair change places.

## Main results

* `FloerAnalysis.Gadget.isTwisted_mirror`, `FloerAnalysis.Gadget.excess_mirror`,
  `FloerAnalysis.Gadget.twistedIndex_mirror`: twisted domains of the mirror.
* `FloerAnalysis.Gadget.hasDegree_mirror_iff`, `FloerAnalysis.Gadget.isTorsion_mirror_iff`: the
  degrees of a vertex in the mirror.
* `FloerAnalysis.Gadget.finrank_periodicDomains_mirror`: the ranks of periodic domains agree.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap alternation cornerSum)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} (hc : IsDartCode edge circ) {ι : Type*} [Fintype ι]
  {a b : ι → Fin m} {s : ι → Bool} {f : Fin m × ZMod 4 → ℤ} {x y : Finset (Fin m)}
  {w : ι → ℤ}

/-- The boundary at a crossing changes its sign in the mirror. -/
theorem alternation_mirror (f : Fin m × ZMod 4 → ℤ) (p : Fin m) :
    alternation (f ∘ mirrorCorner) p = -alternation f p := by
  simp only [alternation, comp_apply, mirrorCorner, show -(0 : ZMod 4) - 1 = 3 from rfl,
    show -(1 : ZMod 4) - 1 = 2 from rfl, show -(2 : ZMod 4) - 1 = 1 from rfl,
    show -(3 : ZMod 4) - 1 = 0 from rfl]
  ring

/-- The mirror of a function read twice. -/
theorem comp_mirrorCorner_comp (f : Fin m × ZMod 4 → ℤ) :
    (f ∘ mirrorCorner) ∘ mirrorCorner = f :=
  funext fun d => by simp

include hc in
/-- **A twisted domain runs backwards in the mirror.** -/
theorem isTwisted_mirror :
    IsTwisted (mirrorEdge edge) (mirrorBase P) b a (f ∘ mirrorCorner) y x w ↔
      IsTwisted edge P a b f x y w := by
  have hface :
      (∀ d, (f ∘ mirrorCorner) (faceNext (mirrorEdge edge) d) = (f ∘ mirrorCorner) d) ↔
      ∀ d, f (faceNext edge d) = f d := by
    constructor
    · intro h d
      have e := h (mirrorCorner (faceNext edge d))
      rw [faceNext_mirrorEdge hc.edge_edge] at e
      simpa using e.symm
    · intro h d
      obtain ⟨d, rfl⟩ : ∃ d', mirrorCorner (faceNext edge d') = d :=
        (mirrorCorner_injective.comp (faceNext_injective hc.edge_edge)).bijective_of_finite.2 d
      rw [faceNext_mirrorEdge hc.edge_edge]
      simpa using (h d).symm
  refine and_congr hface (and_congr ⟨fun h d hd => ?_, fun h d hd => ?_⟩
    (forall_congr' fun p => ?_))
  · simpa using h (mirrorCorner d) (mem_mirrorBase.2 (by simpa using hd))
  · exact h _ (mem_mirrorBase.1 hd)
  · rw [alternation_mirror, neg_eq_iff_eq_neg, neg_add, ← sum_neg_distrib, neg_sub]
    refine iff_of_eq (congrArg (alternation f p = ·) (congrArg _ (sum_congr rfl fun j _ => ?_)))
    ring

omit [Fintype ι] in
/-- **The excess changes its sign in the mirror.** -/
theorem excess_mirror (j : ι) :
    excess b a (f ∘ mirrorCorner) y x j = -excess a b f x y j := by
  simp only [excess, endCount, cornerSum_mirror]
  ring

/-- **The twisted index is that of the mirror.** -/
theorem twistedIndex_mirror :
    twistedIndex (isDartCode_mirror hc) b a (f ∘ mirrorCorner) y x w =
      twistedIndex hc a b f x y w := by
  have hbig : ∀ d, faceNext (mirrorEdge edge) (faceNext (mirrorEdge edge) (mirrorCorner d)) =
      mirrorCorner d ↔ faceNext edge (faceNext edge d) = d := by
    intro d
    have hinj := faceNext_injective (mirrorEdge_involutive hc.edge_edge)
    have key := iterate_faceNext_mirrorEdge hc.edge_edge 2 d
    simp only [iterate_succ_apply', iterate_zero_apply] at key
    constructor
    · intro e
      exact mirrorCorner_injective (hinj (hinj (key.trans e.symm)))
    · intro e
      rwa [e] at key
  simp only [twistedIndex, indexSum_eq, cornerSum_mirror, endCount]
  rw [show ∑ d with faceNext (mirrorEdge edge) (faceNext (mirrorEdge edge) d) = d,
      (f ∘ mirrorCorner) d = ∑ d with faceNext edge (faceNext edge d) = d, f d from
    sum_bij' (fun d _ => mirrorCorner d) (fun d _ => mirrorCorner d)
      (fun d hd => by simpa [← hbig (mirrorCorner d)] using hd)
      (fun d hd => by simpa [hbig] using hd)
      (fun d _ => mirrorCorner_mirrorCorner d) (fun d _ => mirrorCorner_mirrorCorner d)
      fun d _ => rfl]
  have e : ∀ j, w j * ((if b j ∈ y then 1 else 0) + (if a j ∈ y then 1 else 0) +
      ((if b j ∈ x then 1 else 0) + (if a j ∈ x then 1 else 0))) =
      w j * ((if a j ∈ x then 1 else 0) + (if b j ∈ x then 1 else 0) +
      ((if a j ∈ y then 1 else 0) + (if b j ∈ y then 1 else 0))) := fun j => by ring
  simp only [e]
  ring

omit [Fintype ι] in
theorem bitSign_not (c : Bool) : bitSign (!c) = -bitSign c := by
  cases c <;> rfl

include hc in
/-- A domain of a vertex in the mirror is one of the vertex with the other resolutions. -/
theorem isVertexDomain_mirror :
    IsVertexDomain (mirrorEdge edge) (mirrorBase P) b a (fun j => !s j) (f ∘ mirrorCorner) y x
        w ↔ IsVertexDomain edge P a b s f x y w :=
  and_congr (isTwisted_mirror hc) <| forall_congr' fun j => by
    rw [excess_mirror, bitSign_not, neg_mul, neg_inj]

/-- **Degrees in the mirror.** -/
theorem hasDegree_mirror_iff {δ : ℤ} :
    HasDegree (isDartCode_mirror hc) (mirrorBase P) b a (fun j => !s j) y x δ ↔
      HasDegree hc P a b s x y δ := by
  constructor
  · rintro ⟨f, w, hf, rfl⟩
    rw [← comp_mirrorCorner_comp f] at hf ⊢
    exact ⟨_, w, (isVertexDomain_mirror hc).1 hf, (twistedIndex_mirror hc).symm⟩
  · rintro ⟨f, w, hf, rfl⟩
    exact ⟨_, w, (isVertexDomain_mirror hc).2 hf, twistedIndex_mirror hc⟩

/-- **Torsion in the mirror.** -/
theorem isTorsion_mirror_iff :
    IsTorsion (isDartCode_mirror hc) (mirrorBase P) b a (fun j => !s j) x ↔
      IsTorsion hc P a b s x := by
  constructor
  · intro h q c hq
    rw [← twistedIndex_mirror hc]
    exact h _ c ((isVertexDomain_mirror hc).2 hq)
  · intro h q c hq
    rw [← comp_mirrorCorner_comp q] at hq ⊢
    rw [twistedIndex_mirror hc]
    exact h _ c ((isVertexDomain_mirror hc).1 hq)

/-- **Periodic domains in the mirror**: their ranks agree. -/
theorem finrank_periodicDomains_mirror (hc : IsDartCode edge circ) :
    Module.finrank ℤ (periodicDomains (mirrorEdge edge) (mirrorBase P) b a fun j => !s j) =
      Module.finrank ℤ (periodicDomains edge P a b s) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun p => ⟨(p.1.1 ∘ mirrorCorner, p.1.2), (isVertexDomain_mirror hc).1 (by
        rw [comp_mirrorCorner_comp]; exact p.2)⟩
      invFun := fun p => ⟨(p.1.1 ∘ mirrorCorner, p.1.2), (isVertexDomain_mirror hc).2 p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Subtype.ext (Prod.ext (comp_mirrorCorner_comp _) rfl)
      right_inv := fun p => Subtype.ext (Prod.ext (comp_mirrorCorner_comp _) rfl) }

end FloerAnalysis.Gadget

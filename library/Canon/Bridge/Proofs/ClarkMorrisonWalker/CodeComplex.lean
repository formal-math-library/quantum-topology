/-
The disoriented complex of an oriented code and that of its code with fixed slots.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeCube
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledHoms
import Canon.Bridge.Proofs.ClarkMorrisonWalker.HomologyTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces

/-!
# Disoriented complexes of the two kinds of codes

Along the relabellings of the smoothings the signed saddles of an oriented code are those of its
code with fixed slots.  So the chains of its complex are those of the code with fixed slots, with
degrees and differentials.

## Main definitions and results

* `Diagram.PD.codeHom`, `Diagram.PD.codeChain`: morphisms and chains at states, on the codes with
  fixed slots; `Diagram.PD.codeHom_edgeMap`.
* `Diagram.PD.isChainComparison_disorientedComplex`: the identification of the chains.
-/

noncomputable section

namespace Diagram.PD

open CategoryTheory ClarkMorrisonWalker
open Canon.ClarkMorrisonWalker (dottedMap)

variable (P : PD) (o : P.Orientation) {R : Type} [CommRing R] {ω : Rˣ}

variable (R ω) in
/-- Morphisms between the smoothings at two states, on the code with fixed slots. -/
def codeHom (s t : P.State) :=
  homEquivOfRelabellings R ω (P.codeRelabelling o (P.mem_stateFinset s))
    (P.codeRelabelling o (P.mem_stateFinset t))

/-- The signed saddles agree. -/
theorem codeHom_edgeMap (s t : P.State) :
    P.codeHom o R ω s t (P.edgeMap o R ω s t) =
      dottedMap (Canon.ClarkMorrisonWalker.edgeMap ω (P.toLinkDiagram o)
        (P.stateFinset s) (P.stateFinset t)) := by
  by_cases h : ∃ c, s c = false ∧ t = Function.update s c true
  · obtain ⟨c, hc, rfl⟩ := h
    rw [edgeMap, Finset.sum_eq_single c, if_pos ⟨hc, rfl⟩, map_smul]
    · refine Eq.trans ?_ (congrArg dottedMap (Canon.ClarkMorrisonWalker.edgeMap_eq_smul
        ((P.isEdge_stateFinset_iff o _ _).2 ⟨c, hc, rfl⟩))).symm
      rw [Canon.ClarkMorrisonWalker.dottedMap_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · refine Eq.trans ?_ (congrArg (fun n : ℕ => (((-1 : ℤ) ^ n : ℤ) : R))
          (P.laterDisoriented_stateFinset o hc)).symm
        push_cast
        rfl
      · exact (homEquivOfRelabellings_ofSurface _ _ _).trans
          (congrArg otherClass (Quotient.sound (P.saddleSurface_isHomeomorphic o _ _)))
    · intro d _ hd
      rw [if_neg fun h => hd ?_]
      by_contra hne
      have := congrFun h.2 c
      simp [Function.update, Ne.symm hd, hc] at this
    · simp
  · rw [edgeMap, Finset.sum_eq_zero fun c _ => if_neg fun hc => h ⟨c, hc⟩, map_zero]
    have e : Canon.ClarkMorrisonWalker.edgeMap (R := R) ω (P.toLinkDiagram o) (P.stateFinset s)
        (P.stateFinset t) = 0 := if_neg fun h' => h ((P.isEdge_stateFinset_iff o _ _).1 h')
    exact ((congrArg dottedMap e).trans (Canon.ClarkMorrisonWalker.dottedMap_zero _ _)).symm

variable (R ω) in
/-- Chains at a state, on the code with fixed slots. -/
def codeChain (s : P.State) :=
  homEquivOfRelabellings R ω emptyRelabelling (P.codeRelabelling o (P.mem_stateFinset s))

/-- **The chains of the disoriented complex are those of the code with fixed slots**, with degrees
and differentials. -/
theorem isChainComparison_disorientedComplex :
    IsChainComparison (P.disorientedComplex o R ω).1 (fun _ p => P.stateShift o p.1)
      (P.toLinkDiagram o) fun r => statesEquiv (M := (P.disorientedComplex o R ω).1.X r)
        (P.layerEquiv o r) fun p => P.codeChain o R ω p.1 := by
  refine IsChainComparison.of_states _ _ (fun r j p v => ?_) ?_
  · refine Iff.trans ⟨fun hv => Submodule.mem_map_of_mem hv,
      fun ⟨w, hw, e⟩ => (P.codeChain o R ω p.1).injective e ▸ hw⟩ ?_
    refine Iff.of_eq (congrArg (_ ∈ ·) ?_)
    refine (map_ofDegree_homEquivOfRelabellings _ _ _).trans ?_
    refine congrArg (Submodule.span R) (Set.ext fun z => exists_congr fun f =>
      and_congr_left fun _ => ?_)
    refine eq_sub_iff_add_eq.trans (Eq.congr_left (congrArg (f.degree + ·) ?_))
    exact (P.stateShift_stateFinset o p.1).symm
  · rintro r _ rfl p q v
    rw [show (P.disorientedComplex o R ω).1.d r (r + 1) = P.cubeDifferential o R ω r from
      CochainComplex.of_d ..]
    refine (homEquivOfRelabellings_comp _ (P.codeRelabelling o (P.mem_stateFinset p.1)) _ v
      (P.edgeMap o R ω p.1 q.1)).trans ?_
    exact congrArg (_ ≫ ·) (P.codeHom_edgeMap o p.1 q.1)

end Diagram.PD

end

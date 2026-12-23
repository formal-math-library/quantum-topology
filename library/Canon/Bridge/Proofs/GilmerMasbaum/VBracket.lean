/-
The bracket in space of links coloured by powers of `v` is integral.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Lemmas.WRT.ClosedValueIntegral
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge

/-!
# The bracket of links coloured by powers of `v`

Every framed link in space has a code on which the brackets of cables are those of parallel
copies.  So its bracket with a power of `v = h⁻¹ (z + 2)` threaded on each component is the
multi-bracket of the code, which lies in `O` by the divisibility of links coloured by `z - δ`.

## Main results

* `Canon.Skein.SpaceBracket.exists_code_bracketAt_cable_eq`: the code of a framed link;
* `Canon.Skein.SpaceBracket.threadValue_pow_vColour_mem`: the integrality;
* `Canon.Skein.SpaceBracket.spaceBracket_threadEach_pow_vColour_mem`: the same on skeins.
-/

noncomputable section

open Finset Polynomial
open scoped Manifold

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- Every framed link in space has a code with the brackets of its parallel copies. -/
theorem exists_code_bracketAt_cable_eq {R : Type*} [CommRing R] (A : Rˣ)
    (L : FramedLink (𝓡 3) E3) :
    ∃ (P : Diagram.PD) (e : P.Component ≃ Fin L.numComponents),
      ∀ j : Fin L.numComponents → ℕ,
        LinkPoly.bracketAt A (P.cable (j ∘ e)) = linkValue A (L.parallel j) := by
  obtain ⟨D, hD⟩ := (toSpatial L).exists_representsFramed
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_toLinkDiagram_isIso_of_represents hD.represents
  have hP' : (P.toLinkDiagram o).RepresentsFramed (toSpatial L) := by
    obtain ⟨M, hM, hi⟩ := hD
    exact ⟨M, hM.of_isIso hP.symm, hi⟩
  obtain ⟨κ, -, hκ⟩ := hP'.exists_evalAt_cable_eq A
  refine ⟨P, (P.componentEquiv o).trans κ, fun j => ?_⟩
  exact ((LinkPoly.cableBracketsAgree_toLinkDiagram P o).bracketAt A (j ∘ κ)).trans
    (hκ j _ (L.isParallelCopies_parallel j))

/-- **Integrality.**  At a primitive `2 p`-th root `A` the bracket in space of a link with a
power of `v` on each component lies in every subring with `A`. -/
theorem threadValue_pow_vColour_mem {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {O : Subring ℂ} (hAO : (A : ℂ) ∈ O)
    (L : FramedLink (𝓡 3) E3) (j : Fin L.numComponents → ℕ) :
    threadValue A L (fun c => BHMVPlanar.vColour A ^ j c) ∈ O := by
  classical
  obtain ⟨P, e, he⟩ := exists_code_bracketAt_cable_eq A L
  obtain ⟨c, hc⟩ := KirbyColour.exists_scaled_add_two_eq hA hAO
  have h : threadValue A L (fun i => BHMVPlanar.vColour A ^ j i) =
      LinkPoly.multiBracketAt A P fun a => BHMVPlanar.vColour A ^ j (e a) := by
    rw [threadValue, LinkPoly.multiBracketAt]
    refine (sum_nbij' (fun m => m ∘ e.symm) (fun i => i ∘ e) (fun m hm => ?_) (fun i hi => ?_)
      (fun m _ => funext fun a => by simp) (fun i _ => funext fun a => by simp) fun m hm => ?_).symm
    · simp only [Fintype.mem_piFinset] at hm ⊢
      exact fun i => by simpa using hm (e.symm i)
    · simp only [Fintype.mem_piFinset] at hi ⊢
      exact fun a => hi (e a)
    · congr 1
      · exact Fintype.prod_equiv e _ _ fun a => by simp
      · rw [← he]
        congr
        funext a
        simp
  rw [h]
  refine KirbyColour.multiBracketAt_mem
    (KirbyColour.pow_mul_multiBracketAt_mem hA hp2 hAO P) _ fun a =>
      ⟨(X + C c) ^ j (e a), ?_⟩
  rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, pow_comp,
    add_comp, X_comp, C_comp, BHMVPlanar.vColour, hc]
  rfl

/-- The bracket form is integral on the threaded skeins. -/
theorem spaceBracket_threadEach_pow_vColour_mem {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {O : Subring ℂ} (hAO : (A : ℂ) ∈ O)
    (L : FramedLink (𝓡 3) E3) (j : Fin L.numComponents → ℕ) :
    spaceBracket A (SkeinModule.threadEach (standardOrientation 3) A L
      fun c => BHMVPlanar.vColour A ^ j c) ∈ O := by
  rw [spaceBracket_threadEach]
  exact threadValue_pow_vColour_mem hp2 hA hAO L j

end Canon.Skein.SpaceBracket

end

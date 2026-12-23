/-
Isotopic framed links of the two parts of the library are isotopic with their numberings.
-/
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Isotopy of framed links with numbered components

## Main statements

* `Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink`: framed links of period one whose links
  in the sphere are isotopic as ordered oriented links, with equal framing numbers, are isotopic
  with their numberings.
-/

open scoped Manifold ContDiff
open Metric Function Real Set

namespace Knot.IntFramedLink

/-- Framed links of period one are isotopic with their numberings when their links in the sphere
are isotopic as ordered oriented links and the framing numbers agree. -/
theorem isIsotopicVia_of_isotopicB_toLink {n : ℕ} {F G : Canon.SpatialFramedLink}
    {a : Fin n ≃ Fin F.numComponents} {b : Fin n ≃ Fin G.numComponents}
    (h : (ofPeriodOne F a).toSphere.toLink.IsotopicB (ofPeriodOne G b).toSphere.toLink)
    (hf : ∀ k, F.framingNumber (a k) = G.framingNumber (b k)) :
    F.IsIsotopicVia G (a.symm.trans b) := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := Link.isotopic_toSphere_iff.1 h
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry fun u t => Φ u i (2 * π * t)) := fun i => by
    have h := hΦ i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hfam : ∀ u ∈ uIcc (0 : ℝ) 1, ∃ (M : Canon.Link) (c : Fin n ≃ Fin M.numComponents),
      ∀ i, M.curve (c i) = fun t => Φ u i (2 * π * t) :=
    fun u _ => ⟨(Φ u).toPeriodOne, Equiv.refl (Fin n), fun i => rfl⟩
  obtain ⟨ψ, hψ⟩ := Canon.Link.exists_ambientIsotopy_of_family
    (H := fun i u t => Φ u i (2 * π * t)) hH (a := 0) (b := 1) hfam
  refine Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq _ ψ (fun _ => .id)
    (fun k t => ?_) fun k => ?_
  · obtain ⟨j, rfl⟩ := a.surjective k
    have := hψ j t
    rw [h0, h1] at this
    have hs : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity) t
    simp only [ofPeriodOne_toLink, Link.ofPeriodOne_apply, hs] at this
    show ψ.toFun 1 (F.curve (a j) t) = G.curve ((a.symm.trans b) (a j)) t
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact this
  · obtain ⟨j, rfl⟩ := a.surjective k
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (hf j).symm

end Knot.IntFramedLink

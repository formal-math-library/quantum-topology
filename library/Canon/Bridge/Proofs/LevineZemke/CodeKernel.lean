/-
The dots at the components of a drawn record and those at the arcs of its code.
-/
import Canon.Bridge.Proofs.LevineZemke.DotKernel
import Canon.Bridge.Proofs.LinkHomology.CodeChains

/-!
# Dots at the components and at the arcs of the code

On homology the dot at a marked point depends, up to sign, on its component alone, and every arc
of the code carries a marked point.  So where the dots at all arcs of the code are injective in a
bidegree over the rational numbers, those at the chosen points of the components are injective on
the Gaussian cycles of the bidegree up to torsion.

## Main results

* `ClarkMorrisonWalker.exists_smul_mem_range_of_componentPoints`: this.
-/

noncomputable section

open Canon.LinkHomology KhovanovB
open BarNatan (OrientedTangleDiagram)

namespace ClarkMorrisonWalker

/-- **Dots injective at the arcs of the code are so at the components**, up to torsion. -/
theorem exists_smul_mem_range_of_componentPoints {X : OrientedTangleDiagram []}
    (F : Knot.Frame X.toCode) {d N q : ℤ}
    (hd : d = ((Finset.univ.filter fun c => X.toCode.1.sign X.toCode.2 c = -1).card : ℤ))
    (hN : N = q - ((Finset.univ.filter fun c => X.toCode.1.sign X.toCode.2 c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => X.toCode.1.sign X.toCode.2 c = -1).card : ℤ))
    (hcode : ∀ z ∈ bracketPiece ℚ X.toCode.1 d N, differential ℚ X.toCode.1 z = 0 →
      (∀ a : X.toCode.1.Edge, ∃ u ∈ bracketPiece ℚ X.toCode.1 (d - 1) (N - 2),
        differential ℚ X.toCode.1 u = basepointMap ℚ X.toCode.1 a z) →
      ∃ u ∈ bracketPiece ℚ X.toCode.1 (d - 1) N, differential ℚ X.toCode.1 u = z)
    {v : Canon.LinkHomology.Chains GaussianInt F.drawnDiagram.diagram}
    (hv : v ∈ khovanovChains GaussianInt F.drawnDiagram.diagram 0 q)
    (hdv : khovanovDifferential GaussianInt _ v = 0)
    (hdot : ∀ i : Fin F.n, ∃ n : ℤ, n ≠ 0 ∧
      n • pointDot GaussianInt F.drawnDiagram.diagram (componentPoint F.drawnDiagram i) v ∈
        LinearMap.range (khovanovDifferential GaussianInt _)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • v ∈ LinearMap.range (khovanovDifferential GaussianInt _) := by
  obtain ⟨Ψ, η, hη, hΨd, hΨp, hΨm⟩ := KhovanovB.exists_codeChains ℚ X.toCode.1 X.toCode.2
  have hP : F.drawnDiagram.diagram.IsPlanar := F.toDrawing.isPlanar
  refine exists_smul_mem_range_of_pointDots hP id (fun z hz hdz hx => ?_) hv hdv fun p => ?_
  · have hz' : Ψ z ∈ bracketPiece ℚ X.toCode.1 d N := by
      have h := (hΨm 0 q z).1 hz
      rwa [zero_add, ← hN, ← hd] at h
    obtain ⟨u, -, hu⟩ := hcode _ hz' (by
      rw [← hΨd]
      exact (congrArg Ψ hdz).trans (map_zero Ψ)) fun a => by
      obtain ⟨p, rfl⟩ := hη a
      obtain ⟨u, hu, hdu⟩ := hx p
      have h := (hΨm _ _ u).1 hu
      rw [← hd] at h
      refine ⟨Ψ u, ?_, ?_⟩
      · convert h using 2 <;> omega
      · rw [← hΨd, ← hΨp]
        exact congrArg Ψ hdu
    refine ⟨Ψ.symm u, Ψ.injective ?_⟩
    rw [← hu, ← Ψ.apply_symm_apply u, ← hΨd]
    simp
  · obtain ⟨n, hn, hm⟩ := hdot (pointComponent F.drawnDiagram p)
    obtain ⟨w, hw⟩ : n • (pointDot GaussianInt F.drawnDiagram.diagram
        (componentPoint F.drawnDiagram (pointComponent F.drawnDiagram p)) v) ∈ _ := hm
    have h := eqOnHomology_signedDot (R := GaussianInt) (X := F.drawnDiagram)
      (pointComponent_componentPoint F.drawnDiagram (pointComponent F.drawnDiagram p)).symm v hdv
    refine ⟨n, hn, ?_⟩
    have h' := zsmul_mem h n
    rw [smul_sub, signedDot, signedDot, LinearMap.smul_apply, LinearMap.smul_apply, smul_comm n,
      smul_comm n, ← hw] at h'
    have h'' := add_mem h' (zsmul_mem (LinearMap.mem_range_self
      (khovanovDifferential GaussianInt F.drawnDiagram.diagram) w)
      (if windingColour F.drawnDiagram (componentPoint F.drawnDiagram
        (pointComponent F.drawnDiagram p)) then -1 else 1 : ℤ))
    erw [sub_add_cancel] at h''
    split_ifs at h''
    · simpa using neg_mem h''
    · simpa using h''

end ClarkMorrisonWalker

end

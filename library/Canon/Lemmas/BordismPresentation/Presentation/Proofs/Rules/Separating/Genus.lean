/-
The genera of the sides of a separating curve.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainChart
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Sides
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler

/-!
# The genera of the two sides

A surface with a chain of `2 n` curves has genus at least `n`, as the first curve would otherwise
bound a disc in the complement of the following ones. The genera of the capped sides of a
separating curve add up to that of the surface, as capping adds two to the Euler characteristic.

## Main results

* `BordismPresentation.Separating.le_of_isTransverseChain`: the bound.
* `BordismPresentation.Separating.isSurfaceOfType_side`: with chains of full length on both
  sides, the types of the sides.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff Topology

namespace BordismPresentation.Separating

/-- A chain of `2 n` curves needs genus `n`. -/
theorem le_of_isTransverseChain {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {n m : ℕ}
    (hT : homTwoCard T.carrier = 2 ^ (2 * m)) {d : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}
    (hd : IsTransverseChain d (2 * n)) : n ≤ m := by
  by_contra! hlt
  have hcard := hd.ncard_inter 1 le_rfl (by omega)
  have hconn := T.isConnected_compl_of_isTransverse (hd.isTransverse 1 le_rfl (by omega)) hcard
  obtain ⟨z, hz⟩ := hconn.nonempty
  obtain ⟨f, hf, hfi, hfS⟩ := (d 1).exists_planeChart_off_chain hT (d := fun i => d (i + 2))
    ⟨fun i h1 h2 => hd.isTransverse (i + 2) (by omega) (by omega),
      fun i h1 h2 => hd.ncard_inter (i + 2) (by omega) (by omega),
      fun i j h1 h2 h3 => hd.disjoint (i + 2) (j + 2) (by omega) (by omega) (by omega)⟩
    (fun i h1 h2 => hd.disjoint 1 (i + 2) le_rfl (by omega) (by omega)) hz
  have hU : IsOpen (f '' Metric.ball 0 1) := hf.isOpenMap _ Metric.isOpen_ball
  have hK : IsClosed (f '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hf.contMDiff.continuous).isClosed
  have hcov : (d 1).rangeᶜ ⊆ f '' Metric.ball 0 1 ∪ (f '' Metric.closedBall 0 1)ᶜ := fun y hy => by
    by_cases h : y ∈ f '' Metric.closedBall 0 1
    · rw [← Metric.ball_union_sphere, image_union, hfS] at h
      exact .inl (h.resolve_right hy)
    · exact .inr h
  have hball : f 0 ∈ (d 1).rangeᶜ := fun h => by
    rw [← hfS] at h
    obtain ⟨w, hw, hwe⟩ := h
    exact Metric.sphere_disjoint_ball.le_bot ⟨hw, hfi hwe ▸ Metric.mem_ball_self one_pos⟩
  have hout : f 2 ∈ (d 1).rangeᶜ ∧ f 2 ∉ f '' Metric.closedBall 0 1 := by
    have h2 : f 2 ∉ f '' Metric.closedBall 0 1 := fun ⟨w, hw, hwe⟩ => by
      obtain rfl := hfi hwe
      norm_num at hw
    exact ⟨fun h => h2 (image_mono Metric.sphere_subset_closedBall (hfS.symm ▸ h)), h2⟩
  have hsub := hconn.isPreconnected.subset_left_of_subset_union hU hK.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono Metric.ball_subset_closedBall)) hcov
    ⟨f 0, hball, 0, Metric.mem_ball_self one_pos, rfl⟩
  exact hout.2 (image_mono Metric.ball_subset_closedBall (hsub hout.1))

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} {C : γ.CutAndCap}

/-- **The types of the sides**, given chains on them whose lengths add up to twice the genus. -/
theorem isSurfaceOfType_side {g a b : ℕ} (hS : IsSurfaceOfType g 0 S.carrier)
    (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0)) (hab : g = a + b)
    {c : ℕ → SimpleClosedCurve (𝓡 2) (side C (C.disc₁ 0)).carrier}
    (hc : IsTransverseChain c (2 * a))
    {d : ℕ → SimpleClosedCurve (𝓡 2) (side C (C.disc₂ 0)).carrier}
    (hd : IsTransverseChain d (2 * b)) :
    IsSurfaceOfType a 0 (side C (C.disc₁ 0)).carrier ∧
      IsSurfaceOfType b 0 (side C (C.disc₂ 0)).carrier := by
  have := hS.connectedSpace
  obtain ⟨m₁, φ₁, -⟩ := StandardSurface.exists_diffeomorph_standardSurface (side C (C.disc₁ 0))
  obtain ⟨m₂, φ₂, -⟩ := StandardSurface.exists_diffeomorph_standardSurface (side C (C.disc₂ 0))
  have ha := le_of_isTransverseChain
    ((homTwoCard_congr φ₁.toHomeomorph).trans (StandardSurface.homTwoCard_surface m₁)) hc
  have hb := le_of_isTransverseChain
    ((homTwoCard_congr φ₂.toHomeomorph).trans (StandardSurface.homTwoCard_surface m₂)) hd
  obtain ⟨ψ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
  have hχ := ClosedOrientedManifold.hasEulerChar_add_two_of_cut γ
    (Set.disjoint_iff_forall_ne.1 C.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩)
    C.contMDiffOn_toFun.continuousOn C.contMDiffOn_invFun.continuousOn C.mapsTo_toFun
    C.mapsTo_invFun C.leftInvOn C.rightInvOn
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph ψ.toHomeomorph.symm)
  have hsum := (HasEulerChar.union_of_disjoint (component C (C.disc₁ 0)).isOpen
    (component C (C.disc₂ 0)).isOpen (Set.disjoint_left.2 fun y hy hy' => hsep (by
      rw [connectedComponent_eq hy, ← connectedComponent_eq hy']
      exact mem_connectedComponent))
    ((StandardSurface.hasEulerChar_surface m₁).of_homeomorph φ₁.toHomeomorph.symm)
    ((StandardSurface.hasEulerChar_surface m₂).of_homeomorph φ₂.toHomeomorph.symm)).of_homeomorph
    ((Homeomorph.setCongr (eq_univ_of_forall mem_connectedComponent_centre)).trans
      (Homeomorph.Set.univ _))
  have h := hχ.unique hsum
  obtain rfl : m₁ = a := by omega
  obtain rfl : m₂ = b := by omega
  exact ⟨(StandardSurface.isSurfaceOfType _).of_homeomorph φ₁.toHomeomorph.symm,
    (StandardSurface.isSurfaceOfType _).of_homeomorph φ₂.toHomeomorph.symm⟩

end BordismPresentation.Separating

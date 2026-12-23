/-
Cobordisms with a linking matrix which vanishes between top components are Lagrangian.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle

/-!
# Linking matrices and the Lagrangian conditions

In a homology cube the meridians span the first homology of a presented cobordism.  Those of the
bottom components come from the bottom Lagrangian and those of the top ones from the top surface,
so a cobordism with a linking matrix which vanishes between top components is Lagrangian.

## Main results

* `FiniteTypeFoundations.Cobordism.IsLinkingMatrix.isLagrangian`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Windings HandleTwist

/-- A class of the bottom Lagrangian is the combination of the loops `αᵢ` by its windings. -/
theorem eq_sum_alphaLoop_of_mem {g : ℕ} {x : firstHomology (standardSurface g)}
    (hx : x ∈ surfaceLagrangian g) :
    x = ∑ i, winding (angleMap i) x • loopClassInt (alphaLoop i) := by
  refine sub_eq_zero.1 (eq_zero_of_windings (fun j => ?_) fun j => ?_)
  · simp [map_sum, core_alphaLoop, Finset.sum_ite_eq]
  · simp [map_sum, along_alphaLoop, mem_surfaceLagrangian_iff.1 hx j]

/-- **A linking matrix without linking between top components makes a cobordism Lagrangian.** -/
theorem Cobordism.IsLinkingMatrix.isLagrangian {g f : ℕ} {M : Cobordism g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (h : M.IsLinkingMatrix L)
    (h0 : ∀ i j : Fin g, L (.inl i) (.inl j) = 0) : M.IsLagrangian := by
  obtain ⟨T, hT, hTM, hL⟩ := h
  obtain ⟨J, hJ, -⟩ := hTM.exists_map
  have hbot : ∀ i, M.meridianClass (.inr i) ∈
      (surfaceLagrangian f).map (firstHomologyMap M.bottom) := fun i =>
    Submodule.mem_map_of_mem (loopClassInt_alphaLoop_mem i)
  refine ⟨eq_top_iff.2 fun x _ => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := T.exists_sum_meridians
      (BottomTopTangle.subsingleton_of_isHomologyCube hT one_ne_zero)
      (firstHomologyMap (J : C(M.carrier, T.exterior)) x)
    have hx : x = ∑ a, n a • M.meridianClass a := by
      refine Function.LeftInverse.injective
        (g := firstHomologyMap (J.symm : C(T.exterior, M.carrier)))
        (fun y => firstHomologyMap_leftInverse (u := (J : C(M.carrier, T.exterior)))
          J.symm_apply_apply y) ?_
      rw [hn, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_zsmul, (hJ a).2]
    rw [hx]
    refine Submodule.sum_mem _ fun a _ => zsmul_mem ?_ _
    rcases a with i | i
    · exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
    · exact Submodule.mem_sup_left (hbot i)
  · rintro _ ⟨x, hx, rfl⟩
    rw [eq_sum_alphaLoop_of_mem hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul]
    refine zsmul_mem ?_ _
    show M.longitudeClass (.inl i) ∈ _
    rw [hL.classes hTM]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases a with j | j
    · rw [h0 j i, zero_zsmul]
      exact Submodule.zero_mem _
    · exact zsmul_mem (hbot j) _

end FiniteTypeFoundations

end

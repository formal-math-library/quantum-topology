import Canon.Bridge.Proofs.Export.FiniteType.FramedClosure

/-!
# A framed closure read from any word of its braid

The link of a closure of a framed braid is isotopic to the closed braid of every word of the
braid, with the names of the components kept.

## Main results

* `Export.IsBraidClosureThrough.exists_closedBraid`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric (sphere)

namespace Export

variable {n m : ℕ} {β : Braid.BraidGroup n} {φ : Fin n → ℤ} {g : Fin n → Fin m}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The link of a framed closure is isotopic to the closed braid of any word of the braid, the
component through each position keeping its name. -/
theorem IsBraidClosureThrough.exists_closedBraid (h : IsBraidClosureThrough β g L.toLink)
    {w' : List (Fin (n - 1) × Bool)}
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w') = β) :
    ∃ (f : Fin m → Fin n) (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      Braid.IsClosedBraidFrom w' f L₀ ∧ L.toLink.IsotopicB L₀.toSphere ∧
        ∀ p, (Braid.strandPerm w').SameCycle (f (g p)) p := by
  obtain ⟨w, f, L₀, hwβ, hB, hiso, hcyc⟩ := h
  have hiff : ∀ p q, (Braid.strandPerm w').SameCycle p q ↔ (Braid.strandPerm w).SameCycle p q :=
    fun p q => by rw [sameCycle_strandPerm_iff hw, sameCycle_strandPerm_iff hwβ]
  obtain ⟨L₀', hB'⟩ : ∃ L₀', Braid.IsClosedBraidFrom w' f L₀' :=
    ⟨_, Braid.ClosedBraid.isClosedBraidFrom_closedBraid w' f fun k => by
      simpa only [hiff] using hB.1 k⟩
  have hg : ∀ p, (Braid.strandPerm w).SameCycle (f (g p)) p := fun p =>
    (sameCycle_strandPerm_iff hwβ).2 (hcyc p)
  have hg' : ∀ p, (Braid.strandPerm w').SameCycle (f (g p)) p := fun p => (hiff _ _).2 (hg p)
  have hw' : Canon.BraidGroup.ofWord w' =
      (1 : Canon.BraidGroup n)⁻¹ * Canon.BraidGroup.ofWord w * 1 := by
    rw [inv_one, one_mul, mul_one, ← Braid.groupEquiv_mk, ← Braid.groupEquiv_mk, hw, hwβ]
  have hc := Canon.BraidWord.isIsotopicMatching_closedLink_conj (1 : Canon.BraidGroup n) hw'
  rw [map_one] at hc
  obtain ⟨e, ψ, r, H, he⟩ := (hB.isIsotopicMatching_closedLink g hg).trans
    (hc.trans (hB'.isIsotopicMatching_closedLink g hg').symm)
  refine ⟨f, L₀', hB', hiso.trans ?_, hg'⟩
  have hid : ∀ c, e c = c := fun c => by
    have : g (f c) = c := (hB.1 _).unique (hg _) (Equiv.Perm.SameCycle.refl _ _)
    rw [← this, he]
  refine (Knot.Link.isotopicB_ofPeriodOne (Equiv.refl (Fin m)) ψ r fun c t =>
    (H c t).trans (congrArg (fun i => L₀'.toPeriodOne.curve i _) (hid c))).toSphere.trans ?_
  exact Knot.Link.IsotopicB.of_eq
    (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀'))

end Export

end

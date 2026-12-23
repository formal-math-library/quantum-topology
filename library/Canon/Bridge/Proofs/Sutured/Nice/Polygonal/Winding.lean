/-
Two fingers that wind once about the core of a band.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.SideLift
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.TwoPushes
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerModel

/-!
# Two fingers across the core of a band

Of a graph off a band, one part is pushed by a finger across the core and from the tip by a second
finger, off the core, onto the other part.  The way of the point that arrives there winds once
about the core, so the graph improves.

## Main results

* `Sutured.Nice.improves_of_fingers`.
-/

noncomputable section

open Set Filter Function Topology Real
open Canon.Floer.Heegaard (fingerProfile one_lt_fingerProfile_iff fingerProfile_eq_one_iff
  fingerProfile_eq)
open scoped Manifold ContDiff unitInterval

namespace Sutured.Nice

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]
  {A B : Set S} {χ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}

omit [IsManifold (𝓡 2) ∞ S] in
/-- **Two fingers.**  A finger across the core and one from its tip onto the other part improve
the graph of the two parts. -/
theorem improves_of_fingers (x₀ : S) [Finite (ZerothHomotopy (A ∪ B : Set S))]
    (hA : IsClosed A) (hB : IsClosed B) {e : ℝ × ℝ → S} (he : Canon.IsAnnularBand (𝓡 2) e)
    (hoff : Disjoint (A ∪ B) (range e)) (hχ : χ.target = univ)
    (hline : ∀ z ∈ χ.source, (z ∈ (range fun t => e (t, (0 : ℝ))) ↔ χ z 1 = 1) ∧
      (z ∈ A ↔ χ z 1 = 0) ∧ z ∉ B)
    {t : ℝ} (ht : e (t, 0) ∈ χ.source) (hside : ∀ᶠ w in 𝓝[>] 0, χ (e (t, w)) 1 < 1)
    (Φ : C(ℝ × S, S)) (hΦ : ∀ z, Φ (0, z) = z) (hΦo : ∀ u, ∀ z ∉ χ.source, Φ (u, z) = z)
    (hΦs : ∀ u, ∀ z ∈ χ.source, Φ (u, z) ∈ χ.source)
    (hΦl : ∀ z ∈ χ.source, z ∈ (fun z => Φ (1, z)) '' A ↔ χ z 1 = fingerProfile (χ z 0))
    (hψ : ψ.target = univ)
    (hline' : ∀ z ∈ ψ.source, z ∉ (range fun t => e (t, (0 : ℝ))) ∧
      (z ∈ (fun z => Φ (1, z)) '' A ↔ ψ z 1 = 0) ∧ (z ∈ B ↔ ψ z 1 = 1))
    (htip : ψ.symm 0 ∈ χ.source ∧ 1 < χ (ψ.symm 0) 1)
    (Ψ : C(ℝ × S, S)) (hΨ : ∀ z, Ψ (0, z) = z) (hΨo : ∀ u, ∀ z ∉ ψ.source, Ψ (u, z) = z)
    (hΨs : ∀ u, ∀ z ∈ ψ.source, Ψ (u, z) ∈ ψ.source)
    (hΨl : ∀ z ∈ ψ.source, z ∈ (fun z => Ψ (1, Φ (1, z))) '' A ↔
      ψ z 1 = fingerProfile (ψ z 0)) :
    Improves x₀ ((fun z => Ψ (1, Φ (1, z))) '' A ∪ B) (A ∪ B) := by
  set A' := (fun z => Φ (1, z)) '' A
  set core := range fun t => e (t, (0 : ℝ))
  have hψm : ∀ v, ψ.symm v ∈ ψ.source := fun v => ψ.map_target (hψ ▸ mem_univ v)
  have hψv : ∀ v, ψ (ψ.symm v) = v := fun v => ψ.right_inv (hψ ▸ mem_univ v)
  have hψc : Continuous ψ.symm := by
    rw [← continuousOn_univ, ← hψ]
    exact ψ.continuousOn_symm
  have hχc : Continuous χ.symm := by
    rw [← continuousOn_univ, ← hχ]
    exact χ.continuousOn_symm
  -- the line of the second chart lies on the tip
  set L : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 1 = 0}
  set U := χ.source ∩ χ ⁻¹' {v | 1 < v 1}
  set W : Set S := χ.symm '' ((fun x : ℝ => !₂[x, fingerProfile x]) '' Icc (-1) 1)
  have hW : IsClosed W := ((isCompact_Icc.image (f := fun x : ℝ => !₂[x, fingerProfile x]) (by
    have := Canon.Floer.Heegaard.contDiff_fingerProfile.continuous
    fun_prop)).image hχc).isClosed
  have hU : IsOpen U := χ.isOpen_inter_preimage
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  have hwid : ∀ {z}, z ∈ χ.source → z ∈ A' → 1 ≤ χ z 1 → z ∈ W := fun {z} hz hzA h => by
    have hg := (hΦl z hz).1 hzA
    have hx : χ z 0 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
      rcases h.eq_or_lt with h | h
      · rcases fingerProfile_eq_one_iff.1 (hg.symm.trans h.symm) with hx | hx <;>
          rw [hx] <;> norm_num
      · exact (one_lt_fingerProfile_iff.1 (hg ▸ h)).le
    refine ⟨_, ⟨χ z 0, hx, ?_⟩, χ.left_inv hz⟩
    ext l; fin_cases l <;> simp [hg]
  have hLA : ∀ z ∈ ψ.symm '' L, z ∈ A' ∧ z ∉ core := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hline' _ (hψm v)).2.1.2 (by rw [hψv]; exact hv), (hline' _ (hψm v)).1⟩
  have htipU : ψ.symm '' L ⊆ U := by
    have hpre : IsPreconnected (ψ.symm '' L) :=
      ((convex_singleton (0 : ℝ)).linear_preimage
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap).isPreconnected.image _
        hψc.continuousOn
    have hcov : ψ.symm '' L ⊆ U ∪ Wᶜ := fun z hz => by
      refine (em (z ∈ W)).imp (fun hzW => ?_) id
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hzW
      have hxs : χ.symm !₂[x, fingerProfile x] ∈ χ.source := χ.map_target (hχ ▸ mem_univ _)
      refine ⟨hxs, ?_⟩
      show 1 < χ (χ.symm _) 1
      rw [χ.right_inv (hχ ▸ mem_univ _)]
      have h1 : 1 ≤ fingerProfile x := by
        have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx)
        rw [fingerProfile_eq (by linarith)]
        linarith
      have hne : fingerProfile x ≠ 1 := fun h => (hLA _ hz).2
        ((hline _ hxs).1.2 (by rw [χ.right_inv (hχ ▸ mem_univ _)]; simpa using h))
      simpa using lt_of_le_of_ne h1 (Ne.symm hne)
    refine (isPreconnected_iff_subset_of_disjoint.1 hpre U Wᶜ hU hW.isOpen_compl hcov
      (eq_empty_of_forall_notMem fun z ⟨hz, hzU, hzW⟩ =>
        hzW (hwid hzU.1 (hLA _ hz).1 hzU.2.le))).resolve_right fun h => ?_
    have h0 : ψ.symm 0 ∈ ψ.symm '' L := ⟨0, rfl, rfl⟩
    exact h h0 (hwid htip.1 (hLA _ h0).1 htip.2.le)
  -- the point that arrives on the other part
  set z₁ := ψ.symm !₂[1, 1] with hz1d
  have hz1 : z₁ ∈ B := (hline' _ (hψm _)).2.2.2 (by simp [hψv])
  obtain ⟨p, hp, hpz⟩ := (hΨl z₁ (hψm _)).2 (by
    simp [z₁, hψv, (fingerProfile_eq_one_iff (x := 1)).2])
  change Ψ (1, Φ (1, p)) = z₁ at hpz
  set y := Φ (1, p) with hy
  have hyψ : y ∈ ψ.source := by
    by_contra h
    exact h (((hΨo 1 y h).symm.trans hpz).symm ▸ hψm _)
  have hyU : y ∈ U := htipU ⟨ψ y, (hline' y hyψ).2.1.1 ⟨p, hp, rfl⟩, ψ.left_inv hyψ⟩
  have hpχ : p ∈ χ.source := by
    by_contra h
    exact h ((hΦo 1 p h).symm.trans hy.symm ▸ hyU.1)
  have hp0 : χ p 1 = 0 := (hline p hpχ).2.1.1 hp
  -- the parts are fixed at their common points
  have hfix : ∀ u, ∀ z ∈ A, z ∈ B → Φ (u, z) = z ∧ Ψ (u, z) = z := fun u z hzA hzB => by
    have hzχ : z ∉ χ.source := fun h => (hline z h).2.2 hzB
    refine ⟨hΦo u z hzχ, hΨo u z fun h => ?_⟩
    have h0 := (hline' z h).2.1.1 ⟨z, hzA, hΦo 1 z hzχ⟩
    rw [(hline' z h).2.2.1 hzB] at h0
    exact one_ne_zero h0
  -- the winding
  obtain ⟨Λ, hΛ, hout, hΛc, hup, hdown⟩ := exists_sideLift he
  let f : C(S, Circle) := ⟨fun z => Canon.IsAnnularBand.dualMap e z, by
    have h : Continuous fun x => (Canon.IsAnnularBand.dualMap e x : ℂ) :=
      he.contMDiff_dualMap.continuous
    exact h.subtype_mk fun x => (Canon.IsAnnularBand.dualMap e x).2⟩
  refine improves_of_two_pushes x₀ hA hB Φ Ψ hΦ hΨ hfix hp (hpz ▸ hz1) (f := f)
    (fun z hz => ?_) fun L₁ L₂ hL₁ hL₂ => ?_
  · exact he.dualMap_eq_one fun h => disjoint_left.1 hoff hz (image_subset_range _ _ h)
  set τ : C(I, S) := ⟨fun u => Φ ((u : ℝ), p), by fun_prop⟩
  have h₁ := lift_sub_of_crossing he hχ (fun z hz => (hline z hz).1) ht hside hΛ hΛc (hup t)
    (hdown t) (τ := τ) (range_subset_iff.2 fun u => hΦs _ p hpχ)
    (by simp [τ, hΦ, hp0]) (by simp only [τ, ContinuousMap.coe_mk, Icc.coe_one]; exact hyU.2)
    (L := L₁) hL₁
  have hcore : ∀ u : I, Ψ ((u : ℝ), y) ∈ coreᶜ := fun u => (hline' _ (hΨs _ y hyψ)).1
  have h₂ := lift_sub_eq L₂.continuous
    (hΛc.comp_continuous (f := fun u : I => Ψ ((u : ℝ), y)) (by fun_prop) hcore)
    (fun u => (hL₂ u).trans (hΛ _).symm) 0 1
  have h₀ : ∀ x ∈ A ∪ B, Λ x = 0 := fun x hx => hout x (disjoint_left.1 hoff hx)
  simp only [τ, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, hΦ] at h₁ h₂
  simp only [comp_apply, Icc.coe_one, Icc.coe_zero, hΨ, hy.symm, hpz] at h₁ h₂
  rw [h₀ p (Or.inl hp)] at h₁
  rw [h₀ z₁ (Or.inr hz1)] at h₂
  linarith [Real.pi_pos]

end Sutured.Nice

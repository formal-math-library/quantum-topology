/-
Neighbouring circles of a split are not conjugate in the group of its surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Arcs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Surface
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Boundary
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Neighbouring circles are not conjugate

In a free basis at a pair of neighbouring circles of the surface one circle is a generator and the
other the last boundary word, so unless the surface is an annulus neither is conjugate to the
other or its inverse.  So no strand comes from the surface.

## Main results

* `CyclicSurgery.Split.loop_not_conj`: the based circles.
* `CyclicSurgery.Split.sideStrand_notMem_range_of_isOfType`: the strands.
-/

open Set Function Topology Surface FundamentalGroup
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

/-- The first generator is not conjugate to the last boundary word, up to inverse, unless there
are two circles and no handle. -/
theorem peripheralWord_last_ne_conj {g m : ℕ} (hm : 0 < m) (hgm : g ≠ 0 ∨ 1 < m)
    (c : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) (ε : ℤˣ) :
    peripheralWord g m (Fin.last m) ≠
      c * FreeGroup.of (Sum.inr ⟨0, hm⟩) ^ (ε : ℤ) * c⁻¹ := by
  intro h
  rw [peripheralWord_last] at h
  rcases Nat.lt_or_ge 1 m with h2 | h1
  · let φ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Multiplicative ℤ :=
      FreeGroup.lift fun a => if a = Sum.inr ⟨1, h2⟩ then .ofAdd 1 else 1
    have hR : φ (FreeGroup.map Sum.inl (surfaceRelator g)) = 1 := by
      simp [surfaceRelator, map_list_prod, List.map_ofFn, φ, List.prod_ofFn]
    have hP : φ (List.ofFn fun j : Fin m => FreeGroup.of (Sum.inr j)).prod = .ofAdd 1 := by
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn, Finset.prod_eq_single ⟨1, h2⟩]
      · simp [φ]
      · intro j _ hj
        simp [φ, hj]
      · simp
    have h' := congrArg φ h
    rw [map_inv, map_mul, hR, hP, one_mul, map_mul, map_mul, map_zpow, map_inv] at h'
    simp [φ] at h'
  · obtain rfl : m = 1 := by omega
    have hg : g ≠ 0 := hgm.resolve_right (by omega)
    obtain ⟨h₁, h₂⟩ := Manifold3.CyclicSurgery.Tower.mul_of_ne_conj
      (surfaceRelator_ne_one hg) (⟨0, hm⟩ : Fin 1) c
    have hP : (List.ofFn fun j : Fin 1 => FreeGroup.of (Sum.inr j : (Fin g ⊕ Fin g) ⊕ Fin 1)).prod =
        FreeGroup.of (Sum.inr ⟨0, hm⟩) := by simp
    rw [hP] at h
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine h₂ (inv_inj.1 (h.trans ?_))
      simp [mul_assoc]
    · refine h₁ (inv_inj.1 (h.trans ?_))
      simp [mul_assoc]

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- A based circle represents that circle. -/
private theorem representsLoop_loop (l : ℕ) :
    RepresentsLoop (S.loop x₀ l) (S.surfaceCircle (l + 1)) := by
  refine ⟨PathConnectedSpace.somePath x₀ (S.circleMap l 1), ?_⟩
  have h : S.loop x₀ l = fromPath (qmk (((PathConnectedSpace.somePath x₀ (S.circleMap l 1)).trans
      (circleLoop (S.circleMap l))).trans
        (PathConnectedSpace.somePath x₀ (S.circleMap l 1)).symm)) := rfl
  rw [h, mk_trans_trans_symm]
  have e := fundamentalGroupMulEquivOfPath_symm_apply
    (PathConnectedSpace.somePath x₀ (S.circleMap l 1)).symm
    (fromPath (qmk (circleLoop (S.circleMap l))))
  rw [Path.symm_symm] at e
  exact e

variable {g : ℕ} (hg : IsOfType S.surface g (2 * S.num) 0)
  (hb : ∀ y : S.surface, ¬ IsPlanarAt y ↔ ∃ l u, S.circle l u = y)
  (hann : g ≠ 0 ∨ 1 < S.num)

include hg hb hann in
/-- **Neighbouring circles are not conjugate.** -/
theorem loop_not_conj (l : ℕ) (d : FundamentalGroup S.surface x₀) :
    d * S.loop x₀ l * d⁻¹ ≠ S.loop x₀ (l + 1) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m, 2 * S.num = m + 1 :=
    ⟨2 * S.num - 1, by have := S.num_pos; omega⟩
  have hm0 : 0 < m := by have := S.num_pos; omega
  obtain ⟨Φ, hΦ⟩ := S.exists_pairBasis (l := l + 1) hg hb hm x₀
  obtain ⟨δ, y, hy, hΦy⟩ := hΦ (⟨0, hm0⟩ : Fin m).castSucc
  obtain ⟨δ', y', hy', hΦy'⟩ := hΦ (Fin.last m)
  have e₀ : S.surfaceCircle (l + 1 + 2 * S.num - ((⟨0, hm0⟩ : Fin m).castSucc : Fin (m + 1))) =
      S.surfaceCircle (l + 1) :=
    S.eq_surfaceCircle (fun _ => rfl) (S.circle_eq_of_modEq
      ((S.index_cases (l := l + 1) hm (⟨0, hm0⟩ : Fin m).castSucc).1.2 rfl))
  have e₁ : S.surfaceCircle (l + 1 + 2 * S.num - (Fin.last m : Fin (m + 1))) =
      S.surfaceCircle (l + 1 + 1) :=
    S.eq_surfaceCircle (fun _ => rfl) (S.circle_eq_of_modEq
      ((S.index_cases (l := l + 1) hm (Fin.last m)).2.2 rfl))
  rw [e₀] at hy
  rw [e₁] at hy'
  obtain ⟨c, hc⟩ := isConj_iff.1 (hy.isConj (S.representsLoop_loop x₀ l))
  obtain ⟨c', hc'⟩ := isConj_iff.1 (hy'.isConj (S.representsLoop_loop x₀ (l + 1)))
  rw [← hc, ← hc'] at h
  have h' := congrArg Φ h
  simp only [map_mul, map_inv, hΦy, hΦy', peripheralWord_castSucc] at h'
  refine peripheralWord_last_ne_conj hm0 (hann.imp_right fun h => by omega)
    ((Φ c')⁻¹ * (Φ d * Φ c)) (δ * δ') ?_
  rw [Units.val_mul, zpow_mul, ← conj_zpow, show (Φ c')⁻¹ * (Φ d * Φ c) *
      FreeGroup.of (Sum.inr ⟨0, hm0⟩) ^ (δ : ℤ) * ((Φ c')⁻¹ * (Φ d * Φ c))⁻¹ =
      (Φ c')⁻¹ * (Φ d * (Φ c * FreeGroup.of (Sum.inr ⟨0, hm0⟩) ^ (δ : ℤ) * (Φ c)⁻¹) * (Φ d)⁻¹) *
        Φ c' by group, h']
  conv_rhs => rw [show (Φ c')⁻¹ * (Φ c' * peripheralWord g m (Fin.last m) ^ (δ' : ℤ) * (Φ c')⁻¹) *
    Φ c' = peripheralWord g m (Fin.last m) ^ (δ' : ℤ) by group, ← zpow_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, zpow_one]

include hg hb hann in
/-- **No strand comes from the surface**, when the surface is injective and no annulus. -/
theorem sideStrand_notMem_range_of_isOfType (hinj : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
    {k : ℕ} (hk : 0 < k) :
    S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range :=
  S.sideStrand_notMem_range x₀ hinj (S.loop_not_conj x₀ hg hb hann) hk

end CyclicSurgery.Split

end

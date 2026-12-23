import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic

/-!
# Isotopy of disjoint essential circles in an annulus to levels

Finitely many disjoint embedded circles in an open band of the cylinder, none of them
null-homotopic, are carried to levels by one isotopy that moves nothing outside the band. A shear
of the lower half of the band puts them at levels; conjugating it by vertical translations gives
the isotopy, as translations by half the width take that half out of reach of the shear.

## Main results

* `Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_levels`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- Disjoint essential circles in an open band of the cylinder are isotopic to levels by an
isotopy that is fixed outside the band. -/
theorem exists_isIsotopicToIdRel_levels {ι : Type*} {lo hi : ℝ} (hlh : lo < hi) (s : Finset ι)
    (J : ι → C(Circle, Circle × ℝ)) (hinj : ∀ i ∈ s, Injective (J i))
    (hJ : ∀ i ∈ s, ∀ u, (J i u).2 ∈ Ioo lo hi) (hn : ∀ i ∈ s, ¬ (J i).Nullhomotopic)
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (range (J i)) (range (J j))) :
    ∃ φ : Circle × ℝ ≃ₜ Circle × ℝ,
      Canon.IsIsotopicToIdRel ((univ : Set Circle) ×ˢ Ioo lo hi)ᶜ φ ∧
        ∃ c : ι → ℝ, ∀ i ∈ s, c i ∈ Ioo lo hi ∧ φ '' range (J i) = univ ×ˢ {c i} := by
  set δ : ℝ := (hi - lo) / 2 with hδ
  set m : ℝ := lo + δ with hm
  have hmem : m ∈ Ioo lo hi := by constructor <;> linarith
  set S : Set ℝ := insert m (⋃ i ∈ s, range fun u => (J i u).2) with hS
  have hSc : IsCompact S :=
    (s.finite_toSet.isCompact_biUnion fun i _ => isCompact_range (by fun_prop)).insert _
  obtain ⟨b₀, hb₀S, hb₀⟩ := hSc.exists_isGreatest ⟨_, mem_insert _ _⟩
  have hb₀hi : b₀ < hi := by
    simp only [hS, mem_insert_iff, mem_iUnion, mem_range] at hb₀S
    rcases hb₀S with rfl | ⟨i, hi', u, rfl⟩
    exacts [hmem.2, (hJ i hi' u).2]
  obtain ⟨b, hb, hbhi⟩ := exists_between hb₀hi
  have hJb : ∀ i ∈ s, ∀ u, (J i u).2 < b := fun i hi' u =>
    (hb₀ (Or.inr (mem_biUnion hi' (mem_range_self u)))).trans_lt hb
  have hlb : lo < b := hmem.1.trans ((hb₀ (mem_insert _ _)).trans_lt hb)
  obtain ⟨f, hf, hfo, hfl, -⟩ := Canon.exists_levelShift (a := b) (b := m) ⟨hlb, hbhi⟩ hmem
  have hflo : f lo = lo := hfo lo fun h => h.1.false
  have hfb : f b = m := by
    rw [hfl b ⟨hlb.le, le_rfl⟩, div_self (sub_pos.2 hlb).ne']
    ring
  let H : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr f
  have hHJ : ∀ i ∈ s, ∀ u, (H (J i u)).2 ∈ Ioo lo m := fun i hi' u => by
    have h₁ := hf (hJ i hi' u).1
    have h₂ := hf (hJb i hi' u)
    rw [hflo] at h₁
    rw [hfb] at h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨g, hg, c, hc⟩ := Canon.exists_isBandShear_levels hmem.1 s
    (fun i => (H : C(Circle × ℝ, Circle × ℝ)).comp (J i))
    (fun i hi' => H.injective.comp (hinj i hi')) hHJ
    (fun i hi' h => hn i hi' (by
      have := h.comp_right (H.symm : C(Circle × ℝ, Circle × ℝ))
      convert this using 1
      ext u <;> simp))
    (fun i hi' j hj hij => by
      simp only [ContinuousMap.coe_comp, range_comp]
      exact (disjoint_image_iff H.injective).2 (hd hi' hj hij))
  obtain ⟨Q, hQ⟩ := hg.exists_top
  let sh : ℝ → Circle × ℝ ≃ₜ Circle × ℝ := fun r =>
    (Homeomorph.refl Circle).prodCongr (Homeomorph.addRight r)
  let φ : Circle × ℝ ≃ₜ Circle × ℝ :=
    H.trans (g.symm.trans ((sh (-δ)).trans (g.trans ((sh δ).trans H.symm))))
  let Φ : I × (Circle × ℝ) ≃ₜ I × (Circle × ℝ) :=
    { toFun := fun p => (p.1, H.symm (Canon.cylinderShift ((p.1 : ℝ) * δ)
        (g (Canon.cylinderShift (-((p.1 : ℝ) * δ)) (g.symm (H p.2))))))
      invFun := fun p => (p.1, H.symm (g (Canon.cylinderShift ((p.1 : ℝ) * δ)
        (g.symm (Canon.cylinderShift (-((p.1 : ℝ) * δ)) (H p.2))))))
      left_inv := fun p => by simp [Canon.cylinderShift]
      right_inv := fun p => by simp [Canon.cylinderShift]
      continuous_toFun := by unfold Canon.cylinderShift; fun_prop
      continuous_invFun := by unfold Canon.cylinderShift; fun_prop }
  refine ⟨φ, ⟨Φ, fun p => rfl, fun x => ?_, fun x => ?_, fun τ x hx => ?_⟩,
    fun i => f.symm (c i), fun i hi' => ?_⟩
  · show ((0 : I), _) = _
    simp [Canon.cylinderShift]
  · show ((1 : I), _) = _
    simp [φ, sh, Canon.cylinderShift, Prod.map_def]
  · show (τ, _) = _
    have hx' : x.2 ∉ Ioo lo hi := fun h => hx ⟨trivial, h⟩
    have hHx : H x = x := Prod.ext rfl (hfo _ hx')
    have hHx' : H.symm x = x := H.symm_apply_eq.2 hHx.symm
    have hτ₀ : (0 : ℝ) ≤ (τ : ℝ) * δ := mul_nonneg τ.2.1 (by linarith)
    have hτ₁ : (τ : ℝ) * δ ≤ δ := mul_le_of_le_one_left (by linarith) τ.2.2
    simp only [hHx]
    rcases le_or_gt x.2 lo with h | h
    · rw [g.symm_apply_eq.2 (hg.apply_of_le x h).symm,
        hg.apply_of_le _ (show x.2 + -((τ : ℝ) * δ) ≤ lo by linarith)]
      simp [Canon.cylinderShift, hHx']
    · have h' : hi ≤ x.2 := not_lt.1 fun h' => hx' ⟨h, h'⟩
      have hgs : g.symm x = (Q.symm x.1, x.2) := g.symm_apply_eq.2 (by
        rw [hQ (Q.symm x.1, x.2) (hmem.2.le.trans h'), Q.apply_symm_apply])
      rw [hgs, hQ (Canon.cylinderShift _ (Q.symm x.1, x.2))
        (show m ≤ x.2 + -((τ : ℝ) * δ) by linarith)]
      simp [Canon.cylinderShift, hHx']
  · obtain ⟨hci, hgc⟩ := hc i hi'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hf.lt_iff_lt, f.apply_symm_apply, hflo]
      exact hci.1
    · refine lt_trans ?_ hbhi
      rw [← hf.lt_iff_lt, f.apply_symm_apply, hfb]
      exact hci.2
    · have hgH : g.symm '' (H '' range (J i)) = univ ×ˢ {c i} := by
        rw [show H '' range (J i) = g '' (univ ×ˢ {c i}) by rw [hgc, ← range_comp]; rfl,
          ← image_comp, g.symm_comp_self, image_id]
      have heq : EqOn φ (H.symm ∘ g.symm ∘ H) (range (J i)) := fun x hx => by
        have h₁ : g.symm (H x) ∈ (univ : Set Circle) ×ˢ ({c i} : Set ℝ) :=
          hgH ▸ mem_image_of_mem _ (mem_image_of_mem _ hx)
        have h₂ : (g.symm (H x)).2 + -δ ≤ lo := by
          rw [show (g.symm (H x)).2 = c i from h₁.2]
          linarith [hci.2]
        show H.symm (sh δ (g (sh (-δ) (g.symm (H x))))) = H.symm (g.symm (H x))
        rw [hg.apply_of_le _ (show (sh (-δ) (g.symm (H x))).2 ≤ lo from h₂)]
        simp [sh, Prod.map_def]
      rw [image_congr heq, image_comp, image_comp, hgH,
        show (H.symm : Circle × ℝ → Circle × ℝ) = Prod.map id f.symm from rfl,
        prodMap_image_prod, image_id, image_singleton]

end Manifold3.SeifertIsotopy

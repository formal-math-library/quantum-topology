/-
Isotopic diffeomorphisms have one class of mapping cylinders.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Bordism.Monoidal
import Canon.Lemmas.CGP.CylinderIsotopy

/-!
# Mapping cylinders of isotopic diffeomorphisms

The track of an isotopy, slowed down so that it is constant near the two ends, identifies the
mapping cylinders of its two ends.

## Main results

* `BordismB.ClosedOrientedManifold.OrientedDiffeo.Isotopic.ofDiffeo_eq`: isotopic oriented
  diffeomorphisms have the same class in the bordism category.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB.ClosedOrientedManifold.OrientedDiffeo

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Isotopic oriented diffeomorphisms have the same class in the bordism category. -/
theorem Isotopic.ofDiffeo_eq {f g : OrientedDiffeo M N} (h : f.Isotopic g) :
    Hom.ofDiffeo f.1 f.2 = Hom.ofDiffeo g.1 g.2 := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨Φ, hΦ, -, hΦo⟩ := CGP.exists_cylinderTrack N (fun t => (F 0).1.symm.trans (F t).1)
    (hF.comp (contMDiff_fst.prodMk ((F 0).1.symm.contMDiff.comp contMDiff_snd)))
    (fun x => (F 0).1.apply_symm_apply x)
  obtain ⟨ho, ε, hε, hin, hout⟩ := CGP.isCylinderMap_relabelIn_cylinder (F 0).1 (F 0).2
  have key : ∀ q : Icc (0 : ℝ) 1 × N.carrier, ((Φ q).1 : ℝ) = q.1 ∧
      (Φ q).2 = (F (CGP.isotopyTime q.1)).1 ((F 0).1.symm q.2) := fun q =>
    ⟨congrArg (fun r => (r.1 : ℝ)) (hΦ q), congrArg Prod.snd (hΦ q)⟩
  have bottom : ∀ (q : Icc (0 : ℝ) 1 × N.carrier) (t : ℝ) (x : M.carrier), 0 ≤ t → t < 1 / 3 →
      (q.1 : ℝ) = t / (1 + 2 * t) → q.2 = (F 0).1 x → (Φ q).2 = (F 1).1 x := by
    intro q t x h0 ht h₁ h₂
    refine (key q).2.trans ?_
    rw [CGP.isotopyTime_of_le (by rw [h₁, div_le_iff₀ (by linarith)]; linarith), h₂]
    exact congrArg (F 1).1 ((F 0).1.symm_apply_apply x)
  have top : ∀ (q : Icc (0 : ℝ) 1 × N.carrier) (t : ℝ) (y : N.carrier), 0 ≤ t → t < 1 / 3 →
      (q.1 : ℝ) = 1 - t / (1 + 2 * t) → q.2 = y → (Φ q).2 = y := by
    intro q t y h0 ht h₁ h₂
    refine (key q).2.trans ?_
    rw [CGP.isotopyTime_of_ge (by rw [h₁, le_sub_comm, div_le_iff₀ (by linarith)]; linarith), h₂]
    exact (F 0).1.apply_symm_apply y
  have hcyl : CGP.IsCylinderMap ((cylinder N).relabelIn (F 0).1 (F 0).2) (F 1).1
      ((cylinderDiffeomorph N).trans Φ) := by
    refine ⟨ho.diffeomorph_trans hΦo, min ε (1 / 3), lt_min hε (by norm_num), fun p hp => ?_,
      fun p hp => ?_⟩
    · obtain ⟨h₁, h₂⟩ := hin p (hp.trans_le (min_le_left _ _))
      have ht : p.1.1 0 < 1 / 3 := hp.trans_le (min_le_right _ _)
      have h0 : 0 ≤ p.1.1 0 := p.1.2
      exact ⟨(key (cylinderDiffeomorph N _)).1.trans h₁, bottom _ _ p.2 h0 ht h₁ h₂⟩
    · obtain ⟨h₁, h₂⟩ := hout p (hp.trans_le (min_le_left _ _))
      have ht : p.1.1 0 < 1 / 3 := hp.trans_le (min_le_right _ _)
      have h0 : 0 ≤ p.1.1 0 := p.1.2
      exact ⟨(key (cylinderDiffeomorph N _)).1.trans h₁, top _ _ p.2 h0 ht h₁ h₂⟩
  exact (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder _ _)).trans
    ((Hom.mk_eq_mk ⟨_, hcyl.isBordismEquiv
      (CGP.isCylinderMap_relabelIn_cylinder (F 1).1 (F 1).2)⟩).trans
      (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder _ _)).symm)

end BordismB.ClosedOrientedManifold.OrientedDiffeo

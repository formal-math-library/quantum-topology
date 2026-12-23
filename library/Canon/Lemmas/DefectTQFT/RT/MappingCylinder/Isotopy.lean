/-
Mapping cylinders of decorated surfaces are invariant under isotopy.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.CobordismOperations
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.Union.Figure
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Mapping cylinders and isotopies

A mapping cylinder of a diffeomorphism of decorated surfaces is a mapping cylinder of every
diffeomorphism isotopic to it by an isotopy which keeps each marked point and the ray of its
framing.  So mapping cylinders depend on mapping classes only.

## Main results

* `DefectTQFT.MappingCylinder.verticalFigure_trans_track`: the track keeps the vertical ribbons.
* `DefectTQFT.MappingCylinder.trans_isotopy`: composing with the end of an ambient isotopy.
* `DefectTQFT.MappingCylinder.of_isotopy`: isotopic diffeomorphisms have the same cylinders.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR Set
open CGP (isotopyTime)

noncomputable section

universe v u

namespace DefectTQFT.MappingCylinder

variable {C : Type u} [Category.{v} C] {S T : DecoratedSurface C}

/-- The vertical ribbons do not change when the cylinder is read through the track of a family of
diffeomorphisms which keep the marked points and the rays of their framings: velocities stay and
framings change by positive factors. -/
theorem verticalFigure_trans_track {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (ψ : X ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯ (Icc (0 : ℝ) 1 × T.surface.carrier))
    (H : ℝ → T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hfix : ∀ t, ∀ p ∈ T.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ T.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec)
    (χ : Icc (0 : ℝ) 1 × T.surface.carrier → X)
    (hχ : ∀ t x, χ (t, x) = ψ.symm (t, (H (isotopyTime t)).symm x)) :
    verticalFigure T (fun t x => χ (projIcc (0 : ℝ) 1 zero_le_one t, x)) =
      verticalFigure T (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) := by
  have hfix' : ∀ t, ∀ p ∈ T.marks, (H t).symm p.pt = p.pt := fun t p hp =>
    (congrArg (H t).symm (hfix t p hp).symm).trans ((H t).symm_apply_apply p.pt)
  have key : ∀ p ∈ T.marks, ∀ t : ℝ, ∃ d : ℝ, 0 < d ∧
      χ (projIcc (0 : ℝ) 1 zero_le_one t, p.pt) =
          ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, p.pt) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => χ (projIcc (0 : ℝ) 1 zero_le_one s, p.pt)) t 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, p.pt)) t 1 ∧
      mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => χ (projIcc (0 : ℝ) 1 zero_le_one t, x)) p.pt p.vec =
        d • mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) p.pt p.vec := by
    intro p hp t
    set s := isotopyTime (projIcc (0 : ℝ) 1 zero_le_one t)
    obtain ⟨c, hc, hcv⟩ := hray s p hp
    refine ⟨c⁻¹, inv_pos.2 hc, by rw [hχ, hfix' _ p hp], ?_, ?_⟩
    · rw [show (fun u => χ (projIcc (0 : ℝ) 1 zero_le_one u, p.pt)) =
        fun u => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one u, p.pt) from
          funext fun u => by rw [hχ, hfix' _ p hp]]
      rfl
    · have hsym : mfderiv (𝓡 2) (𝓡 2) (H s).symm p.pt p.vec = c⁻¹ • p.vec := by
        have h0 : ∀ (y : T.surface.carrier) (v : TangentSpace (𝓡 2) y), y = H s p.pt →
            (v : EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) (H s) p.pt p.vec →
            (mfderiv (𝓡 2) (𝓡 2) (H s).symm y v : EuclideanSpace ℝ (Fin 2)) = p.vec := by
          rintro y v rfl rfl
          exact CGP.mfderiv_symm_apply_mfderiv (H s) p.pt p.vec
        have h1 := h0 p.pt (c • p.vec) (hfix s p hp).symm hcv.symm
        rw [map_smul] at h1
        exact (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) h1)
      have hj : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ((H s).symm p.pt) :=
        (ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
          (by simp) _
      have e : (fun x => χ (projIcc (0 : ℝ) 1 zero_le_one t, x)) =
          (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ∘ (H s).symm :=
        funext fun x => hχ _ x
      rw [e, mfderiv_comp p.pt hj ((H s).symm.mdifferentiable (by simp) _), hfix' s p hp]
      exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) p.pt) hsym).trans
        (ContinuousLinearMap.map_smul _ _ _)
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨d, hd, e₁, e₂, e₃⟩ := key p hp t
    refine ⟨p, hp, t, ht, a, ha, b * d, mul_pos hb hd, c, figurePoint_ext e₁ ?_ ?_ _⟩
    · rw [e₂]
      rfl
    · rw [e₂, e₃]
      exact congrArg₂ (· + ·) (smul_smul b d _) rfl
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨d, hd, e₁, e₂, e₃⟩ := key p hp t
    refine ⟨p, hp, t, ht, a, ha, b / d, div_pos hb hd, c, figurePoint_ext e₁.symm ?_ ?_ _⟩
    · rw [e₂]
      rfl
    · rw [e₂, e₃]
      exact congrArg₂ (· + ·) ((congrArg (fun k : ℝ => k •
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))
          p.pt p.vec) (div_mul_cancel₀ b hd.ne')).symm.trans (smul_smul _ _ _).symm) rfl

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **Mapping cylinders and ambient isotopies.**  A mapping cylinder of `f` is one of `f`
followed by the end of an isotopy of the target from the identity which keeps the marked points
and the rays of their framings. -/
theorem trans_isotopy {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {M : DecoratedCobordism S T} (hM : M.IsMappingCylinder f)
    (H : ℝ → T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (hfix : ∀ t, ∀ p ∈ T.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ T.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec) :
    M.IsMappingCylinder (f.trans (H 1)) := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := hM
  obtain ⟨Φ, hΦ, hΦs, hΦo⟩ := CGP.exists_cylinderTrack T.surface H hH h0
  obtain ⟨ho, ε, hε, hin, hout⟩ := hψ
  have hu : ∀ q : EuclideanHalfSpace 1, q.1 0 / (1 + 2 * q.1 0) ≤ q.1 0 := fun q =>
    div_le_self q.2 (le_add_of_nonneg_right (mul_nonneg zero_le_two q.2))
  refine ⟨ψ.trans Φ, ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho hΦo,
    min ε (1 / 3), lt_min hε (by norm_num), fun p hp => ?_, fun p hp => ?_⟩, ?_, hw⟩
  · obtain ⟨h1, h2⟩ := hin p (hp.trans_le (min_le_left _ _))
    have h3 : ((ψ (M.toBordismB.inCollar p)).1 : ℝ) ≤ 1 / 3 :=
      h1.le.trans ((hu p.1).trans (hp.le.trans (min_le_right _ _)))
    rw [show (ψ.trans Φ) (M.toBordismB.inCollar p) = _ from hΦ _]
    refine ⟨h1, ?_⟩
    change H (isotopyTime (ψ (M.toBordismB.inCollar p)).1) (ψ (M.toBordismB.inCollar p)).2 =
      H 1 (f p.2)
    rw [h2, CGP.isotopyTime_of_le h3]
  · obtain ⟨h1, h2⟩ := hout p (hp.trans_le (min_le_left _ _))
    have h3 : 2 / 3 ≤ ((ψ (M.toBordismB.outCollar p)).1 : ℝ) := by
      linarith [hu p.1, hp.le.trans (min_le_right ε (1 / 3))]
    rw [show (ψ.trans Φ) (M.toBordismB.outCollar p) = _ from hΦ _]
    refine ⟨h1, ?_⟩
    change H (isotopyTime (ψ (M.toBordismB.outCollar p)).1) (ψ (M.toBordismB.outCollar p)).2 = p.2
    rw [h2, CGP.isotopyTime_of_ge h3, h0]
  · exact hfig.trans (verticalFigure_trans_track ψ H hfix hray (ψ.trans Φ).symm
      fun t x => (congrArg ψ.symm (hΦs (t, x)))).symm

/-- **Isotopic diffeomorphisms have the same mapping cylinders.**  The isotopy carries every
marked point of the source to one point of the target and its framing to one ray. -/
theorem of_isotopy {M : DecoratedCobordism S T}
    (F : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hM : M.IsMappingCylinder (F 0))
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.surface.carrier => F p.1 p.2)
    (h0 : MarkedPoint.map (F 0) '' S.marks = T.marks)
    (hfix : ∀ t, ∀ p ∈ S.marks, F t p.pt = F 0 p.pt)
    (hray : ∀ t, ∀ p ∈ S.marks, ∃ c : ℝ, 0 < c ∧
      (mfderiv (𝓡 2) (𝓡 2) (F t) p.pt p.vec : EuclideanSpace ℝ (Fin 2)) =
        c • mfderiv (𝓡 2) (𝓡 2) (F 0) p.pt p.vec) :
    M.IsMappingCylinder (F 1) := by
  have hback : ∀ q ∈ T.marks, ∃ p ∈ S.marks, MarkedPoint.map (F 0) p = q := fun q hq => by
    rw [← h0] at hq
    exact hq
  have key := trans_isotopy hM (fun t => (F 0).symm.trans (F t))
    (hF.comp (contMDiff_fst.prodMk ((F 0).symm.contMDiff.comp contMDiff_snd)))
    (fun x => (F 0).apply_symm_apply x) (fun t q hq => ?_) fun t q hq => ?_
  · have e : (F 0).trans ((F 0).symm.trans (F 1)) = F 1 :=
      Diffeomorph.ext fun x => congrArg (F 1) ((F 0).symm_apply_apply x)
    rwa [e] at key
  · obtain ⟨p, hp, rfl⟩ := hback q hq
    change F t ((F 0).symm (F 0 p.pt)) = F 0 p.pt
    rw [(F 0).symm_apply_apply]
    exact hfix t p hp
  · obtain ⟨p, hp, rfl⟩ := hback q hq
    obtain ⟨c, hc, hcv⟩ := hray t p hp
    refine ⟨c, hc, Eq.trans ?_ hcv⟩
    have hcomp : mfderiv (𝓡 2) (𝓡 2) ((F t) ∘ (F 0).symm) (F 0 p.pt) =
        (mfderiv (𝓡 2) (𝓡 2) (F t) ((F 0).symm (F 0 p.pt))).comp
          (mfderiv (𝓡 2) (𝓡 2) (F 0).symm (F 0 p.pt)) :=
      mfderiv_comp _ ((F t).mdifferentiable (by simp) _) ((F 0).symm.mdifferentiable (by simp) _)
    refine Eq.trans (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      L (mfderiv (𝓡 2) (𝓡 2) (F 0) p.pt p.vec)) hcomp) ?_
    have hx : ∀ y : S.surface.carrier, y = p.pt → ∀ w : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 2) (F t) y w : EuclideanSpace ℝ (Fin 2)) =
          mfderiv (𝓡 2) (𝓡 2) (F t) p.pt w := by
      rintro y rfl w
      rfl
    exact (hx _ ((F 0).symm_apply_apply p.pt) _).trans (congrArg _
      (CGP.mfderiv_symm_apply_mfderiv (F 0) p.pt p.vec))

end DefectTQFT.MappingCylinder

end

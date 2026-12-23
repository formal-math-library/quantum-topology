/-
Two mapping cylinders of one diffeomorphism of decorated surfaces are diffeomorphic.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.CylinderUnique

/-!
# Uniqueness of mapping cylinders of decorated surfaces

A mapping cylinder is identified with the cylinder over its outgoing surface, with the vertical
ribbons over the marked points there.  Composing two such identifications gives a diffeomorphism
of decorated cobordisms, with or without marked points.

## Main results

* `DefectTQFT.RTCylinder.map_verticalFigure`: the image of vertical ribbons under a map.
* `DefectTQFT.RTCylinder.isDiffeomorphic`: uniqueness.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe v u

namespace DefectTQFT.RTCylinder

variable {C : Type u}

/-- Two points of a figure with equal places, vectors and colours are equal. -/
theorem figurePoint_ext {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {x y : X}
    {v w v' w' : EuclideanSpace ℝ (Fin (2 + 1))} {c : C} (h : x = y) (hv : v = v') (hw : w = w') :
    (⟨x, v, w, c⟩ : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨y, v', w', c⟩ := by
  subst h hv hw
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the vertical ribbons along `j` under a map `g` are those along `g ∘ j`, where
both are differentiable on the ribbons. -/
theorem map_verticalFigure (S : DecoratedSurface C) {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : ℝ → S.surface.carrier → X) (g : X → Y)
    (hg : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (j t p.pt))
    (hj₁ : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t)
    (hj₂ : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt) :
    (verticalFigure S j).map g = verticalFigure S fun t x => g (j t x) := by
  have key : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a b c : ℝ,
      (⟨g (j t p.pt),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (j t p.pt)
          ((a * if p.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (j t p.pt)
          (b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt p.vec +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1),
        p.colour⟩ :
        Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨g (j t p.pt),
        (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => g (j s p.pt)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => g (j t x)) p.pt p.vec +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => g (j s p.pt)) t 1,
        p.colour⟩ := by
    intro p hp t ht a b c
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => g (j s p.pt)) t =
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (j t p.pt)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t) :=
      mfderiv_comp t (hg p hp t ht) (hj₁ p hp t ht)
    have h2 : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => g (j t x)) p.pt =
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (j t p.pt)).comp
          (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt) :=
      mfderiv_comp p.pt (hg p hp t ht) (hj₂ p hp t ht)
    refine figurePoint_ext rfl ?_ ?_
    · rw [h1, map_smul]
      rfl
    · rw [h1, h2, map_add, map_smul, map_smul]
      rfl
  refine Prod.ext ?_ (image_empty _)
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨p, hp, t, ht, a, ha, b, hb, c, (key p hp t ht a b c)⟩
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, key p hp t ht a b c⟩

/-- **Two mapping cylinders of one diffeomorphism are diffeomorphic**, marked points or not. -/
theorem isDiffeomorphic {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {M M' : DecoratedCobordism S T}
    (h : M.IsMappingCylinder f) (h' : M'.IsMappingCylinder f) : M.IsDiffeomorphic M' := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  obtain ⟨ψ', hψ', hfig', hw'⟩ := h'
  refine ⟨ψ.trans ψ'.symm, hψ.isBordismEquiv hψ', ?_, hw.trans hw'.symm⟩
  rw [hfig', hfig, map_verticalFigure]
  · refine congrArg (verticalFigure T) (funext fun t => funext fun x => ?_)
    change ψ'.symm (ψ (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))) = _
    rw [Diffeomorph.apply_symm_apply]
  · intro p _ t _
    exact (ψ.trans ψ'.symm).mdifferentiable (by simp) _
  · intro p _ t ht
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, p.pt)) t :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have h2 := ContMDiffAt.comp t (CGP.contMDiffAt_projIcc_prodMk ht p.pt) h1
    exact (ContMDiffAt.comp t ψ.symm.contMDiff.contMDiffAt h2).mdifferentiableAt (by simp)
  · intro p _ t ht
    have h1 : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun x : T.surface.carrier => (t, x)) p.pt :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have h2 := ContMDiffAt.comp p.pt (CGP.contMDiffAt_projIcc_prodMk ht p.pt) h1
    exact (ContMDiffAt.comp p.pt ψ.symm.contMDiff.contMDiffAt h2).mdifferentiableAt (by simp)

end DefectTQFT.RTCylinder

end

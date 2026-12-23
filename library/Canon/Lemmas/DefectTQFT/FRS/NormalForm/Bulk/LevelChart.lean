/-
Level coordinates over a frame.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LevelCoord
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Charts of the thickened world sheet at a frame

A frame and level coordinates parametrise the product of the image of the frame and the line.
Over the point of the frame the differential is that of the frame; vertical vectors go to vertical
ones, keeping their sign.

## Main definitions and results

* `DefectTQFT.FRS.levelChart Φ F`: the parametrisation.
* `DefectTQFT.FRS.IsLevelCoord.isLocalDiffeomorphAt_chart`: it is a local diffeomorphism.
* `DefectTQFT.FRS.IsLevelCoord.exists_chartInverse`: its inverse, with the vectors read through it.
-/

open CategoryTheory Set Function Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk} {h : X.carrier → ℝ}
  {K : Set X.carrier} {m : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}
  (F : BulkFrame X b)

/-- The chart of the thickened world sheet over a frame, by points of the frame and levels. -/
def levelChart (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ))
    (z : (ℝ × ℝ) × ℝ) : X.carrier × ℝ :=
  Φ (F z.1, z.2)

/-- Its differential, in the preferred chart at the image. -/
def levelDiff (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ))
    (z : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelChart F Φ) z

/-- It is smooth. -/
theorem contMDiffAt_levelChart {z : (ℝ × ℝ) × ℝ} (hz : z.1 ∈ F.dom) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (levelChart F Φ) z :=
  (Φ.contMDiff _).comp z (((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hz)).comp z
    contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt)

/-- It is injective. -/
theorem injOn_levelChart : InjOn (levelChart F Φ) (F.dom ×ˢ univ) := fun z hz z' hz' e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Φ.injective e)
  exact Prod.ext (F.injOn hz.1 hz'.1 e1) e2

variable {F} (hΦ : IsLevelCoord h K m Φ) {z : (ℝ × ℝ) × ℝ}
include hΦ

/-- The differential over the point. -/
theorem IsLevelCoord.levelDiff_fst (hz : z.1 ∈ F.dom) (w : (ℝ × ℝ) × ℝ) :
    (levelDiff F Φ z w).1 = F.diff z.1 w.1 := by
  have h1 := mfderiv_comp_apply z
    (g := (Prod.fst : X.carrier × ℝ → X.carrier)) (f := levelChart F Φ)
    mdifferentiableAt_fst ((contMDiffAt_levelChart F hz).mdifferentiableAt (by simp)) w
  rw [mfderiv_fst] at h1
  refine h1.symm.trans ?_
  rw [show (Prod.fst ∘ levelChart F Φ : (ℝ × ℝ) × ℝ → X.carrier) = F.toFun ∘ Prod.fst from
    funext fun z => hΦ.fst _]
  refine (mfderiv_comp_apply z
    ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hz)).mdifferentiableAt (by simp))
    (contDiff_fst.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) w).trans ?_
  rw [mfderiv_eq_fderiv, fderiv_fst]
  rfl

/-- A vertical vector goes to a vertical one of the same sign. -/
theorem IsLevelCoord.levelDiff_vertical (hz : z.1 ∈ F.dom) :
    ∃ P > (0 : ℝ), ∀ p : ℝ, levelDiff F Φ z (0, p) = (0, p * P) := by
  refine ⟨deriv (fun τ => (Φ (F z.1, τ)).2) z.2, hΦ.deriv_pos _ _, fun p => ?_⟩
  refine Prod.ext ((hΦ.levelDiff_fst hz _).trans (map_zero _)) ?_
  have hι : HasFDerivAt (fun τ : ℝ => ((z.1, τ) : (ℝ × ℝ) × ℝ))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) z.2 := hasFDerivAt_prodMk_right z.1 z.2
  have hc : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelChart F Φ)
      ((fun τ : ℝ => ((z.1, τ) : (ℝ × ℝ) × ℝ)) z.2) :=
    (contMDiffAt_levelChart F hz).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply z.2 hc hι.hasMFDerivAt.mdifferentiableAt p
  rw [hι.hasMFDerivAt.mfderiv] at h1
  have h2 := mfderiv_comp_apply z.2 (g := (Prod.snd : X.carrier × ℝ → ℝ))
    mdifferentiableAt_snd (hc.comp z.2 hι.hasMFDerivAt.mdifferentiableAt) p
  rw [mfderiv_snd] at h2
  refine (congrArg Prod.snd h1).symm.trans (h2.symm.trans ?_)
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ => (Φ (F z.1, τ)).2) z.2 p =
    p * deriv (fun τ => (Φ (F z.1, τ)).2) z.2
  rw [mfderiv_eq_fderiv]
  exact (fderiv_eq_smul_deriv (F := ℝ) (f := fun τ : ℝ => (Φ (F z.1, τ)).2) (x := z.2) (p : ℝ))

/-- The differential is injective. -/
theorem IsLevelCoord.injective_levelDiff (hz : z.1 ∈ F.dom) : Injective (levelDiff F Φ z) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨P, hP, hv⟩ := hΦ.levelDiff_vertical hz
  have h1 : w.1 = 0 := (F.bijective_diff hz).1
    (((hΦ.levelDiff_fst hz w).symm.trans (congrArg Prod.fst hw)).trans (map_zero _).symm)
  have h2 : w.2 * P = 0 := by
    have h := hv w.2
    rw [← h1, hw] at h
    exact (congrArg Prod.snd h).symm
  exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_right hP.ne')

/-- **It is a local diffeomorphism.** -/
theorem IsLevelCoord.isLocalDiffeomorphAt_chart (hz : z.1 ∈ F.dom) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (levelChart F Φ) z := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem ((F.isOpen_dom.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩) fun y hy =>
      contMDiffAt_levelChart F hy.1) ?_
  exact ⟨hΦ.injective_levelDiff hz,
    ((levelDiff F Φ z).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).1 (hΦ.injective_levelDiff hz)⟩

/-- **The inverse of the chart**: on an open set it reads points, and vectors with continuous or
smooth dependence, in coordinates. -/
theorem IsLevelCoord.exists_chartInverse (F : BulkFrame X b) :
    ∃ ζ : X.carrier × ℝ → (ℝ × ℝ) × ℝ, IsOpen (levelChart F Φ '' (F.dom ×ˢ univ)) ∧
      ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ ζ
        (levelChart F Φ '' (F.dom ×ˢ univ)) ∧
      (∀ z : (ℝ × ℝ) × ℝ, z.1 ∈ F.dom → ζ (levelChart F Φ z) = z) ∧
      ∀ z : (ℝ × ℝ) × ℝ, z.1 ∈ F.dom → ∀ w,
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ζ (levelChart F Φ z)
          (levelDiff F Φ z w) : (ℝ × ℝ) × ℝ) = w := by
  set O : Set ((ℝ × ℝ) × ℝ) := F.dom ×ˢ univ
  have hO : IsOpen O := F.isOpen_dom.prod isOpen_univ
  have hloc : ∀ y ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (levelChart F Φ) y := fun y hy => hΦ.isLocalDiffeomorphAt_chart hy.1
  have himg := Manifold.isOpen_image_of_isLocalDiffeomorphAt hO hloc
  have hl : ∀ y ∈ O, invFunOn (levelChart F Φ) O (levelChart F Φ y) = y := fun y hy =>
    (injOn_levelChart F).leftInvOn_invFunOn hy
  have hs : ∀ y ∈ O, ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
      (invFunOn (levelChart F Φ) O) (levelChart F Φ y) := fun y hy =>
    (Manifold.isLocalDiffeomorphAt_invFunOn hO (injOn_levelChart F) hy (hloc y hy)).contMDiffAt
  refine ⟨invFunOn (levelChart F Φ) O, himg, ?_, fun z hz => hl z ⟨hz, trivial⟩, fun z hz w => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hs y hy).contMDiffWithinAt
  have e : invFunOn (levelChart F Φ) O ∘ levelChart F Φ =ᶠ[𝓝 z] id :=
    eventually_of_mem (hO.mem_nhds ⟨hz, trivial⟩) hl
  refine (mfderiv_comp_apply z ((hs z ⟨hz, trivial⟩).mdifferentiableAt (by simp))
    ((contMDiffAt_levelChart F hz).mdifferentiableAt (by simp)) w).symm.trans ?_
  rw [e.mfderiv_eq, mfderiv_id]
  rfl

omit hΦ in
/-- A map of the thickened world sheet read in charts acts on vectors by the differential of
that reading. -/
theorem mfderiv_levelChart {b' : X.Bulk} {F' : BulkFrame X b'}
    {Φ' : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}
    {M : X.carrier × ℝ → X.carrier × ℝ} {H : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    {H' : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ}
    (hM : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M (levelChart F Φ z))
    (hH : HasFDerivAt H H' z) (hz : z.1 ∈ F.dom) (hz' : (H z).1 ∈ F'.dom)
    (e : M ∘ levelChart F Φ =ᶠ[𝓝 z] levelChart F' Φ' ∘ H) (w : (ℝ × ℝ) × ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M (levelChart F Φ z)
      (levelDiff F Φ z w) : EuclideanSpace ℝ (Fin 2) × ℝ) = levelDiff F' Φ' (H z) (H' w) := by
  refine (mfderiv_comp_apply z hM ((contMDiffAt_levelChart F hz).mdifferentiableAt (by simp))
    w).symm.trans ?_
  rw [e.mfderiv_eq]
  refine (mfderiv_comp_apply z ((contMDiffAt_levelChart F' hz').mdifferentiableAt (by simp))
    hH.hasMFDerivAt.mdifferentiableAt w).trans ?_
  rw [hH.hasMFDerivAt.mfderiv]
  rfl

end DefectTQFT.FRS

end

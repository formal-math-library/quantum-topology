/-
A connecting manifold with a ribbon graph of the construction, read through a lift.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DefectTQFT.FRS.Transport.Prescription
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Operator
import Canon.Lemmas.DefectTQFT.RT.Rays
import Canon.Lemmas.DefectTQFT.RT.Reframe

/-!
# Connecting manifolds are natural

If a cobordism is the connecting manifold of `X` with a graph of the construction, then, read
through the lift of an isomorphism `X ≅ Y`, it is that of `Y`.

## Main results

* `DefectTQFT.FRS.isFRSCobordism_readRays`: connecting manifolds with graphs are natural.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A} {f : WorldSheet.Iso X Y}
  {D : Double X} {D' : Double Y}

/-- A coloured point with two vectors, moved by a map of the products with the line. -/
def movePoint (Φ : X.carrier × ℝ → Y.carrier × ℝ)
    (z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :
    Σ y : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C :=
  ⟨Φ z.1, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ z.1 z.2.1,
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ z.1 z.2.2.1, z.2.2.2⟩

/-- Linear maps carry a pair of a multiple of `v` and a combination of `w` and `v`. -/
theorem map_combination {E E' : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] (L : E →L[ℝ] E') (a b c : ℝ) (v w : E) :
    L (a • v) = a • L v ∧ L (b • w + c • v) = b • L w + c • L v :=
  ⟨map_smul L a v, by rw [map_add, map_smul, map_smul]⟩

namespace Network

variable {N : Network X} {F : AmbientMap f}

omit [RightRigidCategory C] in
/-- A point and its two vectors are equal when they agree. -/
theorem figurePoint_ext {p p' : Y.carrier × ℝ} {v v' w w' : EuclideanSpace ℝ (Fin 2) × ℝ} {c : C}
    (hp : p = p') (hv : v = v') (hw : w = w') :
    ((⟨p, v, w, c⟩ : Σ y : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C)) = ⟨p', v', w', c⟩ := by
  subst hp hv hw
  rfl

/-- The ribbons of the pushed network are the images of the ribbons. -/
theorem strandFigure_push (hD : ∀ x, D'.height (f.toDiffeomorph x) = F.ratio x ^ 2 * D.height x) :
    (N.push F).strandFigure D'.height = movePoint F.toDiffeomorph '' N.strandFigure D.height := by
  have hmem : ∀ r s, ((N.push F).strand r s).2 ^ 2 < D'.height ((N.push F).strand r s).1 ↔
      (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 := fun r s => by
    show (F.toDiffeomorph (N.strand r s)).2 ^ 2 < D'.height (F.toDiffeomorph (N.strand r s)).1 ↔ _
    rw [F.apply_eq, hD, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos (F.ratio_pos _) 2)
  have hvel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, curveVelocity ((N.push F).strand r) s =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r s)
        (curveVelocity (N.strand r) s) := fun r s hs =>
    curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) hs
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, hin, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨r, s, hs, (hmem r s).1 hin, a, ha, b * (F.ratio (N.strand r s).1)⁻¹,
      mul_pos hb (inv_pos.2 (F.ratio_pos _)), c, rfl⟩, ?_⟩
    obtain ⟨h1, h2⟩ := map_combination (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      F.toDiffeomorph (N.strand r s)) a (b * (F.ratio (N.strand r s).1)⁻¹) c
      (curveVelocity (N.strand r) s) (N.framing r s)
    refine figurePoint_ext rfl (h1.trans (congrArg (a • ·) (hvel r s hs).symm)) ?_
    exact h2.trans (congrArg₂ (· + ·) (mul_smul b _ _) (congrArg (c • ·) (hvel r s hs).symm))
  · rintro ⟨_, ⟨r, s, hs, hin, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, s, hs, (hmem r s).2 hin, a, ha, b * F.ratio (N.strand r s).1,
      mul_pos hb (F.ratio_pos _), c, ?_⟩
    obtain ⟨h1, h2⟩ := map_combination (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      F.toDiffeomorph (N.strand r s)) a b c (curveVelocity (N.strand r) s) (N.framing r s)
    refine figurePoint_ext rfl (h1.trans (congrArg (a • ·) (hvel r s hs).symm)) ?_
    refine h2.trans (congrArg₂ (· + ·) ?_ (congrArg (c • ·) (hvel r s hs).symm))
    exact ((smul_smul _ _ _).trans
      (congrArg (· • _) (mul_inv_cancel_right₀ (F.ratio_pos _).ne' b))).symm

/-- The coupons of the pushed network are the images of the coupons. -/
theorem couponFigure_push :
    (N.push F).couponFigure =
      (fun w => (F.toDiffeomorph ∘ w.1, w.2)) '' N.couponFigure := by
  have hsame : ∀ c, (fun q : RibbonGraphB.unitSquare =>
      ((N.push F).plaque c (q : ℝ × ℝ), (0 : ℝ))) =
      F.toDiffeomorph ∘ fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ)) :=
    fun c => funext fun q => by
      show (f.toDiffeomorph (N.plaque c q), (0 : ℝ)) = F.toDiffeomorph (N.plaque c q, 0)
      rw [F.apply_eq, mul_zero]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨c, hw, hc⟩
    refine ⟨(F.toDiffeomorph.symm ∘ w.1, w.2), ⟨c, hw, ?_⟩, ?_⟩
    · obtain ⟨ρ, hρ, hρ'⟩ := hc
      refine ⟨ρ, fun q => ?_, hρ'⟩
      show F.toDiffeomorph.symm (w.1 q) = _
      rw [hρ q, hsame c]
      exact F.toDiffeomorph.symm_apply_apply _
    · exact Prod.ext (funext fun q => F.toDiffeomorph.apply_symm_apply _) rfl
  · rintro ⟨w, ⟨c, hw, hc⟩, rfl⟩
    obtain ⟨ρ, hρ, hρ'⟩ := hc
    refine ⟨c, hw, ρ, fun q => ?_, hρ'⟩
    show F.toDiffeomorph (w.1 q) = _
    rw [hρ q, hsame c]
    rfl

end Network

omit [RightRigidCategory C] in
/-- A lift preserves orientation. -/
theorem Double.IsLift.preserves
    {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg : D.IsLift D' f g) :
    D.surface.surface.orientation.Preserves D'.surface.surface.orientation g :=
  hg.1

variable {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
  (hg : D.IsLift D' f g)
  (hr : MappingCylinder.SameRays (MarkedPoint.map g '' D.surface.marks) D'.surface.marks)

/-- **Connecting manifolds with graphs of the construction are natural.** -/
theorem isFRSCobordism_readRays {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hM : IsFRSCobordism D M) :
    IsFRSCobordism D' (MappingCylinder.readRays hr
      (M.relabelOut (MappingCylinder.rayIso g hg.preserves (Double.comap_lagrangian hg)))) := by
  obtain ⟨hw, e, N, he, hN, hstrands, hcoupons⟩ := hM
  obtain ⟨r, Φ, hrpos, hΦ, hh, hΦo⟩ := Double.exists_ambient D D' f
  set F : AmbientMap f := ⟨r, Φ, hrpos, hΦ⟩
  have hed : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e x := fun x =>
    he.contMDiff.mdifferentiableAt (by simp)
  have hΦd : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p := fun p =>
    Φ.mdifferentiable (by simp) p
  have hchain : ∀ (x : M.toBordismB.carrier) (v : TangentSpace (𝓡∂ (2 + 1)) x),
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ ∘ e) x v :
        EuclideanSpace ℝ (Fin 2) × ℝ) = mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
          (e x) (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e x v) := fun x v =>
    mfderiv_comp_apply x (hΦd _) (hed _) v
  have hfig : (MappingCylinder.readRays hr (M.relabelOut (MappingCylinder.rayIso g hg.preserves
      (Double.comap_lagrangian hg)))).graph.figure = M.graph.figure :=
    MappingCylinder.figure_reframeOut (T := MappingCylinder.rayTarget D'.surface g) _ _ _ _
  refine ⟨hw, Φ ∘ e, N.push F, ⟨Φ.contMDiff.comp he.contMDiff, Φ.injective.comp he.injective,
    fun x => (hΦo _).comp (he.preserves x) (hΦd _) (hed x), ?_, fun s => ?_⟩,
    Network.isFRS_push hh hN, ?_, ?_⟩
  · refine ((range_comp Φ e).trans (congrArg (Φ '' ·) he.range_eq)).trans ?_
    ext q
    refine ⟨?_, fun hq => ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact (Double.ambient_mem_region_iff hrpos hΦ hh p).2 hp
    · refine (Double.ambient_mem_region_iff hrpos hΦ hh _).1 ?_
      rwa [Φ.apply_symm_apply]
  · show Φ (e (M.toBordismB.outEnd (g.symm s))) = D'.incl s
    rw [he.outEnd, ← Double.IsLift.incl_apply hrpos hΦ hh hg, g.apply_symm_apply]
  · rw [Network.strandFigure_push (F := F) hh, ← hstrands, image_image]
    refine Eq.trans (congrArg (fun T => _ '' Prod.fst T) hfig) (image_congr fun z _ => ?_)
    exact Network.figurePoint_ext rfl (hchain z.1 z.2.1) (hchain z.1 z.2.2.1)
  · rw [Network.couponFigure_push, ← hcoupons, image_image]
    exact Eq.trans (congrArg (fun T => _ '' Prod.snd T) hfig) rfl

end DefectTQFT.FRS

end

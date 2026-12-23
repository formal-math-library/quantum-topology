/-
Gluing cobordisms read through a diffeomorphism which respects caps and gluing maps.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Regluing
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.MarkRays
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.Quotient
import Canon.Lemmas.DefectTQFT.RT.MiddleRays

/-!
# Transport of gluing cobordisms

If a diffeomorphism carries the caps of one surface to those of another, commutes with the gluing
maps and carries rays, a gluing cobordism of the second surface read through it is one of the
first, and its map is the operator of the diffeomorphism followed by the map of the second.

## Main results

* `DefectTQFT.MappingCylinder.map_relabelIn_rayIso`: a cobordism read through a diffeomorphism.
* `DefectTQFT.FRS.IsFoldedCobordism.exists_transport`: the transport.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory DGGPR Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S S' T : DecoratedSurface C}

namespace MappingCylinder

/-- **The map of a cobordism read through a diffeomorphism which carries rays.** -/
theorem map_relabelIn_rayIso {g : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {k : Type v} [Field k] {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (hZ : IsGraphFunctor obj map μ ε) (hg : R.surface.orientation.Preserves S.surface.orientation g)
    (hL : R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = S.lagrangian)
    (hr : SameRays (MarkedPoint.map g '' R.marks) S.marks) {A : DecoratedCobordism R S}
    (hA : A.IsMappingCylinder g) (M : DecoratedCobordism S T) :
    map ((reframeIn M (R.finite_marks.image _) (rayTarget S g).injOn_pt hr.symm).relabelIn
      (S := rayTarget S g) (rayIso g hg hL)) = map A ≫ map M := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A M
  have hA' := isMappingCylinder_reframeOut (T := S) (R.finite_marks.image _)
    (rayTarget S g).injOn_pt hr.symm hA
  have hX' := isGluing_reframe_middle (S := S) (R.finite_marks.image _) (rayTarget S g).injOn_pt
    hr.symm hX
  rw [← hZ.map_comp A M X hX]
  exact (hZ.map_congr X _
    (DecoratedCobordism.IsMappingCylinder.gluing_left (g := rayIso g hg hL) hA' hX')).symm

end MappingCylinder

namespace FRS

variable {P : ArcPairs S} {P' : ArcPairs S'} {glue : S.surface.carrier → T.surface.carrier}
  {glue' : S'.surface.carrier → T.surface.carrier} {N' : DecoratedCobordism S' T}
  {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}

/-- A map of caps to caps respects the identification. -/
theorem identified_apply_iff (hn : P.num = P'.num)
    (hcap : ∀ i b, ∀ p ∈ hemisphere b, g (P.cap i b p) = P'.cap (Fin.cast hn i) b p)
    (x y : S.surface.carrier) : P'.Identified (g x) (g y) ↔ P.Identified x y := by
  have hc : ∀ i b, ∀ p ∈ hemisphere b, ∀ z,
      g z = P'.cap (Fin.cast hn i) b p ↔ z = P.cap i b p := fun i b p hp z => by
    rw [← hcap i b p hp]
    exact g.injective.eq_iff
  constructor
  · rintro ⟨i, p, hp, h⟩
    refine ⟨Fin.cast hn.symm i, p, hp, ?_⟩
    rw [← hc _ true p hp, ← hc _ true p hp, ← hc _ false _ (flipZ_mem hp),
      ← hc _ false _ (flipZ_mem hp)]
    exact h
  · rintro ⟨i, p, hp, h⟩
    refine ⟨Fin.cast hn i, p, hp, ?_⟩
    rw [hc _ true p hp, hc _ true p hp, hc _ false _ (flipZ_mem hp), hc _ false _ (flipZ_mem hp)]
    exact h

/-- **Transport of a gluing cobordism.** -/
theorem IsFoldedCobordism.exists_transport (hN' : IsFoldedCobordism P' glue' N')
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = S'.lagrangian)
    (hr : MappingCylinder.SameRays (MarkedPoint.map g '' S.marks) S'.marks)
    (hn : P.num = P'.num)
    (hcap : ∀ i b, ∀ p ∈ hemisphere b, g (P.cap i b p) = P'.cap (Fin.cast hn i) b p)
    (hcoupon : ∀ i, Arrow.mk (P'.coupon (Fin.cast hn i)) = Arrow.mk (P.coupon i))
    (hglue : EqOn (glue' ∘ g) glue P.openCapsᶜ) :
    IsFoldedCobordism P glue ((MappingCylinder.reframeIn N' (S.finite_marks.image _)
      (MappingCylinder.rayTarget S' g).injOn_pt hr.symm).relabelIn
      (S := MappingCylinder.rayTarget S' g) (MappingCylinder.rayIso g hg hL)) := by
  obtain ⟨hw, q', δ, h⟩ := hN'.exists_param
  let Φ : Icc (0 : ℝ) 1 × S.surface.carrier → Icc (0 : ℝ) 1 × S'.surface.carrier :=
    Prod.map id g
  set N := (MappingCylinder.reframeIn N' (S.finite_marks.image _)
    (MappingCylinder.rayTarget S' g).injOn_pt hr.symm).relabelIn
      (S := MappingCylinder.rayTarget S' g) (MappingCylinder.rayIso g hg hL)
  have hfigN : N.graph.figure = N'.graph.figure :=
    MappingCylinder.figure_reframeIn N' _ _ _
  have hO := apply_mem_openCaps_iff hn hcap
  have hseam : ∀ a, Φ a ∈ P'.seam ↔ a ∈ P.seam := fun a => and_congr_right fun _ => by
    show g a.2 ∈ P'.rims ↔ a.2 ∈ P.rims
    simp only [ArcPairs.rims, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨i, b, p, hp, e⟩
      exact ⟨Fin.cast hn.symm i, b, p, hp, g.injective ((hcap _ b p hp.1).trans e)⟩
    · rintro ⟨i, b, p, hp, e⟩
      exact ⟨Fin.cast hn i, b, p, hp, (hcap i b p hp.1).symm.trans (congrArg g e)⟩
  have hrib : ∀ a, Φ a ∈ P'.ribbonRange ↔ a ∈ P.ribbonRange := fun a => by
    show (_ → g a.2 ∉ P'.centres) ↔ (_ → a.2 ∉ P.centres)
    refine imp_congr_right fun _ => not_congr ⟨?_, ?_⟩
    · rintro ⟨⟨i, b⟩, e⟩
      exact ⟨(Fin.cast hn.symm i, b), g.injective ((hcap _ b _ (pole_mem b)).trans e)⟩
    · rintro ⟨⟨i, b⟩, e⟩
      exact ⟨(Fin.cast hn i, b), (hcap i b _ (pole_mem b)).symm.trans (congrArg g e)⟩
  have hΦ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ Φ :=
    contMDiff_id.prodMap g.contMDiff
  refine ⟨hw, q' ∘ Φ, h.continuous.comp (continuous_id.prodMap g.continuous),
    h.surjective.comp (Function.surjective_id.prodMap g.surjective), fun a b => ?_,
    fun s => h.inEnd (g s), fun s hs => ?_, fun t => ?_, fun a ha => ?_, ?_, δ, h.width, ?_⟩
  · exact (h.eq_iff (Φ a) (Φ b)).trans
      (or_congr (Function.injective_id.prodMap g.injective).eq_iff
        (and_congr_right fun _ => and_congr_right fun _ => identified_apply_iff hn hcap _ _))
  · refine (h.outEnd (g s) fun hs' => hs ((hO s).1 hs')).trans ?_
    exact congrArg N'.toBordismB.outEnd (hglue hs)
  · obtain ⟨s', hs', rfl⟩ := h.surj_glue t
    refine ⟨g.symm s', fun hs => hs' ?_, ?_⟩
    · simpa using (hO (g.symm s')).2 hs
    · refine (hglue fun hs => hs' (by simpa using (hO (g.symm s')).2 hs)).symm.trans ?_
      simp
  · obtain ⟨h1, h2⟩ := h.smooth (Φ a) fun h' => ha ((hseam a).1 h')
    refine ⟨h1.comp a hΦ.contMDiffAt, ?_⟩
    exact Manifold.Orientation.PreservesAt.comp h2
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ a.1)
        (hg a.2) mdifferentiableAt_id (g.mdifferentiable (by simp) a.2))
      (h1.mdifferentiableAt (by simp)) (hΦ.mdifferentiableAt (by simp))
  · rw [hfigN, h.figure_fst]
    have hj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y, MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
        (fun x => q' (projIcc (0 : ℝ) 1 zero_le_one t, x)) y := fun t ht y =>
      (h.mdifferentiableAt_lift ht y).comp y
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have e := (MappingCylinder.verticalFigure_withMarks (T := S') (S.finite_marks.image _)
      (MappingCylinder.rayTarget S' g).injOn_pt hr.symm _).symm.trans
        (MappingCylinder.verticalFigure_rayTarget g _ hj)
    refine Set.ext fun z => and_congr (by rw [e]; rfl) ⟨fun hz a ha => ?_, fun hz a ha => ?_⟩
    · exact (hrib a).1 (hz _ ha)
    · have ha' : z.1 = (q' ∘ Φ) (a.1, g.symm a.2) := ha.trans (by simp [Φ])
      simpa [Φ] using (hrib _).2 (hz _ ha')
  · rw [hfigN, h.figure_snd]
    have hsq : ∀ i, P'.couponSquare q' δ (Fin.cast hn i) = P.couponSquare (q' ∘ Φ) δ i := by
      intro i
      funext a
      have hx := sq_width_mul_le h.width a
      simp only [ArcPairs.couponSquare, Function.comp_apply, Φ, Prod.map_apply, id_eq]
      split_ifs
      · rw [hcap i false _ (by simpa using meridian_mem hx false)]
      · rw [hcap i true _ (by simpa using meridian_mem hx true)]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨Fin.cast hn.symm i, h1.trans ?_, ?_⟩
      · exact hcoupon (Fin.cast hn.symm i)
      · exact (hsq (Fin.cast hn.symm i)) ▸ h2
    · rintro ⟨i, h1, h2⟩
      exact ⟨Fin.cast hn i, h1.trans (hcoupon i).symm, (hsq i).symm ▸ h2⟩

end FRS

end DefectTQFT

end

/-
Mapping cylinders of topologically isotopic diffeomorphisms of decorated surfaces.
-/
import Canon.DGGPR.Proofs.LawsHold.CylinderUnique
import Canon.Lemmas.BordismPresentation.ModularFunctor.Proofs.CylinderSmoothing

/-!
# Mapping cylinders of topologically isotopic diffeomorphisms

Two diffeomorphisms of decorated surfaces which are joined by a continuous family of
homeomorphisms, all agreeing near the marked points, have diffeomorphic mapping cylinders.  The
smooth isotopy that is missing is replaced by a smoothing of the track, so nothing about the
mapping class group of the surface is used.

## Main results

* `BordismPresentation.ModularFunctor.verticalFigure_congr`
* `BordismPresentation.ModularFunctor.isDiffeomorphic_of_isotopy`
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons depend on the parametrisation only near the segments over the marked
points. -/
theorem verticalFigure_congr (S : DecoratedSurface C) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {j j' : ℝ → S.surface.carrier → X}
    (h : ∀ p ∈ S.marks, ∀ᶠ x in 𝓝 p.pt, ∀ t, j t x = j' t x) :
    verticalFigure S j = verticalFigure S j' := by
  have key : ∀ p ∈ S.marks, (fun s => j s p.pt) = (fun s => j' s p.pt) ∧
      ∀ t, mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' t) p.pt :=
    fun p hp => ⟨funext fun s => (h p hp).self_of_nhds s,
      fun t => Filter.EventuallyEq.mfderiv_eq ((h p hp).mono fun x hx => hx t)⟩
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  all_goals
    rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨h1, h2⟩ := key p hp
    refine ⟨p, hp, t, ht, a, ha, b, hb, c, ?_⟩
    simp only [h2]
    let v : EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j' t) p.pt p.vec
    let w : (ℝ → X) → EuclideanSpace ℝ (Fin (2 + 1)) := fun f =>
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) f t 1
    let F : (ℝ → X) → Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
      fun f => ⟨f t, (a * if p.positive then 1 else -1) • w f, b • v + c • w f, p.colour⟩
    first
    | exact congrArg F h1
    | exact congrArg F h1.symm

/-- **Topologically isotopic diffeomorphisms have diffeomorphic mapping cylinders.**  The isotopy
`H` goes from `d` to `d'` and agrees with `d` on an open set about the marked points. -/
theorem isDiffeomorphic_of_isotopy {S T : DecoratedSurface C}
    {d d' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {M M' : DecoratedCobordism S T}
    (hM : M.IsMappingCylinder d) (hM' : M'.IsMappingCylinder d')
    (H : C(unitInterval × S.surface.carrier, T.surface.carrier))
    (hbij : ∀ t, Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = d x)
    (h1 : ∀ x, H (1, x) = d' x) {U : Set T.surface.carrier} (hU : IsOpen U)
    (hmarks : MarkedPoint.pt '' T.marks ⊆ U) (hfix : ∀ t x, d x ∈ U → H (t, x) = d x) :
    M.IsDiffeomorphic M' := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := hM
  -- the family of homeomorphisms of the target, from `d' ∘ d⁻¹` down to the identity
  let τ : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one (2 - 3 * t)
  let G : ℝ → T.surface.carrier ≃ₜ T.surface.carrier := fun t =>
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun y => H (τ t, d.symm y))
        ((hbij (τ t)).comp d.symm.bijective))
      (H.continuous.comp (continuous_const.prodMk d.symm.continuous))
  have hG : ∀ t y, G t y = H (τ t, d.symm y) := fun _ _ => rfl
  obtain ⟨K, hK, hmK, hKU⟩ := exists_compact_between
    (T.finite_marks.image MarkedPoint.pt).isCompact hU hmarks
  obtain ⟨Φ, hΦlow, hΦhigh, hΦK, hΦo⟩ := exists_cylinderDiffeomorph_of_family T.surface
    (d.symm.trans d') G
    ((H.continuous.comp ((((continuous_projIcc.comp (continuous_const.sub
      (continuous_const.mul continuous_fst)))).prodMk (d.symm.continuous.comp continuous_snd))) :
      Continuous fun p : ℝ × T.surface.carrier => H (τ p.1, d.symm p.2)))
    (fun t ht y => by
      rw [hG, show τ t = 1 from projIcc_of_right_le _ (by linarith), h1]
      rfl)
    (fun t ht y => by
      rw [hG, show τ t = 0 from projIcc_of_le_left _ (by linarith), h0, d.apply_symm_apply])
    hU hK.isClosed hKU fun t y hy => by
      rw [hG, hfix _ _ (by rwa [d.apply_symm_apply]), d.apply_symm_apply]
  obtain ⟨ho, ε, hε, hin, hout⟩ := hψ
  refine DecoratedCobordism.IsMappingCylinder.isDiffeomorphic (f := d')
    ⟨ψ.trans Φ, ⟨?_, min ε (1 / 6), by positivity, fun p hp => ?_, fun p hp => ?_⟩, ?_, hw⟩ hM'
  · exact ho.diffeomorph_trans hΦo
  · obtain ⟨e1, e2⟩ := hin p (hp.trans_le (min_le_left _ _))
    have h0' : 0 ≤ p.1.1 0 := p.1.2
    have hu : p.1.1 0 / (1 + 2 * p.1.1 0) ≤ 1 / 6 :=
      (div_le_self h0' (by linarith)).trans (hp.trans_le (min_le_right _ _)).le
    show ((Φ (ψ _)).1 : ℝ) = _ ∧ (Φ (ψ _)).2 = _
    rw [hΦlow _ (e1 ▸ hu)]
    exact ⟨e1, by rw [e2]; exact congrArg d' (d.symm_apply_apply p.2)⟩
  · obtain ⟨e1, e2⟩ := hout p (hp.trans_le (min_le_left _ _))
    have h0' : 0 ≤ p.1.1 0 := p.1.2
    have hu : p.1.1 0 / (1 + 2 * p.1.1 0) ≤ 1 / 6 :=
      (div_le_self h0' (by linarith)).trans (hp.trans_le (min_le_right _ _)).le
    show ((Φ (ψ _)).1 : ℝ) = _ ∧ (Φ (ψ _)).2 = _
    rw [hΦhigh _ (by rw [e1]; linarith)]
    exact ⟨e1, e2⟩
  · rw [hfig]
    refine verticalFigure_congr T fun p hp => ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 (hmK (mem_image_of_mem _ hp))] with x hx t
    show ψ.symm _ = ψ.symm (Φ.symm _)
    exact congrArg ψ.symm (Φ.eq_symm_apply.2 (hΦK (_, x) hx))

end BordismPresentation.ModularFunctor

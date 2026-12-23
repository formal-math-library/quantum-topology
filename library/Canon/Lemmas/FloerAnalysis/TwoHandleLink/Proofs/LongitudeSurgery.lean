/-
The diagram with a longitude for its meridian presents the surgery along the knot.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.BandSurgery
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.SurfaceTubeFibre
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.SurgeryDiffeomorph
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.UpperCut

/-!
# Two-handle triples are surgeries

In the triple of a two-handle the third circles are the upper ones, but for one, a longitude that
crosses its upper circle once.  The manifold of the diagram with the third circles for the upper
ones is the surgery of the given manifold along the longitude, with the framing of the surface: the
solid torus of the surgery, attached to the upper body along an annulus around the longitude, makes
it into the handlebody of the third circles.

## Main results

* `FloerAnalysis.TwoHandleLink.exists_isOrientedDehnSurgery`: **the surgery.**
-/

open scoped Manifold ContDiff Topology Real unitInterval
open Set Metric Function HeegaardFloer Manifold3 FloerLinks.Greene BorderedFloer.Gluing

noncomputable section

namespace FloerAnalysis.TwoHandleLink

/-- Off the open annulus the pushed surface is that of the upper body, and in it lies on the
torus. -/
theorem IsSurfaceSurgery.image_surface {Y M : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace M] {K : Knot.Link (𝓡 3) Y 1}
    {H₁ H₂ : Set Y} {U : Knot.Tube K} {e : K.complement → M} {g₁ g₂ : Y → M} {v : ℂ × ℝ → M}
    (h : IsSurfaceSurgery H₁ H₂ U e g₁ g₂ v) (hU : IsSurfaceTube H₁ H₂ U) :
    g₂ '' {y ∈ H₁ ∩ H₂ | ∀ t x, |x| < 1 → y ≠ tubeAnnulus U t x} ∪
      v '' (sphere 0 1 ×ˢ Icc 0 π) = g₁ '' (H₁ ∩ H₂) := by
  refine subset_antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨y, ⟨hy, hoff⟩, rfl⟩
    exact ⟨y, hy, h.eq_of_mem y hy hoff⟩
  · rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    set u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩ with hu
    obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
    have hm : ∀ t x : ℝ, tubeAnnulus U t x ∈ H₁ ∩ H₂ := fun t x =>
      ⟨(hU _ _).1.2 (by simp), (hU _ _).2.2 (by simp)⟩
    refine ⟨tubeAnnulus U t (Real.cos s), hm _ _, ?_⟩
    rw [h.lower_glue _ _ (Real.abs_cos_le_one s), Real.arccos_cos hs.1 hs.2, ht]
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hoff : ∀ t x, |x| < 1 → y ≠ tubeAnnulus U t x
    · exact .inl ⟨y, ⟨hy, hoff⟩, (h.eq_of_mem y hy hoff).symm⟩
    · push Not at hoff
      obtain ⟨t, x, hx, rfl⟩ := hoff
      refine .inr ⟨(Circle.exp t, Real.arccos x), ⟨?_, Real.arccos_nonneg x, Real.arccos_le_pi x⟩,
        (h.lower_glue t x hx.le).symm⟩
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {K : Knot.Link (𝓡 3) Y 1}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {i j : Fin (D.genus + 1 - 1)}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {D' : AnalyticDiagram o'}
  {f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}

/-- **The longitude for the meridian is the surgery.**  If `c` is the third family of the triple of
a two-handle whose longitude `c j` is the knot `K`, the manifold of a diagram with the upper circles
`c` is the surgery along `K` with the framing of the surface. -/
theorem exists_isOrientedDehnSurgery (hf : HasSameLowerHalf D D' f)
    (hc : range (fun i => range (f ∘ c i)) = range (range ∘ D'.upper))
    (h : IsTwoHandleTriple D.lower D.upper c D.basepoint 1)
    (hij : (range (D.upper i) ∩ range (c j)).ncard = 1)
    (hK : ∀ t, K 0 t = D.inclusion (c j (Circle.exp t))) :
    ∃ U : Knot.Tube K, IsSurfaceTube D.lowerBody D.upperBody U ∧
      IsOrientedDehnSurgery o U (fun _ => 0) (fun _ => 1) o' := by
  have hC := D.isDiagram.complexStructure
  have hs := Grid.isSmoothHeegaardSplitting_of_isEmbedding hC.isHeegaardSplitting hC.contMDiff
    hC.isEmbedding hC.injective_mfderiv hC.range_eq
  obtain ⟨⟨-, -, hup, hcf, -, -, htr, -⟩, -⟩ := id h
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hij
  obtain ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩ : p ∈ range (D.upper i) ∩ range (c j) := hp ▸ mem_singleton p
  set V : Set Y := (⋃ k : {k // k ≠ j}, range (D.inclusion ∘ c k))ᶜ
  have hcc : ∀ k, Continuous (D.inclusion ∘ c k) := fun k =>
    hC.contMDiff.continuous.comp (hcf.1 k).contMDiff.continuous
  have hV : IsOpen V := (isClosed_iUnion_of_finite fun k : {k // k ≠ j} =>
    (isCompact_range (hcc k)).isClosed).isOpen_compl
  have hcV : ∀ u, D.inclusion (c j u) ∈ V := fun u hu => by
    obtain ⟨⟨k, hk⟩, w, hw⟩ := mem_iUnion.1 hu
    exact disjoint_left.1 (hcf.2.1 hk) ⟨w, rfl⟩ ⟨u, (hC.isEmbedding.injective hw).symm⟩
  obtain ⟨U, hU, hUo, hUV, t₀, hfib⟩ := exists_surfaceTube_fibre (hup.1 i) (hcf.1 j) hK ht.symm hp
    (htr i j s t ht.symm) hV hcV
  refine ⟨U, hU, ?_⟩
  -- the surgery
  obtain ⟨M, _, _, _, _, _, oM, hM⟩ := Surgery.exists_isOrientedDehnSurgery_int hUo 0
  obtain ⟨e, g₁, g₂, v, he, hP⟩ := exists_isSurfaceSurgery hs hU hM
  -- the band
  obtain ⟨G₀, δ₀, h₀⟩ := exists_isBallCut_upperBody h hij
  set a : ℝ → ℝ → Y := fun t x => tubeAnnulus U (t₀ + t) x with ha
  have hac : Continuous fun p : ℝ × ℝ => a p.1 p.2 := (U.continuous 0).comp (by fun_prop)
  have hper : ∀ t x, a (t + 2 * π) x = a t x := fun t x =>
    U.apply_eq_iff.2 ⟨rfl, rfl, 1, by push_cast; ring⟩
  have hinj : ∀ {s t x y}, a s x = a t y → x = y ∧ ∃ m : ℤ, s - t = m * (2 * π) :=
    fun {s t x y} he => by
      obtain ⟨-, h1, m, hm⟩ := U.apply_eq_iff.1 he
      exact ⟨Complex.ofReal_injective h1, m, by linarith⟩
  have haF : ∀ t x, a t x ∈ range D.inclusion := fun t x => hC.range_eq ▸
    ⟨(hU _ _).1.2 (by simp), (hU _ _).2.2 (by simp)⟩
  obtain ⟨Γ, q, hΓ⟩ := exists_isBandCylinder h₀ hac hper hinj haF (fun t x hx => by
    refine mem_nhdsWithin.2 ⟨U 0 '' (univ ×ˢ ball 0 1), U.isOpenMap 0 _
      (isOpen_univ.prod isOpen_ball), ⟨(t₀ + t, x), ⟨mem_univ _, by simpa using hx⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, hF⟩
    rw [hC.range_eq] at hF
    have him : w.im = 0 := le_antisymm ((hU _ _).1.1 hF.1) ((hU _ _).2.1 hF.2)
    refine ⟨(s - t₀, w.re), ⟨mem_univ _, abs_le.1 ?_⟩, ?_⟩
    · exact (Complex.abs_re_le_norm w).trans (mem_ball_zero_iff.1 hw).le
    · show U 0 (t₀ + (s - t₀), ((w.re : ℝ) : ℂ)) = U 0 (s, w)
      congr 1
      exact Prod.ext (by ring) (Complex.ext (by simp) (by simp [him])))
    (fun k t x _ hk => hUV _ (mem_iUnion.2 ⟨k, hk⟩)) fun t x hx => hfib t x hx
  have hexp : ∀ t, (Circle.exp (t₀ + t) : ℂ) = Circle.exp t₀ * Circle.exp t := fun t => by
    rw [Circle.exp_add, Circle.coe_mul]
  have hne : (Circle.exp t₀ : ℂ) ≠ 0 := Circle.coe_ne_zero _
  obtain ⟨G, δ, hG⟩ := hΓ.exists_isBallCut h₀.subset hper hP.continuousOn_upper hP.injOn_upper
    (v := fun p => v (Circle.exp t₀ * p.1, p.2)) (hP.continuous_torus.comp (by fun_prop))
    (hP.torus_eq_iff.trans (and_congr_left' (mul_right_inj' hne)))
    (fun t x hx => by rw [ha, hP.upper_glue _ _ hx, hexp]) fun y hy z s hz hyz => by
      obtain ⟨t, x, hx, hy, hz⟩ := hP.upper_meet y hy _ s (by simpa using hz) hyz
      refine ⟨t - t₀, x, hx, by rw [hy]; simp [ha], ?_⟩
      refine mul_left_cancel₀ hne (hz.trans ?_)
      rw [← hexp]
      simp
  -- the cut ball, read on the pushed surface
  have hrot : ∀ (S : Set ℂ) (A : Set ℝ), (∀ z, (Circle.exp t₀ : ℂ) * z ∈ S ↔ z ∈ S) →
      (fun p : ℂ × ℝ => v (Circle.exp t₀ * p.1, p.2)) '' (S ×ˢ A) = v '' (S ×ˢ A) :=
    fun S A hS => by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨((Circle.exp t₀ : ℂ) * p.1, p.2), ⟨(hS _).2 hp.1, hp.2⟩, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨((Circle.exp t₀ : ℂ)⁻¹ * p.1, p.2), ⟨(hS _).1 ?_, hp.2⟩, ?_⟩
        · simpa [mul_inv_cancel_left₀ hne] using hp.1
        · simp
  have hann : {y ∈ range D.inclusion | ∀ t x, |x| < 1 → y ≠ a t x} =
      {y ∈ D.lowerBody ∩ D.upperBody | ∀ t x, |x| < 1 → y ≠ tubeAnnulus U t x} := by
    ext y
    rw [mem_sep_iff, mem_sep_iff, hC.range_eq]
    refine and_congr_right' ⟨fun H t x hx => ?_, fun H t x hx => H _ x hx⟩
    simpa [ha] using H (t - t₀) x hx
  rw [hrot _ _ fun z => by simp, hrot _ _ fun z => by simp, hann, hP.image_surface hU] at hG
  let τ : Fin (D.genus + 1 - 1) ≃ {k // k ≠ j} ⊕ Unit :=
    (Equiv.optionSubtypeNe j).symm.trans (Equiv.optionEquivSumPUnit _)
  refine hP.isOrientedDehnSurgery hM hU he (G := G) (δ := fun p => δ (τ p.1, p.2)) ?_ hf hc
  convert hG.reindex τ using 1
  · rfl
  · rw [range_comp, hC.range_eq]
  · funext k
    by_cases hk : k = j
    · have hτ : τ k = .inr () := by simp [τ, hk]
      rw [comp_apply, hτ, Sum.elim_inr, hrot _ _ fun z => by simp, hk]
      have key : ∀ t, g₁ (D.inclusion (c j (Circle.exp t))) = v (Circle.exp t, π / 2) := fun t => by
        rw [← hK, ← U.core, ← Real.arccos_zero, ← hP.lower_glue t 0 (by simp), tubeAnnulus,
          Complex.ofReal_zero]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
        exact ⟨(Circle.exp t, π / 2), ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), rfl⟩,
          (key t).symm⟩
      · rintro _ ⟨⟨z, s⟩, ⟨hz, rfl⟩, rfl⟩
        obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = (⟨z, hz⟩ : Circle) := ⟨_, Circle.exp_arg _⟩
        refine ⟨Circle.exp t, (key t).trans ?_⟩
        rw [ht]
    · have hτ : τ k = .inl ⟨k, hk⟩ := by
        simp [τ, Equiv.optionSubtypeNe_symm_of_ne hk]
      rw [comp_apply, hτ, Sum.elim_inl, Sum.elim_inl, ← range_comp]
      refine congrArg range (funext fun u => hP.eq_of_mem _ (hC.range_eq ▸ mem_range_self _) ?_)
      rintro t x - he
      exact hUV _ (mem_iUnion.2 ⟨⟨k, hk⟩, u, he⟩)

end FloerAnalysis.TwoHandleLink

end

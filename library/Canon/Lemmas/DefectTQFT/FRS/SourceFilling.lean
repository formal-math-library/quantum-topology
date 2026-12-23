/-
The connecting manifold of a world sheet as the quotient of its definition.
-/
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.DefectTQFT.FRS.Filling.Fold
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The connecting manifold as a quotient

Fjelstad, Fuchs, Runkel and Schweigert define the connecting manifold of a world sheet `X` as the
quotient of the product of its double and `[-1, 1]` in which `(s, t)` and `(σ s, -t)` are one point,
where `σ` exchanges the sheets of the double.  In this library it is the region `t² ≤ h x` of
`X × ℝ`.

## Main result

* `DefectTQFT.FRS.Double.IsConnectingManifold.exists_isQuotientMap_prod`: the two agree.
-/

open CategoryTheory MonoidalCategory DGGPR Filter Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {A : C}
  [MonObj A] {X : WorldSheet k A}

/-- The fold of a double onto its region, along a collar of the boundary of the sheet. -/
theorem Double.exists_fold (D : Double X) (c : BoundaryCollar X.carrier) :
    ∃ Q : D.surface.surface.carrier × ℝ → X.carrier × ℝ,
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q ∧
      Q '' {z | z.2 ∈ Icc (-1 : ℝ) 1} = {p | p.2 ^ 2 ≤ D.height p.1} ∧
      (∀ z w, z.2 ^ 2 ≤ 1 → w.2 ^ 2 ≤ 1 → (Q z = Q w ↔
        w = z ∨ D.incl w.1 = ((D.incl z.1).1, -(D.incl z.1).2) ∧ w.2 = -z.2)) ∧
      (∀ s t, t ^ 2 < 1 → (D.incl s).2 ≠ 0 ∨ t ≠ 0 →
        (D.surface.surface.orientation.prod realLine).PreservesAt
          (X.orientation.prod realLine) Q (s, t)) ∧
      (∀ s, Q (s, 1) = D.incl s) ∧ (∀ s, Q (s, 0) = (c.slide 1 (D.incl s).1, 0)) ∧
      ∀ s t, t ^ 2 < 1 → (Q (s, t)).2 ^ 2 < D.height (Q (s, t)).1 := by
  have hd := c.isCollar.1
  have hh := D.isBoundaryDefining
  obtain ⟨r, Φ, hr, hr0, hΦ, hhr, hΦo⟩ := HalfSpace.exists_regionDiffeomorph X.orientation
    X.orientation realLine (Diffeomorph.refl (𝓡∂ 2) X.carrier ∞)
    (fun x => (Orientation.preservesAt_id X.orientation x)) hd.contMDiff hd.nonneg hd.eq_zero_iff
    hd.mfderiv_ne_zero hh.contMDiff hh.nonneg hh.eq_zero_iff hh.mfderiv_ne_zero
  replace hΦ : ∀ p, Φ p = (p.1, r p.1 * p.2) := hΦ
  replace hhr : ∀ x, D.height x = r x ^ 2 * c.depth x := hhr
  have hiff : ∀ (R : ℝ → ℝ → Prop) (_ : ∀ a b m, 0 < m → (R (m * a) (m * b) ↔ R a b)) p,
      R ((Φ p).2 ^ 2) (D.height (Φ p).1) ↔ R (p.2 ^ 2) (c.depth p.1) := fun R hR p => by
    rw [hΦ, hhr, mul_pow, hR _ _ _ (pow_pos (hr0 p.1) 2)]
  let ι : D.surface.surface.carrier → X.carrier × ℝ := fun s => Φ.symm (D.incl s)
  have hι : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι := Φ.symm.contMDiff.comp D.contMDiff_incl
  have hΦι : ∀ s, Φ (ι s) = D.incl s := fun s => Φ.apply_symm_apply _
  have h1 : ∀ s, (D.incl s).1 = (ι s).1 := fun s => by rw [← hΦι, hΦ]
  have h2 : ∀ s, (D.incl s).2 = r (ι s).1 * (ι s).2 := fun s => by rw [← hΦι, hΦ]
  have hrange : range ι = {p : X.carrier × ℝ | p.2 ^ 2 = c.depth p.1} := by
    ext p
    refine Iff.trans ?_ (hiff (· = ·) (fun a b m hm => mul_right_inj' hm.ne') p)
    refine Iff.trans ?_ (show Φ p ∈ range D.incl ↔ _ by rw [D.range_incl]; rfl)
    exact exists_congr fun s => Φ.toEquiv.symm_apply_eq
  have hlevel : ∀ s, (ι s).2 ^ 2 = c.depth (ι s).1 := fun s => hrange.le (mem_range_self s)
  have hinj : Function.Injective ι := Φ.symm.injective.comp D.injective_incl
  have hdι : ∀ s, Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ι s) := fun s => by
    rw [show ι = Φ.symm ∘ D.incl from rfl, mfderiv_comp s (Φ.symm.mdifferentiable (by simp) _)
      (D.contMDiff_incl.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (D.injective_mfderiv_incl s)
  have hpos : ∀ s, 0 < (ι s).2 → 0 < (D.incl s).2 := fun s hs => by
    rw [h2]
    exact mul_pos (hr0 _) hs
  have hneg : ∀ s, (ι s).2 < 0 → (D.incl s).2 < 0 := fun s hs => by
    rw [h2]
    exact mul_neg_of_pos_of_neg (hr0 _) hs
  have hpr : (fun z => (ι z).1) = fun z => (D.incl z).1 := funext fun z => (h1 z).symm
  refine ⟨Φ ∘ c.fold ι, Φ.contMDiff.comp (c.contMDiff_fold hι), ?_, fun z w hz hw => ?_,
    fun s t ht hst => ?_, fun s => ?_, fun s => ?_, fun s t ht => ?_⟩
  · rw [image_comp, c.image_fold hrange]
    refine Subset.antisymm ?_ fun p hp => ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hiff (· ≤ ·) (fun a b m hm => mul_le_mul_iff_right₀ hm) p).2 hp
    · refine (hiff (· ≤ ·) (fun a b m hm => mul_le_mul_iff_right₀ hm) _).1 ?_
      rw [Φ.apply_symm_apply]
      exact hp
  · refine Φ.injective.eq_iff.trans ((c.fold_eq_fold_iff hinj hlevel hz hw).trans
      (or_congr_right (and_congr_left' ?_)))
    rw [← hΦι w.1, show ((D.incl z.1).1, -(D.incl z.1).2) = Φ ((ι z.1).1, -(ι z.1).2) by
      rw [hΦ, h1, h2, mul_neg]]
    exact Φ.injective.eq_iff.symm
  · exact Orientation.PreservesAt.comp (hΦo _) (c.preservesAt_fold hι hdι hlevel
      (fun s hs => hpr ▸ D.upper_orientation s (hpos s hs))
      (fun s hs => hpr ▸ D.lower_orientation s (hneg s hs)) ht
      (hst.imp_left fun h => right_ne_zero_of_mul (h2 s ▸ h)))
      (Φ.mdifferentiable (by simp) _) ((c.contMDiff_fold hι).mdifferentiableAt (by simp))
  · show Φ (c.slide (1 - 1 ^ 2) (ι s).1, 1 * (ι s).2) = D.incl s
    rw [one_pow, sub_self, c.slide_zero, one_mul, hΦι]
  · show Φ (c.slide (1 - 0 ^ 2) (ι s).1, 0 * (ι s).2) = _
    rw [hΦ, h1]
    norm_num
  · refine (hiff (· < ·) (fun a b m hm => mul_lt_mul_iff_right₀ hm) _).2 ?_
    show (t * (ι s).2) ^ 2 < c.depth (c.slide (1 - t ^ 2) (ι s).1)
    rw [c.depth_slide (by nlinarith [sq_nonneg t]), ← hlevel]
    rcases eq_or_ne (ι s).2 0 with h0 | h0
    · rw [h0, BoundaryCollar.slideDepth_of_le _ (by simp)]
      have := pow_pos (sub_pos.2 ht) 2
      rw [mul_zero]
      linarith
    · refine lt_of_lt_of_le ?_ (BoundaryCollar.le_slideDepth _ _)
      rw [mul_pow]
      exact mul_lt_of_lt_one_left (by positivity) ht

variable {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

/-- **The connecting manifold is the source's quotient** `(X̂ × [-1, 1])/~` for the double `X̂`, in
which `(s, t)` and `(σ s, -t)` are one point, where `σ` exchanges the sheets of the double.  The
quotient map `q` is for `t = 1` the inclusion of the boundary (for `t = -1` in the source, which has
inward normals), and inside it preserves orientation off the points with `(s, t) = (σ s, -t)`, where
it folds.  The embedding of `X` in the quotient, as the points `[s, 0]`, is its embedding at the
height `0` after the last map of an isotopy `f` which moves `X` inwards in itself.  There is a
connecting manifold for every double, `Double.exists_connectingManifold`. -/
theorem Double.IsConnectingManifold.exists_isQuotientMap_prod (he : D.IsConnectingManifold W e) :
    ∃ (q : D.surface.surface.carrier × ℝ → W.carrier) (f : ℝ → X.carrier → X.carrier),
      Topology.IsQuotientMap (fun z : D.surface.surface.carrier × Icc (-1 : ℝ) 1 => q (z.1, z.2)) ∧
      (∀ s s', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, q (s, t) = q (s', t') ↔
        s' = s ∧ t' = t ∨ D.incl s' = ((D.incl s).1, -(D.incl s).2) ∧ t' = -t) ∧
      (∀ s, q (s, 1) = W.outEnd s) ∧
      (∀ s, ∀ t ∈ Ioo (-1 : ℝ) 1, (D.incl s).2 ≠ 0 ∨ t ≠ 0 →
        (D.surface.surface.orientation.prod realLine).PreservesAt W.orientation q (s, t)) ∧
      (∀ s, e (q (s, 0)) = (f 1 (D.incl s).1, 0)) ∧ (∀ x, f 0 x = x) ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : X.carrier × ℝ => f p.2 p.1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (f u) ∧
        ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f u) x) := by
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding X.orientation isClosed_empty (empty_subset _)
  obtain ⟨Q, hQ, himage, hfib, hor, hone, hzero, hlt⟩ := D.exists_fold c
  have hsq : ∀ t : ℝ, t ∈ Icc (-1 : ℝ) 1 → t ^ 2 ≤ 1 := fun t ht =>
    (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht)
  have hex : ∀ z : D.surface.surface.carrier × ℝ, ∃ w, z.2 ∈ Icc (-1 : ℝ) 1 → e w = Q z :=
      fun z => by
    by_cases hz : z.2 ∈ Icc (-1 : ℝ) 1
    · obtain ⟨w, hw⟩ : Q z ∈ range e := by
        rw [he.range_eq, ← himage]
        exact mem_image_of_mem _ hz
      exact ⟨w, fun _ => hw⟩
    · exact ⟨W.outEnd z.1, fun h => (hz h).elim⟩
  choose q hq using hex
  have hemb : Topology.IsClosedEmbedding e :=
    he.contMDiff.continuous.isClosedEmbedding he.injective
  have hqc : Continuous fun z : D.surface.surface.carrier × Icc (-1 : ℝ) 1 => q (z.1, z.2) :=
    hemb.isInducing.continuous_iff.2 ((hQ.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr fun z =>
        (hq (z.1, z.2) z.2.2).symm)
  refine ⟨q, c.slide, hqc.isClosedMap.isQuotientMap hqc fun w => ?_,
    fun s s' t ht t' ht' => ?_, fun s => ?_, fun s t ht hst => ?_, fun s => ?_,
    c.slide_zero, c.contMDiff_slide,
    fun u hu => ⟨c.injective_slide (pow_le_one₀ hu.1 hu.2),
      c.injective_mfderiv_slide (pow_le_one₀ hu.1 hu.2)⟩⟩
  · obtain ⟨z, hz, hzw⟩ : e w ∈ Q '' {z | z.2 ∈ Icc (-1 : ℝ) 1} := by
      rw [himage, ← he.range_eq]
      exact mem_range_self w
    exact ⟨(z.1, ⟨z.2, hz⟩), he.injective ((hq z hz).trans hzw)⟩
  · rw [← he.injective.eq_iff, hq _ ht, hq _ ht', hfib _ _ (hsq t ht) (hsq t' ht'), Prod.mk.injEq]
  · exact he.injective ((hq (s, 1) (by norm_num)).trans ((hone s).trans (he.outEnd s).symm))
  · have ht2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 (abs_lt.2 ht)
    have hev : e ∘ q =ᶠ[𝓝 (s, t)] Q := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show (s, t) ∈ Prod.snd ⁻¹' Ioo (-1 : ℝ) 1 from ht)] with z hz
      exact hq z (Ioo_subset_Icc_self hz)
    have hqt : ContinuousAt q (s, t) :=
      hemb.isInducing.continuousAt_iff.2 (hQ.continuous.continuousAt.congr hev.symm)
    have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (q (s, t)) := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      obtain ⟨s', hs'⟩ : ∃ s', W.outEnd s' = q (s, t) := (BordismB.boundary_eq_range_outEnd W).le hb
      refine (hlt s t ht2).ne ?_
      rw [← hq _ (Ioo_subset_Icc_self ht), ← hs', he.outEnd]
      exact D.range_incl.le (mem_range_self s')
    obtain ⟨Ψ, hΨ, hΨe⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hint
      (Eventually.of_forall fun w => he.contMDiff w) (by
        obtain ⟨A, hA, -⟩ := he.preserves (q (s, t))
        rw [← funext hA]
        exact A.bijective)
    have hev' : q =ᶠ[𝓝 (s, t)] Ψ.symm ∘ Q := by
      filter_upwards [hqt.preimage_mem_nhds (Ψ.open_source.mem_nhds hΨ), hev] with z hz hz'
      exact (Ψ.left_inv hz).symm.trans (congrArg Ψ.symm ((hΨe hz).symm.trans hz'))
    have hQt : Q (s, t) ∈ Ψ.target :=
      ((hΨe hΨ).symm.trans hev.self_of_nhds) ▸ Ψ.map_source hΨ
    exact (he.preserves _).of_comp_left ((hor s t ht2 hst).congr_of_eventuallyEq hev.symm)
      (he.contMDiff.mdifferentiableAt (by simp))
      ((((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hQt)).comp _
        (hQ _)).congr_of_eventuallyEq hev').mdifferentiableAt (by simp))
  · exact (hq (s, 0) (by norm_num)).trans (hzero s)

end DefectTQFT.FRS

end

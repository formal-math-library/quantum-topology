/-
Dehn twists supported near their curves, and curves pushed along a chart of parallel curves.
-/
import Canon.Lemmas.BordismPresentation.Markings.Complete.PantsChart
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Parallel
import Canon.Lemmas.BordismPresentation.Markings.Transport
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.HomeoDehnTwist

/-!
# Twists near their curves

A left-handed Dehn twist is represented by a homeomorphism supported in any neighbourhood of its
curve: the annulus of the twist shrinks onto its core.  An isotopy which keeps the boundary pushes
a level of a cylinder in the interior onto another level.

## Main results

* `BordismPresentation.Markings.exists_rep_supported`
* `BordismPresentation.Markings.exists_isIsotopy_carry`
* `BordismPresentation.Markings.toClass_imageMarking_of_mk_eq`
-/

open scoped Manifold ContDiff
open Set Function Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {c U : Set S}

/-- A left-handed Dehn twist about a curve in an open set has a representative which fixes every
point outside that set. -/
theorem exists_rep_supported {o : Manifold.Orientation I S} {φ : HomeoMod o (∅ : Set S)}
    (h : IsLeftDehnTwist o c φ) (hU : IsOpen U) (hc : c ⊆ U) :
    ∃ F : homeoGroup o (∅ : Set S), HomeoMod.mk F = φ ∧ ∀ x ∉ U, (F : S ≃ₜ S) x = x := by
  obtain ⟨a, F, f, c₀, hF, hf, hca, rfl⟩ := h
  obtain ⟨e, g, he, hsm, hor, hP, hcore, hge, hgo, hg⟩ := hf
  -- a thin annulus about the core goes into the set
  obtain ⟨α, β, hα, hβ, hαβ, hin⟩ : ∃ α β : ℝ, 0 ≤ α ∧ 0 < β ∧ α + β ≤ 1 ∧
      ∀ p, (a : S ≃ₜ S) (e (AnnulusExtension.rescale α β p)) ∈ U := by
    obtain ⟨u, v, -, hv, hu, hhv, hs⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1)))
      ((hU.preimage (a : S ≃ₜ S).continuous).preimage hsm.continuous) fun p hp =>
        hc (hca ▸ mem_image_of_mem _ (hcore.subset ⟨p, congrArg Subtype.val hp.2, rfl⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (hhv rfl)
    refine ⟨(1 - min ε 1) / 2, min ε 1, by linarith [min_le_right ε 1], lt_min hε one_pos,
      by linarith [min_le_right ε 1], fun p => hs ⟨hu (mem_univ _), hball ?_⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      AnnulusExtension.coe_rescale_snd (by linarith [min_le_right ε 1]) (lt_min hε one_pos).le
        (by linarith [min_le_right ε 1]), abs_lt]
    have := min_le_left ε 1
    have := lt_min hε one_pos
    have := p.2.2.1
    have := p.2.2.2
    constructor <;> nlinarith
  obtain ⟨g', hge', hgo', hg'⟩ := AnnulusExtension.exists_twist_rescale o he.injective hsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) hP hge hgo hα hβ hαβ
  set G : homeoGroup o (∅ : Set S) := ⟨_, diffeoGroup_le_homeoGroup ∅ (g'⁻¹).2⟩
  refine ⟨a * G * a⁻¹, ?_, fun x hx => ?_⟩
  · have hmod : (QuotientGroup.mk g'⁻¹ : Mod o (∅ : Set S)) = QuotientGroup.mk f := by
      rw [QuotientGroup.mk_inv, hg', hg, inv_inv]
    have hGF : HomeoMod.mk G = HomeoMod.mk F := by
      refine HomeoMod.mk_eq_mk_iff.2 ?_
      rw [← hF]
      obtain ⟨K, h0, h1, hK⟩ := Homeomorph.isotopicThrough_iff.1
        (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 hmod))
      exact Homeomorph.isotopicThrough_iff.2 ⟨K, h0, h1, fun t => (hK t).imp fun _ hk =>
        ⟨diffeoGroup_le_homeoGroup ∅ hk.1, hk.2⟩⟩
    show HomeoMod.mk (a * G * a⁻¹) = HomeoMod.mk (a * F * a⁻¹)
    simp only [HomeoMod.mk, QuotientGroup.mk_mul] at hGF ⊢
    rw [hGF]
  · show (a : S ≃ₜ S) ((g' : S ≃ₜ S).symm ((a : S ≃ₜ S).symm x)) = x
    have hfix : (g' : S ≃ₜ S) ((a : S ≃ₜ S).symm x) = (a : S ≃ₜ S).symm x := by
      refine hgo' _ ?_
      rintro ⟨p, hp⟩
      refine hx ?_
      rw [← (a : S ≃ₜ S).apply_symm_apply x, ← hp]
      exact hin p
    rw [(Homeomorph.symm_apply_eq _).2 hfix.symm, Homeomorph.apply_symm_apply]

omit [T2Space S] in
/-- Representatives of one mapping class carry a marking into one class. -/
theorem toClass_imageMarking_of_mk_eq {h k : homeoGroup X.orientation (∅ : Set S)}
    (e : HomeoMod.mk h = HomeoMod.mk k) (M : Marking X) :
    (imageMarking h M).toClass = (imageMarking k M).toClass := by
  have h1 : h * k⁻¹ ∈ Homeomorph.isotopicToOne (homeoGroup X.orientation (∅ : Set S)) := by
    refine (QuotientGroup.eq_one_iff _).1 ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact mul_inv_eq_one.2 e
  obtain ⟨F, h0, h1', hF⟩ :=
    Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 h1)
  have hi : IsIsotopy (h * k⁻¹) := Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1', fun t =>
    (hF t).elim fun g hg => ⟨g, homeoGroup_le_fixing hg.1, hg.2⟩⟩
  conv_lhs => rw [show h = h * k⁻¹ * k by group, imageMarking_mul]
  exact toClass_imageMarking hi _

omit [T2Space S] in
/-- **Pushing along a cylinder.**  An isotopy fixing the boundary carries one of two levels of a
cylinder in the interior onto the other. -/
theorem exists_isIsotopy_carry [T2Space S] (X : ESurface I S) {d : Set S}
    {φ : Circle × ℝ → S} (h : IsParallelChart U c d φ) (hUb : Disjoint U (I.boundary S)) :
    ∃ q : homeoGroup X.orientation (∅ : Set S), HomeoMod.mk q = 1 ∧ (q : S ≃ₜ S) '' c = d := by
  obtain ⟨τ, hτm, hτ0, hτ⟩ := exists_levelChange (a := -1) (b := 2) (p := 0) (q := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hσm : ∀ u : unitInterval, StrictMono fun t : ℝ => (1 - (u : ℝ)) * t + u * τ t := by
    intro u x y hxy
    have h1 := hτm hxy
    have := u.2.1
    have := u.2.2
    simp only
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · rw [← h0]; simpa using hxy
    · nlinarith [mul_pos h0 (sub_pos.2 h1)]
  have hσo : ∀ (u : unitInterval) t, t ∉ Ioo (-1 : ℝ) 2 →
      (1 - (u : ℝ)) * t + u * τ t = t := fun u t ht => by rw [hτ t ht]; ring
  have hσs : ∀ u : unitInterval, Surjective fun t : ℝ => (1 - (u : ℝ)) * t + u * τ t := fun u =>
    Continuous.surjective (by fun_prop)
      (Filter.tendsto_id.congr' <| (Filter.eventually_ge_atTop 2).mono fun t ht =>
        (hσo u t fun k => k.2.not_ge ht).symm)
      (Filter.tendsto_id.congr' <| (Filter.eventually_le_atBot (-1)).mono fun t ht =>
        (hσo u t fun k => k.1.not_ge ht).symm)
  let σ : unitInterval → ℝ ≃ₜ ℝ := fun u =>
    ((hσm u).orderIsoOfSurjective _ (hσs u)).toHomeomorph
  choose D hDφ hDK hDU using fun u => h.exists_extend (σ u) (hσo u)
  set K := φ '' (univ ×ˢ Icc (-1 : ℝ) 2)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous
  have hout : ∀ u, ∀ x ∉ φ '' (univ ×ˢ Ioo (-1 : ℝ) 2), D u x = x := fun u x hx => by
    by_cases hxK : x ∈ K
    · obtain ⟨p, -, rfl⟩ := hxK
      rw [hDφ]
      exact congrArg φ (Prod.ext rfl
        (hσo u p.2 fun k => hx (mem_image_of_mem φ ⟨mem_univ _, k⟩)))
    · exact hDK u x hxK
  have hDc : Continuous fun p : unitInterval × S => D p.1 p.2 := by
    have hO : IsOpen (φ '' (univ ×ˢ Ioo (-1 : ℝ) 2)) :=
      h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed (s := univ ×ˢ K)
      (t := univ ×ˢ (φ '' (univ ×ˢ Ioo (-1 : ℝ) 2))ᶜ) ?_ ?_ (isClosed_univ.prod hK.isClosed)
      (isClosed_univ.prod hO.isClosed_compl)).mono fun p _ => ?_
    · rw [show (univ : Set unitInterval) ×ˢ K =
          Prod.map id φ '' (univ ×ˢ univ ×ˢ Icc (-1 : ℝ) 2) from by
        rw [prodMap_image_prod, image_id]]
      refine (continuousOn_image_of_comp
        (isCompact_univ.prod (isCompact_univ.prod isCompact_Icc))
        (continuous_id.prodMap h.isOpenEmbedding.continuous).continuousOn ?_)
      refine (h.isOpenEmbedding.continuous.comp (f := fun q : unitInterval × Circle × ℝ =>
        (q.2.1, (1 - (q.1 : ℝ)) * q.2.2 + q.1 * τ q.2.2))
        (by fun_prop)).continuousOn.congr fun q _ => hDφ q.1 q.2
    · exact continuous_snd.continuousOn.congr fun p hp => hout p.1 p.2 hp.2
    · by_cases hp : p.2 ∈ K
      exacts [Or.inl ⟨mem_univ _, hp⟩,
        Or.inr ⟨mem_univ _, fun k => hp (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) k)⟩]
  have hD0 : ∀ x, D 0 x = x := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨p, -, rfl⟩ := hx
      rw [hDφ]
      refine congrArg φ (Prod.ext rfl ?_)
      show (1 - ((0 : unitInterval) : ℝ)) * p.2 + _ = p.2
      simp
    · exact hDK 0 x hx
  have hfix : ∀ u, ∀ x ∈ I.boundary S, D u x = x := fun u x hx =>
    hout u x fun ⟨p, _, hp⟩ => disjoint_right.1 hUb hx (hp ▸ h.range_subset (mem_range_self p))
  have hmem : ∀ u, D u ∈ homeoGroup X.orientation (∅ : Set S) := fun u => by
    refine mem_homeoGroup_of_isotopic (Homeomorph.IsotopicThrough.symm ?_)
    refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => D (p.1 * u) p.2, ?_⟩, fun x => ?_,
      fun x => ?_, fun t => ⟨D (t * u), hfix _, fun _ => rfl⟩⟩
    · exact hDc.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)
    · show D (0 * u) x = _
      rw [zero_mul, hD0]
      rfl
    · show D (1 * u) x = _
      rw [one_mul]
  refine ⟨⟨D 1, hmem 1⟩, ?_, ?_⟩
  · refine (HomeoMod.mk_eq_mk_iff (f := (⟨D 1, hmem 1⟩ : homeoGroup X.orientation (∅ : Set S)))
      (g := 1)).2 (Homeomorph.IsotopicThrough.symm ?_)
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => D p.1 p.2, hDc⟩, hD0, fun _ => rfl,
      fun t => ⟨D t, hmem t, fun _ => rfl⟩⟩
  · rw [← h.image_zero, ← h.image_one, ← image_comp]
    show (D 1 ∘ φ) '' _ = _
    rw [show (D 1 : S → S) ∘ φ = φ ∘ levelMap (σ 1) from funext (hDφ 1), image_comp,
      show (levelMap (σ 1) : Circle × ℝ → _) = Prod.map id (σ 1) from rfl, prodMap_image_prod,
      image_id, image_singleton]
    congr 3
    show (1 - ((1 : unitInterval) : ℝ)) * 0 + _ = 1
    simp [hτ0]

end BordismPresentation.Markings

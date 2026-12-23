/-
Small handles at the ends of an embedded cobordism.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeInstance
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceCircles
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceTypeChart
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Small handles at the ends of a cobordism

Let a component of an embedded cobordism end in a point of one of its two curves.  A small handle on
this component may be moved near the point.  So it comes from an endomorphism of the curve, and
adding it is an additive operation on the morphisms of `Cob³/l`.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_map_of_boundaryIsotopic`: isotopies carry windows to windows.
* `RefinedNotions.EmbeddedLocal.exists_handleEnd`: a small handle is an endomorphism of the curve.
-/

open Set Function Metric Topology Manifold BarNatan FurtherNotions.AnnularCobordism
open BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open ComparisonTheorems.WehrliEmbedded hiding curve
open scoped CategoryTheory ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- **Isotopies carry windows to windows.**  An isotopy that preserves the boundary of the cylinder
carries a window of a surface to a window of the other surface, and what is put in by the first one
is carried to what is put in by the second one. -/
theorem exists_map_of_boundaryIsotopic {X C : Set (ℂ × ℝ)} (hX : X ⊆ solidCylinder)
    (h : BoundaryIsotopic X C) : ∃ Φ : ℂ × ℝ → ℂ × ℝ, ContinuousOn Φ solidCylinder ∧
      (∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → Φ p = p) ∧
      (∀ p ∈ solidCylinder, Φ p ∈ C ↔ p ∈ X) ∧
      ∀ e, IsWindow (interior solidCylinder) e → IsWindow (interior solidCylinder) (Φ ∘ e) ∧
        ∀ M, BoundaryIsotopic (implant e X M) (implant (Φ ∘ e) C M) := by
  obtain ⟨H, ε, hε, hH, hs, h0, rfl⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨G, hG, hHm, hGm, hinv⟩ := hs 1 one
  have hH1 : ContDiffOn ℝ ∞ (H 1) solidCylinder :=
    hH.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun p hp => ⟨one, hp⟩
  have hi : InjOn (H 1) solidCylinder := fun p hp q hq hpq => by
    rw [← (hinv p hp).1, hpq, (hinv q hq).1]
  have hd : ∀ p ∈ interior solidCylinder, ContDiffAt ℝ ∞ (H 1) p := fun p hp =>
    hH1.contDiffAt (mem_interior_iff_mem_nhds.1 hp)
  have hb : ∀ p ∈ interior solidCylinder, Bijective (fderiv ℝ (H 1) p) := fun p hp => by
    have hp' := interior_subset hp
    have h1 := ((hG (H 1 p) (hHm hp')).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp p
      ((hd p hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt hHm
    have h2 : HasFDerivWithinAt (G ∘ H 1) (.id ℝ (ℂ × ℝ)) solidCylinder p :=
      (hasFDerivWithinAt_id p _).congr (fun x hx => (hinv x hx).1) (hinv p hp').1
    have h3 := (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.1 hp)).eq h1 h2
    have h4 : Injective (fderiv ℝ (H 1) p) := fun v w hvw => by
      have h5 := DFunLike.congr_fun h3
      rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← h5 v, ContinuousLinearMap.comp_apply, hvw,
        ← ContinuousLinearMap.comp_apply, h5 w, ContinuousLinearMap.id_apply]
    exact ⟨h4, LinearMap.injective_iff_surjective (f := (fderiv ℝ (H 1) p : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ)) |>.1
      h4⟩
  have hm : MapsTo (H 1) (interior solidCylinder) (interior solidCylinder) := fun p hp => by
    rw [mem_interior_iff_mem_nhds,
      ← ((hd p hp).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2 (hb p hp).2)]
    exact Filter.mem_map.2 (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hp) hHm)
  refine ⟨H 1, hH1.continuousOn, fun p hp hp' => (hinv p hp).2.2.2 (hp'.imp (fun h => by linarith)
    fun h => by linarith), fun p hp => ⟨fun ⟨q, hq, hpq⟩ => hi (hX hq) hp hpq ▸ hq,
    mem_image_of_mem _⟩, fun e he => ⟨⟨?_, ?_, ?_, ?_⟩, fun M => ⟨H, ε, hε, hH, hs, h0, ?_⟩⟩⟩
  · exact contDiff_iff_contDiffAt.2 fun q =>
      (hd _ (he.range_subset ⟨q, rfl⟩)).comp q he.contDiff.contDiffAt
  · exact fun x y hxy => he.injective (hi (interior_subset (he.range_subset ⟨x, rfl⟩))
      (interior_subset (he.range_subset ⟨y, rfl⟩)) hxy)
  · intro q
    have hq := he.range_subset ⟨q, rfl⟩
    rw [fderiv_comp q ((hd _ hq).differentiableAt (by simp))
      (he.contDiff.differentiable (by simp) q), ContinuousLinearMap.coe_comp]
    exact (hb _ hq).comp (he.bijective_fderiv q)
  · rintro _ ⟨q, rfl⟩
    exact hm (he.range_subset ⟨q, rfl⟩)
  · have hr : range e ⊆ solidCylinder := he.range_subset.trans interior_subset
    rw [implant, implant, image_union, range_comp, image_comp]
    congr 1
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hpe⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun ⟨x, hx, hxp⟩ => hpe (hi (hr hx) (hX hp) hxp ▸ hx)⟩
    · rintro ⟨⟨p, hp, rfl⟩, hpe⟩
      exact ⟨p, ⟨hp, fun h => hpe ⟨p, h, rfl⟩⟩, rfl⟩

/-- The inner part of a component of an embedded surface is connected. -/
theorem isPreconnected_component_inter_interior {C : Set (ℂ × ℝ)} (hC : IsNeatSurface C)
    (hc : IsCompact C) (hsub : C ⊆ solidCylinder) {x : ℂ × ℝ} (hx : x ∈ C) :
    IsPreconnected (connectedComponentIn C x ∩ interior solidCylinder) := by
  obtain ⟨hc, hn, hK⟩ := (finite_pieces_of_isNeatSurface hC hc hsub).2 _ (mem_image_of_mem _ hx)
  have : CompactSpace (connectedComponentIn C x) := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace (connectedComponentIn C x) := isConnected_iff_connectedSpace.1 hn
  obtain ⟨hm, hpl⟩ := isTopologicalManifold_of_isNeatSurface hc hK
  have h1 : ∀ q : connectedComponentIn C x, (q : ℂ × ℝ) ∈ interior solidCylinder ↔
      q ∈ (TopManifold.boundary 2 (connectedComponentIn C x))ᶜ := fun q => by
    have h2 := mem_solidCylinder'.1 (hsub (connectedComponentIn_subset _ _ q.2))
    rw [mem_compl_iff, hm.mem_boundary_iff, not_not, interior_solidCylinder]
    refine Iff.trans ⟨?_, fun h3 => ?_⟩ (hpl q).symm
    · rintro ⟨h3, h4⟩ (h5 | h5 | h5)
      exacts [(mem_ball_zero_iff.1 h3).ne h5, h4.1.ne' h5, h4.2.ne h5]
    · rw [not_or, not_or] at h3
      exact ⟨mem_ball_zero_iff.2 (h2.1.lt_of_ne h3.1), h2.2.1.lt_of_ne' h3.2.1,
        h2.2.2.lt_of_ne h3.2.2⟩
  convert (TopManifold.isPreconnected_compl_boundary hm).image _ continuous_subtype_val.continuousOn
  ext p
  exact ⟨fun hp => ⟨⟨p, hp.1⟩, (h1 _).1 hp.2, rfl⟩, fun ⟨q, hq, h⟩ => h ▸ ⟨q.2, (h1 q).2 hq⟩⟩

/-! ### Stacks -/

variable {X U M : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} {c : ℝ}

/-- The map of the cylinder onto its lower half, for `c = 0`, or its upper half, for `c = 1`. -/
def half (c : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (q.1, (q.2 + c) / 2)

theorem isWindow_half (hc : c ∈ Icc (0 : ℝ) 1) (he : IsWindow (interior solidCylinder) e) :
    IsWindow (interior solidCylinder) (half c ∘ e) := by
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod
    ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hL : ∀ q, HasFDerivAt (half c) L q := fun q => by
    refine hasFDerivAt_fst.prodMk (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add_const c).const_smul
      (1 / 2 : ℝ) |>.congr_of_eventuallyEq (.of_forall fun x => ?_))
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hd : ContDiff ℝ ∞ (half c) :=
    contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).div_const _)
  refine ⟨hd.comp he.contDiff, fun x y hxy => he.injective ?_, fun q => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    exact Prod.ext h1 (by simp only [comp_apply, half] at h2; linarith)
  · rw [fderiv_comp q (hL _).differentiableAt (he.contDiff.differentiable (by simp) q),
      (hL _).fderiv, ContinuousLinearMap.coe_comp]
    refine Bijective.comp ⟨fun x y hxy => ?_, fun y => ⟨(y.1, 2 * y.2), ?_⟩⟩ (he.bijective_fderiv q)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
      exact Prod.ext h1 (by simpa [L] using h2)
    · simp [L]
  · rintro _ ⟨q, rfl⟩
    have h := he.range_subset ⟨q, rfl⟩
    rw [interior_solidCylinder] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, by simp only [comp_apply, half]; linarith [hc.1],
      by simp only [comp_apply, half]; linarith [hc.2]⟩

theorem half_one_mem_stack (hU : U ⊆ solidCylinder) {q : ℂ × ℝ} (hq : q ∈ interior solidCylinder) :
    half 1 q ∈ stack X U ↔ q ∈ X := by
  rw [interior_solidCylinder] at hq
  refine (mem_stack_of_gt (z := q.1) (t := (q.2 + 1) / 2) hU (by linarith [hq.2.1])).trans ?_
  rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

theorem half_zero_mem_stack (hU : U ⊆ solidCylinder) {q : ℂ × ℝ} (hq : q ∈ interior solidCylinder) :
    half 0 q ∈ stack U X ↔ q ∈ X := by
  rw [interior_solidCylinder] at hq
  refine (mem_stack_of_lt (z := q.1) (t := (q.2 + 0) / 2) hU (by linarith [hq.2.2])).trans ?_
  rw [mul_div_cancel₀ _ two_ne_zero, add_zero]

/-- What is put into the upper surface of a stack. -/
theorem stack_implant_left (he : IsWindow (interior solidCylinder) e) (hU : U ⊆ solidCylinder) :
    stack (implant e X M) U = implant (half 1 ∘ e) (stack X U) M := by
  ext p
  by_cases hp : p ∈ range (half 1 ∘ e)
  · obtain ⟨q, rfl⟩ := hp
    rw [mem_implant (isWindow_half (by simp) he).injective]
    exact (half_one_mem_stack hU (he.range_subset ⟨q, rfl⟩)).trans (mem_implant he.injective)
  · have h1 : (p.1, 2 * p.2 - 1) ∉ range e := fun ⟨q, hq⟩ => hp ⟨q, by simp [hq, half]⟩
    rw [mem_implant_of_notMem hp]
    exact or_congr_right (mem_implant_of_notMem h1)

/-- What is put into the lower surface of a stack. -/
theorem stack_implant_right (he : IsWindow (interior solidCylinder) e) (hU : U ⊆ solidCylinder) :
    stack U (implant e X M) = implant (half 0 ∘ e) (stack U X) M := by
  ext p
  by_cases hp : p ∈ range (half 0 ∘ e)
  · obtain ⟨q, rfl⟩ := hp
    rw [mem_implant (isWindow_half (by simp) he).injective]
    exact (half_zero_mem_stack hU (he.range_subset ⟨q, rfl⟩)).trans (mem_implant he.injective)
  · have h1 : (p.1, 2 * p.2) ∉ range e := fun ⟨q, hq⟩ => hp ⟨q, by simp [hq, half]⟩
    rw [mem_implant_of_notMem hp]
    exact or_congr_left (mem_implant_of_notMem h1)

/-! ### The endomorphism -/

variable {B : Set ℂ} {S S' S'' : EmbeddedCob3 B} {U' : Set (ℂ × ℝ)}

theorem IsEmbedded.stack (h : IsEmbedded S S' U) (h' : IsEmbedded S' S'' U') :
    IsEmbedded S S'' (EmbeddedCob3.stack U U') :=
  ⟨isCobordism_stack h.1 h.2 h'.1 h'.2,
    isVertical_stack h.1.2.2.2.1 h'.1.2.2.2.1 h.2 h'.2⟩

theorem embeddedCls_comp (h : IsEmbedded S S' U) (h' : IsEmbedded S' S'' U') :
    embeddedCls S S' U ≫ embeddedCls S' S'' U' = embeddedCls S S'' (stack U U') := by
  rw [embeddedCls_eq h, embeddedCls_eq h', embeddedCls_eq (h.stack h'), EmbeddedCob3l.homMk_comp]
  rfl

theorem embeddedCls_eq_of_boundaryIsotopic (h : IsEmbedded S S' U) (h' : IsEmbedded S S' U')
    (hUU : BoundaryIsotopic U U') : embeddedCls S S' U = embeddedCls S S' U' := by
  rw [embeddedCls_eq h, embeddedCls_eq h']
  exact congrArg EmbeddedCob3l.homMk (Quotient.sound hUU)

/-- Let an isotopy carry the surface `X` to the cobordism `U`.  Then `X` with a small handle is
isotopic to `U` with a small handle, if both handles lie on the component of the same point of one
of the two discs. -/
theorem boundaryIsotopic_implant_handle (hU : IsEmbedded S S' U) (hX : X ⊆ solidCylinder)
    (hXU : BoundaryIsotopic X U) {g : ℂ × ℝ → ℂ × ℝ} (hg : IsWindow (interior solidCylinder) g)
    (hgX : ∀ q, g q ∈ X ↔ q.2 = 0) (he : IsWindow (interior solidCylinder) e)
    (heU : ∀ q, e q ∈ U ↔ q.2 = 0) {p : ℂ × ℝ} (hp : p.2 = 0 ∨ p.2 = 1)
    (hgp : g 0 ∈ connectedComponentIn X p) (hep : e 0 ∈ connectedComponentIn U p) :
    BoundaryIsotopic (implant g X handle) (implant e U handle) := by
  obtain ⟨Φ, hΦ, hΦp, hΦU, hΦw⟩ := exists_map_of_boundaryIsotopic hX hXU
  obtain ⟨hw, hi⟩ := hΦw g hg
  have hpX : p ∈ X := connectedComponentIn_nonempty_iff.1 ⟨_, hgp⟩
  have hpU : p ∈ U := connectedComponentIn_nonempty_iff.1 ⟨_, hep⟩
  have hUi := hU.1
  have h1 : Φ (g 0) ∈ connectedComponentIn U p := by
    refine (isPreconnected_connectedComponentIn.image Φ (hΦ.mono
      ((connectedComponentIn_subset _ _).trans hX))).subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn hpX, hΦp p (hX hpX) hp⟩ ?_ (mem_image_of_mem Φ hgp)
    rintro _ ⟨x, hx, rfl⟩
    have hx' := connectedComponentIn_subset _ _ hx
    exact (hΦU x (hX hx')).2 hx'
  refine (hi handle).trans (IsotopicIn.boundaryIsotopic (isotopicIn_implant_handle isOpen_interior
    (fun p hp => (tubeTheory S S').isSurfaceAt hU p hp) hw he (fun q => ?_) heU
    ((isPreconnected_component_inter_interior hU.1.2.2.2.2.1 hU.1.2.2.1 hU.1.2.2.2.1 hpU
      ).subset_connectedComponentIn ⟨h1, hw.range_subset ⟨0, rfl⟩⟩
      (inter_subset_inter_left _ (connectedComponentIn_subset _ _))
      ⟨hep, he.range_subset ⟨0, rfl⟩⟩)))
  exact (hΦU _ (interior_subset (hg.range_subset ⟨q, rfl⟩))).trans (hgX q)

/-- **A small handle at an end.**  Let `s` be a point of the curve `S` off the unit circle.  To put
a small handle on the component of a cobordism that ends in `s` is to compose the cobordism with a
fixed endomorphism of `S`. -/
theorem exists_handleEnd (S : EmbeddedCob3 B) {s : ℂ} (hs : s ∈ curve S) (hs' : ‖s‖ < 1) :
    ∃ h : EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S, ∀ {S' : EmbeddedCob3 B} {U : Set (ℂ × ℝ)}
      {e : ℂ × ℝ → ℂ × ℝ}, IsWindow (interior solidCylinder) e → (∀ q, e q ∈ U ↔ q.2 = 0) →
        (IsEmbedded S S' U → e 0 ∈ connectedComponentIn U (s, 1) →
          h ≫ embeddedCls S S' U = embeddedCls S S' (implant e U handle)) ∧
        (IsEmbedded S' S U → e 0 ∈ connectedComponentIn U (s, 0) →
          embeddedCls S' S U ≫ h = embeddedCls S' S (implant e U handle)) := by
  have hK : IsEmbedded S S (curtain (curve S)) :=
    ⟨isCobordism_curtain (Smoothing.isSmoothing S), isVertical_curtain _⟩
  have hsK : ((s, 1 / 2) : ℂ × ℝ) ∈ curtain (curve S) := ⟨hs, by norm_num, by norm_num⟩
  have hsi : ((s, 1 / 2) : ℂ × ℝ) ∈ interior solidCylinder := by
    rw [interior_solidCylinder]
    exact ⟨mem_ball_zero_iff.2 hs', by norm_num, by norm_num⟩
  obtain ⟨g, hg, hg0, hgK⟩ := exists_planeWindow ((tubeTheory S S).isSurfaceAt hK _ ⟨hsK, hsi⟩) hsK
    isOpen_interior hsi
  have hgh := (tubeTheory S S).isSurface_implant_handle hK hg hgK
  refine ⟨embeddedCls S S (implant g (curtain (curve S)) handle), fun {S' U e} he heU =>
    ⟨fun hU hes => ?_, fun hU hes => ?_⟩⟩
  · have hUc := hU.1.2.2.2.1
    rw [embeddedCls_comp hgh hU]
    refine embeddedCls_eq_of_boundaryIsotopic (hgh.stack hU)
      ((tubeTheory S S').isSurface_implant_handle hU he heU) ?_
    rw [stack_implant_left hg hUc]
    refine boundaryIsotopic_implant_handle hU (stack_subset hK.1.2.2.2.1 hUc)
      (boundaryIsotopic_stack_curtain_left hU.1 hU.2) (isWindow_half (by simp) hg) (fun q =>
        (half_one_mem_stack hUc (hg.range_subset ⟨q, rfl⟩)).trans (hgK q)) he heU (Or.inr rfl)
      ?_ hes
    refine ((isPreconnected_singleton (x := s)).prod (isPreconnected_Icc (a := (3 / 4 : ℝ))
      (b := 1))).subset_connectedComponentIn ⟨mem_singleton s, by norm_num, le_rfl⟩ ?_ ?_
    · rintro ⟨z, t⟩ ⟨rfl, ht⟩
      exact Or.inr ⟨hs, by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩
    · rw [Function.comp_apply, hg0]
      exact ⟨rfl, by norm_num [half], by norm_num [half]⟩
  · have hUc := hU.1.2.2.2.1
    rw [embeddedCls_comp hU hgh]
    refine embeddedCls_eq_of_boundaryIsotopic (hU.stack hgh)
      ((tubeTheory S' S).isSurface_implant_handle hU he heU) ?_
    rw [stack_implant_right hg hUc]
    refine boundaryIsotopic_implant_handle hU (stack_subset hUc hK.1.2.2.2.1)
      (boundaryIsotopic_stack_curtain_right hU.1 hU.2) (isWindow_half (by simp) hg) (fun q =>
        (half_zero_mem_stack hUc (hg.range_subset ⟨q, rfl⟩)).trans (hgK q)) he heU (Or.inl rfl)
      ?_ hes
    refine ((isPreconnected_singleton (x := s)).prod (isPreconnected_Icc (a := (0 : ℝ))
      (b := 1 / 4))).subset_connectedComponentIn ⟨mem_singleton s, le_rfl, by norm_num⟩ ?_ ?_
    · rintro ⟨z, t⟩ ⟨rfl, ht⟩
      exact Or.inl ⟨hs, by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩
    · rw [Function.comp_apply, hg0]
      exact ⟨rfl, by norm_num [half], by norm_num [half]⟩

end RefinedNotions.EmbeddedLocal

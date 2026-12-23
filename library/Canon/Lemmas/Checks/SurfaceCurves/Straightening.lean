/-
Disjoint simple closed curves of a closed surface are made smooth by a homeomorphism.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Checks.SurfaceCurves.EmbeddedCircle
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.Lemmas.MarkedSurface.Moves.EdgeArms
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing

/-!
# Straightening curves of a closed surface

A homeomorphism of a closed oriented surface carries given disjoint simple closed curves onto
smooth ones.  Each curve has an open annulus about it which is diffeomorphic to `Circle × ℝ`, and
there a homeomorphism with compact support carries it onto a level circle.

## Main statements

* `Checks.exists_homeomorph_level`: an essential simple closed curve of `Circle × ℝ` is carried
  onto a level circle by a homeomorphism with compact support.
* `Checks.exists_homeomorph_levels`: disjoint simple closed curves of a closed surface are carried
  onto level circles of smooth annuli.
* `Checks.exists_homeomorph_link`: they are carried onto the components of a smooth link.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology TopologicalSpace Surface

noncomputable section

namespace Checks

/-- An essential simple closed curve of the annulus `Circle × ℝ` is carried onto a level circle
by a homeomorphism with compact support. -/
theorem exists_homeomorph_level {C : Set (Circle × ℝ)} (hC : IsSimpleClosedCurve C)
    (hCd : ¬ BoundsDisk C) :
    ∃ (g : Circle × ℝ ≃ₜ Circle × ℝ) (r : ℝ) (A : Set (Circle × ℝ)), IsCompact A ∧
      (∀ q ∉ A, g q = q) ∧ g '' C = range fun z : Circle => (z, r) := by
  let p : Circle × ℝ ≃ₜ {z : ℂ // z ≠ 0} := Manifold3.StandardTorus.polar
  have hpC : IsSimpleClosedCurve (p '' C) := (isSimpleClosedCurve_image_homeomorph p C).2 hC
  have hpCd : ¬ BoundsDisk (p '' C) := fun h => hCd ((boundsDisk_image_homeomorph p C).1 h)
  set J : Set ℂ := Subtype.val '' (p '' C) with hJ
  have hJ₀ : Jordan.IsJordanCurve J := isJordanCurve_image_val hpC
  have h0 : (0 : ℂ) ∈ Jordan.inside J := zero_mem_inside_of_not_boundsDisk hpC hpCd
  -- a round circle about the curve
  obtain ⟨R, hR, hJR⟩ : ∃ R : ℝ, 0 < R ∧ J ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hJ₀.isCompact.isBounded.subset_ball (0 : ℂ)
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨K, -, -, hK1, A, hA, hAE, hfix⟩ := Jordan.isotopicIn_of_subset_inside (E := {z | z ≠ 0})
    hJ₀ (Jordan.isJordanCurve_sphere hR) (by rwa [Jordan.inside_sphere hR]) isOpen_ne
    fun z hz hz0 => hz.2 (hz0 ▸ h0)
  have hfix' : ∀ z ∉ A, (K 1).symm z = z := fun z hz => (K 1).symm_apply_eq.2 (hfix 1 z hz).symm
  have hA0 : (0 : ℂ) ∉ A := fun h => hAE h rfl
  let g : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} := (K 1).symm.subtype fun z => by
    rw [ne_eq, ne_eq, (K 1).symm_apply_eq, hfix 1 0 hA0]
  have hgS : g '' (p '' C) = {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = R} := by
    have h1 : Subtype.val '' (g '' (p '' C)) = sphere (0 : ℂ) R := by
      rw [image_image]
      show (fun x : {z : ℂ // z ≠ 0} => (K 1).symm x) '' (p '' C) = _
      rw [← image_image (fun z => (K 1).symm z) Subtype.val, ← hJ, ← hK1, image_image]
      simp
    ext x
    rw [← Subtype.val_injective.mem_set_image, h1, mem_sphere_zero_iff_norm]
    rfl
  refine ⟨p.trans (g.trans p.symm), Real.log R, p.symm '' (Subtype.val ⁻¹' A), ?_, fun q hq => ?_,
    ?_⟩
  · refine IsCompact.image ?_ p.symm.continuous
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hA
    · exact fun z hz => ⟨⟨z, hAE hz⟩, rfl⟩
  · have hq' : (p q : ℂ) ∉ A := fun h => hq ⟨p q, h, p.symm_apply_apply q⟩
    show p.symm (g (p q)) = q
    rw [show g (p q) = p q from Subtype.ext (hfix' _ hq'), p.symm_apply_apply]
  · have h1 : (p.trans (g.trans p.symm)) '' C = p.symm '' (g '' (p '' C)) := by
      rw [image_image, image_image]
      rfl
    rw [h1, hgS]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(p.symm x).1, Prod.ext rfl (congrArg Real.log (show ‖(x : ℂ)‖ = R from hx)).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨p (z, Real.log R), ?_, p.symm_apply_apply _⟩
      show ‖(Real.exp (Real.log R) : ℂ) * (z : ℂ)‖ = R
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.exp_log hR,
        Real.norm_of_nonneg hR.le]

/-- **Straightening curves of a closed surface.**  A homeomorphism of a closed oriented surface
carries disjoint simple closed curves onto level circles of smoothly embedded open annuli. -/
theorem exists_homeomorph_levels {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    [ChartedSpace H F] [IsManifold I ∞ F] [BoundarylessManifold I F]
    (o : Manifold.Orientation I F) {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : ∀ i j, i ≠ j → Disjoint (c i) (c j)) :
    ∃ (h : F ≃ₜ F) (U : Fin n → Opens F)
      (Ψ : ∀ i, (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), I⟯ U i) (r : Fin n → ℝ),
      ∀ i, h '' c i = range fun z : Circle => (Ψ i (z, r i) : F) := by
  choose γ hγ hγc using hc
  -- disjoint smooth annuli about the curves
  obtain ⟨G, hG, hcG, hGG⟩ := MarkedSurface.exists_isOpen_pairwise_disjoint_of_isCompact
    (K := c) (fun i => hγc i ▸ isCompact_range (hγ i).continuous) hd
  have hγG : ∀ i z, γ i z ∈ G i := fun i z => hcG i (hγc i ▸ mem_range_self z)
  have hann : ∀ i, ∃ (U : Opens F) (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), I⟯ U)
      (g : Circle × ℝ ≃ₜ Circle × ℝ) (r : ℝ) (A C : Set (Circle × ℝ)), (U : Set F) ⊆ G i ∧
      IsCompact A ∧ (∀ q ∉ A, g q = q) ∧ (fun q => (Ψ q : F)) '' C = c i ∧
      g '' C = range fun z : Circle => (z, r) := fun i => by
    let V : Opens F := ⟨G i, hG i⟩
    obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar (o.restrictOpens V)
      (γ₀ := ⟨fun z => ⟨γ i z, hγG i z⟩, (hγ i).continuous.subtype_mk _⟩)
      ((hγ i).codRestrict _ (hγG i))
    obtain ⟨U, Ψ, e, he⟩ := FiniteOrderSimple.exists_smooth_annulus_of_isOpenEmbedding o
      (V.isOpenEmbedding'.comp hb)
    set C : Set (Circle × ℝ) := e '' {q | q.2 = 0}
    have hC : IsSimpleClosedCurve C :=
      (isSimpleClosedCurve_image_homeomorph e _).2 (isSimpleClosedCurve_circle_prod_level 0)
    have hCd : ¬ BoundsDisk C := fun h => not_isContractibleCurve_circle_prod_level (0 : ℝ)
      ((boundsDisk_image_homeomorph e _).1 h).isContractibleCurve
    obtain ⟨g, r, A, hA, hgA, hgC⟩ := exists_homeomorph_level hC hCd
    refine ⟨U, Ψ, g, r, A, C, fun x hx => ?_, hA, hgA, ?_, hgC⟩
    · obtain ⟨q, hq⟩ := Ψ.surjective ⟨x, hx⟩
      have h1 := he (e.symm q)
      rw [e.apply_symm_apply, show Ψ q = ⟨x, hx⟩ from hq] at h1
      rw [show x = b (e.symm q) from h1]
      exact (b (e.symm q)).2
    · rw [image_image]
      simp only [he]
      rw [← hγc i]
      ext x
      constructor
      · rintro ⟨⟨z, t⟩, rfl : t = 0, rfl⟩
        exact ⟨z, (congrArg Subtype.val (hb0 z)).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), rfl, congrArg Subtype.val (hb0 z)⟩
  choose U Ψ g r A C hUG hA hgA hΨC hgC using hann
  -- one open embedding of the disjoint union of the annuli
  let j : Fin n × Circle × ℝ → F := fun q => Ψ q.1 q.2
  have hj : IsOpenEmbedding j := by
    have hi : ∀ i, IsOpenEmbedding fun q => (Ψ i q : F) := fun i =>
      (U i).isOpenEmbedding'.comp (Ψ i).toHomeomorph.isOpenEmbedding
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hi i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (hi i).isOpenMap)
    rintro ⟨i, q⟩ ⟨i', q'⟩ h
    obtain rfl : i = i' := by
      by_contra hne
      have h' : (Ψ i q : F) = Ψ i' q' := h
      exact (hGG i i' hne).le_bot ⟨hUG i (Ψ i q).2, h' ▸ hUG i' (Ψ i' q').2⟩
    exact Prod.ext rfl ((hi i).injective h)
  obtain ⟨f, hf⟩ := Manifold3.exists_homeomorph_extend hj (g := fun q => (q.1, g q.1 q.2))
    (A := ⋃ i, {i} ×ˢ A i)
    (continuous_prod_of_discrete_left.2 fun i => continuous_const.prodMk (g i).continuous)
    ⟨fun ⟨i, q⟩ ⟨i', q'⟩ h => by
      obtain rfl : i = i' := congrArg Prod.fst h
      exact Prod.ext rfl ((g i).injective (congrArg Prod.snd h)),
      fun ⟨i, q⟩ => ⟨(i, (g i).symm q), Prod.ext rfl ((g i).apply_symm_apply q)⟩⟩
    (isCompact_iUnion fun i => isCompact_singleton.prod (hA i))
    fun ⟨i, q⟩ hq => Prod.ext rfl (hgA i q fun h => hq (mem_iUnion.2 ⟨i, rfl, h⟩))
  refine ⟨f, U, Ψ, r, fun i => ?_⟩
  rw [← hΨC i, image_image]
  have h1 : ∀ q, f (Ψ i q) = Ψ i (g i q) := fun q => hf (i, q)
  simp only [h1]
  rw [← image_image (fun q => (Ψ i q : F)) (g i), hgC i, ← range_comp]
  rfl

/-- **Making curves smooth.**  A homeomorphism of a closed oriented surface carries disjoint simple
closed curves onto the components of a link of smooth curves. -/
theorem exists_homeomorph_link {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    [ChartedSpace H F] [IsManifold I ∞ F] [BoundarylessManifold I F]
    (o : Manifold.Orientation I F) {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : ∀ i j, i ≠ j → Disjoint (c i) (c j)) :
    ∃ (h : F ≃ₜ F) (L : Knot.Link I F n), ∀ i, range (L i) = h '' c i := by
  obtain ⟨h, U, Ψ, r, hΨ⟩ := exists_homeomorph_levels o hc hd
  refine ⟨h,
    { toFun := fun i t => Ψ i (Circle.exp t, r i)
      contMDiff' := fun i => (contMDiff_level (Ψ i) (r i)).comp contMDiff_circleExp
      periodic' := fun i => Circle.periodic_exp.comp fun z => (Ψ i (z, r i) : F)
      mfderiv_ne_zero' := fun i t => Manifold.mfderiv_comp_circleExp_ne_zero
        ((contMDiff_level (Ψ i) (r i)).mdifferentiableAt (by simp))
        (injective_mfderiv_level (Ψ i) (r i) _)
      injective' := fun i j s t hst => ?_ }, fun i => ?_⟩
  · obtain rfl : i = j := by
      by_contra hne
      have h1 := (disjoint_image_iff h.injective).2 (hd i j hne)
      rw [hΨ, hΨ] at h1
      exact h1.le_bot ⟨⟨Circle.exp s, rfl⟩, ⟨Circle.exp t, hst.symm⟩⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (congrArg Prod.fst ((Ψ i).injective (Subtype.ext hst)))
    exact ⟨rfl, m, by rw [hm, add_sub_cancel_left]⟩
  · rw [hΨ]
    exact Circle.exp_surjective.range_comp fun z => (Ψ i (z, r i) : F)

end Checks

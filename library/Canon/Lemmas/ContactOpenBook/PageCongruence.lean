/-
Positive stabilisation depends on the two pages alone, up to isotopy.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold3.OpenBook
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pages under isotopy

The relation `IsPositiveStabilisation B C` sees of each book only its page of angle zero and the
side to which the angle grows, so either book may be replaced by one whose page is isotopic to
its page with the side.  In particular a common stabilisation of two books may be chosen to be one
and the same book, and no fibration has to be recovered from its page.

A map that carries a page into another and keeps the sides sends no point off the binding to the
binding, as near a binding point the complement of the page is connected and meets both sides.

## Main results

* `Manifold3.OpenBook.notMem_binding_of_keepsSides`: interior points of a page stay interior.
* `Manifold3.OpenBook.IsIsotopic.exists_image_page`: isotopic books have isotopic pages.
* `Manifold3.OpenBook.IsPositiveStabilisation.of_image_page_left`,
  `Manifold3.OpenBook.IsPositiveStabilisation.of_image_page`: the two congruences.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.OpenBook

open IsPositiveStabilisation (KeepsSides)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The binding of an open book is closed. -/
theorem isClosed_binding (B : OpenBook o) : IsClosed B.binding.carrier :=
  letI := B.binding.t2Space
  isClosed_iUnion_of_finite fun i => (B.binding.isCompact_range i).isClosed

/-- The angle is continuous off the binding. -/
theorem continuousAt_proj (B : OpenBook o) {x : M} (hx : x ∉ B.binding.carrier) :
    ContinuousAt B.proj x :=
  (B.isOpenBook.1 x hx).1.continuousAt

/-- A homeomorphism that carries the page of `B` into that of `C` and keeps the sides sends the
points of the page of `B` off its binding off the binding of `C`. -/
theorem notMem_binding_of_keepsSides {B C : OpenBook o} {h : M ≃ₜ M}
    (hp : h '' B.page ⊆ C.page) (hs : KeepsSides B C h) {x : M} (hx : x ∉ B.binding.carrier)
    (hx1 : B.proj x = 1) : h x ∉ C.binding.carrier := by
  intro hc
  obtain ⟨i, t, ht⟩ : ∃ i t, C.binding i t = h x := by simpa [Knot.Link.carrier] using hc
  obtain ⟨T, -, hT⟩ := C.isOpenBook.2.2
  have hev : ∀ᶠ y in 𝓝 x, y ∉ B.binding.carrier ∧ 0 < (B.proj y).re ∧
      (0 < (B.proj y).im ↔ 0 < (C.proj (h y)).im) := by
    refine Eventually.and (B.isClosed_binding.isOpen_compl.mem_nhds hx)
      (Eventually.and ?_ (hs x hx hx1))
    exact (Complex.continuous_re.continuousAt.comp (B.continuousAt_proj hx)).eventually
      (lt_mem_nhds (show (0 : ℝ) < (B.proj x).re by simp [hx1]))
  have hc0 : ContinuousAt (fun p : ℝ × ℂ => h.symm (T i p)) (t, 0) :=
    (h.symm.continuous.comp (T.contMDiff i).continuous).continuousAt
  have hev' : ∀ᶠ p in 𝓝 (t, (0 : ℂ)), h.symm (T i p) ∉ B.binding.carrier ∧
      0 < (B.proj (h.symm (T i p))).re ∧
      (0 < (B.proj (h.symm (T i p))).im ↔ 0 < (C.proj (T i p)).im) := by
    have hx' : ∀ᶠ y in 𝓝 (h.symm (T i (t, 0))), y ∉ B.binding.carrier ∧ 0 < (B.proj y).re ∧
        (0 < (B.proj y).im ↔ 0 < (C.proj (h y)).im) := ?_
    refine (hc0.eventually hx').mono fun p hq => ?_
    · simpa using hq
    · rw [T.core, ht, h.symm_apply_apply]
      exact hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev'
  -- the punctured slab about the binding point, without the page
  set D : Set (ℝ × ℝ × ℝ) :=
    Ioo (t - δ) (t + δ) ×ˢ Ioo 0 δ ×ˢ Ioo 0 (2 * Real.pi) with hD
  set g : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (q.1, (q.2.1 : ℂ) * (Circle.exp q.2.2 : ℂ)) with hg
  set k : ℝ × ℝ × ℝ → M := fun q => h.symm (T i (g q)) with hk
  have hgD : ∀ q ∈ D, g q ∈ Metric.ball (t, (0 : ℂ)) δ := fun q hq => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.2.1.1, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1.2⟩
  have hne : ∀ q ∈ D, (g q).2 ≠ 0 := fun q hq =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hq.2.1.1.ne') (Circle.coe_ne_zero _)
  have hang : ∀ q ∈ D, C.proj (h (k q)) = (Circle.exp q.2.2 : ℂ) := fun q hq => by
    rw [hk, h.apply_symm_apply, hT i _ _ (hne q hq)]
    simp [hg, abs_of_pos hq.2.1.1, (Complex.ofReal_ne_zero.2 hq.2.1.1.ne')]
  have hoff : ∀ q ∈ D, h (k q) ∉ C.page := fun q hq => by
    rintro (hb | h1)
    · obtain ⟨j, u, hu⟩ : ∃ j u, C.binding j u = T i (g q) := by
        simpa [Knot.Link.carrier, hk] using hb
      rw [← T.core] at hu
      exact hne q hq (T.injective hu).2.1.symm
    · rw [mem_ofPred_eq, hang q hq, Circle.coe_eq_one, Circle.exp_eq_one] at h1
      obtain ⟨m, hm⟩ := h1
      have h2 := hq.2.2
      rw [hm, mem_Ioo] at h2
      rcases le_or_gt m 0 with hm0 | hm0
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        nlinarith [Real.two_pi_pos]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith [Real.two_pi_pos]
  have him : ∀ q ∈ D, (B.proj (k q)).im ≠ 0 := fun q hq h0 => by
    obtain ⟨hb, hre, -⟩ := hball _ (hgD q hq)
    refine hoff q hq (hp (mem_image_of_mem h (Or.inr ?_)))
    have h1 := (B.isOpenBook.1 _ hb).2.1
    rw [Complex.norm_eq_sqrt_sq_add_sq, h0] at h1
    simp [Real.sqrt_sq hre.le] at h1
    exact Complex.ext (by simpa using h1) (by simpa using h0)
  have hkc : ContinuousOn (fun q => (B.proj (k q)).im) D := fun q hq => by
    have hkq : ContinuousAt k q := (h.symm.continuous.comp ((T.contMDiff i).continuous.comp
      (continuous_fst.prodMk ((Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_snd)).mul (continuous_subtype_val.comp
          (Circle.exp.continuous.comp (continuous_snd.comp continuous_snd))))))).continuousAt
    exact (Complex.continuous_im.continuousAt.comp
      (ContinuousAt.comp (g := B.proj) (f := k)
        (B.continuousAt_proj (hball _ (hgD q hq)).1) hkq)).continuousWithinAt
  have hπ := Real.pi_pos
  have ha : ((t, δ / 2, Real.pi / 2) : ℝ × ℝ × ℝ) ∈ D :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hb : ((t, δ / 2, 3 * Real.pi / 2) : ℝ × ℝ × ℝ) ∈ D :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsign : ∀ q ∈ D, (0 < (B.proj (k q)).im ↔ 0 < Real.sin q.2.2) := fun q hq => by
    have h3 := (hball _ (hgD q hq)).2.2
    have h4 := congrArg Complex.im (hang q hq)
    rw [hk, h.apply_symm_apply] at h4
    rw [h4] at h3
    simpa [hk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using h3
  have hpos : 0 < (B.proj (k (t, δ / 2, Real.pi / 2))).im := (hsign _ ha).2 (by simp)
  have hneg : (B.proj (k (t, δ / 2, 3 * Real.pi / 2))).im < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h0 => ?_) (him _ hb)
    have h5 := (hsign _ hb).1 h0
    rw [show (t, δ / 2, 3 * Real.pi / 2).2.2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two] at h5
    linarith
  have hconn : IsPreconnected D :=
    isPreconnected_Ioo.prod (isPreconnected_Ioo.prod isPreconnected_Ioo)
  obtain ⟨q, hq, hq0⟩ := hconn.intermediate_value hb ha hkc ⟨hneg.le, hpos.le⟩
  exact him q hq hq0

/-- Maps that carry page into page and keep the sides compose. -/
theorem IsPositiveStabilisation.KeepsSides.trans {B C C' : OpenBook o} {h : M ≃ₜ M} {g : M → M}
    (hs : KeepsSides B C h) (hp : h '' B.page ⊆ C.page) (hs' : KeepsSides C C' g) :
    KeepsSides B C' (g ∘ h) := fun x hx hx1 => by
  have hn := notMem_binding_of_keepsSides hp hs hx hx1
  have h1 : C.proj (h x) = 1 := (hp (mem_image_of_mem h (Or.inr hx1))).resolve_left hn
  exact ((hs x hx hx1).and ((h.continuous.tendsto x).eventually (hs' (h x) hn h1))).mono
    fun y hy => hy.1.trans hy.2

/-- Isotopic open books have pages of angle zero that an isotopy carries to one another, keeping
the sides. -/
theorem IsIsotopic.exists_image_page {B B' : OpenBook o} (hi : B.IsIsotopic B') :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      ψ 1 '' B.page = B'.page ∧ KeepsSides B B' (ψ 1) := by
  obtain ⟨ψ, hψ, hbind, hproj⟩ := hi
  refine ⟨ψ, hψ, ?_, fun x hx _ => ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ : ∃ x, ψ 1 x = y := (ψ 1).surjective y
    have hinj : Function.Injective (ψ 1 : M → M) := (ψ 1).injective
    rw [hinj.mem_set_image]
    show x ∈ B.binding.carrier ∪ _ ↔ ψ 1 x ∈ B'.binding.carrier ∪ _
    rw [← hbind, mem_union, mem_union, hinj.mem_set_image]
    refine or_congr_right' fun hx => ?_
    simp [hproj x hx]
  · filter_upwards [B.isClosed_binding.isOpen_compl.mem_nhds hx] with y hy
    rw [hproj y hy]

namespace IsPositiveStabilisation

/-- The first book of a positive stabilisation may be replaced by any book whose page is carried
to its page, with the side, by an isotopy by homeomorphisms. -/
theorem of_image_page_left {B B' C : OpenBook o} (hst : B.IsPositiveStabilisation C)
    {χ : ℝ → M ≃ₜ M} (hχ : Continuous fun p : ℝ × M => χ p.1 p.2)
    (hχ0 : χ 0 = Homeomorph.refl M) (hp : χ 1 '' B'.page = B.page)
    (hs : KeepsSides B' B (χ 1)) : B'.IsPositiveStabilisation C := by
  obtain ⟨ψ, Φ, hψ, hψ0, hΦo, hΦs, hΦp, hside, h1, h2, h3, h4⟩ := hst
  have himg : ((χ 1).trans (ψ 1)) '' B'.page = ψ 1 '' B.page := by
    rw [show ⇑((χ 1).trans (ψ 1)) = ψ 1 ∘ χ 1 from rfl, image_comp, hp]
  refine ⟨fun t => (χ t).trans (ψ t), Φ, hψ.comp (continuous_fst.prodMk hχ), ?_, hΦo, hΦs, hΦp,
    hs.trans hp.subset hside, ?_⟩
  · simp only [hχ0, hψ0]
    rfl
  · dsimp only
    rw [himg]
    exact ⟨h1, h2, h3, h4⟩

/-- The second book of a positive stabilisation may be replaced by any book to whose page an
isotopy carries its page, with the side. -/
theorem of_image_page {B C C' : OpenBook o} (hst : B.IsPositiveStabilisation C)
    {χ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hχ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) χ)
    (hp : χ 1 '' C.page = C'.page) (hs : KeepsSides C C' (χ 1)) :
    B.IsPositiveStabilisation C' := by
  obtain ⟨ψ, Φ, hψ, hψ0, hΦo, hΦs, hΦp, hside, h1, h2, h3, h4⟩ := hst
  set e : M ≃ₜ M := (χ 1).toHomeomorph
  have himg : ((ψ 1).trans e) '' B.page = e '' (ψ 1 '' B.page) := by
    rw [show ⇑((ψ 1).trans e) = e ∘ ψ 1 from rfl, image_comp]
  refine ⟨fun t => (ψ t).trans (χ t).toHomeomorph, e ∘ Φ,
    hχ.1.continuous.comp (continuous_fst.prodMk hψ), ?_, e.isOpenEmbedding.comp hΦo,
    (χ 1).contMDiff.comp hΦs, ?_, hside.trans ?_ hs, ?_⟩
  · simp only [hψ0, hχ.2.1]
    rfl
  · exact (o.preserves_of_diffeomorph_family χ hχ.1 hχ.2.1 1).comp hΦp
      ((χ 1).contMDiff.mdifferentiable (by simp)) (hΦs.mdifferentiable (by simp))
  · rw [h1]
    exact subset_union_left
  · dsimp only
    rw [himg, image_comp, image_comp, image_comp]
    refine ⟨?_, ?_, image_mono h3, ?_⟩
    · rw [← hp, h1, ← image_union]
      rfl
    · rw [← image_inter e.injective, h2]
    · rw [preimage_comp, preimage_image_eq _ e.injective]
      exact h4

end IsPositiveStabilisation

end Manifold3.OpenBook

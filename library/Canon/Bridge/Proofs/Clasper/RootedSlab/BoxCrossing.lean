/-
Boxes crossed in vertical lines, and surgeries inside them read as plugged tangles, towards
Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.Model.End
import Canon.Bridge.Proofs.Clasper.RootedSlab.PictureExists
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Lemmas.Tangle.GraphVelocity
import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement

/-!
# Surgeries inside a box

A tangle which meets the product of an interval of heights and of an embedded plane in vertical
lines crosses a box there in straight slots.  A map supported in the box which carries the slots
onto the strands of a tangle of the box makes the tangle with that one plugged in.  In particular
two surgeries realised within columns, one in the upper and one in the lower half of the box,
make the stack of their pictures, plugged in.

## Main results

* `Canon.SlabTangle.Crosses.image_plug_of_carried`
* `Canon.SlabTangle.Crosses.image_plug_stackOn_of_carried`
* `Clasper.RootedSlab.exists_boxChart`: the box.
* `Clasper.RootedSlab.carried_of_isPicture`: a picture carried by an embedding.
* `Clasper.RootedSlab.isIsotopic_plug_stackOn_of_isPicture`: two pictures in one box.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SlabTangle.Crosses

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m n h : ℕ} {e : V → V} {Γ : SlabTangle n h} {X Y : SlabTangle m 0}

/-- A segment of the straight tangle in the column of the box is the slot. -/
theorem column_straight (p : Fin m) {z : ℝ} :
    columnMap m ((SlabTangle.straight m 0).toFun p ((z + 1) / 3)) = slotLine p z := by
  rw [straight_toFun, columnMap_vertical]
  ring_nf

/-- **A map of the box makes a plugged tangle.**  If `g` is the identity outside the column of
the box and carries its slots onto the strands of `X`, then the arcs of `Γ` with `X` plugged in
are the images under `g` of those of `Γ`. -/
theorem image_plug_of_carried (hc : Crosses e (∅ : Finset (Fin m)) Γ) {g : V → V}
    (hg : ∀ x, x ∉ (e ∘ columnMap m) '' {y | y 2 ∈ Icc (0 : ℝ) 1} → g x = x)
    (hX : ∀ p, (e ∘ columnMap m) '' (X.toFun p '' Icc 0 1) =
      g '' ((e ∘ columnMap m) '' ((SlabTangle.straight m 0).toFun p '' Icc 0 1))) (i : Fin n) :
    (hc.plug X).toFun i '' Icc 0 1 = g '' (Γ.toFun i '' Icc 0 1) := by
  have hfix : ∀ y, y ∉ e '' slotBox m → g y = y := fun y hy => hg y fun ⟨x, hx, hxy⟩ =>
    hy ⟨_, columnMap_mem_slotBox hx, hxy⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rcases hc.replace_cases (plugArcs X) (i := i) ht with ⟨p, -, z, hz, hΓ, hy⟩ | ⟨hb, hy⟩
    · have hz3 : (z + 1) / 3 ∈ Icc (0 : ℝ) 1 := div_three_mem_Icc.2 hz
      obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, hgs⟩ := (hX p).subset
        ⟨_, ⟨_, hz3, rfl⟩, rfl⟩
      obtain ⟨t', ht', hte⟩ := hc.mem_of_slot_mem (z' := 3 * s - 1) hz
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨t, ht, hΓ⟩
      refine ⟨_, ⟨t', ht', hte⟩, ?_⟩
      rw [plug_toFun, hy]
      refine Eq.trans ?_ hgs
      rw [comp_apply, ← column_straight p]
      ring_nf
    · rw [plug_toFun, hy]
      exact ⟨_, mem_image_of_mem _ ht, hfix _ hb⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases hc.replace_cases (plugArcs X) (i := i) ht with ⟨p, -, z, hz, hΓ, hy⟩ | ⟨hb, hy⟩
    · have hz3 : (z + 1) / 3 ∈ Icc (0 : ℝ) 1 := div_three_mem_Icc.2 hz
      obtain ⟨_, ⟨s, hs, rfl⟩, hgs⟩ := (hX p).superset
        ⟨_, ⟨_, ⟨_, hz3, rfl⟩, rfl⟩, rfl⟩
      have hs' : 3 * s - 1 ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨t', ht', hte⟩ := hc.mem_of_slot_mem hz hs' ⟨t, ht, hΓ⟩
      refine ⟨t', ht', ?_⟩
      rw [plug_toFun, hte, hc.replaceSlots_slot _ p hs', plugArcs, hΓ, ← column_straight p]
      rw [comp_apply, comp_apply] at hgs
      rw [← hgs]
      ring_nf
    · rw [hfix _ hb]
      exact ⟨t, ht, by rw [plug_toFun, hy]⟩

/-- **Maps of the two halves of the box make a plugged stack.**  Here `gX` is supported in the
upper half and `gY` in the lower one. -/
theorem image_plug_stackOn_of_carried (hc : Crosses e (∅ : Finset (Fin m)) Γ)
    {gX gY : V → V}
    (hgX : ∀ x, x ∉ (e ∘ columnMap m ∘ heightMap (1 / 2) (1 / 2) (by norm_num)) ''
      {y | y 2 ∈ Ioo (0 : ℝ) 1} → gX x = x)
    (hgY : ∀ x, x ∉ (e ∘ columnMap m ∘ heightMap (1 / 2) 0 (by norm_num)) ''
      {y | y 2 ∈ Ioo (0 : ℝ) 1} → gY x = x)
    (hX : ∀ p, (e ∘ columnMap m ∘ heightMap (1 / 2) (1 / 2) (by norm_num)) ''
        (X.toFun p '' Icc 0 1) =
      gX '' ((e ∘ columnMap m ∘ heightMap (1 / 2) (1 / 2) (by norm_num)) ''
        ((SlabTangle.straight m 0).toFun p '' Icc 0 1)))
    (hY : ∀ p, (e ∘ columnMap m ∘ heightMap (1 / 2) 0 (by norm_num)) ''
        (Y.toFun p '' Icc 0 1) =
      gY '' ((e ∘ columnMap m ∘ heightMap (1 / 2) 0 (by norm_num)) ''
        ((SlabTangle.straight m 0).toFun p '' Icc 0 1))) (i : Fin n) :
    (hc.plug (X.stackOn Y)).toFun i '' Icc 0 1 = gX '' (gY '' (Γ.toFun i '' Icc 0 1)) := by
  set U : V → V := ⇑(heightMap (1 / 2) (1 / 2) (by norm_num)) with hU
  set D : V → V := ⇑(heightMap (1 / 2) 0 (by norm_num)) with hD
  have hU2 : ∀ y : V, U y 2 = 1 / 2 * y 2 + 1 / 2 := fun y => by
    simp [hU, heightMap_apply]
  have hD2 : ∀ y : V, D y 2 = 1 / 2 * y 2 + 0 := fun y => by
    simp [hD, heightMap_apply]
  have hinj : Injective (e ∘ columnMap m) := hc.injective.comp columnMap_injective
  -- the lower map fixes the upper half, and the upper map the lower half
  have hYup : ∀ y : V, 1 / 2 ≤ y 2 → gY (e (columnMap m y)) = e (columnMap m y) :=
    fun y hy => hgY _ fun ⟨w, hw, hwy⟩ => by
      have h2 := hinj hwy
      rw [← h2, hD2] at hy
      linarith [hw.2]
  have hXdn : ∀ y : V, y 2 ≤ 1 / 2 → gX (e (columnMap m y)) = e (columnMap m y) :=
    fun y hy => hgX _ fun ⟨w, hw, hwy⟩ => by
      have h2 := hinj hwy
      rw [← h2, hU2] at hy
      linarith [hw.1]
  rw [← image_comp]
  refine hc.image_plug_of_carried (g := gX ∘ gY) (fun x hx => ?_) (fun p => ?_) i
  · rw [comp_apply, hgY x fun ⟨w, hw, hwx⟩ => hx ⟨D w, ?_, hwx⟩,
      hgX x fun ⟨w, hw, hwx⟩ => hx ⟨U w, ?_, hwx⟩]
    · show U w 2 ∈ Icc (0 : ℝ) 1
      rw [hU2]
      constructor <;> linarith [hw.1, hw.2]
    · show D w 2 ∈ Icc (0 : ℝ) 1
      rw [hD2]
      constructor <;> linarith [hw.1, hw.2]
  · have hs : (SlabTangle.straight m 0).toFun p '' Icc 0 1 =
        U '' ((SlabTangle.straight m 0).toFun p '' Icc 0 1) ∪
          D '' ((SlabTangle.straight m 0).toFun p '' Icc 0 1) := by
      simp only [hU, hD, image_image, straight_toFun]
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases le_total t (1 / 2) with h | h
        · refine Or.inr ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
          ext j; fin_cases j <;> simp [heightMap_apply]
        · refine Or.inl ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
          ext j; fin_cases j <;> simp [heightMap_apply]
          ring
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · refine ⟨1 / 2 * t + 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          ext j; fin_cases j <;> simp [heightMap_apply]
        · refine ⟨1 / 2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          ext j; fin_cases j <;> simp [heightMap_apply]
    rw [image_stackOn, image_union]
    conv_rhs => rw [hs, image_union, image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · refine ((image_comp _ U _).symm.trans (hX p)).trans ?_
      rw [← image_comp _ U, image_comp gX gY]
      refine congrArg (fun A => gX '' A) ?_
      rw [comp_assoc]
      refine ((image_congr ?_).trans (image_id' _)).symm
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact hYup (U _) (by rw [hU2]; simp; linarith [ht.1])
    · have h1 : (gX ∘ gY) '' ((e ∘ columnMap m) '' (D '' ((SlabTangle.straight m 0).toFun p ''
          Icc 0 1))) = gX '' ((e ∘ columnMap m) '' (D '' (Y.toFun p '' Icc 0 1))) := by
        rw [image_comp gX gY, ← image_comp _ D, ← image_comp _ D, comp_assoc, hY p]
      refine Eq.trans ?_ h1.symm
      rw [← image_comp _ D]
      refine ((image_congr ?_).trans (image_id' _)).symm
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact hXdn (D _) (by rw [hD2]; linarith [(Y.toFun_two_mem_Icc p ht).2])

end Canon.SlabTangle.Crosses

namespace Clasper.RootedSlab

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The Jacobians of a diffeomorphism and of its inverse multiply to one. -/
theorem det_fderiv_symm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (x : E) :
    (fderiv ℝ φ.symm (φ x)).det * (fderiv ℝ φ x).det = 1 := by
  have h1 := fderiv_comp x (φ.symm.contMDiff.contDiff.differentiable (by simp) (φ x))
    (φ.contMDiff.contDiff.differentiable (by simp) x)
  rw [show (φ.symm ∘ φ) = id from funext φ.symm_apply_apply, fderiv_id] at h1
  have h2 := congrArg ContinuousLinearMap.det h1
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id, LinearMap.det_comp] at h2
  exact h2.symm

/-- The inverse of a product chart preserves the orientation. -/
theorem ProductChart.pos_symm (Θ : ProductChart) (r : ℝ) (ζ : ℂ) :
    0 < deriv Θ.height.symm r * (fderiv ℝ Θ.plane.symm ζ).det := by
  have h1 := det_fderiv_symm_mul Θ.plane (Θ.plane.symm ζ)
  have h2 := det_fderiv_symm_mul Θ.height (Θ.height.symm r)
  rw [Θ.plane.apply_symm_apply] at h1
  rw [Θ.height.apply_symm_apply, ContinuousLinearMap.det, ContinuousLinearMap.det,
    LinearMap.det_ring, LinearMap.det_ring] at h2
  simp only [ContinuousLinearMap.coe_coe, fderiv_apply_one_eq_deriv] at h2
  nlinarith [Θ.pos (Θ.plane.symm ζ) (Θ.height.symm r),
    (show (fderiv ℝ Θ.plane (Θ.plane.symm ζ)).det =
      LinearMap.det (fderiv ℝ Θ.plane (Θ.plane.symm ζ) : ℂ →ₗ[ℝ] ℂ) from rfl)]

/-- An increasing smooth map has on each bounded interval an increasing smooth inverse defined
on the whole line. -/
theorem exists_leftInverse_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t)
    (R : ℝ) : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, 0 < deriv u t) ∧
      ∀ t ∈ Icc (-R) R, u (f t) = t := by
  obtain ⟨G, hG, hGs⟩ := exists_leftInverse_of_deriv_pos hf hd
  have hm := strictMono_of_deriv_pos hd
  have hr : -|R| ≤ |R| := by linarith [abs_nonneg R]
  obtain ⟨c, hc, hcd, hcr, hcf⟩ := Canon.SlabTangle.exists_interval_squeeze
    (hm (show -|R| - 1 < -|R| by linarith)) (hm.monotone hr)
    (hm (show |R| < |R| + 1 by linarith))
  have hmem : ∀ t, ∃ x, f x = c t := fun t => by
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -|R| - 1 ≤ |R| + 1)
      hf.continuous.continuousOn (Ioo_subset_Icc_self (hcr t))
    exact ⟨x, hx⟩
  refine ⟨G ∘ c, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hx⟩ := hmem t
    exact (hx ▸ hGs x : ContDiffAt ℝ ∞ G (c t)).comp t hc.contDiffAt
  · obtain ⟨x, hx⟩ := hmem t
    have h1 := ((hGs x).differentiableAt (by simp)).hasDerivAt.comp x
      (hf.differentiable (by simp) x).hasDerivAt
    rw [show G ∘ f = id from funext hG] at h1
    have h2 : deriv G (f x) * deriv f x = 1 := h1.unique (hasDerivAt_id x)
    have hd' := ((hGs x).differentiableAt (by simp)).hasDerivAt
    rw [hx] at hd' h2
    rw [(hd'.comp t (hc.differentiable (by simp) t).hasDerivAt).deriv]
    refine mul_pos ?_ (hcd t)
    nlinarith [hd x]
  · rw [comp_apply, hcf _ ⟨hm.monotone ?_, hm.monotone ?_⟩, hG]
    · linarith [ht.1, le_abs_self R]
    · exact ht.2.trans (le_abs_self R)

open Canon.SlabTangle ModelBridge in
/-- **A box crossed in straight slots.**  Let a tangle meet the product of the heights
`η '' Icc 0 1`, inside the slab of the chart `Θ`, and of the plane embedded by `s` exactly in the
vertical lines over the points `s (φ (i + 1, 0))`.  Then it crosses a box in straight slots whose
column is read in `Θ` as `(η, s ∘ φ)` over any bounded set of the plane. -/
theorem exists_boxChart (Θ : ProductChart) {n m : ℕ} {Γ : Canon.SlabTangle n 0}
    (η : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {s : ℂ → ℂ}
    (hs : ContDiff ℝ ∞ s) (hsi : Injective s)
    (hpos : ∀ ζ z, 0 < deriv η z * (fderiv ℝ φ ζ).det) (hs' : ∀ ζ, 0 < (fderiv ℝ s ζ).det)
    (hη : η '' Icc 0 1 ⊆ Θ.height '' Ioo 0 1)
    (hmeet : Θ.map '' Γ.image ∩ (η '' Icc 0 1) ×ˢ range s =
      (η '' Icc 0 1) ×ˢ range fun p : Fin m => s (φ ⟨(p : ℝ) + 1, 0⟩))
    {D : Set ℂ} (hD : Bornology.IsBounded D) :
    ∃ e : V → V, Crosses e (∅ : Finset (Fin m)) Γ ∧
      ∀ x : V, φ ⟨x 0, x 1⟩ ∈ D →
        Θ.map (e (columnMap m x)) = (η (x 2), s (φ ⟨x 0, x 1⟩)) := by
  obtain ⟨R, hR⟩ :=
    ((hD.isCompact_closure.image φ.symm.continuous).isBounded.union
      (finite_range fun p : Fin m => (⟨(p : ℝ) + 1, 0⟩ : ℂ)).isBounded).exists_norm_le
  set Q := max R 0
  obtain ⟨hX, hY, hXd, hYd, -, -, hXp, hY0⟩ := column_spec m
  obtain ⟨uX, huX, huXd, huXe⟩ := exists_leftInverse_Icc hX hXd Q
  obtain ⟨uY, huY, huYd, huYe⟩ := exists_leftInverse_Icc hY hYd Q
  have hfoot : ∀ p : Fin m, uX ((p : ℝ) + 1) = (p : ℝ) + 1 := fun p => by
    have h := (Complex.abs_re_le_norm _).trans
      ((hR _ (Or.inr (mem_range_self p))).trans (le_max_left R 0))
    have h2 := huXe ((p : ℝ) + 1) (abs_le.1 h)
    rwa [hXp] at h2
  have hfoot0 : uY 0 = 0 := by
    have h2 := huYe 0 ⟨by simp [Q], le_max_right _ _⟩
    rwa [hY0] at h2
  -- the map of the box in the coordinates height and plane
  set H : ℝ → ℝ := fun z => Θ.height.symm (η ((z + 1) / 3)) with hH
  set U : ℂ → ℂ := fun w => Complex.equivRealProdCLM.symm (uX w.re, uY w.im) with hU
  set Φ : ℂ → ℂ := fun w => Θ.plane.symm (s (φ (U w))) with hΦ
  have hUs : ContDiff ℝ ∞ U := Complex.equivRealProdCLM.symm.contDiff.comp
    ((huX.comp Complex.reCLM.contDiff).prodMk (huY.comp Complex.imCLM.contDiff))
  have hUd : ∀ w, 0 < (fderiv ℝ U w).det := fun w => by
    have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp w
      (((huX.differentiable (by simp) w.re).hasDerivAt.hasFDerivAt.prodMap (w.re, w.im)
        (huY.differentiable (by simp) w.im).hasDerivAt.hasFDerivAt).comp w
        Complex.equivRealProdCLM.hasFDerivAt)
    rw [show U = Complex.equivRealProdCLM.symm ∘ Prod.map uX uY ∘ Complex.equivRealProdCLM
      from rfl, h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp]
    refine lt_of_lt_of_eq ?_ (LinearMap.det_conj _ Complex.equivRealProdCLM.symm.toLinearEquiv).symm
    rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, LinearMap.det_ring,
      LinearMap.det_ring]
    simpa using mul_pos (huXd w.re) (huYd w.im)
  have hHs : ContDiff ℝ ∞ H := Θ.height.symm.contMDiff.contDiff.comp
    (η.contMDiff.contDiff.comp ((contDiff_id.add contDiff_const).div_const 3))
  have hΦs : ContDiff ℝ ∞ Φ := Θ.plane.symm.contMDiff.contDiff.comp
    (hs.comp (φ.contMDiff.contDiff.comp hUs))
  have hHi : Injective H := fun a b h => by
    have := η.injective (Θ.height.symm.injective h)
    linarith
  have hUi : Injective U := fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Complex.equivRealProdCLM.symm.injective h)
    exact Complex.ext ((strictMono_of_deriv_pos huXd).injective h1)
      ((strictMono_of_deriv_pos huYd).injective h2)
  have hΦi : Injective Φ := Θ.plane.symm.injective.comp (hsi.comp (φ.injective.comp hUi))
  set e : V → V := planeChart.symm ∘ Prod.map H Φ ∘ planeChart with he
  have hes : ContDiff ℝ ∞ e := planeChart.symm.contDiff.comp
    ((hHs.prodMap hΦs).comp planeChart.contDiff)
  have hei : Injective e :=
    planeChart.symm.injective.comp ((hHi.prodMap hΦi).comp planeChart.injective)
  have hed : ∀ x, 0 < LinearMap.det (fderiv ℝ e x).toLinearMap := fun x => by
    have hd := (hHs.differentiable (by simp) (planeChart x).1).hasDerivAt.hasFDerivAt.prodMap
      (planeChart x) (hΦs.differentiable (by simp) (planeChart x).2).hasFDerivAt
    have h := planeChart.symm.hasFDerivAt.comp x (hd.comp x planeChart.hasFDerivAt)
    rw [show e = planeChart.symm ∘ Prod.map H Φ ∘ planeChart from rfl, h.fderiv,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
    refine lt_of_lt_of_eq ?_ (LinearMap.det_conj _ planeChart.symm.toLinearEquiv).symm
    rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, LinearMap.det_ring]
    set z := (planeChart x).1
    set w := (planeChart x).2
    have hη' := η.contMDiff.contDiff.differentiable (n := ∞) (by simp) ((z + 1) / 3)
    have hH' : deriv H z =
        deriv Θ.height.symm (η ((z + 1) / 3)) * (deriv η ((z + 1) / 3) * (1 / 3)) :=
      ((Θ.height.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt.comp z
        (hη'.hasDerivAt.comp z (((hasDerivAt_id' z).add_const 1).div_const 3))).deriv
    have hΦ' : (fderiv ℝ Φ w).det = (fderiv ℝ Θ.plane.symm (s (φ (U w)))).det *
        ((fderiv ℝ s (φ (U w))).det * ((fderiv ℝ φ (U w)).det * (fderiv ℝ U w).det)) := by
      have h1 := (Θ.plane.symm.contMDiff.contDiff.differentiable (n := ∞) (by simp)
        (s (φ (U w)))).hasFDerivAt.comp w ((hs.differentiable (by simp) _).hasFDerivAt.comp w
        ((φ.contMDiff.contDiff.differentiable (n := ∞) (by simp) _).hasFDerivAt.comp w
          (hUs.differentiable (by simp) w).hasFDerivAt))
      rw [show Φ = Θ.plane.symm ∘ s ∘ φ ∘ U from rfl, h1.fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, comp_apply]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [← ContinuousLinearMap.det, hH', hΦ']
    have h1 := mul_pos (mul_pos (mul_pos (Θ.pos_symm (η ((z + 1) / 3)) (s (φ (U w))))
      (hpos (U w) ((z + 1) / 3))) (mul_pos (hs' (φ (U w))) (hUd w)))
      (show (0 : ℝ) < 1 / 3 by norm_num)
    exact lt_of_lt_of_eq h1 (by ring)
  have hmap : ∀ y : V, Θ.map (e y) =
      (η ((y 2 + 1) / 3), s (φ (U ⟨y 0, y 1⟩))) := fun y => by
    have h : planeChart (e y) = Prod.map H Φ (planeChart y) := planeChart.apply_symm_apply _
    rw [planeChart_apply, planeChart_apply, Prod.map_apply, Prod.mk.injEq] at h
    rw [ProductChart.map, h.1, h.2]
    simp [hH, hΦ]
  have hslot : ∀ (p : Fin m) (z : ℝ), Θ.map (e (slotLine p z)) =
      (η ((z + 1) / 3), s (φ ⟨(p : ℝ) + 1, 0⟩)) := fun p z => by
    rw [hmap, slotLine_eq]
    refine Prod.ext (by simp) (congrArg (fun a => s (φ a)) (Complex.ext ?_ ?_)) <;>
      simp [hU, hfoot, hfoot0, Complex.equivRealProdCLM_symm_apply]
  refine ⟨e, ⟨Canon.isPositiveEmbedding_of_det_fderiv_pos hes hei hed, fun y hy => ?_, ?_, ?_⟩,
    fun x hx => ?_⟩
  · obtain ⟨z, hz, hzy⟩ := hη ⟨(y 2 + 1) / 3, div_three_mem_Icc.2 hy.2.2, rfl⟩
    rwa [← Θ.height.injective (hzy.trans (congrArg Prod.fst (hmap y)).symm)]
  · simp [Canon.fixedLines]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hΓ, y, hy, rfl⟩
      have hmem : Θ.map (e y) ∈ Θ.map '' Γ.image ∩ (η '' Icc 0 1) ×ˢ range s := by
        refine ⟨mem_image_of_mem _ hΓ, ?_⟩
        rw [hmap]
        exact ⟨mem_image_of_mem _ (div_three_mem_Icc.2 hy.2.2), mem_range_self _⟩
      rw [hmeet, hmap] at hmem
      obtain ⟨-, p, hp⟩ := hmem
      refine mem_image_of_mem _ (mem_iUnion₂.2 ⟨p, by simp, y 2, hy.2.2, ?_⟩)
      have h2 : (⟨y 0, y 1⟩ : ℂ) = ⟨(p : ℝ) + 1, 0⟩ := hUi ((φ.injective (hsi hp)).symm.trans
        (Complex.ext (by simp [hU, hfoot, Complex.equivRealProdCLM_symm_apply])
          (by simp [hU, hfoot0, Complex.equivRealProdCLM_symm_apply])))
      obtain ⟨h0, h1⟩ := Complex.ext_iff.1 h2
      rw [Canon.BraidWord.strand_nil]
      ext j
      fin_cases j <;> simp at h0 h1 ⊢ <;> simp [h0, h1]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, -, z, hz, rfl⟩ := mem_iUnion₂.1 hx
      refine ⟨?_, mem_image_of_mem _ (slotLine_mem_slotBox p hz)⟩
      have hmem : Θ.map (e (slotLine p z)) ∈ Θ.map '' Γ.image ∩ (η '' Icc 0 1) ×ˢ range s := by
        rw [hmeet, hslot]
        exact ⟨mem_image_of_mem _ (div_three_mem_Icc.2 hz), mem_range_self p⟩
      exact Θ.map_injective.mem_set_image.1 hmem.1
  · have hQ := (hR _ (Or.inl ⟨_, subset_closure hx, φ.symm_apply_apply _⟩)).trans
      (le_max_left R 0)
    rw [hmap]
    refine Prod.ext (by simp [columnMap]) (congrArg (fun a => s (φ a)) (Complex.ext ?_ ?_))
    · have h := huXe (x 0) (abs_le.1 ((Complex.abs_re_le_norm _).trans hQ))
      simpa [hU, columnMap, Complex.equivRealProdCLM_symm_apply] using h
    · have h := huYe (x 1) (abs_le.1 ((Complex.abs_im_le_norm _).trans hQ))
      simpa [hU, columnMap, Complex.equivRealProdCLM_symm_apply] using h

variable {ι : Type*} {τ ν : ι → ℝ × ℂ → ℝ × ℂ} {f : ℝ × ℂ → ℝ × ℂ} {S : Set (ℝ × ℂ)}

/-- **A picture carried by an embedding.**  Let `j` embed the model, and let the chart of a
picture followed by `j` be read in `Θ` as the map `G` over the column and the lines.  Then the
surgery map carried by `j`, read in `Θ`, is the identity outside the image of the slab under `G`
and carries the images of the straight strands onto those of the picture. -/
theorem carried_of_isPicture {Θ Ξ : ProductChart} {m : ℕ} {p : Fin m → ℂ}
    {X : Canon.SlabTangle m 0} (hf : IsSupportedExchange stdOr τ ν f S) (hS : S ⊆ column)
    (hline : ∀ i r, (r, p i) ∉ GraphClasper.tubeCores τ) (hX : IsPicture Ξ f p X)
    {j : ℝ × ℂ → ℝ × ℂ} (hj : Injective j) {G : V → V}
    (hG : ∀ x : V, ((0 : ℝ), (Ξ.map x).2) ∈ column ∨ (Ξ.map x).2 ∈ range p →
      j (Ξ.map x) = Θ.map (G x)) :
    (∀ x, x ∉ G '' {y | y 2 ∈ Ioo (0 : ℝ) 1} →
        (Θ.inv ∘ extend j (j ∘ f) id ∘ Θ.map) x = x) ∧
      ∀ q, G '' (X.toFun q '' Icc 0 1) =
        (Θ.inv ∘ extend j (j ∘ f) id ∘ Θ.map) ''
          (G '' ((Canon.SlabTangle.straight m 0).toFun q '' Icc 0 1)) := by
  set g : V → V := Θ.inv ∘ extend j (j ∘ f) id ∘ Θ.map
  have hcol : ∀ y ∈ column, ((0 : ℝ), y.2) ∈ column := fun y hy => ⟨by norm_num, hy.2⟩
  have hjS : ∀ y ∈ S, ∃ x : V, x 2 ∈ Ioo (0 : ℝ) 1 ∧ Θ.map (G x) = j y := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := Ξ.covers _ (hS hy).1.le
    refine ⟨Ξ.inv y, ?_, ?_⟩
    · have h2 : Ξ.height (Ξ.inv y 2) = Ξ.height z :=
        (congrArg Prod.fst (Ξ.map_inv y)).trans hzy.symm
      rwa [Ξ.height.injective h2]
    · rw [← hG _ (Or.inl (by rw [Ξ.map_inv]; exact hcol y (hS hy))), Ξ.map_inv]
  have hon : ∀ y, g (Θ.inv (j y)) = Θ.inv (j (f y)) := fun y => by
    simp only [g, comp_apply, Θ.map_inv, hj.extend_apply]
  refine ⟨fun x hx => ?_, fun q => ?_⟩
  · by_cases hr : ∃ y, j y = Θ.map x
    · obtain ⟨y, hy⟩ := hr
      have hyS : y ∉ S := fun hyS => by
        obtain ⟨x', hx', hxe⟩ := hjS y hyS
        exact hx ⟨x', hx', Θ.map_injective (hxe.trans hy)⟩
      show Θ.inv (extend j (j ∘ f) id (Θ.map x)) = x
      rw [← hy, hj.extend_apply, comp_apply, hf.apply_of_notMem y hyS, hy, Θ.inv_map]
    · show Θ.inv (extend j (j ∘ f) id (Θ.map x)) = x
      rw [extend_apply' _ _ _ hr, id_eq, Θ.inv_map]
  · have hst : ∀ t, G ((Canon.SlabTangle.straight m 0).toFun q t) =
        Θ.inv (j (Ξ.height t, p q)) := fun t => by
      have h : Ξ.map ((Canon.SlabTangle.straight m 0).toFun q t) = (Ξ.height t, p q) := by
        simp [ProductChart.map, hX.1 q]
      rw [← h, hG _ (Or.inr (by rw [h]; exact mem_range_self q)), Θ.inv_map]
    have hXG : ∀ x ∈ X.toFun q '' Icc 0 1, G x = Θ.inv (j (Ξ.map x)) := fun x hx => by
      obtain ⟨_, ⟨_, ⟨t, -, rfl⟩, rfl⟩, hft⟩ := (hX.2 q).subset (mem_image_of_mem _ hx)
      have h : Ξ.map ((Canon.SlabTangle.straight m 0).toFun q t) = (Ξ.height t, p q) := by
        simp [ProductChart.map, hX.1 q]
      rw [h] at hft
      rw [hG x ?_, Θ.inv_map]
      by_cases hm : (Ξ.height t, p q) ∈ S
      · exact Or.inl (hft ▸ hcol _ (hS (apply_mem_of_mem hf (hline q _) hm)))
      · rw [← hft, hf.apply_of_notMem _ hm]
        exact Or.inr (mem_range_self q)
    rw [image_congr hXG, ← image_image (fun y => Θ.inv (j y)) Ξ.map, hX.2 q]
    simp only [image_image]
    refine image_congr fun t _ => ?_
    have h : Ξ.map ((Canon.SlabTangle.straight m 0).toFun q t) = (Ξ.height t, p q) := by
      simp [ProductChart.map, hX.1 q]
    rw [hst, hon, h]

open Canon.SlabTangle in
/-- **Two pictures in one box.**  Surgeries realised within columns and carried by `jX` into the
upper half of a box and by `jY` into the lower half make, from the tangle that crosses the box,
the stack of their pictures plugged into it. -/
theorem isIsotopic_plug_stackOn_of_isPicture {ι' : Type*} {τ' ν' : ι' → ℝ × ℂ → ℝ × ℂ}
    {f' : ℝ × ℂ → ℝ × ℂ} {S' : Set (ℝ × ℂ)} {Θ ΞX ΞY : ProductChart} {n m : ℕ}
    {Γ Γ' : Canon.SlabTangle n 0} {X Y : Canon.SlabTangle m 0} {p p' : Fin m → ℂ} {e : V → V}
    (hc : Crosses e (∅ : Finset (Fin m)) Γ)
    (hf : IsSupportedExchange stdOr τ ν f S) (hS : S ⊆ column)
    (hline : ∀ i r, (r, p i) ∉ GraphClasper.tubeCores τ) (hX : IsPicture ΞX f p X)
    (hf' : IsSupportedExchange stdOr τ' ν' f' S') (hS' : S' ⊆ column)
    (hline' : ∀ i r, (r, p' i) ∉ GraphClasper.tubeCores τ') (hY : IsPicture ΞY f' p' Y)
    {jX jY : ℝ × ℂ → ℝ × ℂ} (hjX : Injective jX) (hjY : Injective jY)
    (hGX : ∀ x : V, ((0 : ℝ), (ΞX.map x).2) ∈ column ∨ (ΞX.map x).2 ∈ range p →
      jX (ΞX.map x) = Θ.map (e (columnMap m (heightMap (1 / 2) (1 / 2) (by norm_num) x))))
    (hGY : ∀ x : V, ((0 : ℝ), (ΞY.map x).2) ∈ column ∨ (ΞY.map x).2 ∈ range p' →
      jY (ΞY.map x) = Θ.map (e (columnMap m (heightMap (1 / 2) 0 (by norm_num) x))))
    (hΓ' : ∀ i, Θ.map '' (Γ'.toFun i '' Icc 0 1) = extend jX (jX ∘ f) id ''
      (extend jY (jY ∘ f') id '' (Θ.map '' (Γ.toFun i '' Icc 0 1)))) :
    Γ'.IsIsotopic (hc.plug (X.stackOn Y)) := by
  obtain ⟨hgX, hX'⟩ := carried_of_isPicture hf hS hline hX hjX
    (G := e ∘ columnMap m ∘ heightMap (1 / 2) (1 / 2) (by norm_num)) hGX
  obtain ⟨hgY, hY'⟩ := carried_of_isPicture hf' hS' hline' hY hjY
    (G := e ∘ columnMap m ∘ heightMap (1 / 2) 0 (by norm_num)) hGY
  refine isIsotopic_of_image_eq fun i => ?_
  rw [hc.image_plug_stackOn_of_carried hgX hgY hX' hY' i]
  refine Θ.map_injective.image_injective (Eq.trans ?_ (hΓ' i).symm)
  simp only [image_image, comp_apply, Θ.map_inv]

end Clasper.RootedSlab

end

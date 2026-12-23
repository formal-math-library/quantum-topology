/-
The picture of a sheet that is cut, stretched across the glued discs.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.HandleStretch
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.TubeBall
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The picture of a sheet that is cut, stretched

A stretch across the glued discs fixes the planes of the poles and a neighbourhood of them and
changes the angle along the core monotonically.  So it takes the columns on their times outside a
square of one size to the columns outside that of another, and the picture of one size to that of
another.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.lowerSquare s δ`: the square across the glued disc on the lower arc.

## Main results

* `DefectTQFT.FRS.map_fieldPicture_stretch`: the picture of one size is taken to that of another.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Function Real Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The square across the glued disc on the lower arc. -/
def lowerSquare (s δ : ℝ) (q : unitSquare) : ℝ × ℝ × ℝ :=
  (3 * π / 2 - π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2, δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16, 0)

theorem columnStrand_fst (b above : Bool) (l s₀ t : ℝ) :
    (columnStrand b above l s₀ t).1 = columnTurn b above t :=
  rfl

theorem abs_columnTurn_sub (b above : Bool) (t : ℝ) :
    |columnTurn b above t - capAngle b| = π / 2 * (1 - t) ^ 2 := by
  rw [columnTurn, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (a := π / 2 * _)
    (by positivity)]
  cases b <;> cases above <;> simp [side]

theorem hasDerivAt_columnTurn (b above : Bool) (t : ℝ) :
    HasDerivAt (columnTurn b above) (side b * side above * π * (1 - t)) t := by
  have h : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - t) * -1) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).fun_pow 2
  exact (((h.const_mul (π / 2)).const_mul _).const_mul _).const_add _ |>.congr_deriv (by ring)

theorem columnTurn_injective (b above : Bool) {t t' : ℝ} (ht : t ≤ 1) (ht' : t' ≤ 1)
    (h : columnTurn b above t = columnTurn b above t') : t = t' := by
  have h2 : π / 2 * (1 - t) ^ 2 = π / 2 * (1 - t') ^ 2 := by
    rw [← abs_columnTurn_sub b above t, ← abs_columnTurn_sub b above t', h]
  have h3 := mul_left_cancel₀ (by positivity : π / 2 ≠ 0) h2
  linarith [(pow_left_inj₀ (by linarith : (0 : ℝ) ≤ 1 - t) (by linarith) two_ne_zero).1 h3]

/-- Where a stretch of the angle takes the times of a column. -/
theorem exists_columnTime {g : ℝ → ℝ} (hg : StrictMono g) (hc : Continuous g) {b above : Bool}
    {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (h0 : g (capAngle b) = capAngle b)
    (h1 : ∀ σ ∈ ({1, -1} : Set ℝ), g (capAngle b + σ * (π / 2 * (1 - s))) =
      capAngle b + σ * (π / 2 * (1 - s'))) :
    (∀ t ∈ columnTimes s, ∃ t' ∈ columnTimes s',
      g (columnTurn b above t) = columnTurn b above t') ∧
    ∀ t' ∈ columnTimes s', ∃ t ∈ columnTimes s,
      g (columnTurn b above t) = columnTurn b above t' := by
  have hπ := pi_pos
  set σ := -side b * side above with hσ
  have hσ1 : σ ∈ ({1, -1} : Set ℝ) ∧ σ * σ = 1 := by
    cases b <;> cases above <;> simp [hσ, side]
  have hturn : ∀ t, columnTurn b above t = capAngle b + σ * (π / 2 * (1 - t) ^ 2) := fun t => by
    rw [columnTurn, hσ]
    ring
  have hK : 0 ≤ π / 2 * (1 - s) := mul_nonneg (by positivity) (by linarith [hs.2])
  -- the stretch of the distance from the pole
  let f : ℝ → ℝ := fun x => σ * (g (capAngle b + σ * x) - capAngle b)
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hf1 : f (π / 2 * (1 - s)) = π / 2 * (1 - s') := by
    simp only [f, h1 σ hσ1.1, add_sub_cancel_left, ← mul_assoc σ σ, hσ1.2, one_mul]
  have hfm : Monotone f := fun x y hxy => by
    have h12 : σ = 1 ∨ σ = -1 := hσ1.1
    rcases h12 with h | h <;> simp only [f, h]
    · linarith [hg.monotone (show capAngle b + 1 * x ≤ capAngle b + 1 * y by linarith)]
    · linarith [hg.monotone (show capAngle b + -1 * y ≤ capAngle b + -1 * x by linarith)]
  have hback : ∀ x, g (capAngle b + σ * x) = capAngle b + σ * f x := fun x => by
    simp only [f, ← mul_assoc σ σ, hσ1.2, one_mul, add_sub_cancel]
  have htime : ∀ {r y : ℝ}, 0 < r → r < 1 → y ∈ Icc 0 (π / 2 * (1 - r)) →
      ∃ t ∈ columnTimes r, π / 2 * (1 - t) ^ 2 = y := fun {r y} hr0 hr1 hy => by
    have hq0 : 0 ≤ y / (π / 2) := div_nonneg hy.1 (by positivity)
    have hq1 : y / (π / 2) ≤ 1 - r := (div_le_iff₀ (by positivity)).2 (by linarith [hy.2])
    refine ⟨1 - √(y / (π / 2)), ⟨⟨?_, by linarith [sqrt_nonneg (y / (π / 2))]⟩, ?_⟩, ?_⟩
    · linarith [sqrt_le_one.2 (show y / (π / 2) ≤ 1 by linarith)]
    · rwa [sub_sub_cancel, sq_sqrt hq0]
    · rw [sub_sub_cancel, sq_sqrt hq0]
      field_simp
  refine ⟨fun t ht => ?_, fun t' ht' => ?_⟩
  · obtain ⟨t', ht', e⟩ := htime hs'.1 hs'.2 (y := f (π / 2 * (1 - t) ^ 2))
      ⟨hf0.symm.le.trans (hfm (by positivity)),
        hf1 ▸ hfm (mul_le_mul_of_nonneg_left ht.2 (by positivity))⟩
    exact ⟨t', ht', by rw [hturn t', e, hturn t, hback]⟩
  · have hfc : Continuous f :=
      continuous_const.mul ((hc.comp (continuous_const.add (continuous_const.mul
        continuous_id))).sub continuous_const)
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hK hfc.continuousOn
      (show π / 2 * (1 - t') ^ 2 ∈ Icc (f 0) (f (π / 2 * (1 - s))) by
        rw [hf0, hf1]
        exact ⟨by positivity, mul_le_mul_of_nonneg_left ht'.2 (by positivity)⟩)
    obtain ⟨t, ht, e⟩ := htime hs.1 hs.2 hx
    exact ⟨t, ht, by rw [hturn t', hturn t, e, hback, hfx]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface} {τ : Circle × ℂ → W.carrier}
  {Sg : RT.TubeSurgery W τ} {s δ s' δ' : ℝ}
  {H : Sg.manifold.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Sg.manifold.carrier} {g m : ℝ → ℝ}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Near the planes of the poles a stretch is the identity. -/
theorem eventually_stretch_fixed
    (hfix : ∀ x ∉ tubePlace Sg '' {p | (|p.1 - π / 2| < π / 3 ∨ |p.1 - 3 * π / 2| < π / 3) ∧
      p.2.1 ^ 2 + p.2.2 ^ 2 < 1 / 64}, ∀ᶠ y in 𝓝 x, H y = y)
    {b : Bool} {q : ℝ × ℝ × ℝ} (hq : |q.1 - capAngle b| ≤ π / 6) :
    ∀ᶠ y in 𝓝 (tubePlace Sg q), H y = y := by
  refine hfix _ fun ⟨p, ⟨hp, _⟩, e⟩ => ?_
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 ((tubePlace_eq_iff Sg).1 e).1
  have hπ := pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  have key : (-1 : ℝ) < z ∧ (z : ℝ) < 1 := by
    rcases hp with hp | hp <;> obtain ⟨h3, h4⟩ := abs_lt.1 hp <;>
      cases b <;> simp only [capAngle, Bool.false_eq_true, if_false, if_true] at h1 h2 <;>
      constructor <;> nlinarith
  have hz0 : z = 0 := by
    have : (-1 : ℤ) < z ∧ z < (1 : ℤ) := ⟨by exact_mod_cast key.1, by exact_mod_cast key.2⟩
    omega
  rw [hz0] at hz
  simp only [Int.cast_zero, zero_mul, add_zero] at hz
  rcases hp with hp | hp <;> obtain ⟨h3, h4⟩ := abs_lt.1 hp <;>
    cases b <;> simp only [capAngle, Bool.false_eq_true, if_false, if_true] at h1 h2 <;> linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Two maps into the tube which the stretch relates have related differentials. -/
theorem mfderiv_stretch {f f' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x)
    (h : H ∘ tubePlace Sg ∘ f =ᶠ[𝓝 x] tubePlace Sg ∘ f') (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg (f x))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (f x) (fderiv ℝ f x v)) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (f' x) (fderiv ℝ f' x v) := by
  have htube : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) :=
    mdifferentiable_tubePlace Sg
  have hH : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H := H.contMDiff.mdifferentiable (by simp)
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (H ∘ tubePlace Sg ∘ f) x v :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg ∘ f') x v := by
    rw [h.mfderiv_eq]
    rfl
  have e0 := mfderiv_comp_apply x (htube _) hf.mdifferentiableAt v
  have e1 := mfderiv_comp_apply x (hH _) ((htube _).comp x hf.mdifferentiableAt) v
  have e2 := mfderiv_comp_apply x (htube _) hf'.mdifferentiableAt v
  rw [mfderiv_eq_fderiv] at e0 e2
  rw [e0] at e1
  exact (e1.symm.trans e).trans e2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A stretch takes a column at a time to the column at the time of the stretched angle: the
velocity to a positive multiple of the velocity, the framing to one of the framing. -/
theorem exists_column_stretch
    (hfix : ∀ x ∉ tubePlace Sg '' {p | (|p.1 - π / 2| < π / 3 ∨ |p.1 - 3 * π / 2| < π / 3) ∧
      p.2.1 ^ 2 + p.2.2 ^ 2 < 1 / 64}, ∀ᶠ y in 𝓝 x, H y = y)
    (hg : StrictMono g ∧ ContDiff ℝ ∞ g ∧ ∀ u, 0 < m u ∧ 0 < deriv g u)
    (hcore : ∀ u, ∃ O ∈ nhds ((u, 0, 0) : ℝ × ℝ × ℝ), ∀ p ∈ O,
      H (tubePlace Sg p) = tubePlace Sg (g p.1, m p.1 * p.2.1, m p.1 * p.2.2))
    {b above : Bool} (hid : ∀ u, |u - capAngle b| ≤ π / 6 → g u = u)
    {l s₀ : ℝ} (hs₀ : s₀ < 1) (hs₀' : (1 - s₀) ^ 2 ≤ 1 / 256) {t t' : ℝ}
    (ht : t ≤ 1) (ht' : t' ≤ 1) (htt : g (columnTurn b above t) = columnTurn b above t') :
    H (tubePlace Sg (columnStrand b above l s₀ t)) =
        tubePlace Sg (columnStrand b above l s₀ t') ∧
      ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg (columnStrand b above l s₀ t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (columnStrand b above l s₀ t)
            (deriv (F := ℝ × ℝ × ℝ) (columnStrand b above l s₀) t)) :
              EuclideanSpace ℝ (Fin (2 + 1))) =
          α • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg)
            (columnStrand b above l s₀ t') (deriv (F := ℝ × ℝ × ℝ) (columnStrand b above l s₀) t') :
              EuclideanSpace ℝ (Fin (2 + 1))) ∧
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg (columnStrand b above l s₀ t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (columnStrand b above l s₀ t)
            (columnFraming b above s₀ t)) : EuclideanSpace ℝ (Fin (2 + 1))) =
          β • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg)
            (columnStrand b above l s₀ t') (columnFraming b above s₀ t') :
              EuclideanSpace ℝ (Fin (2 + 1))) := by
  have hπ := pi_pos
  have hnear : ∀ {x : ℝ}, (1 - x) ^ 2 ≤ 1 / 256 →
      |columnTurn b above x - capAngle b| ≤ π / 6 := fun hx => by
    rw [abs_columnTurn_sub]
    nlinarith
  rcases le_or_gt ((1 - t) ^ 2) (1 / 256) with hA | hB
  · -- near the pole all is fixed
    obtain rfl : t = t' := columnTurn_injective b above ht ht' ((hid _ (hnear hA)).symm.trans htt)
    have h0 : ∀ᶠ y in 𝓝 (tubePlace Sg (columnStrand b above l s₀ t)), H y = y :=
      eventually_stretch_fixed hfix (by rw [columnStrand_fst]; exact hnear hA)
    refine ⟨h0.self_of_nhds, 1, one_pos, 1, one_pos, ?_, ?_⟩ <;>
    · rw [Filter.EventuallyEq.mfderiv_eq (f₁ := ⇑H) (f := id) h0, mfderiv_id, one_smul]
      rfl
  have hB' : 1 / 256 < (1 - t') ^ 2 := by
    by_contra hn
    obtain rfl : t = t' := columnTurn_injective b above ht ht'
      (hg.1.injective (htt.trans (hid _ (hnear (not_lt.1 hn))).symm))
    exact hn hB
  have hlt : ∀ {x : ℝ}, x ≤ 1 → 1 / 256 < (1 - x) ^ 2 → x < s₀ := fun hx1 hx => by
    by_contra hn
    have := pow_le_pow_left₀ (by linarith) (sub_le_sub_left (not_lt.1 hn) (1 : ℝ)) 2
    linarith
  have hts := hlt ht hB
  have hts' := hlt ht' hB'
  have hd : ∀ {x : ℝ}, x < s₀ → deriv (columnStrand b above l s₀) x =
      (side b * side above * π * (1 - x), 0, 0) := fun {x} hx => by
    have e : columnStrand b above l s₀ =ᶠ[𝓝 x] fun y => (columnTurn b above y, 0, 0) :=
      Filter.mem_of_superset (Iio_mem_nhds hx) fun y hy =>
        (columnStrand_of_le b above l hs₀ (le_of_lt hy)).1
    rw [e.deriv_eq]
    exact ((hasDerivAt_columnTurn b above x).prodMk (hasDerivAt_const x _)).deriv
  obtain ⟨e1, e2⟩ := columnStrand_of_le b above l hs₀ hts.le
  obtain ⟨e1', e2'⟩ := columnStrand_of_le b above l hs₀ hts'.le
  set w := columnTurn b above t with hw
  obtain ⟨O, hO, hHO⟩ := hcore w
  have hgd : DifferentiableAt ℝ g w := hg.2.1.differentiable (by simp) w
  -- along the core and across it
  let f1 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, 0, 0)
  let f1' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (g p.1, 0, 0)
  let f2 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (w, 0, p.2.2)
  let f2' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (g w, 0, m w * p.2.2)
  have hev : ∀ f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContinuousAt f (w, 0, 0) → f (w, 0, 0) = (w, 0, 0) →
      H ∘ tubePlace Sg ∘ f =ᶠ[𝓝 (w, 0, 0)] fun p => tubePlace Sg
        (g (f p).1, m (f p).1 * (f p).2.1, m (f p).1 * (f p).2.2) := fun f hf he =>
    Filter.mem_of_superset (hf.preimage_mem_nhds (by rwa [he])) fun p hp => hHO _ hp
  have h1 := mfderiv_stretch (H := H) (f := f1) (f' := f1') (x := (w, 0, 0))
    (by fun_prop) ((hgd.comp (w, (0 : ℝ), (0 : ℝ)) differentiableAt_fst).prodMk
      (differentiableAt_const _))
    ((hev f1 (by fun_prop) rfl).trans (Filter.Eventually.of_forall fun p => by simp [f1, f1']))
    (side b * side above * π * (1 - t), 0, 0)
  have h2 := mfderiv_stretch (H := H) (f := f2) (f' := f2') (x := (w, 0, 0))
    (by fun_prop) (by fun_prop)
    ((hev f2 (by fun_prop) rfl).trans (Filter.Eventually.of_forall fun p => by simp [f2, f2']))
    (0, 0, side above)
  have hf1 : HasFDerivAt f1 ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod 0) (w, 0, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
  have hf1' : HasFDerivAt f1' ((deriv g w • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod 0)
      (w, 0, 0) :=
    (hgd.hasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.1) (w, (0 : ℝ), (0 : ℝ))
      hasFDerivAt_fst).prodMk (hasFDerivAt_const _ _)
  have hf2 : HasFDerivAt f2 ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) (w, 0, 0) :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      (hasFDerivAt_snd.comp _ hasFDerivAt_snd))
  have hf2' : HasFDerivAt f2' ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
      (m w • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      (w, 0, 0) :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      ((hasFDerivAt_snd.comp _ hasFDerivAt_snd).const_mul _))
  rw [hf1.fderiv, hf1'.fderiv] at h1
  rw [hf2.fderiv, hf2'.fderiv] at h2
  simp only [f1, f1', f2, f2', ContinuousLinearMap.prod_apply, zero_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  rw [e1, e1', hd hts, hd hts', e2, e2', ← htt]
  have hu : 0 < 1 - t := by linarith
  have hu' : 0 < 1 - t' := by linarith
  refine ⟨by simpa using hHO _ (mem_of_mem_nhds hO), deriv g w * (1 - t) / (1 - t'),
    div_pos (mul_pos (hg.2.2 w).2 hu) hu', m w, (hg.2.2 w).1, ?_, ?_⟩
  · refine h1.trans (Eq.trans ?_ (map_smul _ _ _))
    refine congrArg _ (Prod.ext ?_ (Prod.ext (mul_zero _).symm (mul_zero _).symm))
    change deriv g w * _ = deriv g w * (1 - t) / (1 - t') * _
    field_simp
  · refine h2.trans (Eq.trans ?_ (map_smul _ _ _))
    exact congrArg₂ (fun (q : ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) =>
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) q v :
        EuclideanSpace ℝ (Fin (2 + 1)))) (Prod.ext rfl (Prod.ext rfl (mul_zero _)))
      (Prod.ext (mul_zero _).symm (Prod.ext (mul_zero _).symm rfl))

variable (A : C) [FrobeniusObj A]

omit [RightRigidCategory C] [FrobeniusObj A] [MonoidalCategory C] in
/-- A column outside a square of one size is taken to the column outside that of another. -/
theorem map_columnStrand_stretch
    (hfix : ∀ x ∉ tubePlace Sg '' {p | (|p.1 - π / 2| < π / 3 ∨ |p.1 - 3 * π / 2| < π / 3) ∧
      p.2.1 ^ 2 + p.2.2 ^ 2 < 1 / 64}, ∀ᶠ y in 𝓝 x, H y = y)
    (hg : StrictMono g ∧ ContDiff ℝ ∞ g ∧ ∀ u, 0 < m u ∧ 0 < deriv g u)
    (hcore : ∀ u, ∃ O ∈ nhds ((u, 0, 0) : ℝ × ℝ × ℝ), ∀ p ∈ O,
      H (tubePlace Sg p) = tubePlace Sg (g p.1, m p.1 * p.2.1, m p.1 * p.2.2))
    {b above : Bool} (hid : ∀ u, |u - capAngle b| ≤ π / 6 → g u = u)
    (hends : ∀ σ ∈ ({1, -1} : Set ℝ), g (capAngle b + σ * (π / 2 * (1 - s))) =
      capAngle b + σ * (π / 2 * (1 - s')))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) {l s₀ : ℝ} (hs₀ : s₀ < 1)
    (hs₀' : (1 - s₀) ^ 2 ≤ 1 / 256) (U : C) :
    (BordismFigure.map H (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (curveFigureOn (columnTimes s) (columnStrand b above l s₀)
          (columnFraming b above s₀) 1 U))).1 =
      (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (curveFigureOn (columnTimes s') (columnStrand b above l s₀)
          (columnFraming b above s₀) 1 U)).1 := by
  obtain ⟨hfwd, hbwd⟩ := exists_columnTime hg.1 hg.2.1.continuous (above := above) hs hs'
    (hid _ (by rw [sub_self, abs_zero]; positivity)) hends
  set γ := columnStrand b above l s₀
  set ν := columnFraming b above s₀
  have key : ∀ {t t' : ℝ}, t ≤ 1 → t' ≤ 1 → g (columnTurn b above t) = columnTurn b above t' →
      ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∀ a c e : ℝ,
      (⟨H (tubePlace Sg (γ t)), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg (γ t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (γ t) ((a * 1) • deriv γ t)),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg (γ t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (γ t)
            (c • ν t + e • deriv γ t)), U⟩ :
        Σ x : Sg.manifold.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      pushPoint (tubePlace Sg) (γ t', (a * α * 1) • deriv γ t',
        (c * β) • ν t' + (e * α) • deriv γ t', U) := by
    intro t t' ht ht' htt
    obtain ⟨e0, α, hα, β, hβ, eγ, eν⟩ :=
      exists_column_stretch hfix hg hcore hid hs₀ hs₀' ht ht' htt
    refine ⟨α, hα, β, hβ, fun a c e => ?_⟩
    let L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg (γ t))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (γ t))
    let L' : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) (γ t')
    have eγ' : L (deriv γ t) = α • L' (deriv γ t') := eγ
    have eν' : L (ν t) = β • L' (ν t') := eν
    refine figurePoint_ext e0 ?_ ?_ _
    · show L ((a * 1) • deriv γ t) = L' ((a * α * 1) • deriv γ t')
      rw [map_smul, map_smul, eγ', smul_smul, mul_one, mul_one]
    · show L (c • ν t + e • deriv γ t) = L' ((c * β) • ν t' + (e * α) • deriv γ t')
      simp only [map_smul, map_add, eγ', eν', smul_smul]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨_, ⟨t, ht, a, ha, c, hc, e, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨t', ht', htt⟩ := hfwd t ht
    obtain ⟨α, hα, β, hβ, h⟩ := key ht.1.2 ht'.1.2 htt
    exact ⟨_, ⟨t', ht', a * α, mul_pos ha hα, c * β, mul_pos hc hβ, e * α, rfl⟩, (h a c e).symm⟩
  · rintro _ ⟨_, ⟨t', ht', a, ha, c, hc, e, rfl⟩, rfl⟩
    obtain ⟨t, ht, htt⟩ := hbwd t' ht'
    obtain ⟨α, hα, β, hβ, h⟩ := key ht.1.2 ht'.1.2 htt
    refine ⟨_, ⟨_, ⟨t, ht, a / α, div_pos ha hα, c / β, div_pos hc hβ, e / α, rfl⟩, rfl⟩,
      (h (a / α) (c / β) (e / α)).trans ?_⟩
    simp [div_mul_cancel₀ _ hα.ne', div_mul_cancel₀ _ hβ.ne', pushPoint]

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- Points fixed near by are taken to themselves. -/
theorem map_image_of_fixed {F : Figure C}
    (h : ∀ z ∈ F.1, ∀ᶠ y in 𝓝 (tubePlace Sg z.1), H y = y) :
    (BordismFigure.map H (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) F)).1 =
      (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) F).1 := by
  refine (image_congr ?_).trans (image_id _)
  rintro _ ⟨z, hz, rfl⟩
  have h0 := h z hz
  have hd : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg z.1) v = v := fun v => by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := ⇑H) (f := id) h0, mfderiv_id]
    rfl
  exact figurePoint_ext h0.self_of_nhds (hd _) (hd _) _

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- The image of a union of figures under a map after a chart is the union. -/
theorem map_image_sup_fst (F G : Figure C) :
    (BordismFigure.map H (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) (F ⊔ G))).1 =
      (BordismFigure.map H (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) F)).1 ∪
        (BordismFigure.map H (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) G)).1 :=
  (congrArg (image _) (image_union _ _ _)).trans (image_union _ _ _)

/-- **The stretch takes the picture of one size to that of another.** -/
theorem map_fieldPicture_stretch
    (hfix : ∀ x ∉ tubePlace Sg '' {p | (|p.1 - π / 2| < π / 3 ∨ |p.1 - 3 * π / 2| < π / 3) ∧
      p.2.1 ^ 2 + p.2.2 ^ 2 < 1 / 64}, ∀ᶠ y in 𝓝 x, H y = y)
    (hg : StrictMono g ∧ ContDiff ℝ ∞ g ∧ ∀ u, 0 < m u ∧ 0 < deriv g u)
    (h₁ : g (π / 2 - π * s / 2) = π / 2 - π * s' / 2)
    (h₂ : g (π / 2 + π * s / 2) = π / 2 + π * s' / 2)
    (h₃ : g (3 * π / 2 - π * s / 2) = 3 * π / 2 - π * s' / 2)
    (h₄ : g (3 * π / 2 + π * s / 2) = 3 * π / 2 + π * s' / 2)
    (hper : ∀ u, g (u + 2 * π) = g u + 2 * π)
    (hcore : ∀ u, ∃ O ∈ nhds ((u, 0, 0) : ℝ × ℝ × ℝ), ∀ p ∈ O,
      H (tubePlace Sg p) = tubePlace Sg (g p.1, m p.1 * p.2.1, m p.1 * p.2.2))
    (hsquare : ∀ q : unitSquare, ∀ c ∈ ({π / 2, 3 * π / 2} : Set ℝ),
      ∀ σ ∈ ({1, -1} : Set ℝ),
      H (Sg.newTube (Circle.exp (c + σ * (π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2)),
        ((δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16 : ℝ) : ℂ))) =
      Sg.newTube (Circle.exp (c + σ * (π * (s' * (2 * (q : ℝ × ℝ).2 - 1)) / 2)),
        ((δ' * ((q : ℝ × ℝ).1 - 1 / 2) / 16 : ℝ) : ℂ)))
    {l s₀ : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (hs' : s' ∈ Ioo (0 : ℝ) (1 / 4)) (hs₀ : s₀ < 1)
    (hs₀' : (1 - s₀) ^ 2 ≤ 1 / 256) {U V U' V' : C}
    (φ : (U ⊗ A) ⊗ V ⟶ A) (φ' : (U' ⊗ A) ⊗ V' ⟶ A) (h : (U'ᘁ : C) ⟶ U)
    (h' : (V'ᘁ : C) ⟶ V) :
    BordismFigure.map H (BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (fieldPicture A φ φ' h l s₀ s δ ⊔ (∅, {(lowerSquare s δ, Arrow.mk h')})))
        (tubeBall Sg 1)) =
      BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (fieldPicture A φ φ' h l s₀ s' δ' ⊔ (∅, {(lowerSquare s' δ', Arrow.mk h')})))
        (tubeBall Sg 1) := by
  have hπ := pi_pos
  have hball : H ⁻¹' tubeBall Sg 1 = tubeBall Sg 1 := by
    have hout : ∀ y ∉ tubeBall Sg 1, H y = y := fun y hy =>
      (hfix y fun ⟨p, ⟨_, hp⟩, e⟩ => hy (e ▸ newTube_mem_tubeBall_iff.2 (by
        rw [Complex.norm_def, Complex.normSq_apply, sqrt_le_one]
        nlinarith))).self_of_nhds
    ext y
    exact ⟨fun hy => by_contra fun hn => hn (hout y hn ▸ hy),
      fun hy => by_contra fun hn => hn (show H y ∈ tubeBall Sg 1 from
        (H.injective (hout _ hn)).symm ▸ hy)⟩
  rw [show BordismFigure.map H (BordismFigure.part _ (tubeBall Sg 1)) = _ from
    (congrArg (fun K => BordismFigure.map H (BordismFigure.part _ K)) hball.symm).trans
      (BordismFigure.part_map _ _ _).symm]
  refine congrArg (BordismFigure.part · (tubeBall Sg 1)) ?_
  have hends : ∀ b, ∀ σ ∈ ({1, -1} : Set ℝ), g (capAngle b + σ * (π / 2 * (1 - s))) =
      capAngle b + σ * (π / 2 * (1 - s')) := by
    have h0 : g (-(π / 2) + π * s / 2) = -(π / 2) + π * s' / 2 := by
      have := hper (-(π / 2) + π * s / 2)
      rw [show -(π / 2) + π * s / 2 + 2 * π = 3 * π / 2 + π * s / 2 by ring, h₄] at this
      linarith
    intro b σ hσ
    rcases hσ with rfl | rfl <;> cases b <;>
      simp only [capAngle, Bool.false_eq_true, if_false, if_true]
    · convert h₁ using 1 <;> ring_nf
    · convert h₃ using 1 <;> ring_nf
    · convert h0 using 1 <;> ring_nf
    · convert h₂ using 1 <;> ring_nf
  have hid : ∀ b u, |u - capAngle b| ≤ π / 6 → g u = u := fun b u hu => by
    obtain ⟨O, hO, hHO⟩ := hcore u
    have e := hHO _ (mem_of_mem_nhds hO)
    rw [(eventually_stretch_fixed hfix (q := (u, 0, 0)) hu).self_of_nhds] at e
    obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 ((tubePlace_eq_iff Sg).1 e).1
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    have a1 : g u ≤ capAngle b + π / 2 := by
      refine (hg.1.monotone (show u ≤ capAngle b + 1 * (π / 2 * (1 - s)) by nlinarith [hs.2])).trans
        ?_
      rw [hends b 1 (Or.inl rfl)]
      nlinarith [hs'.1]
    have a2 : capAngle b - π / 2 ≤ g u := by
      refine le_trans ?_ (hg.1.monotone
        (show capAngle b + -1 * (π / 2 * (1 - s)) ≤ u by nlinarith [hs.2]))
      rw [hends b (-1) (Or.inr rfl)]
      nlinarith [hs'.1]
    simp only at hz
    have k1 : (-1 : ℝ) < z ∧ (z : ℝ) < 1 := by constructor <;> nlinarith
    have k2 : (-1 : ℤ) < z ∧ z < (1 : ℤ) := ⟨by exact_mod_cast k1.1, by exact_mod_cast k1.2⟩
    rw [show z = 0 by omega] at hz
    simpa using hz.symm
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hs1' : s' ∈ Ioo (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2]⟩
  have hwin : ∀ (b : Bool) (z : ℝ × ℝ × ℝ), z.1 = capAngle b →
      ∀ᶠ y in 𝓝 (tubePlace Sg z), H y = y := fun b z hz =>
    eventually_stretch_fixed hfix (b := b) (by rw [hz, sub_self, abs_zero]; positivity)
  refine Prod.ext ?_ ?_
  · simp only [fieldPicture, capPicture, map_image_sup_fst,
      map_columnStrand_stretch hfix hg hcore (hid true) (hends true) hs1 hs1' hs₀ hs₀',
      map_columnStrand_stretch hfix hg hcore (hid false) (hends false) hs1 hs1' hs₀ hs₀']
    rw [map_image_of_fixed (F := windowLoop true _ _ _ A),
      map_image_of_fixed (F := windowLoop false _ _ _ A),
      map_image_of_fixed (F := windowLine true _ _ _ A),
      map_image_of_fixed (F := windowLine false _ _ _ A)]
    · simp [BordismFigure.map, Figure.image, image_union]
    all_goals
      intro z hz
      simp only [windowLoop, windowLine, curveFigureOn, Prod.fst_sup, sup_eq_union,
        mem_union, mem_ofPred_eq] at hz
    all_goals
      first
      | (rcases hz with ⟨t, -, a, -, c, -, e, rfl⟩ | ⟨t, -, a, -, c, -, e, rfl⟩)
      | (obtain ⟨t, -, a, -, c, -, e, rfl⟩ := hz)
    all_goals first | exact hwin true _ rfl | exact hwin false _ rfl
  · have hsq : ∀ {x y : ℝ}, Sg.newTube (Circle.exp x, (y : ℂ)) = tubePlace Sg (x, y, 0) := rfl
    have hh : H ∘ tubePlace Sg ∘ handleSquare s δ = tubePlace Sg ∘ handleSquare s' δ' :=
      funext fun q => by
        have := hsquare q (π / 2) (Or.inl rfl) 1 (Or.inl rfl)
        rw [hsq, hsq, one_mul, one_mul] at this
        exact this
    have hl : H ∘ tubePlace Sg ∘ lowerSquare s δ = tubePlace Sg ∘ lowerSquare s' δ' :=
      funext fun q => by
        have := hsquare q (3 * π / 2) (Or.inr rfl) (-1) (Or.inr rfl)
        rw [hsq, hsq, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
        exact this
    have hwc : ∀ (b : Bool) (c o : ℝ) (f : unitSquare → Net.Plane),
        H ∘ tubePlace Sg ∘ (fun q => windowPlace b c o (f q)) =
          tubePlace Sg ∘ fun q => windowPlace b c o (f q) :=
      fun b c o f => funext fun q => (hwin b _ rfl).self_of_nhds
    ext w
    simp only [BordismFigure.map, Figure.image, fieldPicture, capPicture, windowLoop, windowLine,
      Prod.snd_sup, sup_eq_union, curveFigureOn_snd, empty_union, union_empty, mem_union,
      mem_image, mem_ofPred_eq, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨w₁, ⟨w₀, hw₀, hc, hsame⟩, rfl⟩
      have hcomp := hsame.comp_left H
      rcases hw₀ with (((⟨i, rfl⟩ | rfl | rfl) | (⟨i, rfl⟩ | rfl | rfl)) | rfl) | rfl
      all_goals first
        | exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))), hc, hwc _ _ _ _ ▸ hcomp⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))), hc, hwc _ _ _ _ ▸ hcomp⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))), hc, hwc _ _ _ _ ▸ hcomp⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))), hc, hwc _ _ _ _ ▸ hcomp⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), hc, hwc _ _ _ _ ▸ hcomp⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))), hc, hwc _ _ _ _ ▸ hcomp⟩
        | exact ⟨_, Or.inl (Or.inr rfl), hc, hh ▸ hcomp⟩
        | exact ⟨_, Or.inr rfl, hc, hl ▸ hcomp⟩
    · rintro ⟨w₀, hw₀, hc, hsame⟩
      have back : ∀ {W : (unitSquare → ℝ × ℝ × ℝ) × Arrow C},
          H ∘ tubePlace Sg ∘ W.1 = tubePlace Sg ∘ w₀.1 →
            IsSameCoupon (tubePlace Sg ∘ W.1) (H.symm ∘ w.1) := fun {W} e => by
        have h1 := (e ▸ hsame : IsSameCoupon (H ∘ tubePlace Sg ∘ W.1) w.1).comp_left H.symm
        rwa [show H.symm ∘ H ∘ tubePlace Sg ∘ W.1 = tubePlace Sg ∘ W.1 from
          funext fun q => H.symm_apply_apply _] at h1
      refine ⟨(H.symm ∘ w.1, w.2), ?_, Prod.ext (funext fun q => H.apply_symm_apply _) rfl⟩
      rcases hw₀ with (((⟨i, rfl⟩ | rfl | rfl) | (⟨i, rfl⟩ | rfl | rfl)) | rfl) | rfl
      all_goals first
        | exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))), hc, back (hwc _ _ _ _)⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))), hc, back (hwc _ _ _ _)⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))), hc, back (hwc _ _ _ _)⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))), hc, back (hwc _ _ _ _)⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), hc, back (hwc _ _ _ _)⟩
        | exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))), hc, back (hwc _ _ _ _)⟩
        | exact ⟨_, Or.inl (Or.inr rfl), hc, back (W := (handleSquare s δ, Arrow.mk h)) hh⟩
        | exact ⟨_, Or.inr rfl, hc, back (W := (lowerSquare s δ, Arrow.mk h')) hl⟩

end DefectTQFT.FRS

end

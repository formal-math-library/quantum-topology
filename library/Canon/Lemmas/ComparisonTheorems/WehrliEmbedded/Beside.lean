/-
A small copy of a decorated cobordism beside another one.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Presentation
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SideBySide

/-!
# A small copy of a decorated cobordism beside another one

Let `X` be a decorated cobordism that avoids the cylinder over a small disc.  A decorated cobordism
`Y` between closed curves may be shrunk into this cylinder, and together they are a decorated
cobordism again.  This respects stacking, isotopy and the local relations.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.DecoratedCobordism.beside`: the two cobordisms side by side.

## Main results

* `DecoratedCobordism.beside_comp_beside`: it goes with stacking.
* `DecoratedCobordism.Isotopic.beside`, `LooksLike.beside`, `AgreeOff.beside`: it goes with
  isotopies and with the local relations.
-/

open Set Metric BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {c : ℂ} {r : ℝ}

/-- The cylinder is shrunk to the cylinder over the disc of radius `r` about `c`. -/
def shrinkMap (c : ℂ) (r : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (c + r • q.1, q.2)

/-- The image of a point lies in the shrunken set exactly when the point lies in the set. -/
theorem mem_shrink_shrinkMap (hr : r ≠ 0) {C : Set (ℂ × ℝ)} {q : ℂ × ℝ} :
    shrinkMap c r q ∈ shrink c r C ↔ q ∈ C := by
  show (r⁻¹ • (c + r • q.1 - c), q.2) ∈ C ↔ _
  rw [add_sub_cancel_left, inv_smul_smul₀ hr]

/-- The shrunken set is the image of the set under `shrinkMap`. -/
theorem shrink_eq_image (hr : r ≠ 0) (C : Set (ℂ × ℝ)) : shrink c r C = shrinkMap c r '' C := by
  refine Subset.antisymm (fun q hq => ⟨_, hq, Prod.ext ?_ rfl⟩) (image_subset_iff.2 fun q hq =>
    (mem_shrink_shrinkMap hr).2 hq)
  show c + r • r⁻¹ • (q.1 - c) = q.1
  rw [smul_inv_smul₀ hr, add_sub_cancel]

/-- The distance from the axis is multiplied by `r`. -/
theorem norm_fst_shrinkMap_sub (hr : 0 < r) (q : ℂ × ℝ) :
    ‖(shrinkMap c r q).1 - c‖ = r * ‖q.1‖ := by
  show ‖c + r • q.1 - c‖ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]

/-- The solid cylinder is mapped into itself if the small disc lies in the unit disc. -/
theorem shrinkMap_mem (hr : 0 < r) (hc : ‖c‖ + r ≤ 1) {q : ℂ × ℝ} (hq : q ∈ solidCylinder) :
    shrinkMap c r q ∈ solidCylinder := by
  rw [mem_solidCylinder'] at hq ⊢
  refine ⟨(norm_add_le _ _).trans ?_, hq.2⟩
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith [hq.1]

/-- A homeomorphism of the cylinder that fixes its boundary may be shrunk. -/
theorem exists_bijOn_shrink (hr : 0 < r) (hc : ‖c‖ + r ≤ 1) {f : ℂ × ℝ → ℂ × ℝ}
    (hf : ContinuousOn f solidCylinder) (hb : BijOn f solidCylinder solidCylinder)
    (hf1 : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → f p = p) :
    ∃ g : ℂ × ℝ → ℂ × ℝ, ContinuousOn g solidCylinder ∧ BijOn g solidCylinder solidCylinder ∧
      (∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → g p = p) ∧
      (∀ p, r ≤ ‖p.1 - c‖ → g p = p) ∧
      ∀ p ∈ solidCylinder, g (shrinkMap c r p) = shrinkMap c r (f p) := by
  classical
  set φ := shrinkMap c r with hφ
  set ψ : ℂ × ℝ → ℂ × ℝ := fun q => (r⁻¹ • (q.1 - c), q.2) with hψ
  have hψφ : ∀ q, ψ (φ q) = q := fun q => Prod.ext (by
    show r⁻¹ • (c + r • q.1 - c) = q.1
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']) rfl
  have hφψ : ∀ q, φ (ψ q) = q := fun q => Prod.ext (by
    show c + r • r⁻¹ • (q.1 - c) = q.1
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]) rfl
  have hn : ∀ q, ‖(ψ q).1‖ = r⁻¹ * ‖q.1 - c‖ := fun q => by
    show ‖r⁻¹ • (q.1 - c)‖ = _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  have hψS : ∀ q ∈ solidCylinder, ‖q.1 - c‖ ≤ r → ψ q ∈ solidCylinder := fun q hq h => by
    rw [mem_solidCylinder'] at hq ⊢
    exact ⟨by rwa [hn, inv_mul_le_one₀ hr], hq.2⟩
  set g : ℂ × ℝ → ℂ × ℝ := fun q => if ‖q.1 - c‖ < r then φ (f (ψ q)) else q
  have hg1 : ∀ q, r ≤ ‖q.1 - c‖ → g q = q := fun q h => if_neg h.not_gt
  have hg2 : ∀ q ∈ solidCylinder, ‖q.1 - c‖ ≤ r → g q = φ (f (ψ q)) := fun q hq h => by
    rcases h.lt_or_eq with h1 | h1
    · exact if_pos h1
    · rw [hg1 q h1.ge, hf1 _ (hψS q hq h) (Or.inl (by rw [hn, h1, inv_mul_cancel₀ hr.ne'])), hφψ]
  have hgφ : ∀ p ∈ solidCylinder, g (φ p) = φ (f p) := fun p hp => by
    rw [hg2 _ (shrinkMap_mem hr hc hp) ?_, hψφ]
    rw [norm_fst_shrinkMap_sub hr]
    exact mul_le_of_le_one_right hr.le (mem_solidCylinder'.1 hp).1
  have hne : ∀ p ∈ solidCylinder, ∀ q, ‖p.1 - c‖ < r → r ≤ ‖q.1 - c‖ → g p ≠ g q :=
    fun p hp q h1 h2 h => by
      rw [hg2 p hp h1.le, hg1 q h2] at h
      have h3 := hb.mapsTo (hψS p hp h1.le)
      have h4 : ‖(f (ψ p)).1‖ = 1 := (mem_solidCylinder'.1 h3).1.antisymm (by
        rwa [← h, norm_fst_shrinkMap_sub hr, le_mul_iff_one_le_right hr] at h2)
      have h5 : f (ψ p) = ψ p := hb.injOn h3 (hψS p hp h1.le) (hf1 _ h3 (Or.inl h4))
      rw [h5, hn, inv_mul_eq_one₀ hr.ne'] at h4
      exact h1.ne' h4
  refine ⟨g, ?_, ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun q hq => ?_⟩, fun p hp h => ?_, hg1,
    hgφ⟩
  · have hS : solidCylinder = solidCylinder ∩ {q | ‖q.1 - c‖ ≤ r} ∪
        solidCylinder ∩ {q | r ≤ ‖q.1 - c‖} := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun q _ => le_total ‖q.1 - c‖ r).symm
    have hcl : IsClosed solidCylinder := isClosed_closedBall.prod isClosed_Icc
    rw [hS]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun q hq => hg1 q hq.2)
      (hcl.inter (isClosed_le (by fun_prop) continuous_const))
      (hcl.inter (isClosed_le continuous_const (by fun_prop)))
    have h1 : Continuous φ := by
      show Continuous fun q : ℂ × ℝ => (c + r • q.1, q.2)
      fun_prop
    exact (h1.comp_continuousOn (hf.comp (f := ψ) (by fun_prop) fun q hq =>
      hψS q hq.1 hq.2)).congr fun q hq => hg2 q hq.1 hq.2
  · rcases lt_or_ge ‖p.1 - c‖ r with h | h
    · rw [hg2 p hp h.le]
      exact shrinkMap_mem hr hc (hb.mapsTo (hψS p hp h.le))
    · rwa [hg1 p h]
  · rcases lt_or_ge ‖p.1 - c‖ r with h1 | h1 <;> rcases lt_or_ge ‖q.1 - c‖ r with h2 | h2
    · rw [hg2 p hp h1.le, hg2 q hq h2.le] at h
      exact Function.LeftInverse.injective hφψ (hb.injOn (hψS p hp h1.le) (hψS q hq h2.le)
        (Function.LeftInverse.injective hψφ h))
    · exact absurd h (hne p hp q h1 h2)
    · exact absurd h.symm (hne q hq p h2 h1)
    · rwa [hg1 p h1, hg1 q h2] at h
  · rcases lt_or_ge ‖q.1 - c‖ r with h | h
    · obtain ⟨p, hp, hpq⟩ := hb.surjOn (hψS q hq h.le)
      exact ⟨φ p, shrinkMap_mem hr hc hp, by rw [hgφ p hp, hpq, hφψ]⟩
    · exact ⟨q, hq, hg1 q h⟩
  · rcases lt_or_ge ‖p.1 - c‖ r with h1 | h1
    · have h2 : ‖p.1‖ < 1 := norm_lt_one_of_shrink hr hc (by
        rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr])
      rw [hg2 p hp h1.le, hf1 _ (hψS p hp h1.le) (Or.inr (h.resolve_left h2.ne)), hφψ]
    · exact hg1 p h1

/-- A ball in the cylinder is a ball when the cylinder is shrunk. -/
theorem IsBall.shrink {e : ℂ × ℝ → ℂ × ℝ} (he : IsBall e) (hr : 0 < r) (hc : ‖c‖ + r ≤ 1) :
    IsBall fun q => shrinkMap c r (e q) := by
  obtain ⟨hs, hi, hd, hR⟩ := he
  refine ⟨(contDiff_const.add ((contDiff_fst.comp hs).const_smul r)).prodMk (contDiff_snd.comp hs),
    fun p q h => hi ?_, fun q => ?_, ?_⟩
  · have h := Prod.ext_iff.1 h
    exact Prod.ext (smul_right_injective ℂ hr.ne' (add_left_cancel h.1)) h.2
  · have h : HasFDerivAt (fun q => shrinkMap c r (e q))
        (((r • ContinuousLinearMap.fst ℝ ℂ ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)).comp
          (fderiv ℝ e q)) q :=
      HasFDerivAt.comp (g := shrinkMap c r) q
        (((hasFDerivAt_fst.const_smul r).const_add c).prodMk hasFDerivAt_snd)
        (hs.differentiable (by simp) q).hasFDerivAt
    have hL : Function.Bijective ((r • ContinuousLinearMap.fst ℝ ℂ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℂ ℝ)) :=
      ⟨fun v w hvw => Prod.ext (smul_right_injective ℂ hr.ne' (Prod.ext_iff.1 hvw).1)
        (Prod.ext_iff.1 hvw).2, fun w =>
          ⟨(r⁻¹ • w.1, w.2), Prod.ext (smul_inv_smul₀ hr.ne' w.1) rfl⟩⟩
    rw [h.fderiv]
    exact hL.comp (hd q)
  · rintro _ ⟨q, rfl⟩
    have h := hR (mem_range_self q)
    rw [interior_solidCylinder] at h ⊢
    refine ⟨mem_ball_zero_iff.2 (norm_lt_one_of_shrink hr hc ?_), h.2⟩
    show ‖r⁻¹ • (c + r • (e q).1 - c)‖ < 1
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    exact mem_ball_zero_iff.1 h.1

namespace DecoratedCobordism

variable {P O₁ O₂ O₃ Q₁ Q₂ Q₃ : Set ℂ}

/-- A decorated cobordism `X` and, in the cylinder over the disc of radius `r` about `c`, which `X`
avoids, a small copy of a decorated cobordism `Y` between closed curves. -/
def beside (X : DecoratedCobordism P O₁ O₂) (Y : DecoratedCobordism ∅ Q₁ Q₂) (hr : 0 < r)
    (hc : ‖c‖ + r ≤ 1) (h : ∀ q ∈ X.surface, r ≤ ‖q.1 - c‖) :
    DecoratedCobordism P (O₁ ∪ shrinkCurve c r Q₁) (O₂ ∪ shrinkCurve c r Q₂) where
  surface := X.surface ∪ shrink c r Y.surface
  dots := X.dots ∪ shrink c r Y.dots
  isCobordism := by
    simpa only [union_empty] using isCobordism_union X.isCobordism
      (isCobordism_shrink hr hc Y.isCobordism) (disjoint_shrink hr Y.isCobordism h)
  isVertical := isVertical_union X.isVertical (isVertical_shrink Y.isVertical c r)
  finite_dots := X.finite_dots.union (shrink_eq_image hr.ne' Y.dots ▸ Y.finite_dots.image _)
  dots_subset := union_subset (X.dots_subset.trans (inter_subset_inter_left _ subset_union_left))
    fun q hq => ⟨Or.inr (Y.dots_subset hq).1, by
      have h1 := (Y.dots_subset hq).2
      rw [interior_solidCylinder] at h1 ⊢
      exact ⟨mem_ball_zero_iff.2 (norm_lt_one_of_shrink hr hc (mem_ball_zero_iff.1 h1.1)), h1.2⟩⟩

/-- Stacks side by side are two pairs side by side that are stacked. -/
theorem beside_comp_beside {X : DecoratedCobordism P O₁ O₂} {X' : DecoratedCobordism P O₂ O₃}
    {Y : DecoratedCobordism ∅ Q₁ Q₂} {Y' : DecoratedCobordism ∅ Q₂ Q₃} (hr : 0 < r)
    (hc : ‖c‖ + r ≤ 1) (h : ∀ q ∈ X.surface, r ≤ ‖q.1 - c‖) (h' : ∀ q ∈ X'.surface, r ≤ ‖q.1 - c‖) :
    (X.beside Y hr hc h).comp (X'.beside Y' hr hc h') =
      (X.comp X').beside (Y.comp Y') hr hc fun _ hq => hq.elim (h _) (h' _) :=
  DecoratedCobordism.ext (Set.ext fun _ => or_or_or_comm) (Set.ext fun _ => or_or_or_comm)

variable {X : DecoratedCobordism P O₁ O₂} {Y Y' : DecoratedCobordism ∅ Q₁ Q₂}

/-- An isotopy of the small copy is an isotopy of both. -/
theorem Isotopic.beside (h : Y.Isotopic Y') (hr : 0 < r) (hc : ‖c‖ + r ≤ 1)
    (hX : ∀ q ∈ X.surface, r ≤ ‖q.1 - c‖) :
    (X.beside Y hr hc hX).Isotopic (X.beside Y' hr hc hX) := by
  obtain ⟨H, hH, hb, -, hs, hd⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨g, hg, hgb, hg1, hgX, hgY⟩ := exists_bijOn_shrink hr hc
    (hH.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop) fun p hp => ⟨one, hp⟩)
    (hb 1 one).1 (hb 1 one).2
  have key : ∀ {A B C : Set (ℂ × ℝ)}, A ⊆ X.surface → B ⊆ solidCylinder → H 1 '' B = C →
      g '' (A ∪ shrink c r B) = A ∪ shrink c r C := by
    rintro A B _ hA hB rfl
    rw [image_union, image_congr fun p hp => hgX p (hX p (hA hp)), image_id',
      shrink_eq_image hr.ne', shrink_eq_image hr.ne', image_image, image_image,
      image_congr fun p hp => hgY p (hB hp)]
    rfl
  exact isotopic_of_bijOn hg hgb hg1 (key Subset.rfl Y.surface_subset hs)
    (key X.dots_subset_surface (Y.dots_subset_surface.trans Y.surface_subset) hd)

variable {e : ℂ × ℝ → ℂ × ℝ} {A D : Set (ℂ × ℝ)}

/-- What the small copy looks like in a ball. -/
theorem LooksLike.beside (h : Y.LooksLike e A D) (he : IsBall e) (hr : 0 < r) (hc : ‖c‖ + r ≤ 1)
    (hX : ∀ q ∈ X.surface, r ≤ ‖q.1 - c‖) :
    (X.beside Y hr hc hX).LooksLike (fun q => shrinkMap c r (e q)) A D := by
  have key : ∀ {B C : Set (ℂ × ℝ)}, B ⊆ X.surface →
      (fun q => shrinkMap c r (e q)) ⁻¹' (B ∪ shrink c r C) = e ⁻¹' C := fun {B C} hB => by
    ext q
    show shrinkMap c r (e q) ∈ B ∨ shrinkMap c r (e q) ∈ shrink c r C ↔ e q ∈ C
    rw [mem_shrink_shrinkMap hr.ne', or_iff_right_iff_imp]
    intro h
    exfalso
    have h1 := he.2.2.2 (mem_range_self q)
    rw [interior_solidCylinder] at h1
    have h2 := hX _ (hB h)
    rw [norm_fst_shrinkMap_sub hr] at h2
    nlinarith [mem_ball_zero_iff.1 h1.1]
  exact ⟨(key Subset.rfl).trans h.1, (key X.dots_subset_surface).trans h.2⟩

/-- Where the small copies agree. -/
theorem AgreeOff.beside (h : Y.AgreeOff Y' e) (hr : 0 < r) (hc : ‖c‖ + r ≤ 1)
    (hX : ∀ q ∈ X.surface, r ≤ ‖q.1 - c‖) :
    (X.beside Y hr hc hX).AgreeOff (X.beside Y' hr hc hX) fun q => shrinkMap c r (e q) := by
  have key : ∀ {B C C' : Set (ℂ × ℝ)}, C \ range e = C' \ range e →
      (B ∪ shrink c r C) \ range (fun q => shrinkMap c r (e q)) ⊆ B ∪ shrink c r C' := by
    rintro B C C' hC p ⟨hp | hp, hpe⟩
    · exact Or.inl hp
    · rw [shrink_eq_image hr.ne'] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Or.inr ((mem_shrink_shrinkMap hr.ne').2 (hC.subset ⟨hq, fun ⟨x, hx⟩ =>
        hpe ⟨x, congrArg (shrinkMap c r) hx⟩⟩).1)
  exact ⟨Subset.antisymm (fun p hp => ⟨key h.1 hp, hp.2⟩) fun p hp => ⟨key h.1.symm hp, hp.2⟩,
    Subset.antisymm (fun p hp => ⟨key h.2 hp, hp.2⟩) fun p hp => ⟨key h.2.symm hp, hp.2⟩⟩

end DecoratedCobordism

end ComparisonTheorems.WehrliEmbedded

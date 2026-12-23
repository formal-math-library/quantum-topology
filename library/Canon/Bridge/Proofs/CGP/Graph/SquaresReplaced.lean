/-
Moved diagrams with new parameters on their coupons.
-/
import Canon.Bridge.Proofs.CGP.Graph.Transition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Moved diagrams with new parameters on their coupons

Two smooth parametrisations of one coupon differ by a smooth change of parameter, which keeps
legs attached, in their order. So a diagram without free bases moved by a map of space is a
diagram for any smooth upward parameters of the moved coupons.

## Main results

* `RibbonGraphB.exists_legs_reparam`: legs stay attached under changes of parameter.
* `RibbonGraphB.Diagram.exists_mapSpace_squares`: the moved diagram with the new parameters.
-/

open CategoryTheory MonoidalCategory Set Function Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A change of parameter of a coupon keeps the heights of the two bases. -/
theorem coupon_reparam_snd {ρ : unitSquare ≃ₜ unitSquare}
    (hb : ∀ q : unitSquare, ((ρ q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((ρ q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1)) (top : Bool) (q : unitSquare) :
    (ρ q : ℝ × ℝ).2 = level top ↔ (q : ℝ × ℝ).2 = level top := by
  cases top
  exacts [(hb q).1, (hb q).2]

/-- A function of the height that keeps the interval `[0, 1]` and fixes an end of it has a
derivative at that end that is positive or zero. -/
theorem deriv_nonneg_of_fixes_level {h : ℝ → ℝ} {d : ℝ} {top : Bool}
    (hd : HasDerivAt h d (level top)) (h0 : h (level top) = level top)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, h s ∈ Icc (0 : ℝ) 1) : 0 ≤ d := by
  have ht := hd.tendsto_slope
  cases top
  · simp only [level, Bool.false_eq_true, if_false] at ht h0
    refine ge_of_tendsto (ht.mono_left (nhdsWithin_mono _ (s := Ioi 0)
      fun s (hs : 0 < s) => hs.ne')) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [slope_def_field, h0]
    exact div_nonneg (by linarith [(hm s (Ioo_subset_Icc_self hs)).1]) (by linarith [hs.1])
  · simp only [level, if_true] at ht h0
    refine ge_of_tendsto (ht.mono_left (nhdsWithin_mono _ (s := Iio 1)
      fun s (hs : s < 1) => hs.ne)) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    rw [slope_def_field, h0]
    exact div_nonneg_of_nonpos (by linarith [(hm s (Ioo_subset_Icc_self hs)).2])
      (by linarith [hs.2])

/-- **Legs stay attached under a change of parameter of their coupon**, in their order. -/
theorem exists_legs_reparam {K K' : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hK' : ContDiff ℝ ∞ K') (hi : InjOn K unitSquare)
    (hd : ∀ q ∈ unitSquare, Injective (fderiv ℝ K q))
    (hd' : ∀ q ∈ unitSquare, Injective (fderiv ℝ K' q))
    (h : IsSameCoupon (unitSquare.domRestrict K) (unitSquare.domRestrict K'))
    {β : Type*} {γ ν : β → ℝ → ℝ × ℝ × ℝ} {e : β → Bool} {top : Bool} {bs : List β}
    {xs : List ℝ} (hxs : xs.SortedLT) (hxs' : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1)
    (hleg : List.Forall₂ (fun b x => IsLegAt (γ b) (ν b) K (e b) top x) bs xs) :
    ∃ ys : List ℝ, ys.SortedLT ∧ (∀ y ∈ ys, y ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b y => IsLegAt (γ b) (ν b) K' (e b) top y) bs ys := by
  obtain ⟨σ, hσ, hb, hm⟩ := h
  obtain ⟨L, hL, hLK⟩ := exists_leftInverse_square hK hi hd
  set ρ : ℝ × ℝ → ℝ × ℝ := fun q => L (K' q)
  have hρs : ContDiff ℝ ∞ ρ := hL.comp hK'
  have hρσ : ∀ q : unitSquare, ρ q = σ q := fun q => by
    show L (K' q) = _
    rw [show K' q = K (σ q) from hσ q]
    exact hLK _ (σ q).2
  have hor : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  let pt : ∀ x ∈ Icc (0 : ℝ) 1, unitSquare := fun x hx =>
    ⟨(x, level top), hx, level_mem_Icc top⟩
  -- the base is run from left to right without rest
  have hbase : ∀ x (hx : x ∈ Icc (0 : ℝ) 1), (ρ (x, level top)).2 = level top ∧
      (ρ (x, level top)).1 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    rw [show ρ (x, level top) = σ (pt x hx) from hρσ (pt x hx)]
    exact ⟨(coupon_reparam_snd hb top _).2 rfl, (σ (pt x hx)).2.1⟩
  have hmono : StrictMonoOn (fun x => (ρ (x, level top)).1) (Icc 0 1) := fun x hx y hy hxy => by
    simp only [show ρ (x, level top) = σ (pt x hx) from hρσ (pt x hx),
      show ρ (y, level top) = σ (pt y hy) from hρσ (pt y hy)]
    refine lt_of_le_of_ne (hm _ _ rfl hor hxy.le) fun he => hxy.ne ?_
    refine congrArg (fun q : unitSquare => (q : ℝ × ℝ).1)
      (σ.injective (Subtype.ext (Prod.ext he ?_)))
    rw [(coupon_reparam_snd hb top (pt x hx)).2 rfl, (coupon_reparam_snd hb top (pt y hy)).2 rfl]
  have hsurj : ∀ y ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1,
      ρ (x, level top) = (y, level top) := fun y hy => by
    refine ⟨_, (σ.symm (pt y hy)).2.1, ?_⟩
    have h2 : (σ.symm (pt y hy) : ℝ × ℝ).2 = level top := by
      have h' := coupon_reparam_snd hb top (σ.symm (pt y hy))
      rw [σ.apply_symm_apply] at h'
      exact h'.1 rfl
    rw [← h2, show ((σ.symm (pt y hy) : ℝ × ℝ).1, (σ.symm (pt y hy) : ℝ × ℝ).2) =
      (σ.symm (pt y hy) : ℝ × ℝ) from rfl, hρσ, σ.apply_symm_apply]
    simp [h2, pt]
  choose g hg hgρ using hsurj
  -- the change of parameter at an inner point of the base
  have hattach : ∀ (γ₀ ν₀ : ℝ → ℝ × ℝ × ℝ) (e₀ : Bool) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1),
      IsLegAt γ₀ ν₀ K e₀ top x →
      g x (Ioo_subset_Icc_self hx) ∈ Ioo (0 : ℝ) 1 ∧
        IsLegAt γ₀ ν₀ K' e₀ top (g x (Ioo_subset_Icc_self hx)) := by
    intro γ₀ ν₀ e₀ x hx hl
    set y := g x (Ioo_subset_Icc_self hx)
    have hy : y ∈ Icc (0 : ℝ) 1 := hg x _
    have hρy : ρ (y, level top) = (x, level top) := hgρ x _
    have hcorner : ∀ u : unitSquare, ((u : ℝ × ℝ).1 = 0 ∨ (u : ℝ × ℝ).1 = 1) →
        (u : ℝ × ℝ).2 = level top → (σ u : ℝ × ℝ).1 = (u : ℝ × ℝ).1 := fun u hu1 hu2 => by
      rw [coupon_reparam_corner hb hm u hu1 (hu2 ▸ hor)]
    have hy' : y ∈ Ioo (0 : ℝ) 1 := by
      have hne : ∀ u, (u = 0 ∨ u = 1) → y ≠ u := fun u hu he => by
        have h1 := hρσ (pt y hy)
        rw [show ρ (pt y hy : ℝ × ℝ) = (x, level top) from hρy] at h1
        have h2 := (congrArg Prod.fst h1).trans (hcorner (pt y hy) (he ▸ hu) rfl)
        exact hx.1.ne' (by rcases hu with rfl | rfl <;>
          first | exact h2.trans he | exact absurd (h2.trans he) hx.2.ne)
      exact ⟨lt_of_le_of_ne hy.1 (hne 0 (.inl rfl)).symm, lt_of_le_of_ne hy.2 (hne 1 (.inr rfl))⟩
    refine ⟨hy', ?_⟩
    set q : ℝ × ℝ := (y, level top)
    have hq : q ∈ unitSquare := ⟨hy, level_mem_Icc top⟩
    have hder : fderiv ℝ K' q = (fderiv ℝ K (x, level top)).comp (fderiv ℝ ρ q) := by
      have e : fderiv ℝ (fun p => K (ρ p)) q =
          (fderiv ℝ K (ρ q)).comp (fderiv ℝ ρ q) :=
        fderiv_comp q (hK.differentiable (by simp) _) (hρs.differentiable (by simp) _)
      rw [show ρ q = (x, level top) from hρy] at e
      rw [← e]
      refine Diagram.fderiv_eq_of_eqOn_unitSquare (hK'.differentiable (by simp))
        ((hK.comp hρs).differentiable (by simp)) (fun p hp => ?_) hq
      show K' p = K (ρ p)
      rw [hρσ ⟨p, hp⟩]
      exact hσ ⟨p, hp⟩
    have hinj : Injective (fderiv ℝ ρ q) := fun u v huv => hd' q hq (by
      rw [hder, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv])
    set μ := (fderiv ℝ ρ q (1, 0)).1
    set η := (fderiv ℝ ρ q (0, 1)).2
    set κ := (fderiv ℝ ρ q (0, 1)).1
    have hd1 : HasDerivAt (fun u => ρ (u, level top)) (fderiv ℝ ρ q (1, 0)) y := by
      have hg : HasFDerivAt ρ (fderiv ℝ ρ q) ((fun u : ℝ => (u, level top)) y) :=
        (hρs.differentiable (by simp) q).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := ρ) y hg
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y (level top)))
    have hd2 : HasDerivAt (fun s => ρ (y, s)) (fderiv ℝ ρ q (0, 1)) (level top) := by
      have hg : HasFDerivAt ρ (fderiv ℝ ρ q) ((fun s : ℝ => (y, s)) (level top)) :=
        (hρs.differentiable (by simp) q).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := ρ) (level top) hg
        ((hasDerivAt_const (level top) y).prodMk (hasDerivAt_id (level top)))
    have hd11 : HasDerivAt (fun u => (ρ (u, level top)).1) μ y :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hd1
    have hd12 : HasDerivAt (fun u => (ρ (u, level top)).2) (fderiv ℝ ρ q (1, 0)).2 y :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hd1
    have hd22 : HasDerivAt (fun s => (ρ (y, s)).2) η (level top) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (level top) hd2
    have h10 : fderiv ℝ ρ q (1, 0) = μ • ((1 : ℝ), (0 : ℝ)) := by
      have h0 : (fderiv ℝ ρ q (1, 0)).2 = 0 :=
        hd12.unique ((hasDerivAt_const _ (level top)).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hy'.1 hy'.2) fun u hu =>
            (hbase u (Ioo_subset_Icc_self hu)).1))
      exact Prod.ext (by simp [μ]) (by simp [h0])
    have h01 : fderiv ℝ ρ q (0, 1) = κ • ((1 : ℝ), (0 : ℝ)) + η • ((0 : ℝ), (1 : ℝ)) :=
      Prod.ext (by simp [κ]) (by simp [η])
    have hμ : 0 < μ := by
      refine lt_of_le_of_ne ?_ fun h0 => ?_
      · refine ge_of_tendsto (hd11.tendsto_slope.mono_left
          (nhdsWithin_mono _ (s := Ioi y) fun u (hu : y < u) => hu.ne')) ?_
        filter_upwards [Ioo_mem_nhdsGT hy'.2] with u hu
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.2 (hmono hy ⟨hy.1.trans hu.1.le, hu.2.le⟩ hu.1).le)
          (sub_nonneg.2 hu.1.le)
      · rw [← h0, zero_smul] at h10
        exact one_ne_zero (congrArg Prod.fst (hinj (h10.trans (map_zero _).symm)))
    have hη : 0 < η := by
      refine lt_of_le_of_ne (deriv_nonneg_of_fixes_level (top := top) hd22
        (hbase y hy).1 fun s hs => ?_) fun h0 => ?_
      · rw [hρσ ⟨(y, s), hy, hs⟩]
        exact (σ ⟨(y, s), hy, hs⟩).2.2
      · have hz : fderiv ℝ ρ q (κ, -μ) = fderiv ℝ ρ q 0 := by
          rw [show ((κ, -μ) : ℝ × ℝ) = κ • (1, 0) + (-μ) • (0, 1) by simp, map_add, map_smul,
            map_smul, h10, h01, ← h0, map_zero]
          simp [Prod.ext_iff]
          ring
        exact hμ.ne' (neg_eq_zero.1 (congrArg Prod.snd (hinj hz)))
    set A := fderiv ℝ K (x, level top) (1, 0)
    set B := fderiv ℝ K (x, level top) (0, 1)
    have e10 : fderiv ℝ K' q (1, 0) = μ • A := by
      rw [hder, ContinuousLinearMap.comp_apply, h10, map_smul]
    have e01 : fderiv ℝ K' q (0, 1) = κ • A + η • B := by
      rw [hder, ContinuousLinearMap.comp_apply, h01, map_add, map_smul, map_smul]
    obtain ⟨h1, ⟨a, b, hbpos, h2⟩, h3⟩ := hl
    refine ⟨h1.trans ?_, ⟨a / μ - b * outward top * κ / (μ * η), b / η, div_pos hbpos hη,
      h2.trans ?_⟩, ?_⟩
    · rw [show K' (y, level top) = K (σ (pt y hy)) from hσ (pt y hy), ← hρσ,
        show ρ (pt y hy : ℝ × ℝ) = (x, level top) from hρy]
    · rw [show fderiv ℝ K' (y, level top) (1, 0) = μ • A from e10,
        show fderiv ℝ K' (y, level top) (0, 1) = κ • A + η • B from e01]
      show a • A + (b * outward top) • B = _
      simp only [smul_add, smul_smul, ← add_assoc, ← add_smul]
      congr 2 <;> field_simp <;> ring
    · rw [show fderiv ℝ K' (y, level top) (1, 0) = μ • A from e10,
        show fderiv ℝ K' (y, level top) (0, 1) = κ • A + η • B from e01]
      have e : det3 (μ • A) (κ • A + η • B) (ν₀ (level e₀)) =
          (μ * η) * det3 A B (ν₀ (level e₀)) := by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e]
      exact mul_pos (mul_pos hμ hη) h3
  -- all the legs
  classical
  let g' : ℝ → ℝ := fun x => if hx : x ∈ Icc (0 : ℝ) 1 then g x hx else x
  have hg' : ∀ x (hx : x ∈ Ioo (0 : ℝ) 1), g' x = g x (Ioo_subset_Icc_self hx) := fun x hx =>
    dif_pos (Ioo_subset_Icc_self hx)
  rw [List.forall₂_iff_zip] at hleg
  refine ⟨xs.map g', List.Pairwise.sortedLT (List.pairwise_map.2
    (hxs.pairwise.imp_of_mem fun {x x'} hx hx' hlt => ?_)), fun y hy => ?_, ?_⟩
  · rw [hg' x (hxs' x hx), hg' x' (hxs' x' hx')]
    refine (hmono.lt_iff_lt (hg _ _) (hg _ _)).1 ?_
    simp only [hgρ]
    exact hlt
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hz : (bs[i]'(hleg.1 ▸ hi), xs[i]) ∈ bs.zip xs :=
      List.mem_iff_getElem.2 ⟨i, by simp [hleg.1, hi], by simp⟩
    rw [hg' _ (hxs' _ hx)]
    exact (hattach _ _ _ _ (hxs' _ hx) (hleg.2 hz)).1
  · rw [List.forall₂_map_right_iff, List.forall₂_iff_zip]
    refine ⟨hleg.1, fun {b x} hbx => ?_⟩
    have hx := (List.of_mem_zip hbx).2
    rw [hg' _ (hxs' _ hx)]
    exact (hattach _ _ _ _ (hxs' _ hx) (hleg.2 hbx)).2

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A moved diagram with new parameters on its coupons.** A diagram without free bases, moved
by a map of space that is injective with positive determinant on it, is a diagram for every
choice of smooth upward parameters of the moved coupons. -/
theorem exists_mapSpace_squares
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : InjOn Θ D.support) (hcube : ∀ q ∈ D.support, Θ q ∈ openCube)
    (hdet : ∀ q ∈ D.support, 0 < det3 (fderiv ℝ Θ q (1, 0, 0)) (fderiv ℝ Θ q (0, 1, 0))
      (fderiv ℝ Θ q (0, 0, 1)))
    {κ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (hκd : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (κ c) q))
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (κ c) q (0, 1)).2.2)
    (hsame : ∀ c, IsSameCoupon (Θ ∘ unitSquare.domRestrict (D.plaque c))
      (unitSquare.domRestrict (κ c))) :
    ∃ R : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      R.figure.1 = (D.figure.map Θ).1 ∧
      R.figure.2 = range fun c => (unitSquare.domRestrict (κ c), Arrow.mk (D.colouring.coupon c))
    := by
  have hΘd : ∀ p, DifferentiableAt ℝ Θ p := fun p => hΘ.differentiable (by simp) p
  have hΘi : ∀ q ∈ D.support, Injective (fderiv ℝ Θ q) := fun q hq =>
    injective_of_det3_pos _ (hdet q hq)
  choose σ hσ hσb hσm using hsame
  have hκeq : ∀ c (q : unitSquare), κ c q = Θ (D.plaque c (σ c q)) := fun c q => hσ c q
  have hempty : ∀ top : Bool,
      (if top then (Boundary.empty : Boundary C) else Boundary.empty).pts = ∅ :=
    fun top => by cases top <;> rfl
  let R : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r s => Θ (D.strand r s)
      framing := fun r s => fderiv ℝ Θ (D.strand r s) (D.framing r s)
      plaque := κ
      boundary_covered := fun top a ha => by
        rw [hempty] at ha
        exact ha.elim
      plaque_upward := hup
      strand_contDiff := fun r => hΘ.comp (D.strand_contDiff r)
      framing_contDiff := fun r =>
        contDiff_fderiv_comp_apply hΘ (D.strand_contDiff r) (D.framing_contDiff r)
      plaque_contDiff := hκ
      framing_independent := fun r s hs => by
        rw [deriv_comp_space (hΘd _) ((D.strand_contDiff r).differentiable (by simp) _)]
        have h := D.framing_independent r s hs
        rw [LinearIndependent.pair_iff] at h ⊢
        intro a b hab
        refine h a b (hΘi _ (D.strand_mem_support r hs) ?_)
        rw [map_add, map_smul, map_smul, map_zero, hab]
      plaque_immersion := hκd
      annular_periodic := fun r hr =>
        ⟨fun s => by simp only [(D.annular_periodic r hr).1 s],
          fun s => by simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]⟩
      strand_injective := fun r r' s s' hs hs' h =>
        D.strand_injective r r' s s' hs hs'
          (hinj (D.strand_mem_support r hs) (D.strand_mem_support r' hs') h)
      plaque_injective := fun c c' q q' hq hq' h => by
        rw [hκeq c ⟨q, hq⟩, hκeq c' ⟨q', hq'⟩] at h
        obtain ⟨rfl, h2⟩ := D.plaque_injective c c' _ _ (σ c ⟨q, hq⟩).2 (σ c' ⟨q', hq'⟩).2
          (hinj (D.plaque_mem_support c (σ c _).2) (D.plaque_mem_support c' (σ c' _).2) h)
        exact ⟨rfl, congrArg Subtype.val ((σ c).injective (Subtype.ext h2))⟩
      strand_plaque := fun r c s q hs hq h => by
        rw [hκeq c ⟨q, hq⟩] at h
        obtain ⟨e, top, hl, hse, hqt⟩ := D.strand_plaque r c s _ hs (σ c ⟨q, hq⟩).2
          (hinj (D.strand_mem_support r hs) (D.plaque_mem_support c (σ c _).2) h)
        exact ⟨e, top, hl, hse, (coupon_reparam_snd (hσb c) top ⟨q, hq⟩).1 hqt⟩
      legs_attached := fun c top => by
        obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
        refine exists_legs_reparam (K := fun q => Θ (D.plaque c q))
          (hΘ.comp (D.plaque_contDiff c)) (hκ c) (fun q hq q' hq' h => ?_) (fun q hq => ?_)
          (hκd c) ⟨σ c, hσ c, hσb c, hσm c⟩
          (γ := fun b : Fin D.graph.ribbons × Bool => fun s => Θ (D.strand b.1 s))
          (ν := fun b s => fderiv ℝ Θ (D.strand b.1 s) (D.framing b.1 s)) (e := fun b => b.2)
          h1 h2 ?_
        · exact (D.plaque_injective c c q q' hq hq'
            (hinj (D.plaque_mem_support c hq) (D.plaque_mem_support c hq') h)).2
        · intro u v huv
          rw [fderiv_comp_space (hΘd _) ((D.plaque_contDiff c).differentiable (by simp) q),
            fderiv_comp_space (hΘd _) ((D.plaque_contDiff c).differentiable (by simp) q)] at huv
          exact D.plaque_immersion c q hq (hΘi _ (D.plaque_mem_support c hq) huv)
        · rw [List.forall₂_iff_zip] at h3 ⊢
          refine ⟨h3.1, fun {b x} hbx => ?_⟩
          have hx := h2 x (List.of_mem_zip hbx).2
          exact (h3.2 hbx).mapSpace (hΘ.differentiable (by simp))
            (hdet _ (D.plaque_mem_support c ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩))
            ((D.strand_contDiff b.1).differentiable (by simp))
            ((D.plaque_contDiff c).differentiable (by simp))
      strand_mem_openCube := fun r s hs _ => hcube _ (D.strand_mem_support r hs)
      plaque_mem_openCube := fun c q hq => by
        rw [hκeq c ⟨q, hq⟩]
        exact hcube _ (D.plaque_mem_support c (σ c _).2)
      free_end := fun b hb => by
        obtain ⟨top, a, ha, -⟩ := D.free_end b hb
        rw [hempty] at ha
        exact ha.elim }
  refine ⟨R, ?_, rfl⟩
  ext z
  simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
    simp only [R, map_add, map_smul]
    rw [deriv_comp_space (hΘd _) ((D.strand_contDiff r).differentiable (by simp) _)]
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
    simp only [R, map_add, map_smul]
    rw [deriv_comp_space (hΘd _) ((D.strand_contDiff r).differentiable (by simp) _)]

end Diagram

end RibbonGraphB

end

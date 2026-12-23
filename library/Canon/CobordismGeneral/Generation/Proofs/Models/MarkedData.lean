import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Generation.Proofs.Models.Profile
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled

/-!
# Critical data of members with marks for positions

The members of the models have for positions the marks of their coordinates, so near a point each
frame chart is the graph of the times over its coordinates, read through the inverse of the mark.
Hence at a critical point of a chart the last time is critical in the coordinates, and the Hessian
of the data is the second derivative there on the vectors of the frame; on the kernel the cubic
term is the third derivative along the line.

## Main results

* `CobordismGeneral.IsFrameChart.critical_of_markPoint`, `cubic_of_markPoint`: the data of a
  chart.
* `CobordismGeneral.Generation.IsProfileModel.data_of_criticalChart`, `exists_criticalChart`:
  the critical points of a profile model and their data.
* `CobordismGeneral.Generation.IsProfileModel.hasCriticalPointsIn`: the critical points of the
  families of a profile model.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- The point with given coordinates on a member with marks for positions. -/
abbrev markedPoint (t : Coord (n + 1) → Coord (n + 1)) (w : Coord (n + 1)) : Ambient (n + 1) :=
  inclLinear (n + 1) (n + 1 + 1) (Patches.markPoint 0 w, t w)

/-- The last time of a chart of a marked member, read in the coordinates. -/
theorem _root_.CobordismGeneral.IsFrameChart.exists_reading_markPoint {S : Set (Ambient (n + 1))}
    {t : Coord (n + 1) → Coord (n + 1)} {T : Coord (n + 1) → ℝ} {u : Coord (n + 1)}
    {F : Fin (n + 1) → Coord (n + 1)} {v : Fin (n + 1) → Ambient (n + 1)}
    {c : Coord (n + 1) → Ambient (n + 1)} (hS : S ⊆ range (markedPoint t))
    (hTt : ∀ w, t w (Fin.last n) = T w)
    (hv : ∀ i, (projLinear (n + 1) (n + 1 + 1) (v i)).1 =
      fderiv ℝ (Patches.markPoint 0) u (F i)) (hc : IsFrameChart S (markedPoint t u) v c) :
    ∃ ψ : Coord (n + 1) → Coord (n + 1), ψ 0 = u ∧ ContDiffAt ℝ 3 ψ 0 ∧
      fderiv ℝ ψ 0 = frameMap F ∧ (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] T ∘ ψ := by
  let ψ : Coord (n + 1) → Coord (n + 1) := fun ξ r ↦ Real.tan ((c ξ).1 (r + 1 : ℕ))
  have hmark : ∀ w (r : Fin (n + 1)), (markedPoint t w).1 (r + 1 : ℕ) = Real.arctan (w r) :=
    fun w r ↦ by
      have h : (r : ℕ) + 1 < n + 1 + 1 := by omega
      simp only [markedPoint, inclLinear, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply, h, ↓reduceDIte, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst']
      exact Fin.cons_succ (α := fun _ ↦ ℝ) _ (fun r ↦ Real.arctan (w r)) r
  have hleft : ∀ ξ w, c ξ = markedPoint t w → ψ ξ = w := fun ξ w h ↦ funext fun r ↦ by
    simp [ψ, h, hmark, Real.tan_arctan]
  have hψ₀ : ψ 0 = u := hleft _ _ hc.apply_zero
  have hev : ∀ᶠ ξ in 𝓝 (0 : Coord (n + 1)), c ξ = markedPoint t (ψ ξ) := by
    filter_upwards [hc.eventually_mem] with ξ hξ
    obtain ⟨w, hw⟩ := hS hξ
    rw [hleft ξ w hw.symm, hw]
  have hψ : ContDiffAt ℝ 3 ψ 0 := by
    refine contDiffAt_pi.2 fun r ↦ ?_
    refine (Real.contDiffAt_tan.2 ?_).comp (0 : Coord (n + 1))
      ((hc.contDiffAt_fst (r + 1 : ℕ)).of_le (WithTop.coe_le_coe.2 le_top))
    rw [hc.apply_zero, hmark]
    exact (Real.cos_arctan_pos _).ne'
  have hψd : fderiv ℝ ψ 0 = frameMap F := by
    have hm : HasFDerivAt (Patches.markPoint (n := n + 1) 0)
        (fderiv ℝ (Patches.markPoint 0) u) (ψ 0) := by
      rw [hψ₀]
      exact ((Patches.contDiff_markPoint 0).differentiable (by simp) u).hasFDerivAt
    have h₁ := hm.comp (0 : Coord (n + 1)) (hψ.differentiableAt (by simp)).hasFDerivAt
    have h₂ := (ContinuousLinearMap.fst ℝ (Fin (n + 1 + 1) → ℝ) (Fin (n + 1) → ℝ)).hasFDerivAt.comp
      (0 : Coord (n + 1)) (hc.hasFDerivAt_projLinear (n + 1 + 1))
    have he : Patches.markPoint 0 ∘ ψ =ᶠ[𝓝 0] fun ξ ↦ (projLinear (n + 1) (n + 1 + 1) (c ξ)).1 := by
      filter_upwards [hev] with ξ hξ
      rw [hξ, projLinear_inclLinear]
      rfl
    refine ContinuousLinearMap.ext fun x ↦ Patches.injective_fderiv_markPoint 0 u ?_
    have h := DFunLike.congr_fun ((h₂.congr_of_eventuallyEq he).unique h₁) x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', frameMap_apply,
      Prod.fst_sum, Prod.smul_fst, hv] at h
    rw [← h, frameMap_apply, map_sum]
    simp
  have hlast : (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] T ∘ ψ := by
    filter_upwards [hev] with ξ hξ
    rw [hξ, comp_apply, ← hTt]
    rfl
  exact ⟨ψ, hψ₀, hψ, hψd, hlast⟩

omit [TopologicalSpace L] in
/-- **Critical data of a marked member.** At a critical point of a frame chart, with frame the
images of independent vectors, the last time is critical in the coordinates, and the Hessian of
the data is its second derivative on the images of the vectors. -/
theorem _root_.CobordismGeneral.IsFrameChart.critical_of_markPoint {S : Set (Ambient (n + 1))}
    {t : Coord (n + 1) → Coord (n + 1)} {T : Coord (n + 1) → ℝ} {u : Coord (n + 1)}
    {F : Fin (n + 1) → Coord (n + 1)} {v : Fin (n + 1) → Ambient (n + 1)}
    {c : Coord (n + 1) → Ambient (n + 1)} (hS : S ⊆ range (markedPoint t))
    (hT : ContDiffAt ℝ 3 T u) (hTt : ∀ w, t w (Fin.last n) = T w)
    (hv : ∀ i, (projLinear (n + 1) (n + 1 + 1) (v i)).1 =
      fderiv ℝ (Patches.markPoint 0) u (F i)) (hF : LinearIndependent ℝ F)
    (hc : IsFrameChart S (markedPoint t u) v c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    fderiv ℝ T u = 0 ∧ ∀ (a : L) (x y : Coord (n + 1)), (criticalData c a).hessian x y =
      fderiv ℝ (fderiv ℝ T) u (frameMap F x) (frameMap F y) := by
  obtain ⟨ψ, hψ₀, hψ, hψd, hlast⟩ := hc.exists_reading_markPoint hS hTt hv
  have hT₀ : fderiv ℝ T u = 0 := by
    have hsurj : Surjective (frameMap F) := (bijective_frameMap hF).2
    rw [hlast.fderiv_eq, fderiv_comp 0 (hψ₀.symm ▸ hT.differentiableAt (by simp))
      (hψ.differentiableAt (by simp)), hψ₀, hψd] at hcrit
    refine ContinuousLinearMap.ext fun z ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj z
    exact DFunLike.congr_fun hcrit x
  refine ⟨hT₀, fun a x y ↦ ?_⟩
  rw [criticalData_eq_ofJet hc.contDiffAt_snd]
  change fderiv ℝ (fderiv ℝ fun ξ ↦ (c ξ).2 (Fin.last n)) 0 x y = _
  rw [hlast.fderiv.fderiv_eq, DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
    (hψ₀.symm ▸ hT) hψ (hψ₀.symm ▸ hT₀), hψ₀, hψd]

omit [TopologicalSpace L] in
/-- **The cubic term of a marked member.** On the kernel of the Hessian it is the third derivative
of the last time along the line in the coordinates. -/
theorem _root_.CobordismGeneral.IsFrameChart.cubic_of_markPoint {S : Set (Ambient (n + 1))}
    {t : Coord (n + 1) → Coord (n + 1)} {T : Coord (n + 1) → ℝ} {u : Coord (n + 1)}
    {F : Fin (n + 1) → Coord (n + 1)} {v : Fin (n + 1) → Ambient (n + 1)}
    {c : Coord (n + 1) → Ambient (n + 1)} (hS : S ⊆ range (markedPoint t))
    (hT : ContDiffAt ℝ 3 T u) (hTt : ∀ w, t w (Fin.last n) = T w)
    (hv : ∀ i, (projLinear (n + 1) (n + 1 + 1) (v i)).1 =
      fderiv ℝ (Patches.markPoint 0) u (F i))
    (hc : IsFrameChart S (markedPoint t u) v c) (hT₀ : fderiv ℝ T u = 0) {x : Coord (n + 1)}
    (hx : ∀ y, fderiv ℝ (fderiv ℝ T) u (frameMap F x) y = 0) (a : L) :
    (criticalData c a).cubic x = iteratedDeriv 3 (fun r : ℝ ↦ T (u + r • frameMap F x)) 0 := by
  obtain ⟨ψ, hψ₀, hψ, hψd, hlast⟩ := hc.exists_reading_markPoint hS hTt hv
  subst hψ₀
  have hline : Tendsto (fun r : ℝ ↦ r • x) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ x)
  let A : Coord (n + 1) → Coord (n + 1) := fun ξ ↦ ψ 0 + ξ
  have hA₀ : A 0 = ψ 0 := add_zero _
  have hA : ContDiffAt ℝ 3 A 0 := contDiffAt_const.add contDiffAt_id
  have hAd : fderiv ℝ A 0 = ContinuousLinearMap.id ℝ (Coord (n + 1)) :=
    ((hasFDerivAt_id (0 : Coord (n + 1))).const_add (ψ 0)).fderiv
  refine ((hlast.comp_tendsto hline).iteratedDeriv_eq 3).trans ?_
  refine (DimensionTwo.Framed.iteratedDeriv_three_line hT hψ hT₀ fun y ↦ by rw [hψd, hx]).trans
    (Eq.trans ?_ (DimensionTwo.Framed.iteratedDeriv_three_line (t := T) (ψ := A) (hA₀.symm ▸ hT) hA
      (hA₀.symm ▸ hT₀) (v := frameMap F x) fun y ↦ by
        rw [hA₀, hAd, ContinuousLinearMap.id_apply, hx]).symm)
  rw [hA₀, hAd, hψd, ContinuousLinearMap.id_apply]

variable {d m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (d + 1) → ℕ} {D : MovingGrid P k}
  {R : Rows P d} {μ : Coord d × P → ℝ} {B : Forms P d}
  {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}

/-- The second derivative of the last time of a profile model. -/
theorem fderiv_fderiv_profileLast (hμ : IsSmoothAlongFibres μ univ) (p : P)
    (u x y : Coord (d + 1)) :
    fderiv ℝ (fderiv ℝ fun w ↦ profileLast R μ B (w, p)) u x y =
      fderiv ℝ (fderiv ℝ fun z ↦ μ (z, p)) (R p u) (R p x) (R p y) + (B p x y + B p y x) := by
  let f : Coord d → ℝ := fun z ↦ μ (z, p)
  have hf : ContDiff ℝ 2 f :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hμ.1 (z, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ∀ w, HasFDerivAt (fun w ↦ profileLast R μ B (w, p))
      ((fderiv ℝ f (R p w)).comp (R p) + (B p + (B p).flip) w) w := fun w ↦ by
    refine ((hf.differentiable (by simp) _).hasFDerivAt.comp w (R p).hasFDerivAt).add ?_
    exact ((B p).hasFDerivAt.clm_apply (hasFDerivAt_id w)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have h₂ : HasFDerivAt (fun w ↦ (fderiv ℝ f (R p w)).comp (R p) + (B p + (B p).flip) w)
      (((ContinuousLinearMap.compL ℝ (Coord (d + 1)) (Coord d) ℝ).flip (R p)).comp
        ((fderiv ℝ (fderiv ℝ f) (R p u)).comp (R p)) + (B p + (B p).flip)) u :=
    (((ContinuousLinearMap.compL ℝ (Coord (d + 1)) (Coord d) ℝ).flip (R p)).hasFDerivAt.comp u
      (((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _).hasFDerivAt.comp u
        (R p).hasFDerivAt)).add (B p + (B p).flip).hasFDerivAt
  rw [funext fun w ↦ (hd w).fderiv, h₂.fderiv]
  simp [f]

/-- Along a line the third derivative of the last time is that of the profile. -/
theorem iteratedDeriv_profileLast_line (hμ : IsSmoothAlongFibres μ univ) (p : P)
    (u y : Coord (d + 1)) :
    iteratedDeriv 3 (fun r : ℝ ↦ profileLast R μ B (u + r • y, p)) 0 =
      iteratedDeriv 3 (fun r : ℝ ↦ μ (R p u + r • R p y, p)) 0 := by
  have e : (fun r : ℝ ↦ profileLast R μ B (u + r • y, p)) = fun r ↦
      μ (R p u + r • R p y, p) +
        (B p u u + r * (B p u y + B p y u) + r ^ 2 * B p y y) := funext fun r ↦ by
    simp only [profileLast, map_add, map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hf : ContDiffAt ℝ 3 (fun r : ℝ ↦ μ (R p u + r • R p y, p)) 0 :=
    ((hμ.1 (R p u + (0 : ℝ) • R p y, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)).comp
      (g := fun z : Coord d ↦ μ (z, p)) (0 : ℝ)
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hd : deriv (fun r : ℝ ↦ B p u u + r * (B p u y + B p y u) + r ^ 2 * B p y y) =
      fun r ↦ B p u y + B p y u + 2 * B p y y * r := funext fun r ↦ by
    refine (((((hasDerivAt_id r).mul_const _).const_add _).add
      ((hasDerivAt_pow 2 r).mul_const _)).congr_deriv ?_).deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [e, ← Pi.add_def, iteratedDeriv_add hf (by fun_prop)]
  simp [iteratedDeriv_succ', hd]

variable [T2Space P] (h : IsProfileModel D R μ B F o)
  {tag : Fin o.toList.length → Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
  (ha : ∀ i, ContinuousOn (tag i) ((profilePatches R μ B D F o).dom i))
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

include h in
/-- **The data of a critical chart of a profile model**: the coordinates are critical, the label
is that of the model, the Hessian is the second derivative of the profile on the rows plus twice
the form, and the cubic term on its kernel the third derivative of the profile along the rows. -/
theorem IsProfileModel.data_of_criticalChart (p : (Sites.labelled h.isPlaced ha g).family.total)
    {c : Coord (d + 1) → Ambient (d + 1)}
    (hc : IsFrameChart (fibre (Sites.labelled h.isPlaced ha g).family.total p.1.2) p.1.1
      (value (Sites.labelled h.isPlaced ha g) p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last d)) 0 = 0) {i : Fin o.toList.length}
    {u : Coord (d + 1)} (hu : profileTimes R μ B (u, g p.1.2) ∈ D.span (g p.1.2))
    (he : (profilePatches R μ B D F o).point i (u, g p.1.2) = p.1.1) :
    (∀ v, profileDeriv R μ B (u, g p.1.2) v (Fin.last d) = 0) ∧
      (value (Sites.labelled h.isPlaced ha g) p).2 = tag i (u, g p.1.2) ∧
      (∀ x y, (criticalData c (value (Sites.labelled h.isPlaced ha g) p).2).hessian x y =
        fderiv ℝ (fderiv ℝ fun z ↦ μ (z, g p.1.2)) (R (g p.1.2) u)
            (R (g p.1.2) (frameMap (F (u, g p.1.2)) x))
            (R (g p.1.2) (frameMap (F (u, g p.1.2)) y)) +
          (B (g p.1.2) (frameMap (F (u, g p.1.2)) x) (frameMap (F (u, g p.1.2)) y) +
            B (g p.1.2) (frameMap (F (u, g p.1.2)) y) (frameMap (F (u, g p.1.2)) x))) ∧
      ∀ x, (∀ y, (criticalData c (value (Sites.labelled h.isPlaced ha g) p).2).hessian x y = 0) →
        (criticalData c (value (Sites.labelled h.isPlaced ha g) p).2).cubic x =
          iteratedDeriv 3 (fun r : ℝ ↦
            μ (R (g p.1.2) u + r • R (g p.1.2) (frameMap (F (u, g p.1.2)) x), g p.1.2)) 0 := by
  rw [Sites.value_labelled h.isPlaced ha g p hu he] at hc ⊢
  have hS : fibre (Sites.labelled h.isPlaced ha g).family.total p.1.2 ⊆
      range (markedPoint fun w ↦ profileTimes R μ B (w, g p.1.2)) := fun e hee ↦ by
    obtain ⟨i', w, -, hw⟩ := (h.isPlaced.mem_total_family_iff g (e, p.1.2)).1 hee
    exact ⟨w, hw⟩
  have hT : ContDiffAt ℝ 3 (fun w ↦ profileLast R μ B (w, g p.1.2)) u :=
    ((((ContinuousLinearMap.proj (Fin.last d)).comp (ContinuousLinearMap.snd ℝ
      (Fin (d + 1 + 1) → ℝ) (Fin (d + 1) → ℝ))).contDiff.contDiffAt.comp u
        ((isSmoothAlongFibres_profileTimes (L := R) (B := B) h.smooth).1 (u, g p.1.2)
          trivial)).of_le (WithTop.coe_le_coe.2 le_top)).congr_of_eventuallyEq
            (Eventually.of_forall fun w ↦ (profileTimes_last R μ B (w, g p.1.2)).symm)
  have hder : (profilePatches R μ B D F o).deriv i (u, g p.1.2) =
      (fderiv ℝ (Patches.markPoint 0) u).prod (profileDeriv R μ B (u, g p.1.2)) :=
    (hasFDerivAt_profileParam h.smooth (u, g p.1.2)).fderiv
  rw [← he] at hc
  have hv : ∀ j, (projLinear (d + 1) (d + 1 + 1) (inclLinear (d + 1) (d + 1 + 1)
      ((profilePatches R μ B D F o).deriv i (u, g p.1.2) (F (u, g p.1.2) j)))).1 =
      fderiv ℝ (Patches.markPoint 0) u (F (u, g p.1.2) j) := fun j ↦ by
    rw [projLinear_inclLinear, hder]
    rfl
  have hTt := fun w ↦ profileTimes_last R μ B (w, g p.1.2)
  obtain ⟨h₀, hH⟩ := hc.critical_of_markPoint (L := Fin (d + 1) → Coord (d + 1)) hS hT hTt
    (F := F (u, g p.1.2)) hv (h.frame_indep _ hu) hcrit
  refine ⟨fun v ↦ ?_, rfl, fun x y ↦ by rw [hH, fderiv_fderiv_profileLast h.smooth],
    fun x hx ↦ ?_⟩
  · have hl := ((hasFDerivAt_pi'.1
      ((hasFDerivAt_profileParam (L := R) (B := B) h.smooth (u, g p.1.2)).snd))
        (Fin.last d)).fderiv
    simp only [profileTimes_last] at hl
    exact (DFunLike.congr_fun hl v).symm.trans (DFunLike.congr_fun h₀ v)
  · have hsurj : Surjective (frameMap (F (u, g p.1.2))) :=
      (bijective_frameMap (h.frame_indep _ hu)).2
    rw [hc.cubic_of_markPoint (L := Fin (d + 1) → Coord (d + 1)) hS hT hTt hv h₀ (x := x)
      (fun z ↦ by
        obtain ⟨y, rfl⟩ := hsurj z
        rw [← hH (tag i (u, g p.1.2))]
        exact hx y),
      iteratedDeriv_profileLast_line h.smooth]

include h in
/-- A critical point of the last time of a profile model over the box gives a critical chart of
its families. -/
theorem IsProfileModel.exists_criticalChart (i : Fin o.toList.length)
    (s : Canon.TopologicalSimplex a.len) {u : Coord (d + 1)}
    (hu : profileTimes R μ B (u, g s) ∈ D.span (g s))
    (hcrit : ∀ v, profileDeriv R μ B (u, g s) v (Fin.last d) = 0) :
    ∃ (p : (Sites.labelled h.isPlaced ha g).family.total) (c : Coord (d + 1) → Ambient (d + 1)),
      p.1.2 = s ∧ (profilePatches R μ B D F o).point i (u, g s) = p.1.1 ∧
      IsFrameChart (fibre (Sites.labelled h.isPlaced ha g).family.total p.1.2) p.1.1
        (value (Sites.labelled h.isPlaced ha g) p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last d)) 0 = 0 := by
  let p : (Sites.labelled h.isPlaced ha g).family.total :=
    ⟨((profilePatches R μ B D F o).point i (u, g s), s),
      (h.isPlaced.mem_total_family_iff g _).2 ⟨i, u, hu, rfl⟩⟩
  obtain ⟨c, hc⟩ := exists_isFrameChart (Sites.labelled h.isPlaced ha g) p
  refine ⟨p, c, rfl, rfl, hc, (fderiv_time_eq_zero_iff hc _).2 fun j ↦ ?_⟩
  rw [Sites.value_labelled h.isPlaced ha g p (i := i) (u := u) hu rfl]
  change ((profilePatches R μ B D F o).deriv i (u, g s) (F (u, g s) j)).2 (Fin.last d) = 0
  rw [show (profilePatches R μ B D F o).deriv i (u, g s) = _ from
    (hasFDerivAt_profileParam h.smooth (u, g s)).fderiv]
  exact hcrit _

include h in
/-- **The critical points of a profile model**, over the parameters of the families. -/
theorem IsProfileModel.hasCriticalPointsIn_range {Q : CriticalData (d + 1) → Prop}
    (hQ : ∀ i u p, p ∈ Set.range g → profileTimes R μ B (u, p) ∈ D.span p →
      (∀ v, profileDeriv R μ B (u, p) v (Fin.last d) = 0) → ∀ J : CriticalData (d + 1),
      J.label = tag i (u, p) → (∀ x y, J.hessian x y =
        fderiv ℝ (fderiv ℝ fun z ↦ μ (z, p)) (R p u) (R p (frameMap (F (u, p)) x))
            (R p (frameMap (F (u, p)) y)) +
          (B p (frameMap (F (u, p)) x) (frameMap (F (u, p)) y) +
            B p (frameMap (F (u, p)) y) (frameMap (F (u, p)) x))) →
      (∀ x, (∀ y, J.hessian x y = 0) → J.cubic x = iteratedDeriv 3 (fun r : ℝ ↦
        μ (R p u + r • R p (frameMap (F (u, p)) x), p)) 0) → Q J) :
    HasCriticalPointsIn Q (Sites.labelled h.isPlaced ha g) := by
  intro p c hc hcrit
  obtain ⟨i, u, hu, he⟩ := (h.isPlaced.mem_total_family_iff g p.1).1 p.2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.data_of_criticalChart ha g p hc hcrit hu he
  exact hQ i u _ ⟨_, rfl⟩ hu h₁ _ h₂ h₃ h₄

include h in
/-- **The critical points of a profile model.** The classes which hold the data of Hessian
twice the form plus that of the profile, on the frame, at the critical points of the model hold
those of its families. -/
theorem IsProfileModel.hasCriticalPointsIn {Q : CriticalData (d + 1) → Prop}
    (hQ : ∀ i u p, profileTimes R μ B (u, p) ∈ D.span p →
      (∀ v, profileDeriv R μ B (u, p) v (Fin.last d) = 0) → ∀ J : CriticalData (d + 1),
      J.label = tag i (u, p) → (∀ x y, J.hessian x y =
        fderiv ℝ (fderiv ℝ fun z ↦ μ (z, p)) (R p u) (R p (frameMap (F (u, p)) x))
            (R p (frameMap (F (u, p)) y)) +
          (B p (frameMap (F (u, p)) x) (frameMap (F (u, p)) y) +
            B p (frameMap (F (u, p)) y) (frameMap (F (u, p)) x))) →
      (∀ x, (∀ y, J.hessian x y = 0) → J.cubic x = iteratedDeriv 3 (fun r : ℝ ↦
        μ (R p u + r • R p (frameMap (F (u, p)) x), p)) 0) → Q J) :
    HasCriticalPointsIn Q (Sites.labelled h.isPlaced ha g) :=
  h.hasCriticalPointsIn_range ha g fun i u p _ ↦ hQ i u p

end CobordismGeneral.Generation

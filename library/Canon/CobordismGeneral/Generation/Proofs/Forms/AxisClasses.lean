import Canon.CobordismGeneral.Generation.Proofs.Classes.NegativeSubspace
import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthData
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates

/-!
# The classes of the points on the axis of a birth

When the Hessian across the axis of index `p` is negative on the coordinates before it and
positive on those after it, allowed data on the axis of the step of index `p + 1` are told apart
by the sign of the second derivative `c` of the restriction: for `c > 0` a Morse point of index
`p`, for `c < 0` one of index `p + 1`, and for `c = 0` a birth of these indices.  So along a patch
of a birth the middle of the step asks that the restriction has no degenerate critical point, and
the end of the previous step that it has only minima.

## Main results

* `CobordismGeneral.CriticalData.IsSplitting.add_le_of_nonneg`: nonnegative subspaces bound the
  index from above.
* `CobordismGeneral.Generation.isMorse_axisJet_of_pos`, `isMorse_axisJet_of_neg`,
  `isBirth_axisJet`: the class by the sign.
* `CobordismGeneral.Sites.IsPatchOf.isCriticalIn_isBeforeBirths_iff`,
  `isCriticalIn_isAllowed_iff`: the two classes along a patch.
-/

open Set Filter Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral

namespace CriticalData

open Generation (Coord)

variable {n b i : ℕ} {J : CriticalData n}

/-- A subspace on which the Hessian is nonnegative bounds the negative directions from above. -/
theorem IsSplitting.add_le_of_nonneg {P : Coord n →ₗ[ℝ] Coord n} (hP : J.IsSplitting i P)
    {g : (Fin b → ℝ) →ₗ[ℝ] Coord n} (hg : Function.Injective g)
    (hnonneg : ∀ x, 0 ≤ J.hessian (g x) (g x)) : i + b ≤ n := by
  have hbot : LinearMap.range P ⊓ LinearMap.range g = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun u ⟨⟨w, hw⟩, ⟨x, hx⟩⟩ ↦ by
      by_contra hne
      have := hP.neg w (hw.trans_ne hne)
      rw [hw, ← hx] at this
      exact (hnonneg x).not_gt this
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P) (LinearMap.range g)
  have h₂ := Submodule.finrank_le (LinearMap.range P ⊔ LinearMap.range g)
  rw [hbot, finrank_bot, hP.finrank_range, LinearMap.finrank_range_of_inj hg,
    Module.finrank_fin_fun] at h₁
  rw [Module.finrank_fin_fun] at h₂
  omega

end CriticalData

namespace Generation

variable {n m N : ℕ} {p : Fin (n + 1)} {f : Coord (n + 1) → ℝ} {X c : ℝ}
  {A : Coord (n + 1) →L[ℝ] Coord (n + 1)} {M L : Fin (n + 1) → Coord (n + 1)}

section Data

variable (hf : ContDiff ℝ 2 f) (hfold : IsAxisFunction f p) (hM : LinearIndependent ℝ M)
include hf hfold

/-- The Hessian of the jet in the coordinates of the axis. -/
theorem axisJet_hessian_eq (u w : Coord (n + 1)) :
    (ofJet (axisJet f p X A M L c)).hessian u w =
      fderiv ℝ (fderiv ℝ f) (Pi.single p X) (Function.update (frameMap M u) p 0)
          (Function.update (frameMap M w) p 0) +
        c * (frameMap M u p * frameMap M w p) := by
  change (axisJet f p X A M L c).1 u w = _
  rw [axisJet_hessian, hfold.hessian_eq hf]
  ring

include hM

/-- Away from a vanishing second derivative the Hessian of the jet has no kernel. -/
theorem eq_zero_of_axisJet_hessian (hc : c ≠ 0) {v : Coord (n + 1)}
    (hv : ∀ w, (ofJet (axisJet f p X A M L c)).hessian v w = 0) : v = 0 := by
  obtain ⟨hinj, hsurj⟩ := bijective_frameMap hM
  obtain ⟨e, he⟩ := hsurj (Pi.single p 1)
  have hp : frameMap M v p = 0 := by
    have := hv e
    rw [axisJet_hessian_eq hf hfold, he] at this
    have h₀ : Function.update (Pi.single p (1 : ℝ) : Coord (n + 1)) p 0 = 0 := by
      ext i
      rcases eq_or_ne i p with rfl | h <;> simp [*]
    simpa [hc, h₀] using this
  refine (map_eq_zero_iff _ hinj).1 (hfold.eq_zero_of_hessian hf X hp fun w hw ↦ ?_)
  obtain ⟨u, rfl⟩ := hsurj w
  have := hv u
  rwa [axisJet_hessian_eq hf hfold, hp, zero_mul, mul_zero, add_zero,
    Function.update_eq_self_iff.2 hp.symm, Function.update_eq_self_iff.2 hw.symm] at this

omit hf hfold in
/-- Coordinates of the axis, some of them prescribed to vanish, read through the frame. -/
theorem exists_comp_frameMap {b : ℕ} {e : Fin b → Fin (n + 1)} (he : Function.Injective e) :
    ∃ g : (Fin b → ℝ) →ₗ[ℝ] Coord (n + 1), Function.Injective g ∧
      ∀ x i, (∀ r, e r ≠ i) → frameMap M (g x) i = 0 := by
  let E := LinearEquiv.ofBijective (frameMap M).toLinearMap (bijective_frameMap hM)
  refine ⟨E.symm.toLinearMap ∘ₗ Function.ExtendByZero.linearMap ℝ e,
    E.symm.injective.comp (Function.extend_injective he (0 : Fin (n + 1) → ℝ)), fun x i hi ↦ ?_⟩
  have h : frameMap M (E.symm (Function.extend e x 0)) = Function.extend e x 0 :=
    E.apply_symm_apply _
  exact (congrFun h i).trans (Function.extend_apply' _ _ _ fun ⟨r, hr⟩ ↦ hi r hr)

/-- The negative directions contain as many as the coordinates before the axis, and one more where
the restriction is strictly concave. -/
theorem exists_negative_axisJet {b : ℕ} (hb : b ≤ p ∨ b = p.val + 1 ∧ c < 0) :
    ∃ g : (Fin b → ℝ) →ₗ[ℝ] Coord (n + 1), Function.Injective g ∧
      ∀ x, x ≠ 0 → (ofJet (axisJet f p X A M L c)).hessian (g x) (g x) < 0 := by
  have hle : b ≤ n + 1 := by omega
  obtain ⟨g, hg, hg₀⟩ := exists_comp_frameMap hM (Fin.castLE_injective hle)
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  rw [axisJet_hessian_eq hf hfold]
  set v := frameMap M (g x)
  have hv : ∀ i : Fin (n + 1), b ≤ i → v i = 0 := fun i hi ↦ hg₀ x i fun r hr ↦ by
    have := congrArg Fin.val hr
    simp only [Fin.val_castLE] at this
    omega
  have hv0 : v ≠ 0 := (map_ne_zero_iff _ (bijective_frameMap hM).1).2
    ((map_ne_zero_iff g hg).2 hx)
  set u := Function.update v p 0 with hu
  have hub : ∀ i, p ≤ i → u i = 0 := fun i hi ↦ by
    rcases hi.eq_or_lt with rfl | hi
    · simp [hu]
    · simp [hu, hi.ne', hv i (by rcases hb with hb | ⟨hb, -⟩ <;> omega)]
  rcases hb with hb | ⟨-, hc⟩
  · have hp : v p = 0 := hv p hb
    have := hfold.neg (Pi.single p X) u (by
      rwa [hu, Function.update_eq_self_iff.2 hp.symm]) hub
    simpa [hp] using this
  · have hsq : c * (v p * v p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc.le (mul_self_nonneg _)
    rcases eq_or_ne u 0 with h0 | h0
    · have hp : v p ≠ 0 := fun hp ↦ hv0 (by
        rwa [hu, Function.update_eq_self_iff.2 hp.symm] at h0)
      simpa [h0] using mul_neg_of_neg_of_pos hc (mul_self_pos.2 hp)
    · linarith [hfold.neg (Pi.single p X) u h0 hub]

/-- Where the restriction is not concave the index is at most `p`. -/
theorem le_of_isSplitting_axisJet (hc : 0 ≤ c) {i : ℕ} {P : Coord (n + 1) →ₗ[ℝ] Coord (n + 1)}
    (hP : (ofJet (axisJet f p X A M L c)).IsSplitting i P) : i ≤ p := by
  obtain ⟨g, hg, hg₀⟩ := exists_comp_frameMap hM
    (e := fun r : Fin (n + 1 - p) ↦ (⟨p + r, by omega⟩ : Fin (n + 1)))
    fun r r' h ↦ Fin.ext (by simpa using h)
  have h := hP.add_le_of_nonneg hg fun x ↦ by
    rw [axisJet_hessian_eq hf hfold]
    set v := frameMap M (g x)
    set u := Function.update v p 0 with hu
    have hsq : 0 ≤ c * (v p * v p) := mul_nonneg hc (mul_self_nonneg _)
    rcases eq_or_ne u 0 with h0 | h0
    · simpa [h0] using hsq
    · have hua : ∀ i, i ≤ p → u i = 0 := fun i hi ↦ by
        rcases hi.eq_or_lt with rfl | hi
        · simp [hu]
        · rw [hu, Function.update_of_ne hi.ne]
          refine hg₀ x i fun r hr ↦ ?_
          have := congrArg Fin.val hr
          simp only at this
          omega
      linarith [hfold.pos (Pi.single p X) u h0 hua]
  omega

/-- **A minimum of the restriction is a Morse point of the lower index.** -/
theorem isMorse_axisJet_of_pos (hc : 0 < c)
    (h : (ofJet (axisJet f p X A M L c)).IsAllowed (p + 1)) :
    (ofJet (axisJet f p X A M L c)).IsMorse p := by
  rcases h with ⟨i, -, hi⟩ | ⟨i, -, -, P, v, z, -, -, hv, hker, -⟩
  · obtain ⟨g, hg, hneg⟩ := exists_negative_axisJet hf hfold hM (A := A) (L := L) (X := X)
      (c := c) (Or.inl le_rfl)
    obtain ⟨-, P, hP, -⟩ := id hi
    rwa [le_antisymm (hi.le_of_neg hg hneg) (le_of_isSplitting_axisJet hf hfold hM hc.le hP)]
  · exact absurd (eq_zero_of_axisJet_hessian hf hfold hM hc.ne' hker) hv

/-- **A maximum of the restriction is a Morse point of the upper index.** -/
theorem isMorse_axisJet_of_neg (hc : c < 0)
    (h : (ofJet (axisJet f p X A M L c)).IsAllowed (p + 1)) :
    (ofJet (axisJet f p X A M L c)).IsMorse (p + 1) := by
  rcases h with ⟨i, hi', hi⟩ | ⟨i, -, -, P, v, z, -, -, hv, hker, -⟩
  · obtain ⟨g, hg, hneg⟩ := exists_negative_axisJet hf hfold hM (A := A) (L := L) (X := X)
      (c := c) (Or.inr ⟨rfl, hc⟩)
    rwa [le_antisymm (hi.le_of_neg hg hneg) hi']
  · exact absurd (eq_zero_of_axisJet_hessian hf hfold hM hc.ne hker) hv

/-- A degenerate point of the restriction is not in the middle of the step. -/
theorem not_isBeforeBirths_axisJet :
    ¬ (ofJet (axisJet f p X A M L 0)).IsBeforeBirths (p + 1) := by
  rintro (⟨i, -, hi⟩ | ⟨i, hi, hb⟩)
  · obtain ⟨-, P, hP, -⟩ := id hi
    exact not_isAllowed_axisJet hf hfold le_rfl
      (Or.inl ⟨i, le_of_isSplitting_axisJet hf hfold hM le_rfl hP, hi⟩)
  · exact not_isAllowed_axisJet hf hfold le_rfl (Or.inr ⟨i, by omega, hb⟩)

/-- **A degenerate point of the restriction is a birth of the two indices.** -/
theorem isBirth_axisJet (h : (ofJet (axisJet f p X A M L 0)).IsAllowed (p + 1)) :
    (ofJet (axisJet f p X A M L 0)).IsBirth p := by
  rcases h with ⟨i, hi', hi⟩ | ⟨i, hi', hb⟩
  · exact absurd (Or.inl ⟨i, hi', hi⟩) (not_isBeforeBirths_axisJet hf hfold hM)
  · rcases (Nat.lt_succ_iff.1 hi').eq_or_lt with rfl | hlt
    · exact hb
    · exact absurd (Or.inr ⟨i, hlt, hb⟩) (not_isAllowed_axisJet hf hfold (p := p) le_rfl)

/-- Allowed data on the axis are in the middle of the step where the restriction is not
degenerate. -/
theorem isBeforeBirths_axisJet_iff (h : (ofJet (axisJet f p X A M L c)).IsAllowed (p + 1)) :
    (ofJet (axisJet f p X A M L c)).IsBeforeBirths (p + 1) ↔ c ≠ 0 := by
  refine ⟨fun hb hc ↦ not_isBeforeBirths_axisJet hf hfold hM (hc ▸ hb), fun hc ↦ ?_⟩
  rcases hc.lt_or_gt with hc | hc
  · exact Or.inl ⟨_, le_rfl, isMorse_axisJet_of_neg hf hfold hM hc h⟩
  · exact Or.inl ⟨_, p.val.le_succ, isMorse_axisJet_of_pos hf hfold hM hc h⟩

/-- Allowed data on the axis are those of the end of the previous step where the restriction has
a minimum. -/
theorem isAllowed_axisJet_iff (h : (ofJet (axisJet f p X A M L c)).IsAllowed (p + 1)) :
    (ofJet (axisJet f p X A M L c)).IsAllowed p ↔ 0 < c :=
  ⟨fun ha ↦ not_le.1 fun hc ↦ not_isAllowed_axisJet hf hfold hc ha,
    fun hc ↦ Or.inl ⟨_, le_rfl, isMorse_axisJet_of_pos hf hfold hM hc h⟩⟩

end Data

section Patch

variable {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {W : Set (Point (n + 1) a.len)}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin (n + 1) → ℝ)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}
  (hφ : IsPatchOf σ.family.total W dom φ) (hF : IsSmoothAlongFibres F univ)
  (hfold : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
  (ht : ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q)
  {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
  {x : σ.family.total} (hx : inclPoint N (φ q, q.2) = x.1)
include hφ hF hfold ht hq hx

/-- A condition on the data at a point of a patch with a fold asks its value on the jet at the
critical points of the restriction, and nothing elsewhere. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.isCriticalIn_iff_axisJet
    {Q : CriticalData (n + 1) → Prop}
    (hQ : IsKernelDetermined Q) :
    IsCriticalIn Q σ x ↔
      (q.1 = Pi.single p (q.1 p) → deriv (axisRestriction (fun y ↦ F (y, q.2)) p) (q.1 p) = 0 →
        Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
          ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).comp (fibreDeriv φ q))
          (coordinateFrame σ φ q) (value σ x).2
          (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p))))) := by
  obtain rfl : x = ⟨_, (hφ.mem_inter hq).2⟩ := Subtype.ext hx.symm
  have hM := fun i ↦ hφ.fibreDeriv_frame hq i
  refine ⟨fun h hax hg ↦ ?_, fun h c hc hcrit ↦ ?_⟩
  · have hsmooth : ContDiff ℝ ∞ fun y ↦ F (y, q.2) :=
      contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, q.2) trivial
    have hd := ((hfold q.2).fderiv_eq_zero_iff
      (hsmooth.of_le (WithTop.coe_le_coe.2 le_top))).2 ⟨hax, hg⟩
    have hs := (hφ.not_surjects_last_iff hq (fun y hy ↦ ht (y, q.2) hy)
      ((hsmooth.differentiable (by simp)) q.1).hasFDerivAt).2 hd
    obtain ⟨c, hc, hcrit⟩ : ∃ c, IsFrameChart _ _ _ c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 := by
      by_contra! hne
      exact hs ((forall_frameChart_iff_surjects σ ⟨_, (hφ.mem_inter hq).2⟩).1 hne)
    exact ((hφ.axis_criticalData hF hfold ht hq rfl hM hc hcrit).2.2 hQ).1 (h c hc hcrit)
  · obtain ⟨hax, hg, hiff⟩ := hφ.axis_criticalData hF hfold ht hq rfl hM hc hcrit
    exact (hiff hQ).2 (h hax hg)

omit hF hfold ht hx in
/-- The coordinates of the frame at a point of a patch are independent. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.linearIndependent_coordinateFrame :
    LinearIndependent ℝ (coordinateFrame σ φ q) :=
  (hφ.isFrameChart_planeChart hq (x := ⟨_, (hφ.mem_inter hq).2⟩) rfl
    fun i ↦ hφ.fibreDeriv_frame hq i).2

variable (hallowed : IsCriticalIn (fun J ↦ J.IsAllowed (p + 1)) σ x)
include hallowed

/-- **The middle of the step along a patch of a birth**: no degenerate critical point of the
restriction. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.isCriticalIn_isBeforeBirths_iff :
    IsCriticalIn (fun J ↦ J.IsBeforeBirths (p + 1)) σ x ↔
      (q.1 = Pi.single p (q.1 p) → deriv (axisRestriction (fun y ↦ F (y, q.2)) p) (q.1 p) = 0 →
        deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p) ≠ 0) := by
  rw [hφ.isCriticalIn_iff_axisJet hF hfold ht hq hx
    (isOpenCondition_isBeforeBirths _).isKernelDetermined]
  refine forall_congr' fun hax ↦ forall_congr' fun hg ↦ isBeforeBirths_axisJet_iff
    ((contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, q.2) trivial).of_le
      (WithTop.coe_le_coe.2 le_top)) (hfold q.2)
    (hφ.linearIndependent_coordinateFrame hq)
    ((hφ.isCriticalIn_iff_axisJet hF hfold ht hq hx
      (isOpenCondition_isAllowed _).isKernelDetermined).1 hallowed hax hg)

/-- **The end of the previous step along a patch of a birth**: minima of the restriction only. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.isCriticalIn_isAllowed_iff :
    IsCriticalIn (fun J ↦ J.IsAllowed p) σ x ↔
      (q.1 = Pi.single p (q.1 p) → deriv (axisRestriction (fun y ↦ F (y, q.2)) p) (q.1 p) = 0 →
        0 < deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)) := by
  rw [hφ.isCriticalIn_iff_axisJet hF hfold ht hq hx
    (isOpenCondition_isAllowed _).isKernelDetermined]
  refine forall_congr' fun hax ↦ forall_congr' fun hg ↦ isAllowed_axisJet_iff
    ((contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, q.2) trivial).of_le
      (WithTop.coe_le_coe.2 le_top)) (hfold q.2)
    (hφ.linearIndependent_coordinateFrame hq)
    ((hφ.isCriticalIn_iff_axisJet hF hfold ht hq hx
      (isOpenCondition_isAllowed _).isKernelDetermined).1 hallowed hax hg)

end Patch

end Generation

end CobordismGeneral

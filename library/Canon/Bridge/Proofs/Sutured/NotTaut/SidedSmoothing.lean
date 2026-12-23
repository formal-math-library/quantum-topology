/-
A regular sided function from a surface homologous to `R(γ)`.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Surface.ChiMinusParts
import Canon.Lemmas.Surface.ChiMinusSmoothModel
import Canon.Lemmas.Sutured.TurningLift
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.InteriorBand
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sided smoothing

A surface homologous to `R(γ)` falls into the levels of the lift of its map to the circle, and one
of the two levels between `R₋` and `R₊` carries at most half of the complexity.  The product about
that level is made smooth by an isotopy that keeps `R(γ)` in place, so the level is the zero set of
a sided height.

## Main results

* `Circle.exists_levelBand`: the band about a level of the lift.
* `Sutured.NotTaut.exists_isSidedHeight_of_isHomologousToR`: the height.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Circle

/-- Two continuous real functions on a connected space with the same exponentials that agree at
one point agree everywhere. -/
theorem eq_of_exp_eq_of_connected {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {u v : A → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ a, Circle.exp (u a) = Circle.exp (v a)) {a₀ : A} (h₀ : u a₀ = v a₀) (a : A) :
    u a = v a :=
  congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hu hv (funext h) a₀ h₀) a

/-- About a level of a lift of a map to the circle that is a product over an arc there is a band,
an open embedding of the level times the line onto a slab of the lift. -/
theorem exists_levelBand {X : Type*} [TopologicalSpace X] {f : C(X, Circle)} {p : Circle}
    {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U) (h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥(f ⁻¹' {p}))
    (hh : ∀ x, ((h x).1 : Circle) = f x) (θ : C(X, ℝ)) (hθ : ∀ x, Circle.exp (θ x) = f x)
    {s : ℝ} (hs : Circle.exp s = p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ * π < ε ∧ ∃ e : {x // θ x = s} × ℝ → X, IsOpenEmbedding e ∧
      range e = θ ⁻¹' Ioo (s - δ * (π / 2)) (s + δ * (π / 2)) ∧
      ∀ y t, θ (e (y, t)) = s + δ * Real.arctan t := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    ((hU.preimage Circle.exp.continuous).mem_nhds (show s ∈ Circle.exp ⁻¹' U by simpa [hs]))
  set δ := min r ε / (2 * π) with hδdef
  have hπ := Real.pi_pos
  have hδ : 0 < δ := div_pos (lt_min hr hε) (by positivity)
  have hδπ : δ * π = min r ε / 2 := by rw [hδdef]; field_simp
  let J := Ioo (s - δ * (π / 2)) (s + δ * (π / 2))
  have hJ : ∀ u ∈ J, Circle.exp u ∈ U := fun u hu => hrU (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> nlinarith [hu.1, hu.2, min_le_left r ε])
  have ht : ∀ t : ℝ, s + δ * Real.arctan t ∈ J := fun t => by
    constructor <;> nlinarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t]
  have hsU : ∀ y : {x // θ x = s}, y.1 ∈ f ⁻¹' U := fun y => by
    show f y.1 ∈ U
    rw [← hθ, y.2, hs]
    exact hp
  let pt : {x // θ x = s} → ↥(f ⁻¹' {p}) := fun y => (h ⟨y.1, hsU y⟩).2
  have hpt : Continuous pt := continuous_snd.comp (h.continuous.comp (by fun_prop))
  let e₀ : {x // θ x = s} × ℝ → X :=
    fun q => h.symm (⟨Circle.exp (s + δ * Real.arctan q.2), hJ _ (ht q.2)⟩, pt q.1)
  have he₀ : Continuous e₀ := by fun_prop
  -- the lift along the fibres of the product
  have hfe : ∀ (u : ℝ) (hu : Circle.exp u ∈ U) (z : ↥(f ⁻¹' {p})),
      f (h.symm (⟨Circle.exp u, hu⟩, z)) = Circle.exp u := fun u hu z => by
    rw [← hh, h.apply_symm_apply]
  have hθe : ∀ y t, θ (e₀ (y, t)) = s + δ * Real.arctan t := fun y t => by
    refine Circle.eq_of_exp_eq_of_connected (u := fun t => θ (e₀ (y, t)))
      (v := fun t => s + δ * Real.arctan t) (θ.continuous.comp (he₀.comp (by fun_prop)))
      (by fun_prop) (fun t => (hθ _).trans (hfe _ _ _)) (a₀ := 0) ?_ t
    have h0 : e₀ (y, 0) = y.1 := by
      have h1 : ((⟨Circle.exp (s + δ * Real.arctan 0), hJ _ (ht 0)⟩, pt y) :
          ↥U × ↥(f ⁻¹' {p})) = h ⟨y.1, hsU y⟩ := by
        refine Prod.ext (Subtype.ext ?_) rfl
        rw [hh]
        show Circle.exp (s + δ * Real.arctan 0) = f y.1
        rw [← hθ, y.2, Real.arctan_zero, mul_zero, add_zero]
      show ((h.symm _ : ↥(f ⁻¹' U)) : X) = y.1
      rw [h1, h.symm_apply_apply]
    simp [h0, y.2]
  -- the bottom of a point of the slab
  have hfJ : ∀ x : θ ⁻¹' J, x.1 ∈ f ⁻¹' U := fun x => by
    show f x.1 ∈ U
    rw [← hθ]
    exact hJ _ x.2
  let low : θ ⁻¹' J → X := fun x => h.symm (⟨p, hp⟩, (h ⟨x.1, hfJ x⟩).2)
  have hlowc : Continuous low := by fun_prop
  have hlow : ∀ x, θ (low x) = s := fun x => by
    let a : ℝ → X := fun v => h.symm (⟨Circle.exp (s + (θ x.1 - s) * (max 0 (min v 1))), hJ _ (by
      constructor <;>
        nlinarith [x.2.1, x.2.2, le_max_left (0 : ℝ) (min v 1),
          max_le zero_le_one (min_le_right v 1)])⟩, (h ⟨x.1, hfJ x⟩).2)
    have hac : Continuous a := by fun_prop
    have ha1 : a 1 = x.1 := by
      have h1 : ((⟨Circle.exp (s + (θ x.1 - s) * (max 0 (min 1 1))), hJ _ (by
          rw [min_self, max_eq_right zero_le_one, mul_one, add_sub_cancel]; exact x.2)⟩,
          (h ⟨x.1, hfJ x⟩).2) : ↥U × ↥(f ⁻¹' {p})) = h ⟨x.1, hfJ x⟩ := by
        refine Prod.ext (Subtype.ext ?_) rfl
        rw [hh]
        show Circle.exp _ = f x.1
        simp [← hθ]
      show ((h.symm _ : ↥(f ⁻¹' U)) : X) = x.1
      rw [h1, h.symm_apply_apply]
    have ha0 : a 0 = low x := by simp [a, low, hs]
    have := Circle.eq_of_exp_eq_of_connected (u := fun v => θ (a v))
      (v := fun v => s + (θ x.1 - s) * (max 0 (min v 1))) (θ.continuous.comp hac) (by fun_prop)
      (fun v => (hθ _).trans (hfe _ _ _)) (a₀ := 1) (by simp [ha1]) 0
    simpa [ha0] using this
  have hmem : ∀ q, e₀ q ∈ θ ⁻¹' J := fun q => by
    show θ (e₀ (q.1, q.2)) ∈ J
    rw [hθe]
    exact ht q.2
  let Φ : ({x // θ x = s} × ℝ) ≃ₜ θ ⁻¹' J :=
    { toFun := fun q => ⟨e₀ q, hmem q⟩
      invFun := fun x => (⟨low x, hlow x⟩, Real.tan ((θ x.1 - s) / δ))
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · have h1 : ((⟨p, hp⟩, pt q.1) : ↥U × ↥(f ⁻¹' {p})) = h ⟨q.1.1, hsU q.1⟩ :=
            Prod.ext (Subtype.ext (by rw [hh]; show p = f q.1.1; rw [← hθ, q.1.2, hs])) rfl
          show ((h.symm (⟨p, hp⟩, (h (h.symm _)).2) : ↥(f ⁻¹' U)) : X) = q.1.1
          rw [h.apply_symm_apply]
          show ((h.symm (⟨p, hp⟩, pt q.1) : ↥(f ⁻¹' U)) : X) = q.1.1
          rw [h1, h.symm_apply_apply]
        · show Real.tan ((θ (e₀ (q.1, q.2)) - s) / δ) = q.2
          rw [hθe, add_sub_cancel_left, mul_div_cancel_left₀ _ hδ.ne', Real.tan_arctan]
      right_inv := fun x => by
        refine Subtype.ext ?_
        have h1 : ((⟨Circle.exp (s + δ * Real.arctan (Real.tan ((θ x.1 - s) / δ))), hJ _ (ht _)⟩,
            pt ⟨low x, hlow x⟩) : ↥U × ↥(f ⁻¹' {p})) = h ⟨x.1, hfJ x⟩ := by
          refine Prod.ext (Subtype.ext ?_) ?_
          · rw [hh]
            show Circle.exp _ = f x.1
            rw [← hθ, Real.arctan_tan (by rw [lt_div_iff₀ hδ]; nlinarith [x.2.1])
              (by rw [div_lt_iff₀ hδ]; nlinarith [x.2.2]), mul_div_cancel₀ _ hδ.ne']
            congr 1
            exact add_sub_cancel _ _
          · show (h ⟨low x, hsU ⟨low x, hlow x⟩⟩).2 = (h ⟨x.1, hfJ x⟩).2
            rw [show (⟨low x, hsU ⟨low x, hlow x⟩⟩ : ↥(f ⁻¹' U)) =
                h.symm (⟨p, hp⟩, (h ⟨x.1, hfJ x⟩).2) from Subtype.ext rfl, h.apply_symm_apply]
        show ((h.symm _ : ↥(f ⁻¹' U)) : X) = x.1
        rw [h1, h.symm_apply_apply]
      continuous_toFun := he₀.subtype_mk hmem
      continuous_invFun := by
        refine (hlowc.subtype_mk _).prodMk (continuous_iff_continuousAt.2 fun x => ?_)
        exact (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo
          ⟨by rw [lt_div_iff₀ hδ]; nlinarith [x.2.1],
            by rw [div_lt_iff₀ hδ]; nlinarith [x.2.2]⟩).ne').comp
          ((((θ.continuous.comp continuous_subtype_val).sub continuous_const).div_const δ
            ).continuousAt) }
  refine ⟨δ, hδ, by linarith [min_le_right r ε], fun q => (Φ q).1,
    (isOpen_Ioo.preimage θ.continuous).isOpenEmbedding_subtypeVal.comp Φ.isOpenEmbedding, ?_, hθe⟩
  show range (Subtype.val ∘ Φ) = θ ⁻¹' J
  rw [range_comp, Φ.range_coe, image_univ, Subtype.range_coe]

end Circle

namespace Sutured.NotTaut

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- **Sided smoothing.** A surface of complexity `c'` homologous to `R(γ)` gives a sided height
whose zero level is a surface of complexity at most half of `c'`. -/
theorem exists_isSidedHeight_of_isHomologousToR {S : Set M} {c' : ℕ} (hS : γ.IsHomologousToR S)
    (hc : Surface.HasChiMinus S c') :
    ∃ (G : M → ℝ) (c : ℕ), IsSidedHeight γ G ∧ Surface.HasChiMinus ↥(G ⁻¹' {0}) c ∧
      2 * c ≤ c' := by
  obtain ⟨f, p, U, h, h1, hp1, hU, hp, rfl, hh, hturn⟩ := hS
  obtain ⟨θ, hθ, hθm, hθp⟩ := γ.exists_turningLift f h1 hturn
  have hπ := Real.pi_pos
  -- the angle of `p`
  obtain ⟨s₀, hs₀, hs₀0, hs₀2⟩ : ∃ s₀, Circle.exp s₀ = p ∧ 0 < s₀ ∧ s₀ < 2 * π := by
    have hne : Complex.arg p ≠ 0 := fun h0 => hp1 (by rw [← Circle.exp_arg p, h0, Circle.exp_zero])
    rcases lt_or_gt_of_ne hne with h0 | h0
    · refine ⟨Complex.arg p + 2 * π, ?_, by linarith [Complex.neg_pi_lt_arg p], sub_neg.1
        (sub_lt_iff_lt_add.2 (add_lt_add_of_lt_of_le h0 le_rfl))⟩
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
    · exact ⟨_, Circle.exp_arg _, h0, (lt_add_of_le_of_pos (Complex.arg_le_pi p) hπ).trans_eq
        (two_mul _).symm⟩
  -- the two levels in `S`
  have hsub : ∀ s, Circle.exp s = p → {x | θ x = s} ⊆ f ⁻¹' {p} := fun s hs x hx => by
    show f x = p
    rw [← hθ, show θ x = s from hx, hs]
  have hclopen : ∀ s, Circle.exp s = p →
      IsClopen {x : ↥(f ⁻¹' {p}) | θ x.1 = s} := fun s hs => by
    refine ⟨isClosed_eq (θ.continuous.comp continuous_subtype_val) continuous_const, ?_⟩
    have heq : {x : ↥(f ⁻¹' {p}) | θ x.1 = s} =
        {x : ↥(f ⁻¹' {p}) | θ x.1 ∈ Ioo (s - π) (s + π)} := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · show θ x.1 ∈ Ioo (s - π) (s + π)
        rw [show θ x.1 = s from hx]
        exact ⟨sub_lt_self _ hπ, lt_add_of_pos_right _ hπ⟩
      · have hx' : Circle.exp (θ x.1) = Circle.exp s := by
          rw [hθ, hs]
          exact x.2
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hx'
        have hm0 : m = 0 := by
          obtain ⟨ha, hb⟩ := hx
          rw [hm] at ha hb
          have h1' : (m : ℝ) < 1 := by nlinarith
          have h2' : (-1 : ℝ) < m := by nlinarith
          have h1'' : m < 1 := by exact_mod_cast h1'
          have h2'' : -1 < m := by exact_mod_cast h2'
          omega
        simpa [hm0] using hm
    rw [heq]
    exact isOpen_Ioo.preimage (θ.continuous.comp continuous_subtype_val)
  have hs₁ : Circle.exp (s₀ + 2 * π) = p := by
    rw [Circle.exp_add, hs₀, Circle.exp_two_pi, mul_one]
  obtain ⟨a, b, ha, hb, hab⟩ := hc.exists_parts (hclopen s₀ hs₀) (hclopen _ hs₁)
    (disjoint_left.2 fun x (h₀ : θ x.1 = s₀) (h₁ : θ x.1 = s₀ + 2 * π) => by linarith)
  obtain ⟨s, hs, hs0, hs4, c, hcs, h2c⟩ : ∃ s, Circle.exp s = p ∧ 0 < s ∧ s < 4 * π ∧
      ∃ c, Surface.HasChiMinus {x : ↥(f ⁻¹' {p}) | θ x.1 = s} c ∧ 2 * c ≤ c' := by
    rcases le_total a b with h' | h'
    · exact ⟨s₀, hs₀, hs₀0, hs₀2.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hπ.le), a, ha,
        by omega⟩
    · exact ⟨_, hs₁, add_pos hs₀0 (mul_pos zero_lt_two hπ), by linarith, b, hb, by omega⟩
  have hcL : Surface.HasChiMinus {x // θ x = s} c := hcs.of_homeomorph
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hsub s hs x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨F, _, _, _, _, _, ⟨u⟩⟩ := hcL.exists_smoothModel
  obtain ⟨δ, hδ, hδs, e₀, he₀, hrange₀, hθe⟩ :=
    Circle.exists_levelBand hU hp h hh θ hθ hs (ε := min s (4 * π - s)) (lt_min hs0 (sub_pos.2 hs4))
  let e : F × ℝ → M := e₀ ∘ u.prodCongr (Homeomorph.refl ℝ)
  have he : IsOpenEmbedding e := he₀.comp (Homeomorph.isOpenEmbedding _)
  have hrange : range e = θ ⁻¹' Ioo (s - δ * (π / 2)) (s + δ * (π / 2)) := by
    rw [range_comp, Homeomorph.range_coe, image_univ, hrange₀]
  -- smoothing the band
  obtain ⟨σ, hσs, hσ0, hσ1, hσm1, -, -, hσz⟩ := Canon.exists_signProfile
  obtain ⟨e₂, he₂, O, hO, hbd, hreg₂, ⟨Q₂, hQr, hQe, hQb⟩, -⟩ :=
    Manifold3.exists_regular_near_boundary (σ := σ) ⟨hσs.continuous, hσ1, hσm1⟩ he
  obtain ⟨T, ⟨Tt, hTt, -, hT1, hTb⟩, hreg⟩ :=
    Manifold3.exists_isotopicToId_regular_band he₂ hO hbd hreg₂
  have hTfix : ∀ y ∈ (𝓡∂ 3).boundary M, T.symm y = y := fun y hy => by
    rw [T.symm_apply_eq]
    exact (congrArg Prod.snd ((hT1 y).symm.trans (hTb 1 y hy))).symm
  let e' : F × ℝ → M := T ∘ e₂
  have he' : IsOpenEmbedding e' := T.isOpenEmbedding.comp he₂
  let Q : M → M := fun y => Q₂ (T.symm y)
  have hQe' : ∀ x t, θ (Q (e' (x, t))) = s + δ * Real.arctan t := fun x t => by
    obtain ⟨x', hx'⟩ := hQe x t
    show θ (Q₂ (T.symm (T (e₂ (x, t))))) = _
    rw [T.symm_apply_apply, hx']
    exact hθe (u x') t
  let k : ℝ := 4 / (δ * π)
  have hk : 0 < k := by positivity
  let G : M → ℝ := fun y => σ (k * (θ (Q y) - s))
  have hGc : Continuous G := hσs.continuous.comp (continuous_const.mul
    ((θ.continuous.comp (Q₂.continuous.comp T.symm.continuous)).sub continuous_const))
  have hGe : ∀ x t, G (e' (x, t)) = σ (4 / π * Real.arctan t) := fun x t => by
    show σ (k * (θ (Q (e' (x, t))) - s)) = _
    rw [hQe', add_sub_cancel_left]
    congr 1
    simp only [k]
    field_simp
  have hGout : ∀ y, y ∉ e' '' (univ ×ˢ Icc (-1) 1) → G y = 1 ∨ G y = -1 := by
    intro y hy
    by_cases hr : y ∈ range e'
    · obtain ⟨⟨x, t⟩, rfl⟩ := hr
      rw [hGe]
      rcases lt_or_ge 1 t with ht | ht
      · refine .inl (hσ1 _ ?_)
        have : π / 4 ≤ Real.arctan t := Real.arctan_one ▸ Real.arctan_mono ht.le
        rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
        linarith
      · have ht' : t ≤ -1 := le_of_not_gt fun ht' => hy ⟨(x, t), ⟨trivial, ht'.le, ht⟩, rfl⟩
        refine .inr (hσm1 _ ?_)
        have : Real.arctan t ≤ -(π / 4) := by
          rw [← Real.arctan_one, ← Real.arctan_neg]
          exact Real.arctan_mono ht'
        rw [div_mul_eq_mul_div, div_le_iff₀ hπ]
        linarith
    · have hT : T.symm y ∉ range e₂ := fun ⟨q, hq⟩ => hr ⟨q, by simp [e', hq]⟩
      rw [← hQr, mem_preimage, hrange, mem_preimage, mem_Ioo, not_and_or, not_lt, not_lt] at hT
      rcases hT with hT | hT
      · refine .inr (hσm1 _ ?_)
        show 4 / (δ * π) * (θ (Q y) - s) ≤ -1
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        show 4 * (θ (Q₂ (T.symm y)) - s) ≤ _
        nlinarith
      · refine .inl (hσ1 _ ?_)
        show 1 ≤ 4 / (δ * π) * (θ (Q y) - s)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        show _ ≤ 4 * (θ (Q₂ (T.symm y)) - s)
        nlinarith
  have hB : IsClosed (e' '' (univ ×ˢ Icc (-1) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image he'.continuous).isClosed
  have hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G := fun y => by
    by_cases hy : y ∈ e' '' (univ ×ˢ Icc (-1) 1)
    · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
      refine (hreg x t ht).contMDiffAt_comp_iff_o.1 ?_
      rw [show G ∘ e' = (fun t : ℝ => σ (4 / π * Real.arctan t)) ∘ Prod.snd from
        funext fun q => hGe q.1 q.2]
      exact (hσs.comp (contDiff_const.mul Real.contDiff_arctan)).contMDiff.contMDiffAt.comp _
        contMDiffAt_snd
    · refine (contMDiffAt_const (c := G y)).congr_of_eventuallyEq ?_
      filter_upwards [hB.isOpen_compl.mem_nhds hy,
        hGc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (G y) one_pos)] with z hz hzy
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hzy
      rcases hGout y hy with h₁ | h₁ <;> rcases hGout z hz with h₂ | h₂ <;>
        rw [h₁, h₂] at hzy ⊢ <;> norm_num at hzy
  have hzero : {y | G y = 0} = range fun x : F => e' (x, 0) := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · by_cases hr : y ∈ e' '' (univ ×ˢ Icc (-1) 1)
      · obtain ⟨⟨x, t⟩, -, rfl⟩ := hr
        have h0 : σ (4 / π * Real.arctan t) = 0 := (hGe x t).symm.trans hy
        rw [hσz, mul_eq_zero, Real.arctan_eq_zero_iff] at h0
        rcases h0 with h0 | rfl
        · exact absurd h0 (by positivity)
        · exact ⟨x, rfl⟩
      · rcases hGout y hr with h0 | h0 <;> rw [show G y = 0 from hy] at h0 <;> norm_num at h0
    · rintro ⟨x, rfl⟩
      show G (e' (x, 0)) = 0
      rw [hGe, Real.arctan_zero, mul_zero, (hσz 0).2 rfl]
  have hGchi : Surface.HasChiMinus ↥(G ⁻¹' {0}) c := hcL.of_homeomorph ((u.symm.trans
    (he'.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph).trans
    (Homeomorph.setCongr hzero.symm))
  refine ⟨G, c, ⟨⟨hGs, fun y hy => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩, hGchi, h2c⟩
  · obtain ⟨x, rfl⟩ := hzero.subset hy
    let δc : ℝ → M := fun t => e' (x, t)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) δc 0 :=
      ((hreg x 0 (by norm_num)).contMDiffAt.comp 0
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) δc 0 (1 : ℝ), fun hb => Manifold.mfderiv_apply_zero_eq_zero hγ
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ))) hb 1, ?_⟩
    have hd : HasDerivAt (G ∘ δc) (4 / π) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => 4 / π * Real.arctan t) (4 / π) 0 := by
        simpa using (Real.hasDerivAt_arctan 0).const_mul (4 / π)
      refine hlin.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |4 / π * Real.arctan t| ≤ 1 / 2 := by
        have hc' : Continuous fun t : ℝ => |4 / π * Real.arctan t| := by fun_prop
        exact hc'.continuousAt.eventually_le_const (by simp)
      filter_upwards [hev] with t ht
      show G (e' (x, t)) = _
      rw [hGe, hσ0 _ ht]
    intro h0
    have hch := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3)
      (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ) ((hGs (δc 0)).mdifferentiableAt (by simp)) hγ)
    rw [mfderiv_eq_fderiv] at hch
    have : deriv (G ∘ δc) 0 = 4 / π := hd.deriv
    exact (show (4 : ℝ) / π ≠ 0 by positivity)
      (this.symm.trans ((fderiv_apply_one_eq_deriv ..).symm.trans (hch.trans h0)))
  · have hbdy : y ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (.inl (.inl (.inr hy)))
    have hθy := hθm y hy
    have hout : y ∉ range e := fun hye => by
      rw [hrange, mem_preimage, hθy] at hye
      nlinarith [hye.1, min_le_left s (4 * π - s)]
    show σ (k * (θ (Q₂ (T.symm y)) - s)) < 0
    rw [hTfix y hbdy, hQb y hbdy hout, hθy, hσm1 _ ?_]
    · norm_num
    · simp only [k]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [min_le_left s (4 * π - s)]
  · have hbdy : y ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (.inl (.inl (.inl hy)))
    have hθy := hθp y hy
    have hout : y ∉ range e := fun hye => by
      rw [hrange, mem_preimage, hθy] at hye
      nlinarith [hye.2, min_le_right s (4 * π - s)]
    show 0 < σ (k * (θ (Q₂ (T.symm y)) - s))
    rw [hTfix y hbdy, hQb y hbdy hout, hθy, hσ1 _ ?_]
    · norm_num
    · simp only [k]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [min_le_right s (4 * π - s)]

end Sutured.NotTaut

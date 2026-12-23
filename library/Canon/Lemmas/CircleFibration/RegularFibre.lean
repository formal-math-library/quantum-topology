/-
The product neighbourhood of a regular fibre of a map to the circle.
-/
import Canon.Lemmas.CircleFibration.ForwardCone
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The product neighbourhood of a regular fibre

A smooth map to the circle of a compact manifold with boundary that has, at every point of one
fibre, a vector tangent to the boundary with non-zero angular speed is a product over a short arc
around that value: the flow of a field along which the map turns at unit speed near the fibre
gives the product.

## Main results

* `Circle.exists_field_angularSpeed_eq_one_of_pos`: rescaling a forward field to unit speed.
* `Circle.exists_homeomorph_prod_of_regular`
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Circle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- A field that turns the map forward on a closed set can be rescaled to turn it at unit speed
near that set. -/
theorem exists_field_angularSpeed_eq_one_of_pos {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : W) → TangentSpace (𝓡∂ n) x}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
    {A : Set W} (hA : IsClosed A) (hpos : ∀ x ∈ A, 0 < angularSpeed (𝓡∂ n) g x (v x)) :
    ∃ (w : (x : W) → TangentSpace (𝓡∂ n) x) (O : Set W),
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent 1 (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ n) W)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (w x) 0 = 0) ∧
      IsOpen O ∧ A ⊆ O ∧ ∀ x ∈ O, angularSpeed (𝓡∂ n) g x (w x) = 1 := by
  let s : W → ℝ := fun x => angularSpeed (𝓡∂ n) g x (v x)
  have hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ s := contMDiff_angularSpeed hg hv
  have hP : IsClosed {x | s x ≤ 0} := isClosed_le hs.continuous continuous_const
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ n) hP hA
    (disjoint_left.2 fun x hx hxS => (hpos x hxS).not_ge hx)
  have hc : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun x => χ x * (s x)⁻¹ := fun x => by
    by_cases hx : s x ≤ 0
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ0) x hx] with y hy
      rw [hy, zero_mul]
    · exact χ.contMDiff.contMDiffAt.mul ((hs x).inv₀ (not_le.1 hx).ne')
  obtain ⟨O, hO, hSO, hO1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨fun x => (χ x * (s x)⁻¹) • v x, O ∩ {x | 0 < s x},
    (hc.of_le (by simp)).smul_section (hv.of_le (by simp)),
    fun x hx => mul_eq_zero_of_right _ (htan x hx),
    hO.inter (isOpen_lt continuous_const hs.continuous),
    fun x hx => ⟨hSO hx, hpos x hx⟩, fun x hx => ?_⟩
  refine (angularSpeed_smul g x _ (show EuclideanSpace ℝ (Fin n) from v x)).trans ?_
  rw [show χ x = 1 from hO1 hx.1, one_mul]
  exact inv_mul_cancel₀ hx.2.ne'

/-- Near a regular fibre some field tangent to the boundary turns the map at unit speed. -/
theorem exists_field_angularSpeed_eq_one_near {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (b : Circle)
    (hreg : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ n) g x X ≠ 0) :
    ∃ (w : (x : W) → TangentSpace (𝓡∂ n) x) (O : Set W),
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent 1 (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ n) W)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (w x) 0 = 0) ∧
      IsOpen O ∧ g ⁻¹' {b} ⊆ O ∧ ∀ x ∈ O, angularSpeed (𝓡∂ n) g x (w x) = 1 := by
  have hgc : Continuous g := continuous_induced_rng.2 hg.continuous
  have hS : IsClosed (g ⁻¹' {b}) := isClosed_singleton.preimage hgc
  obtain ⟨v, hv, htan, hpos⟩ := exists_field_angularSpeed_pos_on hg hS fun x hx => by
    obtain ⟨X, hX0, hX⟩ := hreg x hx
    rcases hX.lt_or_gt with h | h
    · refine ⟨-X, fun hb => by simp [hX0 hb], ?_⟩
      rw [show -X = (-1 : ℝ) • X by simp, angularSpeed_smul]
      linarith
    · exact ⟨X, hX0, h⟩
  exact exists_field_angularSpeed_eq_one_of_pos hg hv htan hS hpos

/-- **The product neighbourhood of a regular fibre.**  Over some open arc around a value over
which it is regular, boundary included, a smooth map to the circle of a compact manifold with
boundary is the projection of a product with that fibre. -/
theorem exists_homeomorph_prod_of_regular {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (b : Circle)
    (hreg : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ n) g x X ≠ 0) :
    ∃ (U : Set Circle) (h : ↥(g ⁻¹' U) ≃ₜ ↥U × ↥(g ⁻¹' {b})),
      IsOpen U ∧ b ∈ U ∧ ∀ x, ((h x).1 : Circle) = g x := by
  have hgc : Continuous g := continuous_induced_rng.2 hg.continuous
  obtain ⟨w, O, hw, htan, hO, hSO, hw1⟩ := exists_field_angularSpeed_eq_one_near hg b hreg
  obtain ⟨Θ, hΘc, hΘ0, hΘ, hΘadd⟩ := Manifold.exists_continuous_flow_of_tangent hw htan
  have hturn : ∀ {x : W} {η : ℝ}, (∀ τ ∈ Ioo (-η) η, Θ τ x ∈ O) → ∀ τ ∈ Ioo (-η) η,
      g (Θ τ x) = Circle.exp τ * g x := fun {x η} h τ hτ => by
    have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
    have := apply_eq_exp_mul_of_angularSpeed_eq_one_on (hg.of_le (by simp)) (hΘ x) isOpen_Ioo
      isPreconnected_Ioo (fun s hs => hw1 _ (h s hs)) h0 hτ
    rwa [hΘ0] at this
  -- a time during which the fibre stays near itself
  have hΘ' : Continuous fun p : ℝ × W => Θ p.1 p.2 := hΘc
  obtain ⟨T, O', hT, hO', h0T, hSO', hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ)))
    (isClosed_singleton.preimage hgc).isCompact (hO.preimage hΘ')
    fun p hp => by
      rw [mem_preimage, show p.1 = 0 from hp.1, hΘ0]
      exact hSO hp.2
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hT 0 (h0T rfl)
  set η : ℝ := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hstay : ∀ x ∈ O', ∀ τ ∈ Ioo (-η) η, Θ τ x ∈ O := fun x hx τ hτ =>
    hsub (show (τ, x) ∈ T ×ˢ O' from ⟨hεT (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hτ.1, min_le_left ε 1], by linarith [hτ.2, min_le_left ε 1]⟩), hx⟩)
  -- values near `b` are only taken near the fibre
  have hK : IsClosed (g '' O'ᶜ) := (hO'.isClosed_compl.isCompact.image hgc).isClosed
  have hbK : b ∉ g '' O'ᶜ := fun ⟨x, hx, hxb⟩ => hx (hSO' hxb)
  let q : Circle → ℂ := fun z => ((z * b⁻¹ : Circle) : ℂ)
  have hq : Continuous q := continuous_subtype_val.comp (continuous_id.mul continuous_const)
  let U : Set Circle := (q ⁻¹' Complex.slitPlane ∩ (fun z => Complex.arg (q z)) ⁻¹' Ioo (-η) η) ∩
    (g '' O'ᶜ)ᶜ
  have hqarg : ContinuousOn (fun z => Complex.arg (q z)) (q ⁻¹' Complex.slitPlane) := fun z hz =>
    ((Complex.continuousAt_arg (x := q z) hz).comp hq.continuousAt).continuousWithinAt
  have hUo : IsOpen U :=
    (hqarg.isOpen_inter_preimage (Complex.isOpen_slitPlane.preimage hq) isOpen_Ioo).inter
      hK.isOpen_compl
  have hbU : b ∈ U := by
    refine ⟨⟨?_, ?_⟩, hbK⟩
    · simp [q, Complex.one_mem_slitPlane]
    · simp [q, hη0]
  have hUarg : ∀ z ∈ U, Complex.arg (q z) ∈ Ioo (-η) η := fun z hz => hz.1.2
  have harg : ∀ z : U, Circle.exp (Complex.arg (q z)) = (z : Circle) * b⁻¹ := fun z =>
    Circle.exp_arg _
  have hca : Continuous fun z : U => Complex.arg (q z) := continuous_iff_continuousAt.2 fun z =>
    (Complex.continuousAt_arg z.2.1.1).comp_of_eq (hq.comp continuous_subtype_val).continuousAt rfl
  have hin : ∀ y : ↥(g ⁻¹' U), (y : W) ∈ O' := fun y => by_contra fun h => y.2.2 ⟨y, h, rfl⟩
  have hback : ∀ y : ↥(g ⁻¹' U), Θ (-Complex.arg (q (g y))) y ∈ g ⁻¹' {b} := fun y => by
    have hr := hUarg _ y.2
    rw [mem_preimage, mem_singleton_iff, hturn (hstay y (hin y)) _ ⟨by linarith [hr.2],
      by linarith [hr.1]⟩, Circle.exp_neg, harg ⟨g y, y.2⟩]
    group
  have hfwd : ∀ p : ↥U × ↥(g ⁻¹' {b}), g (Θ (Complex.arg (q p.1)) p.2) = p.1 := fun p => by
    rw [hturn (hstay p.2 (hSO' p.2.2)) _ (hUarg _ p.1.2), harg, show g p.2 = b from p.2.2]
    group
  refine ⟨U, { toFun := fun y => (⟨g y, y.2⟩, ⟨_, hback y⟩)
               invFun := fun p => ⟨Θ (Complex.arg (q p.1)) p.2,
                 show g _ ∈ U from (hfwd p).symm ▸ p.1.2⟩
               left_inv := fun y => Subtype.ext ?_
               right_inv := fun p => ?_
               continuous_toFun := ?_
               continuous_invFun := ?_ }, hUo, hbU, fun y => rfl⟩
  · show Θ (Complex.arg (q (g y))) (Θ (-Complex.arg (q (g y))) y) = y
    rw [← hΘadd, add_neg_cancel, hΘ0]
  · refine Prod.ext (Subtype.ext (hfwd p)) (Subtype.ext ?_)
    show Θ (-Complex.arg (q (g (Θ (Complex.arg (q p.1)) p.2)))) _ = p.2
    rw [hfwd, ← hΘadd, neg_add_cancel, hΘ0]
  · have hg' : Continuous fun y : ↥(g ⁻¹' U) => (⟨g y, y.2⟩ : U) :=
      (hgc.comp continuous_subtype_val).subtype_mk _
    exact hg'.prodMk ((hΘc.comp ((hca.comp hg').neg.prodMk continuous_subtype_val)).subtype_mk _)
  · exact (hΘc.comp ((hca.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end Circle

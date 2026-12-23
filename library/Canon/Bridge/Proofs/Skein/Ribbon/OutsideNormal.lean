import Canon.Bridge.Proofs.Skein.Ribbon.ChartChange
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Lemmas.RibbonGraph.Det3

/-!
# A field of normals with prescribed values near a compact set

The cross product of direction and band vector in a chart, divided by the length of the direction,
is a normal that does not see the parametrisation. A cut off mixes it with the first coordinate
vector of a second chart where this vector is a normal too.

## Main definitions and results

* `RibbonSkein.OtherBridge.outsideNormal`: the mixed normal.
* `RibbonSkein.OtherBridge.exists_cutoff`: the cut off.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open RibbonGraphB (det3 cross3)

/-- The cross product divided by the length of the first vector. -/
def canNormal (u w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))⁻¹ • cross3 u w

theorem canNormal_smul_left (u w : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    canNormal (r • u) w = canNormal u w := by
  have hsq : (r • u).1 ^ 2 + (r • u).2.1 ^ 2 + (r • u).2.2 ^ 2 =
      r ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hc : cross3 (r • u) w = r • cross3 u w := by
    ext <;> simp [cross3] <;> ring
  rw [canNormal, canNormal, hsq, hc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

theorem det3_canNormal_pos {u w : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![u, w]) :
    0 < det3 u w (canNormal u w) := by
  rw [canNormal, RibbonGraphB.det3_smul_right]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (RibbonGraphB.sq_length_pos (h.ne_zero 0))))
    (RibbonGraphB.det3_cross3_pos h)

theorem contDiffAt_canNormal {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => canNormal p.1 p.2) p := by
  have hq := RibbonGraphB.sq_length_pos hp
  refine ContDiffAt.smul (f := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (Real.sqrt (p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.1.2.2 ^ 2))⁻¹)
    (g := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => cross3 p.1 p.2) ?_
    (RibbonGraphB.ContDiff.cross3 contDiff_fst contDiff_snd).contDiffAt
  refine ContDiffAt.inv ?_ (Real.sqrt_pos.2 hq).ne'
  exact ContDiffAt.sqrt (by fun_prop) hq.ne'

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (χ : M → ℝ)
  (φ ψ : SpaceChart o)

theorem SpaceChart.pull_push_inv {x : M} (hx : x ∈ φ.image) (a : ℝ × ℝ × ℝ) :
    φ.pull x (φ.push (φ.inv x) a) = a := by
  have h := φ.pull_push (φ.inv_mem hx) a
  rwa [φ.chart_inv hx] at h

/-- The normal at the point `x` of a strand with velocity `u` and band vector `w`: the first
coordinate vector of `φ` mixed by `χ` with the cross product in `ψ`. -/
def outsideNormal (x : M) (u w : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) :=
  χ x • φ.push (φ.inv x) (1, 0, 0) +
    (1 - χ x) • ψ.push (ψ.inv x) (canNormal (ψ.pull x u) (ψ.pull x w))

/-- Positive multiples of the velocity give the same normal. -/
theorem outsideNormal_smul_left (x : M) (u w : (EuclideanSpace ℝ (Fin 3))) {r : ℝ} (hr : 0 < r) :
    outsideNormal χ φ ψ x (r • u) w = outsideNormal χ φ ψ x u w := by
  unfold outsideNormal
  rw [map_smul, canNormal_smul_left _ _ hr]

/-- The mixed normal completes velocity and band vector to a positive frame. -/
theorem isPositiveFrame_outsideNormal (hψ : T.1.image ⊆ ψ.image) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) (hχ : χ (T.1.curve e t) ∈ Icc (0 : ℝ) 1)
    (h : χ (T.1.curve e t) ≠ 0 → IsPositiveFrame (o.toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2
        (φ.push (φ.inv (T.1.curve e t)) (1, 0, 0)))) :
    IsPositiveFrame (o.toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2
        (outsideNormal χ φ ψ (T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2)) := by
  have hx := hψ (curve_mem_image e ht)
  refine (ψ.isPositiveFrame_iff hx _ _ _).2 ?_
  unfold outsideNormal
  rw [map_add (ψ.pull _), map_smul (ψ.pull _), map_smul (ψ.pull _),
    ψ.pull_push_inv hx, RibbonGraphB.det3_add_right, RibbonGraphB.det3_smul_right,
    RibbonGraphB.det3_smul_right]
  have hcan := det3_canNormal_pos (linearIndependent_pull hψ e ht)
  rcases eq_or_ne (χ (T.1.curve e t)) 0 with h0 | h0
  · rw [h0, zero_mul, zero_add, sub_zero, one_mul]
    exact hcan
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne hχ.1 (Ne.symm h0)) ((ψ.isPositiveFrame_iff hx _ _ _).1 (h h0)))
      (mul_nonneg (sub_nonneg.2 hχ.2) hcan.le)

variable {χ φ ψ}

/-- The mixed normal read in the chart of the graph is smooth. -/
theorem contDiffWithinAt_outsideNormal (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) {θ : SpaceChart o}
    (hθ : T.1.image ⊆ θ.image) (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e)
    (hx : T.1.curve e t ∈ ψ.image)
    (h : T.1.curve e t ∈ φ.image ∨ ∀ᶠ y in 𝓝 (T.1.curve e t), χ y = 0) :
    ContDiffWithinAt ℝ ∞ (fun s => θ.pull (T.1.curve e s)
      (outsideNormal χ φ ψ (T.1.curve e s) (T.1.velocity e s) (T.1.band e s).2))
      (T.1.domain e) t := by
  have hc := contMDiffOn_curve e t ht
  have hχc : ContDiffWithinAt ℝ ∞ (fun s => χ (T.1.curve e s)) (T.1.domain e) t :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 (hχ.contMDiffAt.comp_contMDiffWithinAt t hc)
  have hu := contDiffWithinAt_pull_velocity (φ := ψ) hθ e ht hx
  have hu0 : ψ.pull (T.1.curve e t) (T.1.velocity e t) ≠ 0 := fun h0 =>
    velocity_ne_zero e ht (ψ.injective_pull hx (h0.trans (map_zero _).symm))
  have hcan : ContDiffWithinAt ℝ ∞ (fun s => canNormal
      (ψ.pull (T.1.curve e s) (T.1.velocity e s)) (ψ.pull (T.1.curve e s) (T.1.band e s).2))
      (T.1.domain e) t :=
    ContDiffAt.comp_contDiffWithinAt
      (g := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => canNormal p.1 p.2) t
      (contDiffAt_canNormal (p := (_, _)) hu0)
      (hu.prodMk (contDiffWithinAt_pull_band ψ e ht hx))
  have h1 := contDiffWithinAt_push hθ e ht hx hcan
  simp only [outsideNormal, map_add, map_smul]
  refine ContDiffWithinAt.add ?_ ((contDiffWithinAt_const.sub hχc).smul h1)
  rcases h with hφ | h0
  · exact hχc.smul (contDiffWithinAt_push hθ e ht hφ contDiffWithinAt_const)
  · have hev : ∀ᶠ s in 𝓝[T.1.domain e] t, χ (T.1.curve e s) = 0 :=
      hc.continuousWithinAt.eventually h0
    refine (contDiffWithinAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev] with s hs
      rw [hs, zero_smul]
    · rw [h0.self_of_nhds, zero_smul]

/-- **The cut off** of a compact set on which the first coordinate vector of `φ` is a normal. -/
theorem exists_cutoff [T2Space M] [CompactSpace M] (φ : SpaceChart o) {ψ : SpaceChart o}
    (hψ : T.1.image ⊆ ψ.image) {P : Set M} (hP : IsCompact P) (hPφ : P ⊆ φ.image)
    (hpos : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ P →
      IsPositiveFrame (o.toFun (T.1.curve e t)) (frame3 (x := T.1.curve e t) (T.1.velocity e t)
        (T.1.band e t).2 (φ.push (φ.inv (T.1.curve e t)) (1, 0, 0)))) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ P, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ (∀ x, x ∈ φ.image ∨ ∀ᶠ y in 𝓝 x, χ y = 0) ∧
      ∀ e, ∀ t ∈ T.1.domain e, χ (T.1.curve e t) ≠ 0 →
        IsPositiveFrame (o.toFun (T.1.curve e t)) (frame3 (x := T.1.curve e t) (T.1.velocity e t)
          (T.1.band e t).2 (φ.push (φ.inv (T.1.curve e t)) (1, 0, 0))) := by
  let f : T.1.Strand → ℝ → ℝ := fun e s =>
    det3 (φ.pull (T.1.curve e s) (T.1.velocity e s)) (φ.pull (T.1.curve e s) (T.1.band e s).2)
      (1, 0, 0)
  let bad : T.1.Strand → Set ℝ := fun e =>
    {s ∈ Icc (0 : ℝ) 1 | T.1.curve e s ∈ φ.image ∧ f e s ≤ 0}
  have hiff : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ φ.image →
      (IsPositiveFrame (o.toFun (T.1.curve e t)) (frame3 (x := T.1.curve e t) (T.1.velocity e t)
        (T.1.band e t).2 (φ.push (φ.inv (T.1.curve e t)) (1, 0, 0))) ↔ 0 < f e t) :=
    fun e t _ hx => (φ.isPositiveFrame_iff hx _ _ _).trans (by rw [φ.pull_push_inv hx])
  have hbad : ∀ e, closure (bad e) ⊆ Icc (0 : ℝ) 1 := fun e =>
    closure_minimal (fun s hs => hs.1) isClosed_Icc
  let B : Set M := ⋃ e, T.1.curve e '' closure (bad e)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun e =>
    ((isCompact_Icc.of_isClosed_subset isClosed_closure (hbad e)).image_of_continuousOn
      ((contMDiffOn_curve e).continuousOn.mono
        ((hbad e).trans (Icc_subset_domain e)))).isClosed
  have hPU : P ⊆ φ.image ∩ Bᶜ := fun x hx => ⟨hPφ hx, fun hxB => by
    obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.1 hxB
    have hsd : s ∈ T.1.domain e := Icc_subset_domain e (hbad e hs)
    have hxφ := hPφ hx
    have hf : ContinuousWithinAt (f e) (T.1.domain e) s := by
      have h1 := (contDiffWithinAt_pull_velocity (φ := φ) hψ e hsd hxφ).continuousWithinAt
      have h2 := (contDiffWithinAt_pull_band φ e hsd hxφ).continuousWithinAt
      simp only [f, det3]
      fun_prop
    have hev : ∀ᶠ u in 𝓝[T.1.domain e] s, 0 < f e u :=
      hf.eventually (lt_mem_nhds ((hiff e s hsd hxφ).1 (hpos e s hsd hx)))
    have hbd : bad e ⊆ T.1.domain e := fun u hu => Icc_subset_domain e hu.1
    obtain ⟨u, hu, hpu⟩ := ((mem_closure_iff_frequently.1 hs).and_eventually
      (eventually_nhdsWithin_iff.1 hev)).exists
    exact absurd (hpu (hbd hu)) (not_lt.2 hu.2.2)⟩
  obtain ⟨W, hW, hPW, hWU, -⟩ := exists_open_between_and_isCompact_closure hP
    (φ.isOpen_image.inter hB.isOpen_compl) hPU
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (isClosed_compl_iff.2 hW) hP.isClosed (disjoint_compl_left_iff_subset.2 hPW)
  refine ⟨χ, χ.contMDiff, hχI, fun x hx => hχ1.filter_mono (nhds_le_nhdsSet hx), fun x => ?_,
    fun e t ht hne => ?_⟩
  · by_cases hx : x ∈ W
    · exact Or.inl (hWU (subset_closure hx)).1
    · exact Or.inr (hχ0.filter_mono (nhds_le_nhdsSet hx))
  · have hW' : T.1.curve e t ∈ W := by
      by_contra hnW
      exact hne (hχ0.self_of_nhdsSet _ hnW)
    obtain ⟨hxφ, hxB⟩ := hWU (subset_closure hW')
    obtain ⟨s, hs, hband, hvel⟩ := exists_Icc_point hψ e ht
    have hc : T.1.curve e t = T.1.curve e s := congrArg Bundle.TotalSpace.proj hband
    refine (hiff e t ht hxφ).2 ?_
    have hfs : f e t = f e s := by
      simp only [f]
      rw [hvel, hc, congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : (EuclideanSpace ℝ (Fin 3))))
          hband]
    rw [hfs]
    by_contra hle
    exact hxB (mem_iUnion.2 ⟨e, s, subset_closure ⟨hs, hc ▸ hxφ, not_lt.1 hle⟩, hc.symm⟩)

end RibbonSkein.OtherBridge

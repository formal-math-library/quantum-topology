import Canon.AlgebraicTopology.ObstructionTheory.Section
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

universe u v

open Set Bundle Topology unitInterval Module Topology.RelCWComplex

noncomputable section

namespace ObstructionTheory.SectionSanity

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The graph `x ↦ (x, f x)` of `f : S → Y`, a section of `X × Y → X` over `S`. -/
def graphSection {Y : Type v} [TopologicalSpace Y] {m : ℕ} (f : C(skeletonLT C (m : ℕ), Y)) :
    ContinuousSection (Set.restrictPreimage (skeletonLT C (m : ℕ) : Set X) (Prod.fst : X × Y → X))
    where
  toFun x := ⟨(x.1, f x), x.2⟩
  continuous_toFun := (continuous_subtype_val.prodMk f.continuous).subtype_mk _
  proj_apply _ := rfl

/-- The second coordinate on a fibre of `X × Y → X`. -/
def fibreSnd {Y : Type v} [TopologicalSpace Y] (b : X) : C((Prod.fst : X × Y → X) ⁻¹' {b}, Y) :=
  ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

private theorem bool_const {Z : Type*} [TopologicalSpace Z] {φ : I × Z → Bool}
    (hφ : Continuous φ) (t t' : I) (z : Z) : φ (t, z) = φ (t', z) :=
  PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (hφ.comp (continuous_id.prodMk continuous_const)) (x := t) (y := t')

/-- For the product bundle and the graph of `f`, the class `ω_s(j)` (any lift) pushes forward to
the obstruction cochain `θ(f)(j) = [f ∘ Φⱼ|Sⁿ]` of the map `f`.
Catalogue: ht-con-obstruction-cochain-obstruction-theory-for-sections. -/
theorem sectionObstructionCochain_graph {Y : Type v} [TopologicalSpace Y] {n : ℕ}
    (f : C(skeletonLT C (n + 1 : ℕ), Y))
    (G : ∀ j, SectionObstructionLift C (Prod.fst : X × Y → X) (graphSection C f) j)
    (j : cell C (n + 1))
    (g : C(Metric.sphere (0 : Fin (n + 1) → ℝ) 1, (Prod.fst : X × Y → X) ⁻¹' {map (n + 1) j 0}))
    (hg : sectionObstructionCochain C Prod.fst G j = Quot.mk _ g) :
    Quot.mk _ ((fibreSnd _).comp g) = obstructionCochain C f j := by
  unfold sectionObstructionCochain at hg
  have h := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1 (Quot.eqvGen_exact hg)
  unfold obstructionCochain
  refine Quot.sound ((ContinuousMap.Homotopic.refl (fibreSnd _)).comp h.symm |>.trans ⟨{
    toFun := fun q ↦ ((G j).toContinuousMap (σ q.1, q.2)).2
    continuous_toFun := continuous_snd.comp ((G j).continuous.comp
      ((continuous_symm.comp continuous_fst).prodMk continuous_snd))
    map_zero_left := fun x ↦ congrArg (fun t ↦ ((G j).toContinuousMap (t, x)).2) symm_zero
    map_one_left := fun x ↦ (congrArg (fun t ↦ ((G j).toContinuousMap (t, x)).2) symm_one).trans
      (congrArg Prod.snd ((G j).apply_zero x)) }⟩)

/-- Discrete fibre `Bool`: `ω_s(j)` is the class of the constant map at `(Φⱼ(0), y)` iff `f = y`
on the boundary of the cell, i.e. iff the graph section extends over the cell.
Catalogue: ht-con-obstruction-cochain-obstruction-theory-for-sections. -/
theorem sectionObstructionCochain_graph_bool {n : ℕ} (f : C(skeletonLT C (n + 1 : ℕ), Bool))
    (G : ∀ j, SectionObstructionLift C (Prod.fst : X × Bool → X) (graphSection C f) j)
    (j : cell C (n + 1)) (y : Bool) :
    sectionObstructionCochain C Prod.fst G j =
        Quot.mk _ (ContinuousMap.const _ ⟨(map (n + 1) j 0, y), rfl⟩) ↔
      ∀ (x : Fin (n + 1) → ℝ) (hx : x ∈ Metric.sphere 0 1),
        f ⟨map (n + 1) j x, cellFrontier_subset_skeletonLT (n + 1) j ⟨x, hx, rfl⟩⟩ = y := by
  have hG : ∀ x, ((G j).toContinuousMap (1, x)).2 =
      f ⟨map (n + 1) j x, cellFrontier_subset_skeletonLT (n + 1) j ⟨x, x.2, rfl⟩⟩ := fun x ↦
    (bool_const (continuous_snd.comp (G j).continuous) 1 0 x).trans
      (congrArg Prod.snd ((G j).apply_zero x))
  unfold sectionObstructionCochain
  constructor
  · intro h x hx
    obtain ⟨H⟩ := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1
      (Quot.eqvGen_exact h)
    have := bool_const (continuous_snd.comp (continuous_subtype_val.comp H.continuous)) 0 1
      ⟨x, hx⟩
    simp only [Function.comp_apply, ContinuousMap.Homotopy.apply_zero,
      ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply] at this
    exact (hG ⟨x, hx⟩).symm.trans this
  · intro h
    refine congrArg (Quot.mk _) (ContinuousMap.ext fun x ↦ Subtype.ext (Prod.ext ?_ ?_))
    · simpa using (G j).proj_apply 1 x
    · exact (hG x).trans (h x.1 x.2)

/-- For the product bundle and graphs of `f, f'`, `η(j)` (any lift) pushes forward to May's
deformation cochain `d(j) = [H ∘ (Φⱼ × 1)|∂(Dⁿ × I)]` of any `H` that is `f` on `Xⁿ × 0`, `f'` on
`Xⁿ × 1` and `f` on `Xⁿ⁻¹ × I`.
Catalogue: ht-con-difference-cochain-2. -/
theorem sectionDifferenceCochain_graph {Y : Type u} [TopologicalSpace Y] {n : ℕ}
    (f f' : C(skeletonLT C (n + 1 : ℕ), Y))
    (G : ∀ j, SectionDifferenceLift C (Prod.fst : X × Y → X) (graphSection C f)
      (graphSection C f') j)
    (H : C(prismSkeleton C n, Y))
    (h0 : ∀ (x : X) (hx : x ∈ skeletonLT C (n + 1 : ℕ)),
      H ⟨((x, 0) : X × I), Or.inl ⟨hx, Or.inl rfl⟩⟩ = f ⟨x, hx⟩)
    (h1 : ∀ (x : X) (hx : x ∈ skeletonLT C (n + 1 : ℕ)),
      H ⟨((x, 1) : X × I), Or.inl ⟨hx, Or.inr rfl⟩⟩ = f' ⟨x, hx⟩)
    (hside : ∀ (x : X) (hx : x ∈ skeletonLT C (n : ℕ)) (t : I),
      H ⟨(x, t), Or.inr hx⟩ = f ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩)
    (j : cell C n) (g : C(prismBoundary n, (Prod.fst : X × Y → X) ⁻¹' {map n j 0}))
    (hg : sectionDifferenceCochain C Prod.fst G j = Quot.mk _ g) :
    Quot.mk _ ((fibreSnd _).comp g) = deformationCochain C H j := by
  unfold sectionDifferenceCochain at hg
  have h := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1 (Quot.eqvGen_exact hg)
  unfold deformationCochain
  refine Quot.sound ((ContinuousMap.Homotopic.refl (fibreSnd _)).comp h.symm |>.trans ⟨{
    toFun := fun q ↦ ((G j).toContinuousMap (σ q.1, q.2)).2
    continuous_toFun := continuous_snd.comp ((G j).continuous.comp
      ((continuous_symm.comp continuous_fst).prodMk continuous_snd))
    map_zero_left := fun x ↦ congrArg (fun t ↦ ((G j).toContinuousMap (t, x)).2) symm_zero
    map_one_left := ?_ }⟩)
  rintro ⟨⟨x, t⟩, hx, hxt⟩
  refine (congrArg (fun τ ↦ ((G j).toContinuousMap (τ, ⟨(x, t), hx, hxt⟩)).2) symm_one).trans ?_
  rcases hxt with hs | ht | ht
  · exact (congrArg Prod.snd ((G j).apply_zero_of_left _ (.inl hs))).trans
      (hside _ (cellFrontier_subset_skeletonLT n j ⟨_, hs, rfl⟩) _).symm
  · change t = 0 at ht
    subst ht
    exact (congrArg Prod.snd ((G j).apply_zero_of_left _ (.inr rfl))).trans
      (h0 _ (closedCell_subset_skeletonLT n j ⟨_, hx, rfl⟩)).symm
  · change t = 1 at ht
    subst ht
    exact (congrArg Prod.snd ((G j).apply_zero_of_right _ rfl)).trans
      (h1 _ (closedCell_subset_skeletonLT n j ⟨_, hx, rfl⟩)).symm

/-- Discrete fibre `Bool`: if `η(j)` is the class of a constant map then `f = f'` on the closed
cell (the second section enters the cochain).
Catalogue: ht-con-difference-cochain-2. -/
theorem sectionDifferenceCochain_graph_bool {n : ℕ} (f f' : C(skeletonLT C (n + 1 : ℕ), Bool))
    (G : ∀ j, SectionDifferenceLift C (Prod.fst : X × Bool → X) (graphSection C f)
      (graphSection C f') j) (j : cell C n) (y : Bool)
    (h : sectionDifferenceCochain C Prod.fst G j =
      Quot.mk _ (ContinuousMap.const _ ⟨(map n j 0, y), rfl⟩))
    (x : Fin n → ℝ) (hx : x ∈ Metric.closedBall 0 1) :
    f ⟨map n j x, closedCell_subset_skeletonLT n j ⟨x, hx, rfl⟩⟩ =
      f' ⟨map n j x, closedCell_subset_skeletonLT n j ⟨x, hx, rfl⟩⟩ := by
  unfold sectionDifferenceCochain at h
  obtain ⟨H⟩ := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1
    (Quot.eqvGen_exact h)
  have key : ∀ z : prismBoundary n, ((G j).toContinuousMap (0, z)).2 = y := fun z ↦ by
    have h₁ := bool_const (continuous_snd.comp (G j).continuous) 0 1 z
    have h₂ := bool_const (continuous_snd.comp (continuous_subtype_val.comp H.continuous)) 0 1 z
    simp only [Function.comp_apply, ContinuousMap.Homotopy.apply_zero,
      ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply] at h₂
    exact h₁.trans h₂
  have k0 := key ⟨((x, 0) : (Fin n → ℝ) × I), hx, .inr (.inl rfl)⟩
  have k1 := key ⟨((x, 1) : (Fin n → ℝ) × I), hx, .inr (.inr rfl)⟩
  exact ((congrArg Prod.snd ((G j).apply_zero_of_left _ (.inr rfl))).symm.trans k0).trans
    ((congrArg Prod.snd ((G j).apply_zero_of_right _ rfl)).symm.trans k1).symm

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem mem_ball_neg_one : (fun _ ↦ -1 : Fin 1 → ℝ) ∈ Metric.closedBall 0 1 := by
  simp [pi_norm_const]

private theorem mem_ball_one : (fun _ ↦ 1 : Fin 1 → ℝ) ∈ Metric.closedBall 0 1 := by
  simp [pi_norm_const]

/-- Trivial bundle `X × F` (transport by the trivialization): `ω(j) = 0` iff the
chosen frames at the two ends `Φⱼ(∓1)` have the same orientation.
Catalogue: ht-con-obstruction-cochain-to-extending-an-orientation-over-the-1-s. -/
theorem orientationObstructionCochain_trivial [FiniteDimensional ℝ F] {n : ℕ}
    (o : X → Basis (Fin n) ℝ F) (j : cell C 1) :
    orientationObstructionCochain (V := Trivial X F) C F (fun x ↦ o x) j = 0 ↔
      (o (map 1 j fun _ ↦ -1)).orientation = (o (map 1 j fun _ ↦ 1)).orientation := by
  have hΦ : Continuous fun x : Metric.closedBall (0 : Fin 1 → ℝ) 1 ↦ map 1 j x :=
    (continuousOn 1 j).comp_continuous continuous_subtype_val fun x ↦ x.2
  unfold orientationObstructionCochain
  split_ifs with h
  · refine iff_of_true rfl ?_
    obtain ⟨b, hb, hm, hp⟩ := h
    have hcont : ∀ i, Continuous fun x ↦ (b x i : F) := fun i ↦
      continuous_snd.comp ((Bundle.Trivial.homeomorphProd X F).continuous.comp (hb i))
    have hd : Continuous fun x ↦ (b ⟨_, mem_ball_neg_one⟩).det (b x) := by
      simp only [Basis.det_apply]
      refine Continuous.matrix_det (continuous_matrix fun i k ↦ ?_)
      simp only [Basis.toMatrix_apply, ← Basis.coord_apply]
      exact (LinearMap.continuous_of_finiteDimensional _).comp (hcont k)
    have hpos : 0 < (b ⟨_, mem_ball_neg_one⟩).det (b ⟨_, mem_ball_one⟩) := by
      by_contra hle
      have hc : PreconnectedSpace (Metric.closedBall (0 : Fin 1 → ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (a := ⟨_, mem_ball_one⟩)
        (b := ⟨_, mem_ball_neg_one⟩) (mem_univ _) (mem_univ _) hd.continuousOn
        ⟨not_lt.1 hle, by rw [Basis.det_self]; exact zero_le_one⟩
      exact ((b ⟨_, mem_ball_neg_one⟩).isUnit_det (b z)).ne_zero hz
    exact hm.symm.trans (((b _).orientation_eq_iff_det_pos _).2 hpos |>.trans hp)
  · refine iff_of_false (by decide) fun he ↦ h ⟨fun _ ↦ o (map 1 j fun _ ↦ -1), fun i ↦ ?_,
      rfl, he⟩
    exact (Bundle.Trivial.isInducing_toProd X F).continuous_iff.2 (hΦ.prodMk
      (continuous_const : Continuous fun _ : Metric.closedBall (0 : Fin 1 → ℝ) 1 ↦
        (o (map 1 j fun _ ↦ -1) i : F)))

/-- Rank `0`: every bundle is orientable, so `ω = 0` on every `1`-cell, for every choice `o`.
Catalogue: ht-con-obstruction-cochain-to-extending-an-orientation-over-the-1-s. -/
theorem orientationObstructionCochain_rank_zero {V : X → Type u} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] (o : ∀ x : skeletonLT C (1 : ℕ), Basis (Fin 0) ℝ (V x))
    (j : cell C 1) : orientationObstructionCochain C F o j = 0 := by
  have hv : map 1 j (fun _ ↦ -1) ∈ skeletonLT C (1 : ℕ) := cellFrontier_subset_skeletonLT 1 j
    ⟨fun _ ↦ -1, by simp [pi_norm_const], rfl⟩
  let L : ∀ b : X, V b ≃ₗ[ℝ] F := fun b ↦ ((trivializationAt F V b).continuousLinearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv
  unfold orientationObstructionCochain
  rw [if_pos ⟨fun x ↦ (o ⟨_, hv⟩).map ((L _).trans (L _).symm), fun i ↦ i.elim0, by
    simp only [Basis.orientation_isEmpty], by simp only [Basis.orientation_isEmpty]⟩]

private theorem sphere_fin_one {x : Fin 1 → ℝ} (hx : x ∈ Metric.sphere 0 1) :
    x = (fun _ ↦ -1) ∨ x = fun _ ↦ 1 := by
  have hxc : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [mem_sphere_zero_iff_norm, hxc, pi_norm_const, Real.norm_eq_abs] at hx
  rcases (abs_eq zero_le_one).1 hx with h | h
  · exact .inr (hxc.trans (by rw [h]))
  · exact .inl (hxc.trans (by rw [h]))

private theorem pos_mul_of_ne_zero {φ : I → ℝ} (hφ : Continuous φ) (h : ∀ t, φ t ≠ 0) :
    0 < φ 0 * φ 1 := by
  rcases (h 0).lt_or_gt with h0 | h0 <;> rcases (h 1).lt_or_gt with h1 | h1
  · exact mul_pos_of_neg_of_neg h0 h1
  · obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1)
      hφ.continuousOn ⟨h0.le, h1.le⟩
    exact absurd ht (h t)
  · obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ 1) (mem_univ 0)
      hφ.continuousOn ⟨h1.le, h0.le⟩
    exact absurd ht (h t)
  · exact mul_pos h0 h1

private theorem exists_const_iff
    {g : C(Metric.sphere (0 : Fin 1 → ℝ) 1, StiefelManifold ℝ ℝ 1)} {a b : ℝ}
    (ha : (g ⟨fun _ ↦ -1, by simp [pi_norm_const]⟩).1 0 = a)
    (hb : (g ⟨fun _ ↦ 1, by simp [pi_norm_const]⟩).1 0 = b) :
    (∃ c, Quot.mk ContinuousMap.Homotopic g =
      Quot.mk ContinuousMap.Homotopic (ContinuousMap.const _ c)) ↔ 0 < a * b := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨H⟩ := (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).1
      (Quot.eqvGen_exact hc)
    have hs (x) : 0 < (g x).1 0 * c.1 0 := by
      have := pos_mul_of_ne_zero (φ := fun t ↦ (H (t, x)).1 0)
        (((continuous_apply 0).comp continuous_subtype_val).comp
          (H.continuous.comp (continuous_id.prodMk continuous_const)))
        fun t ↦ (H (t, x)).2.ne_zero 0
      simpa using this
    have hc0 : c.1 0 ≠ 0 := c.2.ne_zero 0
    have h₁ := hs ⟨fun _ ↦ -1, by simp [pi_norm_const]⟩
    have h₂ := hs ⟨fun _ ↦ 1, by simp [pi_norm_const]⟩
    rw [ha] at h₁
    rw [hb] at h₂
    nlinarith [mul_pos h₁ h₂, sq_nonneg (c.1 0), mul_self_pos.2 hc0]
  · intro hab
    have hb0 : b ≠ 0 := by rw [← hb]; exact (g _).2.ne_zero 0
    have hsign (x : Metric.sphere (0 : Fin 1 → ℝ) 1) : 0 < (g x).1 0 * b := by
      rcases sphere_fin_one x.2 with h | h
      · rw [show x = ⟨fun _ ↦ -1, by simp [pi_norm_const]⟩ from Subtype.ext h, ha]; exact hab
      · rw [show x = ⟨fun _ ↦ 1, by simp [pi_norm_const]⟩ from Subtype.ext h, hb]
        exact mul_self_pos.2 hb0
    refine ⟨g ⟨fun _ ↦ 1, by simp [pi_norm_const]⟩, Quot.sound ⟨{
      toFun := fun q ↦ ⟨(1 - (q.1 : ℝ)) • (g q.2).1 + (q.1 : ℝ) • (g ⟨fun _ ↦ 1, by
        simp [pi_norm_const]⟩).1, linearIndependent_unique_iff.2 fun h0 ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.default_eq_zero, hb] at h0
          have h2 : ((1 - (q.1 : ℝ)) * (g q.2).1 0 + q.1 * b) * b = 0 := by rw [h0, zero_mul]
          have hu := hsign q.2
          rcases q.1.2.1.eq_or_lt with ht | ht
          · rw [← ht] at h2; nlinarith
          · nlinarith [mul_nonneg (sub_nonneg.2 q.1.2.2) hu.le, mul_pos ht (mul_self_pos.2 hb0)]⟩
      continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).smul (continuous_subtype_val.comp (g.continuous.comp
        continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).smul
        continuous_const)).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (by simp)
      map_one_left := fun x ↦ Subtype.ext (by simp) }⟩⟩

/-- The characteristic map of a cell as a map on the closed disk. -/
abbrev cellMap (k : ℕ) (j : cell C k) : C(Metric.closedBall (0 : Fin k → ℝ) 1, X) :=
  ⟨fun x ↦ map k j x, (continuousOn k j).comp_continuous continuous_subtype_val fun x ↦ x.2⟩

/-- Trivial line bundle over a `1`-cell, canonical trivialization: the obstruction to extending
the nowhere-zero section `w` over the cell is the class of a constant map iff `w` has the same
sign at both ends (the comparison map `S⁰ → ℝ ∖ 0` is then nullhomotopic).
Catalogue: ht-con-primary-obstruction-to-triviality-of-a-vector-bundle. -/
theorem trivialityObstructionCochain_trivial_line (w : X → Basis (Fin 1) ℝ ℝ)
    (hs : ∀ i, Continuous fun x : skeletonLT C (1 : ℕ) ↦
      TotalSpace.mk' ℝ (E := Trivial X ℝ) (x : X) (w x i)) (j : cell C 1) :
    (haveI := Trivialization.pullback_linear ℝ (Trivial.trivialization X ℝ) (cellMap C 1 j)
      ∃ c, trivialityObstructionCochain (V := Trivial X ℝ) C (fun x ↦ w x) hs j
        ((Trivial.trivialization X ℝ).pullback (cellMap C 1 j)) rfl =
        Quot.mk _ (ContinuousMap.const _ c)) ↔
      0 < w (map 1 j fun _ ↦ -1) 0 * w (map 1 j fun _ ↦ 1) 0 := by
  unfold trivialityObstructionCochain
  exact exists_const_iff rfl rfl

/-- Catalogue: ht-con-primary-obstruction-to-triviality-of-a-vector-bundle. -/
theorem trivialityObstructionCochain_eq_const_of_extends {V : X → Type u}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] {n k : ℕ}
    (S : ∀ x : skeletonLT C (k + 1 : ℕ), Basis (Fin n) ℝ (V x))
    (hS : ∀ i, Continuous fun x : skeletonLT C (k + 1 : ℕ) ↦ TotalSpace.mk' F (x : X) (S x i))
    (hs : ∀ i, Continuous fun x : skeletonLT C (k : ℕ) ↦ TotalSpace.mk' F (x : X)
      (S ⟨x, skeletonLT_mono (by exact_mod_cast k.le_succ) x.2⟩ i))
    (j : cell C k) (e : Trivialization F
      (π F ((fun x : Metric.closedBall (0 : Fin k → ℝ) 1 ↦ map k j x) *ᵖ V)))
    [e.IsLinear ℝ] (he : e.baseSet = univ) :
    ∃ c, trivialityObstructionCochain C (fun x : skeletonLT C (k : ℕ) ↦
      S ⟨x, skeletonLT_mono (by exact_mod_cast k.le_succ) x.2⟩) hs j e he =
      Quot.mk _ (ContinuousMap.const _ c) := by
  have hmem (z : Metric.closedBall (0 : Fin k → ℝ) 1) : map k j z ∈ skeletonLT C (k + 1 : ℕ) :=
    closedCell_subset_skeletonLT k j ⟨z, z.2, rfl⟩
  let Fz : Metric.closedBall (0 : Fin k → ℝ) 1 → StiefelManifold ℝ F n := fun z ↦
    ⟨fun i ↦ (e ⟨z, S ⟨map k j z, hmem z⟩ i⟩).2, (S ⟨map k j z, hmem z⟩).linearIndependent.map'
      (e.linearEquivAt ℝ z (he ▸ mem_univ _)).toLinearMap (LinearEquiv.ker _)⟩
  have hFz : Continuous Fz := by
    refine (continuous_pi fun i ↦ continuous_snd.comp (e.continuousOn.comp_continuous
      ((inducing_pullbackTotalSpaceEmbedding F V _).continuous_iff.2 ?_)
      fun x ↦ e.mem_source.2 (he ▸ mem_univ _))).subtype_mk _
    exact continuous_id.prodMk ((hS i).comp (((continuousOn k j).comp_continuous
      continuous_subtype_val fun z ↦ z.2).subtype_mk _))
  have hball (q : I × Metric.sphere (0 : Fin k → ℝ) 1) :
      (1 - (q.1 : ℝ)) • (q.2 : Fin k → ℝ) ∈ Metric.closedBall 0 1 :=
    mem_closedBall_zero_iff.2 (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 q.2.2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
      linarith [q.1.2.1])
  unfold trivialityObstructionCochain
  refine ⟨Fz ⟨0, Metric.mem_closedBall_self zero_le_one⟩, Quot.sound ⟨{
    toFun := fun q ↦ Fz ⟨_, hball q⟩
    continuous_toFun := hFz.comp (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    map_zero_left := fun x ↦ congrArg Fz (Subtype.ext (by simp) :
      (⟨_, hball (0, x)⟩ : Metric.closedBall (0 : Fin k → ℝ) 1) =
        ⟨x, Metric.sphere_subset_closedBall x.2⟩)
    map_one_left := fun x ↦ congrArg Fz (Subtype.ext (by simp) :
      (⟨_, hball (1, x)⟩ : Metric.closedBall (0 : Fin k → ℝ) 1) =
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩) }⟩⟩

section IntervalModels

open Metric Real

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The characteristic map of the edge of the interval: `x ↦ x₀` on `D¹ = [-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := x 0
  invFun y := fun _ ↦ y
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' x hx := abs_lt.1 (mem_ball_fin_one.1 hx)
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 hy)
  left_inv' x _ := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The cells of the interval: two vertices (`true ↦ 1`, `false ↦ -1`), one edge. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The vertex `±1` of the interval indexed by `b`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic maps of the interval: the points `±1`, and `intervalCellMap`. -/
noncomputable def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of a vertex is that vertex. -/
theorem intervalMap_zero_image (b : intervalCell 0) :
    intervalMap 0 b '' ball 0 1 = {intervalVertex b} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem intervalMap_one_image (i : intervalCell 1) :
    intervalMap 1 i '' ball 0 1 = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact intervalCellMap.map_source hx
  · intro hy
    exact ⟨fun _ ↦ y, intervalCellMap.map_target hy, rfl⟩

/-- The CW structure on the interval `[-1, 1] ⊆ ℝ`: vertices `±1`, one edge. -/
@[instance_reducible]
noncomputable def intervalCWComplex : _root_.Topology.CWComplex (Icc (-1 : ℝ) 1) :=
  _root_.Topology.CWComplex.mkFinite (Icc (-1 : ℝ) 1) intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [intervalMap_zero_image, intervalMap_zero_image, disjoint_singleton]
        intro h
        refine hne ?_
        cases i <;> cases j <;> first | rfl | norm_num [intervalVertex] at h
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_left]
        cases i <;> norm_num [intervalVertex]
      · exact PEmpty.elim j
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_right]
        cases j <;> norm_num [intervalVertex]
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalVertex _ = x 0
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> rw [h] <;>
          norm_num [intervalVertex]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, i, x, hx, rfl⟩
        match n, i with
        | 0, b =>
          change intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> norm_num [intervalVertex]
        | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
        | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y,
          mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

/-- `(1 - t) • x` lies in the closed unit ball for `x` in the closed unit ball. -/
theorem smul_mem_closedBall {m : ℕ} (t : I) {x : Fin m → ℝ} (hx : x ∈ closedBall 0 1) :
    (1 - (t : ℝ)) • x ∈ closedBall (0 : Fin m → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
  exact mul_le_one₀ (by linarith [t.2.1]) (norm_nonneg _) (mem_closedBall_zero_iff.1 hx)

omit [T2Space X] in
/-- The radial nullhomotopy `(t, x) ↦ Φⱼ((1 - t)x)` of a characteristic map, on any subset of
the closed disk. -/
theorem continuous_radial {m : ℕ} (j : cell C m) {S : Set (Fin m → ℝ)}
    (hS : S ⊆ closedBall 0 1) :
    Continuous fun q : I × S ↦ map m j ((1 - (q.1 : ℝ)) • (q.2 : Fin m → ℝ)) :=
  (continuousOn m j).comp_continuous ((continuous_const.sub (continuous_subtype_val.comp
    continuous_fst)).smul (continuous_subtype_val.comp continuous_snd))
    fun q ↦ smul_mem_closedBall q.1 (hS q.2.2)

/-- Hatcher's lift for the graph section of `f` in the product bundle `X × Y → X`: the base point
runs along `Φⱼ((1 - t)x)`, the fibre coordinate stays at `f(Φⱼ x)`. -/
def graphObstructionLift {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : C(skeletonLT C (n + 1 : ℕ), Y)) (j : cell C (n + 1)) :
    SectionObstructionLift C (Prod.fst : X × Y → X) (graphSection C f) j where
  toFun q := (map (n + 1) j ((1 - (q.1 : ℝ)) • (q.2 : Fin (n + 1) → ℝ)),
    f ⟨map (n + 1) j q.2, cellFrontier_subset_skeletonLT _ j ⟨q.2, q.2.2, rfl⟩⟩)
  continuous_toFun := (continuous_radial C j sphere_subset_closedBall).prodMk
    (f.continuous.comp (((continuousOn (n + 1) j).comp_continuous
      (continuous_subtype_val.comp continuous_snd)
      fun q ↦ sphere_subset_closedBall q.2.2).subtype_mk _))
  apply_zero x := by simp; rfl
  proj_apply _ _ := rfl

/-- Hatcher's lift for the graph sections of `f, f'` in `X × Y → X` (`Y` a real normed space),
`f = f'` on `Xⁿ⁻¹ ∪ A`: the base point runs along `Φⱼ((1 - t)x)`, the fibre coordinate stays at the
interpolation `f(Φⱼ x) + τ (f'(Φⱼ x) - f(Φⱼ x))`, which is `f` on `Dⁿ × 0 ∪ ∂Dⁿ × I` and `f'` on
`Dⁿ × 1`. -/
def graphDifferenceLift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (f f' : C(skeletonLT C (n + 1 : ℕ), Y))
    (hff' : ∀ (x : X) (hx : x ∈ skeletonLT C (n : ℕ)),
      f ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩ =
        f' ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩)
    (j : cell C n) :
    SectionDifferenceLift C (Prod.fst : X × Y → X) (graphSection C f) (graphSection C f') j where
  toFun q := (map n j ((1 - (q.1 : ℝ)) • q.2.1.1),
    f ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩ +
      (q.2.1.2 : ℝ) • (f' ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩ -
        f ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩))
  continuous_toFun := by
    have hΦ : Continuous fun q : I × prismBoundary n ↦ map n j q.2.1.1 :=
      (continuousOn n j).comp_continuous
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) fun q ↦ q.2.2.1
    have hF : ∀ g : C(skeletonLT C (n + 1 : ℕ), Y), Continuous fun q : I × prismBoundary n ↦
        g ⟨map n j q.2.1.1, closedCell_subset_skeletonLT n j ⟨_, q.2.2.1, rfl⟩⟩ :=
      fun g ↦ g.continuous.comp (hΦ.subtype_mk _)
    refine Continuous.prodMk ?_ ((hF f).add (((continuous_subtype_val.comp continuous_snd).comp
      (continuous_subtype_val.comp continuous_snd)).smul ((hF f').sub (hF f))))
    exact ((continuousOn n j).comp_continuous ((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
      fun q ↦ smul_mem_closedBall q.1 q.2.2.1)
  apply_zero_of_left y hy := by
    refine Prod.ext (by simp; rfl) ?_
    change _ = f _
    rcases hy with hs | h0
    · have := hff' _ (cellFrontier_subset_skeletonLT n j ⟨_, hs, rfl⟩)
      dsimp only
      rw [show f' _ = f _ from this.symm, sub_self, smul_zero, add_zero]
    · simp [h0]
  apply_zero_of_right y hy := by
    refine Prod.ext (by simp; rfl) ?_
    change _ = f' _
    simp [hy]
  proj_apply _ _ := rfl

attribute [local instance] intervalCWComplex

/-- The `0`-skeleton of the interval is contained in its two vertices `{-1, 1}`. -/
theorem skeletonLT_one_subset :
    (skeletonLT (Icc (-1 : ℝ) 1) (1 : ℕ) : Set ℝ) ⊆ {-1, 1} := by
  intro x hx
  simp only [coe_skeletonLT, empty_union, mem_iUnion] at hx
  obtain ⟨m, hm, b, hb⟩ := hx
  obtain rfl : m = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hm)
  obtain ⟨y, -, rfl⟩ := hb
  change intervalVertex b ∈ ({-1, 1} : Set ℝ)
  cases b <;> simp [intervalVertex]

/-- The section `x ↦ (x, 0)` of `[-1, 1] × ℝ` over the `1`-skeleton (the whole interval). -/
def zeroSection : C(skeletonLT (Icc (-1 : ℝ) 1) (1 + 1 : ℕ), ℝ) := ContinuousMap.const _ 0

/-- The section `x ↦ (x, 1 - x²)` of `[-1, 1] × ℝ` over the `1`-skeleton, zero at the vertices. -/
def bumpSection : C(skeletonLT (Icc (-1 : ℝ) 1) (1 + 1 : ℕ), ℝ) :=
  ⟨fun x ↦ 1 - (x : ℝ) ^ 2, by fun_prop⟩

/-- `0` and `1 - x²` agree on the vertices `±1`. -/
theorem zeroSection_eq_bumpSection (x : ℝ) (hx : x ∈ skeletonLT (Icc (-1 : ℝ) 1) (1 : ℕ)) :
    zeroSection ⟨x, skeletonLT_mono (by exact_mod_cast (1 : ℕ).le_succ) hx⟩ =
      bumpSection ⟨x, skeletonLT_mono (by exact_mod_cast (1 : ℕ).le_succ) hx⟩ := by
  rcases skeletonLT_one_subset hx with rfl | rfl <;> norm_num [zeroSection, bumpSection]

/-- The edge of the interval, as a `1`-cell. -/
def intervalEdge' : cell (Icc (-1 : ℝ) 1) 1 := (show intervalCell 1 from ())

/-- Hatcher's lift for the difference of the sections `x ↦ (x, 0)` and `x ↦ (x, 1 - x²)` of the
product line bundle `[-1, 1] × ℝ → [-1, 1]` (agreeing on the vertices), on the edge: the base point
runs along `(1 - t)x`, the fibre coordinate interpolates `0` (on `D¹ × 0 ∪ ∂D¹ × I`) and `1 - x²`
(on `D¹ × 1`). Hatcher, *Vector Bundles and K-Theory*, §3.3, p. 101 (proof of Prop. 3.19). -/
def bumpDiffLift :
    SectionDifferenceLift (Icc (-1 : ℝ) 1) (Prod.fst : ℝ × ℝ → ℝ)
      (graphSection (Icc (-1 : ℝ) 1) zeroSection) (graphSection (Icc (-1 : ℝ) 1) bumpSection)
      intervalEdge' :=
  graphDifferenceLift _ zeroSection bumpSection zeroSection_eq_bumpSection intervalEdge'

end IntervalModels

section DiskModel

open Metric

/-- The cells of `(D², S¹)`: one `2`-cell. -/
def diskCell : ℕ → Type
  | 0 => PEmpty
  | 1 => PEmpty
  | 2 => Unit
  | _ + 3 => PEmpty

/-- The characteristic maps of `(D², S¹)`: the identity of `ball 0 1` for the `2`-cell. -/
def diskMap : (n : ℕ) → diskCell n → PartialEquiv (Fin n → ℝ) (Fin 2 → ℝ)
  | 0, i => PEmpty.elim i
  | 1, i => PEmpty.elim i
  | 2, _ => PartialEquiv.ofSet (ball 0 1)
  | _ + 3, i => PEmpty.elim i

instance : Subsingleton (Σ n, diskCell n) :=
  ⟨by rintro ⟨_ | _ | _ | n, i⟩ ⟨_ | _ | _ | m, j⟩ <;>
    first | exact PEmpty.elim i | exact PEmpty.elim j | (obtain ⟨⟩ := i; obtain ⟨⟩ := j; rfl)⟩

/-- The relative CW complex `(D², S¹)`: the sup-norm closed unit ball of `Fin 2 → ℝ` relative to
its sphere, with one `2`-cell whose characteristic map is the identity. -/
@[instance_reducible]
noncomputable def diskRelCWComplex :
    RelCWComplex (closedBall (0 : Fin 2 → ℝ) 1) (sphere 0 1) :=
  RelCWComplex.mkFinite (closedBall (0 : Fin 2 → ℝ) 1) (sphere 0 1) diskCell diskMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨3, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite PEmpty.{1})
      | 1 => (inferInstance : Finite PEmpty.{1})
      | 2 => (inferInstance : Finite Unit)
      | _ + 3 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, i | 1, i => PEmpty.elim i
      | 2, _ => rfl
      | _ + 3, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, i | 1, i => PEmpty.elim i
      | 2, _ => continuousOn_id
      | _ + 3, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, i | 1, i => PEmpty.elim i
      | 2, _ => continuousOn_id
      | _ + 3, i => PEmpty.elim i)
    (pairwiseDisjoint' := subsingleton_univ.pairwise _)
    (disjointBase' := fun n i ↦ match n, i with
      | 0, i | 1, i => PEmpty.elim i
      | 2, _ => by
        change Disjoint (PartialEquiv.ofSet (ball (0 : Fin 2 → ℝ) 1) '' ball 0 1) (sphere 0 1)
        rw [PartialEquiv.ofSet_coe, image_id]
        exact sphere_disjoint_ball.symm
      | _ + 3, i => PEmpty.elim i)
    (mapsTo := fun n i ↦ match n, i with
      | 0, i | 1, i => PEmpty.elim i
      | 2, _ => fun _ hx ↦ Or.inl hx
      | _ + 3, i => PEmpty.elim i)
    (isClosedBase := isClosed_sphere)
    (union' := by
      ext y
      simp only [mem_union, mem_iUnion, mem_image]
      constructor
      · rintro (hy | ⟨_ | _ | _ | n, i, x, hx, rfl⟩)
        · exact sphere_subset_closedBall hy
        · exact PEmpty.elim i
        · exact PEmpty.elim i
        · exact hx
        · exact PEmpty.elim i
      · exact fun hy ↦ .inr ⟨2, (), y, hy, rfl⟩)

attribute [local instance] diskRelCWComplex

/-- The `1`-skeleton of `(D², S¹)` is the boundary circle `S¹`. -/
theorem skeletonLT_two_subset :
    (skeletonLT (closedBall (0 : Fin 2 → ℝ) 1) (1 + 1 : ℕ) : Set (Fin 2 → ℝ)) ⊆ sphere 0 1 := by
  intro x hx
  simp only [coe_skeletonLT, mem_union, mem_iUnion] at hx
  rcases hx with hx | ⟨_ | _ | m, hm, i, -⟩
  · exact hx
  · exact PEmpty.elim i
  · exact PEmpty.elim i
  · exact absurd hm (by norm_cast)

/-- The fibre `ℝ² ∖ {0}` of the model is path-connected (Hatcher's standing assumption). -/
theorem pathConnectedSpace_punctured_plane : PathConnectedSpace ({0}ᶜ : Set (Fin 2 → ℝ)) :=
  isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0)

/-- The inclusion `S¹ ↪ ℝ² ∖ {0}` on the `1`-skeleton `S¹` of `(D², S¹)`. -/
def circleInclusion :
    C(skeletonLT (closedBall (0 : Fin 2 → ℝ) 1) (1 + 1 : ℕ), ({0}ᶜ : Set (Fin 2 → ℝ))) :=
  ⟨fun x ↦ ⟨x, fun h ↦ by
    have := mem_sphere_zero_iff_norm.1 (skeletonLT_two_subset x.2)
    rw [show (x : Fin 2 → ℝ) = 0 from h, norm_zero] at this
    exact zero_ne_one this⟩, (continuous_subtype_val.subtype_mk _)⟩

/-- The `2`-cell of `(D², S¹)`. -/
def diskTwoCell : cell (closedBall (0 : Fin 2 → ℝ) 1) (1 + 1) := (show diskCell 2 from ())

/-- Hatcher's lift of the radial nullhomotopy for the graph of `S¹ ↪ ℝ² ∖ {0}`, a section of the
product bundle `D² × (ℝ² ∖ {0}) → D²` over `S¹`, on the `2`-cell: the base point runs along
`(1 - t)x`, the fibre coordinate stays at `x`. Hatcher, *Vector Bundles and K-Theory*, §3.3,
p. 99-100 (`n = 1`, fibre path-connected); the section does not extend over the cell. -/
def diskObsLift :
    SectionObstructionLift (closedBall (0 : Fin 2 → ℝ) 1)
      (Prod.fst : (Fin 2 → ℝ) × ({0}ᶜ : Set (Fin 2 → ℝ)) → Fin 2 → ℝ)
      (graphSection (closedBall (0 : Fin 2 → ℝ) 1) circleInclusion) diskTwoCell :=
  graphObstructionLift _ circleInclusion diskTwoCell

end DiskModel

end ObstructionTheory.SectionSanity

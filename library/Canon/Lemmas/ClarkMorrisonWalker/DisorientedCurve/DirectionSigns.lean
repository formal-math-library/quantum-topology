/-
Coordinates and positive vectors of disoriented one-manifolds.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.PositiveCoordinates

/-!
# Directions near a point

Let `φ` be a coordinate of a disoriented one-manifold near a point.  If the point is no mark, the
positive vectors near it are those on which `dφ` has one sign.  If it is a mark at which `φ`
vanishes, the vectors on which `φ dφ` has one sign are positive: the mark is a source or a sink.
-/

open Set Filter Function Topology Module Manifold
open scoped ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve

/-- In a line the sign of a linear function tells whether a vector has a given orientation. -/
theorem exists_basis_orientation_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (hn : n = 1)
    (b : Basis (Fin n) ℝ V) {v : V} (hb : ∀ i, b i = v) (o : Orientation ℝ V (Fin n))
    (l : V →ₗ[ℝ] ℝ) (hl : l v ≠ 0) (w : V) :
    (∃ b' : Basis (Fin n) ℝ V, b'.orientation = o ∧ ∀ i, b' i = w) ↔
      (b.orientation = o ↔ 0 < l v * l w) ∧ l w ≠ 0 := by
  subst hn
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, c • v = w := by
    refine ⟨b.repr w 0, ?_⟩
    conv_rhs => rw [← b.sum_repr w, Fin.sum_univ_one, hb]
  have hlc : l (c • v) = c * l v := by rw [map_smul, smul_eq_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, map_zero, ne_eq, not_true_eq_false, and_false, iff_false]
    rintro ⟨b', -, h⟩
    exact b'.ne_zero 0 (h 0)
  let b₁ := b.unitsSMul fun _ => Units.mk0 c hc
  have hb₁ : ∀ i, b₁ i = c • v := fun i => by
    rw [Basis.unitsSMul_apply, hb]
    rfl
  have h1 : (∃ b' : Basis (Fin 1) ℝ V, b'.orientation = o ∧ ∀ i, b' i = c • v) ↔
      b₁.orientation = o := by
    refine ⟨fun ⟨b', h, h'⟩ => ?_, fun h => ⟨b₁, h, hb₁⟩⟩
    rwa [← Basis.eq_of_apply_eq fun i => (h' i).trans (hb₁ i).symm]
  have h2 : b.orientation = b₁.orientation ↔ 0 < c := by
    rw [Basis.orientation_eq_iff_det_pos, Basis.det_unitsSMul_self]
    simp
  have h3 : 0 < l v * (c * l v) ↔ 0 < c := by
    rw [show l v * (c * l v) = c * (l v * l v) by ring]
    exact mul_pos_iff_of_pos_right (mul_self_pos.2 hl)
  rw [h1, hlc, h3, and_iff_left (mul_ne_zero hc hl), ← h2]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases b.orientation_eq_or_eq_neg b₁.orientation with h | h <;> simp [h]
  exact eq_comm

variable (X : DisorientedCurve)

/-- The orientation near a point, given by comparison with a continuous frame, is given by the
derivative of a coordinate. -/
theorem eventually_isPositive_iff {x₀ : X.carrier} {φ : X.carrier → ℝ}
    (hφ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x) (h0 : mvfderiv (𝓡 1) φ x₀ ≠ 0)
    {U : Set X.carrier} (hU : U ∈ 𝓝 x₀)
    {v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) → X.carrier → TangentBundle (𝓡 1) X.carrier}
    (hv : ∀ i, ContinuousOn (v i) U) {P : X.carrier → Prop}
    (hb : ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (TangentSpace (𝓡 1) x), (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧
        ∀ hx : x ∉ X.mark, (b.orientation = X.disorientation.orient x hx ↔ P x)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ x in 𝓝 x₀, x ∉ X.mark → ∀ w, X.IsPositive x w ↔
      (P x ↔ 0 < σ * mvfderiv (𝓡 1) φ x w) ∧ mvfderiv (𝓡 1) φ x w ≠ 0 := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have : Subsingleton (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := by
    rw [hn]
    infer_instance
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by rw [hn]; exact one_pos⟩
  let g : TangentBundle (𝓡 1) X.carrier → ℝ := fun p => mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ p.1 p.2
  have hg : ∀ {x : X.carrier} {p : TangentBundle (𝓡 1) X.carrier} {w : TangentSpace (𝓡 1) x},
      p.proj = x ∧ w = p.2 → mvfderiv (𝓡 1) φ x w = g p := by
    rintro _ p _ ⟨rfl, rfl⟩
    rfl
  have hgc : ContinuousAt (fun x => g (v i₀ x)) x₀ := by
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hφ
    have h1 := continuousOn_mfderiv_snd (I := 𝓡 1) hWo
      (fun x hx => ((hW x hx).of_le (by simp)).contMDiffWithinAt)
    refine ContinuousOn.continuousAt (s := U ∩ W) ?_ (inter_mem hU (hWo.mem_nhds hxW))
    refine h1.comp ((hv i₀).mono inter_subset_left) fun x hx => ?_
    obtain ⟨b, hb, -⟩ := hb x hx.1
    rw [mem_preimage, (hb i₀).1]
    exact hx.2
  have hg0 : g (v i₀ x₀) ≠ 0 := by
    obtain ⟨b, hb, -⟩ := hb x₀ (mem_of_mem_nhds hU)
    rw [← hg (hb i₀)]
    refine fun h => h0 (ContinuousLinearMap.coe_injective (b.ext fun i => ?_))
    rw [Subsingleton.elim i i₀]
    exact h
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * g (v i₀ x₀) := by
    rcases hg0.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hU, (hgc.const_mul σ).tendsto.eventually_const_lt hσ0] with x hxU hx hxm w
  obtain ⟨b, hb, hbo⟩ := hb x hxU
  rw [← hg (hb i₀)] at hx
  have hl : mvfderiv (𝓡 1) φ x (b i₀) ≠ 0 := right_ne_zero_of_mul hx.ne'
  have h1 := exists_basis_orientation_iff hn b (fun i => congrArg b (Subsingleton.elim i i₀))
    (X.disorientation.orient x hxm) (mvfderiv (𝓡 1) φ x).toLinearMap hl w
  have h2 : X.IsPositive x w ↔ ∃ b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (TangentSpace (𝓡 1) x), b'.orientation = X.disorientation.orient x hxm ∧ ∀ i, b' i = w :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxm, h⟩⟩
  rw [h2, h1, hbo hxm]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 : mvfderiv (𝓡 1) φ x (b i₀) * mvfderiv (𝓡 1) φ x w =
      σ * mvfderiv (𝓡 1) φ x (b i₀) * (σ * mvfderiv (𝓡 1) φ x w) := by
    linear_combination (-(mvfderiv (𝓡 1) φ x (b i₀) * mvfderiv (𝓡 1) φ x w)) * hσσ
  exact and_congr_left fun _ => iff_congr Iff.rfl
    ((iff_of_eq (congrArg (0 < ·) h3)).trans (mul_pos_iff_of_pos_left hx))

/-- A comparison of signs is the sign of a product. -/
theorem iff_pos_and_ne_zero_iff {P : Prop} {a b : ℝ} (ha : a ≠ 0) (hP : P ↔ 0 < a) :
    (P ↔ 0 < b) ∧ b ≠ 0 ↔ 0 < a * b := by
  rw [hP, mul_pos_iff]
  rcases ha.lt_or_gt with h | h
  · simp only [h, h.not_gt, false_iff, not_lt, true_and, false_and, false_or]
    exact lt_iff_le_and_ne.symm
  · simp only [h, h.not_gt, true_iff, true_and, false_and, or_false, and_iff_left_iff_imp]
    exact ne_of_gt

/-- A function whose derivative does not vanish at a point is a coordinate there. -/
theorem isLocalDiffeomorphAt_of_mvfderiv_ne_zero {x₀ : X.carrier} {φ : X.carrier → ℝ}
    (hφ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x) (h0 : mvfderiv (𝓡 1) φ x₀ ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x₀ := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint hφ
    ?_
  have hs : Surjective (mvfderiv (𝓡 1) φ x₀).toLinearMap := LinearMap.surjective fun h =>
    h0 (ContinuousLinearMap.coe_injective h)
  have hn : finrank ℝ (TangentSpace (𝓡 1) x₀) = finrank ℝ ℝ :=
    finrank_euclideanSpace_fin.trans (finrank_self ℝ).symm
  have : FiniteDimensional ℝ (TangentSpace (𝓡 1) x₀) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).2 hs, hs⟩

/-- Near a point which is no mark the positive vectors are those on which the derivative of a
coordinate has one sign. -/
theorem exists_coordinate_of_notMem {x₀ : X.carrier} (hx : x₀ ∉ X.mark) : ∃ φ : X.carrier → ℝ,
    IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x₀ ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ x in 𝓝 x₀, x ∉ X.mark ∧ ∀ w, X.IsPositive x w ↔ 0 < σ * mvfderiv (𝓡 1) φ x w := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let φ : X.carrier → ℝ := fun x => p (extChartAt (𝓡 1) x₀ x)
  have hφ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x := by
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin 1)) x₀] with x hx
    exact p.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)
  have h0 : mvfderiv (𝓡 1) φ x₀ ≠ 0 := fun h => by
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 1) (mem_extChartAt_source x₀)
    have h1 := (p.hasMFDerivAt.comp x₀ ((contMDiffAt_extChartAt (I := 𝓡 1) (n := ∞)
      (x := x₀)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
      L (e.symm (EuclideanSpace.single 0 1))) (h1.symm.trans h)
    rw [← he] at h2
    have h3 : p (EuclideanSpace.single 0 1) = 0 :=
      (congrArg p (e.apply_symm_apply _)).symm.trans h2
    simp [p] at h3
  have hφ' := X.isLocalDiffeomorphAt_of_mvfderiv_ne_zero hφ h0
  obtain ⟨U, hU, hUm, v, hv, s, hs⟩ := X.disorientation.exists_frame x₀ hx
  obtain ⟨σ, hσ, h1⟩ := X.eventually_isPositive_iff hφ h0 hU hv (P := fun _ => s)
    fun x hx => by
      obtain ⟨b, hb, hbo⟩ := hs x hx
      exact ⟨b, hb, fun _ => hbo⟩
  refine ⟨φ, hφ', (if s then 1 else -1) * σ, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> cases s <;> simp
  · filter_upwards [hU, h1] with x hxU hx
    refine ⟨hUm x hxU, fun w => (hx (hUm x hxU) w).trans ?_⟩
    rw [mul_assoc, ← iff_pos_and_ne_zero_iff (a := if s then 1 else -1) (P := s)
      (by cases s <;> simp) (by cases s <;> simp)]
    rcases hσ with rfl | rfl <;> simp

/-- Near a mark there is a coordinate `φ` that grows in the direction of the fringe.  The vectors on
which `φ dφ` has one sign are positive: the mark is a source or a sink. -/
theorem exists_coordinate_of_mem {m : X.carrier} (hm : m ∈ X.mark) : ∃ φ : X.carrier → ℝ,
    IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ m ∧ φ m = 0 ∧
      X.disorientation.fringe m hm = {w | 0 < mvfderiv (𝓡 1) φ m w} ∧
      ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ᶠ x in 𝓝[≠] m, x ∉ X.mark ∧ φ x ≠ 0 ∧
        ∀ w, X.IsPositive x w ↔ 0 < κ * φ x * mvfderiv (𝓡 1) φ x w := by
  obtain ⟨U, hU, φ, hφ, hφm, h0, hfr, ⟨v, hv, s, hs⟩, -⟩ :=
    X.disorientation.exists_defining_function m hm
  have hmU := mem_of_mem_nhds hU
  have h0' : mvfderiv (𝓡 1) φ m ≠ 0 := h0 m hmU hm
  have hφ' : ∀ᶠ x in 𝓝 m, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x :=
    (eventually_mem_nhds_iff.2 hU).mono fun x hx => hφ.contMDiffAt hx
  have hd := X.isLocalDiffeomorphAt_of_mvfderiv_ne_zero hφ' h0'
  obtain ⟨σ, hσ, h1⟩ := X.eventually_isPositive_iff hφ' h0' hU hv (P := fun x => (0 < φ x ↔ s))
    fun x hx => by
      obtain ⟨b, hb, hbo⟩ := hs x hx
      exact ⟨b, fun i => hb i, hbo⟩
  refine ⟨φ, hd, (hφm m hmU).2 hm, hfr m hmU hm, (if s then 1 else -1) * σ, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> cases s <;> simp
  obtain ⟨Φ, hmΦ, hΦ⟩ := hd
  filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds h1,
    nhdsWithin_le_nhds (Φ.open_source.mem_nhds hmΦ), self_mem_nhdsWithin] with x hxU hx hxΦ hxm
  have hx0 : φ x ≠ 0 := fun h => hxm (Φ.injOn hxΦ hmΦ
    ((hΦ hxΦ).symm.trans (h.trans (((hφm m hmU).2 hm).symm.trans (hΦ hmΦ)))))
  have hxs : x ∉ X.mark := fun h => hx0 ((hφm x hxU).2 h)
  refine ⟨hxs, hx0, fun w => (hx hxs w).trans ?_⟩
  rw [mul_assoc, mul_mul_mul_comm, ← iff_pos_and_ne_zero_iff (a := (if s then 1 else -1) * φ x)
    (P := (0 < φ x ↔ s)) (by cases s <;> simpa using hx0)
    (by rcases hx0.lt_or_gt with h | h <;> cases s <;> simp [h, h.not_gt])]
  rcases hσ with rfl | rfl <;> simp

end ClarkMorrisonWalker.DisorientedCurve

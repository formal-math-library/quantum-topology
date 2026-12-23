/-
Isotopies of a world sheet which end, near the bulk insertions, at a given diffeomorphism.
-/
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.GermIsotopy
import Canon.Lemmas.DefectTQFT.FRS.Transport.Differential

/-!
# Diffeomorphisms near the bulk insertions

A diffeomorphism of a world sheet which fixes the bulk insertions with their directions and
preserves the orientation is, near the insertions, the end of an isotopy of the world sheet which
keeps all of these and fixes, near the insertions, what the diffeomorphism fixes.

## Main results

* `DefectTQFT.FRS.WorldSheet.exists_isotopy_eq_near_bulk`: the isotopy.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A linear map of the plane which preserves the orientation and the direction of one vector joins
the identity by a straight segment of isomorphisms. -/
theorem bijective_segment_of_direction {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) (hLv : L v = c • v)
    (hL : ∀ u, 0 < area v u → 0 < area (L v) (L u)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Bijective ((1 - s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + s • L) := by
  set M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 - s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + s • L
  have hM : ∀ u, M u = (1 - s) • u + s • L u := fun _ => rfl
  have hneg : ∀ u w : EuclideanSpace ℝ (Fin 2), area u (-w) = -area u w := fun u w => by
    simp only [area, PiLp.neg_apply]
    ring
  have hconv : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - s) * a + s * b := fun a b ha hb => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) ha.le) (mul_pos h hb)
  have key : ∀ u, 0 < area v u → 0 < area v (M u) := fun u hu => by
    have h1 := hL u hu
    have e1 : area (L v) (L u) = c * area v (L u) := by
      rw [hLv]
      simp only [area, PiLp.smul_apply, smul_eq_mul]
      ring
    have e2 : area v (M u) = (1 - s) * area v u + s * area v (L u) := by
      rw [hM]
      simp only [area, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e1] at h1
    rw [e2]
    exact hconv _ _ hu (pos_of_mul_pos_right h1 hc.le)
  have hinj : Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun u hu => ?_
    have hz : area v (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [area]
    have h0 : area v u = 0 := by
      rcases lt_trichotomy (area v u) 0 with h | h | h
      · have h1 := key (-u) (by rw [hneg]; exact neg_pos.2 h)
        rw [map_neg, hu, neg_zero, hz] at h1
        exact absurd h1 (lt_irrefl _)
      · exact h
      · have h1 := key u h
        rw [hu, hz] at h1
        exact absurd h1 (lt_irrefl _)
    -- the vector is a multiple of the first one
    have hn : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra h
      refine hv (PiLp.ext fun i => ?_)
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      fin_cases i
      exacts [h0, h1]
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, u = a • v := by
      refine ⟨(v 0 * u 0 + v 1 * u 1) / (v 0 ^ 2 + v 1 ^ 2), PiLp.ext fun i => ?_⟩
      simp only [area] at h0
      rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn.ne']
      fin_cases i
      · show u 0 * _ = _ * v 0
        linear_combination -v 1 * h0
      · show u 1 * _ = _ * v 1
        linear_combination v 0 * h0
    rw [hM, map_smul, hLv, smul_comm s a, smul_comm (1 - s) a, ← smul_add, smul_smul, ← add_smul,
      smul_eq_zero, smul_eq_zero] at hu
    rcases hu with h | h | h
    · rw [h, zero_smul]
    · exact absurd h (by simpa using (hconv 1 c one_pos hc).ne')
    · exact absurd h hv
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hinj⟩

/-- The differential of an orientation preserving diffeomorphism at a fixed point keeps the sign of
areas. -/
theorem area_mfderiv_pos {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (𝓡∂ 2) ∞ Y] {o : Manifold.Orientation (𝓡∂ 2) Y} {φ : Y ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y}
    (ho : o.Preserves o φ) {p : Y} (hp : φ p = p)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) φ p L) {u w : EuclideanSpace ℝ (Fin 2)} (h : 0 < area u w) :
    0 < area (L u) (L w) := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair o p
  have key : ∀ u w : EuclideanSpace ℝ (Fin 2), 0 < σ * area u w → 0 < σ * area (L u) (L w) := by
    intro u w h
    have h1 := (isPositivePair_map_iff ho).2 ((hσ u w).2 h)
    have hz : ∀ (z : Y) (x y : EuclideanSpace ℝ (Fin 2)), z = p → IsPositivePair o z x y →
        0 < σ * area x y := by
      rintro z x y rfl hz
      exact (hσ x y).1 hz
    have h2 := hz _ _ _ hp h1
    rw [hL.mfderiv] at h2
    exact h2
  rcases lt_or_gt_of_ne hσ0 with hs | hs
  · have h1 := key w u (by rw [area_swap]; nlinarith)
    rw [area_swap] at h1
    nlinarith
  · exact pos_of_mul_pos_right (key u w (mul_pos hs h)) hs.le

namespace WorldSheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {Y : WorldSheet k A}

/-- **An isotopy which ends, near the bulk insertions, at a given diffeomorphism.** -/
theorem exists_isotopy_eq_near_bulk {φ : Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier}
    (ho : Y.orientation.Preserves Y.orientation φ) (hpt : ∀ b, φ (Y.bulkPt b) = Y.bulkPt b)
    (hvec : ∀ b, ∃ c > (0 : ℝ),
      tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (Y.bulkPt b) (Y.bulkVec b)) =
        c • tangentCoord (Y.bulkVec b)) :
    ∃ ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × Y.carrier => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞ ∧ (∀ t b, ψ t (Y.bulkPt b) = Y.bulkPt b) ∧
      (∀ t b, ∃ c > (0 : ℝ),
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt b) (Y.bulkVec b)) =
          c • tangentCoord (Y.bulkVec b)) ∧
      (∀ x ∈ (𝓡∂ 2).boundary Y.carrier, ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) ∧
      (∀ b, ∀ᶠ y in 𝓝 (Y.bulkPt b), ψ 1 y = φ y) ∧
      ∀ b, ∀ᶠ y in 𝓝 (Y.bulkPt b), φ y = y → ∀ t, ψ t y = y := by
  classical
  -- disjoint neighbourhoods of the insertions off the boundary
  obtain ⟨U, hU, hUd⟩ := (finite_range Y.bulkPt).t2_separation
  have hbd : IsClosed ((𝓡∂ 2).boundary Y.carrier) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := Y.carrier) (n := ∞) (by simp)
  let V : Y.Bulk → Set Y.carrier := fun b => U (Y.bulkPt b) \ (𝓡∂ 2).boundary Y.carrier
  have hV : ∀ b, IsOpen (V b) := fun b => (hU _).2.sdiff hbd
  have hpV : ∀ b, Y.bulkPt b ∈ V b := fun b => ⟨(hU _).1, fun h =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨Y.bulkPt_interior b, h⟩⟩
  have hVd : ∀ {b b'}, b ≠ b' → ∀ y ∈ V b, y ∉ V b' := fun {b b'} hb y hy hy' =>
    disjoint_left.1 (hUd (mem_range_self b) (mem_range_self b') (Y.bulkPt_injective.ne hb))
      hy.1 hy'.1
  -- the isotopies near the single insertions
  let L : ∀ b, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun b =>
    mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (Y.bulkPt b)
  have hL : ∀ b, HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) φ (Y.bulkPt b) (L b) := fun b =>
    (φ.mdifferentiable (by simp) _).hasMFDerivAt
  choose c hc hcv using hvec
  choose χ hχ hχ0 hχV hχ1 hχf hχd using fun b => Manifold.exists_isotopy_eq_near φ
    (Y.bulkPt_interior b) (hpt b) (hL b)
    (fun s hs => bijective_segment_of_direction (v := Y.bulkVec b) (Y.bulkVec_ne_zero b) (hc b)
      (hcv b) (fun u hu => area_mfderiv_pos ho (hpt b) (hL b) hu) hs) (hV b) (hpV b)
  have hχm : ∀ b t, ∀ y ∈ V b, χ b t y ∈ V b := fun b t y hy => by
    by_contra h
    have h1 : χ b t y = y := (χ b t).injective ((hχV b _ h).self_of_nhds t)
    exact h (by rwa [h1])
  -- together
  obtain ⟨ψ, hψ, h0, hoff, hon⟩ : ∃ ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × Y.carrier => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞ ∧
      (∀ x ∈ (𝓡∂ 2).boundary Y.carrier, ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) ∧
      ∀ b, ∀ y ∈ V b, ∀ t, ψ t y = χ b t y := by
    suffices h : ∀ s : Finset Y.Bulk, ∃ ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × Y.carrier => ψ z.1 z.2) ∧
        ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞ ∧
        (∀ x, (∀ b ∈ s, x ∉ V b) → ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) ∧
        ∀ b ∈ s, ∀ y ∈ V b, ∀ t, ψ t y = χ b t y by
      obtain ⟨ψ, hψ, h0, hoff, hon⟩ := h Finset.univ
      exact ⟨ψ, hψ, h0, fun x hx => hoff x fun b _ h => h.2 hx, fun b => hon b (Finset.mem_univ b)⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞, contMDiff_snd, rfl,
        fun _ _ => Eventually.of_forall fun _ _ => rfl,
        fun b hb => absurd hb (Finset.notMem_empty b)⟩
    | insert a s ha ih =>
      obtain ⟨ψ, hψ, h0, hoff, hon⟩ := ih
      refine ⟨fun t => (ψ t).trans (χ a t), (hχ a).comp (contMDiff_fst.prodMk hψ), ?_,
        fun x hx => ?_, fun b hb y hy t => ?_⟩
      · show (ψ 0).trans (χ a 0) = _
        rw [h0, hχ0]
        rfl
      · filter_upwards [hoff x fun b hb => hx b (Finset.mem_insert_of_mem hb),
          hχV a x (hx a (Finset.mem_insert_self a s))] with y h1 h2 t
        exact (congrArg (χ a t) (h1 t)).trans (h2 t)
      · show χ a t (ψ t y) = χ b t y
        rcases Finset.mem_insert.1 hb with rfl | hb'
        · rw [(hoff y fun b' hb' => hVd (by rintro rfl; exact ha hb') y hy).self_of_nhds t]
        · rw [hon b hb' y hy]
          exact (hχV a _ (hVd (by rintro rfl; exact ha hb') _ (hχm b t y hy))).self_of_nhds t
  refine ⟨ψ, hψ, h0, fun t b => ?_, fun t b => ?_, hoff, fun b => ?_, fun b => ?_⟩
  · rw [hon b _ (hpV b)]
    exact (hχf b).self_of_nhds (hpt b) t
  · obtain ⟨r, hr, hd⟩ := hχd b t
    have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt b) _ := hd.congr_of_eventuallyEq
      (eventually_of_mem ((hV b).mem_nhds (hpV b)) fun y hy => hon b y hy t)
    refine ⟨(1 - r) + r * c b, ?_, ?_⟩
    · rcases hr.1.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hr.2) (mul_pos h (hc b))
    · rw [h1.mfderiv, add_smul, mul_smul]
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) =>
        (1 - r) • tangentCoord (Y.bulkVec b) + r • u) (hcv b)
  · filter_upwards [(hV b).mem_nhds (hpV b), hχ1 b] with y hy h1
    rw [hon b y hy, h1]
  · filter_upwards [(hV b).mem_nhds (hpV b), hχf b] with y hy h1 hφ t
    rw [hon b y hy, h1 hφ]

end WorldSheet

end DefectTQFT.FRS

end

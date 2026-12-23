/-
Ball pairs: pinched products.
-/
import Canon.Lemmas.Topology.BallGluing
import Canon.Lemmas.Topology.CylinderBall
import Canon.Lemmas.Topology.BallCuts
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UnitInterval

/-!
# Pinched products as ball pairs

The product of a closed ball with the segment, with the segments over a closed set of the rim
collapsed, is a ball of one dimension more whose sphere is the image of the boundary of the
product.  The model is the convex body between the floor and the roof
`w ↦ min_k (1 - ⟪w, k⟫)`, the minimum over the centre and the collapsed points.

## Main results

* `BordismPresentation.Model.Fill.isBallPair_pinched`: pinched products are ball pairs.
-/

open Set Metric Function Module BallCut
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace BordismPresentation.Model.Fill

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The roof over the ball which touches the floor exactly at the points of `K`. -/
private def roof (K : Set F) (w : F) : ℝ := sInf ((fun k => 1 - ⟪w, k⟫) '' insert 0 K)

section Roof

variable {K : Set F}

omit [FiniteDimensional ℝ F] in
private theorem roof_le (hKc : IsCompact K) {w k : F} (hk : k ∈ insert (0 : F) K) :
    roof K w ≤ 1 - ⟪w, k⟫ :=
  csInf_le (((hKc.insert 0).image (by fun_prop)).bddBelow) (mem_image_of_mem _ hk)

omit [FiniteDimensional ℝ F] in
private theorem exists_roof_eq (hKc : IsCompact K) (w : F) :
    ∃ k ∈ insert (0 : F) K, roof K w = 1 - ⟪w, k⟫ := by
  obtain ⟨k, hk, h⟩ := ((hKc.insert 0).image (by fun_prop : Continuous fun k : F => 1 - ⟪w, k⟫)
    ).sInf_mem ((insert_nonempty _ _).image _)
  exact ⟨k, hk, h.symm⟩

omit [FiniteDimensional ℝ F] in
private theorem continuous_roof (hKc : IsCompact K) : Continuous (roof K) :=
  (hKc.insert 0).continuous_sInf
    (f := fun w k : F => 1 - ⟪w, k⟫) (continuous_const.sub continuous_inner)

omit [FiniteDimensional ℝ F] in
private theorem roof_nonneg (hKc : IsCompact K) (hK : K ⊆ sphere 0 1) {w : F} (hw : ‖w‖ ≤ 1) :
    0 ≤ roof K w := by
  obtain ⟨k, hk, h⟩ := exists_roof_eq hKc w
  have hk1 : ‖k‖ ≤ 1 := by
    rcases hk with rfl | hk
    · simp
    · exact (mem_sphere_zero_iff_norm.1 (hK hk)).le
  rw [h]
  nlinarith [real_inner_le_norm w k, norm_nonneg w, norm_nonneg k]

omit [FiniteDimensional ℝ F] in
private theorem roof_eq_zero_iff (hKc : IsCompact K) (hK : K ⊆ sphere 0 1) {w : F} (hw : ‖w‖ ≤ 1) :
    roof K w = 0 ↔ w ∈ K := by
  constructor
  · intro h0
    obtain ⟨k, hk, h⟩ := exists_roof_eq hKc w
    rcases hk with rfl | hk
    · simp [h0] at h
    · have hk1 : ‖k‖ = 1 := mem_sphere_zero_iff_norm.1 (hK hk)
      have hwk : ‖w - k‖ = 0 := by
        nlinarith [norm_sub_sq_real w k, norm_nonneg w, norm_nonneg (w - k)]
      rwa [sub_eq_zero.1 (norm_eq_zero.1 hwk)]
  · intro hwK
    refine le_antisymm ?_ (roof_nonneg hKc hK hw)
    have h := roof_le hKc (w := w) (mem_insert_of_mem _ hwK)
    rwa [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (hK hwK), one_pow, sub_self] at h

end Roof

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **A pinched product is a ball pair.**  A continuous image of the product of a closed ball with
the segment, whose only identifications collapse the segments over the points of a closed set `K`
of the rim, is a ball with the image of the boundary of the product as its sphere. -/
theorem isBallPair_pinched (hdim : finrank ℝ E = finrank ℝ F + 1) {K : Set F} (hKc : IsClosed K)
    (hK : K ⊆ sphere 0 1) (Q : C(closedBall (0 : F) 1 × I, X))
    (hQ : ∀ a b, Q a = Q b ↔ a = b ∨ (a.1 = b.1 ∧ (a.1 : F) ∈ K)) :
    IsBallPair E (range Q) (Q '' {p | p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : F)‖ = 1}) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (closedBall (0 : F) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hKo : IsCompact K := (isCompact_sphere _ _).of_isClosed_subset hKc hK
  have hr := continuous_roof hKo
  -- the body under the roof
  let R : Set (F × ℝ) := {x | ‖x.1‖ ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ roof K x.1}
  have hRconv : Convex ℝ R := by
    rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
    refine ⟨mem_closedBall_zero_iff.1 (convex_closedBall (0 : F) 1
      (mem_closedBall_zero_iff.2 hx1) (mem_closedBall_zero_iff.2 hy1) ha hb hab), ?_, ?_⟩
    · show 0 ≤ a * x.2 + b * y.2
      positivity
    · obtain ⟨k, hk, h⟩ := exists_roof_eq hKo (a • x.1 + b • y.1)
      show a * x.2 + b * y.2 ≤ roof K (a • x.1 + b • y.1)
      rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left (hx3.trans (roof_le hKo hk)) ha,
        mul_le_mul_of_nonneg_left (hy3.trans (roof_le hKo hk)) hb]
  have hRc : IsCompact R := by
    refine ((isCompact_closedBall (0 : F) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ).of_isClosed_subset ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const
        ).inter ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (hr.comp continuous_fst)))) ?_
    rintro x ⟨h1, h2, h3⟩
    refine ⟨mem_closedBall_zero_iff.2 h1, h2, h3.trans ?_⟩
    simpa using roof_le hKo (w := x.1) (mem_insert 0 K)
  -- its interior
  have hopen : IsOpen {x : F × ℝ | ‖x.1‖ < 1 ∧ 0 < x.2 ∧ x.2 < roof K x.1} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (hr.comp continuous_fst)))
  have hint : ∀ x, x ∈ interior R ↔ ‖x.1‖ < 1 ∧ 0 < x.2 ∧ x.2 < roof K x.1 := by
    refine fun x => ⟨fun hx => ?_, fun hx => interior_maximal
      (fun y hy => (⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩ : y ∈ R)) hopen hx⟩
    have h1 : x ∈ interior (closedBall (0 : F) 1 ×ˢ Ici (0 : ℝ)) :=
      interior_mono (fun y (hy : y ∈ R) =>
        Set.mk_mem_prod (mem_closedBall_zero_iff.2 hy.1) hy.2.1) hx
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Ici] at h1
    refine ⟨mem_ball_zero_iff.1 h1.1, h1.2, ?_⟩
    have h2 : x.2 ∈ interior (Iic (roof K x.1)) :=
      interior_maximal (fun t ht => (interior_subset ht : (x.1, t) ∈ R).2.2)
        (isOpen_interior.preimage (Continuous.prodMk_right x.1)) hx
    rwa [interior_Iic] at h2
  have hRi : (interior R).Nonempty := by
    refine ⟨(0, 1 / 2), (hint _).2 ⟨by simp, by norm_num, ?_⟩⟩
    obtain ⟨k, hk, h⟩ := exists_roof_eq hKo (0 : F)
    rw [h, inner_zero_left]
    norm_num
  obtain ⟨c, hc⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := F × ℝ) (F := E) (by rw [finrank_prod, finrank_self, hdim]) hRconv hRc hRi
    (convex_closedBall (0 : E) 1) (isCompact_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  -- the product maps onto the body with the same identifications
  have hw : ∀ p : closedBall (0 : F) 1 × I, ‖(p.1 : F)‖ ≤ 1 := fun p =>
    mem_closedBall_zero_iff.1 p.1.2
  let q : closedBall (0 : F) 1 × I → R := fun p =>
    ⟨((p.1 : F), (p.2 : ℝ) * roof K p.1), hw p, mul_nonneg p.2.2.1 (roof_nonneg hKo hK (hw p)),
      mul_le_of_le_one_left (roof_nonneg hKo hK (hw p)) p.2.2.2⟩
  have hqc : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hqs : Surjective q := by
    rintro ⟨x, hx1, hx2, hx3⟩
    by_cases h0 : roof K x.1 = 0
    · exact ⟨(⟨x.1, mem_closedBall_zero_iff.2 hx1⟩, 0), Subtype.ext (Prod.ext rfl
        (show 0 * roof K x.1 = x.2 by linarith))⟩
    · have hpos : 0 < roof K x.1 := lt_of_le_of_ne (roof_nonneg hKo hK hx1) (Ne.symm h0)
      exact ⟨(⟨x.1, mem_closedBall_zero_iff.2 hx1⟩, ⟨x.2 / roof K x.1, div_nonneg hx2 hpos.le,
        (div_le_one hpos).2 hx3⟩), Subtype.ext (Prod.ext rfl
          (show x.2 / roof K x.1 * roof K x.1 = x.2 from div_mul_cancel₀ _ h0))⟩
  have hker : ∀ a b, rangeFactorization Q a = rangeFactorization Q b ↔ q a = q b := by
    intro a b
    rw [Subtype.ext_iff]
    refine (hQ a b).trans ⟨?_, fun h => ?_⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · refine Subtype.ext (Prod.ext (congrArg Subtype.val h1) ?_)
        show (a.2 : ℝ) * roof K a.1 = b.2 * roof K b.1
        rw [← h1, (roof_eq_zero_iff hKo hK (hw a)).2 h2, mul_zero, mul_zero]
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      have h1' : a.1 = b.1 := Subtype.ext h1
      by_cases ha : (a.1 : F) ∈ K
      · exact .inr ⟨h1', ha⟩
      · change (a.2 : ℝ) * roof K a.1 = b.2 * roof K b.1 at h2
        rw [← h1'] at h2
        exact .inl (Prod.ext h1' (Subtype.ext (mul_right_cancel₀
          (fun h0 => ha ((roof_eq_zero_iff hKo hK (hw a)).1 h0)) h2)))
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_apply_eq_iff (q := rangeFactorization Q) (r := q)
    (Q.continuous.subtype_mk _) hqc rangeFactorization_surjective hqs hker
  refine ⟨φ.trans c, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := rangeFactorization_surjective x
  show Q p ∈ _ ↔ ‖(c (φ (rangeFactorization Q p)) : E)‖ = 1
  rw [hφ, ← mem_sphere_zero_iff_norm, ← frontier_closedBall _ one_ne_zero, ← hc,
    hRc.isClosed.frontier_eq, mem_sdiff, and_iff_right (q p).2, hint]
  constructor
  · rintro ⟨p', hp', he⟩ ⟨h1, h2, h3⟩
    rcases (hQ p' p).1 he with rfl | ⟨he1, he2⟩
    · rcases hp' with hp' | hp' | hp'
      · simp [q, hp'] at h2
      · simp [q, hp'] at h3
      · simp [q, hp'] at h1
    · rw [he1] at he2
      exact h1.ne (mem_sphere_zero_iff_norm.1 (hK he2))
  · intro hn
    refine ⟨p, ?_, rfl⟩
    by_contra hp
    obtain ⟨h2, h3, h1⟩ := not_or.1 hp |>.imp_right not_or.1
    have hpos : 0 < roof K p.1 := lt_of_le_of_ne (roof_nonneg hKo hK (hw p)) fun h0 =>
      h1 (mem_sphere_zero_iff_norm.1 (hK ((roof_eq_zero_iff hKo hK (hw p)).1 h0.symm)))
    exact hn ⟨(hw p).lt_of_ne h1, mul_pos (lt_of_le_of_ne p.2.2.1
      fun h => h2 (Subtype.ext h.symm)) hpos, mul_lt_of_lt_one_left hpos
        (lt_of_le_of_ne p.2.2.2 fun h => h3 (Subtype.ext h))⟩

end BordismPresentation.Model.Fill

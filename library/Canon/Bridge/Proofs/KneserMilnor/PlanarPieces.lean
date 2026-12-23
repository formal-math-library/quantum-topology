/-
Compact planar pieces with one or two boundary spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.DiscTheorem
import Canon.Bridge.Proofs.KneserMilnor.SphereCollar
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.BallFilling
import Mathlib.Topology.UnitInterval

/-!
# Planar pieces with one or two spheres

A compact planar piece whose only edge is a bicollared sphere maps onto the ball of that sphere in
space, so the sphere bounds a ball.  If the edge is two spheres, the first is taken to the unit
sphere and the rest inside it; by the disc theorem the ball of the second is moved to a concentric
one, so the piece is the product of the sphere and an interval.

* `KneserMilnor.isPreconnected_diff_middle`
* `KneserMilnor.boundsBall_middle`
* `KneserMilnor.exists_parallel_middle`
-/

open Set Metric Filter Function Topology

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A connected set which a collar enters exactly in its nonpositive half stays connected without
the middle sphere. -/
theorem isPreconnected_diff_middle {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c)
    {A : Set X} (hA : IsPreconnected A)
    (hs : ∀ v (s : Ioo (-1 : ℝ) 1), c (v, s) ∈ A ↔ (s : ℝ) ≤ 0) :
    IsPreconnected (A \ middle c) := by
  classical
  let h : X → ℝ := fun x ↦ if x ∈ A then 0 else -1
  have hh : ∀ x, 0 ≤ h x ↔ x ∈ A := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [h, hx]
  let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv : c (v₀, ⟨0, by simp⟩) ∈ A := (hs _ _).2 le_rfl
  have hpiece : piece h (c (v₀, ⟨0, by simp⟩)) = A := by
    rw [piece, show {y | 0 ≤ h y} = A from ext hh]
    exact (connectedComponentIn_subset _ _).antisymm (hA.subset_connectedComponentIn hv subset_rfl)
  rw [← hpiece]
  exact isPreconnected_piece_diff hc (fun v s ↦ (hh _).trans (hs v s)) (hpiece.symm ▸ hv)

omit [T2Space X] in
/-- The inner points of a ball with its rim on the frontier are connected. -/
private theorem isPreconnected_interior_ball {K : Set E3}
    (φ : K ≃ₜ closedBall (0 : E3) 1)
    (hφ : ∀ x : K, ‖(φ x : E3)‖ = 1 ↔ (x : E3) ∈ frontier K) : IsPreconnected (interior K) := by
  have : interior K = Subtype.val '' (φ ⁻¹' {y | ‖(y : E3)‖ < 1}) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨x, interior_subset hx⟩, lt_of_le_of_ne (mem_closedBall_zero_iff.1 (φ _).2)
        fun h ↦ ?_, rfl⟩
      exact ((hφ _).1 h).2 hx
    · rintro ⟨y, hy, rfl⟩
      by_contra hn
      exact (ne_of_lt hy) ((hφ y).2 ⟨subset_closure y.2, hn⟩)
  rw [this]
  exact ((φ.isPreconnected_preimage.2
    (Manifold3.RoundSphere.isPreconnected_setOf_norm_lt_one E3))).image _
    continuous_subtype_val.continuousOn

omit [T2Space X] in
/-- The points of space with norm in an interval of positive numbers are connected. -/
private theorem isPreconnected_norm_mem {T : Set ℝ} (hT : T.OrdConnected) (hpos : T ⊆ Ioi 0) :
    IsPreconnected {x : E3 | ‖x‖ ∈ T} := by
  have h1 : IsPreconnected (S2 ×ˢ T) :=
    (isConnected_sphere one_lt_rank_space (0 : E3) zero_le_one).isPreconnected.prod
      hT.isPreconnected
  have h2 : {x : E3 | ‖x‖ ∈ T} = (fun p : E3 × ℝ ↦ p.2 • p.1) '' (S2 ×ˢ T) := by
    ext x
    constructor
    · intro hx
      have h0 : 0 < ‖x‖ := hpos hx
      exact ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨by simp [norm_smul, h0.ne'], hx⟩, by simp [h0.ne']⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have h0 : 0 < t := hpos ht
      show ‖t • y‖ ∈ T
      rwa [norm_smul, mem_sphere_zero_iff_norm.1 hy, mul_one, Real.norm_of_nonneg h0.le]
  rw [h2]
  exact h1.image _ (by fun_prop)

omit [T2Space X] [TopologicalSpace X] in
/-- The middle sphere of a collar entering a set in the nonpositive half is in it. -/
private theorem middle_subset {c : S2 × Ioo (-1 : ℝ) 1 → X} {A : Set X}
    (hs : ∀ v (s : Ioo (-1 : ℝ) 1), c (v, s) ∈ A ↔ (s : ℝ) ≤ 0) : middle c ⊆ A := by
  rintro _ ⟨v, rfl⟩
  exact (hs _ _).2 le_rfl

/-- A compact planar connected set whose only edge is a bicollared sphere is a ball. -/
theorem boundsBall_middle {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c) {P : Set X}
    (hPK : IsCompact P) (hP : IsPreconnected P) (hPl : IsPlanar P)
    (hs : ∀ v (s : Ioo (-1 : ℝ) 1), c (v, s) ∈ P ↔ (s : ℝ) ≤ 0)
    (hopen : IsOpen (P \ middle c)) : Manifold3.BoundsBall (middle c) := by
  obtain ⟨U, hU, hPU, f, hf⟩ := hPl
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hfi : InjOn f U := injOn_iff_injective.2 hf.injective
  have hmid := middle_subset hs
  obtain ⟨K, hK, hfr, hKo, -, ⟨φ, hφ⟩, hside⟩ :=
    exists_side_of_planar hc hmid (isPreconnected_diff_middle hc hP hs) hU hPU hf
  set V := f '' (P \ middle c) with hV
  have hVo : IsOpen V := isOpen_image_of_domRestrict hf (sdiff_subset.trans hPU) hopen
  have hfP : f '' P = V ∪ frontier K := by
    rw [hfr, hV, ← image_union, sdiff_union_of_subset hmid]
  have hfPc : IsClosed (f '' P) := (hPK.image_of_continuousOn (hfc.mono hPU)).isClosed
  have hVne : V.Nonempty := by
    let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨_, c (v₀, ⟨-1 / 2, by norm_num⟩), ⟨(hs _ _).2 (by norm_num), ?_⟩, rfl⟩
    rintro ⟨w, hw⟩
    have := congrArg (fun p : S2 × Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ)) (hc.injective hw)
    norm_num at this
  have hclop : ∀ W : Set E3, IsPreconnected W → Disjoint W (frontier K) → V ⊆ W → W ⊆ V := by
    intro W hW hd hVW
    refine hW.subset_left_of_subset_union hVo hfPc.isOpen_compl
      (disjoint_left.2 fun x hx hn ↦ hn (hfP.superset (Or.inl hx))) (fun x hx ↦ ?_)
      (hVne.imp fun x hx ↦ ⟨hVW hx, hx⟩)
    by_cases hxP : x ∈ f '' P
    · exact (hfP.subset hxP).imp id fun h ↦ absurd h (disjoint_left.1 hd hx)
    · exact Or.inr hxP
  rcases hside with hin | hout
  swap
  · exfalso
    have hcov : K ∪ f '' P = univ := eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ K
      · exact Or.inl hx
      · exact Or.inr (hfP.superset (Or.inl (hclop Kᶜ hKo
          (disjoint_compl_left.mono_right hK.isClosed.frontier_subset) hout hx)))
    exact noncompact_univ E3 (hcov ▸ hK.union (hPK.image_of_continuousOn (hfc.mono hPU)))
  have hVK : V = interior K :=
    hin.antisymm (hclop _ (isPreconnected_interior_ball φ hφ)
      (disjoint_left.2 fun x hx hf ↦ hf.2 hx) hin)
  have hfPK : f '' P = K := by
    rw [hfP, hVK, ← closure_eq_interior_union_frontier, hK.isClosed.closure_eq]
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPK
  let g : P → K := fun x ↦ ⟨f x, hfPK.subset ⟨x, x.2, rfl⟩⟩
  have hgb : Bijective g := by
    refine ⟨fun a b e ↦ Subtype.ext (hfi (hPU a.2) (hPU b.2) (congrArg Subtype.val e)),
      fun y ↦ ?_⟩
    obtain ⟨x, hx, e⟩ := hfPK.superset y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let G : P ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb)
    ((hfc.mono hPU).domRestrict.subtype_mk _)
  let ψ : closedBall (0 : E3) 1 → X := fun y ↦ (G.symm (φ.symm y) : X)
  have key : ∀ x : P, ‖(φ (G x) : E3)‖ = 1 ↔ (x : X) ∈ middle c := fun x ↦ by
    rw [hφ, hfr]
    exact hfi.mem_image_iff (hmid.trans hPU) (hPU x.2)
  refine ⟨ψ, IsEmbedding.subtypeVal.comp (φ.symm.trans G.symm).isEmbedding, ?_, ?_⟩
  · convert hopen using 1
    refine Subset.antisymm ?_ fun x hx ↦ ⟨φ (G ⟨x, hx.1⟩), ?_, by simp [ψ]⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨(G.symm (φ.symm y)).2, fun h ↦ (show ‖(y : E3)‖ < 1 from hy).ne ?_⟩
      simpa using (key (G.symm (φ.symm y))).2 h
    · exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (φ _).2) fun h ↦ hx.2 ((key _).1 h)
  · refine Subset.antisymm ?_ fun x hx ↦
      ⟨φ (G ⟨x, hmid hx⟩), (key ⟨x, hmid hx⟩).2 hx, by simp [ψ]⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (key (G.symm (φ.symm y))).1 (by simpa using hy)

/-- A ball in space with a bicollared rim, inside the open unit ball, is moved to a round one by a
homeomorphism fixing the outside of the unit ball. -/
private theorem exists_round {d : S2 × Ioo (-1 : ℝ) 1 → E3} (hd : IsOpenEmbedding d)
    {K : Set E3} (hK : IsCompact K) (hKb : K ⊆ ball 0 1) (hfr : frontier K = middle d)
    (hcl : closure (interior K) = K)
    (hneg : ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) < 0 → d (v, s) ∉ K) :
    ∃ g : E3 ≃ₜ E3, ∃ r ∈ Ioo (0 : ℝ) 1, (∀ x ∉ ball (0 : E3) 1, g x = x) ∧
      g '' K = closedBall 0 r := by
  let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : K.Nonempty :=
    ⟨_, hK.isClosed.frontier_subset (hfr.symm.subset (mem_range_self v₀))⟩
  have hcne : Kᶜ.Nonempty := ⟨_, hneg v₀ ⟨-1 / 2, by norm_num⟩ (by norm_num)⟩
  have hoff : ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ≠ 0 → d (v, s) ∉ frontier K := fun v s h0 h ↦ by
    obtain ⟨w, hw⟩ := hfr.subset h
    exact h0 (congrArg (fun p : S2 × Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ)) (hd.injective hw)).symm
  -- the positive half lies in the ball
  have hposK : ∀ v (s : Ioo (-1 : ℝ) 1), 0 < (s : ℝ) → d (v, s) ∈ interior K := by
    have : PreconnectedSpace S2 := Subtype.preconnectedSpace
      (isConnected_sphere one_lt_rank_space (0 : E3) zero_le_one).isPreconnected
    have hpre : IsPreconnected (d '' (univ ×ˢ (Subtype.val ⁻¹' Ioi 0))) :=
      isPreconnected_image_collar hd.continuous ordConnected_Ioi
    obtain ⟨z, hz, hzi⟩ := mem_closure_iff.1
      (hcl.superset (hK.isClosed.frontier_subset (hfr.symm.subset (mem_range_self v₀))))
      _ hd.isOpen_range (mem_range_self _)
    obtain ⟨⟨w, r⟩, rfl⟩ := hz
    have hr : 0 < (r : ℝ) := by
      rcases lt_trichotomy (r : ℝ) 0 with h | h | h
      · exact absurd (interior_subset hzi) (hneg w r h)
      · exact absurd hzi fun hi ↦ (hfr.symm.subset (show d (w, r) ∈ middle d from ⟨w, by
          rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = r from Subtype.ext h.symm]⟩)).2 hi
      · exact h
    intro v s hs
    refine hpre.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) ?_
      ⟨d (w, r), mem_image_of_mem d (mk_mem_prod (mem_univ w) hr), hzi⟩
      (mem_image_of_mem d (mk_mem_prod (mem_univ v) hs))
    rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    by_cases h : d (u, t) ∈ K
    · exact Or.inl (not_not.1 fun hi ↦ hoff u t (ne_of_gt ht) ⟨subset_closure h, hi⟩)
    · exact Or.inr h
  -- a function with the sign of the height
  let e : ℝ → Ioo (-1 : ℝ) 1 := ((Homeomorph.neg ℝ).trans Homeomorph.unitBall).trans
    (Homeomorph.setCongr (by rw [Real.ball_eq_Ioo]; norm_num))
  have he : IsOpenEmbedding e := Homeomorph.isOpenEmbedding _
  have heval : ∀ t, (e t : ℝ) = (√(1 + ‖-t‖ ^ 2))⁻¹ * -t := fun t ↦ rfl
  have hesign : ∀ t, ((e t : ℝ) < 0 ↔ 0 < t) := fun t ↦ by
    have : (0 : ℝ) < (√(1 + ‖-t‖ ^ 2))⁻¹ := by positivity
    rw [heval, mul_neg, neg_lt_zero, mul_pos_iff_of_pos_left this]
  have he0 : e 0 = ⟨0, by simp⟩ := Subtype.ext (by rw [heval]; simp)
  let D : Canon.UnitSphere 2 × ℝ → E3 := fun p ↦ d (p.1, e p.2)
  have hD : IsOpenEmbedding D := hd.comp (IsOpenEmbedding.id.prodMap he)
  let G : E3 → ℝ := fun x ↦ infDist x K - infDist x Kᶜ
  have hG : Continuous G := (continuous_infDist_pt K).sub (continuous_infDist_pt Kᶜ)
  have hGout : ∀ x, 0 < G x ↔ x ∉ K := fun x ↦ by
    refine ⟨fun h hx ↦ ?_, fun hx ↦ ?_⟩
    · simp only [G, infDist_zero_of_mem hx] at h
      linarith [infDist_nonneg (x := x) (s := Kᶜ)]
    · simp only [G, infDist_zero_of_mem (show x ∈ Kᶜ from hx), sub_zero]
      exact (hK.isClosed.notMem_iff_infDist_pos hne).1 hx
  have hG0 : ∀ x, G x = 0 ↔ x ∈ frontier K := fun x ↦ by
    rw [hK.isClosed.frontier_eq, Set.mem_sdiff, ← mem_compl_iff (interior K), ← closure_compl,
      mem_closure_iff_infDist_zero hcne]
    refine ⟨fun h ↦ ?_, fun ⟨hx, h⟩ ↦ by simp [G, infDist_zero_of_mem hx, h]⟩
    have hx : x ∈ K := by_contra fun hn ↦ ((hGout x).2 hn).ne' h
    exact ⟨hx, by simpa [G, infDist_zero_of_mem hx] using h⟩
  obtain ⟨i, hi, -, hiK⟩ := Canon.Smoothing.exists_ball_filling hD hG (fun u t ↦ by
      rw [hGout, ← hesign t]
      refine ⟨fun h ↦ ?_, hneg u (e t)⟩
      rcases lt_trichotomy (e t : ℝ) 0 with h' | h' | h'
      · exact h'
      · refine absurd (hK.isClosed.frontier_subset (hfr.symm.subset ⟨u, ?_⟩)) h
        simp only [D]
        rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = e t from Subtype.ext h'.symm]
      · exact absurd (interior_subset (hposK u _ h')) h)
    (ext fun x ↦ (hG0 x).trans (by simp only [hfr, middle, D, he0])) (ρ := 1) (fun x hx ↦
      (hGout x).2 fun h ↦ (mem_ball_zero_iff.1 (hKb h)).not_ge hx)
  have hiK' : i '' closedBall 0 1 = K := hiK.trans (ext fun x ↦
    ⟨fun h ↦ by_contra fun hn ↦ ((hGout x).2 hn).not_ge h,
      fun h ↦ (not_lt.1 fun h' ↦ (hGout x).1 h' h : G x ≤ 0)⟩)
  let k : E3 → E3 := fun z ↦ (Homeomorph.unitBall z : E3)
  have hk : IsOpenEmbedding k :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  obtain ⟨g, hg, σ, hσ, hgi⟩ := exists_isMove_ball (X := E3) (U := ball 0 1) isOpen_ball
    (convex_ball _ _).isPreconnected (fun x _ ↦ ⟨id, IsOpenEmbedding.id, mem_range_self x⟩)
    hi (hiK'.subset.trans hKb) hk (by rintro _ ⟨z, rfl⟩; exact (Homeomorph.unitBall z).2)
  refine ⟨g, (√2)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two⟩,
    fun x hx ↦ hg.apply_of_notMem hx, ?_⟩
  have hσn : ∀ z : E3, ‖σ • z‖ = ‖z‖ := fun z ↦ by
    rcases hσ with rfl | rfl <;> simp
  rw [← hiK', image_image, image_congr hgi]
  have hkz : ∀ z : E3, k z = (√(1 + ‖z‖ ^ 2))⁻¹ • z := fun z ↦ rfl
  ext y
  simp only [mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : 0 < √(1 + ‖z‖ ^ 2) := by positivity
    rw [hkz, norm_smul, hσn, Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_mul_le_iff₀ h1,
      le_mul_inv_iff₀ (Real.sqrt_pos.2 two_pos)]
    refine (pow_le_pow_iff_left₀ (by positivity) h1.le two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg z]
  · intro hy
    have hy2 : 2 * ‖y‖ ^ 2 ≤ 1 := by
      have := mul_le_mul hy hy (norm_nonneg y) (by positivity)
      rw [← mul_inv, Real.mul_self_sqrt two_pos.le] at this
      nlinarith
    obtain ⟨w, hw⟩ := Homeomorph.unitBall.surjective
      (⟨y, mem_ball_zero_iff.2 (by nlinarith [norm_nonneg y])⟩ : ball (0 : E3) 1)
    have hwy : k w = y := congrArg Subtype.val hw
    refine ⟨σ • w, ?_, ?_⟩
    · rw [hσn]
      have h1 : 0 < √(1 + ‖w‖ ^ 2) := by positivity
      rw [← hwy, hkz, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le), mul_pow, inv_pow,
        Real.sq_sqrt (by positivity), ← div_eq_inv_mul, ← mul_div_assoc,
        div_le_one (by positivity)] at hy2
      nlinarith [norm_nonneg w]
    · rw [smul_smul, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_smul, hwy]

/-- A compact planar connected set whose edge is two bicollared spheres is the product of the
sphere with an interval, the spheres being its ends. -/
theorem exists_parallel_middle {c₁ c₂ : S2 × Ioo (-1 : ℝ) 1 → X} (hc₁ : IsOpenEmbedding c₁)
    (hc₂ : IsOpenEmbedding c₂) (hd : Disjoint (range c₁) (range c₂)) {P : Set X}
    (hPK : IsCompact P) (hP : IsPreconnected P) (hPl : IsPlanar P)
    (hs₁ : ∀ v (s : Ioo (-1 : ℝ) 1), c₁ (v, s) ∈ P ↔ (s : ℝ) ≤ 0)
    (hs₂ : ∀ v (s : Ioo (-1 : ℝ) 1), c₂ (v, s) ∈ P ↔ (s : ℝ) ≤ 0)
    (hopen : IsOpen (P \ (middle c₁ ∪ middle c₂))) :
    ∃ h : S2 × unitInterval → X, IsEmbedding h ∧ (range fun v ↦ h (v, 0)) = middle c₁ ∧
      (range fun v ↦ h (v, 1)) = middle c₂ := by
  obtain ⟨W, G, hW, hAW, hWm, hGc, hGi, hGb, hG1, hGo⟩ :=
    exists_ball_chart hc₁ hPl (middle_subset hs₁) (isPreconnected_diff_middle hc₁ hP hs₁)
  set A := P \ middle c₁
  have hs₂A : ∀ v (s : Ioo (-1 : ℝ) 1), c₂ (v, s) ∈ A ↔ (s : ℝ) ≤ 0 := fun v s ↦
    ⟨fun h ↦ (hs₂ v s).1 h.1, fun h ↦ ⟨(hs₂ v s).2 h, fun ⟨w, hw⟩ ↦
      disjoint_left.1 hd (mem_range_self _) ⟨(v, s), hw.symm⟩⟩⟩
  have hm₂ : middle c₂ ⊆ A := middle_subset hs₂A
  have hA₂ : IsPreconnected (A \ middle c₂) :=
    isPreconnected_diff_middle hc₂ (isPreconnected_diff_middle hc₁ hP hs₁) hs₂A
  have hGW : IsOpenEmbedding (W.domRestrict G) :=
    isOpenEmbedding_domRestrict hW (hGc.mono subset_union_left) (hGi.mono subset_union_left) hGo
  obtain ⟨K, hK, hfr, hKo, hcl, -, hside⟩ :=
    exists_side_of_planar hc₂ hm₂ hA₂ hW hAW hGW
  have hPW : P ⊆ W ∪ middle c₁ := fun x hx ↦
    (em (x ∈ middle c₁)).symm.imp (fun h ↦ hAW ⟨hx, h⟩) id
  -- the second ball is inside the first and the piece outside it
  have hfb : frontier K ⊆ ball 0 1 := hfr ▸ fun _ ⟨x, hx, e⟩ ↦ e ▸ hGb (hAW (hm₂ hx))
  have hKb : K ⊆ ball 0 1 := by
    obtain ⟨M, hM1, hM⟩ := hK.isBounded.subset_ball_lt 1 (0 : E3)
    have hpre : IsPreconnected (ball (0 : E3) 1)ᶜ := by
      convert isPreconnected_norm_mem (T := Ici 1) ordConnected_Ici
        (fun t (ht : (1 : ℝ) ≤ t) ↦ (lt_of_lt_of_le one_pos ht : (0 : ℝ) < t)) using 1
      ext x
      simp
    have : (ball (0 : E3) 1)ᶜ ⊆ Kᶜ := by
      refine hpre.subset_right_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) (fun x hx ↦ ?_)
        ⟨EuclideanSpace.single 0 M, ?_, fun h ↦ ?_⟩
      · by_cases h : x ∈ K
        · exact Or.inl (not_not.1 fun hi ↦ hx (hfb ⟨subset_closure h, hi⟩))
        · exact Or.inr h
      · simp [abs_of_pos (zero_lt_one.trans hM1), hM1.le]
      · simpa [abs_of_pos (zero_lt_one.trans hM1)] using mem_ball_zero_iff.1 (hM h)
    exact compl_subset_compl.1 this
  let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hneg₁ : ∀ s : Ioo (-1 : ℝ) 1, (s : ℝ) < 0 → c₁ (v₀, s) ∈ A \ middle c₂ := fun s h ↦ by
    refine ⟨⟨(hs₁ v₀ s).2 h.le, ?_⟩, fun ⟨w, hw⟩ ↦
      disjoint_left.1 hd (mem_range_self _) ⟨_, hw⟩⟩
    rintro ⟨w, hw⟩
    exact h.ne (congrArg (fun p : S2 × Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ)) (hc₁.injective hw)).symm
  have hout : G '' (A \ middle c₂) ⊆ Kᶜ := by
    refine hside.resolve_left fun hin ↦ ?_
    have hmem : G (c₁ (v₀, ⟨0, by simp⟩)) ∈ closure (G '' (A \ middle c₂)) := by
      have h1 : c₁ (v₀, ⟨0, by simp⟩) ∈ closure (A \ middle c₂) := by
        let a : ℕ → Ioo (-1 : ℝ) 1 := fun n ↦ ⟨-(1 / ((n : ℝ) + 2)), by
          have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          constructor
          · rw [neg_lt_neg_iff, div_lt_one this]; linarith
          · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
            linarith⟩
        have ha : Tendsto a atTop (𝓝 ⟨0, by simp⟩) := by
          rw [tendsto_subtype_rng]
          simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop) |>.neg
        refine mem_closure_of_tendsto ((hc₁.continuous.tendsto _).comp
          (tendsto_const_nhds.prodMk_nhds ha)) (Eventually.of_forall fun n ↦ hneg₁ _ ?_)
        show -(1 / ((n : ℝ) + 2)) < 0
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      refine ContinuousWithinAt.mem_closure_image ?_ h1
      exact (hGc _ (Or.inr (mem_range_self v₀))).mono (sdiff_subset.trans (sdiff_subset.trans hPW))
    have := hKb (closure_minimal (hin.trans interior_subset) hK.isClosed hmem)
    have h1 : G (c₁ (v₀, ⟨0, by simp⟩)) ∈ S2 := hG1.subset (mem_image_of_mem G (mem_range_self v₀))
    exact (mem_ball_zero_iff.1 this).ne (mem_sphere_zero_iff_norm.1 h1)
  -- the ball of the second sphere made round
  obtain ⟨u, hu, huW⟩ : ∃ σ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1, (IsOpenEmbedding σ ∧
      σ ⟨0, by simp⟩ = ⟨0, by simp⟩ ∧ ∀ s : Ioo (-1 : ℝ) 1, (s : ℝ) < 0 → (σ s : ℝ) < 0) ∧
      ∀ p : S2 × Ioo (-1 : ℝ) 1, c₂ (p.1, σ p.2) ∈ W := by
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := univ (α := S2))
      isCompact_univ (t := {(⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)}) isCompact_singleton
      (hW.preimage hc₂.continuous) (by
        rintro ⟨w, s⟩ ⟨-, rfl⟩
        exact hAW (hm₂ ⟨w, rfl⟩))
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv _ (h0v rfl)
    set δ := min ε 1
    have hδ : 0 < δ := lt_min hε one_pos
    have hmem : ∀ s : Ioo (-1 : ℝ) 1, δ * (s : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun s ↦ by
      constructor <;> nlinarith [s.2.1, s.2.2, min_le_right ε 1]
    refine ⟨fun s ↦ ⟨δ * (s : ℝ), hmem s⟩, ⟨isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp _
      ((Homeomorph.mulLeft₀ _ hδ.ne').isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal :), Subtype.ext (mul_zero δ),
      fun s hs ↦ mul_neg_of_pos_of_neg hδ hs⟩, fun p ↦ huv ⟨hu (mem_univ _), hεv ?_⟩⟩
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ]
    calc δ * |(p.2 : ℝ)| < δ * 1 := mul_lt_mul_of_pos_left (abs_lt.2 p.2.2) hδ
      _ ≤ ε := by rw [mul_one]; exact min_le_left _ _
  let d : S2 × Ioo (-1 : ℝ) 1 → E3 := fun p ↦ G (c₂ (p.1, u p.2))
  have hdo : IsOpenEmbedding d := hGW.comp (IsOpenEmbedding.of_comp
    (f := codRestrict _ W huW) hW.isOpenEmbedding_subtypeVal
    (hc₂.comp (IsOpenEmbedding.id.prodMap hu.1)) :)
  have hdmid : middle d = G '' middle c₂ := by
    rw [middle, middle, ← range_comp]
    congr 1
    funext v
    simp [d, hu.2.1]
  obtain ⟨g, r, hr, hgfix, hgK⟩ := exists_round hdo hK hKb (hfr.trans hdmid.symm) hcl
    fun v s h ↦ by
      refine hout ⟨_, ⟨(hs₂A v (u s)).2 (hu.2.2 s h).le, ?_⟩, rfl⟩
      rintro ⟨w, hw⟩
      exact (hu.2.2 s h).ne (congrArg (fun p : S2 × Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ))
        (hc₂.injective hw)).symm
  let F : X → E3 := g ∘ G
  have hFc : ContinuousOn F P := g.continuous.comp_continuousOn (hGc.mono hPW)
  have hFi : InjOn F P := g.injective.comp_injOn (hGi.mono hPW)
  have hF1 : F '' middle c₁ = S2 := by
    rw [image_comp, hG1]
    exact (image_congr fun x hx ↦ hgfix x (by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hx]; exact lt_irrefl 1)).trans (image_id' _)
  have hF2 : F '' middle c₂ = sphere 0 r := by
    rw [image_comp, ← hfr, g.image_frontier, hgK, frontier_closedBall _ hr.1.ne']
  set Z := F '' (A \ middle c₂) with hZ
  have hZo : IsOpen Z := by
    rw [hZ, image_comp]
    refine g.isOpenMap _ (isOpen_image_of_domRestrict hGW (sdiff_subset.trans hAW) ?_)
    rwa [Set.sdiff_sdiff]
  have hFP : F '' P = Z ∪ S2 ∪ sphere 0 r := by
    rw [← hF1, ← hF2, hZ, ← image_union, ← image_union]
    congr 1
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset (union_subset
      (sdiff_subset.trans sdiff_subset) (middle_subset hs₁)) (middle_subset hs₂))
    by_cases h1 : x ∈ middle c₁
    · exact Or.inl (Or.inr h1)
    by_cases h2 : x ∈ middle c₂
    · exact Or.inr h2
    · exact Or.inl (Or.inl ⟨⟨hx, h1⟩, h2⟩)
  set R : Set E3 := {x | r < ‖x‖ ∧ ‖x‖ < 1} with hR
  have hZR : Z ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : G x ∈ ball (0 : E3) 1 := hGb (hAW hx.1)
    refine ⟨not_le.1 fun h ↦ hout ⟨x, hx, rfl⟩ ?_, ?_⟩
    · obtain ⟨y, hy, e⟩ := hgK.superset (mem_closedBall_zero_iff.2 h)
      exact g.injective e ▸ hy
    · refine not_le.1 fun h ↦ ?_
      have h2 : g (G x) ∉ ball (0 : E3) 1 := fun h' ↦ (mem_ball_zero_iff.1 h').not_ge h
      exact (g.injective (hgfix _ h2) ▸ h2) h1
  have hRpre : IsPreconnected R :=
    isPreconnected_norm_mem (T := Ioo r 1) ordConnected_Ioo fun t ht ↦ hr.1.trans ht.1
  have hZne : Z.Nonempty := ⟨_, mem_image_of_mem F (hneg₁ ⟨-1 / 2, by norm_num⟩ (by norm_num))⟩
  have hFPc : IsClosed (F '' P) := (hPK.image_of_continuousOn hFc).isClosed
  have hRZ : R ⊆ Z := by
    refine hRpre.subset_left_of_subset_union hZo hFPc.isOpen_compl
      (disjoint_left.2 fun x hx hn ↦ hn (hFP.superset (Or.inl (Or.inl hx)))) (fun x hx ↦ ?_)
      (hZne.imp fun x hx ↦ ⟨hZR hx, hx⟩)
    by_cases hxP : x ∈ F '' P
    · rcases hFP.subset hxP with (h | h) | h
      · exact Or.inl h
      · exact absurd (mem_sphere_zero_iff_norm.1 h) hx.2.ne
      · exact absurd (mem_sphere_zero_iff_norm.1 h) hx.1.ne'
    · exact Or.inr hxP
  -- polar coordinates of the shell
  let rad : unitInterval → ℝ := fun t ↦ 1 - (1 - r) * t
  let Q : S2 × unitInterval → E3 := fun p ↦ rad p.2 • (p.1 : E3)
  have hrad : ∀ t : unitInterval, rad t ∈ Icc r 1 := fun t ↦ by
    simp only [rad]
    constructor <;> nlinarith [t.2.1, t.2.2, hr.2]
  have hQn : ∀ p : S2 × unitInterval, ‖Q p‖ = rad p.2 := fun p ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (hr.1.le.trans (hrad p.2).1)]
  have hQi : Injective Q := by
    intro p q e
    have h2 : p.2 = q.2 := by
      have := (hQn p).symm.trans ((congrArg norm e).trans (hQn q))
      simp only [rad] at this
      exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hr.2.ne') (by linarith))
    refine Prod.ext (Subtype.ext ?_) h2
    simp only [Q, h2] at e
    exact smul_right_injective E3 (hr.1.trans_le (hrad q.2).1).ne' e
  have hQsurj : ∀ x : E3, r ≤ ‖x‖ → ‖x‖ ≤ 1 → x ∈ range Q := by
    intro x h1 h2
    have h0 : 0 < ‖x‖ := hr.1.trans_le h1
    have hr1 : 0 < 1 - r := sub_pos.2 hr.2
    refine ⟨(⟨‖x‖⁻¹ • x, by simp [norm_smul, h0.ne']⟩,
      ⟨(1 - ‖x‖) / (1 - r), div_nonneg (by linarith) hr1.le, (div_le_one hr1).2 (by linarith)⟩),
      ?_⟩
    simp only [Q, rad, mul_div_cancel₀ _ hr1.ne', sub_sub_cancel, smul_smul,
      mul_inv_cancel₀ h0.ne', one_smul]
  have hQP : range Q = F '' P := by
    rw [hFP, hRZ.antisymm' hZR]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      rcases (hrad p.2).1.lt_or_eq with h | h
      · rcases (hrad p.2).2.lt_or_eq with h' | h'
        · exact Or.inl (Or.inl (show r < ‖Q p‖ ∧ ‖Q p‖ < 1 by rw [hQn]; exact ⟨h, h'⟩))
        · exact Or.inl (Or.inr (mem_sphere_zero_iff_norm.2 ((hQn p).trans h')))
      · exact Or.inr (mem_sphere_zero_iff_norm.2 ((hQn p).trans h.symm))
    · rintro x ((h | h) | h)
      · exact hQsurj x h.1.le h.2.le
      · rw [mem_sphere_zero_iff_norm] at h
        exact hQsurj x (h ▸ hr.2.le) h.le
      · rw [mem_sphere_zero_iff_norm] at h
        exact hQsurj x h.ge (h ▸ hr.2.le)
  have : Nonempty X := ⟨c₁ (v₀, ⟨0, by simp⟩)⟩
  let h : S2 × unitInterval → X := fun p ↦ invFunOn F P (Q p)
  have hhF : ∀ p, h p ∈ P ∧ F (h p) = Q p := fun p ↦
    invFunOn_pos (hQP.subset (mem_range_self p))
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPK
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hh : Continuous h := by
    have hemb : IsEmbedding (P.domRestrict F) :=
      (hFc.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hFi)).isEmbedding
    have : Continuous fun p ↦ (⟨h p, (hhF p).1⟩ : P) := hemb.continuous_iff.2 (by
      rw [show P.domRestrict F ∘ (fun p ↦ (⟨h p, (hhF p).1⟩ : P)) = Q from funext fun p ↦ (hhF p).2]
      exact (continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).smul
          (continuous_subtype_val.comp continuous_fst))
    exact continuous_subtype_val.comp this
  have hend : ∀ (t : unitInterval) (ρ : ℝ) (m : Set X), m ⊆ P → F '' m = sphere 0 ρ →
      (range fun v ↦ Q (v, t)) = sphere 0 ρ → (range fun v ↦ h (v, t)) = m := by
    intro t ρ m hm hFm hQt
    rw [← hFi.image_eq_image_iff (range_subset_iff.2 fun v ↦ (hhF _).1) hm, hFm, ← hQt,
      ← range_comp]
    exact congrArg range (funext fun v ↦ (hhF _).2)
  refine ⟨h, (hh.isClosedEmbedding fun p q e ↦ hQi ?_).isEmbedding,
    hend 0 1 _ (middle_subset hs₁) hF1 ?_, hend 1 r _ (middle_subset hs₂) hF2 ?_⟩
  · rw [← (hhF p).2, ← (hhF q).2, e]
  · ext x
    simp only [Q, rad, mem_range, Icc.coe_zero, mul_zero, sub_zero, one_smul,
      mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨v, e⟩ ↦ e ▸ norm_eq_of_mem_sphere v,
      fun hx ↦ ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩⟩
  · ext x
    simp only [Q, rad, mem_range, Icc.coe_one, mul_one, sub_sub_cancel, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨v, rfl⟩
      simp [norm_smul, abs_of_pos hr.1]
    · intro hx
      exact ⟨⟨r⁻¹ • x, by simp [norm_smul, abs_of_pos hr.1, hx, hr.1.ne']⟩,
        by simp [smul_smul, hr.1.ne']⟩

end KneserMilnor

end

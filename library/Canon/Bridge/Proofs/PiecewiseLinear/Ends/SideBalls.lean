/-
A side of a sphere level lying in three-space is a ball.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelFlow
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Lemmas.Schoenflies.Bounded
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Sides of a sphere level

When the zero level of a function affine on the faces of a finite connected complex is a sphere,
sliding along the levels gives the sphere a bicollar, so each side is connected, and a side which
lies in an open copy of three-space is a topological ball with the level as its boundary, by the
generalised Schoenflies theorem.  Two balls glued along their boundaries have a single
homeomorphism type.

## Main results

* `Canon.Ends.exists_bicollar`: the bicollar.
* `Canon.Ends.isPreconnected_sides`: the sides are connected.
* `Canon.Ends.exists_ball_nonnegSet`: the side is a ball.
* `Canon.Ends.nonempty_homeomorph_two_balls`: two balls along their boundaries.
-/

noncomputable section

open Set Topology Metric Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {P : E → ℝ}

/-- Around a part of the zero set of a function the points of one sign are connected, provided
those near the zero set are, and the space is connected. -/
theorem isPreconnected_pos {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {f : Z → ℝ}
    (hf : Continuous f) {U : Set Z} (hU : IsOpen U) (h0 : {z | f z = 0} ⊆ U)
    (hne : (U ∩ {z | 0 < f z}).Nonempty) (hH : IsPreconnected (U ∩ {z | 0 < f z})) :
    IsPreconnected {z | 0 < f z} := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hcover hAB
  wlog hHA : U ∩ {z | 0 < f z} ⊆ A generalizing A B
  · refine (this B A hB hA (union_comm A B ▸ hcover) (inter_comm A B ▸ hAB) ?_).symm
    exact (isPreconnected_iff_subset_of_disjoint.1 hH A B hA hB (inter_subset_right.trans hcover)
      (subset_eq_empty (inter_subset_inter_left _ inter_subset_right) hAB)).resolve_left hHA
  have hnot : ∀ z, 0 < f z → z ∈ A → z ∉ B := fun z hz ha hb ↦
    notMem_empty z (hAB.subset ⟨hz, ha, hb⟩)
  set T := {z | 0 < f z} ∩ B
  have hT : IsClopen T := by
    refine ⟨isOpen_compl_iff.1 ?_, (isOpen_lt continuous_const hf).inter hB⟩
    convert ((isOpen_lt hf continuous_const).union hU).union
      ((isOpen_lt continuous_const hf).inter hA) using 1
    refine Subset.antisymm (fun z hz ↦ ?_) ?_
    · rcases lt_trichotomy (f z) 0 with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (h0 h))
      · exact .inr ⟨h, (hcover h).resolve_right fun hb ↦ hz ⟨h, hb⟩⟩
    · rintro z ((hz | hz) | hz) ⟨hzp, hzB⟩
      · exact lt_asymm (show f z < 0 from hz) hzp
      · exact hnot z hzp (hHA ⟨hz, hzp⟩) hzB
      · exact hnot z hzp hz.2 hzB
  refine .inl fun z hz ↦ (hcover hz).resolve_right fun hzB ↦ ?_
  rcases isClopen_iff.1 hT with h | h
  · exact notMem_empty z (h ▸ ⟨hz, hzB⟩ : z ∈ (∅ : Set Z))
  · obtain ⟨w, hw⟩ := hne
    exact hnot w hw.2 (hHA hw) (h.ge (mem_univ w)).2

/-- Finitely many non-zero values keep a positive distance from zero. -/
theorem exists_le_abs_of_ne_zero (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) :
    ∃ η > 0, ∀ s ∈ K.faces, ∀ w ∈ s, η ≤ |P w| := by
  have hfin : (⋃ s ∈ K.faces, (s : Set E)).Finite := hK.biUnion fun s _ ↦ s.finite_toSet
  have h : ∀ᶠ η in nhdsWithin (0 : ℝ) (Ioi 0), ∀ w ∈ ⋃ s ∈ K.faces, (s : Set E), η ≤ |P w| :=
    (Filter.eventually_all_finite hfin).2 fun w hw ↦ by
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
      exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (abs_pos.2 (hP s hs w hws)))
  obtain ⟨η, hη, hη0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨η, hη0, fun s hs w hw ↦ hη w (mem_biUnion hs hw)⟩

/-- The line is squashed into an interval with the signs kept. -/
theorem exists_squash : ∃ σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1,
    ∀ t, (0 < (σ t : ℝ) ↔ 0 < t) ∧ ((σ t : ℝ) = 0 ↔ t = 0) := by
  let o := orderIsoIooNegOneOne ℝ
  let a := o.symm ⟨0, by norm_num⟩
  have ha : (o a : ℝ) = 0 := congrArg Subtype.val (o.apply_symm_apply _)
  refine ⟨(Homeomorph.addRight a).trans o.toHomeomorph, fun t ↦ ?_⟩
  show (0 < (o (t + a) : ℝ) ↔ _) ∧ ((o (t + a) : ℝ) = 0 ↔ _)
  have hlt : (0 < (o (t + a) : ℝ) ↔ o a < o (t + a)) ∧ ((o (t + a) : ℝ) = 0 ↔ o (t + a) = o a) :=
    ⟨by rw [← Subtype.coe_lt_coe, ha], by rw [← Subtype.coe_inj, ha]⟩
  exact ⟨hlt.1.trans (o.lt_iff_lt.trans (lt_add_iff_pos_left a)),
    hlt.2.trans (o.injective.eq_iff.trans add_eq_right)⟩

/-- Two numbers with the same zero and positive places have the same negative ones. -/
theorem neg_iff_of_signs {a b : ℝ} (hpos : 0 < a ↔ 0 < b) (hzero : a = 0 ↔ b = 0) :
    a < 0 ↔ b < 0 := by
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, hpos, eq_comm (a := (0 : ℝ)),
    eq_comm (a := (0 : ℝ)), hzero]

variable [FiniteDimensional ℝ E]

/-- A sphere level has a bicollar, as thin as wanted, on which the sign of the function is that
of the height. -/
theorem exists_bicollar (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    {j : (Fin 3 → ℝ) → E} (hjc : ContinuousOn j (sphere 0 1))
    (hj : BijOn j (sphere 0 1) (levelSet K P)) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ c : sphere (0 : Fin 3 → ℝ) 1 × ℝ → K.space, IsOpenEmbedding c ∧
      (∀ u, (c (u, 0) : E) = j u) ∧
      ∀ q, (0 < vertexMap K P (c q) ↔ 0 < q.2) ∧ (vertexMap K P (c q) = 0 ↔ q.2 = 0) ∧
        |vertexMap K P (c q)| < η₁ := by
  obtain ⟨η₀, hη₀, hle₀⟩ := exists_le_abs_of_ne_zero hK hP
  set η := min η₀ η₁ with hηdef
  have hη : 0 < η := lt_min hη₀ hη₁
  have hle : ∀ s ∈ K.faces, ∀ w ∈ s, η ≤ |P w| := fun s hs w hw ↦
    (min_le_left _ _).trans (hle₀ s hs w hw)
  obtain ⟨σ, hσpos⟩ := exists_squash
  have hσ0 : ((σ 0 : Ioo (-1 : ℝ) 1) : ℝ) = 0 := (hσpos 0).2.2 rfl
  have hlt : ∀ t : Ioo (-1 : ℝ) 1, |η * t.1| < η := fun t ↦ by
    rw [abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (abs_lt.2 t.2)
  have h0 : ∀ {y}, y ∈ levelSet K P → |vertexMap K P y| < η := fun hy ↦ by simpa [hy.2] using hη
  have hflow := continuousOn_levelFlow hle hK
  have hf : Continuous fun y : K.space ↦ vertexMap K P y :=
    (isPiecewiseAffineOn_vertexMap hK P).1.comp_continuous continuous_subtype_val fun y ↦ y.2
  let band : Set K.space := {y | |vertexMap K P y| < η}
  let slide : levelSet K P × Ioo (-1 : ℝ) 1 → band := fun q ↦ ⟨⟨levelFlow K P q.1.1 (η * q.2.1),
        levelFlow_mem hle q.1.2.1 (h0 q.1.2) (hlt q.2)⟩, by
        show |vertexMap K P (levelFlow K P q.1.1 (η * q.2.1))| < η
        rw [(levelFlow_spec hle q.1.2.1 (h0 q.1.2) (hlt q.2)).2.1]
        exact hlt q.2⟩
  let back : band → levelSet K P × Ioo (-1 : ℝ) 1 := fun x ↦ (⟨levelFlow K P x.1.1 0,
      levelFlow_mem hle x.1.2 x.2 (by simpa using hη),
      (levelFlow_spec hle x.1.2 x.2 (by simpa using hη)).2.1⟩,
    ⟨vertexMap K P x.1.1 / η, by
      rw [mem_Ioo, lt_div_iff₀ hη, div_lt_iff₀ hη, one_mul, neg_one_mul]
      exact abs_lt.1 x.2⟩)
  let e : levelSet K P × Ioo (-1 : ℝ) 1 ≃ₜ band :=
    { toFun := slide
      invFun := back
      left_inv := fun q ↦ by
        have hv := (levelFlow_spec hle q.1.2.1 (h0 q.1.2) (hlt q.2)).2.1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show levelFlow K P (levelFlow K P q.1.1 (η * q.2.1)) 0 = q.1.1
          rw [levelFlow_levelFlow hle q.1.2.1 (h0 q.1.2) (hlt q.2), ← q.1.2.2, levelFlow_self]
        · show vertexMap K P (levelFlow K P q.1.1 (η * q.2.1)) / η = q.2.1
          rw [hv, mul_div_cancel_left₀ _ hη.ne']
      right_inv := fun x ↦ Subtype.ext <| Subtype.ext <| by
        show levelFlow K P (levelFlow K P x.1.1 0) (η * (vertexMap K P x.1.1 / η)) = x.1.1
        rw [levelFlow_levelFlow hle x.1.2 x.2 (by simpa using hη), mul_div_cancel₀ _ hη.ne',
          levelFlow_self]
      continuous_toFun := ((hflow.comp_continuous
        (f := fun q : levelSet K P × Ioo (-1 : ℝ) 1 ↦ (q.1.1, η * q.2.1)) (by fun_prop)
        fun q ↦ ⟨⟨q.1.2.1, h0 q.1.2⟩, trivial⟩).subtype_mk _).subtype_mk _
      continuous_invFun := ((hflow.comp_continuous (f := fun x : band ↦ (x.1.1, (0 : ℝ)))
        (by fun_prop) fun x ↦ ⟨⟨x.1.2, x.2⟩, trivial⟩).subtype_mk _).prodMk
        (((hf.comp continuous_subtype_val).div_const η).subtype_mk _) }
  have : CompactSpace (sphere (0 : Fin 3 → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let je : sphere (0 : Fin 3 → ℝ) 1 ≃ levelSet K P := hj.equiv j
  let jh : sphere (0 : Fin 3 → ℝ) 1 ≃ₜ levelSet K P :=
    Continuous.homeoOfEquivCompactToT2 (f := je)
      ((hjc.comp_continuous continuous_subtype_val fun u ↦ u.2).subtype_mk _)
  let ψ : sphere (0 : Fin 3 → ℝ) 1 × ℝ ≃ₜ band := (jh.prodCongr σ).trans e
  refine ⟨fun q ↦ (ψ q).1, (isOpen_lt hf.abs continuous_const).isOpenEmbedding_subtypeVal.comp
    ψ.isOpenEmbedding, fun u ↦ ?_, fun q ↦ ?_⟩
  · show levelFlow K P (jh u).1 (η * ((σ 0 : Ioo (-1 : ℝ) 1) : ℝ)) = j u
    rw [hσ0, mul_zero, ← (jh u).2.2, levelFlow_self]
    rfl
  · show (0 < vertexMap K P (levelFlow K P (jh q.1).1 (η * (σ q.2).1)) ↔ _) ∧ _
    rw [(levelFlow_spec hle (jh q.1).2.1 (h0 (jh q.1).2) (hlt (σ q.2))).2.1]
    refine ⟨(mul_pos_iff_of_pos_left hη).trans (hσpos q.2).1, ?_⟩
    show (vertexMap K P (levelFlow K P (jh q.1).1 (η * (σ q.2).1)) = 0 ↔ _) ∧
      |vertexMap K P (levelFlow K P (jh q.1).1 (η * (σ q.2).1))| < η₁
    rw [(levelFlow_spec hle (jh q.1).2.1 (h0 (jh q.1).2) (hlt (σ q.2))).2.1]
    refine ⟨by simp [hη.ne', (hσpos q.2).2], ?_⟩
    exact (hlt _).trans_le (min_le_right _ _)

/-- In a connected complex the two sides of a sphere level are connected. -/
theorem isPreconnected_sides (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    (hKc : IsPreconnected K.space) {j : (Fin 3 → ℝ) → E} (hjc : ContinuousOn j (sphere 0 1))
    (hj : BijOn j (sphere 0 1) (levelSet K P)) :
    IsPreconnected {y : K.space | 0 < vertexMap K P y} ∧
      IsPreconnected {y : K.space | vertexMap K P y < 0} := by
  have : PreconnectedSpace K.space := Subtype.preconnectedSpace hKc
  have hrank : 1 < Module.rank ℝ (Fin 3 → ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  have hsph : IsConnected (sphere (0 : Fin 3 → ℝ) 1) := isConnected_sphere hrank 0 zero_le_one
  have : PreconnectedSpace (sphere (0 : Fin 3 → ℝ) 1) :=
    Subtype.preconnectedSpace hsph.isPreconnected
  obtain ⟨u₀, hu₀⟩ := hsph.nonempty
  let F : K.space → ℝ := fun y ↦ vertexMap K P y
  have hF : Continuous F :=
    (isPiecewiseAffineOn_vertexMap hK P).1.comp_continuous continuous_subtype_val fun y ↦ y.2
  obtain ⟨c₀, hc₀, hc₀j, hc₀s⟩ := exists_bicollar hK hP hjc hj one_pos
  have hc₀lt : ∀ q, (F (c₀ q) < 0 ↔ q.2 < 0) := fun q ↦ neg_iff_of_signs (hc₀s q).1 (hc₀s q).2.1
  have hzero : {y | F y = 0} ⊆ range c₀ := fun y hy ↦ by
    obtain ⟨u, hu, huy⟩ := hj.surjOn (show (y : E) ∈ levelSet K P from ⟨y.2, hy⟩)
    exact ⟨(⟨u, hu⟩, 0), Subtype.ext ((hc₀j _).trans huy)⟩
  -- each side of the level is connected
  have hhalf : ∀ (G : K.space → ℝ) (D : Set ℝ), Continuous G →
      {y | G y = 0} = {y | F y = 0} → Convex ℝ D → D.Nonempty →
      (∀ q, 0 < G (c₀ q) ↔ q.2 ∈ D) → IsPreconnected {y | 0 < G y} := by
    intro G D hG hGF hD hDne hGq
    have heq : range c₀ ∩ {y | 0 < G y} = c₀ '' (univ ×ˢ D) := by
      ext y
      constructor
      · rintro ⟨⟨q, rfl⟩, hq⟩
        exact ⟨q, ⟨trivial, (hGq q).1 hq⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_range_self q, (hGq q).2 hq.2⟩
    refine isPreconnected_pos hG hc₀.isOpen_range (hGF ▸ hzero) ?_ ?_
    · rw [heq]
      have : Nonempty (sphere (0 : Fin 3 → ℝ) 1) := ⟨⟨u₀, hu₀⟩⟩
      exact (univ_nonempty.prod hDne).image _
    · rw [heq]
      exact (isPreconnected_univ.prod hD.isPreconnected).image _ hc₀.continuous.continuousOn
  refine ⟨hhalf F (Ioi 0) hF rfl (convex_Ioi 0) nonempty_Ioi fun q ↦ (hc₀s q).1, ?_⟩
  have := hhalf (fun y ↦ -F y) (Iio 0) hF.neg (by simp) (convex_Iio 0) nonempty_Iio
    fun q ↦ neg_pos.trans (hc₀lt q)
  simpa using this

/-- A side of a sphere level which lies in an open copy of three-space, not the whole space, is a
ball with the level as its boundary. -/
theorem exists_ball_nonnegSet (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    (hKc : IsPreconnected K.space) {j : (Fin 3 → ℝ) → E} (hjc : ContinuousOn j (sphere 0 1))
    (hj : BijOn j (sphere 0 1) (levelSet K P)) {i : (Fin 3 → ℝ) → K.space}
    (hi : IsOpenEmbedding i) (hsub : ∀ y : K.space, 0 ≤ vertexMap K P y → y ∈ range i)
    {p : K.space} (hp : p ∉ range i) :
    ∃ f : (Fin 3 → ℝ) → E, ContinuousOn f (closedBall 0 1) ∧
      BijOn f (closedBall 0 1) (nonnegSet K P) ∧ f '' sphere 0 1 = levelSet K P := by
  classical
  have hrank : 1 < Module.rank ℝ (Fin 3 → ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  let F : K.space → ℝ := fun y ↦ vertexMap K P y
  have hF : Continuous F :=
    (isPiecewiseAffineOn_vertexMap hK P).1.comp_continuous continuous_subtype_val fun y ↦ y.2
  obtain ⟨hpos, hneg⟩ := isPreconnected_sides hK hP hKc hjc hj
  have hout : ∀ y, y ∉ range i → F y < 0 := fun y hy ↦ not_le.1 fun h ↦ hy (hsub y h)
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  obtain ⟨z₀, hz₀, hmax⟩ := hi.isOpen_range.isClosed_compl.isCompact.exists_isMaxOn ⟨p, hp⟩
    hF.continuousOn
  obtain ⟨c, hc, hcj, hcs⟩ := exists_bicollar hK hP hjc hj (neg_pos.2 (hout z₀ hz₀))
  have hci : ∀ q, c q ∈ range i := fun q ↦ by
    by_contra hq
    have h1 : F (c q) ≤ F z₀ := hmax hq
    have h2 := (abs_lt.1 (hcs q).2.2).1
    have h3 : F (c q) = vertexMap K P (c q) := rfl
    have h4 : F z₀ = vertexMap K P z₀ := rfl
    linarith
  choose c' hc' using hci
  have hcomp : i ∘ c' = c := funext hc'
  have hc'emb : IsOpenEmbedding c' := IsOpenEmbedding.of_comp c' hi (hcomp ▸ hc)
  obtain ⟨f, hf, hfo, hfs⟩ := Schoenflies.exists_ball_of_bicollar hrank hc'emb
  let g : closedBall (0 : Fin 3 → ℝ) 1 → K.space := i ∘ f
  have hg : IsEmbedding g := hi.isEmbedding.comp hf
  have hgS : g '' {x | ‖(x : Fin 3 → ℝ)‖ = 1} = {y | F y = 0} := by
    rw [image_comp, hfs, ← range_comp]
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      show F (i (c' (s, 0))) = 0
      rw [hc']
      exact (hcs _).2.1.2 rfl
    · intro hy
      obtain ⟨u, hu, huy⟩ := hj.surjOn (show (y : E) ∈ levelSet K P from ⟨y.2, hy⟩)
      exact ⟨⟨u, hu⟩, (hc' _).trans (Subtype.ext ((hcj _).trans huy))⟩
  set U : Set K.space := g '' {x | ‖(x : Fin 3 → ℝ)‖ < 1}
  have hUo : IsOpen U := by
    show IsOpen (i ∘ f '' _)
    rw [image_comp]
    exact hi.isOpenMap _ hfo
  have hball : IsPreconnected {x : closedBall (0 : Fin 3 → ℝ) 1 | ‖(x : Fin 3 → ℝ)‖ < 1} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball (0 : Fin 3 → ℝ) 1).isPreconnected using 1
    ext x
    simpa using fun hx : ‖x‖ < 1 ↦ hx.le
  have hUc : IsPreconnected U := hball.image _ hg.continuous.continuousOn
  have hUne : U.Nonempty := ⟨g ⟨0, by simp⟩, ⟨0, by simp⟩,
    show ‖(0 : Fin 3 → ℝ)‖ < 1 by simp, rfl⟩
  have hU0 : U ⊆ {y | F y < 0} ∪ {y | 0 < F y} := by
    rintro _ ⟨x, hx, rfl⟩
    refine (lt_or_gt_of_ne fun h0 ↦ ?_ : F (g x) < 0 ∨ 0 < F (g x))
    obtain ⟨x', hx', he⟩ := hgS.ge h0
    exact (show ‖(x : Fin 3 → ℝ)‖ < 1 from hx).ne (hg.injective he ▸ hx')
  have hUp : p ∉ U := fun hp' ↦ by
    obtain ⟨x, -, hx⟩ := hp'
    exact hp ⟨f x, hx⟩
  have hall : range g = U ∪ {y | F y = 0} := by
    rw [← hgS, ← image_union, ← image_univ]
    congr 1
    exact (eq_univ_of_forall fun x ↦ (mem_closedBall_zero_iff.1 x.2).lt_or_eq).symm
  have : CompactSpace (closedBall (0 : Fin 3 → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hclosed : IsClosed (U ∪ {y | F y = 0}) :=
    hall ▸ (isCompact_range hg.continuous).isClosed
  have hfull : ∀ {S : Set K.space}, IsPreconnected S → (∀ y ∈ S, F y ≠ 0) → (S ∩ U).Nonempty →
      S ⊆ U := fun {S} hS hS0 hSU ↦
    ((isPreconnected_iff_subset_of_disjoint.1 hS U (U ∪ {y | F y = 0})ᶜ hUo hclosed.isOpen_compl
      (fun y hy ↦ or_iff_not_imp_left.2 fun hyU ↦ by simp [hyU, hS0 y hy])
      (by ext y; simp +contextual)).resolve_right fun hsub ↦ by
        obtain ⟨y, hyS, hyU⟩ := hSU
        exact hsub hyS (.inl hyU))
  have hUpos : U = {y | 0 < F y} := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hUc _ _ (isOpen_lt hF continuous_const)
      (isOpen_lt continuous_const hF) hU0
      (by ext y; simpa using fun _ hy ↦ le_of_lt hy) with hU | hU
    · obtain ⟨y, hy⟩ := hUne
      exact absurd (hfull hneg (fun z hz ↦ ne_of_lt hz) ⟨y, hU hy, hy⟩ (hout p hp)) hUp
    · obtain ⟨y, hy⟩ := hUne
      exact hU.antisymm (hfull hpos (fun z hz ↦ ne_of_gt hz) ⟨y, hU hy, hy⟩)
  let G : (Fin 3 → ℝ) → E := fun x ↦
    if hx : x ∈ closedBall (0 : Fin 3 → ℝ) 1 then (g ⟨x, hx⟩ : E) else 0
  have hG : ∀ x (hx : x ∈ closedBall (0 : Fin 3 → ℝ) 1), G x = g ⟨x, hx⟩ := fun x hx ↦ dif_pos hx
  refine ⟨G,
    ?_, ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp hg.continuous).congr fun x ↦ ?_
    simp only [Function.comp_apply, domRestrict_apply, hG _ x.2]
  · rw [hG x hx]
    refine ⟨(g ⟨x, hx⟩).2, ?_⟩
    rcases hall.le (mem_range_self ⟨x, hx⟩) with h | h
    · exact (hUpos.le h).le
    · exact h.ge
  · rw [hG x hx, hG y hy] at hxy
    exact congrArg Subtype.val (hg.injective (Subtype.ext hxy))
  · obtain ⟨x, hx⟩ : (⟨y, hy.1⟩ : K.space) ∈ range g := by
      rw [hall, hUpos]
      exact (lt_or_eq_of_le hy.2).imp id Eq.symm
    exact ⟨x, x.2, by rw [hG _ x.2]; exact congrArg Subtype.val hx⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ closedBall (0 : Fin 3 → ℝ) 1 := sphere_subset_closedBall hx
      rw [hG x hx']
      exact ⟨(g ⟨x, hx'⟩).2, hgS.le (mem_image_of_mem g (mem_sphere_zero_iff_norm.1 hx))⟩
    · intro hy
      obtain ⟨x, hx, he⟩ := hgS.ge (show (⟨y, hy.1⟩ : K.space) ∈ {y | F y = 0} from hy.2)
      exact ⟨x, mem_sphere_zero_iff_norm.2 hx, by
        rw [hG _ x.2]; exact congrArg Subtype.val he⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The boundary of a ball goes homeomorphically onto its image. -/
theorem exists_rim_homeomorph {D : Type*} [NormedAddCommGroup D] [ProperSpace D] {k : D → E}
    (hk : ContinuousOn k (closedBall 0 1)) (ik : InjOn k (closedBall 0 1)) :
    ∃ r : sphere (0 : D) 1 ≃ₜ ↥(k '' sphere 0 1), ∀ x, (r x : E) = k x := by
  have : CompactSpace (sphere (0 : D) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := (ik.mono sphere_subset_closedBall).bijOn_image.equiv k)
    (((hk.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val
      fun x ↦ x.2).subtype_mk _), fun _ ↦ rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Spaces made of two balls meeting in their common boundary are homeomorphic. -/
theorem nonempty_homeomorph_two_balls {F : Type*} [NormedAddCommGroup F]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    {f₁ f₂ : D → E} {g₁ g₂ : D → F}
    (hf₁ : ContinuousOn f₁ (closedBall 0 1)) (hf₂ : ContinuousOn f₂ (closedBall 0 1))
    (hg₁ : ContinuousOn g₁ (closedBall 0 1)) (hg₂ : ContinuousOn g₂ (closedBall 0 1))
    (if₁ : InjOn f₁ (closedBall 0 1)) (if₂ : InjOn f₂ (closedBall 0 1))
    (ig₁ : InjOn g₁ (closedBall 0 1)) (ig₂ : InjOn g₂ (closedBall 0 1))
    (hfS : f₁ '' sphere 0 1 = f₂ '' sphere 0 1) (hgS : g₁ '' sphere 0 1 = g₂ '' sphere 0 1)
    (hfI : f₁ '' closedBall 0 1 ∩ f₂ '' closedBall 0 1 ⊆ f₁ '' sphere 0 1)
    (hgI : g₁ '' closedBall 0 1 ∩ g₂ '' closedBall 0 1 ⊆ g₁ '' sphere 0 1) :
    Nonempty (↥(f₁ '' closedBall 0 1 ∪ f₂ '' closedBall 0 1) ≃ₜ
      ↥(g₁ '' closedBall 0 1 ∪ g₂ '' closedBall 0 1)) := by
  classical
  have hD := isCompact_closedBall (0 : D) 1
  have hS := isCompact_sphere (0 : D) 1
  have hsub := sphere_subset_closedBall (x := (0 : D)) (ε := 1)
  have : CompactSpace (sphere (0 : D) 1) := isCompact_iff_compactSpace.1 hS
  obtain ⟨rf₁, hrf₁⟩ := exists_rim_homeomorph hf₁ if₁
  obtain ⟨rf₂, hrf₂⟩ := exists_rim_homeomorph hf₂ if₂
  obtain ⟨rg₁, hrg₁⟩ := exists_rim_homeomorph hg₁ ig₁
  obtain ⟨rg₂, hrg₂⟩ := exists_rim_homeomorph hg₂ ig₂
  let φ := ((rf₂.trans (Homeomorph.setCongr hfS.symm)).trans rf₁.symm).trans
    ((rg₁.trans (Homeomorph.setCongr hgS)).trans rg₂.symm)
  have hφ : ∀ x y : sphere (0 : D) 1, f₁ x = f₂ y → g₂ (φ y) = g₁ x := fun x y hxy ↦ by
    have h1 : rf₁.symm (Homeomorph.setCongr hfS.symm (rf₂ y)) = x :=
      rf₁.symm_apply_eq.2 (Subtype.ext (by rw [hrf₁, hxy]; exact hrf₂ y))
    show g₂ (rg₂.symm (Homeomorph.setCongr hgS
      (rg₁ (rf₁.symm (Homeomorph.setCongr hfS.symm (rf₂ y)))))) = g₁ x
    rw [h1, ← hrg₂, Homeomorph.apply_symm_apply]
    exact hrg₁ x
  let R := radialHomeomorph φ
  have hRD : ∀ {x}, x ∈ closedBall (0 : D) 1 → R x ∈ closedBall (0 : D) 1 := fun {x} hx ↦ by
    rw [mem_closedBall_zero_iff, norm_radialHomeomorph]
    exact mem_closedBall_zero_iff.1 hx
  let k : E → F := fun y ↦ if y ∈ f₁ '' closedBall 0 1 then
    g₁ (Function.invFunOn f₁ (closedBall 0 1) y)
    else g₂ (R (Function.invFunOn f₂ (closedBall 0 1) y))
  have hk₁ : ∀ {x}, x ∈ closedBall (0 : D) 1 → k (f₁ x) = g₁ x := fun {x} hx ↦ by
    simp only [k, if_pos (mem_image_of_mem f₁ hx)]
    rw [if₁.leftInvOn_invFunOn hx]
  have hk₂ : ∀ {x}, x ∈ closedBall (0 : D) 1 → k (f₂ x) = g₂ (R x) := fun {x} hx ↦ by
    by_cases h : f₂ x ∈ f₁ '' closedBall 0 1
    · obtain ⟨z, hz, hzx⟩ := hfI ⟨h, mem_image_of_mem f₂ hx⟩
      obtain ⟨w, hw, hwx⟩ := hfS.le (mem_image_of_mem f₁ hz)
      obtain rfl : w = x := if₂ (hsub hw) hx (hwx.trans hzx)
      rw [← hzx, hk₁ (hsub hz), radialHomeomorph_coe φ ⟨w, hw⟩,
        hφ ⟨z, hz⟩ ⟨w, hw⟩ hzx]
    · simp only [k, if_neg h]
      rw [if₂.leftInvOn_invFunOn hx]
  have hkc : ContinuousOn k (f₁ '' closedBall 0 1 ∪ f₂ '' closedBall 0 1) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hD.image_of_continuousOn hf₁).isClosed
      (hD.image_of_continuousOn hf₂).isClosed
    · refine ((hg₁.comp (continuousOn_of_leftInvOn hD hf₁ if₁.leftInvOn_invFunOn) ?_)).congr ?_
      · rintro _ ⟨x, hx, rfl⟩
        rwa [if₁.leftInvOn_invFunOn hx]
      · rintro _ ⟨x, hx, rfl⟩
        rw [hk₁ hx, Function.comp_apply, if₁.leftInvOn_invFunOn hx]
    · refine ((hg₂.comp R.continuous.continuousOn fun x hx ↦ hRD hx).comp
        (continuousOn_of_leftInvOn hD hf₂ if₂.leftInvOn_invFunOn) ?_).congr ?_
      · rintro _ ⟨x, hx, rfl⟩
        rwa [if₂.leftInvOn_invFunOn hx]
      · rintro _ ⟨x, hx, rfl⟩
        rw [hk₂ hx, Function.comp_apply, Function.comp_apply, if₂.leftInvOn_invFunOn hx]
  have cross : ∀ {x y}, x ∈ closedBall (0 : D) 1 → y ∈ closedBall (0 : D) 1 →
      g₁ x = g₂ (R y) → f₁ x = f₂ y := fun {x y} hx hy hxy ↦ by
    obtain ⟨z, hz, hzx⟩ := hgI ⟨mem_image_of_mem g₁ hx, hxy ▸ mem_image_of_mem g₂ (hRD hy)⟩
    obtain rfl := ig₁ (hsub hz) hx hzx
    obtain ⟨w, hw, hwz⟩ := hfS.le (mem_image_of_mem f₁ hz)
    have := hk₂ (hsub hw)
    rw [hwz, hk₁ hx, hxy] at this
    rw [← R.injective (ig₂ (hRD (hsub hw)) (hRD hy) this.symm), hwz]
  have hbij : BijOn k (f₁ '' closedBall 0 1 ∪ f₂ '' closedBall 0 1)
      (g₁ '' closedBall 0 1 ∪ g₂ '' closedBall 0 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [.inl ⟨x, hx, (hk₁ hx).symm⟩, .inr ⟨R x, hRD hx, (hk₂ hx).symm⟩]
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) he
      · rw [hk₁ hx, hk₁ hy] at he
        rw [ig₁ hx hy he]
      · rw [hk₁ hx, hk₂ hy] at he
        exact cross hx hy he
      · rw [hk₂ hx, hk₁ hy] at he
        exact (cross hy hx he.symm).symm
      · rw [hk₂ hx, hk₂ hy] at he
        rw [R.injective (ig₂ (hRD hx) (hRD hy) he)]
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨f₁ x, .inl (mem_image_of_mem f₁ hx), hk₁ hx⟩
      · have hx' : R.symm x ∈ closedBall (0 : D) 1 := by
          rw [mem_closedBall_zero_iff, ← norm_radialHomeomorph φ, R.apply_symm_apply]
          exact mem_closedBall_zero_iff.1 hx
        exact ⟨f₂ (R.symm x), .inr (mem_image_of_mem f₂ hx'),
          (hk₂ hx').trans (by rw [R.apply_symm_apply])⟩
  have : CompactSpace ↥(f₁ '' closedBall 0 1 ∪ f₂ '' closedBall 0 1) := isCompact_iff_compactSpace.1
    ((hD.image_of_continuousOn hf₁).union (hD.image_of_continuousOn hf₂))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv k)
    ((hkc.comp_continuous continuous_subtype_val fun y ↦ y.2).subtype_mk _)⟩

end Canon.Ends

/-
The Heegaard splitting of a double covering branched along bridge data.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Model
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Sides
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Tangle
import Canon.Lemmas.BranchedCover.Connected
import Canon.Lemmas.BranchedCover.DenseExtension
import Canon.Lemmas.BranchedCover.UniqueSimplyConnected
import Canon.Manifold.Models.ClosedBallDouble
import Canon.Manifold3.Heegaard
import Mathlib.Analysis.Convex.Contractible

/-!
# The Heegaard splitting of the covering of bridge data

A double covering of the 3-sphere branched along the link of bridge data is compared, over each
hemisphere, with the model covering of the ball: over the open ball the two coverings are equal
by uniqueness, and this extends to the closed ball.  So the preimages of the two hemispheres are
handlebodies, glued along the preimage of the equator.

## Main statements

* `BranchedCover.BridgeModel.exists_homeomorph_handlebody_of_ball`: a covering over a ball.
* `BranchedCover.BridgeModel.BridgeData.isHeegaardSplitting`: the splitting.
-/

open Set Metric Topology Manifold Manifold3

noncomputable section

namespace BranchedCover.BridgeModel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Over an open ball whose branch set is the image of the axis, a double branched covering is
the model. -/
theorem exists_homeomorph_over_openBall {g : ℕ} {π : Y → X} {B : Set X}
    (hπ : IsDoubleBranchedCover π B) {j : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → X}
    (hj : IsOpenEmbedding j) (F : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hU : F ⁻¹' ball 0 1 = openBody g) (hB : ∀ v, j v ∈ B ↔ v.val ∈ F '' {q | q.1 = 0}) :
    ∃ ψ : π ⁻¹' range j ≃ₜ (fun q : ℂ × ℝ => F (q.1 ^ 2, q.2)) ⁻¹' ball 0 1,
      ∀ z, j ((ball 0 1).restrictPreimage (fun q : ℂ × ℝ => F (q.1 ^ 2, q.2)) (ψ z)) = π z := by
  set S : Set (EuclideanSpace ℝ (Fin 3)) := F '' {q | q.1 = 0} with hS
  have hdP : IsDoubleBranchedCover (fun q : ℂ × ℝ => F (q.1 ^ 2, q.2)) S :=
    isDoubleBranchedCover_homeomorph_comp isDoubleBranchedCover_sq F
  let J : range j ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := hj.isEmbedding.toHomeomorph.symm
  have hjJ : ∀ w : range j, j (J w) = w := fun w =>
    congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply w)
  let BU : Set (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.val ⁻¹' S
  have hq : IsDoubleBranchedCover (J ∘ (range j).restrictPreimage π) BU := by
    have h := isDoubleBranchedCover_homeomorph_comp
      (isDoubleBranchedCover_restrictPreimage_of_isOpen hπ hj.isOpen_range) J
    have hset : J '' (Subtype.val ⁻¹' B) = BU := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hB _).1 (show j (J w) ∈ B from (hjJ w).symm ▸ hw)
      · intro hv
        exact ⟨⟨j v, mem_range_self v⟩, (hB _).2 hv,
          hj.isEmbedding.toHomeomorph.symm_apply_apply v⟩
    exact hset ▸ h
  have hq₀ : IsDoubleBranchedCover
      ((ball 0 1).restrictPreimage fun q : ℂ × ℝ => F (q.1 ^ 2, q.2)) BU :=
    isDoubleBranchedCover_restrictPreimage_of_isOpen hdP isOpen_ball
  obtain ⟨hconn, c, hc⟩ := exists_flatCharts_ball F hU
  have hBU : BU.Nonempty := by
    have h : F (0, (((leftEnd g 0 + rightEnd g 0) / 2 : ℝ))) ∈
        ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [← mem_preimage, hU]
      exact (axis_mem_body_iff g _).2.2 ⟨0, by linarith [leftEnd_lt_rightEnd g 0],
        by linarith [leftEnd_lt_rightEnd g 0]⟩
    exact ⟨⟨_, h⟩, _, rfl, rfl⟩
  have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.2 one_pos)
  have : PathConnectedSpace ↥BUᶜ := by
    rw [← isPathConnected_iff_pathConnectedSpace, IsInducing.subtypeVal.isPathConnected_iff]
    convert hconn using 1
    rw [← preimage_compl, image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
    rfl
  have : LocallyPathConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥BUᶜ :=
    (isClosed_of_isDoubleBranchedCover hq₀).isOpen_compl.locallyPathConnectedSpace
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_finite_flatCharts hq hq₀ hBU c hc
  exact ⟨ψ, fun z => (congrArg j (hψ z)).trans (hjJ _)⟩

/-- The open ball is dense in the closed one and meets small balls in connected sets. -/
theorem dense_and_preconnected_interior_closedBall :
    Dense {x : ClosedBall 3 | ‖x.val‖ < 1} ∧ ∀ x : ClosedBall 3, ∀ N ∈ 𝓝 x,
      ∃ W ∈ 𝓝 x, W ⊆ N ∧ IsPreconnected (W ∩ {x : ClosedBall 3 | ‖x.val‖ < 1}) := by
  refine ⟨fun x => ?_, fun x N hN => ?_⟩
  · rw [ClosedBall.isEmbedding_val.closure_eq_preimage_closure_image, mem_preimage,
      show ClosedBall.val '' {x : ClosedBall 3 | ‖x.val‖ < 1} = ball 0 1 from ?_,
      closure_ball _ one_ne_zero]
    · exact x.2
    · ext v
      exact ⟨fun ⟨y, hy, h⟩ => h ▸ mem_ball_zero_iff.2 hy,
        fun hv => ⟨ClosedBall.mk v (mem_ball_zero_iff.1 hv).le, mem_ball_zero_iff.1 hv, rfl⟩⟩
  · rw [ClosedBall.isEmbedding_val.nhds_eq_comap, Filter.mem_comap] at hN
    obtain ⟨V, hV, hVN⟩ := hN
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨ClosedBall.val ⁻¹' ball x.val r,
      ClosedBall.continuous_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr),
      fun y hy => hVN (hrV hy), ?_⟩
    rw [← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image]
    convert ((convex_ball x.val r).inter (convex_ball 0 1)).isPreconnected using 1
    ext v
    exact ⟨fun ⟨y, ⟨hy, hy'⟩, h⟩ => h ▸ ⟨hy, mem_ball_zero_iff.2 hy'⟩,
      fun ⟨hv, hv'⟩ => ⟨ClosedBall.mk v (mem_ball_zero_iff.1 hv').le,
        ⟨hv, mem_ball_zero_iff.1 hv'⟩, rfl⟩⟩

/-- Over a closed ball whose branch set is the image of the axis, a double branched covering is
the model. -/
theorem exists_homeomorph_over_closedBall [T2Space X] [T2Space Y] [CompactSpace Y] {g : ℕ}
    {π : Y → X} {B : Set X} (hπ : IsDoubleBranchedCover π B) {ι : ClosedBall 3 → X}
    (hι : IsClosedEmbedding ι) (ho : IsOpen (ι '' {x | ‖x.val‖ < 1}))
    (F : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hK : F ⁻¹' closedBall 0 1 = body g)
    (hU : F ⁻¹' ball 0 1 = openBody g) (hB : ∀ x, ι x ∈ B ↔ x.val ∈ F '' {q | q.1 = 0}) :
    ∃ Φ : π ⁻¹' range ι ≃ₜ (fun q : ℂ × ℝ => F (q.1 ^ 2, q.2)) ⁻¹' closedBall 0 1,
      ∀ y, ∃ x, x.val = F ((Φ y).1.1 ^ 2, (Φ y).1.2) ∧ ι x = π y := by
  set P : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => F (q.1 ^ 2, q.2) with hP
  have hdP : IsDoubleBranchedCover P (F '' {q | q.1 = 0}) :=
    isDoubleBranchedCover_homeomorph_comp isDoubleBranchedCover_sq F
  -- the two coverings of the closed ball
  let T : range ι ≃ₜ ClosedBall 3 := hι.isEmbedding.toHomeomorph.symm
  let p : π ⁻¹' range ι → ClosedBall 3 := T ∘ (range ι).restrictPreimage π
  let p₀ : P ⁻¹' closedBall 0 1 → ClosedBall 3 := fun q =>
    ClosedBall.mk (P q.1) (mem_closedBall_zero_iff.1 q.2)
  have hιp : ∀ y, ι (p y) = π y := fun y =>
    congrArg Subtype.val (hι.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hp : Continuous p :=
    T.continuous.comp (continuous_of_isDoubleBranchedCover hπ).restrictPreimage
  have hPc : Continuous P := F.continuous.comp continuous_sqModel
  have hp₀ : Continuous p₀ := ClosedBall.isEmbedding_val.continuous_iff.2
    (hPc.comp continuous_subtype_val)
  have hπs : Function.Surjective π := fun x => by
    by_cases hx : x ∈ B
    · exact (existsUnique_of_mem hπ hx).exists
    · obtain ⟨-, U, hxU, -, -, H, hH⟩ := hπ.1 x hx
      exact ⟨(H.symm (⟨x, hxU⟩, 0) : Y), by rw [← hH, H.apply_symm_apply]⟩
  have hps : Function.Surjective p := fun x => by
    obtain ⟨y, hy⟩ := hπs (ι x)
    exact ⟨⟨y, x, hy.symm⟩, hι.injective ((hιp _).trans hy)⟩
  have hp₀s : Function.Surjective p₀ := fun x => by
    obtain ⟨q, hq⟩ := (F.surjective.comp sqModel_surjective) x.val
    have hq' : P q = x.val := hq
    exact ⟨⟨q, show P q ∈ closedBall 0 1 from hq'.symm ▸ x.2⟩, ClosedBall.ext hq'⟩
  let BK : Set (ClosedBall 3) := {x | x.val ∈ F '' {q | q.1 = 0}}
  have hev : ∀ x ∉ BK, IsEvenlyCovered p x (Fin 2) := fun x hx => by
    have h := ((hπ.1 (ι x) (mt (hB x).1 hx)).restrictPreimage (s := range ι)
      (mem_range_self x)).homeomorph_comp T
    rwa [show T ⟨ι x, mem_range_self x⟩ = x from
      hι.isEmbedding.toHomeomorph.symm_apply_apply x] at h
  have hev₀ : ∀ x ∉ BK, IsEvenlyCovered p₀ x (Fin 2) := fun x hx =>
    (hdP.1 x.val hx).restrictPreimage (s := closedBall 0 1) x.2
  have hfib : ∀ x ∈ BK, (p ⁻¹' {x}).Subsingleton := fun x hx a ha b hb => by
    refine Subtype.ext ((existsUnique_of_mem hπ ((hB x).2 hx)).unique ?_ ?_)
    · rw [← hιp, show p a = x from ha]
    · rw [← hιp, show p b = x from hb]
  have hfib₀ : ∀ x ∈ BK, (p₀ ⁻¹' {x}).Subsingleton := fun x hx a ha b hb =>
    Subtype.ext ((existsUnique_of_mem hdP hx).unique (congrArg Subtype.val ha)
      (congrArg Subtype.val hb))
  -- over the open ball
  let O : Set (ClosedBall 3) := {x | ‖x.val‖ < 1}
  let j : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → X :=
    ι ∘ fun v => ClosedBall.mk v.1 (mem_ball_zero_iff.1 v.2).le
  have hjO : range j = ι '' O := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact mem_image_of_mem ι (show ‖v.1‖ < 1 from mem_ball_zero_iff.1 v.2)
    · rintro ⟨x, hx, rfl⟩
      have hx' : x.val ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_ball_zero_iff.2 hx
      exact ⟨⟨x.val, hx'⟩, congrArg ι (ClosedBall.ext rfl)⟩
  have hi : IsEmbedding fun v : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ClosedBall.mk v.1 (mem_ball_zero_iff.1 v.2).le :=
    IsEmbedding.of_comp (ClosedBall.isEmbedding_val.continuous_iff.2 continuous_subtype_val)
      ClosedBall.continuous_val IsEmbedding.subtypeVal
  have hj : IsOpenEmbedding j := ⟨hι.isEmbedding.comp hi, hjO ▸ ho⟩
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_over_openBall hπ hj F hU fun v => hB _
  have hmem : ∀ y : π ⁻¹' range j, y.1 ∈ π ⁻¹' range ι := fun y => range_comp_subset_range _ ι y.2
  have hmemO : ∀ y : π ⁻¹' range j, (⟨y.1, hmem y⟩ : π ⁻¹' range ι) ∈ p ⁻¹' O := fun y => by
    obtain ⟨x, hx, e⟩ := hjO.subset y.2
    show p _ ∈ O
    rw [hι.injective ((hιp _).trans e.symm)]
    exact hx
  have hmemj : ∀ y : p ⁻¹' O, y.1.1 ∈ π ⁻¹' range j := fun y => by
    rw [mem_preimage, hjO, ← hιp y.1]
    exact mem_image_of_mem ι y.2
  let a : (p ⁻¹' O) ≃ₜ (π ⁻¹' range j) :=
    { toFun := fun y => ⟨y.1.1, hmemj y⟩
      invFun := fun y => ⟨⟨y.1, hmem y⟩, hmemO y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hmemj
      continuous_invFun := (continuous_subtype_val.subtype_mk hmem).subtype_mk hmemO }
  have hball : ∀ y : P ⁻¹' ball 0 1, y.1 ∈ P ⁻¹' closedBall 0 1 := fun y =>
    ball_subset_closedBall (α := EuclideanSpace ℝ (Fin 3)) y.2
  have hballO : ∀ y : P ⁻¹' ball 0 1, (⟨y.1, hball y⟩ : P ⁻¹' closedBall 0 1) ∈ p₀ ⁻¹' O :=
    fun y => mem_ball_zero_iff.1 y.2
  let b : (P ⁻¹' ball 0 1) ≃ₜ (p₀ ⁻¹' O) :=
    { toFun := fun y => ⟨⟨y.1, hball y⟩, hballO y⟩
      invFun := fun y => ⟨y.1.1, mem_ball_zero_iff.2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk hball).subtype_mk hballO
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hφ : ∀ z, p₀ ((a.trans (ψ.trans b)) z) = p z := fun z =>
    hι.injective (((hψ (a z))).trans (hιp z.1).symm)
  have hrc : IsClosed (π ⁻¹' range ι) :=
    hι.isClosed_range.preimage (continuous_of_isDoubleBranchedCover hπ)
  have : CompactSpace (π ⁻¹' range ι) := isCompact_iff_compactSpace.1 hrc.isCompact
  have : CompactSpace (P ⁻¹' closedBall 0 1) := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [show P = F ∘ fun q : ℂ × ℝ => (q.1 ^ 2, q.2) from rfl, preimage_comp, hK]
    exact isProperMap_sqModel.isCompact_preimage (isCompact_body g)
  obtain ⟨hdense, hloc⟩ := dense_and_preconnected_interior_closedBall
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_of_dense hp hp₀ hps hp₀s hdense hev hev₀ hfib hfib₀
    hloc _ hφ
  exact ⟨Φ, fun y => ⟨p₀ (Φ y), rfl, (congrArg ι (hΦ y)).trans (hιp y)⟩⟩

/-- Over a closed ball whose branch set is the image of the axis, a double branched covering is
the standard handlebody, its part over the boundary of the ball being the boundary surface. -/
theorem exists_homeomorph_handlebody_of_ball [T2Space X] [T2Space Y] [CompactSpace Y] {g : ℕ}
    {π : Y → X} {B : Set X} (hπ : IsDoubleBranchedCover π B) {ι : ClosedBall 3 → X}
    (hι : IsClosedEmbedding ι) (ho : IsOpen (ι '' {x | ‖x.val‖ < 1}))
    (F : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hK : F ⁻¹' closedBall 0 1 = body g)
    (hU : F ⁻¹' ball 0 1 = openBody g) (hB : ∀ x, ι x ∈ B ↔ x.val ∈ F '' {q | q.1 = 0}) :
    ∃ e : π ⁻¹' range ι ≃ₜ handlebody g, ∀ y : π ⁻¹' range ι,
      π y ∈ ι '' {x | ‖x.val‖ = 1} ↔ (e y : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_over_closedBall hπ hι ho F hK hU hB
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_handlebody g
  have hbody : (fun q : ℂ × ℝ => F (q.1 ^ 2, q.2)) ⁻¹' closedBall 0 1 =
      (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' body g := by
    rw [← hK]
    rfl
  let E : ((fun q : ℂ × ℝ => F (q.1 ^ 2, q.2)) ⁻¹' closedBall 0 1) ≃ₜ handlebody g :=
    (Θ.image _).trans (Homeomorph.setCongr (by rw [hbody, hΘ]))
  refine ⟨Φ.trans E, fun y => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hΦ y
  rw [← hxy, hι.injective.mem_set_image, mem_ofPred_eq, hx]
  show _ ↔ Θ (Φ y).1 ∈ frontier (handlebody g)
  rw [← hΘ, ← Θ.image_frontier, Θ.injective.mem_set_image,
    ← isOpenMap_sqModel.preimage_frontier_eq_frontier_preimage continuous_sqModel,
    mem_preimage, (isClosed_body g).frontier_eq, interior_body, ← hK, ← hU]
  have h1 := mem_closedBall_zero_iff.1 (Φ y).2
  simp only [mem_sdiff, mem_preimage, mem_closedBall_zero_iff, mem_ball_zero_iff]
  exact ⟨fun h => ⟨h1, fun h' => h'.ne h⟩, fun h => le_antisymm h1 (not_lt.1 h.2)⟩

namespace BridgeData

/-- **The Heegaard splitting.**  The preimages of the two hemispheres in a double covering
branched along the link of bridge data with `g + 1` arcs are handlebodies of genus `g`. -/
theorem isHeegaardSplitting [T2Space Y] {g : ℕ} (D : BridgeData (g + 1))
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : IsDoubleBranchedCover π D.carrier) :
    IsHeegaardSplitting g (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)))
      (π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) := by
  have : CompactSpace Y := compactSpace_of_isDoubleBranchedCover hπ
  -- each open hemisphere is the complement of the other closed one
  have hopen : ∀ ε : ℤˣ, IsOpen (ClosedBall.hemisphere (n := 3) ε '' {x | ‖x.val‖ < 1}) ∧
      range (ClosedBall.hemisphere (n := 3) ε) ∩ range (ClosedBall.hemisphere (n := 3) (-ε)) =
        ClosedBall.hemisphere (n := 3) ε '' {x | ‖x.val‖ = 1} := by
    intro ε
    have hne : ε ≠ -ε := by rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
    refine ⟨?_, ?_⟩
    · convert (ClosedBall.isClosedEmbedding_hemisphere (n := 3) (-ε)).isClosed_range.isOpen_compl
        using 1
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩ ⟨y, hy⟩
        obtain ⟨rfl, h | h⟩ := ClosedBall.hemisphere_eq_iff.1 hy
        · exact hne h.symm
        · exact (ne_of_lt hx) h
      · intro hz
        have hzu : z ∈ range (ClosedBall.hemisphere (n := 3) ε) := by
          have hc := ClosedBall.range_hemisphere_union (n := 3)
          rcases Int.units_eq_one_or ε with rfl | rfl <;>
            rcases (hc.symm ▸ mem_univ z : z ∈ _ ∪ _) with h | h
          exacts [h, absurd h hz, absurd (by simpa using h) hz, h]
        obtain ⟨x, rfl⟩ := hzu
        refine ⟨x, (ClosedBall.norm_val_le x).lt_of_ne fun h => hz ?_, rfl⟩
        exact ⟨x, ClosedBall.hemisphere_eq_iff.2 ⟨rfl, .inr h⟩⟩
    · ext z
      constructor
      · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
        obtain ⟨rfl, h | h⟩ := ClosedBall.hemisphere_eq_iff.1 hy
        · exact absurd h.symm hne
        · exact ⟨_, h, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, ⟨x, ClosedBall.hemisphere_eq_iff.2 ⟨rfl, .inr hx⟩⟩⟩
  obtain ⟨F₁, k₁, u₁, -, -, -, b₁⟩ := D.exists_homeomorph_body_upper
  obtain ⟨F₂, k₂, u₂, -, -, -, b₂⟩ := D.exists_homeomorph_body_lower
  have hax : ∀ (F : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3)), F ⁻¹' closedBall 0 1 = body g →
      ∀ x : ClosedBall 3,
        x.val ∈ F '' ({q | q.1 = 0} ∩ body g) ↔ x.val ∈ F '' {q | q.1 = 0} := fun F hF x =>
    ⟨fun ⟨q, hq, e⟩ => ⟨q, hq.1, e⟩,
      fun ⟨q, hq, e⟩ => ⟨q, ⟨hq, by rw [← hF, mem_preimage, e]; exact x.2⟩, e⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← preimage_union, union_comm, ClosedBall.range_hemisphere_union, preimage_univ]
  · obtain ⟨e, he⟩ := exists_homeomorph_handlebody_of_ball hπ
      (ClosedBall.isClosedEmbedding_hemisphere (n := 3) (-1)) (hopen (-1)).1 F₂ k₂ u₂
      (fun x => by rw [D.hemisphere_neg_one_mem_carrier_iff x, ← b₂, hax F₂ k₂])
    refine ⟨e, fun y => ?_⟩
    rw [← he, ← (hopen (-1)).2, neg_neg]
    exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩
  · obtain ⟨e, he⟩ := exists_homeomorph_handlebody_of_ball hπ
      (ClosedBall.isClosedEmbedding_hemisphere (n := 3) 1) (hopen 1).1 F₁ k₁ u₁
      (fun x => by rw [D.hemisphere_one_mem_carrier_iff x, ← b₁, hax F₁ k₁])
    refine ⟨e, fun y => ?_⟩
    rw [← he, ← (hopen 1).2]
    exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩

end BridgeData

end BranchedCover.BridgeModel

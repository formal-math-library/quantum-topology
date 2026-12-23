import Canon.Lemmas.Checks.TopManifold.BallGluing
import Canon.Lemmas.Manifold.DoubleReflection
import Canon.TopManifold.ConnectedSum.Sanity

/-!
# The connected sum as a gluing of manifolds with removed balls

`Checks.BallGluing.isConnectedSum_iff_exists_homeomorph`: in positive dimension an oriented manifold
is a connected sum of `M` and `N` exactly when it is homeomorphic to `M` minus an open tame ball,
glued to `N` minus an open tame ball along the boundary spheres, where the first ball is embedded
with the given orientation of `ℝⁿ` and the second one with the opposite orientation, and the
homeomorphism preserves the orientations outside the closed balls.
-/

open AlgebraicTopology Set Topology Metric TopManifold DoubleModels

namespace Checks.BallGluing

section Orientation

variable {n : ℕ} {M P : Type} [TopologicalSpace M] [TopologicalSpace P]

/-- Two orientations which an open embedding carries to the same orientation agree. -/
theorem val_eq_val_of_preservesOn [T2Space P] {o o₁ : TopManifold.Orientation n M}
    {o' : TopManifold.Orientation n P} {f : M → P} (hf : IsOpenEmbedding f) {U : Set M}
    (hU : IsOpen U) (h : o.PreservesOn o' f U) (h₁ : o₁.PreservesOn o' f U)
    (x : ↥(manifoldInterior n M)) (hx : (x : M) ∈ U) : (o.toFun x).val = (o₁.toFun x).val := by
  obtain ⟨hm, hc, hi, hα⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 h
  obtain ⟨_, _, _, hβ⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 h₁
  obtain ⟨α, a₁, a₂⟩ := hα ⟨x, hx⟩
  obtain ⟨β, b₁, b₂⟩ := hβ ⟨x, hx⟩
  let F : ↥(manifoldInterior n M) → ↥(manifoldInterior n P) :=
    fun x => ⟨f x, (mem_manifoldInterior_iff_of_isOpenEmbedding hf x.1).2 x.2⟩
  have hF : IsOpenEmbedding F :=
    ((manifoldInterior n P).restrictPreimage_isOpenEmbedding hf).comp (Homeomorph.setCongr
      (Set.ext fun x => (mem_manifoldInterior_iff_of_isOpenEmbedding hf x).symm :
        manifoldInterior n M = f ⁻¹' manifoldInterior n P)).isOpenEmbedding
  have e : α = β := (homologyAlong.bijective_map ℤ _
    (hF.comp (isOpenEmbedding_val_of_isOpen hU)) ⟨x, hx⟩ n).1 (a₂.trans b₂.symm)
  rw [← a₁, ← b₁, e]

/-- The points at which two orientations agree form an open and closed set. -/
theorem isClopen_setOf_val_eq [T2Space M] (o o' : TopManifold.Orientation n M) :
    IsClopen {x | (o.toFun x).val = (o'.toFun x).val} := by
  have hloc : ∀ y : ↥(manifoldInterior n M), ∀ᶠ y' in 𝓝 y,
      ((o.toFun y').val = (o'.toFun y').val ↔ (o.toFun y).val = (o'.toFun y).val) := by
    intro y
    obtain ⟨e, he⟩ := TopManifold.exists_chart_of_orientation o y
    obtain ⟨U₁, hU₁, hy₁, z₁, hz₁⟩ := isLocallyConsistent_orientation o y
    obtain ⟨U₂, hU₂, hy₂, z₂, hz₂⟩ := isLocallyConsistent_orientation o' y
    beta_reduce at hz₁ hz₂
    filter_upwards [homologyAlong.eventually_restrict_eq_iff ℤ e he (hU₁.mem_nhds hy₁)
      (hU₂.mem_nhds hy₂) z₁ z₂, hU₁.mem_nhds hy₁, hU₂.mem_nhds hy₂] with y' hy' h1 h2
    rw [← hz₁ y' h1, ← hz₂ y' h2, ← hz₁ y hy₁, ← hz₂ y hy₂]
    exact hy' h1 h2
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hloc y] with y' hy'
    exact fun h' => hy (hy'.1 h')
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hloc y] with y' hy'
    exact hy'.2 hy

/-- A map which preserves orientation outside the unit ball of a chart preserves it outside the
centre. -/
theorem preservesOn_compl_centre [NeZero n] [T2Space M] [T2Space P]
    {i : EuclideanSpace ℝ (Fin n) → M} (hi : IsOpenEmbedding i) {j : M → P}
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set M).domRestrict j)) {o : TopManifold.Orientation n M}
    {o' : TopManifold.Orientation n P} (h : o.PreservesOn o' j (i '' closedBall 0 1)ᶜ) :
    o.PreservesOn o' j {i 0}ᶜ := by
  have hι : IsOpenEmbedding (Subtype.val : ({i 0}ᶜ : Set M) → M) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hV : IsOpen (i '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall _ _).image hi.continuous).isClosed.isOpen_compl
  obtain ⟨o₁, h₁⟩ := exists_orientation_preservesOn hι o
  obtain ⟨o₂, h₂⟩ := exists_orientation_preservesOn hj o'
  have hout : ∀ x : ↥(manifoldInterior n ({i 0}ᶜ : Set M)), (x.1 : M) ∈ (i '' closedBall 0 1)ᶜ →
      (o₁.toFun x).val = (o₂.toFun x).val :=
    val_eq_val_of_preservesOn hj (hV.preimage continuous_subtype_val)
      (PreservesOn.comp (PreservesOn.mono h₁ (subset_univ _)) h hV fun x hx => hx)
      (PreservesOn.mono h₂ (subset_univ _))
  have hall : ∀ x : ↥(manifoldInterior n ({i 0}ᶜ : Set M)),
      (o₁.toFun x).val = (o₂.toFun x).val := by
    intro x
    by_cases hx : (x.1 : M) ∈ i '' closedBall 0 1
    · obtain ⟨v, hv, hvx⟩ := hx
      have hv0 : v ≠ 0 := fun h0 => x.1.2 (by rw [← hvx, h0]; rfl)
      have hn : ∀ t : ℝ, i (Real.exp t • v) ∈ ({i 0}ᶜ : Set M) := fun t h0 =>
        smul_ne_zero (Real.exp_pos t).ne' hv0 (hi.injective h0)
      let γ : ℝ → ↥(manifoldInterior n ({i 0}ᶜ : Set M)) := fun t => ⟨⟨i (Real.exp t • v), hn t⟩,
        (mem_manifoldInterior_iff_of_isOpenEmbedding hι _).1
          ((mem_manifoldInterior_iff_of_isOpenEmbedding hi _).2
            (by rw [manifoldInterior_euclideanSpace]; trivial))⟩
      have hγ : Continuous γ := ((hi.continuous.comp
        (Real.continuous_exp.smul continuous_const)).subtype_mk _).subtype_mk _
      have hx0 : γ 0 = x := Subtype.ext (Subtype.ext (by simp [γ, hvx]))
      have hT : (γ (1 - Real.log ‖v‖)).1.1 ∈ (i '' closedBall 0 1)ᶜ := by
        rintro ⟨w, hw, hwv⟩
        rw [hi.injective hwv, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp,
          Real.exp_sub, Real.exp_log (norm_pos_iff.2 hv0),
          div_mul_cancel₀ _ (norm_pos_iff.2 hv0).ne'] at hw
        exact absurd (Real.one_lt_exp_iff.2 one_pos) (not_lt.2 hw)
      exact (isPreconnected_range hγ).subset_isClopen (isClopen_setOf_val_eq o₁ o₂)
        ⟨_, mem_range_self _, hout _ hT⟩ ⟨0, hx0⟩
    · exact hout x hx
  obtain rfl := (orientation_eq_iff o₁ o₂).2 hall
  have hne : i (EuclideanSpace.single 0 1) ∈ ({i 0}ᶜ : Set M) := fun h0 => by
    simpa using hi.injective h0
  let g : M → ({i 0}ᶜ : Set M) := Function.extend Subtype.val id fun _ => ⟨_, hne⟩
  have hg : ∀ x : ({i 0}ᶜ : Set M), g x = x := Subtype.val_injective.extend_apply _ _
  have hr : range (Subtype.val : ({i 0}ᶜ : Set M) → M) = {i 0}ᶜ := Subtype.range_coe
  have h₃ := PreservesOn.comp (preservesOn_leftInverse hι h₁ hg) h₂ isOpen_univ (mapsTo_univ _ _)
  rw [hr] at h₃
  exact PreservesOn.congr h₃ fun x hx => congrArg (fun y : ({i 0}ᶜ : Set M) => j y) (hg ⟨x, hx⟩)

/-- The inversion commutes with the reflection. -/
theorem inv_reflect [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    inv (reflect n x) = reflect n (inv x) := by
  rw [← reflection_single_eq_reflect, ← reflection_single_eq_reflect]
  simp [EuclideanGeometry.inversion, dist_zero_right]

/-- The reflection fixes the centre. -/
theorem reflect_zero [NeZero n] : reflect n 0 = 0 := by
  rw [← reflection_single_eq_reflect, map_zero]

/-- Both charts may be composed with the reflection. -/
theorem IsMatched.reflect [NeZero n] {N : Type} [TopologicalSpace N]
    {i₁ : EuclideanSpace ℝ (Fin n) → M} {i₂ : EuclideanSpace ℝ (Fin n) → N} {j₁ : M → P}
    {j₂ : N → P} (h : IsMatched i₁ i₂ j₁ j₂) :
    IsMatched (i₁ ∘ reflect n) (i₂ ∘ reflect n) j₁ j₂ where
  left := h.left.comp (reflectHomeomorph n).isOpenEmbedding
  right := h.right.comp (reflectHomeomorph n).isOpenEmbedding
  fst := by rw [Function.comp_apply, reflect_zero]; exact h.fst
  snd := by rw [Function.comp_apply, reflect_zero]; exact h.snd
  union_eq := by rw [Function.comp_apply, Function.comp_apply, reflect_zero]; exact h.union_eq
  inter_eq := by
    have hs : (reflectHomeomorph n) '' {0}ᶜ = {0}ᶜ := by
      rw [image_compl_eq (reflectHomeomorph n).bijective, image_singleton]
      exact congrArg _ (congrArg _ reflect_zero)
    rw [Function.comp_apply, Function.comp_apply, reflect_zero, image_comp]
    exact h.inter_eq.trans (congrArg (fun s => j₁ '' (i₁ '' s)) hs.symm)
  match_eq x hx := by
    have hx' : DoubleModels.reflect n x ≠ 0 := fun h0 => hx (by
      rw [← reflect_reflect n x, h0, reflect_zero])
    rw [Function.comp_apply, h.match_eq _ hx', inv_reflect]
    rfl

end Orientation

section Sum

variable {n : ℕ} [NeZero n] {M N P : OrientedManifold.{0} n}
  {i₁ : EuclideanSpace ℝ (Fin n) → M.carrier} {i₂ : EuclideanSpace ℝ (Fin n) → N.carrier}
  {j₁ : M.carrier → P.carrier} {j₂ : N.carrier → P.carrier}

/-- If both copies keep their orientations, then one of the charts preserves an orientation of `ℝⁿ`
exactly when the other one preserves the opposite orientation. -/
theorem IsMatched.preservesOn_neg (h : IsMatched i₁ i₂ j₁ j₂)
    (h₁ : M.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ)
    (h₂ : N.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ)
    {o o' : TopManifold.Orientation n (EuclideanSpace ℝ (Fin n))}
    (ho : ∀ x, (o'.toFun x).val = -(o.toFun x).val) (hi : o.PreservesOn M.orientation i₁ univ) :
    o'.PreservesOn N.orientation i₂ univ := by
  have := N.t2Space
  have := M.t2Space
  have := P.t2Space
  obtain ⟨o₂, ho₂⟩ := exists_orientation_preservesOn h.right N.orientation
  rcases orientation_euclideanSpace_eq_or_eq_neg o₂ o' with rfl | hneg
  · exact ho₂
  exfalso
  obtain ⟨oP, hoP⟩ := exists_orientation_neg P.orientation
  have a : o₂.PreservesOn P.orientation (j₂ ∘ i₂) {0}ᶜ :=
    PreservesOn.comp (PreservesOn.mono ho₂ (subset_univ _)) h₂ isOpen_compl_singleton
      fun x hx h0 => hx (h.right.injective h0)
  have b : o.PreservesOn P.orientation (j₁ ∘ i₁) {0}ᶜ :=
    PreservesOn.comp (PreservesOn.mono hi (subset_univ _)) h₁ isOpen_compl_singleton
      fun x hx h0 => hx (h.left.injective h0)
  have c : o'.PreservesOn P.orientation (j₂ ∘ i₂) {0}ᶜ :=
    PreservesOn.congr (PreservesOn.comp (preservesOn_inversion (val_eq_neg_symm ho)) b
      isOpen_compl_singleton fun x hx => inv_ne_zero hx) fun x hx => (h.symm.match_eq x hx).symm
  let x : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    ⟨EuclideanSpace.single 0 1, by rw [manifoldInterior_euclideanSpace]; trivial⟩
  obtain ⟨hy, e⟩ := PreservesOn.val_eq_val a (PreservesOn.neg c (val_eq_neg_symm hneg) hoP)
    isOpen_compl_singleton x (by simp [x])
  obtain ⟨φ, hφ⟩ := TopManifold.exists_chart_of_orientation P.orientation ⟨_, hy⟩
  exact neg_localOrientation_int_ne φ hφ (P.orientation.toFun ⟨_, hy⟩) ((hoP _).symm.trans e.symm)

/-- A connected sum has matched copies whose first chart preserves a given orientation of `ℝⁿ`. -/
theorem exists_isMatched_of_isConnectedSum (h : IsConnectedSum M N P)
    (o : TopManifold.Orientation n (EuclideanSpace ℝ (Fin n))) :
    ∃ (i₁ : EuclideanSpace ℝ (Fin n) → M.carrier) (i₂ : EuclideanSpace ℝ (Fin n) → N.carrier)
      (j₁ : M.carrier → P.carrier) (j₂ : N.carrier → P.carrier), IsMatched i₁ i₂ j₁ j₂ ∧
      M.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ ∧
      N.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ ∧
      o.PreservesOn M.orientation i₁ univ := by
  have := M.t2Space
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨o₁, ho₁⟩ := exists_orientation_preservesOn h1 M.orientation
  rcases orientation_euclideanSpace_eq_or_eq_neg o o₁ with rfl | hneg
  · exact ⟨i₁, i₂, j₁, j₂, ⟨h1, h2, h3, h4, h7, h8, h9⟩, h5, h6, ho₁⟩
  have hr := reflect_zero (n := n)
  refine ⟨i₁ ∘ reflect n, i₂ ∘ reflect n, j₁, j₂, IsMatched.reflect ⟨h1, h2, h3, h4, h7, h8, h9⟩,
    ?_, ?_, PreservesOn.comp (preservesOn_reflect hneg) ho₁ isOpen_univ (mapsTo_univ _ _)⟩
  · rwa [Function.comp_apply, hr]
  · rwa [Function.comp_apply, hr]

/-- Let `o` be an orientation of `ℝⁿ`, `n > 0`, and let `o'` be the opposite one. An oriented
manifold `P` is a connected sum of `M` and `N` exactly when there are open embeddings
`i₁ : ℝⁿ → M`, which preserves `o`, and `i₂ : ℝⁿ → N`, which preserves `o'`, such that `P` is
homeomorphic to `M` minus the open unit ball of `i₁` and `N` minus the open unit ball of `i₂`, glued
along the unit spheres, with the orientations of `M` and `N` outside the closed balls. -/
theorem isConnectedSum_iff_exists_homeomorph
    {o o' : TopManifold.Orientation n (EuclideanSpace ℝ (Fin n))}
    (ho : ∀ x, (o'.toFun x).val = -(o.toFun x).val) :
    IsConnectedSum M N P ↔
      ∃ (i₁ : EuclideanSpace ℝ (Fin n) → M.carrier) (i₂ : EuclideanSpace ℝ (Fin n) → N.carrier),
        IsOpenEmbedding i₁ ∧ IsOpenEmbedding i₂ ∧
        o.PreservesOn M.orientation i₁ univ ∧ o'.PreservesOn N.orientation i₂ univ ∧
        ∃ (e : Glued i₁ i₂ ≃ₜ P.carrier) (j₁ : M.carrier → P.carrier) (j₂ : N.carrier → P.carrier),
          (∀ a, e (Quot.mk _ (.inl a)) = j₁ a) ∧ (∀ b, e (Quot.mk _ (.inr b)) = j₂ b) ∧
          M.orientation.PreservesOn P.orientation j₁ (i₁ '' closedBall 0 1)ᶜ ∧
          N.orientation.PreservesOn P.orientation j₂ (i₂ '' closedBall 0 1)ᶜ := by
  have := M.t2Space
  have := N.t2Space
  have := P.t2Space
  constructor
  · intro h
    obtain ⟨i₁, i₂, j₁, j₂, h, h₁, h₂, hi⟩ := exists_isMatched_of_isConnectedSum h o
    obtain ⟨e, he₁, he₂⟩ := h.exists_homeomorph
    have hsub₁ : (i₁ '' closedBall 0 1)ᶜ ⊆ ({i₁ 0}ᶜ : Set M.carrier) := fun m hm h0 =>
      hm ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
    have hsub₂ : (i₂ '' closedBall 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set N.carrier) := fun m hm h0 =>
      hm ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
    exact ⟨i₁, i₂, h.left, h.right, hi, h.preservesOn_neg h₁ h₂ ho hi, e, j₁, j₂, he₁, he₂,
      PreservesOn.mono h₁ hsub₁, PreservesOn.mono h₂ hsub₂⟩
  · rintro ⟨i₁, i₂, hi₁, hi₂, -, -, e, k₁, k₂, hk₁, hk₂, h₁, h₂⟩
    obtain ⟨j₁, j₂, h, he₁, he₂⟩ := exists_isMatched hi₁ hi₂ e
    refine ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, h.fst, h.snd, preservesOn_compl_centre hi₁ h.fst ?_,
      preservesOn_compl_centre hi₂ h.snd ?_, h.union_eq, h.inter_eq, h.match_eq⟩
    · refine PreservesOn.congr h₁ fun m hm => ?_
      have hm' : m ∈ (i₁ '' ball 0 1)ᶜ := fun h0 => hm (image_mono ball_subset_closedBall h0)
      exact (hk₁ ⟨m, hm'⟩).symm.trans (he₁ ⟨m, hm'⟩)
    · refine PreservesOn.congr h₂ fun m hm => ?_
      have hm' : m ∈ (i₂ '' ball 0 1)ᶜ := fun h0 => hm (image_mono ball_subset_closedBall h0)
      exact (hk₂ ⟨m, hm'⟩).symm.trans (he₂ ⟨m, hm'⟩)

end Sum

end Checks.BallGluing

/-
Strong admissibility for one Spin^c structure follows bends, so it is an invariant property.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesConnected
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleCarried
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleInvariant.Core

/-!
# Strong admissibility under bends

A map to the circle which is dual to a periodic domain of the diagram at a bend is dual to a
periodic domain of the diagram at the side: the two surfaces agree off the core of the chart, a
ball, on which the map has a real lift, so the lifts on the one surface give lifts on the other,
and these extend over the centre.  The Chern pairings agree as the map is the same, and the
domains have the same values.  So strong admissibility for one class follows bends, and with
partners and carrying it is an invariant property of stages, through which stages are joined.

## Main results

* `FloerAnalysis.MOV.Stage.isDual_of_lifts`: duality is seen on the surface of a stage.
* `FloerAnalysis.MOV.Stage.IsBendStep.isStronglyAdmissibleFor`: bends keep strong admissibility.
* `FloerAnalysis.MOV.Stage.isInvariant_isStronglyAdmissibleFor`: the property is invariant.
* `FloerAnalysis.MOV.Stage.areJoined_ofDiagram_stronglyAdmissible`: two strongly admissible
  diagrams of the manifold are joined through strongly admissible stages.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel Manifold3 SpinAdmissible HeegaardFloer.HasChernPairing

/-- A function on the source of an embedding, read on the image, keeps its continuity. -/
theorem continuousOn_extend_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {ι : X → Y} (hι : Topology.IsEmbedding ι) {F : X → Z} {s : Set X}
    (hF : ContinuousOn F s) (d : Y → Z) : ContinuousOn (extend ι F d) (ι '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [ContinuousWithinAt, ← hι.map_nhdsWithin_eq, hι.injective.extend_apply, tendsto_map'_iff]
  exact Tendsto.congr (fun y => (hι.injective.extend_apply F d y).symm) (hF x hx)

/-- A lift of a map to the circle on an open set of a surface without a point extends over the
point. -/
theorem exists_lift_extend {X : Type*} [TopologicalSpace X] [T1Space X] [ChartedSpace ℂ X]
    {θ : X → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {s : Set X} (hs : IsOpen s) {q : X}
    (hq : q ∈ s) {F : X → ℝ} (hF : ContinuousOn F (s \ {q}))
    (he : ∀ x ∈ s \ {q}, θ x = Circle.exp (2 * π * F x)) :
    ∃ F', ContinuousOn F' s ∧ EqOn F' F (s \ {q}) ∧
      ∀ x ∈ s, θ x = Circle.exp (2 * π * F' x) := by
  classical
  obtain ⟨U, hU, hqU, p, hp, hpθ⟩ := exists_local_lift hθ hθ1 q
  obtain ⟨N, hN, hqN, hNsub, hNc, x₀, hx₀⟩ :=
    Stab.exists_punctured_preconnected ((hU.inter hs).mem_nhds ⟨hqU, hq⟩)
  have hsubN : N \ {q} ⊆ s \ {q} := sdiff_subset_sdiff_left fun x hx => (hNsub hx).2
  have hint : ∀ x ∈ N \ {q}, ∃ m : ℤ, F x - p x = m := fun x hx =>
    exists_int_of_exp_eq ((he x (hsubN hx)).symm.trans (hpθ x (hNsub hx.1).1))
  obtain ⟨c, hc⟩ := hint x₀ hx₀
  set F' : X → ℝ := update F q (p q + c)
  have hne : ∀ x ≠ q, F' x = F x := fun x hx => update_of_ne hx _ _
  have hN' : ∀ x ∈ N, F' x = p x + c := fun x hx => by
    rcases eq_or_ne x q with rfl | hxq
    · exact update_self ..
    · have := eq_of_isPreconnected_of_intValued (f := fun y => F y - p y) hNc
        ((hF.mono hsubN).sub (hp.mono fun y hy => (hNsub hy.1).1)) hint ⟨hx, hxq⟩ hx₀
      rw [hne x hxq]
      linarith
  refine ⟨F', fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => hne x hx.2,
    fun x hx => ?_⟩
  · rcases eq_or_ne x q with rfl | hxq
    · refine ((hp.continuousAt (hU.mem_nhds hqU)).add (continuousAt_const (y := (c : ℝ)))).congr ?_
      filter_upwards [hN.mem_nhds hqN] with y hy using (hN' y hy).symm
    · refine (hF.continuousAt ((hs.sdiff isClosed_singleton).mem_nhds ⟨hx, hxq⟩)).congr ?_
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hxq] with y hy using (hne y hy).symm
  · rcases eq_or_ne x q with rfl | hxq
    · rw [hN' x hqN, mul_add, Circle.exp_add, Circle.coe_mul,
        show Circle.exp (2 * π * c) = 1 from Circle.exp_eq_one.2 ⟨c, by ring⟩, Circle.coe_one,
        mul_one]
      exact hpθ x hqU
    · rw [hne x hxq]
      exact he x ⟨hx, hxq⟩

/-- In a chart a map to the circle has a real lift on a ball of radius `100`. -/
theorem exists_lift_chart {M : Type*} [TopologicalSpace M] {ψ : OpenPartialHomeomorph M Space}
    (hball : closedBall (0 : Space) 128 ⊆ ψ.target) {θ : M → ℂ} (hθ : Continuous θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1) :
    ∃ l : Space → ℝ, Continuous l ∧
      ∀ p, ‖p‖ ≤ 100 → θ (ψ.symm p) = Circle.exp (2 * π * l p) := by
  set r : Space → Space := fun p => (max 1 (‖p‖ / 100))⁻¹ • p
  have hpos : ∀ p : Space, 0 < max 1 (‖p‖ / 100) := fun p => one_pos.trans_le (le_max_left _ _)
  have hr : Continuous r :=
    ((continuous_const.max (continuous_norm.div_const _)).inv₀ fun p => (hpos p).ne').smul
      continuous_id
  have hmem : ∀ p, r p ∈ ψ.target := fun p => by
    refine hball (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos p), inv_mul_le_iff₀ (hpos p)]
    linarith [le_max_left (1 : ℝ) (‖p‖ / 100), le_max_right (1 : ℝ) (‖p‖ / 100)]
  obtain ⟨L, hL, he⟩ := CircleLog.exists_continuous_log (fun p => θ (ψ.symm (r p)))
    (hθ.comp (ψ.continuousOn_symm.comp_continuous hr hmem))
    fun p h => by simpa [h] using hθ1 (ψ.symm (r p))
  refine ⟨fun p => (L p).im / (2 * π), (Complex.continuous_im.comp hL).div_const _, fun p hp => ?_⟩
  have hre : (L p).re = 0 := by
    have := congrArg norm (he p)
    rwa [Complex.norm_exp, hθ1, Real.exp_eq_one_iff] at this
  have hrp : r p = p := by
    simp [r, max_eq_left (show ‖p‖ / 100 ≤ 1 by linarith)]
  have h' := he p
  rw [hrp] at h'
  rw [← h', mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.coe_exp]
  congr 1
  conv_lhs => rw [← Complex.re_add_im (L p), hre, Complex.ofReal_zero, zero_add]

namespace Stage

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}

/-- The surface off embedded circles is the image of their complement. -/
theorem surface_sdiff_circleSet (A : Stage M) {n : ℕ} (γ : Fin n → Circle → A.diagram.Surface) :
    (closure A.side ∩ A.sideᶜ) \ circleSet (fun i => A.map ∘ γ i) = A.map '' (circleSet γ)ᶜ := by
  rw [A.closure_inter_compl, circleSet_comp, compl_eq_univ_sdiff,
    image_sdiff A.placed.isEmbedding.injective, image_univ]

/-- The surface off both families is the image of their complement. -/
theorem surface_sdiff_circles (A : Stage M) :
    (closure A.side ∩ A.sideᶜ) \ (circleSet (fun i => A.map ∘ A.diagram.lower i) ∪
      circleSet fun i => A.map ∘ A.diagram.upper i) =
      A.map '' (circleSet A.diagram.lower ∪ circleSet A.diagram.upper)ᶜ := by
  rw [A.closure_inter_compl, circleSet_comp, circleSet_comp, compl_eq_univ_sdiff,
    image_sdiff_union A.placed.isEmbedding.injective, image_univ]

/-- **Duality is seen on the surface of a stage**: at a side, lifts off the lower and off the
upper circles with the domain as difference show that a map is dual to it. -/
theorem isDual_of_lifts (o : Manifold.Orientation (𝓡 3) M.carrier) (A : Stage M)
    (hside : IsSide A.side) (θ : C(M.carrier, Circle)) {φ : A.diagram.Surface → ℤ}
    {F₁ F₂ : A.diagram.Surface → ℝ} (hF₁ : ContinuousOn F₁ (circleSet A.diagram.lower)ᶜ)
    (hF₂ : ContinuousOn F₂ (circleSet A.diagram.upper)ᶜ)
    (e₁ : ∀ x ∉ circleSet A.diagram.lower, θ (A.map x) = Circle.exp (2 * π * F₁ x))
    (e₂ : ∀ x ∉ circleSet A.diagram.upper, θ (A.map x) = Circle.exp (2 * π * F₂ x))
    (hφ : ∀ x ∉ circleSet A.diagram.lower ∪ circleSet A.diagram.upper, F₁ x - F₂ x = φ x) :
    IsDual (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower i)
      (fun i => A.map ∘ A.diagram.upper i) (extend A.map φ 0) fun y => (θ y : ℂ) := by
  have hι := A.placed.isEmbedding
  refine isDual_reindex A.diagram.genus_add_k_sub_one ?_
  have hcast : ∀ {k : ℕ} (hk : A.diagram.genus + k - 1 = A.diagram.d)
      (γ : Fin A.diagram.d → Circle → A.diagram.Surface),
      circleSet (fun i => A.map ∘ γ (Fin.cast hk i)) = circleSet fun i => A.map ∘ γ i :=
    fun hk γ => (finCongr hk).surjective.iUnion_comp fun i => range (A.map ∘ γ i)
  suffices key : ∀ {k : ℕ}, k = 1 → ∀ (hk : A.diagram.genus + k - 1 = A.diagram.d)
      {w : Fin k → M.carrier}, IsPointedHeegaardDiagram A.diagram.genus k (closure A.side) A.sideᶜ
        (fun i => A.map ∘ A.diagram.lower (Fin.cast hk i))
        (fun i => A.map ∘ A.diagram.upper (Fin.cast hk i)) w →
      IsDual (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower (Fin.cast hk i))
        (fun i => A.map ∘ A.diagram.upper (Fin.cast hk i)) (extend A.map φ 0)
        fun y => (θ y : ℂ) from
    key A.k_eq_one A.diagram.genus_add_k_sub_one (A.isComplexHeegaardDiagram hside).isPointed
  rintro k rfl hk w hp
  refine Orientation.isDual_of_surface_lifts o hp θ (f₁ := extend A.map F₁ 0)
    (f₂ := extend A.map F₂ 0) ?_ ?_ ?_ ?_ ?_
  · rw [hcast hk, A.surface_sdiff_circleSet]
    exact continuousOn_extend_image hι hF₁ _
  · rw [hcast hk, A.surface_sdiff_circleSet]
    exact continuousOn_extend_image hι hF₂ _
  · rw [hcast hk, A.surface_sdiff_circleSet]
    rintro _ ⟨x, hx, rfl⟩
    rw [hι.injective.extend_apply]
    exact e₁ x hx
  · rw [hcast hk, A.surface_sdiff_circleSet]
    rintro _ ⟨x, hx, rfl⟩
    rw [hι.injective.extend_apply]
    exact e₂ x hx
  · rw [hcast hk, hcast hk, A.surface_sdiff_circles]
    rintro _ ⟨x, hx, rfl⟩
    simp only [hι.injective.extend_apply]
    exact hφ x hx

open Classical in
/-- Between the surfaces of a bend a map to the circle changes by the exponential of a real
function, continuous off the centre. -/
theorem exists_bend_correction {ψ : OpenPartialHomeomorph M.carrier Space}
    (hψ : IsBendChart ∅ A.side B.side ψ) {q : A.diagram.Surface}
    {f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface} (hsrc : f.source = {q}ᶜ)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) →
      x ∈ f.source ∧ B.map (f x) = A.map x)
    (θ : C(M.carrier, Circle)) :
    ∃ c : A.diagram.Surface → ℝ, ContinuousOn c {q}ᶜ ∧
      ∀ x ≠ q, θ (A.map x) = θ (B.map (f x)) * Circle.exp (2 * π * c x) := by
  have hball := hψ.2.1
  obtain ⟨l, hl, hlθ⟩ := exists_lift_chart (θ := fun y => (θ y : ℂ)) hball
    (continuous_subtype_val.comp θ.continuous) fun y => Circle.norm_coe _
  have hlift : ∀ y ∈ ψ.source, ‖ψ y‖ ≤ 100 → θ y = Circle.exp (2 * π * l (ψ y)) := fun y hy hn =>
    Circle.ext (by rw [← hlθ _ hn, ψ.left_inv hy])
  -- the core is mapped into the core
  have hcore : ∀ x ≠ q, A.map x ∈ ψ.source → ‖ψ (A.map x)‖ < 71 →
      B.map (f x) ∈ ψ.source ∧ ‖ψ (B.map (f x))‖ < 71 := by
    intro x hx hxs hxn
    by_contra hcon
    have hy : B.map (f x) ∈ ψ.source → 71 ≤ ‖ψ (B.map (f x))‖ :=
      fun hs => not_lt.1 fun hlt => hcon ⟨hs, hlt⟩
    obtain ⟨x', hx'⟩ := A.placed.range_eq.ge
      ((hψ.mem_frontier_iff fun hs => by linarith [hy hs]).1
        (B.placed.range_eq.le (mem_range_self (f x))))
    obtain ⟨hx's, hfx'⟩ := hfix x' (by rwa [hx'])
    obtain rfl : x' = x := f.injOn hx's (hsrc ▸ hx)
      (B.placed.isEmbedding.injective (hfx'.trans hx'))
    rw [← hx'] at hy
    linarith [hy hxs]
  set W : Set A.diagram.Surface := A.map ⁻¹' (ψ.source ∩ ψ ⁻¹' ball 0 100) with hW
  have hWo : IsOpen W :=
    (ψ.isOpen_inter_preimage isOpen_ball).preimage A.placed.isEmbedding.continuous
  set C : Set A.diagram.Surface := A.map ⁻¹' (ψ.symm '' closedBall 0 71) with hC
  have hCc : IsClosed C :=
    (((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hball))).isClosed).preimage
        A.placed.isEmbedding.continuous
  have hout : ∀ x ∉ C, x ∈ f.source ∧ B.map (f x) = A.map x := fun x hx => hfix x fun hs =>
    not_lt.1 fun hlt => hx ⟨_, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hs⟩
  have hWimg : ∀ x ≠ q, x ∈ W → B.map (f x) ∈ ψ.source ∧ ‖ψ (B.map (f x))‖ < 100 := by
    intro x hx hxW
    have hn := mem_ball_zero_iff.1 hxW.2
    by_cases h71 : ‖ψ (A.map x)‖ < 71
    · obtain ⟨h1, h2⟩ := hcore x hx hxW.1 h71
      exact ⟨h1, h2.trans (by norm_num)⟩
    · rw [(hfix x fun _ => not_lt.1 h71).2]
      exact ⟨hxW.1, hn⟩
  refine ⟨fun x => if x ∈ W then l (ψ (A.map x)) - l (ψ (B.map (f x))) else 0, ?_, fun x hx => ?_⟩
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxC : x ∈ C
    · have hxW : x ∈ W := by
        obtain ⟨p, hp, hpe⟩ := hxC
        have ht := hball (closedBall_subset_closedBall (by norm_num) hp)
        rw [hW, mem_preimage, ← hpe]
        refine ⟨ψ.map_target ht, ?_⟩
        rw [mem_preimage, ψ.right_inv ht]
        exact closedBall_subset_ball (by norm_num) hp
      have hcB : ContinuousAt (fun y => B.map (f y)) x :=
        B.placed.isEmbedding.continuous.continuousAt.comp (f.continuousAt (hsrc ▸ hx))
      refine ((hl.continuousAt.comp
          ((ψ.continuousAt hxW.1).comp A.placed.isEmbedding.continuous.continuousAt)).sub
        (hl.continuousAt.comp
          (ContinuousAt.comp (ψ.continuousAt (hWimg x hx hxW).1) hcB))).congr ?_
      filter_upwards [hWo.mem_nhds hxW] with y hy using (if_pos hy).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hCc.isOpen_compl.mem_nhds hxC] with y hy
      rw [(hout y hy).2, sub_self]
      exact (ite_self _).symm
  · dsimp only
    split_ifs with hxW
    · obtain ⟨h1, h2⟩ := hWimg x hx hxW
      rw [hlift _ hxW.1 (mem_ball_zero_iff.1 hxW.2).le, hlift _ h1 h2.le, ← Circle.exp_add]
      congr 1
      ring
    · have hxC : x ∉ C := by
        rintro ⟨p, hp, hpe⟩
        have ht := hball (closedBall_subset_closedBall (by norm_num) hp)
        refine hxW ⟨hpe ▸ ψ.map_target ht, ?_⟩
        rw [mem_preimage, ← hpe, ψ.right_inv ht]
        exact closedBall_subset_ball (by norm_num) hp
      rw [(hout x hxC).2, mul_zero, Circle.exp_zero, mul_one]

variable {o : Manifold.Orientation (𝓡 3) M.carrier}
  {s : Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **Bends keep strong admissibility**: a map dual to a domain at the bend is dual to one with
the same values at the side. -/
theorem IsBendStep.isStronglyAdmissibleFor [ConnectedSpace M.carrier] (h : IsBendStep A B)
    (hA : A.IsStronglyAdmissibleFor o s) : B.IsStronglyAdmissibleFor o s := by
  refine ⟨h.isSide hA.1, isInvariant_isAdmissible.bend h hA.2.1, fun m => ?_⟩
  obtain ⟨ψ, q, f, hψ, hq, hl, hu, hw, -, -,
    ⟨a, b, -, -, -, hsrc, htgt, -, -, -, hlo, hup⟩, hwim, hfix, -⟩ := h
  intro φ' hφ' hne n hk
  obtain ⟨e, he, u, hu', θ₀, h1, h2, h3, hθs, hθ1, hdual, hdeg⟩ := hk
  let θ : C(M.carrier, Circle) :=
    ⟨fun y => ⟨θ₀ y, mem_sphere_zero_iff_norm.2 (hθ1 y)⟩, hθs.continuous.subtype_mk _⟩
  obtain ⟨g₁, g₂, hg₁, hg₂, hgθ₁, hgθ₂, hgφ⟩ := exists_surface_lifts hdual
  rw [B.surface_sdiff_circleSet] at hg₁ hg₂ hgθ₁ hgθ₂
  rw [B.surface_sdiff_circles] at hgφ hne
  have hq0 : A.map q ∈ ψ.source := hq ▸ ψ.map_target (hψ.2.1 (mem_closedBall_self (by norm_num)))
  -- the circles
  have hiff : ∀ {γ : Fin A.diagram.d → Circle → A.diagram.Surface}
      {δ : Fin B.diagram.d → Circle → B.diagram.Surface} {j : Fin B.diagram.d},
      (∀ i, Disjoint ψ.source (range (A.map ∘ γ i))) → range (δ j) ⊆ f.targetᶜ →
      range (range ∘ δ) = insert (range (δ j)) (range fun i => range (f ∘ γ i)) →
      q ∉ circleSet γ ∧ ∀ x ∈ f.source, x ∈ circleSet γ ↔ f x ∈ circleSet δ := by
    intro γ δ j hd hj heq
    have hqγ : q ∉ circleSet γ := fun hm => by
      obtain ⟨i, v, hv⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hd i) hq0 ⟨v, congrArg A.map hv⟩
    have hset : circleSet δ = range (δ j) ∪ f '' circleSet γ := by
      rw [circleSet, circleSet, ← sUnion_range,
        show (fun i => range (δ i)) = range ∘ δ from rfl, heq, sUnion_insert, sUnion_range,
        image_iUnion]
      simp only [range_comp]
    refine ⟨hqγ, fun x hx => ⟨fun hm => hset ▸ .inr (mem_image_of_mem f hm), fun hm => ?_⟩⟩
    rcases hset.le hm with hm | ⟨y, hy, hye⟩
    · exact absurd (f.map_source hx) (hj hm)
    · exact f.injOn (hsrc ▸ fun h' => hqγ (h' ▸ hy)) hx hye ▸ hy
  obtain ⟨hqa, hiA⟩ := hiff hl (j := a) (by rw [htgt, compl_compl]; exact subset_union_left) hlo
  obtain ⟨hqb, hiB⟩ := hiff hu (j := b) (by rw [htgt, compl_compl]; exact subset_union_right) hup
  have hclA : IsClosed (circleSet A.diagram.lower) :=
    isClosed_iUnion_of_finite fun i => (A.diagram.isClosed_circles i).1
  have hclB : IsClosed (circleSet A.diagram.upper) :=
    isClosed_iUnion_of_finite fun i => (A.diagram.isClosed_circles i).2
  -- the lifts on the surface at the side
  obtain ⟨c, hc, hcθ⟩ := exists_bend_correction hψ hsrc hfix θ
  have key : ∀ {C : Set A.diagram.Surface} {C' : Set B.diagram.Surface} {g : M.carrier → ℝ},
      IsClosed C → q ∉ C → (∀ x ∈ f.source, x ∈ C ↔ f x ∈ C') →
      ContinuousOn g (B.map '' C'ᶜ) →
      (∀ y ∈ B.map '' C'ᶜ, θ₀ y = Circle.exp (2 * π * g y)) →
      ∃ F : A.diagram.Surface → ℝ, ContinuousOn F Cᶜ ∧
        (∀ x ∈ Cᶜ \ {q}, F x = g (B.map (f x)) + c x) ∧
        ∀ x ∉ C, θ (A.map x) = Circle.exp (2 * π * F x) := by
    intro C C' g hC hqC hCC' hg hgθ
    have hmem : ∀ x ∈ Cᶜ \ {q}, x ∈ f.source ∧ B.map (f x) ∈ B.map '' C'ᶜ := fun x hx =>
      ⟨hsrc ▸ hx.2, mem_image_of_mem _ fun h' => hx.1 ((hCC' x (hsrc ▸ hx.2)).2 h')⟩
    obtain ⟨F, hF, hFe, hFθ⟩ := exists_lift_extend (θ := fun x => (θ (A.map x) : ℂ))
      (continuous_subtype_val.comp (θ.continuous.comp A.placed.isEmbedding.continuous))
      (fun x => Circle.norm_coe _) hC.isOpen_compl hqC
      (F := fun x => g (B.map (f x)) + c x)
      ((hg.comp (B.placed.isEmbedding.continuous.comp_continuousOn
        (f.continuousOn.mono fun x hx => (hmem x hx).1)) fun x hx => (hmem x hx).2).add
          (hc.mono fun x hx => hx.2))
      fun x hx => by
        rw [hcθ x hx.2, mul_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul,
          ← hgθ _ (hmem x hx).2]
        rfl
    exact ⟨F, hF, hFe, fun x hx => Circle.ext (hFθ x hx)⟩
  obtain ⟨F₁, hF₁, hFg₁, hFθ₁⟩ := key hclA hqa hiA hg₁ hgθ₁
  obtain ⟨F₂, hF₂, hFg₂, hFθ₂⟩ := key hclB hqb hiB hg₂ hgθ₂
  set Z : Set A.diagram.Surface := circleSet A.diagram.lower ∪ circleSet A.diagram.upper with hZ
  set φ : A.diagram.Surface → ℤ := fun x => ⌊F₁ x - F₂ x⌋
  have hint : ∀ x ∉ Z, F₁ x - F₂ x = φ x := fun x hx => by
    obtain ⟨k, hk⟩ := exists_int_of_exp_eq (congrArg Subtype.val
      ((hFθ₁ x fun h' => hx (.inl h')).symm.trans (hFθ₂ x fun h' => hx (.inr h'))))
    simp only [φ, hk, Int.floor_intCast]
  have hval : ∀ x ∉ Z, x ≠ q → f x ∉ circleSet B.diagram.lower ∪ circleSet B.diagram.upper ∧
      φ x = φ' (B.map (f x)) := fun x hx hxq => by
    have hxs : x ∈ f.source := hsrc ▸ hxq
    have hfx : f x ∉ circleSet B.diagram.lower ∪ circleSet B.diagram.upper := fun h' =>
      hx (h'.imp (hiA x hxs).2 (hiB x hxs).2)
    refine ⟨hfx, ?_⟩
    have := hgφ _ (mem_image_of_mem _ hfx)
    have h' := hint x hx
    rw [hFg₁ x ⟨fun h' => hx (.inl h'), hxq⟩, hFg₂ x ⟨fun h' => hx (.inr h'), hxq⟩] at h'
    exact_mod_cast show ((φ x : ℤ) : ℝ) = φ' (B.map (f x)) by linarith
  have hd := isDual_of_lifts o A hA.1 θ hF₁ hF₂ hFθ₁ hFθ₂ hint
  obtain ⟨x₀, ⟨m', rfl⟩, hm'⟩ := hwim.le (mem_range_self m)
  have hw' : A.diagram.w m' ∉ Z := fun h' => A.diagram.w_notMem m' (by
    simpa only [hZ, circleSet, mem_union, mem_iUnion, mem_range] using h')
  have hwq : A.diagram.w m' ≠ q := fun h' =>
    disjoint_left.1 hw hq0 ⟨m', congrArg A.map h'⟩
  have hinj := A.placed.isEmbedding.injective
  obtain ⟨y, hy, hny⟩ := hA.2.2 m' (extend A.map φ 0)
    (isPeriodicDomain_of_isDual (continuous_subtype_val.comp θ.continuous)
      (fun y => Circle.norm_coe _) hd fun y hy => by
        rw [mem_singleton_iff.1 hy, hinj.extend_apply, (hval _ hw' hwq).2, hm']
        exact hφ'.2.1 _ rfl)
    (by
      obtain ⟨_, ⟨y, hy, rfl⟩, hy0⟩ := hne
      have hyt : y ∈ f.target := htgt ▸ fun h' =>
        hy (h'.imp (fun h => mem_iUnion.2 ⟨a, h⟩) fun h => mem_iUnion.2 ⟨b, h⟩)
      have hxs := f.map_target hyt
      have hxZ : f.symm y ∉ Z := fun h' => hy (by
        have := h'.imp (hiA _ hxs).1 (hiB _ hxs).1
        rwa [f.right_inv hyt] at this)
      refine ⟨A.map (f.symm y), ?_, ?_⟩
      · rw [A.surface_sdiff_circles]
        exact mem_image_of_mem _ hxZ
      · rw [hinj.extend_apply, (hval _ hxZ (hsrc ▸ hxs :)).2, f.right_inv hyt]
        exact hy0)
    n ⟨e, he, u, hu', θ₀, h1, h2, h3, hθs, hθ1, hd, hdeg⟩
  rw [A.surface_sdiff_circles] at hy
  rw [B.surface_sdiff_circles]
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hinj.extend_apply] at hny
  -- a witness at the centre is moved off it
  obtain ⟨x₁, hx₁, hx₁q, hφx⟩ : ∃ x₁ ∉ Z, x₁ ≠ q ∧ φ x₁ = φ x := by
    by_cases hxq : x = q
    · subst hxq
      have hZo : IsOpen Zᶜ := (hclA.union hclB).isOpen_compl
      have hcont : ContinuousAt (fun y => F₁ y - F₂ y) x :=
        ((hF₁.mono fun y (hy : y ∉ Z) h' => hy (.inl h')).sub
          (hF₂.mono fun y (hy : y ∉ Z) h' => hy (.inr h'))).continuousAt (hZo.mem_nhds hx)
      obtain ⟨N, -, -, hNsub, -, x₁, hx₁⟩ := Stab.exists_punctured_preconnected
        (Filter.inter_mem (hZo.mem_nhds hx) (hcont.preimage_mem_nhds (ball_mem_nhds _ one_pos)))
      have hx₁Z := (hNsub hx₁.1).1
      have hlt : |F₁ x₁ - F₂ x₁ - (F₁ x - F₂ x)| < 1 := (hNsub hx₁.1).2
      rw [hint x₁ hx₁Z, hint x hx, ← Int.cast_sub, ← Int.cast_abs] at hlt
      have hlt' : |φ x₁ - φ x| < 1 := by exact_mod_cast hlt
      exact ⟨x₁, hx₁Z, hx₁.2, by have := Int.abs_lt_one_iff.1 hlt'; omega⟩
    · exact ⟨x, hx, hxq, rfl⟩
  refine ⟨_, mem_image_of_mem _ (hval x₁ hx₁ hx₁q).1, ?_⟩
  rw [← (hval x₁ hx₁ hx₁q).2, hφx]
  exact hny

/-- **Strong admissibility for a class has partners and follows carrying and bends.** -/
theorem isInvariant_isStronglyAdmissibleFor [ConnectedSpace M.carrier]
    (o : Manifold.Orientation (𝓡 3) M.carrier) (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    IsInvariant fun X : Stage M => X.IsStronglyAdmissibleFor o s where
  partners := hasPartners_isStronglyAdmissibleFor o s
  carried := fun h hA => h.isStronglyAdmissibleFor hA
  bend := fun h hA => h.isStronglyAdmissibleFor hA

variable {D D' : PointedDiagram} {H₁ H₂ H₁' H₂' : Set M.carrier} {ι : D.Surface → M.carrier}
  {ι' : D'.Surface → M.carrier}

/-- A diagram of the manifold is at a side. -/
theorem isSide_ofDiagram [ConnectedSpace M.carrier] (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) :
    IsSide (ofDiagram hk hD).side := by
  obtain ⟨ψ, hψ, hinj, z, -, hK⟩ := exists_isKnotDiagram_smallUnknot hk hD
  obtain ⟨Φ, hΦ, hU, -⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_isotopic_isKnotSide_isKnotPlaced hk hD hK
  have := hU.isSide.map (φ := Φ.symm) (isOrientationPreserving_of_isotopic hΦ.symm)
  rwa [← Diffeomorph.coe_toHomeomorph, ← image_comp,
    show (Φ.symm.toHomeomorph : M.carrier → M.carrier) ∘ Φ = id from funext Φ.symm_apply_apply,
    image_id] at this

/-- A diagram of the manifold gives a strongly admissible stage exactly when it is admissible and
strongly admissible. -/
theorem isStronglyAdmissibleFor_ofDiagram [ConnectedSpace M.carrier] (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) :
    (ofDiagram hk hD).IsStronglyAdmissibleFor o s ↔ D.IsAdmissible ∧ ∀ m,
      HeegaardFloer.IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ D.lower i)
        (fun i => ι ∘ D.upper i) (ι (D.w m)) s := by
  have hs := hD.isPointed.isHeegaardSplitting
  have h₁ : closure (ofDiagram hk hD).side = H₁ := (closure_interior_fst hs).1
  have h₂ : (ofDiagram hk hD).sideᶜ = H₂ := compl_eq_comm.1 (interior_fst_eq hs).symm
  rw [IsStronglyAdmissibleFor, h₁, h₂, and_iff_right (isSide_ofDiagram hk hD)]
  rfl

/-- **Two diagrams of a connected manifold which are strongly admissible for a class are joined
through strongly admissible stages** (Ozsváth and Szabó, Proposition 7.2). -/
theorem areJoined_ofDiagram_stronglyAdmissible [ConnectedSpace M.carrier] (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hk' : D'.k = 1)
    (hD' : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D'.genus D'.k H₁' H₂' (fun i => ι' ∘ D'.lower (Fin.cast D'.genus_add_k_sub_one i))
      (fun i => ι' ∘ D'.upper (Fin.cast D'.genus_add_k_sub_one i)) (ι' ∘ D'.w) ι')
    (hA : (ofDiagram hk hD).IsStronglyAdmissibleFor o s)
    (hB : (ofDiagram hk' hD').IsStronglyAdmissibleFor o s) :
    AreJoined (fun X : Stage M => X.IsStronglyAdmissibleFor o s) (ofDiagram hk hD)
      (ofDiagram hk' hD') :=
  (isInvariant_isStronglyAdmissibleFor o s).areJoined_ofDiagram (fun _ h => h)
    (fun h h' => h.isStronglyAdmissibleFor h') hk hD hk' hD' hA hB

end Stage

end FloerAnalysis.MOV

end

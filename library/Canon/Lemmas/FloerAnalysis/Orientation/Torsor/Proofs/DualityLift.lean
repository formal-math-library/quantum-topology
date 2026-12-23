/-
Maps to the circle on a handlebody cut into a ball along discs.
-/
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.BruschlinskySurgery
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap

/-!
# Lifts and extensions over a handlebody cut into a ball

Let a piece `H` of a space be the image of the closed ball under a map that identifies pairs of
discs of the sphere and nothing else.  The images of the discs form a system of discs, and off
them every map to the circle has a real lift, which comes from the one on the ball.  If the `N`-th
power of a map `θ` of the surface extends over `H` and `θ` has a real lift off the circles, the
`N`-th root of that extension on the ball takes the same value on the two discs of each pair, as
it does on their rims, so `θ` extends over `H` itself.

## Main results

* `FloerAnalysis.Orientation.exists_isDiscSystem_lift`: the discs and the lifts.
* `FloerAnalysis.Orientation.exists_root_extends`: the extension.
-/

open Set Function Topology Metric Filter
open scoped Real

noncomputable section

namespace FloerAnalysis.Orientation

open Canon HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {H S : Set M}
  {c : Fin g → Circle → M}

/-- The images of the pairs of discs. -/
private def cuts (P : CuttingMap H S fun i => range (c i)) : Set M :=
  P.toFun '' ⋃ p, P.disc p '' closedBall 0 1

omit [T2Space M] in
/-- Off the cuts a point has one preimage. -/
private theorem injective_off_cuts (P : CuttingMap H S fun i => range (c i)) {x y : (EuclideanSpace
    ℝ (Fin 3))}
    (hx : x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) (hy : y ∈ closedBall (0 :
        (EuclideanSpace ℝ (Fin 3))) 1)
    (h : P.toFun x = P.toFun y) (hn : P.toFun x ∉ cuts P) : x = y := by
  rcases P.eq_or_of_apply_eq hx hy h with e | ⟨i, b, z, hz, rfl, -⟩
  · exact e
  · exact absurd ⟨_, mem_iUnion.2 ⟨(i, b), z, hz, rfl⟩, rfl⟩ hn

/-- A continuous function on the ball gives one on the handlebody off the cuts. -/
private theorem exists_descend (P : CuttingMap H S fun i => range (c i)) {L : (EuclideanSpace ℝ
    (Fin 3)) → ℝ}
    (hL : ContinuousOn L (closedBall 0 1)) :
    ∃ f : M → ℝ, ContinuousOn f (H \ cuts P) ∧
      ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, P.toFun x ∉ cuts P → f (P.toFun x) = L x
          := by
  classical
  let f : M → ℝ := fun y => L (invFunOn P.toFun (closedBall 0 1) y)
  have hf : ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, P.toFun x ∉ cuts P → f (P.toFun x)
      = L x := by
    intro x hx hn
    have hex : ∃ a ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, P.toFun a = P.toFun x := ⟨x,
        hx, rfl⟩
    exact congrArg L
      (injective_off_cuts P hx (invFunOn_mem hex) (invFunOn_eq hex).symm hn).symm
  refine ⟨f, continuousOn_iff_isClosed.2 fun t ht => ?_, hf⟩
  refine ⟨P.toFun '' (closedBall 0 1 ∩ L ⁻¹' t), ?_, ?_⟩
  · have hc : IsCompact (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∩ L ⁻¹' t) :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (hL.preimage_isClosed_of_isClosed isClosed_closedBall ht) inter_subset_left
    exact (hc.image_of_continuousOn (P.continuousOn_toFun.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, hyH, hyn⟩
      obtain ⟨x, hx, rfl⟩ := P.image_eq.ge hyH
      refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, hyH, hyn⟩
      rw [mem_preimage, ← hf x hx hyn]
      exact hy
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hyH, hyn⟩
      refine ⟨?_, hyH, hyn⟩
      rw [mem_preimage, hf x hx hyn]
      exact hxt

omit [T2Space M] in
/-- The map to the circle on the piece, seen on the ball, has a real lift. -/
private theorem exists_ball_lift (P : CuttingMap H S fun i => range (c i)) (θ : C(M, Circle)) :
    ∃ L : (EuclideanSpace ℝ (Fin 3)) → ℝ, ContinuousOn L (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, θ (P.toFun x) = Circle.exp (2 * π * L x)
          := by
  have : ContractibleSpace (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let u : C(↥(closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1), Circle) := θ.comp
    ⟨fun x => P.toFun x, continuousOn_iff_continuous_domRestrict.1 P.continuousOn_toFun⟩
  obtain ⟨F, hF, hFu⟩ := (Bruschlinsky.isNull_of_contractibleSpace u).exists_continuousOn
  refine ⟨fun x => F x / (2 * π), hF.div_const _, fun x hx => ?_⟩
  have := hFu x hx
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), ← this]
  rfl

/-- **Discs of a handlebody cut into a ball**: a disc system bounded by the circles off which
every map to the circle has a real lift. -/
theorem exists_isDiscSystem_lift {H' : Set M} (P : CuttingMap H S fun i => range (c i))
    (hS : H ∩ H' = S) (hc : ∀ i, IsEmbedding (c i)) :
    ∃ D : Fin g → closedBall (0 : ℂ) 1 → M, HasChernPairing.IsDiscSystem H H' c D ∧
      ∀ θ : C(M, Circle), ∃ f : M → ℝ, ContinuousOn f (H \ ⋃ i, range (D i)) ∧
        ∀ y ∈ H \ ⋃ i, range (D i), θ y = Circle.exp (2 * π * f y) := by
  let e : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
  have he : ∀ z : closedBall (0 : ℂ) 1, e z ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 := fun
      z => by
    simpa only [mem_closedBall_zero_iff, e.norm_map] using z.2
  let D : Fin g → closedBall (0 : ℂ) 1 → M := fun i z => P.toFun (P.disc (i, true) (e z))
  have hDc : ∀ i, Continuous (D i) := fun i =>
    P.continuousOn_toFun.comp_continuous
      ((P.continuousOn_disc _).comp_continuous (by fun_prop) he) fun z =>
        P.disc_mem_closedBall _ (he z)
  have hDH : ∀ i z, D i z ∈ H := fun i z =>
    P.image_eq.le (mem_image_of_mem _ (P.disc_mem_closedBall _ (he z)))
  have hDinj : ∀ i j z w, D i z = D j w → i = j ∧ z = w := fun i j z w h => by
    rcases P.eq_or_of_apply_eq (P.disc_mem_closedBall _ (he z)) (P.disc_mem_closedBall _ (he w)) h
      with h' | ⟨k, b, v, hv, h₁, h₂⟩
    · obtain ⟨h1, h2⟩ := P.disc_injective (he z) (he w) h'
      exact ⟨(Prod.ext_iff.1 h1).1, Subtype.ext (e.injective h2)⟩
    · have e1 := Prod.ext_iff.1 (P.disc_injective (he z) hv h₁).1
      have e2 := Prod.ext_iff.1 (P.disc_injective (he w) hv h₂).1
      simp [← show true = b from e1.2] at e2
  have hDemb : ∀ i, IsEmbedding (D i) := fun i =>
    ((hDc i).isClosedEmbedding fun z w h => (hDinj i i z w h).2).isEmbedding
  have hrim : ∀ i z, D i z ∈ H' ↔ ‖(z : ℂ)‖ = 1 := fun i z => by
    have h1 : D i z ∈ H' ↔ D i z ∈ S := by rw [← hS]; exact (and_iff_right (hDH i z)).symm
    rw [h1, P.mem_iff (P.disc_mem_closedBall _ (he z))]
    constructor
    · rintro ⟨-, h⟩
      refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt => ?_)
      exact h (i, true) ⟨e z, by rwa [mem_ball_zero_iff, e.norm_map], rfl⟩
    · intro hz
      refine ⟨P.mapsTo_disc _ (he z), ?_⟩
      rintro p ⟨w, hw, h⟩
      obtain ⟨-, h2⟩ := P.disc_injective (ball_subset_closedBall hw) (he z) h
      rw [h2, mem_ball_zero_iff, e.norm_map, hz] at hw
      exact lt_irrefl _ hw
  let cb : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hc₀ : ∀ i, IsEmbedding (D i ∘ cb) := fun i => (hDemb i).comp
    (cb.continuous.isClosedEmbedding fun u v h => Circle.ext (congrArg (fun z : closedBall (0 : ℂ)
        1 => (z : ℂ)) h)).isEmbedding
  have hD : HasChernPairing.IsDiscSystem H H' (fun i => D i ∘ cb) D :=
    ⟨fun i => ⟨hDemb i, range_subset_iff.2 (hDH i), hrim i, fun z u h => congrArg (D i)
      (Subtype.ext h : z = cb u)⟩, fun i j hij => disjoint_left.2 <| by
        rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
        exact hij (hDinj j i w z hw).1.symm⟩
  have hr : ∀ i, range (c i) = range (D i ∘ cb) := fun i => by
    rw [← show P.toFun '' (P.disc (i, true) '' sphere 0 1) = range (c i) from P.rim_eq (i, true)]
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hu : ‖e.symm v‖ = 1 := by rw [e.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hv
      refine ⟨⟨e.symm v, mem_sphere_zero_iff_norm.2 hu⟩, ?_⟩
      show P.toFun (P.disc (i, true) (e (e.symm v))) = _
      rw [e.apply_symm_apply]
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨e u, mem_sphere_zero_iff_norm.2 (by rw [e.norm_map, Circle.norm_coe]), rfl⟩, rfl⟩
  obtain ⟨D', hD', hU⟩ := hD.exists_of_range_eq hc₀ hc (τ := Equiv.refl _) hr
  refine ⟨D', hD', fun θ => ?_⟩
  have hcuts : cuts P = ⋃ i, range (D i) := by
    refine subset_antisymm ?_ (iUnion_subset fun i => range_subset_iff.2 fun z =>
      ⟨_, mem_iUnion.2 ⟨(i, true), e z, he z, rfl⟩, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨i, b⟩, v, hv, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨i, ⟨e.symm v, by
      rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff]⟩, ?_⟩
    show P.toFun (P.disc (i, true) (e (e.symm v))) = _
    rw [e.apply_symm_apply]
    cases b
    exacts [P.apply_disc i v hv, rfl]
  rw [hU, ← hcuts]
  obtain ⟨L, hL, hθL⟩ := exists_ball_lift P θ
  obtain ⟨f, hf, hfL⟩ := exists_descend P hL
  refine ⟨f, hf, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := P.image_eq.ge hy.1
  rw [hθL x hx, hfL x hx hy.2]

/-- **A root of an extension is an extension**: a map of the surface with a real lift off the
circles, a positive power of which extends over the piece, extends over it. -/
theorem exists_root_extends (P : CuttingMap H S fun i => range (c i))
    (hconn : IsPreconnected (S \ ⋃ i, range (c i))) {N : ℕ} (hN : N ≠ 0) (Θ : C(M, Circle))
    (θ : C(↥S, Circle)) (hΘ : ∀ x : S, Θ x = θ x ^ N) {F : S → ℝ}
    (hF : ContinuousOn F {x | (x : M) ∉ ⋃ i, range (c i)})
    (hθ : ∀ x : S, (x : M) ∉ ⋃ i, range (c i) → θ x = Circle.exp (2 * π * F x)) :
    ∃ η : C(↥H, Circle), ∀ x : S, η ⟨x, P.subset x.2⟩ = θ x := by
  classical
  set A := ⋃ i, range (c i)
  -- off the rims the surface meets no cut
  have hoff : S \ A ⊆ H \ cuts P := by
    rintro _ ⟨hy, hn⟩
    refine ⟨P.subset hy, ?_⟩
    rintro ⟨x, hx, rfl⟩
    obtain ⟨p, v, hv, rfl⟩ := mem_iUnion.1 hx
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
    · exact ((P.mem_iff (P.disc_mem_closedBall p hv)).1 hy).2 p ⟨v, mem_ball_zero_iff.2 h, rfl⟩
    · exact hn (mem_iUnion.2 ⟨p.1, (P.rim_eq p).le
        ⟨_, ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩, rfl⟩⟩)
  obtain ⟨L₀, hL₀, hΘL⟩ := exists_ball_lift P Θ
  obtain ⟨f₀, hf₀, hfL₀⟩ := exists_descend P hL₀
  obtain ⟨F', hF', hFF'⟩ := Bruschlinsky.exists_continuousOn_eq (S := S \ A)
    ⟨fun y => F ⟨y, y.2.1⟩, hF.comp_continuous (continuous_subtype_val.subtype_mk _) fun y => y.2.2⟩
  -- the lifts differ by a constant on the surface off the circles
  obtain ⟨a, ha, hae⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected hconn
    (F := fun y => 2 * π * f₀ y) (G := fun y => 2 * π * (N * F' y))
    (continuousOn_const.mul (hf₀.mono hoff))
    (continuousOn_const.mul (continuousOn_const.mul hF')) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := P.image_eq.ge (hoff hy).1
      rw [hfL₀ x hx (hoff hy).2, ← hΘL x hx, hFF' _ hy]
      refine (hΘ ⟨_, hy.1⟩).trans ?_
      rw [hθ ⟨_, hy.1⟩ hy.2, ← Circle.exp_nsmul, nsmul_eq_mul]
      exact congrArg Circle.exp (by simp only [ContinuousMap.coe_mk]; ring)
  set L : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => (2 * π * L₀ x - a) / N
  have hLc : ContinuousOn L (closedBall 0 1) :=
    ((continuousOn_const.mul hL₀).sub continuousOn_const).div_const _
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hLN : ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, Circle.exp (N * L x) = Θ (P.toFun
      x) := fun x hx => by
    rw [mul_div_cancel₀ _ hN', Circle.exp_sub, ha, div_one, hΘL x hx]
  let Q : Set (EuclideanSpace ℝ (Fin 3)) := closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∩ P.toFun
      ⁻¹' S
  let Q₀ : Set (EuclideanSpace ℝ (Fin 3)) := closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ∩
      P.toFun ⁻¹' (S \ A)
  -- off the rims the root is the map
  have hQ₀ : ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ hx : x ∈ Q₀, Circle.exp (L x) = θ ⟨P.toFun x,
      hx.2.1⟩ := by
    rintro x ⟨hx, hy⟩
    have h1 := hae _ hy
    rw [hfL₀ x hx (hoff hy).2, hFF' _ hy] at h1
    simp only [ContinuousMap.coe_mk] at h1
    rw [hθ ⟨_, hy.1⟩ hy.2]
    refine congrArg Circle.exp ?_
    show (2 * π * L₀ x - a) / N = _
    rw [← h1]
    field_simp
    ring
  -- so it is on the rims, which are limits of the rest
  have hQ : ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ hx : x ∈ Q, Circle.exp (L x) = θ ⟨P.toFun x, hx.2⟩
      := by
    intro x hx
    let q : ↥Q → ↥S := fun w => ⟨P.toFun w, w.2.2⟩
    have hqc : Continuous q :=
      (P.continuousOn_toFun.comp_continuous continuous_subtype_val fun w => w.2.1).subtype_mk _
    have hEq : IsClosed {w : ↥Q | Circle.exp (L w) = θ (q w)} :=
      isClosed_eq (Circle.exp.continuous.comp (hLc.comp_continuous continuous_subtype_val
        fun w => w.2.1)) (θ.continuous.comp hqc)
    by_cases hA : P.toFun x ∈ A
    swap
    · exact hQ₀ x ⟨hx.1, hx.2, hA⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := (P.rim_eq (i, true)).ge hi
    obtain ⟨p, u, hu, rfl⟩ : ∃ p, ∃ u ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1, x = P.disc p u
        := by
      rcases P.eq_or_of_apply_eq (P.disc_mem_closedBall _ (sphere_subset_closedBall hv)) hx.1 he
        with h | ⟨k, b, z, hz, h₁, h₂⟩
      · exact ⟨_, v, hv, h.symm⟩
      · exact ⟨(k, !b), z,
          (P.disc_injective (sphere_subset_closedBall hv) hz h₁).2 ▸ hv, h₂⟩
    let t : ℕ → ℝ := fun n => 1 / (n + 1)
    have ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1 := fun n =>
      ⟨by positivity, (div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg)⟩
    have hm : ∀ n, (u, t n) ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (0 : ℝ) 1 := fun n =>
      mk_mem_prod hu (Ioc_subset_Icc_self (ht n))
    let w : ℕ → ↥Q := fun n => ⟨P.collar p (u, t n), P.mapsTo_collar p (hm n)⟩
    have hw₀ : ∀ n, (w n : (EuclideanSpace ℝ (Fin 3))) ∈ Q₀ := fun n => by
      refine ⟨(P.mapsTo_collar p (hm n)).1, (P.mapsTo_collar p (hm n)).2, fun hA' => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hA'
      obtain ⟨_, ⟨v', hv', rfl⟩, he'⟩ := (P.rim_eq (k, true)).ge hk
      obtain ⟨q, z, hz, hq⟩ : ∃ q, ∃ z ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1, (w n :
          (EuclideanSpace ℝ (Fin 3))) = P.disc q z := by
        rcases P.eq_or_of_apply_eq (P.disc_mem_closedBall _ (sphere_subset_closedBall hv'))
          (w n).2.1 he' with h | ⟨l, b, z, hz, h₁, h₂⟩
        · exact ⟨_, v', hv', h.symm⟩
        · exact ⟨(l, !b), z,
            (P.disc_injective (sphere_subset_closedBall hv') hz h₁).2 ▸ hv', h₂⟩
      rw [← P.collar_zero q z hz] at hq
      have := (P.collar_injective (hm n) (mk_zero_mem_sphere_prod hz) hq).2
      exact (ht n).1.ne' (Prod.ext_iff.1 this).2
    have hlim : Tendsto w atTop (𝓝 ⟨P.disc p u, hx⟩) := by
      rw [tendsto_subtype_rng]
      show Tendsto (fun n => (w n : (EuclideanSpace ℝ (Fin 3)))) atTop (𝓝 (P.disc p u))
      rw [← P.collar_zero p u hu]
      refine ((P.continuousOn_collar p) _ (mk_zero_mem_sphere_prod hu)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hm⟩)
    exact hEq.mem_of_tendsto hlim (Eventually.of_forall fun n => hQ₀ _ (hw₀ n))
  -- the two discs of a pair
  have hpair : ∀ x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, ∀ y ∈ closedBall (0 :
      (EuclideanSpace ℝ (Fin 3))) 1,
      P.toFun x = P.toFun y → Circle.exp (L x) = Circle.exp (L y) := by
    intro x hx y hy h
    rcases P.eq_or_of_apply_eq hx hy h with rfl | ⟨i, b, v, hv, rfl, rfl⟩
    · rfl
    have hd : ∀ q, ContinuousOn (fun z => N * L (P.disc q z)) (closedBall (0 : (EuclideanSpace ℝ
        (Fin 2))) 1) := fun q =>
      continuousOn_const.mul (hLc.comp (P.continuousOn_disc q) fun z hz =>
        P.disc_mem_closedBall q hz)
    obtain ⟨d, -, hdd⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected
      (convex_closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1).isPreconnected (hd (i, b)) (hd (i,
          !b)) fun z hz => by
        rw [hLN _ (P.disc_mem_closedBall _ hz), hLN _ (P.disc_mem_closedBall _ hz)]
        exact congrArg Θ (P.apply_disc_not (i, b) hz).symm
    obtain ⟨u, hu⟩ : (sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1).Nonempty :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hu' := sphere_subset_closedBall hu
    have hmem : ∀ q, P.disc q u ∈ Q := fun q =>
      ⟨P.disc_mem_closedBall q hu', (P.apply_rim_mem q hu).1⟩
    have hrim : Circle.exp (L (P.disc (i, b) u)) = Circle.exp (L (P.disc (i, !b) u)) := by
      rw [hQ _ (hmem _), hQ _ (hmem _)]
      exact congrArg θ (Subtype.ext (P.apply_disc_not (i, b) hu').symm)
    have key : ∀ z ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1,
        L (P.disc (i, b) z) - L (P.disc (i, !b) z) = d / N := fun z hz => by
      rw [← hdd z hz]
      field_simp
    have h1 : Circle.exp (d / N) = 1 := by
      rw [← key u hu', Circle.exp_sub, hrim, div_self']
    rw [← div_eq_one, ← Circle.exp_sub, key v hv, h1]
  have : CompactSpace (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let π₀ : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 → H := fun x =>
    ⟨P.toFun x, P.image_eq.le (mem_image_of_mem _ x.2)⟩
  have hπc : Continuous π₀ :=
    (continuousOn_iff_continuous_domRestrict.1 P.continuousOn_toFun).subtype_mk _
  have hπs : Surjective π₀ := fun y => by
    obtain ⟨x, hx, he⟩ := P.image_eq.ge y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let η : H → Circle := fun y => Circle.exp (L (surjInv hπs y : closedBall (0 : (EuclideanSpace ℝ
      (Fin 3))) 1))
  have hη : ∀ x : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, η (π₀ x) = Circle.exp (L x) := fun
      x =>
    hpair _ (surjInv hπs (π₀ x)).2 _ x.2 (congrArg Subtype.val (surjInv_eq hπs (π₀ x)))
  have hηc : Continuous η := by
    rw [(hπc.isClosedMap.isQuotientMap hπc hπs).continuous_iff,
      show η ∘ π₀ = fun x : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 => Circle.exp (L x) from
          funext hη]
    exact Circle.exp.continuous.comp (hLc.comp_continuous continuous_subtype_val fun x => x.2)
  refine ⟨⟨η, hηc⟩, fun x => ?_⟩
  obtain ⟨w, hw⟩ := hπs ⟨x, P.subset x.2⟩
  have hwx : P.toFun w = x := congrArg Subtype.val hw
  have hwQ : (w : (EuclideanSpace ℝ (Fin 3))) ∈ Q := ⟨w.2, by rw [mem_preimage, hwx]; exact x.2⟩
  show η ⟨x, _⟩ = _
  rw [← hw, hη, hQ _ hwQ]
  exact congrArg θ (Subtype.ext hwx)

end FloerAnalysis.Orientation

end

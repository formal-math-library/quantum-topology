/-
The common points of two ends at one orbit after a push of one of them off the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.GraphCount
import Canon.Lemmas.EmbeddedContact.Adjunction.PushedPoint

/-!
# Pushed ends

Near its punctures a holomorphic curve is the graph of a braid over a cover of the cylinder over a
closed orbit.  Two such ends at one orbit, of one sign, do not meet far out if their strands do not.
After a small push of one of them off the orbit they meet as often as their strands turn round each
other, with the sign changed.

## Main definitions

* `EmbeddedContact.IsBraidEnd`: a surface is the graph of a braid near a puncture.

## Main results

* `EmbeddedContact.IsBraidEnd.eventually_hasIntersectionNumber`: the common points of a graph and
  a pushed graph.
* `EmbeddedContact.IsBraidEnd.hasEndNumber`: the linking number of two ends at one orbit.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T ρ : ℝ}
  {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {N : Set M} {κ η : M → ℂ}
  {P : ℝ → M → M}

/-- Near `p` the surface `G` is the graph of the braid `g` over the cover `R` of the cylinder. -/
structure IsBraidEnd {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (T : ℝ) (Ψ : ℝ × ℂ → M)
    (σ : ℤˣ) (G : D → ℝ × M) (p : D) (a : ℕ) (x₀ : ℝ) (R : ℂ → D) (g : ℂ → ℂ) : Prop where
  isEndCover : IsEndCover p a x₀ R
  map_eq {b : ℂ} : x₀ < b.re → G (R b) = tubePoint T Ψ σ (b, g b)
  contDiffAt {b : ℂ} : x₀ < b.re → ContDiffAt ℝ ∞ g b
  periodic : Function.Periodic g (a * I)
  tendsto : Tendsto g (comap re atTop) (𝓝 0)

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D'] {x₀ x₁ : ℝ} {σ : ℤˣ} {p : D} {p' : D'} {a a' : ℕ} {R : ℂ → D} {R' : ℂ → D'}
  {g g' : ℂ → ℂ} {G : D → ℝ × M} {G' : D' → ℝ × M} {W : ℤ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem IsBraidEnd.mono (hG : IsBraidEnd T Ψ σ G p a x₀ R g) (hx : x₀ ≤ x₁) :
    IsBraidEnd T Ψ σ G p a x₁ R g where
  isEndCover := hG.isEndCover.mono hx
  map_eq hb := hG.map_eq (hx.trans_lt hb)
  contDiffAt hb := hG.contDiffAt (hx.trans_lt hb)
  periodic := hG.periodic
  tendsto := hG.tendsto

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem IsBraidEnd.eventually_norm_lt (hG : IsBraidEnd T Ψ σ G p a x₀ R g) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ b : ℂ, x < b.re → ‖g b‖ < r := by
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_comap.1
    (hG.tendsto.norm.eventually_lt_const (by simpa)))] with x hx b hb using hx _ hb.le b rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Braids without common values have no common points. -/
theorem IsBraidEnd.ne (hG : IsBraidEnd T Ψ σ G p a x₀ R g)
    (hG' : IsBraidEnd T Ψ σ G' p' a' x₀ R' g') (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) (hT : 0 < T)
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}) {b b' : ℂ} (hb : x₀ < b.re)
    (hb' : x₀ < b'.re) (hg : ‖g b‖ < ρ) (hg' : ‖g' b'‖ < ρ)
    (hW : Ends.HasWinding (fun τ => ∏ q : Fin a × Fin a',
      strandDifference g g' 0 (q.1, q.2) (b.re + τ * I)) 1 W) : G (R b) ≠ G' (R' b') := by
  intro h
  rw [hG.map_eq hb, hG'.map_eq hb', tubePoint_eq_iff hΨ hT hinj hg hg'] at h
  obtain ⟨h1, n, rfl⟩ := h
  refine hW.1 b.im ?_
  beta_reduce
  rw [re_add_im]
  have ha := hG'.isEndCover.pos
  have h2 := Int.emod_nonneg n (Nat.cast_ne_zero.2 ha.ne' : (a' : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos n (Nat.cast_pos.2 ha : (0 : ℤ) < a')
  refine Finset.prod_eq_zero (i := (⟨0, hG.isEndCover.pos⟩, ⟨(n % a').toNat, by omega⟩))
    (Finset.mem_univ _) ?_
  have h4 : (((n % a').toNat : ℕ) : ℂ) = n - (n / a' : ℤ) * a' := by
    have h5 : (((n % a').toNat : ℕ) : ℤ) = n - n / a' * a' := by
      rw [Int.toNat_of_nonneg h2]
      linarith [Int.emod_add_ediv_mul n a']
    exact_mod_cast h5
  have h5 : b + (((n % a').toNat : ℕ) : ℂ) * I = b + n * I - (n / a' : ℤ) * (a' * I) := by
    rw [h4]
    ring
  simp only [strandDifference, h5, hG'.periodic.sub_int_mul_eq]
  simp [h1]

theorem IsBraidEnd.continuousAt (hG : IsBraidEnd T Ψ σ G p a x₀ R g) (hΨ : IsOrbitTube α γ T Ψ)
    {b : ℂ} (hb : x₀ < b.re) : ContinuousAt G (R b) :=
  (hG.isEndCover.eventually_contMDiffAt hΨ.contMDiff hΨ.map_add_one (fun _ => hG.map_eq)
    (fun _ => hG.contDiffAt) hb).self_of_nhds.continuousAt

/-- Ends without common points over compact sets have none either after a small push. -/
theorem IsBraidEnd.eventually_ne_pushedPoint [T2Space M] (hG : IsBraidEnd T Ψ σ G p a x₀ R g)
    (hG' : IsBraidEnd T Ψ σ G' p' a' x₀ R' g') (hc : IsTubeChart γ Ψ ρ N κ η)
    (hΨ : IsOrbitTube α γ T Ψ) (hP : IsMotion P ψ) {Q Q' : Set ℂ} (hQ : IsCompact Q)
    (hQ' : IsCompact Q') (hQx : ∀ b ∈ Q, x₀ < b.re)
    (hQx' : ∀ b ∈ Q', x₀ < b.re ∧ (G' (R' b)).2 ∈ N)
    (h : ∀ b ∈ Q, ∀ b' ∈ Q', G (R b) ≠ G' (R' b')) : ∀ᶠ q : ℝ × ℂ in 𝓝 0,
      ∀ r ∈ Q ×ˢ Q', G (R r.1) ≠ pushedPoint Ψ κ η P q.1 q.2 (G' (R' r.2)) := by
  refine (hQ.prod hQ').eventually_forall_of_forall_eventually (P := fun (q : ℝ × ℂ) (r : ℂ × ℂ) =>
    G (R r.1) ≠ pushedPoint Ψ κ η P q.1 q.2 (G' (R' r.2))) fun r hr => ?_
  have h1 : P (0 : ℝ) (G' (R' r.2)).2 ∈ N := by
    rw [hP.map_zero]
    exact (hQx' _ hr.2).2
  have h2 : ContinuousAt (fun x : (ℝ × ℂ) × ℂ × ℂ => G (R x.2.1)) (0, r) :=
    ((hG.continuousAt hΨ (hQx _ hr.1)).comp (hG.isEndCover.continuousAt (hQx _ hr.1))).comp
      (f := fun x : (ℝ × ℂ) × ℂ × ℂ => x.2.1) (x := (0, r)) (by fun_prop)
  have h3 : ContinuousAt (fun x : (ℝ × ℂ) × ℂ × ℂ =>
      pushedPoint Ψ κ η P x.1.1 x.1.2 (G' (R' x.2.2))) (0, r) := by
    have h4 : ContinuousAt (fun x : (ℝ × ℂ) × ℂ × ℂ => (x.1, G' (R' x.2.2))) (0, r) :=
      continuousAt_fst.prodMk (((hG'.continuousAt hΨ (hQx' _ hr.2).1).comp
        (hG'.isEndCover.continuousAt (hQx' _ hr.2).1)).comp
          (f := fun x : (ℝ × ℂ) × ℂ × ℂ => x.2.2) (x := (0, r)) (by fun_prop))
    exact ContinuousAt.comp (x := ((0, r) : (ℝ × ℂ) × ℂ × ℂ))
      (f := fun x : (ℝ × ℂ) × ℂ × ℂ => (x.1, G' (R' x.2.2)))
      (g := fun x : (ℝ × ℂ) × ℝ × M => pushedPoint Ψ κ η P x.1.1 x.1.2 x.2)
      (hc.continuousAt_pushedPoint hΨ hP h1) h4
  refine (h2.ne_iff_eventually_ne h3).1 ?_
  have h4 := hc.pushedPoint_zero h1
  rw [hP.map_zero] at h4
  exact (h _ hr.1 _ hr.2).trans_eq h4.symm

/-- The surface which is shifted across the cylinder has as many common points with another one as
the surface which is pushed off the orbit by a motion. -/
theorem IsBraidEnd.hasIntersectionNumber_of_shift [T2Space M] [T2Space D] [T2Space D']
    [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']
    (hG : IsBraidEnd T Ψ σ G p a x₀ R g) (hG' : IsBraidEnd T Ψ σ G' p' a' x₀ R' g')
    (hc : IsTubeChart γ Ψ ρ N κ η) (hΨ : IsOrbitTube α γ T Ψ) (hT : 0 < T) (hP : IsMotion P ψ)
    (hx : x₀ < x₁) {r ε : ℝ} {e : ℂ}
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < r + r})
    (hg : ∀ b : ℂ, x₀ < b.re → ‖g b‖ < r)
    (hg' : ∀ s ∈ Icc 0 ε, ∀ b : ℂ, x₀ < b.re → P s (G' (R' b)).2 ∈ N ∧ ‖η (P s (G' (R' b)).2)‖ < r)
    (he : ‖e‖ < r) (he0 : 0 < e.re) (hε : 0 < ε) (hN : ∀ s ∈ Icc 0 ε, ∀ t, P s (γ t) ∈ N)
    (hpos : ∀ s ∈ Ioc 0 ε, ∀ t, 0 < (η (P s (γ t))).re)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ (Icc x₁ (x₁ + 1) ×ℂ Icc (0 : ℝ) a) ×ˢ
      (Icc x₁ (x₁ + 1) ×ℂ Icc (0 : ℝ) a'),
        G (R q.1) ≠ pushedPoint Ψ κ η P (t * ε) ((1 - t) * e) (G' (R' q.2)))
    (h : HasIntersectionNumber α ((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) G
      (fun w => pushedPoint Ψ κ η P 0 e (G' w)) W) :
    HasIntersectionNumber α ((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) G
      (fun w => ((G' w).1, P ε (G' w).2)) W := by
  have htε {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * ε ∈ Icc 0 ε :=
    ⟨mul_nonneg ht.1 hε.le, mul_le_of_le_one_left hε.le ht.2⟩
  have hr : 0 < r := (norm_nonneg _).trans_lt he
  -- the ends do not meet far out
  obtain ⟨X, hX⟩ : ∃ X, ∀ b b' : ℂ, X < b.re → X < b'.re → ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1,
      g b ≠ η (P (t * ε) (Ψ (θ, g' b'))) + (1 - t) * e := by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1
      (hc.eventually_ne hΨ hT hP he0 hN hpos hε)
    obtain ⟨X, hX, hX'⟩ := ((hG.eventually_norm_lt hδ).and (hG'.eventually_norm_lt hδ)).exists
    exact ⟨X, fun b b' hb hb' => h1 (g b, g' b') (mem_ball_zero_iff.2
      (max_lt (hX b hb) (hX' b' hb')))⟩
  have hcont : ContinuousOn (fun q : ℝ × D' => pushedPoint Ψ κ η P (q.1 * ε) ((1 - q.1) * e)
      (G' q.2)) (Icc 0 1 ×ˢ (R' '' {b | x₁ < b.re})) := by
    rintro ⟨t, -⟩ ⟨ht, b, hb, rfl⟩
    have h1 : ContinuousAt (fun q : ℝ × D' => (((q.1 * ε, (1 - q.1) * e), G' q.2) :
        (ℝ × ℂ) × ℝ × M)) (t, R' b) :=
      ContinuousAt.prodMk (by fun_prop)
        ((hG'.continuousAt hΨ (hx.trans hb)).comp (f := Prod.snd) (x := (t, R' b)) continuousAt_snd)
    exact (ContinuousAt.comp (x := (t, R' b))
      (f := fun q : ℝ × D' => (((q.1 * ε, (1 - q.1) * e), G' q.2) : (ℝ × ℂ) × ℝ × M))
      (g := fun x : (ℝ × ℂ) × ℝ × M => pushedPoint Ψ κ η P x.1.1 x.1.2 x.2)
      (hc.continuousAt_pushedPoint hΨ hP (hg' _ (htε ht) b (hx.trans hb)).1)
        h1).continuousWithinAt
  have h0 : HasIntersectionNumber α ((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) G
      (fun w => pushedPoint Ψ κ η P ((0 : ℝ) * ε) ((1 - (0 : ℝ)) * e) (G' w)) W := by
    simpa only [zero_mul, ofReal_zero, sub_zero, one_mul] using h
  have h1 := HasIntersectionNumber.of_homotopy (U := R '' {b | x₁ < b.re})
    (U' := R' '' {b | x₁ < b.re}) (G := fun _ => G)
    (H := fun t w => pushedPoint Ψ κ η P (t * ε) ((1 - t) * e) (G' w))
    ((hG.isEndCover.isOpen_image hx.le).prod (hG'.isEndCover.isOpen_image hx.le)) subset_rfl
    ?_ hcont ?_ h0
  · refine h1.congr (fun _ _ => rfl) ?_
    rintro ⟨-, -⟩ ⟨-, b, hb, rfl⟩
    rw [one_mul, ofReal_one, sub_self, zero_mul]
    exact hc.pushedPoint_zero (hg' ε ⟨hε.le, le_rfl⟩ b (hx.trans hb)).1
  · rintro ⟨t, -⟩ ⟨-, b, hb, rfl⟩
    exact ((hG.continuousAt hΨ (hx.trans hb)).comp (f := Prod.snd) (x := (t, R b))
      continuousAt_snd).continuousWithinAt
  · refine (hG.mono hx.le).isEndCover.isCompact_common (hG'.mono hx.le).isEndCover
      (H := fun t w => pushedPoint Ψ κ η P (t * ε) ((1 - t) * e) (G' w)) (x₂ := x₁ + 1) (x₃ := X)
      (lt_add_one x₁) (fun z ⟨b, hb, hz⟩ => hz ▸
        (hG.continuousAt hΨ (hx.trans hb)).continuousWithinAt) hcont ?_
    intro t ht b b' hb hb' hba hba' h2
    have h3 := hg' _ (htε ht) b' (hx.trans hb')
    have h4 : ‖η (P (t * ε) (G' (R' b')).2) + (1 - t : ℝ) * e‖ < r + r := by
      refine (norm_add_le _ _).trans_lt (add_lt_add h3.2 ?_)
      rw [norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans_lt he
    obtain ⟨h5, h6⟩ := hc.eq_of_tubePoint_eq hΨ.map_add_one hinj
      (lt_add_of_lt_of_pos (hg b (hx.trans hb)) hr) h3.1 (by simpa using h4)
        ((hG.map_eq (hx.trans hb)).symm.trans h2)
    rw [hG'.map_eq (hx.trans hb')] at h5 h6
    have h7 : b.re = b'.re :=
      mul_left_cancel₀ hT.ne' (mul_left_cancel₀ (by exact_mod_cast σ.isUnit.ne_zero) h5)
    have h8 : b'.re ∈ Icc (x₁ + 1) X := by
      constructor
      · by_contra! h9
        exact hQ t ht (b, b') ⟨⟨⟨hb.le, h7.trans_le h9.le⟩, hba⟩, ⟨hb'.le, h9.le⟩, hba'⟩ h2
      · by_contra! h9
        exact hX b b' (h7 ▸ h9) h9 _ t ht h6
    exact ⟨h7 ▸ h8, h8⟩

/-- **The common points of an end and a pushed end.**  They turn round each other as often as the
strands of the ends do. -/
theorem IsBraidEnd.eventually_hasIntersectionNumber [T2Space M] [T2Space D] [T2Space D']
    [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D'] (hα : IsContactForm o α)
    (hΨ : IsDirectedTube α ψ γ T Ψ) (hP : IsMotion P ψ)
    (hG : IsBraidEnd T Ψ σ G p a x₀ R g) (hG' : IsBraidEnd T Ψ σ G' p' a' x₀ R' g')
    (hW : ∀ᶠ x : ℝ in atTop, Ends.HasWinding (fun τ => ∏ q : Fin a × Fin a',
      strandDifference g g' 0 (q.1, q.2) (x + τ * I)) 1 W) :
    ∀ᶠ x₁ in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasIntersectionNumber α
      ((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) G (fun w => ((G' w).1, P ε (G' w).2))
        (-W) := by
  have hT := hΨ.isReebOrbit.1
  have hO := hΨ.toIsOrbitTube
  obtain ⟨ρ₀, N, κ, η, hc⟩ := hO.exists_isTubeChart hΨ.isReebOrbit
  -- the size of the neighbourhoods
  obtain ⟨r, hr, hrρ, hinj, hvol⟩ : ∃ r > 0, r + r ≤ ρ₀ ∧
      InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < r + r} ∧
      ∀ w : ℂ, ‖w‖ < r + r → ∀ b : ℂ, 0 < volume α (tubePoint T Ψ σ (b, w)).2
        ![tubePointDeriv T Ψ σ (b, w) (1, 0), tubePointDeriv T Ψ σ (b, w) (I, 0),
          tubePointDeriv T Ψ σ (b, w) (0, 1), tubePointDeriv T Ψ σ (b, w) (0, I)] := by
    obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1
      (hO.eventually_volume_tubePointDeriv_pos hα hT σ)
    refine ⟨min ρ₀ ρ₁ / 2, half_pos (lt_min hc.pos hρ₁), (add_halves _).trans_le (min_le_left _ _),
      ?_, fun w hw => ?_⟩
    · rw [add_halves]
      exact hc.injOn.mono (ofPred_subset_ofPred.2 fun q hq =>
        ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩)
    · rw [add_halves] at hw
      exact h1 w (mem_ball_zero_iff.2 (hw.trans_le (min_le_right _ _)))
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually_mem hO hT hP hr)
  obtain ⟨X, hX0, hX⟩ : ∃ X ≥ x₀, ∀ b : ℂ, X < b.re → ‖g b‖ < min r δ ∧ ‖g' b‖ < min r δ ∧
      Ends.HasWinding (fun τ => ∏ q : Fin a × Fin a',
        strandDifference g g' 0 (q.1, q.2) (b.re + τ * I)) 1 W := by
    obtain ⟨X, h1, h2, h3, h4⟩ := ((hG.eventually_norm_lt (lt_min hr hδ)).and
      ((hG'.eventually_norm_lt (lt_min hr hδ)).and
        ((eventually_forall_ge_atTop.2 hW).and (eventually_ge_atTop x₀)))).exists
    exact ⟨X, h4, fun b hb => ⟨h1 b hb, h2 b hb, h3 _ hb.le⟩⟩
  replace hG := hG.mono hX0
  replace hG' := hG'.mono hX0
  filter_upwards [eventually_gt_atTop X] with x₁ hx₁
  have hgr {b : ℂ} (hb : X < b.re) : ‖g b‖ < r ∧ ‖g' b‖ < r :=
    ⟨(hX b hb).1.trans_le (min_le_left _ _), (hX b hb).2.1.trans_le (min_le_left _ _)⟩
  have hmem {b : ℂ} (hb : X < b.re) {s : ℝ} (hs : |s| < δ) :
      P s (G' (R' b)).2 ∈ N ∧ ‖η (P s (G' (R' b)).2)‖ < r := by
    rw [hG'.map_eq hb]
    exact hnear (s, g' b) (mem_ball_zero_iff.2 (max_lt hs ((hX b hb).2.1.trans_le
      (min_le_right _ _)))) _
  -- there are no common points near the border
  have hQ (a : ℕ) : IsCompact (Icc x₁ (x₁ + 1) ×ℂ Icc (0 : ℝ) a) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hQX {a : ℕ} {b : ℂ} (hb : b ∈ Icc x₁ (x₁ + 1) ×ℂ Icc (0 : ℝ) a) : X < b.re :=
    hx₁.trans_le hb.1.1
  obtain ⟨δ', hδ', hstrip⟩ := Metric.eventually_nhds_iff_ball.1
    (hG.eventually_ne_pushedPoint hG' hc hO hP (hQ a) (hQ a') (fun b hb => hQX hb)
      (fun b hb => ⟨hQX hb, by simpa [hP.map_zero] using (hmem (hQX hb) (s := 0) (by simpa)).1⟩)
      fun b hb b' hb' => hG.ne hG' hO.map_add_one hT hinj (hQX hb) (hQX hb')
        (lt_add_of_lt_of_pos (hgr (hQX hb)).1 hr) (lt_add_of_lt_of_pos (hgr (hQX hb')).2 hr)
          (hX b (hQX hb)).2.2)
  -- the common points with the shifted surface
  obtain ⟨e, heV, he0, hreg, B, hB, hsum⟩ := exists_strandDifference hx₁
    (fun b hb => (hG.contDiffAt hb).of_le (by simp))
    (fun b hb => (hG'.contDiffAt hb).of_le (by simp)) hG.periodic hG'.periodic hG.tendsto
    hG'.tendsto (W := W) (by simpa using (hX x₁ (by simpa)).2.2)
    (Metric.ball_mem_nhds 0 (lt_min hr hδ'))
  obtain ⟨he, he'⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 heV)
  have hcount : HasIntersectionNumber α ((R '' {b | x₁ < b.re}) ×ˢ (R' '' {b | x₁ < b.re})) G
      (fun w => pushedPoint Ψ κ η P 0 e (G' w)) (-W) := by
    rw [← hsum]
    refine hO.hasIntersectionNumber_graphs hT hinj hvol hG.isEndCover hG'.isEndCover hx₁
      (fun b hb => ⟨hG.contDiffAt hb, lt_add_of_lt_of_pos (hgr hb).1 hr⟩) hG.periodic
      (fun b hb => ⟨hG'.contDiffAt hb, (norm_add_le _ _).trans_lt (add_lt_add (hgr hb).2 he)⟩)
      hG'.periodic (fun _ => hG.map_eq) (fun b hb => ?_) hreg hB
    rw [hG'.map_eq hb]
    exact hc.pushedPoint_tubePoint hO.map_add_one hP.map_zero
      ((lt_add_of_lt_of_pos (hgr hb).2 hr).trans_le hrρ) e
  obtain ⟨ε₁, hε₁, hpos⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hc.eventually_re_pos hα hΨ hP)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ (lt_min hδ hδ'))] with ε ⟨hε, hε'⟩
  obtain ⟨h1, h2, h3⟩ : ε < ε₁ ∧ ε < δ ∧ ε < δ' := by simpa using hε'
  have hs {s : ℝ} (hs : s ∈ Icc 0 ε) : |s| < δ := (abs_of_nonneg hs.1).trans_lt (hs.2.trans_lt h2)
  refine hG.hasIntersectionNumber_of_shift hG' hc hO hT hP hx₁ hinj (fun b hb => (hgr hb).1)
    (fun s h b hb => hmem hb (hs h)) he he0 hε (fun s h t => ?_)
    (fun s h => hpos ⟨h.1, h.2.trans h1.le⟩) (fun t ht => ?_) hcount
  · have h4 := (hnear (s, 0) (mem_ball_zero_iff.2 (max_lt (hs h) (by simpa))) (t / T)).1
    rwa [hO.map_zero, mul_div_cancel₀ _ hT.ne'] at h4
  · refine hstrip (t * ε, (1 - t) * e) (mem_ball_zero_iff.2 (max_lt ?_ ?_))
    · rw [Real.norm_of_nonneg (mul_nonneg ht.1 hε.le)]
      exact (mul_le_of_le_one_left hε.le ht.2).trans_lt h3
    · rw [norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans_lt he'

variable {u v : Parametrisation M} {z : u.Domain} {z' : v.Domain} {h h' : ℝ × ℝ → ℂ}

/-- **The linking number of two ends** at one orbit: the strands of the ends turn round each other
as often as the ends meet when one of them is pushed off the orbit. -/
theorem IsBraidEnd.hasEndNumber [T2Space M] [T2Space u.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {R : ℂ → u.Domain} {R' : ℂ → v.Domain}
    (hα : IsContactForm o α) (hΨ : IsDirectedTube α ψ γ T Ψ)
    (hG : IsBraidEnd T Ψ σ u.map z a x₀ R g)
    (hG' : IsBraidEnd T Ψ σ v.map z' a' x₁ R' g')
    (hW : ∀ᶠ x : ℝ in atTop, Ends.HasWinding (fun τ => ∏ q : Fin a × Fin a',
      strandDifference g g' 0 (q.1, q.2) (x + τ * I)) 1 W) : HasEndNumber α ψ u v z z' (-W) := by
  replace hG := hG.mono (le_max_left x₀ x₁)
  replace hG' := hG'.mono (le_max_right x₀ x₁)
  refine ⟨?_, fun P hP N hN N' hN' => ?_⟩
  · obtain ⟨ρ, N, κ, η, hc⟩ := hΨ.exists_isTubeChart hΨ.isReebOrbit
    obtain ⟨x, ⟨U, -, hU, hz, h1⟩, ⟨U', -, hU', hz', h1'⟩, h2, h2', h3, h4⟩ :=
      ((hG.isEndCover.eventually_exists_isOpen univ_mem).and
        ((hG'.isEndCover.eventually_exists_isOpen univ_mem).and
          ((hG.eventually_norm_lt hc.pos).and ((hG'.eventually_norm_lt hc.pos).and
            ((eventually_forall_ge_atTop.2 hW).and (eventually_ge_atTop _)))))).exists
    refine ⟨U, hU.mem_nhds hz, U', hU'.mem_nhds hz', ?_⟩
    rw [h1, h1']
    rintro - ⟨b, hb, rfl⟩ - ⟨b', hb', rfl⟩
    exact hG.ne hG' hΨ.map_add_one hΨ.isReebOrbit.1 hc.injOn (h4.trans_lt hb) (h4.trans_lt hb')
      (h2 b hb) (h2' b' hb') (h3 _ (le_of_lt hb))
  · obtain ⟨x, ⟨U, hUN, hU, hz, h1⟩, ⟨U', hUN', hU', hz', h1'⟩, h2⟩ :=
      ((hG.isEndCover.eventually_exists_isOpen hN).and
        ((hG'.isEndCover.eventually_exists_isOpen hN').and
          (hG.eventually_hasIntersectionNumber hα hΨ hP hG' hW))).exists
    refine ⟨U, hUN, U', hUN', hU, hU', hz, hz', ?_⟩
    rw [h1, h1']
    exact h2

/-- **An end of a curve** is the graph of a braid. -/
theorem IsGraphEnd.exists_isBraidEnd [T2Space M] [IsManifold 𝓘(ℂ) ω u.Domain]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hΨ : IsFramedTube α J ψ γ T Ψ K)
    (hu : IsGraphEnd T Ψ K u z σ a h) : ∃ (x₀ : ℝ) (R : ℂ → u.Domain) (g : ℂ → ℂ),
      IsBraidEnd T Ψ σ u.map z a x₀ R g ∧
        ∀ b : ℂ, x₀ < b.re → g b = h (b.re / a, b.im / a) := by
  obtain ⟨x₀, R, hR, hmap⟩ := hu.exists_isEndCover hα hn hΨ
  obtain ⟨δ, hδ, hd⟩ := hu.exists_hasDecay
  obtain ⟨s₁, hs₁⟩ := hd.exists_contDiffOn
  obtain ⟨-, -, w, -, ⟨⟨s₂, hs₂⟩, -, -⟩, -⟩ := hu.exists_isSheet
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 hu.pos
  obtain ⟨X, hX0, hX1, hX2⟩ : ∃ X, x₀ ≤ X ∧ s₁ * a ≤ X ∧ s₂ * a ≤ X :=
    ⟨max x₀ (max (s₁ * a) (s₂ * a)), by simp⟩
  have h1 : ContDiff ℝ ∞ fun b : ℂ => (b.re / a, b.im / a) :=
    (reCLM.contDiff.div_const _).prodMk (imCLM.contDiff.div_const _)
  have h2 {b : ℂ} (hb : X < b.re) : (fun b : ℂ => if X < b.re then h (b.re / a, b.im / a) else 0)
      =ᶠ[𝓝 b] fun b => h (b.re / a, b.im / a) :=
    ((isOpen_lt continuous_const continuous_re).eventually_mem hb).mono fun b hb => if_pos hb
  refine ⟨X, R, fun b => if X < b.re then h (b.re / a, b.im / a) else 0, ⟨hR.mono hX0, fun hb => ?_,
    fun {b} hb => ?_, fun b => ?_, ?_⟩, fun b hb => if_pos hb⟩
  · rw [if_pos hb, hmap _ (hX0.trans_lt hb)]
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (h2 hb)
    exact (hs₁.contDiffAt ((Ends.isOpen_lt_fst s₁).mem_nhds
      ((lt_div_iff₀ ha).2 (hX1.trans_lt hb)))).comp b h1.contDiffAt
  · have h3 : (b + a * I).re = b.re := by simp
    have h4 : (b + a * I).im / a = b.im / a + 1 := by simp [add_div, ha.ne']
    rw [h3, h4]
    split_ifs with hb
    · exact hs₂ _ _ ((lt_div_iff₀ ha).2 (hX2.trans_lt hb))
    · rfl
  · have h3 : Tendsto (fun b : ℂ => (b.re / a, b.im / a)) (comap re atTop)
        (comap Prod.fst atTop) := tendsto_comap_iff.2 (tendsto_comap.atTop_div_const ha)
    exact ((hd.tendsto hδ).comp h3).congr' ((tendsto_comap.eventually (eventually_gt_atTop X)).mono
      fun b hb => (if_pos hb).symm)

/-- The linking number of two ends of curves at one orbit. -/
theorem IsGraphEnd.hasEndNumber [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hΨ : IsFramedTube α J ψ γ T Ψ K) (hcu : u.IsCurve α J)
    (hcv : v.IsCurve α J) (hu : IsGraphEnd T Ψ K u z σ a h) (hv : IsGraphEnd T Ψ K v z' σ a' h')
    {W : ℤ} (hW : ∀ᶠ x in atTop, Ends.HasWinding (fun τ => ∏ i : Fin a, ∏ k : Fin a',
      (Ends.strand h a i (x, τ) - Ends.strand h' a' k (x, τ))) 1 W) :
    HasEndNumber α ψ u v z z' (-W) := by
  obtain ⟨-, _, -, _, -⟩ := hcu
  obtain ⟨-, _, -, _, -⟩ := hcv
  obtain ⟨x₀, R, g, hG, hg⟩ := hu.exists_isBraidEnd hα hn hΨ
  obtain ⟨x₀', R', g', hG', hg'⟩ := hv.exists_isBraidEnd hα hn hΨ
  refine hG.hasEndNumber hα (hΨ.isDirectedTube hα hJ) hG' ?_
  filter_upwards [hW, eventually_gt_atTop x₀, eventually_gt_atTop x₀'] with x hx hx0 hx0'
  convert hx using 2 with τ
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
  rw [strandDifference, add_zero, hg _ (by simpa), hg' _ (by simpa)]
  simp [Ends.strand]

end EmbeddedContact

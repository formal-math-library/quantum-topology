/-
Near bare maps without double points in a compact set, points of the domain with near images in this
set are joined by small sets.
-/
import Canon.Lemmas.BareCurves.CompactMaps
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.NearValues

/-!
# Thin bare maps

A bare map is thin near a compact set `C` if points with images near the same point of `C` lie in a
connected set with a small image: no two sheets meet near `C`.  Maps without double points in `C`
are thin, and so are the nearly holomorphic maps near them that do not lose Euler characteristic.
For a compact set of maps this is uniform.

## Main definitions

* `BareCurves.IsThin`: thin bare maps.

## Main results

* `BareCurves.exists_isThin`: bare maps without double points in `C`.
* `BareCurves.exists_isOpen_isThin`: a neighbourhood of a compact set of such maps.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  {L : Set X} {V : Type} [NormedAddCommGroup V] {w : X → V}

/-- Points of the domain of `v` whose images are nearer than `δ` to one point of `C` lie in a
connected set whose image is smaller than `η`. -/
def IsThin (w : X → V) (C : Set X) (η δ : ℝ) (v : BareMap L) : Prop :=
  ∀ p z, ∀ c ∈ C, ‖w (v.toFun p) - w c‖ < δ → ‖w (v.toFun z) - w c‖ < δ →
    ∃ S, IsPreconnected S ∧ p ∈ S ∧ z ∈ S ∧ ∀ x ∈ S, ‖w (v.toFun x) - w (v.toFun p)‖ < η

variable {C : Set X}

theorem IsThin.mono {v : BareMap L} {η η' δ δ' : ℝ} (h : IsThin w C η δ v) (hη : η ≤ η')
    (hδ : δ' ≤ δ) : IsThin w C η' δ' v := fun p z c hc hp hz =>
  (h p z c hc (hp.trans_le hδ) (hz.trans_le hδ)).imp fun _ ⟨hS, hp, hz, h⟩ =>
    ⟨hS, hp, hz, fun x hx => (h x hx).trans_le hη⟩

/-- **Bare maps without double points** in `C` are thin. -/
theorem exists_isThin (hw : IsEmbedding w) (hC : IsCompact C) (hCL : Disjoint C L) {u : BareMap L}
    (hu : ∀ p q, u.toFun p = u.toFun q → p = q ∨ u.toFun p ∈ L) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, IsThin w C η δ u := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let f := w ∘ u.toFun
  have hf : Continuous f := hw.continuous.comp u.continuous_toFun
  have key (c : C) : ∃ r > 0, ∃ S, IsPreconnected S ∧ (∀ p, f p ∈ ball (w c) r → p ∈ S) ∧
      ∀ p ∈ S, f p ∈ ball (w c) (η / 2) := by
    obtain ⟨S, hS, hSo, hcS, hSη⟩ : ∃ S, IsPreconnected S ∧ IsOpen S ∧
        (∀ p, u.toFun p = c → p ∈ S) ∧ ∀ p ∈ S, f p ∈ ball (w c) (η / 2) := by
      by_cases h : ∃ p, u.toFun p = c
      · obtain ⟨p, hp⟩ := h
        refine ⟨connectedComponentIn (f ⁻¹' ball (w c) (η / 2)) p,
          isPreconnected_connectedComponentIn, (isOpen_ball.preimage hf).connectedComponentIn,
          fun q hq => ?_, connectedComponentIn_subset (f ⁻¹' ball (w c) (η / 2)) p⟩
        obtain rfl | h := hu p q (hp.trans hq.symm)
        · refine mem_connectedComponentIn ?_
          simpa [f, hp] using hη
        · exact absurd (hp ▸ h) (disjoint_left.1 hCL c.2)
      · exact ⟨∅, isPreconnected_empty, isOpen_empty, fun p hp => absurd ⟨p, hp⟩ h, by simp⟩
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 ((hSo.isClosed_compl.isCompact.image
      hf).isClosed.isOpen_compl.mem_nhds (x := w c) fun ⟨p, hp, h⟩ => hp (hcS p (hw.injective h)))
    exact ⟨r, hr, S, hS, fun p hp => by_contra fun h' => h hp ⟨p, h', rfl⟩, hSη⟩
  choose r hr S hS hrS hSη using key
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (hC.image hw.continuous)
    (fun c : C => isOpen_ball (x := w c) (ε := r c)) (by
      rintro _ ⟨c, hc, rfl⟩
      exact mem_iUnion.2 ⟨⟨c, hc⟩, mem_ball_self (hr _)⟩)
  refine ⟨δ, hδ, fun p z c hc hp hz => ?_⟩
  obtain ⟨c', hc'⟩ := h _ ⟨c, hc, rfl⟩
  rw [← mem_ball_iff_norm] at hp hz
  refine ⟨S c', hS c', hrS c' p (hc' hp), hrS c' z (hc' hz), fun x hx => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ (w c')).trans_lt ((add_lt_add (hSη c' x hx)
    (hSη c' p (hrS c' p (hc' hp)))).trans_eq (add_halves η))

/-- Maps near a thin map with the same domain are thin. -/
theorem IsThin.of_isHomeomorph {u v : BareMap L} {η δ ε : ℝ}
    (h : IsThin w C (η - 2 * ε) (δ + ε) u) {θ : u.carrier → v.carrier} (hθ : IsHomeomorph θ)
    (hv : ∀ p, ‖w (v.toFun (θ p)) - w (u.toFun p)‖ < ε) : IsThin w C η δ v := by
  have hu {p c} (hp : ‖w (v.toFun (θ p)) - w c‖ < δ) : ‖w (u.toFun p) - w c‖ < δ + ε := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (w (u.toFun p)) (w (v.toFun (θ p))) (w c)
    rw [norm_sub_rev (w (u.toFun p)) (w (v.toFun (θ p)))] at h₁
    linarith [hv p]
  intro p z c hc hp hz
  obtain ⟨p, rfl⟩ := hθ.surjective p
  obtain ⟨z, rfl⟩ := hθ.surjective z
  obtain ⟨S, hS, hpS, hzS, hSη⟩ := h p z c hc (hu hp) (hu hz)
  refine ⟨θ '' S, hS.image _ hθ.continuous.continuousOn, ⟨p, hpS, rfl⟩, ⟨z, hzS, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h₁ := dist_triangle4 (w (v.toFun (θ x))) (w (u.toFun x)) (w (u.toFun p))
    (w (v.toFun (θ p)))
  simp only [dist_eq_norm] at h₁
  rw [norm_sub_rev (w (u.toFun p)) (w (v.toFun (θ p)))] at h₁
  linarith [hv p, hv x, hSη x hx]

variable [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} [FiniteDimensional ℝ E] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X}

/-- **The maps near a compact set of maps** with Euler characteristic `m` and without double points
in `C` have at most this Euler characteristic, and those for which it is `m` are thin near `C` and
have the open property `Q`. -/
theorem exists_isOpen_isThin (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hC : IsCompact C)
    (hCi : Disjoint C (range i)) {m : ℤ} {A : Set (ℝ × BareMap (range i))}
    (hA : ∀ g : Ultrafilter (ℝ × BareMap (range i)), A ∈ g → ∃ x ∈ A, ↑g ≤ nearbyAt σ J x.1 x.2)
    (h₁ : ∀ x ∈ A, (∀ p q, x.2.toFun p = x.2.toFun q → p = q ∨ x.2.toFun p ∈ range i) ∧
      eulerCharacteristic x.2.carrier = m)
    {Q : ℝ × BareMap (range i) → Prop}
    (hQ : ∀ x ∈ A, ∃ G, IsMapOpen σ J G ∧ x ∈ G ∧ ∀ y ∈ G, Q y) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ G, IsOpen[mapTopology σ J (range i)] G ∧ A ⊆ G ∧ ∀ x ∈ G,
      eulerCharacteristic x.2.carrier ≤ m ∧
        (eulerCharacteristic x.2.carrier = m → IsThin w C η δ x.2 ∧ Q x) := by
  have : T2Space X := hw.isEmbedding.t2Space
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let := mapTopology σ J (range i)
  let G (δ : {δ : ℝ // 0 < δ}) : Set (ℝ × BareMap (range i)) :=
    {y | eulerCharacteristic y.2.carrier < m ∨ eulerCharacteristic y.2.carrier = m ∧
      (∃ ε > 0, IsThin w C (η - 2 * ε) (δ + 2 * ε) y.2) ∧
        ∃ G', IsMapOpen σ J G' ∧ y ∈ G' ∧ ∀ z ∈ G', Q z}
  have hG (δ) : IsOpen (G δ) := fun y hy P => by
    obtain ⟨K, hK, hK'⟩ := exists_compact_superset (isCompact_range y.2.continuous_toFun)
    have h₂ : ∀ᶠ q in nearly (σ y.1) (J y.1) y.2 P, ∀ p, q.1.toFun p ∈ K := by
      filter_upwards [(eventually_isCloseOff tendsto_id isOpen_univ (subset_univ _)
        (isOpen_interior.preimage continuous_snd) fun p => hK' ⟨p, rfl⟩).filter_mono inf_le_left]
        with q hq p
      obtain ⟨_, -, hp⟩ := hq.2.2 p (by simp)
      exact interior_subset hp
    have h₃ := eventually_map.1 (mem_iSup.1
      (eventually_eulerCharacteristic_le hw (hJ y.1) (hσ y.1) (hi y.1) hc hK y.2) P)
    obtain hy | ⟨hy, ⟨ε, hε, hη'⟩, G', hG', hyG', hQ'⟩ := hy
    · filter_upwards [h₂.prod_inr (𝓝 y.1), h₃.prod_inr (𝓝 y.1)] with q hq hq'
      exact .inl ((hq' hq).trans_lt hy)
    · have h₄ := eventually_exists_isHomeomorph hw (hJ y.1) (hσ y.1) (hi y.1) hc y.2 P isOpen_univ
        (subset_univ _) (U := {q | ‖w q.2 - w (y.2.toFun q.1)‖ < ε / 2})
        (isOpen_lt (((hw.isEmbedding.continuous.comp continuous_snd).sub
          ((hw.isEmbedding.continuous.comp y.2.continuous_toFun).comp continuous_fst)).norm)
            continuous_const) fun p => by simpa using half_pos hε
      filter_upwards [h₂.prod_inr (𝓝 y.1), h₃.prod_inr (𝓝 y.1), h₄.prod_inr (𝓝 y.1),
        hG' y hyG' P] with q hq hq' hθ hqG
      obtain h | h := ((hq' hq).trans hy.le).lt_or_eq
      · exact .inl h
      · obtain ⟨θ, hθ, -, hθ'⟩ := hθ (hy.trans h.symm).le
        exact .inr ⟨h, ⟨ε / 2, half_pos hε, IsThin.of_isHomeomorph (hη'.mono (by linarith)
          (by linarith)) hθ hθ'⟩, G', hG', hqG (hy.trans h.symm).le, hQ'⟩
  have hGm : Directed (· ⊆ ·) G := directed_of_isDirected_ge fun δ δ' h y hy =>
    hy.imp_right fun ⟨hy, ⟨ε, hε, h'⟩, hy'⟩ => ⟨hy, ⟨ε, hε, h'.mono le_rfl (by gcongr)⟩, hy'⟩
  obtain ⟨δ, hδ⟩ := (isCompact_of_forall_ultrafilter hA).elim_directed_cover G hG (fun x hx => by
    obtain ⟨δ, hδ, h⟩ := exists_isThin hw.isEmbedding hC hCi (h₁ x hx).1 (half_pos hη)
    refine mem_iUnion.2 ⟨⟨δ / 2, half_pos hδ⟩, .inr ⟨(h₁ x hx).2, ⟨min (η / 4) (δ / 4),
      lt_min (by linarith) (by linarith), h.mono ?_ ?_⟩, hQ x hx⟩⟩
    · linarith [min_le_left (η / 4) (δ / 4)]
    · linarith [min_le_right (η / 4) (δ / 4)]) hGm
  refine ⟨δ, δ.2, G δ, hG δ, hδ, fun x hx => ?_⟩
  obtain h | ⟨h, ⟨ε, hε, h'⟩, G', -, hxG, hQ'⟩ := hx
  · exact ⟨h.le, fun h' => absurd h' h.ne⟩
  · exact ⟨h.le, fun _ => ⟨h'.mono (by linarith) (by linarith), hQ' x hxG⟩⟩

end BareCurves

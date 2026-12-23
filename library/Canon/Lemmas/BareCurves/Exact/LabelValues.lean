/-
Lemmas only: the values of labels over compact sets.
-/
import Canon.Lemmas.BareCurves.Exact.CarriedLabels
import Canon.Lemmas.BareCurves.Labels.Near

/-!
# The values of labels

Let labels be locally constant over open sets of the target.  If their values over compact parts of
these sets lie in open sets of numbers, then so do the values for all maps nearby.

## Main results

* `BareCurves.IsTamedFamily.eventually_label_mem`: the values for nearby maps.
* `BareCurves.Labels.exists_comp`: smooth functions of labels.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Smooth functions of labels** are labels. -/
theorem Labels.exists_comp {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
    {J : T → EndoField E X} {L : Set X} {n : ℕ} {F F' : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (D : Labels σ J L n F) {f : F → F'}
    (hf : ContDiff ℝ ∞ f) : ∃ D' : Labels σ J L n F', ∀ t u k p,
      D'.label t u k p = f (D.label t u k p) := by
  refine ⟨⟨fun t u k p => f (D.label t u k p), fun t u k => hf.contMDiff.comp (D.contMDiff t u k),
    fun t u P O hO hP ε hε => ?_⟩, fun _ _ _ _ => rfl⟩
  have h1 (k) : IsCompact (range (D.label t u k)) := isCompact_range (D.contMDiff t u k).continuous
  have h2 (k) : ∃ δ > 0, ∀ x ∈ range (D.label t u k), ∀ y, ‖y - x‖ ≤ δ → ‖f y - f x‖ ≤ ε := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 ((h1 k).uniformContinuousAt_of_continuousAt f
      (fun _ _ => hf.continuous.continuousAt) (Metric.dist_mem_uniformity hε))
    refine ⟨δ / 2, half_pos hδ, fun x hx y hy => ?_⟩
    have h3 := h (a := x) (b := y) (by rw [dist_comm, dist_eq_norm]; linarith) hx
    rw [← dist_eq_norm, dist_comm]
    exact h3.le
  choose δ hδ h3 using h2
  obtain ⟨r, hr, h4⟩ : ∃ r, (∀ k, r ≤ δ k) ∧ 0 < r := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, r ≤ δ k := eventually_all.2 fun k =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hδ k))
    exact (h1.and self_mem_nhdsWithin).exists
  filter_upwards [D.continuity t u P O hO hP r h4] with q ⟨π, hπ⟩
  exact ⟨π, fun k p hp => h3 k _ (mem_range_self p) _ ((hπ k p hp).trans (hr k))⟩

variable {T : Type} [NormedAddCommGroup T]
  [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {N n : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **The values of labels** that are locally constant over the open sets `W j`. -/
theorem IsTamedFamily.eventually_label_mem (h : IsTamedFamily w σ J J₀ i)
    {a : Labels σ J (range i) n (Fin N → ℝ)} {W : Fin N → Set X} (hW : ∀ j, IsOpen (W j))
    {C : Fin N → Set X} (hC : ∀ j, IsCompact (C j) ∧ C j ⊆ W j) {B : Set (Fin N)} {t : T}
    {u : BareMap (range i)}
    (ha : ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, a.label q.1 q.2 k p' j = a.label q.1 q.2 k p j) {U : Fin N → Set ℝ}
    (hU : ∀ j, IsOpen (U j)) (hu : ∀ j ∈ B, ∀ k p, u.toFun p ∈ C j → a.label t u k p j ∈ U j) :
    ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ C j →
      a.label q.1 q.2 k p j ∈ U j := by
  obtain ⟨G, hG, huG, ha⟩ := eventually_nearLevel_iff.1 ha
  suffices h0 : IsMapOpen σ J {q ∈ G | ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ C j →
      a.label q.1 q.2 k p j ∈ U j} from
    eventually_nearLevel_iff.2 ⟨_, h0, ⟨huG, hu⟩, fun q hq => hq.2⟩
  clear * - h hW hC hU hG ha
  rintro ⟨t, u⟩ ⟨huG, hu⟩ P
  have ha' : ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, a.label q.1 q.2 k p' j = a.label q.1 q.2 k p j :=
    eventually_nearLevel_iff.2 ⟨G, hG, huG, ha⟩
  have hu' := u.continuous_toFun
  have key (k : Fin n) : ∀ᶠ x in a.near t u k P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier → ∀ j ∈ B, ∀ p,
        x.1.2.1.toFun p ∈ C j → a.label x.1.1 x.1.2.1 x.2 p j ∈ U j := by
    -- the points with the same labels as points over `C j`
    let K (j) : Set ℝ := (fun p => a.label t u k p j) '' (u.toFun ⁻¹' C j)
    let D (j) : Set u.carrier := {p | u.toFun p ∈ W j ∧ a.label t u k p j ∈ K j}
    have hK (j) : IsCompact (K j) := ((hC j).1.isClosed.preimage hu').isCompact.image
      ((continuous_apply j).comp (a.contMDiff t u k).continuous)
    have hD : ∀ j ∈ B, IsOpen (D j) := fun j hj => isOpen_iff_mem_nhds.2 fun p hp => by
      filter_upwards [((hW j).preimage hu').mem_nhds hp.1, self_of_nearLevel ha' j hj k p hp.1]
        with p' h1 h2 using ⟨h1, h2 ▸ hp.2⟩
    obtain ⟨ε, h1, hε⟩ : ∃ ε, (∀ j ∈ B, cthickening ε (K j) ⊆ U j) ∧ 0 < ε := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ B, cthickening ε (K j) ⊆ U j := by
        refine (eventually_all_finite B.toFinite).2 fun j hj => ?_
        obtain ⟨δ, hδ, h1⟩ := (hK j).exists_cthickening_subset_open (hU j) (by
          rintro _ ⟨p, hp, rfl⟩
          exact hu j hj k p hp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hδ)] with ε hε
          using (cthickening_mono hε _).trans h1
      exact (h1.and self_mem_nhdsWithin).exists
    have h2 : IsOpen (⋂ j ∈ B, {x : u.carrier × X | x.2 ∉ C j ∨ x.1 ∈ D j}) :=
      B.toFinite.isOpen_biInter fun j hj =>
        ((hC j).1.isClosed.isOpen_compl.preimage continuous_snd).union
          ((hD j hj).preimage continuous_fst)
    have h3 (p) : (p, u.toFun p) ∈ ⋂ j ∈ B, {x : u.carrier × X | x.2 ∉ C j ∨ x.1 ∈ D j} :=
      mem_iInter₂.2 fun j _ => or_iff_not_imp_left.2 fun hp =>
        ⟨(hC j).2 (not_not.1 hp), mem_image_of_mem _ (not_not.1 hp)⟩
    filter_upwards [h.eventually_exists_diffeomorph hW hC ha' k P
      (eventually_forall_mem_of_isHomeomorph u P h2 h3) hε] with x hx hχ j hj p hp
    obtain ⟨θ, hθ, h4⟩ := hx hχ
    obtain ⟨p, rfl⟩ := θ.surjective p
    obtain ⟨-, h5⟩ := (mem_iInter₂.1 (hθ θ.toHomeomorph.isHomeomorph p) j hj).resolve_left
      (not_not.2 hp)
    exact h1 j hj (mem_cthickening_of_dist_le _ _ _ _ h5 ((h4 j hj p hp).2))
  filter_upwards [hG _ huG P, Labels.eventually_exists_perm key] with q h1 ⟨π, h2⟩ hχ
  refine ⟨h1 hχ, fun j hj k p hp => ?_⟩
  simpa using h2 (π.symm k) hχ j hj p (by simpa using hp)

end BareCurves

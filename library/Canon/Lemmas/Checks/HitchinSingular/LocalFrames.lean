/-
Flat bundles over the irreducible locus near every class of flat connections.
-/
import Canon.Lemmas.Checks.HitchinSingular.ConeFrames
import Canon.Lemmas.Checks.HitchinSingular.FrameGluing
import Canon.Lemmas.Checks.HitchinSingular.StabiliserPaths
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts

/-!
# Flat bundles over the irreducible locus

Near every class of flat connections in `SU(n)`, reducible or not, the irreducible classes are those
of the tuples over a part of a cone, on which flat bundles are trivial, and a class belongs to a
connected orbit of the stabiliser.  So flat bundles over the irreducible locus are trivial near
every class, and hence trivial.

## Main results

* `HitchinSingular.exists_isFlatFrame_near`: flat bundles are trivial near every class.
* `HitchinSingular.isFlatAcyclic_irreducible`: they are trivial.
-/

open Filter Matrix Metric Set Topology FlatConnection FurtherTheory.Faithful LaszloCone
  QuantumRep.SUn
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {d : ZMod n}

section Cone

variable {a : Tuple g n} {σ : Harmonic a → Fin g × Fin 2 → suAlgebra n}
  {m : Harmonic a → suAlgebra n}

/-- The cone of a tuple is closed under scaling. -/
theorem smul_mem_cone (h : IsSlice a σ m) {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) {s : ℝ} (hs : s ≠ 0)
    {w : Harmonic a} (hw : w ∈ cone a) : s • w ∈ cone a := by
  obtain ⟨Ω, hΩ, -, -⟩ := h.exists_cupForm hz
  refine fun X => ⟨?_, fun h0 => (hw X).2 ?_⟩
  · rw [← hΩ, map_smul, map_smul, map_smul, _root_.smul_apply, hΩ, (hw X).1, smul_zero, smul_zero]
  · rw [map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left hs

/-- Flat bundles over the part of the cone in a ball are trivial. -/
theorem isFlatAcyclic_cone_inter {A : Type*} [CommGroup A] (hc : IsFlatAcyclic A (cone a))
    (hs : ∀ s : ℝ, 0 < s → ∀ w ∈ cone a, s • w ∈ cone a) {r : ℝ} (hr : 0 < r) :
    IsFlatAcyclic A (cone a ∩ closedBall 0 r) := by
  have h0 : ∀ w : Harmonic a, 0 < max r ‖w‖ := fun w => lt_max_of_lt_left hr
  refine isFlatAcyclic_of_retract hc (f := id) (r := fun w => (r / max r ‖w‖) • w) continuousOn_id
    inter_subset_left ?_ (fun w hw => ⟨hs _ (div_pos hr (h0 w)) w hw, ?_⟩) fun w hw => ?_
  · exact ((continuous_const.div (continuous_const.max continuous_norm) fun w =>
      (h0 w).ne').smul continuous_id).continuousOn
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hr (h0 w)).le,
      div_mul_eq_mul_div, div_le_iff₀ (h0 w)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  · show (r / max r ‖w‖) • w = w
    rw [max_eq_left (mem_closedBall_zero_iff.1 hw.2), div_self hr.ne', one_smul]

end Cone

/-- The value at the relator that belongs to the degree is not changed by conjugations. -/
theorem lift_conjTuple_eq_iff {b : Tuple g n} {k : specialUnitaryGroup (Fin n) ℂ} :
    FreeGroup.lift (conjTuple k b) (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1 ↔
      FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1 := by
  have h := Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 k
  rw [lift_conjTuple, mul_inv_eq_iff_eq_mul, ← h, mul_right_inj]

/-- **Flat bundles over the irreducible locus are trivial near every class**, unless the genus and
`n` are two. -/
theorem exists_isFlatFrame_near {A : Type*} [CommGroup A] (hg : 2 ≤ g) (hn : 0 < n)
    (hgn : g = 2 → 3 ≤ n) {c : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → A}
    (hc : IsFlatCocycle c (irreducibleModuli g n d)) (m : SpecialUnitaryModuli g n d) :
    ∃ O ∈ 𝓝 m, ∃ b, IsFlatFrame c (O ∩ irreducibleModuli g n d) b := by
  have : NeZero n := ⟨hn.ne'⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  obtain ⟨ρ, rfl⟩ := Quotient.mk''_surjective m
  let a : Tuple g n := fun x => ρ.1 (some x)
  have ha : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1 :=
    lift_variety ρ
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1 :=
    ⟨_, congrArg Subtype.val ha⟩
  have hr := wordAd_of_eq_smul_one hz
  obtain ⟨σ, m, h⟩ := exists_isSlice hz
  obtain ⟨Ω, hΩ, -, -⟩ := h.exists_cupForm hz
  obtain ⟨r, τ, hτ⟩ := h.exists_isQuadraticSlice hz (fun _ => eq_zero_of_cupForm hr)
  have hτr : ∀ w ∈ ball (0 : Harmonic a) r, FreeGroup.lift (τ w) (FreeGroup.mk (surfaceWord g)) =
      (specialUnitaryCentre n d).1 ↔
        ∀ X : LinearMap.ker (orbitMap a), cupForm a (harmonicBracket X w).1 w.1 = 0 :=
    fun w hw => ha ▸ hτ.lift_eq_iff w hw
  let Z : Set (Harmonic a) := {w | ∀ X : LinearMap.ker (orbitMap a),
    cupForm a (harmonicBracket X w).1 w.1 = 0}
  have hZ : IsClosed Z := by
    simp only [Z, ← hΩ, ofPred_forall]
    exact isClosed_iInter fun X => isClosed_eq
      ((Ω.continuous.comp (harmonicBracket X).continuous).clm_apply continuous_id) continuous_const
  have := FiniteDimensional.proper ℝ (Harmonic a)
  set K : Set (Harmonic a) := Z ∩ closedBall 0 (r / 2) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_left hZ
  have hKr : ∀ w ∈ K, w ∈ ball 0 r := fun w hw =>
    closedBall_subset_ball (half_lt_self hτ.pos) hw.2
  have hG : ∀ w, ∃ ρ' : centralHolonomyVariety g _ (specialUnitaryCentre n d),
      w ∈ K → (fun x => ρ'.1 (some x)) = τ w := fun w => by
    by_cases hw : w ∈ K
    · obtain ⟨ρ', h1⟩ := exists_variety ((hτr w (hKr w hw)).2 hw.1)
      exact ⟨ρ', fun _ => funext h1⟩
    · exact ⟨ρ, fun h1 => absurd h1 hw⟩
  choose G hG using hG
  have hf : ContinuousOn (fun w => (Quotient.mk'' (G w) : SpecialUnitaryModuli g n d)) K :=
    fun w hw => by
      refine isOpenQuotientMap_mk.continuous.continuousAt.comp_continuousWithinAt ?_
      rw [ContinuousWithinAt, isEmbedding_generators.isInducing.tendsto_nhds_iff, hG w hw]
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun w' hw' => (hG w' hw').symm) ?_
      exact tendsto_pi_nhds.2 fun x => tendsto_subtype_rng.2
        (hτ.contDiffAt w (hKr w hw) x).continuousAt.continuousWithinAt
  have hmem : ∀ w ∈ K, (Quotient.mk'' (G w) : SpecialUnitaryModuli g n d) ∈
      irreducibleModuli g n d ↔ w ∈ cone a := fun w hw => by
    rw [mk_mem_irreducibleModuli_iff, hG w hw, hτ.isIrreducible_iff hn (hKr w hw)]
    exact ⟨fun h1 X => ⟨hw.1 X, h1 X⟩, fun h1 X => (h1 X).2⟩
  have hcone : K ∩ (fun w => (Quotient.mk'' (G w) : SpecialUnitaryModuli g n d)) ⁻¹'
      irreducibleModuli g n d = cone a ∩ closedBall 0 (r / 2) := by
    ext w
    exact ⟨fun hw => ⟨(hmem w hw.1).1 hw.2, hw.1.2⟩, fun hw =>
      have hw' : w ∈ K := ⟨fun X => (hw.1 X).1, hw.2⟩
      ⟨hw', (hmem w hw').2 hw.1⟩⟩
  have hfib : ∀ w ∈ K, K ∩ (fun w => (Quotient.mk'' (G w) : SpecialUnitaryModuli g n d)) ⁻¹'
      {Quotient.mk'' (G w)} = range fun k : stabiliser a => harmonicAd k w := fun w hw => by
    ext w'
    constructor
    · rintro ⟨hw', h1⟩
      obtain ⟨k, hk⟩ := mk_eq_iff_conjTuple.1 (Eq.symm h1)
      rw [hG w hw, hG w' hw'] at hk
      obtain ⟨hk', h2⟩ := hτ.eq_of_conj w (hKr w hw) w' (hKr w' hw') k hk
      exact ⟨⟨k, hk'⟩, h2.symm⟩
    · rintro ⟨k, rfl⟩
      have h1 := hτ.equivariant w (hKr w hw) k
      have h2 : harmonicAd k w ∈ ball (0 : Harmonic a) r := by simpa using hKr w hw
      have h3 : harmonicAd k w ∈ K := by
        refine ⟨(hτr _ h2).1 ?_, by simpa using hw.2⟩
        rw [h1, lift_conjTuple_eq_iff]
        exact (hτr w (hKr w hw)).2 hw.1
      refine ⟨h3, Eq.symm (mk_eq_iff_conjTuple.2 ⟨k.1, ?_⟩)⟩
      rw [hG _ h3, hG w hw, h1]
  refine ⟨_, ?_, exists_isFlatFrame_of_isCompact hKc hf isOpen_irreducibleModuli ?_ ?_ hc⟩
  · obtain ⟨p, hp, hp'⟩ := hτ.exists_conj
    have h1 : Tendsto (fun b => (p b).2) (𝓝 a) (𝓝 0) := (continuous_snd.tendsto' 0 0 rfl).comp
      (hp.trans_tendsto ((continuous_values.sub continuous_const).tendsto' _ _ (sub_self _)))
    have h2 : ∀ᶠ ρ' in 𝓝 ρ, ∃ w ∈ K,
        (Quotient.mk'' (G w) : SpecialUnitaryModuli g n d) = Quotient.mk'' ρ' := by
      filter_upwards [(isEmbedding_generators.continuous.tendsto ρ).eventually (hp'.and
        (h1.eventually (closedBall_mem_nhds 0 (half_pos hτ.pos))))] with ρ' ⟨h3, h4⟩
      have h5 := h3 ((lift_variety ρ').trans ha.symm)
      have h6 : (p fun x => ρ'.1 (some x)).2 ∈ K :=
        ⟨(hτr _ (closedBall_subset_ball (half_lt_self hτ.pos) h4)).1
          (lift_conjTuple_eq_iff.1 (h5.symm ▸ lift_variety ρ')), h4⟩
      exact ⟨_, h6, mk_eq_iff_conjTuple.2 ⟨_, by rw [hG _ h6, h5]⟩⟩
    refine mem_of_superset (isOpenQuotientMap_mk.isOpenMap.image_mem_nhds h2) ?_
    rintro _ ⟨ρ', ⟨w, hw, h3⟩, rfl⟩
    exact ⟨w, hw, h3⟩
  · rw [hcone]
    exact isFlatAcyclic_cone_inter (isFlatAcyclic_cone hg hgn hr)
      (fun s hs w hw => smul_mem_cone h hz hs.ne' hw) (half_pos hτ.pos)
  · intro y _
    rcases (K ∩ (fun w => (Quotient.mk'' (G w) : SpecialUnitaryModuli g n d)) ⁻¹'
      {y}).eq_empty_or_nonempty with h1 | ⟨w, hw, rfl⟩
    · exact h1 ▸ isPreconnected_empty
    · exact hfib w hw ▸ isPreconnected_range_harmonicAd w

/-- A class with a conical chart has small neighbourhoods whose regular part is connected. -/
theorem exists_isPreconnected_of_hasConeChart {R M : Type*} [TopologicalSpace M] {q : R → M}
    {S : (ℝ → R) → Prop} {I : Set M} {m : M} (h : Tip.HasConeChart q S I m) {O : Set M}
    (hO : O ∈ 𝓝 m) : ∃ C ∈ 𝓝[I] m, IsPreconnected C ∧ C ⊆ O ∩ I := by
  obtain ⟨W, _, _, _, K, r, G, h⟩ := h
  obtain ⟨r', h', hr'⟩ := h.exists_mono hO
  refine ⟨(fun y => q (G y)) '' (K ∩ ball 0 r'), h'.nhdsWithin_le (image_mem_map (inter_mem
    self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ h'.pos)))),
    (h'.smoothCone.isPreconnected_inter_ball h'.pos).image _
      (h'.continuousOn.mono (inter_subset_inter_left _ subset_closure)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y ∈ closure K ∩ ball 0 r' := ⟨subset_closure hy.1, hy.2⟩
  exact ⟨hr' y hy', (h'.mem_iff y hy').2 hy.1⟩

/-- **Flat bundles over the irreducible locus are trivial**, unless the genus and `n` are two. -/
theorem isFlatAcyclic_irreducible {A : Type*} [CommGroup A] (hg : 2 ≤ g) (hn : 0 < n)
    (hgn : ¬(g = 2 ∧ n = 2)) : IsFlatAcyclic A (univ : Set (irreducibleModuli g n d)) := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · exact FurtherTheory.Faithful.isFlatAcyclic_irreducibleModuli hg hn
      (irreducibleModuli_eq_univ (Nat.coprime_one_right _))
  · have := t2Space_moduli (g := g) (n := n) (d := d)
    have := compactSpace_moduli (g := g) (n := n) (d := d)
    have hS := hasConeCharts (d := d) hg hn
    have := hS.locallyConnectedSpace
    refine .of_isEmbedding IsEmbedding.subtypeVal ?_
    rw [Subtype.range_coe]
    exact fun c hc => exists_isFlatFrame_of_forall (isFlatAcyclic_moduli hg hn) hS.dense
      (fun m O hO => exists_isPreconnected_of_hasConeChart (hS m) hO)
        (exists_isFlatFrame_near hg hn (fun h => by omega) hc)

end HitchinSingular

end

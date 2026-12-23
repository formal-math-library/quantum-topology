/-
Nowhere vanishing equivariant fields of vectors of the plane.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.Basic
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.Periodisation
import Canon.Lemmas.Hyperbolic.CuspEnds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Nowhere vanishing equivariant fields

A lift `ρ` of the group of a complete structure to `SL(2, ℂ)` acts on the plane. An equivariant
field of vectors on hyperbolic space that has zeros only over a compact set of the quotient
becomes nowhere zero after finitely many small equivariant changes, as a 3-dimensional set of
values cannot fill the 4-dimensional plane.

## Main definitions and results

* `FiniteTypeFoundations.translatedVector`: the translates of a bump times a vector.
* `FiniteTypeFoundations.exists_forall_ne_zero`: the nowhere vanishing field.
-/

noncomputable section

open Set Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace DecoratedSimplex
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

/-- The action on sums of vectors. -/
theorem act_add (A : SL(2, ℂ)) (v w : ℂ × ℂ) : act A (v + w) = act A v + act A w := by
  simp only [act, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  ext <;> ring

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} (ρ : S.Γ →* SL(2, ℂ))

/-- A field is equivariant under a lift of the group. -/
def IsEquivariantField (σ : ℂ × ℝ → ℂ × ℂ) : Prop :=
  ∀ (γ : S.Γ) (p : UpperHalfSpace),
    σ (coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) = act (ρ γ) (σ (coords p))

open Classical in
/-- The translates of a function on a set times a vector. -/
def translatedVector (U : Set UpperHalfSpace) (ψ : ℂ × ℝ → ℝ) (c : ℂ × ℂ) (x : ℂ × ℝ) : ℂ × ℂ :=
  if h : ∃ (γ : S.Γ) (u : UpperHalfSpace), u ∈ U ∧
      coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) = x
  then ψ (coords h.choose_spec.choose) • act (ρ h.choose) c else 0

/-- A set no nontrivial element of the group carries to one that meets it. -/
def HasDisjointTranslates (S : CompleteStructure X) (U : Set UpperHalfSpace) : Prop :=
  ∀ γ ∈ S.Γ, ∀ u ∈ U, γ u ∈ U → γ = 1

variable {ρ} {U : Set UpperHalfSpace} {ψ : ℂ × ℝ → ℝ} {c : ℂ × ℂ}

/-- The field on a translate. -/
theorem translatedVector_coords (hU : HasDisjointTranslates S U) {γ : S.Γ} {u : UpperHalfSpace}
    (hu : u ∈ U) :
    translatedVector ρ U ψ c (coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) u)) =
      ψ (coords u) • act (ρ γ) c := by
  have h : ∃ (δ : S.Γ) (v : UpperHalfSpace), v ∈ U ∧
      coords ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) v) =
        coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) := ⟨γ, u, hu, rfl⟩
  rw [translatedVector, dif_pos h]
  obtain ⟨hv, e⟩ := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = v at hv e ⊢
  generalize h.choose = δ at e ⊢
  have e' : ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * δ) v = u :=
    (congrArg (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm (coords_injective e)).trans
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply u)
  have h1 := hU _ (S.Γ.mul_mem (S.Γ.inv_mem γ.2) δ.2) v hv (e'.symm ▸ hu)
  obtain rfl : v = u := by rw [← e', h1]; rfl
  rw [show δ = γ from Subtype.ext (inv_mul_eq_one.1 h1).symm]

/-- The field is equivariant. -/
theorem isEquivariantField_translatedVector (hU : HasDisjointTranslates S U) :
    IsEquivariantField ρ (translatedVector ρ U ψ c) := by
  intro γ p
  by_cases h : ∃ (δ : S.Γ) (u : UpperHalfSpace), u ∈ U ∧
      coords ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) = coords p
  · obtain ⟨δ, u, hu, e⟩ := h
    obtain rfl := coords_injective e
    rw [translatedVector_coords hU hu, show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) =
        ((γ * δ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) u from rfl,
      translatedVector_coords hU hu, map_mul, act_mul, ← Complex.coe_smul, ← Complex.coe_smul,
      act_smul]
  · rw [translatedVector, translatedVector, dif_neg h, dif_neg]
    · simp [act]
      rfl
    · rintro ⟨δ, u, hu, e⟩
      refine h ⟨γ⁻¹ * δ, u, hu, congrArg coords ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, coords_injective e]
      exact (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply p

/-- The field vanishes outside the translates of the support. -/
theorem translatedVector_eq_zero (hU : HasDisjointTranslates S U) {L : Set UpperHalfSpace}
    (hψ : ∀ u ∈ U, u ∉ L → ψ (coords u) = 0) {p : UpperHalfSpace} (hp : ∀ γ ∈ S.Γ, γ p ∉ L) :
    translatedVector ρ U ψ c (coords p) = 0 := by
  by_cases h : ∃ (δ : S.Γ) (u : UpperHalfSpace), u ∈ U ∧
      coords ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) = coords p
  · obtain ⟨δ, u, hu, e⟩ := h
    obtain rfl := coords_injective e
    rw [translatedVector_coords hU hu, hψ u hu, zero_smul]
    have := hp _ (S.Γ.inv_mem δ.2)
    rwa [show (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹
      ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) = u from
        (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply u] at this
  · rw [translatedVector, dif_neg h]

/-- The field is smooth. -/
theorem contDiffAt_translatedVector (hU : HasDisjointTranslates S U) (hUo : IsOpen U)
    (hψs : ContDiff ℝ ∞ ψ) {L : Set UpperHalfSpace} (hL : IsCompact L) (hLU : L ⊆ U)
    (hψ : ∀ u ∈ U, u ∉ L → ψ (coords u) = 0) (p : UpperHalfSpace) :
    ContDiffAt ℝ ∞ (translatedVector ρ U ψ c) (coords p) := by
  by_cases h : ∀ γ ∈ S.Γ, γ p ∉ L
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_nhds_coords
      ((eventually_forall_notMem hL h).mono fun r hr => translatedVector_eq_zero hU hψ hr))
  · push Not at h
    obtain ⟨γ, hγ, hp⟩ := h
    have hev : ∀ᶠ r in 𝓝 p, γ r ∈ U :=
      γ.continuous.continuousAt.eventually (hUo.mem_nhds (hLU hp))
    refine ((hψs.contDiffAt.comp _ (contDiffAt_coordinateMap γ p.t_pos)).smul
      (contDiffAt_const (c := act (ρ (⟨γ, hγ⟩ : S.Γ)⁻¹) c))).congr_of_eventuallyEq
        (eventually_nhds_coords (hev.mono fun r hr => ?_))
    show _ = ψ (coordinateMap γ (coords r)) • act (ρ (⟨γ, hγ⟩ : S.Γ)⁻¹) c
    rw [coordinateMap_coords, ← translatedVector_coords hU hr]
    exact congrArg _ (congrArg coords (γ.symm_apply_apply r).symm)

/-- The field is linear in the vector. -/
theorem translatedVector_eq_add (c : ℂ × ℂ) (x : ℂ × ℝ) :
    translatedVector ρ U ψ c x =
      c.1 • translatedVector ρ U ψ (1, 0) x + c.2 • translatedVector ρ U ψ (0, 1) x := by
  unfold translatedVector
  split_ifs
  · conv_lhs => rw [show c = c.1 • ((1, 0) : ℂ × ℂ) + c.2 • (0, 1) by ext <;> simp]
    rw [act_add, act_smul, act_smul, smul_add, smul_comm c.1, smul_comm c.2]
  · simp

/-- Each point has a neighbourhood with disjoint translates and a bump in it. -/
theorem exists_bump (S : CompleteStructure X) (p : UpperHalfSpace) :
    ∃ (U L N : Set UpperHalfSpace) (ψ : ℂ × ℝ → ℝ), HasDisjointTranslates S U ∧ IsOpen U ∧
      ContDiff ℝ ∞ ψ ∧ IsCompact L ∧ L ⊆ U ∧ (∀ u ∈ U, u ∉ L → ψ (coords u) = 0) ∧
      IsCompact N ∧ N ⊆ U ∧ N ∈ 𝓝 p ∧ ∀ u ∈ N, ψ (coords u) = 1 := by
  obtain ⟨ε, hε, hle⟩ := S.exists_pos_forall_le_dist_apply (isCompact_singleton (x := p))
  set U := Metric.ball p (ε / 3)
  have hdis : HasDisjointTranslates S U := fun γ hγ u hu hγu => by
    by_contra hne
    have h1 := hle p rfl γ hγ hne
    have h2 := dist_triangle4 p (γ u) (γ u) (γ p)
    rw [dist_self, γ.dist_eq] at h2
    have h3 := Metric.mem_ball.1 hu
    have h4 := Metric.mem_ball.1 hγu
    linarith [dist_comm p (γ u)]
  have hmem : coords '' U ∈ 𝓝 (coords p) :=
    isOpenEmbedding_coords.image_mem_nhds.2 (Metric.ball_mem_nhds p (by positivity))
  set e : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have hmem' : e '' (coords '' U) ∈ 𝓝 (e (coords p)) :=
    e.toHomeomorph.isOpenEmbedding.image_mem_nhds.2 hmem
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hmem'
  set f : ContDiffBump (e (coords p)) := ⟨r / 2, r, by positivity, by linarith⟩
  set B := fun s : ℝ => coords ⁻¹' (e ⁻¹' Metric.closedBall (e (coords p)) s)
  have hsub : ∀ s ≤ r, B s ⊆ U := fun s hs u hu => by
    obtain ⟨_, ⟨v, hv, rfl⟩, hve⟩ := hball (Metric.closedBall_subset_closedBall hs hu)
    exact coords_injective (e.injective hve) ▸ hv
  have hcomp : ∀ s ≤ r, IsCompact (B s) := fun s hs => by
    refine isOpenEmbedding_coords.isInducing.isCompact_preimage'
      (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)) fun y hy => ?_
    obtain ⟨_, ⟨v, -, rfl⟩, hve⟩ := hball (Metric.closedBall_subset_closedBall hs hy)
    exact ⟨v, e.injective hve⟩
  refine ⟨U, B r, B (r / 2), fun x => f (e x), hdis, Metric.isOpen_ball,
    f.contDiff.comp e.contDiff, hcomp r le_rfl, hsub r le_rfl,
    fun u _ hu => f.zero_of_le_dist (not_le.1 hu).le, hcomp _ (by linarith), hsub _ (by linarith),
    ?_, fun u hu => f.one_of_mem_closedBall hu⟩
  exact (e.continuous.comp continuous_coords).continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds _ (by positivity))

/-- **A small change removes the zeros near a point.** -/
theorem exists_forall_ne_zero_union {σ : ℂ × ℝ → ℂ × ℂ}
    (hσ : ContDiffOn ℝ ∞ σ {x | 0 < x.2}) (hσe : IsEquivariantField ρ σ) {C : Set UpperHalfSpace}
    (hC : IsCompact C) (hne : ∀ p ∈ C, σ (coords p) ≠ 0) {L N : Set UpperHalfSpace}
    (hU : HasDisjointTranslates S U) (hUo : IsOpen U) (hψs : ContDiff ℝ ∞ ψ) (hL : IsCompact L)
    (hLU : L ⊆ U) (hψ : ∀ u ∈ U, u ∉ L → ψ (coords u) = 0) (hNU : N ⊆ U)
    (hN1 : ∀ u ∈ N, ψ (coords u) = 1) :
    ∃ τ : ℂ × ℝ → ℂ × ℂ, ContDiffOn ℝ ∞ τ {x | 0 < x.2} ∧ IsEquivariantField ρ τ ∧
      (∀ p ∈ C ∪ N, τ (coords p) ≠ 0) ∧
      ∀ p, (∀ γ ∈ S.Γ, γ p ∉ L) → τ (coords p) = σ (coords p) := by
  set P := fun c => translatedVector ρ U ψ c
  have hP : ∀ c, ContDiffOn ℝ ∞ (P c) {x | 0 < x.2} := fun c x hx => by
    obtain ⟨p, rfl⟩ := exists_coords_eq hx
    exact (contDiffAt_translatedVector hU hUo hψs hL hLU hψ p).contDiffWithinAt
  have hPc : ∀ c, Continuous fun p : UpperHalfSpace => P c (coords p) := fun c =>
    (hP c).continuousOn.comp_continuous continuous_coords fun p => p.t_pos
  have hσc : Continuous fun p : UpperHalfSpace => σ (coords p) :=
    hσ.continuousOn.comp_continuous continuous_coords fun p => p.t_pos
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℂ × ℂ), ∀ p ∈ C, σ (coords p) + P c (coords p) ≠ 0 := by
    refine hC.eventually_forall_of_forall_eventually fun p hp => ?_
    have hcont : Continuous fun z : (ℂ × ℂ) × UpperHalfSpace => σ (coords z.2) +
        (z.1.1 • P (1, 0) (coords z.2) + z.1.2 • P (0, 1) (coords z.2)) :=
      (hσc.comp continuous_snd).add (((continuous_fst.comp continuous_fst).smul
        ((hPc _).comp continuous_snd)).add ((continuous_snd.comp continuous_fst).smul
          ((hPc _).comp continuous_snd)))
    have := hcont.continuousAt.eventually_ne (x := ((0 : ℂ × ℂ), p)) (y := 0) (by simpa using hne p hp)
    rw [nhds_prod_eq] at this ⊢
    exact this.mono fun z hz => by simpa [P, translatedVector_eq_add z.1] using hz
  have hdense : Dense ((fun x => -σ x) '' (coords '' N))ᶜ := by
    refine ContDiffOn.dense_compl_image_of_dimH_lt_finrank
      (hσ.neg.of_le (WithTop.coe_le_coe.2 le_top)) (convex_halfSpace_gt ⟨fun _ _ => rfl,
        fun _ _ => rfl⟩ 0) (image_subset_iff.2 fun p _ => p.t_pos) ?_
    refine lt_of_le_of_lt ((dimH_mono (subset_univ _)).trans
      (Real.dimH_univ_eq_finrank (ℂ × ℝ)).le) ?_
    simp [Module.finrank_prod]
    norm_num
  obtain ⟨c, hc, hc'⟩ := (hdense.exists_mem_open isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.2 hsmall⟩)
  have hc'' := interior_subset hc'
  refine ⟨fun x => σ x + P c x, hσ.add (hP c), fun γ p => ?_, ?_, fun p hp => by
    simp [P, translatedVector_eq_zero hU hψ hp]⟩
  · show σ _ + P c _ = act (ρ γ) (σ _ + P c _)
    rw [act_add, hσe γ p]
    exact congrArg _ (isEquivariantField_translatedVector hU γ p)
  rintro p (hp | hp) h0
  · exact hc'' p hp h0
  · have e := translatedVector_coords (ρ := ρ) (ψ := ψ) (c := c) hU (γ := 1) (hNU hp)
    rw [show ((1 : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p = p from rfl, hN1 p hp, map_one,
      act_one, one_smul] at e
    exact hc ⟨coords p, ⟨p, hp, rfl⟩, neg_eq_of_add_eq_zero_left (by rw [add_comm, ← e]; exact h0)⟩

/-- **A nowhere vanishing equivariant field.** -/
theorem exists_forall_ne_zero {σ : ℂ × ℝ → ℂ × ℂ} (hσ : ContDiffOn ℝ ∞ σ {x | 0 < x.2})
    (hσe : IsEquivariantField ρ σ) {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hne : ∀ p, (∀ γ ∈ S.Γ, γ p ∉ K) → σ (coords p) ≠ 0) :
    ∃ τ : ℂ × ℝ → ℂ × ℂ, ContDiffOn ℝ ∞ τ {x | 0 < x.2} ∧ IsEquivariantField ρ τ ∧
      (∀ p, τ (coords p) ≠ 0) ∧ ∃ L, IsCompact L ∧
        ∀ p, (∀ γ ∈ S.Γ, γ p ∉ L) → τ (coords p) = σ (coords p) := by
  classical
  choose U L N ψ hU hUo hψs hL hLU hψ hN hNU hNp hN1 using exists_bump S
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun q => interior (N q)) fun p _ =>
    interior_mem_nhds.2 (hNp p)
  set V := ⋃ q ∈ s, interior (N q)
  set Z := {p | ∀ γ ∈ S.Γ, γ p ∉ V}
  have hV : IsOpen V := isOpen_biUnion fun q _ => isOpen_interior
  have hZ : IsClosed Z := by
    simp only [Z, ofPred_forall]
    exact isClosed_biInter fun γ _ => hV.isClosed_compl.preimage γ.continuous
  have hZne : ∀ p ∈ Z, σ (coords p) ≠ 0 := fun p hp =>
    hne p fun γ hγ hmem => hp γ hγ (hs hmem)
  have hL' : IsCompact (⋃ q ∈ s, L q) := s.isCompact_biUnion fun q _ => hL q
  have hZL := hL'.inter_left hZ
  have key : ∀ t : Finset UpperHalfSpace, ∃ τ : ℂ × ℝ → ℂ × ℂ,
      ContDiffOn ℝ ∞ τ {x | 0 < x.2} ∧ IsEquivariantField ρ τ ∧
      (∀ p ∈ (⋃ q ∈ t, N q) ∪ (Z ∩ ⋃ q ∈ s, L q), τ (coords p) ≠ 0) ∧
      ∀ p, (∀ γ ∈ S.Γ, γ p ∉ ⋃ q ∈ t, L q) → τ (coords p) = σ (coords p) := fun t => by
    induction t using Finset.induction_on with
    | empty => exact ⟨σ, hσ, hσe, fun p hp => hZne p (by simp at hp; exact hp.1), fun p _ => rfl⟩
    | insert q t _ ih =>
      obtain ⟨τ, h1, h2, h3, h4⟩ := ih
      obtain ⟨τ', h1', h2', h3', h4'⟩ := exists_forall_ne_zero_union h1 h2
        ((t.isCompact_biUnion fun q _ => hN q).union hZL) h3 (hU q) (hUo q) (hψs q) (hL q) (hLU q)
        (hψ q) (hNU q) (hN1 q)
      refine ⟨τ', h1', h2', fun p hp => h3' p ?_, fun p hp => ?_⟩
      · simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hp ⊢
        tauto
      · simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union, not_or] at hp
        rw [h4' p fun γ hγ => (hp γ hγ).1, h4 p fun γ hγ => (hp γ hγ).2]
  obtain ⟨τ, h1, h2, h3, h4⟩ := key s
  refine ⟨τ, h1, h2, fun p => ?_, ⋃ q ∈ s, L q, hL', h4⟩
  have hmove : ∀ γ : S.Γ, τ (coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) ≠ 0 →
      τ (coords p) ≠ 0 := fun γ h h0 => h (by rw [h2 γ p, h0]; simp [act])
  by_cases hp : p ∈ Z
  · by_cases hpL : ∀ γ ∈ S.Γ, γ p ∉ ⋃ q ∈ s, L q
    · rw [h4 p hpL]
      exact hZne p hp
    · push Not at hpL
      obtain ⟨γ, hγ, hmem⟩ := hpL
      refine hmove ⟨γ, hγ⟩ (h3 _ (Or.inr ⟨fun δ hδ => ?_, hmem⟩))
      exact hp (δ * γ) (S.Γ.mul_mem hδ hγ)
  · simp only [Z, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨γ, hγ, hmem⟩ := hp
    obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 hmem
    exact hmove ⟨γ, hγ⟩ (h3 _ (Or.inl (mem_iUnion₂.2 ⟨q, hq, interior_subset hq'⟩)))

end FiniteTypeFoundations

end

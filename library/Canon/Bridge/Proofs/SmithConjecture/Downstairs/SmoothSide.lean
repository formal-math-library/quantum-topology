/-
The atoroidal side of an innermost torus as a smooth manifold with boundary.
-/
import Canon.Bridge.Proofs.SmithConjecture.TorusFamily
import Canon.Bridge.Proofs.TorusTheorem.ToralPiece
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.StageFunction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold

/-!
# A smooth side of an innermost torus

A homeomorphism supported in a bicollar carries a torus that bounds a side onto a level of a
smooth collar. The new side is then the nonnegative set of a smooth function that is regular on
its zero set, so it is a manifold with boundary whose inclusion is smooth with bijective
differentials.

## Main results

* `SmithConjecture.exists_smooth_isGeomAtoroidal_side`: the side of an innermost torus, smooth.
-/

open Set Function Topology Filter NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

noncomputable section

namespace SmithConjecture

/-- A smooth step from `-1` to `1` that is regular at its only zero, the origin. -/
theorem exists_stepProfile : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ t, 1 ≤ |t| → φ t = if 0 ≤ t then 1 else -1) ∧ (∀ t, 0 ≤ φ t ↔ 0 ≤ t) ∧
    (∀ t, φ t = 0 ↔ t = 0) ∧ deriv φ 0 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  let s : ℝ → ℝ := fun t =>
    Real.smoothTransition (2 * t) - Real.smoothTransition (-(2 * t))
  let φ : ℝ → ℝ := fun t => b t * t + (1 - b t) * s t
  have hb0 : ∀ t : ℝ, 1 ≤ |t| → b t = 0 := fun t ht => b.zero_of_le_dist (by
    show (3 / 4 : ℝ) ≤ dist t 0
    rw [Real.dist_eq, sub_zero]; linarith)
  have hb1 : ∀ t : ℝ, |t| ≤ 1 / 4 → b t = 1 := fun t ht => b.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
  have hφ0 : φ 0 = 0 := by simp [φ, s]
  have hpos : ∀ t, 0 < t → 0 < φ t := fun t ht => by
    have hs : 0 < s t := by
      simp only [s]
      rw [Real.smoothTransition.zero_of_nonpos (x := -(2 * t)) (by linarith), sub_zero]
      exact Real.smoothTransition.pos_of_pos (by linarith)
    rcases (b.nonneg (x := t)).eq_or_lt with h | h
    · simp [φ, ← h, hs]
    · exact add_pos_of_pos_of_nonneg (mul_pos h ht)
        (mul_nonneg (sub_nonneg.2 b.le_one) hs.le)
  have hneg : ∀ t, t < 0 → φ t < 0 := fun t ht => by
    have hs : s t < 0 := by
      simp only [s]
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 * t) (by linarith), zero_sub, neg_lt_zero]
      exact Real.smoothTransition.pos_of_pos (by linarith)
    rcases (b.nonneg (x := t)).eq_or_lt with h | h
    · simp [φ, ← h, hs]
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h ht)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 b.le_one) hs.le)
  refine ⟨φ, ?_, fun t ht => ?_, fun t => ⟨fun h => not_lt.1 fun ht => (hneg t ht).not_ge h,
    fun h => h.eq_or_lt.elim (fun e => e ▸ hφ0.ge) fun h => (hpos t h).le⟩, fun t => ⟨fun h => ?_,
    fun h => h ▸ hφ0⟩, ?_⟩
  · exact (b.contDiff.mul contDiff_id).add ((contDiff_const.sub b.contDiff).mul
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id).neg)))
  · simp only [φ, s, hb0 t ht, zero_mul, sub_zero, one_mul, zero_add]
    rcases le_abs.1 ht with h | h
    · rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), if_pos (by linarith)]
      norm_num
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), if_neg (by linarith)]
      norm_num
  · rcases lt_trichotomy t 0 with h' | h' | h'
    exacts [absurd h (hneg t h').ne, h', absurd h (hpos t h').ne']
  · have h : φ =ᶠ[𝓝 0] id := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      simp [φ, hb1 t (by simpa [Real.dist_eq] using ht)]
    rw [h.deriv_eq, deriv_id]
    exact one_ne_zero

/-- A closed connected set with nonempty interior whose frontier is the middle level of a band
lies on exactly one side of that band. -/
theorem exists_band_sign {Y X : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [Nonempty Y]
    [TopologicalSpace X] {E : Y × ℝ → X} (hE : IsOpenEmbedding E) {C F : Set X}
    (hF : range (fun k => E (k, 0)) = F) (hC : IsClosed C) (hCp : IsPreconnected C)
    (hfr : frontier C = F) (hint : (interior C).Nonempty) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k t, E (k, t) ∈ C ↔ 0 ≤ σ * t := by
  have hFC : F ⊆ C := hfr ▸ hC.frontier_subset
  have hzero : ∀ k t, E (k, t) ∈ F ↔ t = 0 := fun k t => by
    rw [← hF]
    exact ⟨fun ⟨k', h⟩ => (congrArg Prod.snd (hE.injective h)).symm, fun h => ⟨k, by rw [h]⟩⟩
  have hhalf : ∀ ν : ℝ, ν = 1 ∨ ν = -1 → (∀ k t, 0 < ν * t → E (k, t) ∈ C) ∨
      ∀ k t, 0 < ν * t → E (k, t) ∉ C := by
    intro ν hν
    have hp : IsPreconnected (E '' (univ ×ˢ {t : ℝ | 0 < ν * t})) := by
      refine (isPreconnected_univ.prod ?_).image E hE.continuous.continuousOn
      rcases hν with rfl | rfl <;> simp only [one_mul, neg_mul, Left.neg_pos_iff]
      exacts [isPreconnected_Ioi, isPreconnected_Iio]
    have hsub : E '' (univ ×ˢ {t : ℝ | 0 < ν * t}) ⊆ interior C ∪ Cᶜ := by
      rintro _ ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
      refine (em (E (k, t) ∈ C)).imp (fun h => by_contra fun hi => ?_) id
      have h0 : t = 0 := (hzero k t).1 (hfr ▸ ⟨subset_closure h, hi⟩)
      simp [h0] at ht
    rcases hp.subset_or_subset isOpen_interior hC.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hsub with h | h
    · exact .inl fun k t ht => interior_subset (h ⟨(k, t), ⟨trivial, ht⟩, rfl⟩)
    · exact .inr fun k t ht => h ⟨(k, t), ⟨trivial, ht⟩, rfl⟩
  obtain ⟨k₀⟩ := (inferInstance : Nonempty Y)
  have hk₀ : E (k₀, 0) ∈ F := (hzero k₀ 0).2 rfl
  have hk₀C := hFC hk₀
  rcases hhalf 1 (.inl rfl) with hp | hp <;> rcases hhalf (-1) (.inr rfl) with hm | hm
  · refine absurd (mem_interior.2 ⟨range E, ?_, hE.isOpen_range, mem_range_self _⟩)
      ((hfr.symm ▸ hk₀ : E (k₀, 0) ∈ frontier C).2)
    rintro _ ⟨⟨k, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | h | h
    exacts [hm k t (by linarith), hFC ((hzero k t).2 h), hp k t (by linarith)]
  · refine ⟨1, .inl rfl, fun k t => ?_⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact iff_of_false (hm k t (by linarith)) (by linarith)
    · exact iff_of_true (hFC ((hzero k t).2 h)) (by simp [h])
    · exact iff_of_true (hp k t (by linarith)) (by linarith)
  · refine ⟨-1, .inr rfl, fun k t => ?_⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact iff_of_true (hm k t (by linarith)) (by linarith)
    · exact iff_of_true (hFC ((hzero k t).2 h)) (by simp [h])
    · exact iff_of_false (hp k t (by linarith)) (by linarith)
  · exfalso
    have hmid : C ∩ range E ⊆ F := by
      rintro _ ⟨hy, ⟨k, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with h | h | h
      exacts [absurd hy (hm k t (by linarith)), (hzero k t).2 h,
        absurd hy (hp k t (by linarith))]
    obtain ⟨y, hy⟩ := hint
    have hyF : y ∉ F := fun h => (hfr.symm ▸ h : y ∈ frontier C).2 hy
    obtain ⟨w, hwC, hwE, hwF⟩ := hCp (range E) Fᶜ hE.isOpen_range
      (hfr ▸ isClosed_frontier : IsClosed F).isOpen_compl
      (fun z _ => (em (z ∈ F)).imp (fun h => by
        rw [← hF] at h
        obtain ⟨k, rfl⟩ := h
        exact mem_range_self _) id)
      ⟨_, hk₀C, mem_range_self _⟩ ⟨y, interior_subset hy, hyF⟩
    exact hwF (hmid ⟨hwC, hwE⟩)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **A smooth innermost torus.** Let `M` be compact, orientable, irreducible, bounded by one
torus, such that every inner torus separates. Unless `M` is geometrically atoroidal, it has a
smooth function `g`, regular on its zero set `F`, which is an inner torus, such that the side
`C = {0 ≤ g}` is away from the boundary and is a geometrically atoroidal toral piece with
boundary `F` and a smooth inclusion with bijective differentials. -/
theorem exists_smooth_isGeomAtoroidal_side
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (htorus : Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus))
    (hsep : ∀ F : Set M, IsInnerTorus F → ¬ IsPreconnected Fᶜ) :
    IsGeomAtoroidal M ∨ ∃ (g : M → ℝ) (F C : Set M) (_ : ChartedSpace (EuclideanHalfSpace 3) C)
      (_ : IsManifold (𝓡∂ 3) ∞ C),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g ∧ F = {x | g x = 0} ∧ C = {x | 0 ≤ g x} ∧
      (∀ x ∈ F, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x ≠ 0) ∧ Canon.IsSmoothTwoSidedSurface F ∧
      IsInnerTorus F ∧ IsClosed C ∧ IsConnected C ∧ frontier C = F ∧
      Disjoint C (Canon.manifoldBoundary 3 M) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : C → M) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : C → M) x)) ∧
      Canon.manifoldBoundary 3 C = Subtype.val ⁻¹' F ∧ IsToralPiece C ∧ IsGeomAtoroidal C := by
  classical
  refine (exists_isGeomAtoroidal_side hM hirr htorus hsep).imp id ?_
  rintro ⟨F₀, C₀, hF₀, hC₀, hC₀c, hfr₀, hC₀b, hbd₀, hpiece₀, hgeo₀⟩
  obtain ⟨⟨c, hc, hci, hcF⟩, hF₀i⟩ := hF₀
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, _, _, -, κ, hκd, hκo, hκr, -⟩ := Canon.exists_interiorModel o.toOther
  have hκr' : range κ = Canon.manifoldInterior 3 M :=
    hκr.trans TopManifold.other_manifoldInterior_eq_modelInterior.symm
  have hcκ : ∀ p, c p ∈ range κ := fun p => hκr'.symm ▸ hci (mem_range_self p)
  choose d hd using hcκ
  have hdo : IsOpenEmbedding d := by
    refine .of_comp d hκo ?_
    rwa [show κ ∘ d = c from funext hd]
  obtain ⟨Ψ, e, K, hK, -, hΨK, heo, hed, heK, he0⟩ := exists_smooth_collar hdo
  obtain ⟨Φ, hΦ, -⟩ := Canon.exists_homeomorph_extend hκo Ψ hK fun x hx => hΨK hx
  set E : (Circle × Circle) × ℝ → M := κ ∘ e
  have hEo : IsOpenEmbedding E := hκo.comp heo
  have hEd : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ E p :=
    fun p => (hed p).comp (K := 𝓡∂ 3) (P := M) (hκd (e p))
  set F : Set M := Φ '' F₀
  set C : Set M := Φ '' C₀
  have hEF : range (fun k => E (k, 0)) = F := by
    simp only [F, ← hcF, ← range_comp]
    congr 1 with k
    simp [E, he0, ← hΦ, hd]
  have hC : IsClosed C := Φ.isClosedMap _ hC₀
  have hCc : IsConnected C := hC₀c.image Φ Φ.continuous.continuousOn
  have hfr : frontier C = F := by rw [← Φ.image_frontier, hfr₀]
  have hCb : Disjoint C (Canon.manifoldBoundary 3 M) := by
    rw [← Canon.image_manifoldBoundary Φ]
    exact (disjoint_image_iff Φ.injective).2 hC₀b
  have hCκ : C ⊆ range κ := fun y hy => hκr' ▸ by
    simpa [Canon.manifoldBoundary] using disjoint_left.1 hCb hy
  have hpiece : IsToralPiece C := TorusTheorem.isToralPiece_of_homeomorph hpiece₀ (Φ.image C₀)
  have hgeo : IsGeomAtoroidal C := hgeo₀.of_homeomorph (Φ.image C₀)
  have hinner : IsInnerTorus F :=
    ⟨⟨E, hEo, range_subset_iff.2 fun p => hκr' ▸ mem_range_self _, hEF⟩, hF₀i.image Φ⟩
  have hint : (interior C).Nonempty := by
    by_contra! he
    have he₀ : interior C₀ = ∅ := by
      simpa [C, ← Φ.image_interior] using he
    -- a piece without interior would be all boundary
    have := hpiece₀.connectedSpace
    obtain ⟨z, hz⟩ := (hpiece₀.isOrientableManifold.1.dense_manifoldInterior).nonempty
    have hzb : z ∈ Canon.manifoldBoundary 3 C₀ := by
      rw [hbd₀, mem_preimage, ← hfr₀, hC₀.frontier_eq, he₀, sdiff_empty]
      exact z.2
    exact hzb hz
  obtain ⟨σ, hσ, hσC⟩ := exists_band_sign hEo hEF hC hCc.isPreconnected hfr hint
  have hFC : F ⊆ C := hfr ▸ hC.frontier_subset
  have hσt : ∀ t : ℝ, σ * t = 0 ↔ t = 0 := fun t => by
    rcases hσ with rfl | rfl <;> simp
  -- the defining function
  obtain ⟨φ, hφ, hφfar, hφnn, hφ0, hφd⟩ := exists_stepProfile
  let g : M → ℝ := fun y => if hy : ∃ p, E p = y then φ (σ * hy.choose.2)
    else if y ∈ C then 1 else -1
  have hgE : ∀ p, g (E p) = φ (σ * p.2) := fun p => by
    have hy : ∃ q, E q = E p := ⟨p, rfl⟩
    simp only [g, dif_pos hy, hEo.injective hy.choose_spec]
  have hgC : ∀ y, 0 ≤ g y ↔ y ∈ C := fun y => by
    by_cases hy : ∃ p, E p = y
    · obtain ⟨⟨k, t⟩, rfl⟩ := hy
      rw [hgE, hφnn, hσC]
    · simp only [g, dif_neg hy]
      split_ifs with h
      · simp [h]
      · exact iff_of_false (by norm_num) h
  have hgF : ∀ y, g y = 0 ↔ y ∈ F := fun y => by
    by_cases hy : ∃ p, E p = y
    · obtain ⟨⟨k, t⟩, rfl⟩ := hy
      rw [hgE, hφ0, hσt, ← hEF]
      exact ⟨fun h => ⟨k, by subst h; rfl⟩,
        fun ⟨k', h⟩ => (congrArg Prod.snd (hEo.injective h)).symm⟩
    · simp only [g, dif_neg hy]
      refine iff_of_false (by split_ifs <;> norm_num) fun h => hy ?_
      rw [← hEF] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨_, hk⟩
  have hgs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g := fun y => by
    by_cases hy : ∃ p, E p = y
    · obtain ⟨p, rfl⟩ := hy
      refine (hEd p).contMDiffAt_comp_iff_o.1 ?_
      rw [show g ∘ E = fun q => φ (σ * q.2) from funext hgE]
      exact (hφ.contMDiff _).comp p (contMDiffAt_const.mul contMDiffAt_snd)
    · let B : Set M := E '' (univ ×ˢ Icc (-1 : ℝ) 1)
      have hB : IsClosed B :=
        ((isCompact_univ.prod isCompact_Icc).image hEo.continuous).isClosed
      have hyB : y ∉ B := fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩
      have hval : ∀ z ∉ B, g z = if z ∈ C then 1 else -1 := fun z hz => by
        by_cases hzE : ∃ p, E p = z
        · obtain ⟨⟨k, t⟩, rfl⟩ := hzE
          have ht : 1 ≤ |σ * t| := le_of_lt <| not_le.1 fun h => hz ⟨(k, t), ⟨trivial, abs_le.1
            (by rcases hσ with rfl | rfl <;> simpa using h)⟩, rfl⟩
          rw [hgE, hφfar _ ht]
          simp only [hσC]
        · simp only [g, dif_neg hzE]
      have hloc : ∀ᶠ z in 𝓝 y, (z ∈ C ↔ y ∈ C) := by
        by_cases hyC : y ∈ C
        · have hyi : y ∈ interior C := by_contra fun hi =>
            hy (by
              obtain ⟨k, hk⟩ : y ∈ range fun k => E (k, 0) :=
                hEF.symm ▸ hfr ▸ ⟨subset_closure hyC, hi⟩
              exact ⟨_, hk⟩)
          filter_upwards [mem_interior_iff_mem_nhds.1 hyi] with z hz
          exact iff_of_true hz hyC
        · filter_upwards [hC.isOpen_compl.mem_nhds hyC] with z hz
          exact iff_of_false hz hyC
      refine (contMDiffAt_const (c := g y)).congr_of_eventuallyEq ?_
      filter_upwards [hB.isOpen_compl.mem_nhds hyB, hloc] with z hz hzC
      rw [hval z hz, hval y hyB]
      exact if_congr hzC rfl rfl
  have hreg : ∀ y ∈ F, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g y ≠ 0 := by
    intro y hy hd0
    rw [← hEF] at hy
    obtain ⟨k, rfl⟩ := hy
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => E (k, t)) 0 :=
      ((hEd (k, 0)).contMDiffAt.comp (0 : ℝ)
        (f := fun t : ℝ => (k, t)) (I' := (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => φ (σ * t)) 0 = 0 := by
      rw [show (fun t => φ (σ * t)) = g ∘ fun t => E (k, t) from funext fun t => (hgE (k, t)).symm,
        mfderiv_comp 0 ((hgs _).mdifferentiableAt (by simp)) hline, hd0]
      exact ContinuousLinearMap.zero_comp _
    rw [mfderiv_eq_fderiv] at hcomp
    have hφ' : HasDerivAt φ (deriv φ 0) (σ * 0) := by
      rw [mul_zero]
      exact (hφ.differentiable (by simp) 0).hasDerivAt
    have hder : HasDerivAt (fun t => φ (σ * t)) (deriv φ 0 * σ) 0 := by
      simpa [comp_def] using hφ'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul σ)
    have h0 : deriv φ 0 * σ = 0 := by
      rw [← hder.deriv, ← fderiv_apply_one_eq_deriv, hcomp]
      rfl
    rcases hσ with rfl | rfl <;> simp [hφd] at h0
  -- half space charts
  set h : N → ℝ := g ∘ κ
  have hCeq : C = {x | 0 ≤ g x} := ext fun y => (hgC y).symm
  have hside : Canon.Chartwise.IsCompactSide h := by
    refine ⟨hgs.comp hκd.contMDiff, fun z hz h0 => ?_, ?_⟩
    · refine hreg _ ((hgF (κ z)).1 hz) (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨u, rfl⟩ := ((hκd z).mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact (hκd.mfderiv_comp_eq ((hgs _).mdifferentiableAt (by simp)) u).symm.trans
        (DFunLike.congr_fun h0 u)
    · rw [show {z | 0 ≤ h z} = κ ⁻¹' C from ext fun z => hgC (κ z)]
      exact hκo.isInducing.isCompact_preimage' hC.isCompact hCκ
  have : Nonempty N := ⟨(e ((1, 1), 0))⟩
  obtain ⟨cs, hCm, hval, hints, hinv⟩ := Canon.exists_isManifold_of_halfCharts (I := 𝓡∂ 3)
    (L := C) (n := 3) fun y hy => by
      obtain ⟨z, rfl⟩ := hCκ hy
      obtain ⟨ψ, hzψ, hψ, hψ', hiff⟩ := hside.exists_halfChart ((hgC (κ z)).2 hy)
      set G := hκo.toOpenPartialHomeomorph κ with hG
      have hinvκ : ∀ w, G.symm (κ w) = w := fun w => hκo.toOpenPartialHomeomorph_left_inv κ
      refine ⟨G.symm ≫ₕ ψ, by simp [G, hinvκ, hzψ], ?_, ?_, fun w hw => ?_⟩
      · intro w hw
        obtain ⟨u, rfl⟩ : w ∈ range κ := by simpa [G] using hw.1
        refine ((hκd u).contMDiffAt_comp_iff_o.1 ?_).contMDiffWithinAt
        have hu : u ∈ ψ.source := by simpa [G, hinvκ] using hw.2
        refine ContMDiffAt.congr_of_eventuallyEq
          (hψ.contMDiffAt (ψ.open_source.mem_nhds hu)) (Eventually.of_forall fun v => ?_)
        simp [hinvκ]
      · refine (hκd.contMDiff.comp_contMDiffOn (hψ'.mono fun v hv => hv.1)).congr fun v _ => ?_
        simp [G]
      · obtain ⟨u, rfl⟩ : w ∈ range κ := by simpa [G] using hw.1
        have hu : u ∈ ψ.source := by simpa [G, hinvκ] using hw.2
        simpa [G, hinvκ] using (hgC (κ u)).symm.trans (hiff u hu)
  refine ⟨g, F, C, cs, hCm, hgs, ext fun y => (hgF y).symm, hCeq, hreg, ?_, hinner, hC, hCc, hfr,
    hCb, hval, fun x => ?_, ?_, hpiece, hgeo⟩
  · refine ⟨hfr ▸ isClosed_frontier, univ, g, isOpen_univ, hgs.contMDiffOn,
      ext fun y => by simp [hgF], fun y hy => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g y v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hreg y hy (ContinuousLinearMap.ext hall)
    refine ⟨v, fun hb => absurd hb ?_, hv⟩
    rw [← Canon.manifoldBoundary_eq_boundary]
    exact disjoint_left.1 hCb (hFC hy)
  · let r : M → C := fun y => if hy : y ∈ C then ⟨y, hy⟩ else x
    have hr : ∀ y : C, r y = y := fun y => dif_pos y.2
    have hd := ((hinv r hr).mdifferentiableOn (by simp) x x.2).hasMFDerivWithinAt.comp x
      (hval.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.hasMFDerivWithinAt (s := univ)
      fun y _ => y.2
    have hid : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (r ∘ Subtype.val) x
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 3) x)) :=
      (hasMFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall hr)
    have he := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 hd) hid
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : C → M) x
    have hinj : Injective D.toLinearMap := LeftInverse.injective fun v => DFunLike.congr_fun he v
    have hsurj : Surjective D.toLinearMap := LinearMap.injective_iff_surjective.1 hinj
    exact ⟨hinj, hsurj⟩
  · ext y
    rw [Canon.manifoldBoundary_eq_boundary, ← ModelWithCorners.compl_interior, mem_compl_iff,
      mem_preimage, ← hfr, hC.frontier_eq, Set.mem_sdiff, and_iff_right y.2]
    exact not_congr (hints y)

end SmithConjecture

end

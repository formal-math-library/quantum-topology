/-
The loops of a chain of curves generate the fundamental group of the surface less one point.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Canon.Other.Proofs.Lemmas.Topology.PuncturedDiscRetraction
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCoverRange

/-!
# The loops of a chain generate

The complement of a chain of `2 g` curves on a surface of genus `g` is a plane, so every loop of
the surface less a point off the chain is pushed along rays into any given neighbourhood of the
chain.  A subgroup of the fundamental group that holds the loops of the curves, tied along the
chain, has a covering in which the chain lifts; so does a neighbourhood of it, and the subgroup is
everything.

## Main results

* `Canon.IsTransverseChain.eq_top_of_ties`: tied loops once round each curve generate.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass

noncomputable section

namespace Canon

section Lift

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] {π : E → X}

/-- A closed lift of an injective loop carries a continuous section over the points of the loop. -/
theorem _root_.IsCoveringMap.exists_section_of_loop (hπ : IsCoveringMap π) {y : X} {ℓ : Path y y}
    (hinj : ∀ t u, ℓ t = ℓ u → t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0)) {e : π ⁻¹' {y}}
    (he : hπ.monodromy (pathClass ℓ) e = e) :
    ∃ sec : range ℓ → E, Continuous sec ∧ (∀ z, π (sec z) = z) ∧ sec ⟨y, 0, ℓ.source⟩ = e := by
  set L := hπ.liftPath ℓ e.1 (ℓ.source.trans e.2.symm) with hLdef
  have hlift : ∀ t, π (L t) = ℓ t := fun t => congrFun (hπ.liftPath_lifts _ _ _) t
  have h0 : L 0 = e := hπ.liftPath_zero _ _ _
  have h1 : L 1 = e := congrArg Subtype.val he
  have hfac : ∀ t u, ℓ t = ℓ u → L t = L u := fun t u h => by
    rcases hinj t u h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h0, h1]
  choose u hu using fun z : range ℓ => z.2
  have hs : Surjective (rangeFactorization ℓ) := rangeFactorization_surjective
  have hq : IsQuotientMap (rangeFactorization ℓ) :=
    (ℓ.continuous.subtype_mk _).isClosedMap.isQuotientMap (ℓ.continuous.subtype_mk _) hs
  refine ⟨fun z => L (u z), hq.continuous_iff.2 (L.continuous.congr fun t => ?_),
    fun z => (hlift _).trans (hu z), ?_⟩
  · exact hfac t _ (hu (rangeFactorization ℓ t)).symm
  · exact (hfac _ 0 ((hu _).trans ℓ.source.symm)).trans h0

omit [T2Space X] in
/-- The monodromy along a path inside a set with a section follows the section. -/
theorem _root_.IsCoveringMap.monodromy_eq_section (hπ : IsCoveringMap π) {A : Set X} {sec : A → E}
    (hsec : Continuous sec) (hsecπ : ∀ z, π (sec z) = z) {y z : X} (α : Path y z)
    (hα : ∀ t, α t ∈ A)
    {e : π ⁻¹' {y}} (he : sec ⟨y, α.source ▸ hα 0⟩ = e) :
    (hπ.monodromy (pathClass α) e : E) = sec ⟨z, α.target ▸ hα 1⟩ := by
  have h : (⟨fun t => sec ⟨α t, hα t⟩, hsec.comp (α.continuous.subtype_mk _)⟩ : C(I, E)) =
      hπ.liftPath α e.1 (α.source.trans e.2.symm) := by
    refine (hπ.eq_liftPath_iff' _).2 ⟨funext fun t => hsecπ _, ?_⟩
    rw [← he]
    exact congrArg sec (Subtype.ext α.source)
  refine (congrArg (fun f : C(I, E) => f 1) h).symm.trans ?_
  exact congrArg sec (Subtype.ext α.target)

end Lift

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}
  {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}

omit [ConnectedSpace S.carrier] in
/-- A loop once round a curve takes each value once, but for its ends. -/
theorem SimpleClosedCurve.eq_or_ends_of_apply_add_eq (γ : SimpleClosedCurve (𝓡 2) S.carrier)
    {s : ℝ} {t u : I} (h : γ (s + t) = γ (s + u)) :
    t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by
  obtain ⟨m, hm⟩ := γ.injective_mod _ _ h
  have h1 : |((m : ℤ) : ℝ)| ≤ 1 :=
    abs_le.2 ⟨by linarith [t.2.2, u.2.1], by linarith [t.2.1, u.2.2]⟩
  have h2 : |m| ≤ 1 := by exact_mod_cast h1
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by have := abs_le.1 h2; omega) with rfl | rfl | rfl <;>
    push_cast at hm
  · exact .inr (.inr ⟨Subtype.ext (show (t : ℝ) = 1 by linarith [t.2.2, u.2.1]),
      Subtype.ext (show (u : ℝ) = 0 by linarith [t.2.2, u.2.1])⟩)
  · exact .inl (Subtype.ext (by linarith))
  · exact .inr (.inl ⟨Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1, u.2.2]),
      Subtype.ext (show (u : ℝ) = 1 by linarith [t.2.1, u.2.2])⟩)

namespace IsTransverseChain

variable (hc : IsTransverseChain c (2 * g)) (hg : 1 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
include hc hg hS

/-- On a closed surface of genus `g` less a point off a chain of `2 g` curves, a subgroup of the
fundamental group is everything if it holds, for ties `τ i` from the base point to the curves, the
tied loops once round the curves and, at each crossing, the tie to the one curve, on in that curve
to the crossing and back in the other curve and its tie. -/
theorem eq_top_of_ties {q : S.carrier} (hq : q ∉ chainSupport c (2 * g))
    {x : ({q}ᶜ : Set S.carrier)} (H : Subgroup (FundamentalGroup ({q}ᶜ : Set S.carrier) x))
    (p : ℕ → ({q}ᶜ : Set S.carrier)) (τ : ∀ i, Path x (p i)) (s : ℕ → ℝ)
    (hp : ∀ i, 1 ≤ i → i ≤ 2 * g → (p i : S.carrier) = c i (s i))
    (hloop : ∀ i, 1 ≤ i → i ≤ 2 * g → ∀ ℓ : Path (p i) (p i),
      (∀ t : I, (ℓ t : S.carrier) = c i (s i + t)) →
        FundamentalGroup.fromPath
          (((pathClass (τ i)).trans (pathClass ℓ)).trans (pathClass (τ i)).symm) ∈ H)
    (hstep : ∀ i, 1 ≤ i → i + 1 ≤ 2 * g → ∃ (z : ({q}ᶜ : Set S.carrier)) (α : Path (p i) z)
      (β : Path (p (i + 1)) z), (∀ t, (α t : S.carrier) ∈ (c i).range) ∧
        (∀ t, (β t : S.carrier) ∈ (c (i + 1)).range) ∧
          FundamentalGroup.fromPath
            ((((pathClass (τ i)).trans (pathClass α)).trans (pathClass β).symm).trans
            (pathClass (τ (i + 1))).symm) ∈ H) : H = ⊤ := by
  classical
  -- the covering of the subgroup
  have hMo : IsOpen ({q}ᶜ : Set S.carrier) := isOpen_compl_singleton
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := hMo.locallyPathConnectedSpace
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hMc : IsPathConnected ({q}ᶜ : Set S.carrier) := (isPathConnected_compl_finite_and_surjective
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (M := S.carrier))) (finite_singleton q)
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact subset_univ _)).1
  have := isPathConnected_iff_pathConnectedSpace.1 hMc
  obtain ⟨W, _, pW, hpW, hpWs, hWsc, -⟩ :=
      exists_simplyConnected_covering (X := ({q}ᶜ : Set S.carrier)) fun y => by
    obtain ⟨U, hUM, hUo, hyU, hUs⟩ :=
      exists_isOpen_isSimplyConnected_subset (𝓡 2) (y : S.carrier) ({q}ᶜ : Set S.carrier)
        (hMo.mem_nhds y.2)
    refine ⟨Subtype.val ⁻¹' U, (hUo.preimage continuous_subtype_val).mem_nhds hyU, fun a l hl => ?_⟩
    have hU' : IsSimplyConnected (Subtype.val ⁻¹' U : Set ({q}ᶜ : Set S.carrier)) := by
      rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hUM]
      exact hUs
    exact hU'.path_homotopic hl (by
      rw [Path.refl_range]; exact singleton_subset_iff.2 (hl ⟨0, l.source⟩))
  obtain ⟨E, _, π, hπ, e, -, hH⟩ :=
    (show IsUniversalCover pW from ⟨hpW, hpWs, hWsc⟩).exists_isCoveringMap_range_eq x H
  have hfix : ∀ γ, γ ∈ H ↔ hπ.monodromy γ e = e := fun γ => by
    rw [← hH]; exact hπ.mem_range_mapOfEq_iff_o e γ
  let et : ∀ i, π ⁻¹' {p i} := fun i => hπ.monodromy (pathClass (τ i)) e
  -- the lifts of the curves
  have hlifts : ∀ i, 1 ≤ i → i ≤ 2 * g →
      ∃ sec : {z : ({q}ᶜ : Set S.carrier) | (z : S.carrier) ∈ (c i).range} → E,
      Continuous sec ∧ (∀ z, π (sec z) = z) ∧ ∀ h, sec ⟨p i, h⟩ = et i := by
    intro i h1 h2
    let ℓ : Path (p i) (p i) :=
      { toFun := fun t => ⟨c i (s i + t), fun h => hq (mem_chainSupport.2
          ⟨i, h1, h2, _, mem_singleton_iff.1 h⟩)⟩
        continuous_toFun := ((c i).contMDiff_toFun.continuous.comp (by fun_prop)).subtype_mk _
        source' := Subtype.ext (by simp [hp i h1 h2])
        target' := Subtype.ext (by simpa [hp i h1 h2] using (c i).periodic (s i)) }
    have hℓ := (hfix _).1 (hloop i h1 h2 ℓ fun t => rfl)
    have hclosed : hπ.monodromy (pathClass ℓ) (et i) = et i := by
      rw [FundamentalGroup.fromPath, hπ.monodromy_trans_apply, hπ.monodromy_trans_apply] at hℓ
      refine (hπ.monodromy_bijective (pathClass (τ i)).symm).1 (hℓ.trans ?_)
      rw [← hπ.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hπ.monodromy_refl]
      rfl
    obtain ⟨sec, hsec, hsecπ, hsec0⟩ := hπ.exists_section_of_loop (ℓ := ℓ) (fun t u h =>
      (c i).eq_or_ends_of_apply_add_eq (congrArg Subtype.val h)) hclosed
    have hr : ∀ z : {z : ({q}ᶜ : Set S.carrier) | (z : S.carrier) ∈ (c i).range},
        (z : ({q}ᶜ : Set S.carrier)) ∈ range ℓ := by
      rintro ⟨z, t, ht⟩
      refine ⟨⟨Int.fract (t - s i), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Subtype.ext ?_⟩
      change c i (s i + Int.fract (t - s i)) = (z : S.carrier)
      rw [← ht, show s i + Int.fract (t - s i) = t - (⌊t - s i⌋ : ℤ) by rw [Int.fract]; ring]
      simpa using (c i).periodic.sub_int_mul_eq (x := t) ⌊t - s i⌋
    exact ⟨fun z => sec ⟨z, hr z⟩, hsec.comp (continuous_subtype_val.subtype_mk _),
      fun z => hsecπ _, fun h => hsec0⟩
  have : Nonempty E := ⟨e.1⟩
  choose! sec hsecc hsecπ hsec0 using hlifts
  let K : ℕ → Set E := fun i => range (sec i)
  have hK : ∀ i, 1 ≤ i → i ≤ 2 * g → IsCompact (K i) := fun i h1 h2 => by
    have : CompactSpace {z : ({q}ᶜ : Set S.carrier) | (z : S.carrier) ∈ (c i).range} := by
      refine isCompact_iff_compactSpace.1
        (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (c i).isCompact_range ?_)
      rintro z hz
      exact ⟨⟨z, fun h => hq (mem_chainSupport.2 ⟨i, h1, h2, mem_singleton_iff.1 h ▸ hz⟩)⟩, rfl⟩
    exact isCompact_range (hsecc i h1 h2)
  -- the lifts agree at the crossings
  have hcross : ∀ i, 1 ≤ i → i + 1 ≤ 2 * g → ∀ y : ({q}ᶜ : Set S.carrier), ∀ h h',
      sec i ⟨y, h⟩ = sec (i + 1) ⟨y, h'⟩ := by
    intro i h1 h2 y hy hy'
    obtain ⟨z, α, β, hα, hβ, hαβ⟩ := hstep i h1 h2
    obtain ⟨o, ho⟩ := ncard_eq_one.1 (hc.ncard_inter i h1 h2)
    have hzy : y = z := by
      have hmem : ∀ w : ({q}ᶜ : Set S.carrier), (w : S.carrier) ∈ (c i).range →
          (w : S.carrier) ∈ (c (i + 1)).range →
          (w : S.carrier) = o := fun w hw hw' => mem_singleton_iff.1 (ho ▸ ⟨hw, hw'⟩)
      refine Subtype.ext ((hmem y hy hy').trans (hmem z ?_ ?_).symm)
      · simpa using hα 1
      · simpa using hβ 1
    subst hzy
    have hzero : ((p i : ({q}ᶜ : Set S.carrier)) : S.carrier) ∈ (c i).range := by simpa using hα 0
    have hzero' : (p (i + 1) : S.carrier) ∈ (c (i + 1)).range := by simpa using hβ 0
    have hA := hπ.monodromy_eq_section (hsecc i h1 (by omega)) (hsecπ i h1 (by omega)) α hα
      (e := et i) (hsec0 i h1 (by omega) _)
    have hB := hπ.monodromy_eq_section (hsecc (i + 1) (by omega) h2) (hsecπ (i + 1) (by omega) h2)
      β hβ
      (e := et (i + 1)) (hsec0 (i + 1) (by omega) h2 _)
    have h := (hfix _).1 hαβ
    rw [FundamentalGroup.fromPath, hπ.monodromy_trans_apply, hπ.monodromy_trans_apply,
      hπ.monodromy_trans_apply] at h
    have h' : hπ.monodromy (pathClass β).symm (hπ.monodromy (pathClass α) (et i)) = et (i + 1) := by
      refine (hπ.monodromy_bijective (pathClass (τ (i + 1))).symm).1 (h.trans ?_)
      rw [← hπ.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hπ.monodromy_refl]
      rfl
    have h'' : hπ.monodromy (pathClass α) (et i) = hπ.monodromy (pathClass β) (et (i + 1)) := by
      refine (hπ.monodromy_bijective (pathClass β).symm).1 (h'.trans ?_)
      rw [← hπ.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hπ.monodromy_refl]
      rfl
    exact hA.symm.trans ((congrArg Subtype.val h'').trans hB)
  -- a neighbourhood over which the lift is one sheet
  set A : Set E := ⋃ i ∈ Finset.Icc 1 (2 * g), K i
  have hAc : IsCompact A := (Finset.Icc 1 (2 * g)).isCompact_biUnion fun i hi =>
    hK i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
  have hAi : InjOn π A := by
    intro u hu v hv huv
    simp only [A, mem_iUnion, Finset.mem_Icc, exists_prop] at hu hv
    obtain ⟨i, ⟨h1, h2⟩, ⟨a, ha⟩, rfl⟩ := hu
    obtain ⟨j, ⟨h1', h2'⟩, ⟨b, hb⟩, rfl⟩ := hv
    rw [hsecπ i h1 h2, hsecπ j h1' h2'] at huv
    subst huv
    rcases lt_trichotomy i j with hij | rfl | hij
    · obtain rfl | hij' := (Nat.succ_le_of_lt hij).eq_or_lt
      · exact hcross i h1 h2' a ha hb
      · exact absurd hb (disjoint_left.1 (hc.disjoint i j h1 hij' h2') ha)
    · rfl
    · obtain rfl | hij' := (Nat.succ_le_of_lt hij).eq_or_lt
      · exact (hcross j h1' h2 a hb ha).symm
      · exact absurd ha (disjoint_left.1 (hc.disjoint j i h1' hij' h2) hb)
  have hlh := hπ.isLocalHomeomorph
  obtain ⟨V, hVo, hAV, hVi⟩ := hAi.exists_isOpen_superset hAc
    (fun u _ => hπ.continuous.continuousAt) fun u _ => by
      obtain ⟨φ, hu, rfl⟩ := hlh u
      exact ⟨φ.source, φ.open_source.mem_nhds hu, φ.injOn⟩
  set N : Set S.carrier := Subtype.val '' (π '' V)
  have hNo : IsOpen N := hMo.isOpenMap_subtype_val _ (hlh.isOpenMap _ hVo)
  have hNG : chainSupport c (2 * g) ⊆ N := fun y hy => by
    obtain ⟨i, h1, h2, hi⟩ := mem_chainSupport.1 hy
    refine ⟨⟨y, fun h => hq (mem_singleton_iff.1 h ▸ hy)⟩, ⟨sec i ⟨_, hi⟩, hAV ?_, hsecπ i h1 h2 _⟩,
      rfl⟩
    exact mem_biUnion (Finset.mem_Icc.2 ⟨h1, h2⟩) ⟨_, rfl⟩
  let ρ : OpenPartialHomeomorph E ({q}ᶜ : Set S.carrier) :=
    OpenPartialHomeomorph.ofContinuousOpen
      (hVi.toPartialEquiv π V) hπ.continuous.continuousOn hlh.isOpenMap hVo
  -- the loops of the neighbourhood lift to loops
  have hsec1 : (p 1 : S.carrier) ∈ (c 1).range := ⟨s 1, (hp 1 le_rfl (by omega)).symm⟩
  have hN1 : ∀ ℓ : Path (p 1) (p 1), (∀ t, (ℓ t : S.carrier) ∈ N) →
      hπ.monodromy (pathClass ℓ) (et 1) = et 1 := fun ℓ hℓ => by
    have hℓ' : ∀ t, ℓ t ∈ π '' V := fun t => by
      obtain ⟨y, hy, hyt⟩ := hℓ t
      rwa [← Subtype.ext hyt]
    have het : (et 1 : E) ∈ V := hAV (mem_biUnion (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      ⟨⟨p 1, hsec1⟩, hsec0 1 le_rfl (by omega) hsec1⟩)
    have hρ : ρ.symm (p 1) = et 1 := by
      have := ρ.left_inv (x := (et 1 : E)) het
      rwa [show ρ (et 1 : E) = p 1 from (et 1).2] at this
    refine Subtype.ext ?_
    have h := hπ.monodromy_eq_section (sec := fun z : π '' V => ρ.symm z)
      (ρ.continuousOn_symm.comp_continuous continuous_subtype_val fun z => z.2)
      (fun z => ρ.right_inv z.2) ℓ hℓ' (e := et 1) hρ
    exact h.trans hρ
  -- pushing every loop into the neighbourhood
  obtain ⟨Θ⟩ := hc.nonempty_homeomorph_complex hg hS
  let θ : ℂ → S.carrier := fun z => Θ z
  have hθ : IsOpenEmbedding θ :=
    ((isCompact_support (c := c) (2 * g)).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal).comp
      Θ.isOpenEmbedding
  have hout : Nᶜ ⊆ range θ := fun y hy =>
    ⟨Θ.symm ⟨y, fun h => hy (hNG h)⟩, by simp [θ]⟩
  obtain ⟨R, hR⟩ := (hθ.isInducing.isCompact_preimage'
    hNo.isClosed_compl.isCompact hout).isBounded.subset_closedBall (Θ.symm ⟨q, hq⟩)
  set z₀ := Θ.symm ⟨q, hq⟩
  set R' : ℝ := |R| + 1
  have hR' : 0 < R' := by positivity
  let φ : ℂ → S.carrier := θ ∘ ((Homeomorph.smulOfNeZero R' hR'.ne').trans (Homeomorph.addLeft z₀))
  have hφ : IsOpenEmbedding φ := hθ.comp (Homeomorph.isOpenEmbedding _)
  have hφ0 : φ 0 = q := by simp [φ, θ, z₀, Homeomorph.smulOfNeZero]
  have hball : (φ '' Metric.ball 0 1)ᶜ ⊆ N := fun y hy => by
    by_contra hyN
    obtain ⟨w, rfl⟩ := hout hyN
    refine hy ⟨R'⁻¹ • (w - z₀), ?_, ?_⟩
    · have := hR (show w ∈ θ ⁻¹' Nᶜ from hyN)
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR',
        inv_mul_lt_one₀ hR']
      exact (this.trans (le_abs_self R)).trans_lt (lt_add_one _)
    · simp [φ, Homeomorph.smulOfNeZero, hR'.ne']
  have hp1G : (p 1 : S.carrier) ∈ chainSupport c (2 * g) :=
    mem_chainSupport.2 ⟨1, le_rfl, by omega, hsec1⟩
  have hx1 : (p 1 : S.carrier) ∈ (φ '' Metric.ball 0 1)ᶜ := fun ⟨w, _, hw⟩ =>
    (Θ _).2 (show θ _ ∈ chainSupport c (2 * g) from hw.symm ▸ hp1G)
  have hpush : ∀ γ : Path.Homotopic.Quotient (p 1) (p 1), ∃ ℓ : Path (p 1) (p 1),
      (∀ t, (ℓ t : S.carrier) ∈ N) ∧ γ = (pathClass ℓ) := by
    have hsurj := (bijective_map_compl_image_ball hφ ⟨_, hx1⟩).2
    intro γ
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    let i : C(({q}ᶜ : Set S.carrier), ({φ 0}ᶜ : Set S.carrier)) :=
      ⟨fun y => ⟨y, by simp [hφ0]⟩, by fun_prop⟩
    let j : C(({φ 0}ᶜ : Set S.carrier), ({q}ᶜ : Set S.carrier)) :=
      ⟨fun y => ⟨y, by simpa [hφ0] using y.2⟩, by fun_prop⟩
    obtain ⟨δ, hδ⟩ := hsurj (FundamentalGroup.fromPath ((pathClass γ).map i))
    induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
    refine ⟨((δ.map (complBallToPunctured φ).continuous).map j.continuous).cast rfl rfl,
      fun t => hball (δ t).2, ?_⟩
    exact (congrArg (fun Q : Path.Homotopic.Quotient _ _ => Q.map j) hδ).symm
  refine eq_top_iff.2 fun γ _ => (hfix γ).2 ?_
  obtain ⟨ℓ, hℓ, hγℓ⟩ :=
    hpush (((pathClass (τ 1)).symm.trans (FundamentalGroup.toPath γ)).trans (pathClass (τ 1)))
  refine (hπ.monodromy_bijective (pathClass (τ 1))).1 ?_
  have h := congrArg (fun Q => hπ.monodromy Q (et 1)) hγℓ
  simp only [hπ.monodromy_trans_apply, hN1 ℓ hℓ] at h
  refine Eq.trans ?_ h
  rw [← hπ.monodromy_trans_apply (pathClass (τ 1)) (pathClass (τ 1)).symm,
    Path.Homotopic.Quotient.trans_symm,
    hπ.monodromy_refl]
  rfl

end IsTransverseChain

end Canon

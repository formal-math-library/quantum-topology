/-
A three-fold model is a simple irregular branched covering.
-/
import Canon.Lemmas.BranchedCover.FlatChartShrink
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.BranchedCover.Meridian
import Canon.Lemmas.BranchedCover.ThreeFold.FinishLocal
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Topology.BranchedCover.Simple
import Canon.Topology.Covering.Deck

/-!
# The covering of the complement of the branch set in a three-fold model

Let `p : M → X` be a three-fold model over `K` with `M` a compact manifold.  The preimage of the
complement is connected when `M` is, every meridian exchanges two sheets, so the monodromy is
all permutations of the three sheets and the covering is irregular; in the 3-sphere, `p` is a
branched covering over `K` in the sense of Fox.

## Main results

* `BranchedCover.IsThreeFoldModel.isConnected_preimage_compl`
* `BranchedCover.IsThreeFoldModel.isBranchedCoveringOverLink`
* `BranchedCover.IsThreeFoldModel.isSwap_monodromy`
* `BranchedCover.IsThreeFoldModel.monodromy_surjective_and_not_normal`
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

/-- Whether the monodromy of a class is a transposition does not change along a change of base
point. -/
theorem IsCoveringMap.isSwap_monodromyPerm_map_path {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p) {x y : X} (δ : Path x y)
    (g : FundamentalGroup X x) [DecidableEq (p ⁻¹' {x})] [DecidableEq (p ⁻¹' {y})]
    (h : (cov.monodromyPerm x g).IsSwap) :
    (cov.monodromyPerm y (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g)).IsSwap := by
  obtain ⟨a, b, hab, hg⟩ := h
  let φ := Equiv.ofBijective _ (cov.monodromy_bijective (Path.Homotopic.Quotient.mk δ))
  refine ⟨φ a, φ b, φ.injective.ne hab, Equiv.ext fun z => ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective z
  have hback : cov.monodromy (Path.Homotopic.Quotient.mk δ.symm) (φ w) = w := by
    show cov.monodromy _ (cov.monodromy (Path.Homotopic.Quotient.mk δ) w) = w
    rw [← cov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reflTransSymm δ⟩,
      Path.Homotopic.Quotient.mk_refl, cov.monodromy_refl]
    rfl
  rw [IsCoveringMap.coe_monodromyPerm, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    cov.monodromy_trans_apply, cov.monodromy_trans_apply, hback, Equiv.swap_apply_def]
  have hw : cov.monodromy (FundamentalGroup.toPath g) w = Equiv.swap a b w := by
    rw [← hg]; rfl
  rw [hw, Equiv.swap_apply_def]
  simp only [φ.injective.eq_iff]
  split_ifs <;> rfl

/-- A transitive group of permutations of three points that contains a transposition is all of
them. -/
theorem Subgroup.eq_top_of_isSwap_of_transitive {α : Type*} [Finite α] [DecidableEq α]
    (hcard : Nat.card α = 3) (H : Subgroup (Equiv.Perm α)) {ζ : Equiv.Perm α} (hζ : ζ.IsSwap)
    (hζH : ζ ∈ H) (htrans : ∀ a b : α, ∃ τ ∈ H, τ a = b) : H = ⊤ := by
  obtain ⟨a, b, hab, rfl⟩ := hζ
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    by_contra! hc
    have h2 : Finset.univ ⊆ ({a, b} : Finset α) := fun x _ => by
      by_cases hx : x = a
      · simp [hx]
      · simp [hc x hx]
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ, hcard, Finset.card_pair hab] at h4
    omega
  have hall : ∀ x, x = a ∨ x = b ∨ x = c := fun x => by
    by_contra! hx
    have h4 := Finset.card_le_univ ({x, a, b, c} : Finset α)
    rw [hcard, Finset.card_insert_of_notMem (by simp [hx.1, hx.2.1, hx.2.2]),
      Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton] at h4
    omega
  have hconj : ∀ {x y : α} {τ : Equiv.Perm α}, Equiv.swap x y ∈ H → τ ∈ H →
      Equiv.swap (τ x) (τ y) ∈ H := by
    intro x y τ hxy hτ
    rw [Equiv.swap_apply_apply]
    exact H.mul_mem (H.mul_mem hτ hxy) (H.inv_mem hτ)
  obtain ⟨τ, hτ, hτa⟩ := htrans a c
  have h1 := hconj hζH hτ
  rw [hτa] at h1
  -- every transposition lies in the subgroup
  have hac : Equiv.swap a c ∈ H ∧ Equiv.swap b c ∈ H := by
    rcases hall (τ b) with h | h | h
    · rw [h, Equiv.swap_comm] at h1
      refine ⟨h1, ?_⟩
      have := hconj h1 hζH
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca hcb] at this
    · rw [h, Equiv.swap_comm] at h1
      refine ⟨?_, h1⟩
      have := hconj h1 hζH
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb] at this
    · exact absurd (τ.injective (hτa.trans h.symm)) hab
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨x, y, hxy, rfl⟩
  rcases hall x with hx | hx | hx <;> rcases hall y with hy | hy | hy <;> subst hx hy <;>
    first
      | exact absurd rfl hxy
      | exact hζH
      | exact hac.1
      | exact hac.2
      | (rw [SetLike.mem_coe, Equiv.swap_comm]
         first | exact hζH | exact hac.1 | exact hac.2)

/-- At the image of a point near which the map is a power map, the branch set has a chart onto
`ℂ × ℝ` in which it is the axis. -/
theorem HasBranchingIndex.exists_chart {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {p : M → X} {B : Set X} {x : M} {m : ℕ} (h : HasBranchingIndex ℝ p B x m) :
    ∃ e : OpenPartialHomeomorph X (ℂ × ℝ),
      p x ∈ e.source ∧ e.target = univ ∧ ∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0 := by
  have hb := h.mem
  obtain ⟨-, e, e', hmaps, -, hx, -, -, -, -, hB⟩ := h
  exact e'.exists_univ_of_straighten hB (hmaps hx) hb

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {K : Set X}

/-- A point with a branching index has, inside any neighbourhood, an open one that stays
preconnected and nonempty off the preimage of the branch set, the point in its closure. -/
theorem exists_isPreconnected_diff_of_hasBranchingIndex {x : M} {m : ℕ}
    (h : HasBranchingIndex ℝ p K x m) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ U ⊆ N, IsOpen U ∧ x ∈ U ∧ (U \ p ⁻¹' K).Nonempty ∧ IsPreconnected (U \ p ⁻¹' K) := by
  obtain ⟨hm, e, f, hmaps, -, hx, -, -, hex, hef, hfB⟩ := h
  have h0 : ((0 : ℂ), (0 : ℝ)) ∈ e.target ∩ e.symm ⁻¹' interior N := by
    refine ⟨hex ▸ e.map_source hx, ?_⟩
    rw [mem_preimage, ← hex, e.left_inv hx]
    exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm isOpen_interior) _ h0
  have hsub : Metric.ball ((0 : ℂ), (0 : ℝ)) r ⊆ e.target := fun q hq => (hrN hq).1
  have hK : ∀ y ∈ e.source, y ∈ p ⁻¹' K ↔ (e y).1 = 0 := fun y hy => by
    rw [mem_preimage, hfB _ (hmaps hy), hef y hy]
    exact pow_eq_zero_iff hm.ne'
  refine ⟨e.symm '' Metric.ball ((0 : ℂ), (0 : ℝ)) r, ?_,
    e.symm.isOpen_image_of_subset_source isOpen_ball hsub,
    ⟨_, mem_ball_self hr, by rw [← hex, e.left_inv hx]⟩, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact interior_subset (hrN hq).2
  · have hq : (((r / 2 : ℝ) : ℂ), (0 : ℝ)) ∈ Metric.ball ((0 : ℂ), (0 : ℝ)) r := by
      rw [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), max_lt_iff]
      exact ⟨by linarith, hr⟩
    refine ⟨e.symm _, ⟨_, hq, rfl⟩, fun hc => ?_⟩
    rw [hK _ (e.map_target (hsub hq)), e.right_inv (hsub hq)] at hc
    exact (by positivity : (r / 2 : ℝ) ≠ 0) (Complex.ofReal_eq_zero.1 hc)
  · have himg : e.symm '' Metric.ball ((0 : ℂ), (0 : ℝ)) r \ p ⁻¹' K =
        e.symm '' (Metric.ball ((0 : ℂ), (0 : ℝ)) r \ {q : ℂ × ℝ | q.1 = 0}) := by
      ext y
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hy⟩
        refine ⟨q, ⟨hq, fun h => hy ?_⟩, rfl⟩
        rw [hK _ (e.map_target (hsub hq)), e.right_inv (hsub hq)]
        exact h
      · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
        refine ⟨⟨q, hq, rfl⟩, fun h => hq0 ?_⟩
        rw [hK _ (e.map_target (hsub hq)), e.right_inv (hsub hq)] at h
        exact h
    rw [himg]
    exact (isPreconnected_ball_diff_axis 0 r).image _
      (e.continuousOn_symm.mono (sdiff_subset.trans hsub))

/-- The preimage of the complement of the branch set is connected. -/
theorem IsThreeFoldModel.isConnected_preimage_compl [ConnectedSpace M] (h : IsThreeFoldModel p K)
    (hK : IsClosed K) : IsConnected (p ⁻¹' Kᶜ) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  refine ⟨?_, ?_⟩
  · by_cases hx : p x₀ ∈ K
    · obtain ⟨m, hm⟩ : ∃ m, HasBranchingIndex ℝ p K x₀ m :=
        (h.hasBranchingIndex hx).elim (fun h => ⟨2, h⟩) fun h => ⟨1, h⟩
      obtain ⟨U, -, -, -, ⟨y, -, hy⟩, -⟩ :=
        exists_isPreconnected_diff_of_hasBranchingIndex hm Filter.univ_mem
      exact ⟨y, hy⟩
    · exact ⟨x₀, hx⟩
  · rw [preimage_compl]
    refine isPreconnected_compl_of_forall_exists_isPreconnected_diff (hK.preimage h.continuous)
      fun c hc V hV => ?_
    rcases h.hasBranchingIndex hc with hm | hm <;>
      exact exists_isPreconnected_diff_of_hasBranchingIndex hm hV

/-- **A three-fold model over a tame link is a branched covering in the sense of Fox.** -/
theorem IsThreeFoldModel.isBranchedCoveringOverLink {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsThreeFoldModel p K)
    (hK : IsClassicalLink K) : IsBranchedCoveringOverLink K p := by
  refine isBranchedCoveringOverLink_of_finite hK h.continuous h.surjective h.finite_fiber
    h.isCoveringMapOn fun x hx => ?_
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hVo, hxV, _⟩, hVN⟩ =>
    Filter.mem_of_superset (hVo.mem_nhds hxV) hVN⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, HasBranchingIndex ℝ p K x m :=
    (h.hasBranchingIndex hx).elim (fun h => ⟨2, h⟩) fun h => ⟨1, h⟩
  obtain ⟨U, hUN, hUo, hxU, hne, hpre⟩ :=
    exists_isPreconnected_diff_of_hasBranchingIndex hm hN
  refine ⟨U, ⟨hUo, hxU, ?_⟩, hUN⟩
  rw [preimage_compl, ← sdiff_eq]
  exact ⟨hne, hpre⟩

/-- The fibres of the restriction to the complement have three points. -/
theorem IsThreeFoldModel.card_fiber_restrictPreimage (h : IsThreeFoldModel p K) (b : ↥Kᶜ) :
    Nat.card (Kᶜ.restrictPreimage p ⁻¹' {b}) = 3 := by
  rw [← h.card_fiber b b.2]
  refine Nat.card_congr ⟨fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩,
    fun a => ⟨⟨a.1, ?_⟩, Subtype.ext a.2⟩, fun a => rfl, fun a => rfl⟩
  rw [mem_preimage, show p a.1 = (b : X) from a.2]
  exact b.2

/-- The loop of radius `c` around the axis in a chart that straightens `K`. -/
theorem exists_axisLoop (e : OpenPartialHomeomorph X (ℂ × ℝ))
    (hB : ∀ z ∈ e.source, z ∈ K ↔ (e z).1 = 0) {c : ℝ} (hc : c ≠ 0)
    (hmem : ∀ z : Circle, ((c : ℂ) * z, (0 : ℝ)) ∈ e.target) :
    ∃ γ : C(Circle, ↥Kᶜ), ∀ z : Circle, (γ z : X) = e.symm ((c : ℂ) * z, 0) :=
  ⟨⟨fun z => ⟨e.symm ((c : ℂ) * z, 0), fun h => by
      have := (hB _ (e.map_target (hmem z))).1 h
      rw [e.right_inv (hmem z)] at this
      exact mul_ne_zero (by exact_mod_cast hc) z.coe_ne_zero this⟩,
    (e.continuousOn_symm.comp_continuous (by fun_prop) hmem).subtype_mk _⟩, fun _ => rfl⟩

open Classical in
/-- A small loop around the branch set exchanges the two points of the folded sheet and fixes
that of the plain one. -/
theorem IsThreeFoldModel.isSwap_monodromy_small (h : IsThreeFoldModel p K)
    (hq : IsCoveringMap (Kᶜ.restrictPreimage p)) {W : Set X} (s : SheetPair p K W)
    (e' : OpenPartialHomeomorph X (ℂ × ℝ)) (ht : e'.target = branchingCylinder)
    (hB : ∀ z ∈ e'.source, z ∈ K ↔ (e' z).1 = 0) (hsub : e'.source ⊆ W) (γ : C(Circle, ↥Kᶜ))
    (hγ : ∀ z : Circle, (γ z : X) = e'.symm (((1 / 4 : ℝ) : ℂ) * z, 0)) :
    (hq.monodromyPerm (γ 1) (FundamentalGroup.circleClass γ)).IsSwap := by
  obtain ⟨e, het, hes, he⟩ := s.exists_fold_chart e' ht hB hsub
  have hcyl : ∀ {u : ℂ}, ‖u‖ < 1 → (u, (0 : ℝ)) ∈ branchingCylinder := fun hu =>
    mem_branchingCylinder.2 ⟨hu, by simp⟩
  have h4 : ∀ z : Circle, ‖((1 / 4 : ℝ) : ℂ) * z‖ < 1 := fun z => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]; norm_num
  have hexp : ∀ t : ℝ, (Circle.exp (2 * Real.pi * t) : ℂ) =
      Complex.exp (Real.pi * t * Complex.I) ^ 2 := fun t => by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  -- lifts to the folded sheet
  let lift : ℂ → I → M := fun ζ t => e.symm (ζ / 2 * Complex.exp (Real.pi * t * Complex.I), 0)
  have hliftmem : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ t : I,
      (ζ / 2 * Complex.exp (Real.pi * (t : ℝ) * Complex.I), (0 : ℝ)) ∈ e.target := fun ζ hζ t => by
    rw [het]
    refine hcyl ?_
    rw [norm_mul, norm_div, hζ, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hlift : ∀ ζ : ℂ, ζ ^ 2 = 1 → ∀ t : I,
      p (lift ζ t) = (γ (Circle.exp (2 * Real.pi * t)) : X) := fun ζ hζ t => by
    have hζ1 : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero).1 (by rw [← norm_pow, hζ, norm_one])
    have hm := hliftmem ζ hζ1 t
    have hs : lift ζ t ∈ e.source := e.map_target hm
    rw [hγ, ← e'.left_inv (hes.subset hs).2, he _ hs, e.right_inv hm]
    congr 2
    rw [mul_pow, div_pow, hζ, hexp]
    push_cast
    ring
  let mkLift : ∀ ζ : ℂ, ζ ^ 2 = 1 → I → ↥(p ⁻¹' Kᶜ) := fun ζ hζ t =>
    ⟨lift ζ t, by rw [mem_preimage, hlift ζ hζ t]; exact (γ _).2⟩
  have hcont : ∀ ζ : ℂ, ∀ hζ : ζ ^ 2 = 1, Continuous (mkLift ζ hζ) := fun ζ hζ =>
    (e.continuousOn_symm.comp_continuous (by fun_prop) (hliftmem ζ
      ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero).1
        (by rw [← norm_pow, hζ, norm_one])))).subtype_mk _
  -- the lift to the plain sheet
  obtain ⟨x₀, hx₀, hx₀'⟩ := s.bijOn_flat.surjOn
    (hsub (e'.map_target (ht.symm ▸ hcyl (h4 1))))
  have : Nonempty ↥s.flat := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨d, hdt, hds, hd⟩ := s.exists_flat_chart h.continuous e' hsub
  have hflat : ∀ z : Circle, (((1 / 4 : ℝ) : ℂ) * z, (0 : ℝ)) ∈ d.target := fun z => by
    rw [hdt, ht]; exact hcyl (h4 z)
  have hflatp : ∀ z : Circle, p (d.symm (((1 / 4 : ℝ) : ℂ) * z, 0)) = (γ z : X) := fun z => by
    have hs := d.map_target (hflat z)
    rw [hγ, ← e'.left_inv (hds.subset hs).2, hd _ hs, d.right_inv (hflat z)]
  let flatLift : Circle → ↥(p ⁻¹' Kᶜ) := fun z =>
    ⟨d.symm (((1 / 4 : ℝ) : ℂ) * z, 0), by rw [mem_preimage, hflatp]; exact (γ z).2⟩
  have hflatc : Continuous flatLift :=
    (d.continuousOn_symm.comp_continuous (by fun_prop) hflat).subtype_mk _
  have h10 : Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) = 1 := by simp
  have h11 : Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) = 1 := by simp
  -- the three points of the fibre
  let a : ∀ ζ : ℂ, ζ ^ 2 = 1 → Kᶜ.restrictPreimage p ⁻¹' {γ 1} := fun ζ hζ =>
    ⟨mkLift ζ hζ 0, Subtype.ext ((hlift ζ hζ 0).trans (by rw [h10]))⟩
  let b : Kᶜ.restrictPreimage p ⁻¹' {γ 1} := ⟨flatLift 1, Subtype.ext (hflatp 1)⟩
  set P := hq.monodromyPerm (γ 1) (FundamentalGroup.circleClass γ)
  have hPa : ∀ ζ : ℂ, ∀ hζ : ζ ^ 2 = 1, P (a ζ hζ) = a (-ζ) (by rw [neg_sq, hζ]) := by
    intro ζ hζ
    refine Subtype.ext ?_
    refine (hq.monodromy_mk_eq_of_lift (FundamentalGroup.circleLoop γ) (a ζ hζ) (hcont ζ hζ)
      (fun t => Subtype.ext (hlift ζ hζ t)) rfl).trans (Subtype.ext ?_)
    show e.symm _ = e.symm _
    simp [Complex.exp_pi_mul_I, neg_div]
  have hPb : P b = b := by
    refine Subtype.ext ?_
    refine (hq.monodromy_mk_eq_of_lift (FundamentalGroup.circleLoop γ) b
      (hflatc.comp (by fun_prop : Continuous fun t : I => Circle.exp (2 * Real.pi * (t : ℝ))))
      (fun t => Subtype.ext (hflatp _)) (by simp [b])).trans ?_
    rw [Function.comp_apply, h11]
  have h1 : (1 : ℂ) ^ 2 = 1 := one_pow 2
  have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have hfold : ∀ ζ : ℂ, ∀ hζ : ζ ^ 2 = 1, ((a ζ hζ).1 : M) ∈ s.fold := fun ζ hζ =>
    (hes.subset (e.map_target (hliftmem ζ ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ)
      two_ne_zero).1 (by rw [← norm_pow, hζ, norm_one])) 0))).1
  have hbflat : (b.1 : M) ∈ s.flat := (hds.subset (d.map_target (hflat 1))).1
  have hne : a 1 h1 ≠ a (-1) h2 := fun hc => by
    have hc' : lift 1 0 = lift (-1) 0 := congrArg (fun z => (z.1 : M)) hc
    have h3 := congrArg e hc'
    simp only [lift] at h3
    rw [e.right_inv (hliftmem 1 (by simp) 0), e.right_inv (hliftmem (-1) (by simp) 0)] at h3
    norm_num at h3
  have hneb : ∀ ζ : ℂ, ∀ hζ : ζ ^ 2 = 1, a ζ hζ ≠ b := fun ζ hζ hc =>
    disjoint_left.1 s.disjoint (hfold ζ hζ)
      (by rw [show ((a ζ hζ).1 : M) = b.1 from congrArg (fun z => (z.1 : M)) hc]; exact hbflat)
  have hcard := h.card_fiber_restrictPreimage (γ 1)
  have : Finite (Kᶜ.restrictPreimage p ⁻¹' {γ 1}) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have := Fintype.ofFinite (Kᶜ.restrictPreimage p ⁻¹' {γ 1})
  rw [Nat.card_eq_fintype_card] at hcard
  have hall : ∀ z, z = a 1 h1 ∨ z = a (-1) h2 ∨ z = b := fun z => by
    by_contra! hz
    have h5 := Finset.card_le_univ
      ({z, a 1 h1, a (-1) h2, b} : Finset (Kᶜ.restrictPreimage p ⁻¹' {γ 1}))
    rw [hcard, Finset.card_insert_of_notMem (by simp [hz.1, hz.2.1, hz.2.2]),
      Finset.card_insert_of_notMem (by simp [hne, hneb]),
      Finset.card_insert_of_notMem (by simp [hneb]), Finset.card_singleton] at h5
    omega
  have hP1 : P (a 1 h1) = a (-1) h2 := hPa 1 h1
  have hP2 : P (a (-1) h2) = a 1 h1 := by
    rw [hPa (-1) h2]
    simp only [neg_neg]
  refine ⟨a 1 h1, a (-1) h2, hne, Equiv.ext fun z => ?_⟩
  rcases hall z with rfl | rfl | rfl
  · rw [hP1, Equiv.swap_apply_left]
  · rw [hP2, Equiv.swap_apply_right]
  · rw [hPb, Equiv.swap_apply_of_ne_of_ne (hneb 1 h1).symm (hneb (-1) h2).symm]

variable [CompactSpace M] [T2Space M] [T2Space X]

open Classical in
/-- **Meridians exchange two sheets.** -/
theorem IsThreeFoldModel.isSwap_monodromy (h : IsThreeFoldModel p K)
    (hq : IsCoveringMap (Kᶜ.restrictPreimage p)) {x : ↥Kᶜ} {g : FundamentalGroup ↥Kᶜ x}
    (hg : IsMeridianAt K g) : (hq.monodromyPerm x g).IsSwap := by
  obtain ⟨e, y, m, δ, ht, hB, hm, rfl⟩ := hg
  refine hq.isSwap_monodromyPerm_map_path δ _ ?_
  have hmem : ∀ q : ℂ × ℝ, q ∈ e.target := fun q => ht ▸ mem_univ q
  have hy₀ : e.symm (0, 0) ∈ K := (hB _ (e.map_target (hmem _))).2 (by rw [e.right_inv (hmem _)])
  obtain ⟨W, -, hyW, ⟨s⟩⟩ := h.exists_sheetPair hy₀ isOpen_univ (mem_univ _)
  have hpre : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm s.isOpen_base
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hpre ((0 : ℂ), (0 : ℝ)) ⟨hmem _, hyW⟩
  -- the chart shrunk to the cylinder of radius `r`
  let sc : ℂ × ℝ ≃ₜ ℂ × ℝ := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
  let e' : OpenPartialHomeomorph X (ℂ × ℝ) := e.trans
    (sc.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet _ isOpen_branchingCylinder))
  have he't : e'.target = branchingCylinder := by
    simp only [e', OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      Homeomorph.toOpenPartialHomeomorph_target, ht]
    simp
  have he's : ∀ z ∈ e'.source, z ∈ e.source ∧ r⁻¹ • e z ∈ branchingCylinder := fun z hz => by
    simpa [e', sc] using hz
  have he'B : ∀ z ∈ e'.source, z ∈ K ↔ (e' z).1 = 0 := fun z hz => by
    rw [hB z (he's z hz).1]
    simp [e', sc, hr.ne']
  have he'W : e'.source ⊆ W := fun z hz => by
    obtain ⟨h1, h2⟩ := he's z hz
    rw [mem_branchingCylinder] at h2
    have h3 : e z ∈ Metric.ball ((0 : ℂ), (0 : ℝ)) r := by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hr, smul_eq_mul] at h2
      refine ⟨by simpa using (inv_mul_lt_iff₀ hr).1 h2.1, ?_⟩
      have h4 := h2.2
      rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one] at h4
      exact h4
    have := (hrW h3).2
    rwa [mem_preimage, e.left_inv h1] at this
  have he'symm : ∀ q : ℂ × ℝ, e'.symm q = e.symm (r • q) := fun q => by
    simp [e', sc]
  -- the free homotopy between the meridian and the small loop
  obtain ⟨γ₁, hγ₁⟩ := exists_axisLoop e hB one_ne_zero fun z => hmem _
  obtain ⟨γs, hγs⟩ := exists_axisLoop e hB (by positivity : r / 4 ≠ 0) fun z => hmem _
  have hρ : ∀ u : I, (0 : ℝ) < (1 - (u : ℝ)) + (u : ℝ) * (r / 4) := fun u => by
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith [u.2.2, mul_pos h0 hr]
  have hH : ∀ q : I × Circle,
      e.symm ((((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (r / 4) : ℝ) : ℂ) * q.2, 0) ∈ Kᶜ := fun q hq' => by
    have h1 := (hB _ (e.map_target (hmem _))).1 hq'
    rw [e.right_inv (hmem _)] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ q.1).ne') q.2.coe_ne_zero h1
  have hhom : γ₁.Homotopic γs :=
    ⟨⟨⟨fun q => ⟨_, hH q⟩, (e.continuousOn_symm.comp_continuous (by fun_prop)
        fun q => hmem _).subtype_mk _⟩, fun z => Subtype.ext (by simp [hγ₁]),
      fun z => Subtype.ext (by simp [hγs])⟩⟩
  have hy : y = γ₁ 1 := by
    refine Subtype.ext ?_
    rw [hγ₁, show (y : X) = m 0 by rw [m.source], hm]
    simp
  subst hy
  have hm' : m = FundamentalGroup.circleLoop γ₁ := Path.ext (funext fun t => Subtype.ext (by
    rw [hm]
    show _ = (γ₁ (Circle.exp (2 * Real.pi * t)) : X)
    rw [hγ₁, Circle.coe_exp]
    push_cast
    rw [one_mul]))
  subst hm'
  obtain ⟨δ', hδ'⟩ := (FundamentalGroup.representsLoop_circleClass γ₁).of_homotopic hhom
  have key := h.isSwap_monodromy_small hq s e' he't he'B he'W γs fun z => by
    rw [hγs, he'symm, Prod.smul_mk, smul_zero, Complex.real_smul]
    congr 2
    push_cast
    ring
  have := hq.isSwap_monodromyPerm_map_path δ'.symm _ key
  have h6 : FundamentalGroup.fundamentalGroupMulEquivOfPath δ'.symm
        (FundamentalGroup.circleClass γs) =
      FundamentalGroup.circleClass γ₁ :=
    (congrArg _ hδ'.symm).trans (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _)
  rw [h6] at this
  exact this

open Classical in
/-- **The monodromy of a three-fold model is irregular.** -/
theorem IsThreeFoldModel.monodromy_surjective_and_not_normal (h : IsThreeFoldModel p K)
    (hne : K.Nonempty) (hpc : IsPathConnected (p ⁻¹' Kᶜ))
    (hq : IsCoveringMap (Kᶜ.restrictPreimage p)) :
    (∀ b : ↥Kᶜ, Function.Surjective (hq.monodromyPerm b) ∧
      ∀ e : Kᶜ.restrictPreimage p ⁻¹' {b},
        ¬ ((MulAction.stabilizer (Equiv.Perm (Kᶜ.restrictPreimage p ⁻¹' {b})) e).comap
          (hq.monodromyPerm b)).Normal) ∧
    ¬ IsNormalCovering (Kᶜ.restrictPreimage p) ∧
    deckTransformations (Kᶜ.restrictPreimage p) = ⊥ := by
  have : PathConnectedSpace ↥(p ⁻¹' Kᶜ) := isPathConnected_iff_pathConnectedSpace.1 hpc
  have hfsurj : Function.Surjective (Kᶜ.restrictPreimage p) := fun b => by
    obtain ⟨x, hx⟩ := h.surjective b
    exact ⟨⟨x, by rw [mem_preimage, hx]; exact b.2⟩, Subtype.ext hx⟩
  have : PathConnectedSpace ↥Kᶜ := hfsurj.pathConnectedSpace hq.continuous
  -- the monodromy is transitive
  have htrans : ∀ (b : ↥Kᶜ) (a a' : Kᶜ.restrictPreimage p ⁻¹' {b}),
      ∃ g, hq.monodromyPerm b g a = a' := fun b a a' => by
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((PathConnectedSpace.somePath a.1 a'.1).map hq.continuous).cast a.2.symm a'.2.symm)), ?_⟩
    refine Subtype.ext ((hq.monodromy_mk_eq_of_lift _ a
      (PathConnectedSpace.somePath a.1 a'.1).continuous (fun t => rfl) (Path.source _)).trans ?_)
    exact Path.target _
  have hfin : ∀ b : ↥Kᶜ, Finite (Kᶜ.restrictPreimage p ⁻¹' {b}) := fun b =>
    Nat.finite_of_card_ne_zero (by rw [h.card_fiber_restrictPreimage b]; norm_num)
  have hsurj : ∀ b : ↥Kᶜ, Function.Surjective (hq.monodromyPerm b) := fun b => by
    have := hfin b
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x₂, x₁, -, -, h₂, -⟩ := h.exists_pair y hy
    obtain ⟨c, -, hct, hcB⟩ := h₂.exists_chart
    obtain ⟨x₀, g, hg⟩ := IsMeridianAt.exists_of_chart c hct hcB
    have hswap := hq.isSwap_monodromyPerm_map_path (PathConnectedSpace.somePath x₀ b) g
      (h.isSwap_monodromy hq hg)
    rw [← MonoidHom.range_eq_top]
    exact Subgroup.eq_top_of_isSwap_of_transitive (h.card_fiber_restrictPreimage b) _ hswap
      ⟨_, rfl⟩ fun a a' => (htrans b a a').elim fun g hg => ⟨_, ⟨g, rfl⟩, hg⟩
  -- the stabiliser of a point is not normal
  have hnormal : ∀ (b : ↥Kᶜ) (a : Kᶜ.restrictPreimage p ⁻¹' {b}),
      ¬ (MulAction.stabilizer (Equiv.Perm (Kᶜ.restrictPreimage p ⁻¹' {b})) a).Normal := by
    intro b a hn
    have := hfin b
    have := Fintype.ofFinite (Kᶜ.restrictPreimage p ⁻¹' {b})
    have hcard := h.card_fiber_restrictPreimage b
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨c, d, hca, hda, hcd⟩ : ∃ c d, c ≠ a ∧ d ≠ a ∧ c ≠ d := by
      obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
      by_contra! hall
      have h2 : Finset.univ ⊆ ({a, c} : Finset _) := fun x _ => by
        by_cases hx : x = a
        · simp [hx]
        · simp [hall c x hc hx]
      have h4 := Finset.card_le_card h2
      rw [Finset.card_univ, hcard, Finset.card_pair hc.symm] at h4
      omega
    have hmem : Equiv.swap c d ∈ MulAction.stabilizer (Equiv.Perm _) a := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
        Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm]
    have h1 := hn.conj_mem _ hmem (Equiv.swap a c)
    rw [← Equiv.swap_apply_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hda hcd.symm, MulAction.mem_stabilizer_iff,
      Equiv.Perm.smul_def, Equiv.swap_apply_left] at h1
    exact hda h1
  -- deck transformations commute with the monodromy
  have hdeck : ∀ f ∈ deckTransformations (Kᶜ.restrictPreimage p), f = 1 := by
    intro f hf
    have hfp : ∀ z, Kᶜ.restrictPreimage p (f z) = Kᶜ.restrictPreimage p z := fun z => congrFun hf z
    obtain ⟨z₀⟩ : Nonempty ↥(p ⁻¹' Kᶜ) := hpc.nonempty.to_subtype
    set b := Kᶜ.restrictPreimage p z₀
    let φ : Kᶜ.restrictPreimage p ⁻¹' {b} → Kᶜ.restrictPreimage p ⁻¹' {b} :=
      fun a => ⟨f a.1, (hfp a.1).trans a.2⟩
    have hcomm : ∀ (ζ : Equiv.Perm (Kᶜ.restrictPreimage p ⁻¹' {b})) a, φ (ζ a) = ζ (φ a) :=
      fun ζ a => by
        obtain ⟨g, rfl⟩ := hsurj b ζ
        exact Subtype.ext (hq.map_monodromy hq f.continuous hfp g a)
    have hfix : φ ⟨z₀, rfl⟩ = ⟨z₀, rfl⟩ := by
      by_contra hne'
      have := hfin b
      have := Fintype.ofFinite (Kᶜ.restrictPreimage p ⁻¹' {b})
      have hcard := h.card_fiber_restrictPreimage b
      rw [Nat.card_eq_fintype_card] at hcard
      obtain ⟨c, hca, hcd⟩ : ∃ c, c ≠ (⟨z₀, rfl⟩ : Kᶜ.restrictPreimage p ⁻¹' {b}) ∧
          c ≠ φ ⟨z₀, rfl⟩ := by
        by_contra! hall
        have h2 : Finset.univ ⊆ ({⟨z₀, rfl⟩, φ ⟨z₀, rfl⟩} : Finset _) := fun x _ => by
          by_cases hx : x = ⟨z₀, rfl⟩
          · simp [hx]
          · simp [hall x hx]
        have h4 := Finset.card_le_card h2
        rw [Finset.card_univ, hcard, Finset.card_pair (Ne.symm hne')] at h4
        omega
      have h1 := hcomm (Equiv.swap (φ ⟨z₀, rfl⟩) c) ⟨z₀, rfl⟩
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hne') hca.symm, Equiv.swap_apply_left] at h1
      exact hcd h1.symm
    refine Homeomorph.ext fun z => ?_
    exact congrFun (hq.eq_of_comp_eq f.continuous continuous_id (funext hfp) z₀
      (congrArg Subtype.val hfix)) z
  refine ⟨fun b => ⟨hsurj b, fun e hn => hnormal b e ?_⟩, fun hN => ?_,
    (Subgroup.eq_bot_iff_forall _).2 hdeck⟩
  · have h1 := hn.map (hq.monodromyPerm b) (hsurj b)
    rwa [Subgroup.map_comap_eq_self_of_surjective (hsurj b)] at h1
  · obtain ⟨z₀⟩ : Nonempty ↥(p ⁻¹' Kᶜ) := hpc.nonempty.to_subtype
    set b := Kᶜ.restrictPreimage p z₀
    have := hfin b
    have := Fintype.ofFinite (Kᶜ.restrictPreimage p ⁻¹' {b})
    have hcard := h.card_fiber_restrictPreimage b
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [hcard]; norm_num) (⟨z₀, rfl⟩ : Kᶜ.restrictPreimage p ⁻¹' {b})
    obtain ⟨f, hf, hfz⟩ := hN.exists_deck z₀ a.1 a.2.symm
    rw [hdeck f hf] at hfz
    exact ha (Subtype.ext hfz.symm)

end BranchedCover

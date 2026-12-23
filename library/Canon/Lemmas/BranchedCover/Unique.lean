/-
Uniqueness of double branched coverings.
-/
import Canon.Manifold3.BranchedCover
import Canon.Lemmas.BranchedCover.Models
import Canon.Lemmas.Covering.TwoSheets
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.PathConnected

/-!
# Uniqueness of double branched coverings

Two double coverings of a space `X` branched along the same set `B` are isomorphic over `X`, as
soon as the complement of `B` has only one connected covering with two sheets.

Over the complement of `B` both are coverings with two sheets.  Their total spaces are connected,
because the two points over a point near `B` are joined by a path that goes half way round `B`.
If the fundamental group of the complement has only one non-trivial homomorphism to the group
with two elements, the two coverings are isomorphic (`Canon/Lemmas/Covering/TwoSheets.lean`),
and the isomorphism extends over the points above `B`: each point of `B` has one preimage, whose
neighbourhoods are the preimages of the neighbourhoods of the point.

## Main results

* `BranchedCover.existsUnique_of_mem`, `BranchedCover.continuousAt_of_mem`,
  `BranchedCover.isClosed_of_isDoubleBranchedCover`, `BranchedCover.isOpen_preimage_compl`,
  `BranchedCover.exists_nhds_preimage_subset`: the structure of a double branched covering near
  its branch set.
* `BranchedCover.pathConnectedSpace_preimage_compl`: the covering of the complement is connected.
* `BranchedCover.exists_continuous_extension`: maps of the coverings of the complement extend.
* `BranchedCover.exists_homeomorph_of_isDoubleBranchedCover`: uniqueness.
-/

open Set Topology Manifold3

noncomputable section

namespace BranchedCover

variable {M M' X : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {p : M → X} {p' : M' → X} {B : Set X}

/-- Near a point of its branch set, a double branched covering is the map `(z, t) ↦ (z², t)` in
suitable charts. -/
theorem exists_charts_sq (h : IsDoubleBranchedCover p B) {b : X} (hb : b ∈ B) :
    ∃ (e : OpenPartialHomeomorph M (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, x ∈ B ↔ (e' x).1 = 0 :=
  (exists_charts_sq_iff_polarDouble p B b).2 (h.2 b hb)

/-- A point of the branch set of a double branched covering has exactly one preimage. -/
theorem existsUnique_of_mem (h : IsDoubleBranchedCover p B) {b : X} (hb : b ∈ B) :
    ∃! y, p y = b := by
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := exists_charts_sq h hb
  have h0 : (e' b).1 = 0 := (hB b hbs).1 hb
  have hsq : ((e' b).1 ^ 2, (e' b).2) = e' b := by
    rw [h0]
    exact Prod.ext (by simp [h0]) rfl
  have hmem : e' b ∈ e.target := by
    rw [ht, mem_preimage, hsq]
    exact e'.map_source hbs
  have h1 : e.symm (e' b) ∈ e.source := e.map_target hmem
  refine ⟨e.symm (e' b), ?_, fun y hy => ?_⟩
  · have h2 : p (e.symm (e' b)) ∈ e'.source := by
      rw [hs] at h1
      exact h1
    apply e'.injOn h2 hbs
    rw [hcomm _ h1, e.right_inv hmem, hsq]
  · have hy1 : y ∈ e.source := by
      rw [hs, mem_preimage, hy]
      exact hbs
    have h2 : ((e y).1 ^ 2, (e y).2) = e' b := by rw [← hcomm y hy1, hy]
    have h3 : e y = e' b := by
      have h5 := congrArg Prod.snd h2
      have h6 := congrArg Prod.fst h2
      refine Prod.ext ?_ h5
      have h4 : (e y).1 ^ 2 = 0 := h6.trans h0
      rw [h0]
      exact pow_eq_zero_iff two_ne_zero |>.1 h4
    rw [← h3, e.left_inv hy1]

/-- A double branched covering is continuous at the points over its branch set. -/
theorem continuousAt_of_mem (h : IsDoubleBranchedCover p B) {y : M} (hy : p y ∈ B) :
    ContinuousAt p y := by
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := exists_charts_sq h hy
  have hys : y ∈ e.source := by
    rw [hs]
    exact hbs
  have hcont : ContinuousOn (fun z => e'.symm ((e z).1 ^ 2, (e z).2)) e.source := by
    have h1 : ContinuousOn (fun z => ((e z).1 ^ 2, (e z).2)) e.source :=
      continuous_sqModel.comp_continuousOn e.continuousOn
    refine e'.continuousOn_symm.comp h1 fun z hz => ?_
    rw [← hcomm z hz]
    refine e'.map_source ?_
    rw [hs] at hz
    exact hz
  have hcont' : ContinuousOn p e.source := by
    refine hcont.congr fun z hz => ?_
    have hz' : p z ∈ e'.source := by
      rw [hs] at hz
      exact hz
    simp only
    rw [← hcomm z hz, e'.left_inv hz']
  exact hcont'.continuousAt (e.open_source.mem_nhds hys)

/-- The branch set of a double branched covering is closed. -/
theorem isClosed_of_isDoubleBranchedCover (h : IsDoubleBranchedCover p B) : IsClosed B := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(h.1 x hx).eventually] with y hy hyB
  obtain ⟨z, hz, hu⟩ := existsUnique_of_mem h hyB
  have h1 : Nat.card (p ⁻¹' {y}) = 1 := by
    have : Unique (p ⁻¹' {y}) :=
      { default := ⟨z, hz⟩
        uniq := fun w => Subtype.ext (hu w w.2) }
    exact Nat.card_unique
  have h2 : Nat.card (p ⁻¹' {y}) = 2 := by simpa using hy.natCard_fiber
  omega

/-- The part of the covering space of a double branched covering that lies over the complement
of the branch set is open. -/
theorem isOpen_preimage_compl (h : IsDoubleBranchedCover p B) : IsOpen (p ⁻¹' Bᶜ) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  exact (h.1 (p y) hy).continuousAt.preimage_mem_nhds
    ((isClosed_of_isDoubleBranchedCover h).isOpen_compl.mem_nhds hy)

/-- The preimages of the neighbourhoods of a point of the branch set of a double branched
covering form a basis of neighbourhoods of the point over it. -/
theorem exists_nhds_preimage_subset (h : IsDoubleBranchedCover p B) {y : M} (hy : p y ∈ B)
    {V : Set M} (hV : V ∈ 𝓝 y) : ∃ W ∈ 𝓝 (p y), p ⁻¹' W ⊆ V := by
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := exists_charts_sq h hy
  have hys : y ∈ e.source := by
    rw [hs]
    exact hbs
  have h0 : (e y).1 = 0 := by
    have h1 : (e' (p y)).1 = 0 := (hB _ hbs).1 hy
    rw [hcomm y hys] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 h1
  have hV' : e '' (V ∩ e.source) ∈ 𝓝 (e y) :=
    e.image_mem_nhds hys (Filter.inter_mem hV (e.open_source.mem_nhds hys))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV'
  set δ : ℝ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  refine ⟨e'.source ∩ e' ⁻¹' Metric.ball (e' (p y)) (δ ^ 2),
    Filter.inter_mem (e'.open_source.mem_nhds hbs)
      ((e'.continuousAt hbs).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))), ?_⟩
  rintro z ⟨hz1, hz2⟩
  have hzs : z ∈ e.source := by
    rw [hs]
    exact hz1
  have hz3 : dist (e' (p z)) (e' (p y)) < δ ^ 2 := hz2
  rw [hcomm z hzs, hcomm y hys, Prod.dist_eq, max_lt_iff, h0] at hz3
  obtain ⟨hz4, hz5⟩ := hz3
  have hz6 : ‖(e z).1‖ < δ := by
    rw [dist_eq_norm] at hz4
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, norm_pow] at hz4
    exact lt_of_pow_lt_pow_left₀ 2 hδ0.le hz4
  have hz7 : e z ∈ Metric.ball (e y) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, h0, dist_zero_right]
    refine ⟨lt_of_lt_of_le hz6 hδε, lt_of_lt_of_le hz5 ?_⟩
    calc δ ^ 2 ≤ δ := by nlinarith
      _ ≤ ε := hδε
  obtain ⟨v, ⟨hvV, hvs⟩, hv⟩ := hball hz7
  rw [← e.injOn hvs hzs hv]
  exact hvV

/-! ### The covering of the complement of the branch set -/

/-- Over the complement of its branch set, a double branched covering restricts to a covering
map. -/
theorem isCoveringMap_restrictPreimage (h : IsDoubleBranchedCover p B) :
    IsCoveringMap (Bᶜ.restrictPreimage p) :=
  (show IsCoveringMapOn p Bᶜ from fun x hx =>
    (h.1 x hx).to_isEvenlyCovered_preimage).isCoveringMap_restrictPreimage

/-- The restriction of a double branched covering over the complement of its branch set has two
points in every fibre. -/
theorem natCard_fiber_restrictPreimage (h : IsDoubleBranchedCover p B) (x : ↥Bᶜ) :
    Nat.card (Bᶜ.restrictPreimage p ⁻¹' {x}) = 2 := by
  have h2 : Nat.card (p ⁻¹' {(x : X)}) = 2 := by simpa using (h.1 x x.2).natCard_fiber
  rw [← h2]
  refine Nat.card_congr ⟨fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩,
    fun a => ⟨⟨a.1, ?_⟩, Subtype.ext a.2⟩, fun a => rfl, fun a => rfl⟩
  have h3 : p a.1 = x := a.2
  rw [mem_preimage, h3]
  exact x.2

/-- Near a point of the branch set, the two points of some fibre of a double branched covering
are joined by a path in the covering space that avoids the preimage of the branch set: there is
a point `a₀` off that preimage to which every point with the same image is joined. -/
theorem exists_joined_fiber (h : IsDoubleBranchedCover p B) (hB : B.Nonempty) :
    ∃ a₀ : ↥(p ⁻¹' Bᶜ), ∀ a : ↥(p ⁻¹' Bᶜ), p a = p a₀ → Joined a₀ a := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := exists_charts_sq h hb
  have h0 : (e' b).1 = 0 := (hB b hbs).1 hb
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e'.open_target.mem_nhds (e'.map_source hbs))
  -- the circle of radius `r / 2` around the axis, at the height of `b`, and its square root
  set w : ℝ := Real.sqrt (r / 2) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw2 : w ^ 2 = r / 2 := Real.sq_sqrt (by positivity)
  set c : ℝ → ℂ × ℝ := fun s => ((w : ℂ) * Complex.exp ((s : ℂ) * Complex.I), (e' b).2) with hc
  have hcc : Continuous c := by
    rw [hc]
    fun_prop
  have hnorm : ∀ s, ‖(c s).1‖ = w := by
    intro s
    rw [hc]
    simp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hw0.le]
  have hct : ∀ s, c s ∈ e.target := by
    intro s
    rw [ht, mem_preimage]
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [h0, dist_zero_right, norm_pow, hnorm, hw2]
      linarith
    · show dist (e' b).2 (e' b).2 < r
      rw [dist_self]
      exact hr
  have hcB : ∀ s, e.symm (c s) ∈ p ⁻¹' Bᶜ := by
    intro s
    have h1 : e.symm (c s) ∈ e.source := e.map_target (hct s)
    have h2 : p (e.symm (c s)) ∈ e'.source := by
      rw [hs] at h1
      exact h1
    rw [mem_preimage, mem_compl_iff, hB _ h2, hcomm _ h1, e.right_inv (hct s)]
    exact pow_ne_zero 2 (norm_ne_zero_iff.1 (by rw [hnorm]; exact hw0.ne'))
  have hcont : Continuous fun s : ℝ => (⟨e.symm (c s), hcB s⟩ : ↥(p ⁻¹' Bᶜ)) :=
    Continuous.subtype_mk (e.continuousOn_symm.comp_continuous hcc hct) _
  -- the two points of the fibre are joined along half of the circle
  have hjoin : Joined (⟨e.symm (c 0), hcB 0⟩ : ↥(p ⁻¹' Bᶜ)) ⟨e.symm (c Real.pi), hcB Real.pi⟩ := by
    refine ⟨⟨⟨fun s => ⟨e.symm (c (s * Real.pi)), hcB _⟩,
      hcont.comp (by fun_prop)⟩, ?_, ?_⟩⟩
    · simp
    · simp
  refine ⟨⟨e.symm (c 0), hcB 0⟩, fun a ha => ?_⟩
  have ha' : p a = p (e.symm (c 0)) := ha
  have h1 : e.symm (c 0) ∈ e.source := e.map_target (hct 0)
  have h2 : (a : M) ∈ e.source := by
    rw [hs, mem_preimage, ha']
    rw [hs] at h1
    exact h1
  have h3 : ((c 0).1 ^ 2, (c 0).2) = ((e a).1 ^ 2, (e a).2) := by
    rw [← hcomm _ h2, ha', hcomm _ h1, e.right_inv (hct 0)]
  rcases (sqModel_eq_iff _ _).1 h3 with h4 | h4
  · have h5 : (a : M) = e.symm (c 0) := by
      rw [← h4, e.left_inv h2]
    have h6 : a = ⟨e.symm (c 0), hcB 0⟩ := Subtype.ext h5
    rw [h6]
  · have h5 : c Real.pi = e a := by
      rw [h4, hc]
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [Complex.exp_pi_mul_I]
      simp
    have h6 : a = ⟨e.symm (c Real.pi), hcB Real.pi⟩ := by
      apply Subtype.ext
      simp only
      rw [h5, e.left_inv h2]
    rw [h6]
    exact hjoin

/-- The part of the covering space of a double branched covering over the complement of the
branch set is path-connected, when the complement is path-connected and the branch set is not
empty. -/
theorem pathConnectedSpace_preimage_compl (h : IsDoubleBranchedCover p B) (hB : B.Nonempty)
    [PathConnectedSpace ↥Bᶜ] : PathConnectedSpace ↥(p ⁻¹' Bᶜ) := by
  obtain ⟨a₀, ha₀⟩ := exists_joined_fiber h hB
  have hq := isCoveringMap_restrictPreimage h
  refine ⟨⟨a₀⟩, ?_⟩
  have key : ∀ a : ↥(p ⁻¹' Bᶜ), Joined a₀ a := by
    intro a
    let γ : Path (Bᶜ.restrictPreimage p a) (Bᶜ.restrictPreimage p a₀) :=
      PathConnectedSpace.somePath _ _
    let Γ := hq.liftPath γ a γ.source
    have hΓ0 : Γ 0 = a := hq.liftPath_zero γ a γ.source
    have hΓ1 : Bᶜ.restrictPreimage p (Γ 1) = Bᶜ.restrictPreimage p a₀ :=
      (congrFun (hq.liftPath_lifts γ a γ.source) 1).trans γ.target
    have h1 : Joined a₀ (Γ 1) := ha₀ (Γ 1) (congrArg Subtype.val hΓ1)
    have h2 : Joined a (Γ 1) := ⟨⟨Γ, hΓ0, rfl⟩⟩
    exact h1.trans h2.symm
  intro a a'
  exact (key a).symm.trans (key a')

/-! ### Uniqueness -/

/-- A continuous map over the base between the parts of two double branched coverings that lie
over the complement of the common branch set extends to a continuous map over the base between
the whole covering spaces. -/
theorem exists_continuous_extension (h : IsDoubleBranchedCover p B)
    (h' : IsDoubleBranchedCover p' B) {ψ : ↥(p ⁻¹' Bᶜ) → ↥(p' ⁻¹' Bᶜ)} (hψ : Continuous ψ)
    (hψp : ∀ a, p' (ψ a) = p a) :
    ∃ F : M → M', Continuous F ∧ (∀ y, p' (F y) = p y) ∧ ∀ a : ↥(p ⁻¹' Bᶜ), F a = ψ a := by
  classical
  let F : M → M' := fun y =>
    if hy : p y ∈ B then (existsUnique_of_mem h' hy).choose else (ψ ⟨y, hy⟩ : M')
  have hF1 : ∀ y, p' (F y) = p y := by
    intro y
    by_cases hy : p y ∈ B
    · simp only [F, dif_pos hy]
      exact (existsUnique_of_mem h' hy).choose_spec.1
    · simp only [F, dif_neg hy]
      exact hψp ⟨y, hy⟩
  have hF2 : ∀ a : ↥(p ⁻¹' Bᶜ), F a = ψ a := by
    intro a
    have ha : p a ∉ B := a.2
    simp only [F, dif_neg ha]
  refine ⟨F, continuous_iff_continuousAt.2 fun y => ?_, hF1, hF2⟩
  by_cases hy : p y ∈ B
  · intro V hV
    have hFy : p' (F y) ∈ B := by
      rw [hF1]
      exact hy
    obtain ⟨W, hW, hWV⟩ := exists_nhds_preimage_subset h' hFy hV
    rw [hF1] at hW
    rw [Filter.mem_map]
    refine Filter.mem_of_superset ((continuousAt_of_mem h hy).preimage_mem_nhds hW) fun z hz => ?_
    apply hWV
    rw [mem_preimage, hF1]
    exact hz
  · have hopen := isOpen_preimage_compl h
    have h1 : ContinuousAt (F ∘ (Subtype.val : ↥(p ⁻¹' Bᶜ) → M)) ⟨y, hy⟩ := by
      have h2 : F ∘ (Subtype.val : ↥(p ⁻¹' Bᶜ) → M) = fun a => (ψ a : M') := funext hF2
      rw [h2]
      exact (continuous_subtype_val.comp hψ).continuousAt
    exact (hopen.isOpenEmbedding_subtypeVal.continuousAt_iff).1 h1

/-- **Uniqueness of double branched coverings.**  Let `B` be a non-empty subset of a space `X`
whose complement is path-connected and locally path-connected, and such that the fundamental
group of the complement has at most one non-trivial homomorphism to the group with two elements.
Then any two double coverings of `X` branched along `B` are related by a homeomorphism of the
covering spaces over `X`. -/
theorem exists_homeomorph_of_isDoubleBranchedCover (h : IsDoubleBranchedCover p B)
    (h' : IsDoubleBranchedCover p' B) (hB : B.Nonempty) [PathConnectedSpace ↥Bᶜ]
    [LocallyPathConnectedSpace ↥Bᶜ] {x : ↥Bᶜ}
    (hH : ∀ χ χ' : FundamentalGroup ↥Bᶜ x →* Multiplicative (ZMod 2),
      χ ≠ 1 → χ' ≠ 1 → χ = χ') :
    ∃ φ : M ≃ₜ M', ∀ y, p' (φ y) = p y := by
  have := pathConnectedSpace_preimage_compl h hB
  have := pathConnectedSpace_preimage_compl h' hB
  obtain ⟨ψ, hψ⟩ := (isCoveringMap_restrictPreimage h).exists_homeomorph_of_card_fiber_eq_two
    (isCoveringMap_restrictPreimage h') (natCard_fiber_restrictPreimage h x)
    (natCard_fiber_restrictPreimage h' x) hH
  have hψ' : ∀ a, p' (ψ a) = p a := fun a => congrArg Subtype.val (hψ a)
  have hψs : ∀ a, p (ψ.symm a) = p' a := fun a => by
    have h1 := hψ' (ψ.symm a)
    rw [ψ.apply_symm_apply] at h1
    exact h1.symm
  obtain ⟨F, hF, hFp, hFψ⟩ := exists_continuous_extension h h' ψ.continuous hψ'
  obtain ⟨G, hG, hGp, hGψ⟩ := exists_continuous_extension h' h ψ.symm.continuous hψs
  have hGF : ∀ y, G (F y) = y := by
    intro y
    by_cases hy : p y ∈ B
    · exact (existsUnique_of_mem h hy).unique (by rw [hGp, hFp]) rfl
    · have h1 : F y = ψ ⟨y, hy⟩ := hFψ ⟨y, hy⟩
      rw [h1, hGψ, ψ.symm_apply_apply]
  have hFG : ∀ y, F (G y) = y := by
    intro y
    by_cases hy : p' y ∈ B
    · exact (existsUnique_of_mem h' hy).unique (by rw [hFp, hGp]) rfl
    · have h1 : G y = ψ.symm ⟨y, hy⟩ := hGψ ⟨y, hy⟩
      rw [h1, hFψ, ψ.apply_symm_apply]
  exact ⟨⟨⟨F, G, hGF, hFG⟩, hF, hG⟩, hFp⟩

end BranchedCover

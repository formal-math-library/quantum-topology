/-
The preimage of a tube around the branch set of a double branched covering.
-/
import Canon.Lemmas.BranchedCover.Unique
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Lifting a tube to a double branched covering

Let `p : M → X` be a double covering branched along `B`, and let `τ : ℝ × ℂ → X` parametrize an
open solid torus of `X`, periodically in the real coordinate, whose core `τ (s, 0)` is its
intersection with `B`.  Then the preimage of the solid torus is parametrized in the same way by
a map `ν : ℝ × ℂ → M`, and `p (ν (s, w))` is `τ (s, w²)` or `τ (s, e^{is} w²)`.

The proof pulls `p` back along `τ`.  The pullback is a double covering of `ℝ × ℂ` branched along
the line `ℝ × {0}`, whose complement has an infinite cyclic fundamental group, so by uniqueness it
is the model `(s, w) ↦ (s, w²)`.  In the model the translation by a period is `w ↦ w` or
`w ↦ -w`, the same everywhere since the complement of the line is connected; in the second case
the coordinate `w` is turned by `e^{is/2}`.

## Main results

* `BranchedCover.isEvenlyCovered_pullback_fst`, `BranchedCover.isOpenMap_pullback_snd`,
  `BranchedCover.isDoubleBranchedCover_pullback_fst`: evenly covered points and double branched
  coverings pull back along open maps that are locally injective.
* `BranchedCover.isDoubleBranchedCover_real_prod_sq`: the model over `ℝ × ℂ`.
* `BranchedCover.monoidHom_zmod_two_eq_of_punctured`: the complement of the line in `ℝ × ℂ` has
  only one connected covering with two sheets.
* `BranchedCover.exists_tube_lift`: the lifted tube.
-/

open Set Topology Manifold3

noncomputable section

namespace BranchedCover

section Pullback

variable {M X Y : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]

/-- The projection of a fibre product to its second factor is an open map when the map from the
first factor is open. -/
theorem isOpenMap_pullback_snd {f : M → X} {g : Y → X} (hf : Continuous f) (hg : IsOpenMap g) :
    IsOpenMap (fun x : {x : Y × M // g x.1 = f x.2} => x.1.2) := by
  intro W hW
  obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := isOpen_prod_iff.1 hW' x.1.1 x.1.2 hx
  refine Filter.mem_of_superset
    ((hV.inter ((hg U hU).preimage hf)).mem_nhds ⟨hxV, x.1.1, hxU, x.2⟩) ?_
  rintro m ⟨hmV, y, hyU, hy⟩
  exact ⟨⟨(y, m), hy⟩, hUV ⟨hyU, hmV⟩, rfl⟩

/-- Evenly covered points pull back: if `f` evenly covers `g y`, the projection of the fibre
product of `g` and `f` to the source of `g` evenly covers `y`, with the same fibre. -/
theorem isEvenlyCovered_pullback_fst {I : Type*} [TopologicalSpace I] {f : M → X} {g : Y → X}
    (hg : Continuous g) {y : Y} (h : IsEvenlyCovered f (g y) I) :
    IsEvenlyCovered (fun x : {x : Y × M // g x.1 = f x.2} => x.1.1) y I := by
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := h
  have hH' : ∀ (u : U) (i : I), f (H.symm (u, i)) = u := fun u i => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, g ⁻¹' U, hxU, hU.preimage hg,
    (hU.preimage hg).preimage (continuous_fst.comp continuous_subtype_val), ?_, ?_⟩
  · exact
      { toFun := fun x => (⟨x.1.1.1, x.2⟩,
          (H ⟨x.1.1.2, show f x.1.1.2 ∈ U from x.1.2 ▸ x.2⟩).2)
        invFun := fun q => ⟨⟨(q.1.1, (H.symm (⟨g q.1.1, q.1.2⟩, q.2)).1),
          (hH' ⟨g q.1.1, q.1.2⟩ q.2).symm⟩, q.1.2⟩
        left_inv := by
          rintro ⟨⟨⟨y', m⟩, hym⟩, hyU⟩
          have hym' : g y' = f m := hym
          have hmU : f m ∈ U := hym' ▸ hyU
          have h1 : H.symm (⟨g y', hyU⟩, (H ⟨m, hmU⟩).2) = ⟨m, hmU⟩ := by
            rw [Homeomorph.symm_apply_eq]
            exact Prod.ext (Subtype.ext (by rw [hH]; exact hym')) rfl
          exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val h1)))
        right_inv := by
          rintro ⟨⟨y', hy'⟩, i⟩
          refine Prod.ext rfl ?_
          show (H ⟨(H.symm (⟨g y', hy'⟩, i)).1, _⟩).2 = i
          rw [Subtype.coe_eta, H.apply_symm_apply]
        continuous_toFun := by
          refine Continuous.prodMk (Continuous.subtype_mk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _) ?_
          exact continuous_snd.comp (H.continuous.comp (Continuous.subtype_mk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
            (continuous_subtype_val.comp continuous_fst) ?_) _) _
          exact continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
            (Continuous.subtype_mk (hg.comp (continuous_subtype_val.comp continuous_fst)) _)
            continuous_snd)) }
  · intro x
    rfl

/-- A double branched covering is continuous. -/
theorem continuous_of_isDoubleBranchedCover {p : M → X} {B : Set X}
    (h : IsDoubleBranchedCover p B) : Continuous p :=
  continuous_iff_continuousAt.2 fun y => by
    by_cases hy : p y ∈ B
    · exact continuousAt_of_mem h hy
    · exact (h.1 (p y) hy).continuousAt

/-- **Double branched coverings pull back along local homeomorphisms.**  Let `p` be a double
covering branched along `B` and let `g` be a continuous open map into the base which is injective
near every point.  Then the projection of the fibre product of `g` and `p` to the source of `g` is
a double covering branched along the preimage of `B`. -/
theorem isDoubleBranchedCover_pullback_fst {p : M → X} {B : Set X}
    (h : IsDoubleBranchedCover p B) {g : Y → X} (hg : Continuous g) (hgo : IsOpenMap g)
    (hinj : ∀ y, ∃ N ∈ 𝓝 y, InjOn g N) :
    IsDoubleBranchedCover (fun x : {x : Y × M // g x.1 = p x.2} => x.1.1) (g ⁻¹' B) := by
  refine ⟨fun y hy => isEvenlyCovered_pullback_fst hg (h.1 (g y) hy), fun y hy => ?_⟩
  have hp := continuous_of_isDoubleBranchedCover h
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := h.2 (g y) hy
  obtain ⟨N₀, hN₀, hinjN⟩ := hinj y
  -- an open neighbourhood on which `g` is injective, inside the domain of the chart
  let N : Set Y := interior N₀ ∩ g ⁻¹' e'.source
  have hNo : IsOpen N := isOpen_interior.inter (e'.open_source.preimage hg)
  have hyN : y ∈ N := ⟨mem_interior_iff_mem_nhds.2 hN₀, hbs⟩
  have hNinj : InjOn g N := hinjN.mono (inter_subset_left.trans interior_subset)
  have : Nonempty Y := ⟨y⟩
  -- the chart downstairs
  let φ : OpenPartialHomeomorph Y X :=
    OpenPartialHomeomorph.ofContinuousOpen (hNinj.toPartialEquiv g N) hg.continuousOn hgo hNo
  let ê' : OpenPartialHomeomorph Y (ℂ × ℝ) := φ.trans e'
  have hê's : ê'.source = N := by
    show φ.source ∩ φ ⁻¹' e'.source = N
    exact inter_eq_left.2 fun z hz => hz.2
  have hê' : ∀ z, ê' z = e' (g z) := fun z => rfl
  -- the chart upstairs
  let F : {x : Y × M // g x.1 = p x.2} → ℂ × ℝ := fun x => e x.1.2
  let S : Set {x : Y × M // g x.1 = p x.2} := (fun x => x.1.1) ⁻¹' N
  have hSo : IsOpen S := hNo.preimage (continuous_fst.comp continuous_subtype_val)
  have hSe : ∀ x ∈ S, x.1.2 ∈ e.source := fun x hx => by
    rw [hs]
    show p x.1.2 ∈ e'.source
    rw [← x.2]
    exact hx.2
  have hFinj : InjOn F S := by
    intro x hx x' hx' hxx
    have h1 : x.1.2 = x'.1.2 := e.injOn (hSe x hx) (hSe x' hx') hxx
    have h2 : g x.1.1 = g x'.1.1 := by rw [x.2, x'.2, h1]
    exact Subtype.ext (Prod.ext (hNinj hx hx' h2) h1)
  have : Nonempty {x : Y × M // g x.1 = p x.2} :=
    ⟨⟨(y, (existsUnique_of_mem h hy).choose), (existsUnique_of_mem h hy).choose_spec.1.symm⟩⟩
  have hFc : ContinuousOn F S :=
    e.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn hSe
  have hFo : IsOpenMap (S.domRestrict F) := by
    intro W hW
    have h1 : IsOpen ((fun x : {x : Y × M // g x.1 = p x.2} => x.1.2) '' (Subtype.val '' W)) :=
      isOpenMap_pullback_snd hp hgo _ (hSo.isOpenMap_subtype_val _ hW)
    have h2 : S.domRestrict F '' W =
        e '' ((fun x : {x : Y × M // g x.1 = p x.2} => x.1.2) '' (Subtype.val '' W)) := by
      rw [image_image, image_image]
      rfl
    rw [h2]
    refine e.isOpen_image_of_subset_source h1 ?_
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    exact hSe w.1 w.2
  let ê : OpenPartialHomeomorph {x : Y × M // g x.1 = p x.2} (ℂ × ℝ) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hFinj.toPartialEquiv F S) hFc hFo hSo
  refine ⟨ê, ê', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hê's]
    exact hyN
  · rw [hê's]
    rfl
  · show F '' S = _
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : ê' x.1.1 = angleDoubling (e x.1.2) := by
        rw [hê', x.2]
        exact hcomm _ (hSe x hx)
      rw [mem_preimage, ← h1]
      exact ê'.map_source (by rw [hê's]; exact hx)
    · intro hz
      have hz' : angleDoubling z ∈ ê'.target := hz
      have hy' : ê'.symm (angleDoubling z) ∈ N := by
        rw [← hê's]
        exact ê'.map_target hz'
      have h1 : e' (g (ê'.symm (angleDoubling z))) = angleDoubling z := by
        rw [← hê']
        exact ê'.right_inv hz'
      have hzt : z ∈ e.target := by
        rw [ht, mem_preimage, ← h1]
        exact e'.map_source hy'.2
      have hm : e.symm z ∈ e.source := e.map_target hzt
      have hpm : p (e.symm z) ∈ e'.source := by
        rw [hs] at hm
        exact hm
      have h2 : g (ê'.symm (angleDoubling z)) = p (e.symm z) := by
        apply e'.injOn hy'.2 hpm
        rw [h1, hcomm _ hm, e.right_inv hzt]
      exact ⟨⟨(ê'.symm (angleDoubling z), e.symm z), h2⟩, hy', e.right_inv hzt⟩
  · intro x hx
    show e' (g x.1.1) = angleDoubling (e x.1.2)
    rw [x.2]
    exact hcomm _ (hSe x hx)
  · intro z hz
    rw [hê's] at hz
    exact hB (g z) hz.2

end Pullback

section Model

/-- The map `(s, w) ↦ (s, w²)` of `ℝ × ℂ` is a double covering branched along the line
`ℝ × {0}`. -/
theorem isDoubleBranchedCover_real_prod_sq :
    IsDoubleBranchedCover (fun q : ℝ × ℂ => (q.1, q.2 ^ 2)) {q | q.2 = 0} :=
  ⟨fun _ hx => isEvenlyCovered_prod_sq hx, fun b _ =>
    (exists_charts_sq_iff_polarDouble _ _ b).1
      (exists_charts_prod_sq (OpenPartialHomeomorph.refl ℝ) (mem_univ _))⟩

/-- The complement of the line `ℝ × {0}` in `ℝ × ℂ`, in polar coordinates: the direction of the
complex coordinate, the real coordinate and the logarithm of the distance to the line. -/
def puncturedHomeomorph : ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) ≃ₜ Circle × (ℝ × ℝ) where
  toFun q := (Circle.unitVector q.1.2 q.2, (q.1.1, Real.log ‖q.1.2‖))
  invFun z := ⟨(z.2.1, (Real.exp z.2.2 : ℂ) * (z.1 : ℂ)),
    mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (Circle.coe_ne_zero _)⟩
  left_inv := by
    rintro ⟨⟨s, w⟩, hw⟩
    have hw' : w ≠ 0 := hw
    refine Subtype.ext (Prod.ext rfl ?_)
    show (Real.exp (Real.log ‖w‖) : ℂ) * (Circle.unitVector w hw' : ℂ) = w
    rw [Real.exp_log (norm_pos_iff.2 hw')]
    exact (Circle.norm_mul_unitVector w hw').symm
  right_inv := by
    rintro ⟨u, s, r⟩
    obtain ⟨hv, hu⟩ := Circle.eq_unitVector (Real.exp_pos r) (u := u) rfl
    refine Prod.ext hu.symm (Prod.ext rfl ?_)
    show Real.log ‖(Real.exp r : ℂ) * (u : ℂ)‖ = r
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (Real.exp_pos r).le, Real.log_exp]
  continuous_toFun := by
    refine Continuous.prodMk ?_
      (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_)
    · exact (Circle.unitVectorMap (fun q : ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) => q.1.2)
        (continuous_snd.comp continuous_subtype_val) (fun q => q.2)).continuous
    · exact (continuous_snd.comp continuous_subtype_val).norm.log
        fun q => norm_ne_zero_iff.2 q.2
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_snd) ?_) _
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_subtype_val.comp continuous_fst)

/-- The fundamental group of the complement of the line `ℝ × {0}` in `ℝ × ℂ` has at most one
non-trivial homomorphism to the group with two elements. -/
theorem monoidHom_zmod_two_eq_of_punctured (x : ↥({q : ℝ × ℂ | q.2 = 0}ᶜ))
    {χ χ' : FundamentalGroup ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) x →* Multiplicative (ZMod 2)}
    (hχ : χ ≠ 1) (hχ' : χ' ≠ 1) : χ = χ' := by
  let E := FundamentalGroup.homeoCircleProdEquiv puncturedHomeomorph x
  have hgen : ∀ a, ∃ n : ℤ, a = E.symm (Multiplicative.ofAdd 1) ^ n := fun a =>
    ⟨Multiplicative.toAdd (E a), E.injective (by
      rw [map_zpow, E.apply_symm_apply, ← ofAdd_zsmul]
      simp)⟩
  have key : ∀ ψ : FundamentalGroup ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) x →* Multiplicative (ZMod 2),
      ψ ≠ 1 → ψ (E.symm (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1 := by
    intro ψ hψ
    by_contra hne
    have h2 : ∀ a : Multiplicative (ZMod 2), a ≠ Multiplicative.ofAdd 1 → a = 1 := by decide
    refine hψ (MonoidHom.ext fun a => ?_)
    obtain ⟨n, rfl⟩ := hgen a
    rw [map_zpow, h2 _ hne, one_zpow]
    rfl
  refine MonoidHom.ext fun a => ?_
  obtain ⟨n, rfl⟩ := hgen a
  rw [map_zpow, map_zpow, key χ hχ, key χ' hχ']

end Model

section Lift

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **The preimage of a tube around the branch set is a tube.**  Let `p` be a double covering
branched along `B` and let `τ` parametrize an open solid torus in the base, periodically in the
real coordinate, which meets `B` exactly in its core.  Then the preimage of the solid torus is
parametrized in the same way by a map `ν`, and in these coordinates the covering is
`(s, w) ↦ (s, w²)` or `(s, w) ↦ (s, e^{is} w²)`. -/
theorem exists_tube_lift (h : Manifold3.IsDoubleBranchedCover p B) {τ : ℝ × ℂ → X}
    (hτ : Continuous τ) (hτo : IsOpenMap τ) (hper : ∀ s w, τ (s + 2 * Real.pi, w) = τ (s, w))
    (hinj : ∀ s s' w w', τ (s, w) = τ (s', w') → w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi))
    (hB : ∀ s w, τ (s, w) ∈ B ↔ w = 0) :
    ∃ (ν : ℝ × ℂ → M) (ε : ℝ), (ε = 0 ∨ ε = 1) ∧ Continuous ν ∧ IsOpenMap ν ∧
      (∀ s w, ν (s + 2 * Real.pi, w) = ν (s, w)) ∧
      (∀ s s' w w', ν (s, w) = ν (s', w') → w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) ∧
      (∀ s w, p (ν (s, w)) = τ (s, Complex.exp (ε * s * Complex.I) * w ^ 2)) ∧
      Set.range ν = p ⁻¹' Set.range τ := by
  have hp := continuous_of_isDoubleBranchedCover h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- `τ` is injective near every point
  have hloc : ∀ q : ℝ × ℂ, ∃ N ∈ 𝓝 q, InjOn τ N := by
    intro q
    refine ⟨Ioo (q.1 - Real.pi) (q.1 + Real.pi) ×ˢ univ,
      prod_mem_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
        Filter.univ_mem, ?_⟩
    rintro ⟨s, w⟩ ⟨hs, -⟩ ⟨s', w'⟩ ⟨hs', -⟩ hq
    obtain ⟨hw, k, hk⟩ := hinj s s' w w' hq
    have hs1 : q.1 - Real.pi < s := hs.1
    have hs2 : s < q.1 + Real.pi := hs.2
    have hs1' : q.1 - Real.pi < s' := hs'.1
    have hs2' : s' < q.1 + Real.pi := hs'.2
    have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
    have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith
    have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 hpi.le
    have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 hpi.le
    have hk0 : k = 0 := by
      have h5 : k < 1 := by exact_mod_cast h3
      have h6 : -1 < k := by exact_mod_cast h4
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext hk hw
  -- the pullback of the covering along `τ`
  have hP := isDoubleBranchedCover_pullback_fst h hτ hτo hloc
  have hset : τ ⁻¹' B = {q : ℝ × ℂ | q.2 = 0} := by
    ext ⟨s, w⟩
    exact hB s w
  rw [hset] at hP
  have hne : ({q : ℝ × ℂ | q.2 = 0}).Nonempty := ⟨(0, 0), rfl⟩
  have hpc : PathConnectedSpace ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    FundamentalGroup.pathConnectedSpace_of_circleProd puncturedHomeomorph
  have hopen : IsOpen ({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl
  have hlpc : LocallyPathConnectedSpace ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    hopen.locallyPathConnectedSpace
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_isDoubleBranchedCover isDoubleBranchedCover_real_prod_sq
    hP hne (x := ⟨(0, 1), by simp⟩) fun χ χ' hχ hχ' => monoidHom_zmod_two_eq_of_punctured _ hχ hχ'
  -- the lift before untwisting
  let ν₀ : ℝ × ℂ → M := fun q => (φ q).1.2
  have hν₀p : ∀ q, p (ν₀ q) = τ (q.1, q.2 ^ 2) := fun q => by
    rw [← hφ q]
    exact (φ q).2.symm
  have hν₀c : Continuous ν₀ := continuous_snd.comp (continuous_subtype_val.comp φ.continuous)
  have hν₀o : IsOpenMap ν₀ := (isOpenMap_pullback_snd hp hτo).comp φ.isOpenMap
  have hF2 : ∀ q q', ν₀ q = ν₀ q' →
      q.2 ^ 2 = q'.2 ^ 2 ∧ ∃ k : ℤ, q.1 - q'.1 = k * (2 * Real.pi) := by
    intro q q' hq
    have h1 : τ (q.1, q.2 ^ 2) = τ (q'.1, q'.2 ^ 2) := by rw [← hν₀p, ← hν₀p, hq]
    exact hinj _ _ _ _ h1
  have hF3 : ∀ q q', ν₀ q = ν₀ q' → q.1 = q'.1 → q.2 ^ 2 = q'.2 ^ 2 → q = q' := by
    intro q q' hq h1 h2
    apply φ.injective
    refine Subtype.ext (Prod.ext ?_ hq)
    show (φ q).1.1 = (φ q').1.1
    rw [hφ q, hφ q']
    exact Prod.ext h1 h2
  -- the shift by a period, read in the model
  let T : {x : (ℝ × ℂ) × M // τ x.1 = p x.2} → {x : (ℝ × ℂ) × M // τ x.1 = p x.2} :=
    fun x => ⟨((x.1.1.1 + 2 * Real.pi, x.1.1.2), x.1.2), by rw [hper]; exact x.2⟩
  have hT : Continuous T := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_) _
    · exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).add
        continuous_const
    · exact continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val
  let ψ : ℝ × ℂ → ℝ × ℂ := fun q => φ.symm (T (φ q))
  have hψc : Continuous ψ := φ.symm.continuous.comp (hT.comp φ.continuous)
  have hψν : ∀ q, ν₀ (ψ q) = ν₀ q := fun q => by
    show (φ (φ.symm (T (φ q)))).1.2 = _
    rw [φ.apply_symm_apply]
  have hψm : ∀ q, ((ψ q).1, (ψ q).2 ^ 2) = (q.1 + 2 * Real.pi, q.2 ^ 2) := fun q => by
    rw [← hφ (ψ q)]
    show (φ (φ.symm (T (φ q)))).1.1 = _
    rw [φ.apply_symm_apply]
    show ((φ q).1.1.1 + 2 * Real.pi, (φ q).1.1.2) = _
    rw [hφ q]
  have hψ1 : ∀ q, (ψ q).1 = q.1 + 2 * Real.pi := fun q => congrArg Prod.fst (hψm q)
  have hψ2 : ∀ q, (ψ q).2 ^ 2 = q.2 ^ 2 := fun q => congrArg Prod.snd (hψm q)
  -- the shift is `w ↦ w` everywhere or `w ↦ -w` everywhere
  have hdich : ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∀ q, (ψ q).2 = c * q.2 := by
    have hcl1 : IsClosed {q : ℝ × ℂ | (ψ q).2 = q.2} :=
      isClosed_eq (continuous_snd.comp hψc) continuous_snd
    have hcl2 : IsClosed {q : ℝ × ℂ | (ψ q).2 = -q.2} :=
      isClosed_eq (continuous_snd.comp hψc) continuous_snd.neg
    have hcon : IsPreconnected ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ)) :=
      isPreconnected_univ.prod
        (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
    have hcov : (univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ) ⊆
        {q | (ψ q).2 = q.2} ∪ {q | (ψ q).2 = -q.2} := fun q _ =>
      sq_eq_sq_iff_eq_or_eq_neg.1 (hψ2 q)
    have hdisj : ¬ ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ) ∩
        ({q | (ψ q).2 = q.2} ∩ {q | (ψ q).2 = -q.2})).Nonempty := by
      rintro ⟨q, ⟨-, hq0⟩, hq1, hq2⟩
      have h3 : q.2 = -q.2 := hq1.symm.trans hq2
      exact hq0 (self_eq_neg.1 h3)
    have hzero : ∀ q : ℝ × ℂ, q.2 = 0 → (ψ q).2 = 0 := fun q hq => by
      have h1 := hψ2 q
      rw [hq, zero_pow two_ne_zero] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1 h1
    by_cases hA : ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ) ∩ {q | (ψ q).2 = q.2}).Nonempty
    · by_cases hB' : ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ) ∩ {q | (ψ q).2 = -q.2}).Nonempty
      · exact absurd (isPreconnected_closed_iff.1 hcon _ _ hcl1 hcl2 hcov hA hB') hdisj
      · refine ⟨1, Or.inl rfl, fun q => ?_⟩
        rw [one_mul]
        by_cases hq : q.2 = 0
        · rw [hzero q hq, hq]
        · rcases hcov ⟨mem_univ _, hq⟩ with h1 | h1
          · exact h1
          · exact absurd ⟨q, ⟨mem_univ _, hq⟩, h1⟩ hB'
    · refine ⟨-1, Or.inr rfl, fun q => ?_⟩
      rw [neg_one_mul]
      by_cases hq : q.2 = 0
      · rw [hzero q hq, hq, neg_zero]
      · rcases hcov ⟨mem_univ _, hq⟩ with h1 | h1
        · exact absurd ⟨q, ⟨mem_univ _, hq⟩, h1⟩ hA
        · exact h1
  obtain ⟨c, hc, hψc'⟩ := hdich
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, (ε = 0 ∨ ε = 1) ∧
      Complex.exp (ε * Real.pi * Complex.I) = c := by
    rcases hc with rfl | rfl
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inr rfl, by simp⟩
  -- the untwisting factor
  let u : ℝ → ℂ := fun s => Complex.exp (ε * s / 2 * Complex.I)
  have hu0 : ∀ s, u s ≠ 0 := fun s => Complex.exp_ne_zero _
  have hu2 : ∀ s, u s ^ 2 = Complex.exp (ε * s * Complex.I) := fun s => by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hushift : ∀ s, u (s + 2 * Real.pi) = c * u s := fun s => by
    show Complex.exp (ε * ((s + 2 * Real.pi : ℝ) : ℂ) / 2 * Complex.I) =
      c * Complex.exp (ε * s / 2 * Complex.I)
    rw [← hεc, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have huc : Continuous u := by fun_prop
  let ν : ℝ × ℂ → M := fun q => ν₀ (q.1, u q.1 * q.2)
  have hνper : ∀ s w, ν (s + 2 * Real.pi, w) = ν (s, w) := by
    intro s w
    show ν₀ (s + 2 * Real.pi, u (s + 2 * Real.pi) * w) = ν₀ (s, u s * w)
    rw [← hψν (s, u s * w)]
    congr 1
    refine Prod.ext (hψ1 (s, u s * w)).symm ?_
    show u (s + 2 * Real.pi) * w = (ψ (s, u s * w)).2
    rw [hψc', hushift, mul_assoc]
  refine ⟨ν, ε, hε, ?_, ?_, hνper, ?_, ?_, ?_⟩
  · exact hν₀c.comp (Continuous.prodMk continuous_fst
      ((huc.comp continuous_fst).mul continuous_snd))
  · let Θ : ℝ × ℂ ≃ₜ ℝ × ℂ :=
      { toFun := fun q => (q.1, u q.1 * q.2)
        invFun := fun q => (q.1, (u q.1)⁻¹ * q.2)
        left_inv := fun q => Prod.ext rfl (inv_mul_cancel_left₀ (hu0 _) _)
        right_inv := fun q => Prod.ext rfl (mul_inv_cancel_left₀ (hu0 _) _)
        continuous_toFun := Continuous.prodMk continuous_fst
          ((huc.comp continuous_fst).mul continuous_snd)
        continuous_invFun := Continuous.prodMk continuous_fst
          (((huc.comp continuous_fst).inv₀ fun q => hu0 _).mul continuous_snd) }
    exact hν₀o.comp Θ.isOpenMap
  · intro s s' w w' hνeq
    obtain ⟨-, k, hk⟩ := hF2 _ _ hνeq
    have hk' : s - s' = k * (2 * Real.pi) := hk
    have hper' : ν (s', w') = ν (s, w') := by
      have h1 : Function.Periodic (fun t => ν (t, w')) (2 * Real.pi) := fun t => hνper t w'
      have h2 := (h1.int_mul k) s'
      have h3 : s' + k * (2 * Real.pi) = s := by linarith
      simp only [h3] at h2
      exact h2.symm
    have h4 : ν₀ (s, u s * w) = ν₀ (s, u s * w') := hνeq.trans hper'
    obtain ⟨h5, -⟩ := hF2 _ _ h4
    have h6 := hF3 _ _ h4 rfl h5
    have h7 : u s * w = u s * w' := congrArg Prod.snd h6
    exact ⟨mul_left_cancel₀ (hu0 s) h7, k, hk'⟩
  · intro s w
    show p (ν₀ (s, u s * w)) = _
    rw [hν₀p]
    show τ (s, (u s * w) ^ 2) = _
    rw [mul_pow, hu2]
  · ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, (u q.1 * q.2) ^ 2), (hν₀p (q.1, u q.1 * q.2)).symm⟩
    · rintro ⟨q, hq⟩
      let x : {x : (ℝ × ℂ) × M // τ x.1 = p x.2} := ⟨(q, y), hq⟩
      refine ⟨((φ.symm x).1, (u (φ.symm x).1)⁻¹ * (φ.symm x).2), ?_⟩
      show ν₀ ((φ.symm x).1, u (φ.symm x).1 * ((u (φ.symm x).1)⁻¹ * (φ.symm x).2)) = y
      rw [mul_inv_cancel_left₀ (hu0 _)]
      show (φ (φ.symm x)).1.2 = y
      rw [φ.apply_symm_apply]

end Lift

end BranchedCover

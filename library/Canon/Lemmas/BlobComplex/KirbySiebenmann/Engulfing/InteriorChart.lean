/-
Homeomorphisms of a manifold with support in a chart of the interior.
-/
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Canon.Lemmas.PL.SelectionInverse
import Canon.Lemmas.StatementNotions.PLTopology.Affine
import Canon.StatementNotions.PLManifold

/-!
# Homeomorphisms with support in a chart

An interior point of a compact piecewise-linear manifold has arbitrarily small neighbourhoods that
are open balls.  A piecewise-linear homeomorphism of such a ball that is the identity off a compact
subset extends to the manifold by the identity.

## Main results

* `KirbySiebenmann.exists_ball_chart`: charts at the interior points.
* `KirbySiebenmann.exists_homeo_of_chart`: the extension.
-/

open Set Filter Topology PLBlob PLTopology
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace KirbySiebenmann

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {W S : Set V} {C : Set V'}

/-- A homeomorphism of a subset that corresponds to an open subset of `W`, extended to `W`. -/
def extend (hSW : S ⊆ W) (e : PLHomeo S C) (k : C → C) (x : W) : W :=
  open Classical in if h : x.1 ∈ S then ⟨e.symm (k (e ⟨x, h⟩)), hSW (e.symm _).2⟩ else x

theorem isPL_extend (hSW : S ⊆ W) (hS : ∀ x ∈ S, S ∈ 𝓝[W] x) (e : PLHomeo S C) {k : C → C}
    (hk : IsPL k) {K : Set C} (hK : IsCompact K) (hkK : ∀ y ∉ K, k y = y) :
    IsPL (extend hSW e k) := by
  obtain ⟨g, hg⟩ := exists_extension (e.symm ∘ k ∘ e)
  obtain ⟨G, hG⟩ := exists_extension (extend hSW e k)
  have hGg {x} (hx : x ∈ S) : G x = g x := by
    rw [show x = (⟨x, hSW hx⟩ : W).1 from rfl, hG, extend, dif_pos hx]
    exact (hg ⟨x, hx⟩).symm
  have h := (isPL_iff_isPLOn hg).1 (e.symm.isPL.comp (hk.comp e.isPL))
  refine (isPL_iff_isPLOn hG).2 fun x hx => ?_
  by_cases hxS : x ∈ S
  · obtain ⟨U, hU, hgU⟩ := h x hxS
    rw [← nhdsWithin_eq_of_subset hSW (hS x hxS)] at hU
    exact ⟨U ∩ S, inter_mem hU (hS x hxS), (hgU.mono inter_subset_left).congr fun y hy => hGg hy.2⟩
  · have hM : IsCompact (Subtype.val '' (e.symm '' K)) :=
      (hK.image (map_continuous e.symm)).image continuous_subtype_val
    refine ⟨W ∩ (Subtype.val '' (e.symm '' K))ᶜ, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hM.isClosed.isOpen_compl.mem_nhds ?_)),
      (isPLOn_id _).congr fun y hy => ?_⟩
    · rintro ⟨z, _, rfl⟩
      exact hxS z.2
    · by_cases hyS : y ∈ S
      · rw [hGg hyS, show y = (⟨y, hyS⟩ : S).1 from rfl, hg, Function.comp_apply,
          Function.comp_apply, hkK, e.symm_apply_apply]
        · rfl
        · exact fun h => hy.2 ⟨⟨y, hyS⟩, ⟨_, h, e.symm_apply_apply _⟩, rfl⟩
      · rw [show y = (⟨y, hy.1⟩ : W).1 from rfl, hG, extend, dif_neg hyS]
        rfl

theorem coe_extend (hSW : S ⊆ W) (e : PLHomeo S C) (k : C → C) (x : S) :
    (extend hSW e k ⟨x, hSW x.2⟩ : V) = e.symm (k (e x)) := by
  rw [extend, dif_pos x.2]

theorem extend_of_notMem (hSW : S ⊆ W) (e : PLHomeo S C) (k : C → C) {x : W} (hx : x.1 ∉ S) :
    extend hSW e k x = x := by
  rw [extend, dif_neg hx]

theorem leftInverse_extend (hSW : S ⊆ W) (e : PLHomeo S C) {k k' : C → C}
    (h : Function.LeftInverse k' k) :
    Function.LeftInverse (extend hSW e k') (extend hSW e k) := fun x => by
  by_cases hx : x.1 ∈ S
  · have h1 : extend hSW e k x = ⟨_, hSW (e.symm (k (e ⟨x, hx⟩))).2⟩ :=
      Subtype.ext (coe_extend hSW e k ⟨x, hx⟩)
    rw [h1]
    refine Subtype.ext ((coe_extend hSW e k' _).trans ?_)
    rw [e.apply_symm_apply, h, e.symm_apply_apply]
  · rw [extend_of_notMem hSW e k hx, extend_of_notMem hSW e k' hx]

/-- A piecewise-linear homeomorphism of an open part of `W` that is the identity off a compact set
extends by the identity. -/
theorem exists_homeo_extension (hSW : S ⊆ W) (hS : ∀ x ∈ S, S ∈ 𝓝[W] x) (e : PLHomeo S C)
    (k : PLHomeo C C) {K : Set C} (hK : IsCompact K) (hkK : ∀ y ∉ K, k y = y) :
    ∃ h : PLHomeo W W, (∀ x : S, (h ⟨x, hSW x.2⟩ : V) = e.symm (k (e x))) ∧
      ∀ x : W, x.1 ∉ S → h x = x := by
  have h1 := isPL_extend hSW hS e k.isPL hK hkK
  have h2 := isPL_extend hSW hS e k.symm.isPL hK fun y hy => by
    conv_lhs => rw [← hkK y hy]
    exact k.symm_apply_apply y
  exact ⟨{ toFun := extend hSW e k
           invFun := extend hSW e k.symm
           left_inv := leftInverse_extend hSW e k.symm_apply_apply
           right_inv := leftInverse_extend hSW e k.apply_symm_apply
           continuous_toFun := h1.continuous
           continuous_invFun := h2.continuous
           isPL_toFun := h1
           isPL_invFun := h2 }, coe_extend hSW e k, fun _ => extend_of_notMem hSW e k⟩

/-- The inverse of a piecewise-linear homeomorphism of a convex set is piecewise linear. -/
theorem isPL_symm_of_convex [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (hS : Convex ℝ S)
    (e : S ≃ₜ C) (he : IsPL e) : IsPL e.symm := by
  refine isPL_iff.2 ⟨e.symm.continuous, fun y => ?_⟩
  obtain ⟨v, hv, A, hA⟩ := ((isPL_iff.1 he).2 (e.symm y)).inverse (κ := Unit) (fun _ => hS)
    (iUnion_const S).symm univ_mem (continuous_subtype_val.comp e.continuous).continuousOn
    fun _ _ _ _ h => e.injective (Subtype.ext h)
  refine ⟨e.symm ⁻¹' v, e.symm.continuous.continuousAt hv, A, fun z hz => ?_⟩
  obtain ⟨a, ha, h⟩ := hA _ hz
  exact ⟨a, ha, h.trans (congrArg (fun z : C => a z) (e.apply_symm_apply z))⟩

/-- A bijective piecewise affine map that is the identity off a compact subset of a convex set
restricts to a piecewise-linear homeomorphism of this set. -/
theorem exists_plHomeo_of_bijective {n : ℕ} {C K : Set (Fin n → ℝ)} (hC : Convex ℝ C)
    (hK : IsCompact K) (hKC : K ⊆ C) {H : (Fin n → ℝ) → Fin n → ℝ} (hH : IsPiecewiseAffine H)
    (hb : Function.Bijective H) (hHK : ∀ z ∉ K, H z = z) :
    ∃ k : PLHomeo C C, ∀ z, (k z : Fin n → ℝ) = H z := by
  have hp : IsProperMap H := isProperMap_iff_tendsto_cocompact.2 ⟨hH.continuous,
    tendsto_id.congr' (mem_cocompact.2 ⟨K, hK, fun z hz => (hHK z hz).symm⟩)⟩
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    (Equiv.ofBijective H hb).toHomeomorphOfContinuousClosed hH.continuous hp.isClosedMap
  have hmem (z) : z ∈ C ↔ e z ∈ C := by
    refine ⟨fun hz => by_contra fun h => ?_, fun (hz : H z ∈ C) => by_contra fun h => ?_⟩
    · have h1 : H z = z := hb.1 (hHK (H z) fun h' => h (hKC h'))
      exact h (show H z ∈ C from h1.symm ▸ hz)
    · exact h (hHK z (fun h' => h (hKC h')) ▸ hz)
  let e' : C ≃ₜ C := e.subtype hmem
  have h1 : IsPL e' := isPL_iff.2 ⟨e'.continuous, fun x => by
    obtain ⟨A, hA⟩ := hH.exists_finset
    exact ⟨univ, univ_mem, A, fun y _ => hA y⟩⟩
  exact ⟨{ toHomeomorph := e', isPL_toFun := h1, isPL_invFun := isPL_symm_of_convex hC e' h1 },
    fun _ => rfl⟩

/-- **Homeomorphisms with support in a chart.**  A bijective piecewise affine map that is the
identity off a compact subset `K` of a chart gives a piecewise-linear homeomorphism of `W`. -/
theorem exists_homeo_of_chart {n : ℕ} {C K : Set (Fin n → ℝ)} (hSW : S ⊆ W)
    (hS : ∀ x ∈ S, S ∈ 𝓝[W] x) (e : PLHomeo S C) (hC : Convex ℝ C) (hK : IsCompact K) (hKC : K ⊆ C)
    {H : (Fin n → ℝ) → Fin n → ℝ} (hH : IsPiecewiseAffine H) (hb : Function.Bijective H)
    (hHK : ∀ z ∉ K, H z = z) :
    ∃ h : PLHomeo W W, (∀ x : S, ∃ y : S, (h ⟨x, hSW x.2⟩ : V) = y ∧ (e y : Fin n → ℝ) = H (e x)) ∧
      ∀ x : W, (∀ hx : x.1 ∈ S, (e ⟨x, hx⟩ : Fin n → ℝ) ∉ K) → h x = x := by
  obtain ⟨k, hk⟩ := exists_plHomeo_of_bijective hC hK hKC hH hb hHK
  have hkK (y : C) (hy : y ∉ (Subtype.val ⁻¹' K : Set C)) : k y = y :=
    Subtype.ext ((hk y).trans (hHK y hy))
  obtain ⟨h, h1, h2⟩ := exists_homeo_extension hSW hS e k
    ((IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hKC)).2 hK) hkK
  refine ⟨h, fun x => ⟨_, h1 x, by rw [e.apply_symm_apply, hk]⟩, fun x hx => ?_⟩
  by_cases hxS : x.1 ∈ S
  · refine Subtype.ext ((h1 ⟨x, hxS⟩).trans ?_)
    rw [hkK _ (hx hxS), e.symm_apply_apply]
  · exact h2 x hxS

/-- **Charts at the interior points**: every neighbourhood of an interior point contains an open
ball around it. -/
theorem exists_ball_chart {k : ℕ} {W : Manifold (k + 1)} {p : W} (hp : p ∉ W.rim) {O : Set W}
    (hO : O ∈ 𝓝 p) :
    ∃ (S : Set (Fin W.ambientDim → ℝ)) (e : PLHomeo S (Metric.ball (0 : Fin (k + 1) → ℝ) 1))
      (hpS : p.1 ∈ S), (e ⟨p, hpS⟩ : Fin (k + 1) → ℝ) = 0 ∧ S ⊆ Subtype.val '' O ∧
        ∀ x ∈ S, S ∈ 𝓝[W.carrier] x := by
  obtain ⟨B, hB, hBp, ⟨φ⟩⟩ := (W.isLocallyCube p p.2).exists_subset p.2
    (mem_nhds_subtype_iff_nhdsWithin.1 hO)
  have hBW : B ⊆ W.carrier := fun x hx => (hB hx).1
  have hpB : p.1 ∈ B := mem_of_mem_nhdsWithin p.2 hBp
  obtain ⟨c, hc⟩ : ∃ c : cube (k + 1), φ ⟨p, hpB⟩ = c := ⟨_, rfl⟩
  have hci : cube (k + 1) ∈ 𝓝 c.1 := by
    rw [← mem_interior_iff_mem_nhds, interior_Icc_pi]
    have h : ¬ ∃ i, c.1 i = 0 ∨ c.1 i = 1 := fun h => hp <| by
      rw [Manifold.rim, Manifold.mem_range_incl_iff, ← mem_boundarySet_iff]
      refine (mem_boundarySet_iff_of_germ hBW subset_rfl φ.toHomeomorph ⟨p, hpB⟩ hBp
        self_mem_nhdsWithin).2 ?_
      exact hc ▸ (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) c.2).2 h
    push Not at h
    exact fun i => ⟨(c.2.1 i).lt_of_ne' (h i).1, (c.2.2 i).lt_of_ne (h i).2⟩
  have hcs : φ.symm c = ⟨p, hpB⟩ := by rw [← hc, PLHomeo.symm_apply_apply]
  obtain ⟨r, hr, hrC, hrB⟩ : ∃ r > 0, Metric.ball c.1 r ⊆ cube (k + 1) ∧
      ∀ z : cube (k + 1), z.1 ∈ Metric.ball c.1 r → B ∈ 𝓝[W.carrier] (φ.symm z).1 := by
    have h : Tendsto (fun z : cube (k + 1) => (φ.symm z).1) (𝓝 c) (𝓝[W.carrier] p.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun z => hBW (φ.symm z).2⟩
      have := (continuous_subtype_val.comp (map_continuous φ.symm)).tendsto c
      rwa [Function.comp_apply, hcs] at this
    obtain ⟨O, hO, hOB⟩ := (mem_nhds_subtype _ _ _).1
      (h.eventually (eventually_eventually_nhdsWithin.2 hBp))
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem hci hO)
    exact ⟨r, hr, h.trans inter_subset_left, fun z hz => hOB (h hz).2⟩
  let S : Set (Fin W.ambientDim → ℝ) := {x | ∃ h : x ∈ B, (φ ⟨x, h⟩).1 ∈ Metric.ball c.1 r}
  have hSB : S ⊆ B := fun x hx => hx.1
  let a : (Fin (k + 1) → ℝ) →ᵃ[ℝ] Fin (k + 1) → ℝ :=
    r⁻¹ • (AffineMap.id ℝ _ - AffineMap.const ℝ _ c.1)
  let b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] Fin (k + 1) → ℝ := r • AffineMap.id ℝ _ + AffineMap.const ℝ _ c.1
  have ha (y) : a y = r⁻¹ • (y - c.1) := rfl
  have hb (z) : b z = r • z + c.1 := rfl
  let e : PLHomeo S (Metric.ball (0 : Fin (k + 1) → ℝ) 1) :=
    (φ.restrict (P' := S) (Q' := Metric.ball c.1 r) hSB hrC
      fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩).trans
    (.ofAffine a b a.continuous_of_finiteDimensional b.continuous_of_finiteDimensional
      (fun y hy => by
        rw [mem_ball_zero_iff, ha, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          inv_mul_lt_one₀ hr]
        exact mem_ball_iff_norm.1 hy)
      (fun z hz => by
        rw [mem_ball_iff_norm, hb, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz))
      (fun y _ => by rw [ha, hb, smul_inv_smul₀ hr.ne', sub_add_cancel])
      fun z _ => by rw [ha, hb, add_sub_cancel_right, inv_smul_smul₀ hr.ne'])
  refine ⟨S, e, ⟨hpB, hc ▸ Metric.mem_ball_self hr⟩, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show a (φ ⟨p, hpB⟩) = 0
    rw [ha, hc, sub_self, smul_zero]
  · exact (hB hx.1).2
  · obtain ⟨hxB, hx⟩ := hx
    have h1 := hrB _ hx
    rw [φ.symm_apply_apply] at h1
    rw [nhdsWithin_eq_of_subset hBW h1]
    have h2 : Continuous fun y : B => (φ y).1 := continuous_subtype_val.comp (map_continuous φ)
    have h3 : Subtype.val ⁻¹' S ∈ 𝓝 (⟨x, hxB⟩ : B) :=
      mem_of_superset (h2.continuousAt (Metric.isOpen_ball.mem_nhds hx)) fun y hy => ⟨y.2, hy⟩
    exact preimage_coe_mem_nhds_subtype.1 h3

end KirbySiebenmann

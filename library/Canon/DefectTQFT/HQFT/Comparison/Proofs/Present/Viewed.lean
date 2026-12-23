/-
A map homotopic to that of a drawn filling, constant high above the page.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.FreePlaces
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Pointed
import Canon.Lemmas.Knot.Stereographic

/-!
# The map seen from the viewer

The closed cap of the sphere of the points high above the page misses link and graph.  It is
squashed to a point by a homotopy supported near it, and the value at this point is moved to the
base point.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_viewed`: the map.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Topology
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- A motion of an open piece that is at rest off a compact set extends by rest. -/
theorem exists_extend_motion {V M : Type*} [TopologicalSpace V] [TopologicalSpace M] [T2Space M]
    {ι : V → M} (hι : IsOpenEmbedding ι) {K : Set V} (hK : IsCompact K) (Φ : C(V × I, V))
    (hΦ : ∀ v u, v ∉ K → Φ (v, u) = v) :
    ∃ H : C(M × I, M), (∀ v u, H (ι v, u) = ι (Φ (v, u))) ∧
      ∀ z u, z ∉ range ι → H (z, u) = z := by
  classical
  let e := hι.isEmbedding.toHomeomorph
  set F : M × I → M := fun p =>
    if h : p.1 ∈ range ι then ι (Φ (e.symm ⟨p.1, h⟩, p.2)) else p.1 with hF
  have hin : ∀ v u, F (ι v, u) = ι (Φ (v, u)) := fun v u => by
    simp only [hF, mem_range_self, dite_true]
    exact congrArg (fun v => ι (Φ (v, u))) (e.symm_apply_apply v)
  have hout : ∀ p : M × I, p.1 ∉ ι '' K → F p = p.1 := fun p hp => by
    by_cases h : p.1 ∈ range ι
    · obtain ⟨v, hv⟩ := h
      obtain ⟨y, u⟩ := p
      obtain rfl : ι v = y := hv
      rw [hin, hΦ v u fun hv => hp ⟨v, hv, rfl⟩]
    · simp only [hF, h, dite_false]
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun p => by
    by_cases h : p.1 ∈ range ι
    · refine ContinuousOn.continuousAt ?_ ((hι.isOpen_range.preimage continuous_fst).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have : (fun q : (Prod.fst ⁻¹' range ι : Set (M × I)) => F q) =
          fun q : (Prod.fst ⁻¹' range ι : Set (M × I)) =>
            ι (Φ (e.symm ⟨q.1.1, q.2⟩, q.1.2)) :=
        funext fun q => dif_pos q.2
      show Continuous fun q : (Prod.fst ⁻¹' range ι : Set (M × I)) => F q
      rw [this]
      exact hι.continuous.comp (Φ.continuous.comp (by fun_prop))
    · exact continuous_fst.continuousAt.congr (Filter.eventuallyEq_of_mem
        (((hK.image hι.continuous).isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
          fun hk => h (image_subset_range _ _ hk)) fun q hq => (hout q hq).symm)
  exact ⟨⟨F, hFc⟩, hin, fun z u hz => dif_neg hz⟩

/-- The height function of a cap of the sphere about the pole and the points above the page. -/
def capHeight (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  y 2 + y 3

/-- The height of a point of space in the sphere. -/
theorem capHeight_stereoInv (p : EuclideanSpace ℝ (Fin 3)) :
    capHeight (Knot.stereoInv p) = 1 + 2 * (p 2 - 1) / (‖p‖ ^ 2 + 1) := by
  simp [capHeight, Knot.stereoInv_apply]
  field_simp
  ring

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- Points over a page near the slots are below every cap close to the sphere point of height
one. -/
theorem capHeight_le_of_low {n : ℕ} {p : ℂ} {θ : ℝ} (hre : p.re < n) (hre' : -1 ≤ p.re)
    (him : |p.im| ≤ 1 / 2) :
    capHeight (Knot.stereoInv (spacePoint n p θ)) ≤ 1 - (((n : ℝ) + 2) ^ 2 + 1)⁻¹ := by
  rw [capHeight_stereoInv, spacePoint_apply_two, norm_sq_spacePoint]
  obtain ⟨h₁, h₂⟩ := abs_le.1 him
  set A := ((n : ℝ) - p.re) ^ 2 + p.im ^ 2 + 1 with hA
  have hA0 : 0 < A := by positivity
  have hAle : A ≤ ((n : ℝ) + 2) ^ 2 + 1 := by
    have : ((n : ℝ) - p.re) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [hA]
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h3 : 2 * (-p.im - 1) / A ≤ -(1 / A) := by
    rw [neg_div']
    gcongr
    linarith
  have h4 : (((n : ℝ) + 2) ^ 2 + 1)⁻¹ ≤ 1 / A := by
    rw [one_div]
    exact inv_anti₀ hA0 hAle
  linarith

/-- **The map seen from the viewer.** -/
theorem GraphBraid.exists_viewed [PathConnectedSpace X] (Q : GraphBraid P) (hQ : Q.IsExact) :
    ∃ g : C(↥P.graph.supportᶜ, X), P.map.Homotopic g ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
        ∀ h, g ⟨Q.surgery (Knot.stereoInv p), h⟩ = x := by
  obtain ⟨hT2, -, h, r, s, hemb, -⟩ := Q.isSurgeryMap
  set δ : ℝ := (((Q.slots : ℝ) + 2) ^ 2 + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by positivity |> fun h : (0 : ℝ) <
    ((Q.slots : ℝ) + 2) ^ 2 => by linarith)
  let cap : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {y | 1 - δ < capHeight y}
  have hcont : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      capHeight y := by unfold capHeight; fun_prop
  have hopen : IsOpen cap := isOpen_lt continuous_const hcont
  have hcompl : ∀ y ∈ cap, y ∈ Q.link.toSphere.complement := fun y hy => by
    rw [Knot.Link.mem_complement]
    intro i t e
    have e' : Knot.stereoInv (Q.link i t) = y := e
    rw [Q.link_eq, drawnLoop] at e'
    set θ := (Function.minimalPeriod (Braid.strandPerm Q.word) (Q.componentSlot i) : ℝ) * t
    have hr := Exact.drawnPoint_re_mem Q.word (Q.componentSlot i) θ
    have := capHeight_le_of_low (n := Q.slots) (θ := θ) (by linarith [hr.2]) (by linarith [hr.1])
      (abs_im_drawnPoint_le Q.word (Q.componentSlot i) θ)
    rw [e'] at this
    exact (not_lt.2 this) hy
  have hgraph : ∀ y ∈ cap, Q.surgery y ∈ P.graph.supportᶜ := fun y hy hs => by
    obtain ⟨p, θ, hm, e, h₁, h₂, h₃, -⟩ := Q.exists_of_mem_support hQ hs
    have := capHeight_le_of_low (θ := θ) h₁ h₂ h₃
    rw [← Q.surgery_injOn (hcompl y hy) hm e] at this
    exact (not_lt.2 this) hy
  let ι : cap → ↥P.graph.supportᶜ := fun y => ⟨Q.surgery y, hgraph y y.2⟩
  have hι : IsOpenEmbedding ι := by
    have h1 : IsOpenEmbedding fun y : cap => Q.surgery y :=
      hemb.comp (g := fun y : Q.link.toSphere.complement => Q.surgery y)
        (f := fun y : cap => (⟨y, hcompl y y.2⟩ : Q.link.toSphere.complement))
        (IsOpenEmbedding.of_comp _ Q.link.toSphere.complement.isOpen.isOpenEmbedding_subtypeVal
          hopen.isOpenEmbedding_subtypeVal)
    refine ⟨IsEmbedding.of_comp (h1.continuous.subtype_mk _) continuous_subtype_val
      h1.isEmbedding, ?_⟩
    rw [show range ι = Subtype.val ⁻¹' range fun y : cap => Q.surgery y from
      Set.ext fun z => ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩,
        fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩]
    exact h1.isOpen_range.preimage continuous_subtype_val
  -- the squash
  let c₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 2]
  have hc2 : c₀ 2 = 2 := by simp [c₀]
  let m : EuclideanSpace ℝ (Fin 4) := Knot.stereoInv c₀
  have hmh : 1 ≤ capHeight m := by
    show 1 ≤ capHeight (Knot.stereoInv c₀)
    rw [capHeight_stereoInv, le_add_iff_nonneg_right]
    exact div_nonneg (by rw [hc2]; norm_num) (by positivity)
  let fac : cap × I → ℝ := fun p =>
    (p.2 : ℝ) * max 0 (min 1 ((capHeight (p.1 : EuclideanSpace ℝ (Fin 4)) - (1 - δ / 2)) / (δ / 2)))
  have hfc : Continuous fac := by
    refine (continuous_subtype_val.comp continuous_snd).mul (continuous_const.max
      (continuous_const.min ((((hcont.comp continuous_subtype_val).comp continuous_fst).sub
        continuous_const).div_const _)))
  have hf01 : ∀ p, fac p ∈ Icc (0 : ℝ) 1 := fun p => by
    have h1 : max 0 (min 1 ((capHeight (p.1 : EuclideanSpace ℝ (Fin 4)) - (1 - δ / 2)) / (δ / 2))) ≤
        1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨mul_nonneg p.2.2.1 (le_max_left _ _), mul_le_one₀ p.2.2.2 (le_max_left _ _) h1⟩
  let sq : cap × I → EuclideanSpace ℝ (Fin 4) := fun p =>
    (1 - fac p) • (p.1 : EuclideanSpace ℝ (Fin 4)) + fac p • m
  have hsq : ∀ p, 1 - δ < capHeight (sq p) ∧ ‖sq p‖ ≤ 1 ∧ sq p ≠ 0 := fun p => by
    obtain ⟨h0, h1⟩ := hf01 p
    have hy : 1 - δ < capHeight (p.1 : EuclideanSpace ℝ (Fin 4)) := p.1.2
    have hlt : 1 - δ < capHeight (sq p) := by
      have e : capHeight (sq p) =
          (1 - fac p) * capHeight (p.1 : EuclideanSpace ℝ (Fin 4)) + fac p * capHeight m := by
        simp [sq, capHeight]
        ring
      rw [e]
      rcases h0.eq_or_lt with h | h
      · rw [← h]
        simpa using hy
      · nlinarith
    refine ⟨hlt, (norm_add_le _ _).trans ?_, fun e => ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith),
        show ‖(p.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 from mem_sphere_zero_iff_norm.1 p.1.1.2,
        show ‖m‖ = 1 from mem_sphere_zero_iff_norm.1 (Knot.stereoInv c₀).2]
      linarith
    · rw [e] at hlt
      simp [capHeight] at hlt
      linarith
  have hsph : ∀ p, ‖sq p‖⁻¹ • sq p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hsq p).2.2)]
  have hcap : ∀ p,
      (⟨_, hsph p⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ cap := fun p => by
    obtain ⟨h1, h2, h3⟩ := hsq p
    have hn : (1 : ℝ) ≤ ‖sq p‖⁻¹ := one_le_inv₀ (norm_pos_iff.2 h3) |>.2 h2
    show 1 - δ < capHeight (‖sq p‖⁻¹ • sq p)
    rw [show capHeight (‖sq p‖⁻¹ • sq p) = ‖sq p‖⁻¹ * capHeight (sq p) by
      simp [capHeight, mul_add]]
    nlinarith
  have hsqc : Continuous sq := by fun_prop
  let Φ : C(cap × I, cap) := ⟨fun p => ⟨⟨_, hsph p⟩, hcap p⟩,
    (((hsqc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hsq p).2.2).smul hsqc).subtype_mk
      _).subtype_mk _⟩
  have hfix : ∀ y u, fac (y, u) = 0 → Φ (y, u) = y := fun y u hl => by
    refine Subtype.ext (Subtype.ext ?_)
    show ‖sq (y, u)‖⁻¹ • sq (y, u) = (y : EuclideanSpace ℝ (Fin 4))
    simp [sq, hl]
  let K : Set cap := {y | 1 - δ / 2 ≤ capHeight (y : EuclideanSpace ℝ (Fin 4))}
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    refine ((isClosed_le continuous_const hcont).isCompact).of_isClosed_subset ?_
      (image_subset_iff.2 fun y hy => hy)
    rw [show Subtype.val '' K = {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      1 - δ / 2 ≤ capHeight y} from Set.ext fun y =>
        ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun hy => ⟨⟨y, by
          show 1 - δ < _
          linarith [show 1 - δ / 2 ≤ capHeight y from hy]⟩, hy, rfl⟩⟩]
    exact isClosed_le continuous_const hcont
  obtain ⟨H, hH, hH'⟩ := exists_extend_motion hι hK Φ fun y u hy => hfix y u (by
    have : (capHeight (y : EuclideanSpace ℝ (Fin 4)) - (1 - δ / 2)) / (δ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg 
        (by linarith [not_le.1 (show ¬1 - δ / 2 ≤ capHeight _ from hy)]) (by linarith)
    simp [fac, this])
  have hc₀ : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 → Knot.stereoInv p ∈ cap := fun p hp => by
    show 1 - δ < capHeight (Knot.stereoInv p)
    rw [capHeight_stereoInv]
    have : 0 ≤ 2 * (p 2 - 1) / (‖p‖ ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
    linarith
  set U : Set (EuclideanSpace ℝ (Fin 3)) := Knot.stereoInv ⁻¹' cap
  have hU : IsOpen U := hopen.preimage Knot.isOpenEmbedding_stereoInv.continuous
  obtain ⟨g, hg, hgx⟩ := DefectTQFT.SurgeryHQFT.exists_homotopic_apply_eq hU
    (hι.comp (Knot.isOpenEmbedding_stereoInv.restrictPreimage cap))
    ⟨c₀, hc₀ c₀ (by rw [hc2]; norm_num)⟩ P.map (PathConnectedSpace.somePath _ x)
  refine ⟨⟨fun z => g (H (z, 1)), by fun_prop⟩, hg.trans ⟨⟨⟨fun q => g (H (q.2, q.1)), by fun_prop⟩,
    fun z => ?_, fun z => rfl⟩⟩, fun p hp hmem => ?_⟩
  · show g (H (z, 0)) = g z
    congr 1
    by_cases hz : z ∈ range ι
    · obtain ⟨y, rfl⟩ := hz
      rw [hH, hfix y 0 (by simp [fac])]
    · exact hH' z 0 hz
  · show g (H (_, 1)) = x
    refine Eq.trans ?_ hgx
    rw [show (⟨Q.surgery (Knot.stereoInv p), hmem⟩ : ↥P.graph.supportᶜ) =
      ι ⟨_, hc₀ p hp⟩ from rfl, hH]
    congr 1
    refine congrArg ι (Subtype.ext (Subtype.ext ?_))
    show ‖sq (⟨_, hc₀ p hp⟩, 1)‖⁻¹ • sq (⟨_, hc₀ p hp⟩, 1) =
      (Knot.stereoInv c₀ : EuclideanSpace ℝ (Fin 4))
    have hl : fac (⟨_, hc₀ p hp⟩, 1) = 1 := by
      have h1 : 1 ≤ capHeight (Knot.stereoInv p) := by
        rw [capHeight_stereoInv, le_add_iff_nonneg_right]
        exact div_nonneg (by linarith) (by positivity)
      simp only [fac, Icc.coe_one, one_mul]
      rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]
    simp [sq, hl, m]

end FieldTheoryResults.SurgeryHQFT

end

/-
The faces of slabs in a manifold cut along a surface.
-/
import Canon.Bridge.Proofs.Manifold3.SideChart
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Lemmas.Manifold3.CutAlongSurface
import Mathlib.Analysis.Convex.Topology

/-!
# The faces are relatively open

A surface with side charts is locally connected, and so is the part of a cut manifold over it.
When slabs of discs are taken out of a locally connected part of a space that they meet in
standard edges, the components of what is left are relatively open.  This is the field
`face_mem_nhdsWithin` of a disc system.

## Main results

* `SkeinStructure.Guts.locallyConnectedSpace_preimage_surface`
* `SkeinStructure.Guts.face_mem_nhdsWithin_of_locallyConnectedSpace`
-/

open Set Topology Metric Filter Manifold3
open scoped Real

noncomputable section

namespace SkeinStructure.Guts

/-- A space with a local homeomorphism onto a locally connected one is locally connected. -/
theorem locallyConnectedSpace_of_isLocalHomeomorph {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyConnectedSpace Z] {f : Y → Z} (hf : IsLocalHomeomorph f) :
    LocallyConnectedSpace Y := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun y U hU => ?_
  obtain ⟨V, hV, hVe⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hf y
  have := hVe.locallyConnectedSpace
  have hy : y ∈ V := mem_of_mem_nhds hV
  obtain ⟨W, hW, hWc, hWU⟩ := locallyConnectedSpace_iff_connected_subsets.1 this ⟨y, hy⟩
    (Subtype.val ⁻¹' U) (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  refine ⟨Subtype.val '' W, ?_, hWc.image _ continuous_subtype_val.continuousOn,
    image_subset_iff.2 hWU⟩
  rw [← map_nhds_subtype_coe_eq_nhds hy hV]
  exact image_mem_map hW

/-- A set with side charts at all of its points is locally connected. -/
theorem locallyConnectedSpace_of_sideCharts {M : Type*} [TopologicalSpace M] {S : Set M}
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) : LocallyConnectedSpace ↥S := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x U hU => ?_
  obtain ⟨e, he, hx⟩ := hflat x x.2
  obtain ⟨U', hU', hUU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  obtain ⟨O, hO, hOsub⟩ := mem_nhds_subtype _ _ _ |>.1 (inter_mem (e.open_target.mem_nhds
    (e.map_source hx)) ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
      (show U' ∈ 𝓝 (e.symm (e x)) by rwa [e.left_inv hx])))
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  have hball : ∀ {q : EuclideanHalfSpace 3}, q.1 ∈ ball (e x).1 ε →
      q ∈ e.target ∧ e.symm q ∈ U' := fun h => hOsub (hεO h)
  have hconv : Convex ℝ (ball (e x).1 ε ∩ {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} ∩
      {v | v 2 = 0}) := by
    refine ((convex_ball _ _).inter fun a ha b hb s t hs ht _ => ?_).inter
      fun a ha b hb s t _ _ _ => ?_
    · show 0 ≤ (s • a + t • b) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
    · show (s • a + t • b) 2 = 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show a 2 = 0 from ha,
        show b 2 = 0 from hb, mul_zero, add_zero]
  set B : Set (EuclideanHalfSpace 3) := {q | q.1 ∈ ball (e x).1 ε ∧ q.1 2 = 0}
  have hB : IsPreconnected B := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert hconv.isPreconnected using 1
    ext v
    constructor
    · rintro ⟨q, ⟨hq, hq2⟩, rfl⟩
      exact ⟨⟨hq, q.2⟩, hq2⟩
    · rintro ⟨⟨hv, hv0⟩, hv2⟩
      exact ⟨⟨v, hv0⟩, ⟨hv, hv2⟩, rfl⟩
  have hBS : ∀ q ∈ B, e.symm q ∈ S := fun q hq =>
    (he _ (e.map_target (hball hq.1).1)).2 (by rw [e.right_inv (hball hq.1).1]; exact hq.2)
  have hWc : IsPreconnected (e.symm '' B) :=
    hB.image _ (e.continuousOn_symm.mono fun q hq => (hball hq.1).1)
  refine ⟨Subtype.val ⁻¹' (e.symm '' B), ?_, ?_, ?_⟩
  · have hO : e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball (e x).1 ε) ∈ 𝓝 (x : M) :=
      (e.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)).mem_nhds
        ⟨hx, mem_ball_self hε⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hO] with y hy
    exact ⟨e y, ⟨hy.2, (he y hy.1).1 y.2⟩, e.left_inv hy.1⟩
  · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨_, hBS q hq⟩, rfl⟩
  · rintro y ⟨q, hq, hqy⟩
    exact hUU (show (y : M) ∈ U' from hqy ▸ (hball hq.1).2)

/-- The part of a manifold cut along a surface over the surface is locally connected. -/
theorem locallyConnectedSpace_preimage_surface {M X : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace X] {S : Set M} {cut : X → M} (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hcut : IsCutAlongSurface S cut) :
    LocallyConnectedSpace ↥(cut ⁻¹' S) :=
  have := locallyConnectedSpace_of_sideCharts hflat
  locallyConnectedSpace_of_isLocalHomeomorph
    (IsCutAlongSurface.isCoveringMap_preimage hS hcut).isLocalHomeomorph

/-- Near each of its points the standard edges are preconnected. -/
theorem exists_isPreconnected_edges_mem_nhdsWithin (k : ℕ) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1 ∧ 0 ≤ ((z : ℂ) ^ k).im) :
    ∃ C ⊆ {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ ((w : ℂ) ^ k).im},
      z ∈ C ∧ IsPreconnected C ∧
        C ∈ 𝓝[{w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ ((w : ℂ) ^ k).im}] z := by
  set E := {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ ((w : ℂ) ^ k).im}
  have him : ∀ θ : ℝ,
      ((DiscSystem.rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) ^ k =
        (Circle.exp (k * θ) : ℂ) := fun θ => by
    simp only [DiscSystem.rimPoint]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul]
  obtain ⟨θ₀, hθ₀⟩ :=
    Circle.exp_surjective ⟨(z : ℂ), by simpa [Submonoid.unitSphere] using hz.1⟩
  have hzθ : z = DiscSystem.rimPoint θ₀ := Subtype.ext (congrArg Subtype.val hθ₀).symm
  -- an interval of angles about that of `z` in which the edges are an interval
  obtain ⟨J, hJo, hJ0, hJ⟩ : ∃ J : Set ℝ, IsOpen J ∧ θ₀ ∈ J ∧
      IsPreconnected {θ | θ ∈ J ∧ DiscSystem.rimPoint θ ∈ E} := by
    rcases k.eq_zero_or_pos with rfl | hk
    · refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
      convert isPreconnected_univ (α := ℝ)
      refine eq_univ_of_forall fun θ => ⟨mem_univ _, Circle.norm_coe _, ?_⟩
      simp
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h0 : 0 ≤ Real.sin (k * θ₀) := by
      have := hz.2
      rw [hzθ, him, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this
      exact this
    set n : ℤ := toIcoDiv Real.two_pi_pos (-(π / 2)) (k * θ₀)
    set a : ℝ := k * θ₀ - n * (2 * π)
    have ha : a ∈ Icc (0 : ℝ) π := by
      have h := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos (-(π / 2)) (k * θ₀)
      rw [zsmul_eq_mul] at h
      have hs : 0 ≤ Real.sin a := by rwa [Real.sin_sub_int_mul_two_pi]
      have hπ := Real.pi_pos
      constructor
      · by_contra! hlt
        linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [h.1] : -π < a)]
      · by_contra! hlt
        have h1 : 0 < Real.sin (a - π) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h.2])
        rw [Real.sin_sub_pi] at h1
        linarith
    refine ⟨{θ | |k * θ - n * (2 * π) - a| < π / 2}, isOpen_lt (by fun_prop) continuous_const,
      by simp [a, Real.pi_pos], Set.OrdConnected.isPreconnected ⟨?_⟩⟩
    have key : ∀ θ, |k * θ - n * (2 * π) - a| < π / 2 →
        (DiscSystem.rimPoint θ ∈ E ↔ k * θ - n * (2 * π) ∈ Icc (0 : ℝ) π) := fun θ hθ => by
      have hm : DiscSystem.rimPoint θ ∈ E ↔ 0 ≤ Real.sin (k * θ - n * (2 * π)) := by
        rw [Real.sin_sub_int_mul_two_pi]
        refine Iff.trans ?_ (and_iff_right (Circle.norm_coe (Circle.exp θ)))
        refine and_congr_right fun _ => ?_
        rw [him, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rw [hm]
      obtain ⟨hl, hr⟩ := abs_lt.1 hθ
      refine ⟨fun hs => ⟨?_, ?_⟩, fun h => Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2⟩
      · by_contra! hlt
        linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt
          (by linarith [ha.1, Real.pi_pos] : -π < k * θ - n * (2 * π))]
      · by_contra! hlt
        have h1 : 0 < Real.sin (k * θ - n * (2 * π) - π) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.2, Real.pi_pos])
        rw [Real.sin_sub_pi] at h1
        linarith
    rintro θ ⟨hθ, hθE⟩ θ' ⟨hθ', hθE'⟩ φ ⟨h1, h2⟩
    have hφ1 : k * θ ≤ k * φ := by gcongr
    have hφ2 : k * φ ≤ k * θ' := by gcongr
    have hφ : |k * φ - n * (2 * π) - a| < π / 2 := by
      rw [mem_ofPred_eq, abs_lt] at hθ hθ'
      exact abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ'.2]⟩
    refine ⟨hφ, (key φ hφ).2 ?_⟩
    have e1 := (key θ hθ).1 hθE
    have e2 := (key θ' hθ').1 hθE'
    exact ⟨by linarith [e1.1], by linarith [e2.2]⟩
  refine ⟨DiscSystem.rimPoint '' {θ | θ ∈ J ∧ DiscSystem.rimPoint θ ∈ E}, ?_, ?_,
    hJ.image _ DiscSystem.continuous_rimPoint.continuousOn, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hθ.2
  · exact ⟨θ₀, ⟨hJ0, hzθ ▸ hz⟩, hzθ.symm⟩
  let ι : Circle → closedBall (0 : ℂ) 1 :=
    fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι : IsEmbedding ι :=
    .of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  have hJ' : ι '' (Circle.exp '' J) ∈ 𝓝[range ι] z := by
    rw [show z = ι (Circle.exp θ₀) from hzθ, ← hι.map_nhds_eq]
    exact image_mem_map ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ hJo).mem_nhds
      ⟨θ₀, hJ0, rfl⟩)
  have hE : E ⊆ range ι := fun w hw =>
    ⟨⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hw.1⟩, rfl⟩
  filter_upwards [nhdsWithin_mono z hE hJ', self_mem_nhdsWithin] with w ⟨u, ⟨θ, hθ, hu⟩, hw⟩ hwE
  subst hu hw
  exact ⟨θ, ⟨hθ, hwE⟩, rfl⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ}
  {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → X} {k : Fin m → ℕ}

/-- **The faces are relatively open**: the field `face_mem_nhdsWithin` of a disc system, for
slabs that meet a locally connected set `P` in standard edges. -/
theorem face_mem_nhdsWithin_of_locallyConnectedSpace [LocallyConnectedSpace ↥P]
    (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hsP : ∀ i (p : closedBall (0 : ℂ) 1 × ℝ),
      s i p ∈ P ↔ ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ k i).im)
    (x : X) (hx : x ∈ P) (hx' : ∀ i, x ∉ s i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) :
    connectedComponentIn (P ∩ {y | ∀ i, y ∉ s i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}}) x ∈
      𝓝[P ∩ {y | ∀ i, y ∉ s i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}}] x := by
  set Y := {y | ∀ i, y ∉ s i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}}
  set K := ⋃ i, s i '' (univ ×ˢ Icc (-1 : ℝ) 1)
  by_cases hxK : x ∈ K
  · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hxK
    have ht1 : t = 1 ∨ t = -1 := by
      rcases ht.1.lt_or_eq with h | h
      · rcases ht.2.lt_or_eq with h' | h'
        · exact absurd ⟨(z, t), ⟨h, h'⟩, rfl⟩ (hx' i)
        · exact Or.inl h'
      · exact Or.inr h.symm
    obtain ⟨C, hCE, hzC, hC, hCn⟩ :=
      exists_isPreconnected_edges_mem_nhdsWithin (k i) ((hsP i (z, t)).1 hx)
    obtain ⟨N, hN, hzN, hNC⟩ := mem_nhdsWithin.1 hCn
    have hhalf : IsPreconnected {t' : ℝ | 1 ≤ t * t'} :=
      (show Set.OrdConnected {t' : ℝ | 1 ≤ t * t'} from ⟨fun a ha b hb c hc => by
        simp only [mem_ofPred_eq] at ha hb ⊢
        rcases ht1 with rfl | rfl <;> linarith [hc.1, hc.2]⟩).isPreconnected
    have hsub : s i '' (C ×ˢ {t' : ℝ | 1 ≤ t * t'}) ⊆ P ∩ Y := by
      rintro _ ⟨⟨w, t'⟩, ⟨hw, ht'⟩, rfl⟩
      refine ⟨(hsP i _).2 (hCE hw), fun j ⟨q, hq, hqe⟩ => ?_⟩
      obtain rfl : j = i := by
        by_contra hji
        exact disjoint_left.1 (hd hji) ⟨q, hqe⟩ ⟨_, rfl⟩
      rw [(hs j).injective hqe] at hq
      simp only [mem_ofPred_eq] at ht'
      rcases ht1 with rfl | rfl <;> linarith [hq.1, hq.2]
    have hO : s i '' (N ×ˢ {t' : ℝ | 0 < t * t'}) ∈ 𝓝 (s i (z, t)) :=
      ((hs i).isOpenMap _ (hN.prod (isOpen_lt continuous_const (by fun_prop)))).mem_nhds
        ⟨_, ⟨hzN, by rcases ht1 with rfl | rfl <;> simp⟩, rfl⟩
    refine mem_of_superset ?_ (((hC.prod hhalf).image _
      (hs i).continuous.continuousOn).subset_connectedComponentIn
      ⟨(z, t), ⟨hzC, by rcases ht1 with rfl | rfl <;> simp⟩, rfl⟩ hsub)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with y hy hyPY
    obtain ⟨⟨w, t'⟩, ⟨hw, ht'⟩, rfl⟩ := hy
    refine ⟨(w, t'), ⟨hNC ⟨hw, (hsP i _).1 hyPY.1⟩, ?_⟩, rfl⟩
    by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt ht'
    refine hyPY.2 i ⟨(w, t'), ?_, rfl⟩
    rcases ht1 with rfl | rfl <;> constructor <;> linarith
  · have hK : IsClosed K := (isCompact_iUnion fun i =>
      (isCompact_univ.prod isCompact_Icc).image (hs i).continuous).isClosed
    set W : Set P := Subtype.val ⁻¹' Kᶜ
    have hW : IsOpen W := hK.isOpen_compl.preimage continuous_subtype_val
    have hsub : Subtype.val '' connectedComponentIn W ⟨x, hx⟩ ⊆ P ∩ Y := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v.2, fun i ⟨q, hq, hqe⟩ => connectedComponentIn_subset _ _ hv
        (mem_iUnion.2 ⟨i, q, ⟨mem_univ _, Ioo_subset_Icc_self hq⟩, hqe⟩)⟩
    refine mem_of_superset (nhdsWithin_mono x inter_subset_left ?_)
      ((isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨⟨x, hx⟩, mem_connectedComponentIn (show (⟨x, hx⟩ : P) ∈ W from hxK), rfl⟩ hsub)
    rw [nhdsWithin_eq_map_subtype_coe hx]
    exact image_mem_map (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxK))

end SkeinStructure.Guts

end

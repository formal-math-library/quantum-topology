import Canon.Other.Proofs.Lemmas.Manifold.Disc.Surface
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Interior
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Topology.Retract
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Simply connected surfaces with collared ends

A simply connected surface with plane charts which is, outside a compact set, the union of
finitely many disjoint open collars `S¹ × ℝ` is a plane, and there is one collar: the compact set
is a simply connected surface with one boundary circle for each collar, so a disc.

## Main results

* `Manifold3.exists_collarMove`: maps which move the points of collars along the collars.
* `Manifold3.subsingleton_and_nonempty_homeomorph_of_collars`: the surface is a plane.
-/

noncomputable section

open Set Topology Function

namespace Manifold3

variable {B : Type*} [TopologicalSpace B] {ι : Type*}

/-- A map of the real line which is the identity above a level, applied to the collars and
extended by the identity. -/
theorem exists_collarMove {c : ι → Circle × ℝ → B} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise (Disjoint on fun i => range (c i))) {φ : ℝ → ℝ} (hφ : Continuous φ) {a : ℝ}
    (ha : ∀ t, a ≤ t → φ t = t) (hcl : IsClosed (⋃ i, c i '' (univ ×ˢ Iic a))) :
    ∃ F : B → B, Continuous F ∧ (∀ i w t, F (c i (w, t)) = c i (w, φ t)) ∧
      ∀ y ∉ ⋃ i, c i '' (univ ×ˢ Iio a), F y = y := by
  classical
  let F : B → B := fun y =>
    if h : ∃ p : ι × Circle × ℝ, p.2.2 < a ∧ c p.1 p.2 = y then
      c h.choose.1 (h.choose.2.1, φ h.choose.2.2) else y
  have huniq : ∀ {i j p q}, c i p = c j q → i = j ∧ p = q := by
    intro i j p q h
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨p, rfl⟩ ⟨q, h.symm⟩
    exact ⟨rfl, (hc i).injective h⟩
  have hFc : ∀ i w t, F (c i (w, t)) = c i (w, φ t) := by
    intro i w t
    by_cases h : ∃ p : ι × Circle × ℝ, p.2.2 < a ∧ c p.1 p.2 = c i (w, t)
    · simp only [F, dif_pos h]
      obtain ⟨hi, hp⟩ := huniq h.choose_spec.2
      rw [hi, hp]
    · simp only [F, dif_neg h]
      rw [ha t (not_lt.1 fun ht => h ⟨(i, w, t), ht, rfl⟩)]
  have hFid : ∀ y ∉ ⋃ i, c i '' (univ ×ˢ Iio a), F y = y := by
    intro y hy
    refine dif_neg ?_
    rintro ⟨⟨i, w, t⟩, ht, he⟩
    exact hy (mem_iUnion.2 ⟨i, (w, t), ⟨mem_univ w, ht⟩, he⟩)
  refine ⟨F, continuous_iff_continuousAt.2 fun y => ?_, hFc, hFid⟩
  by_cases hy : ∃ i, y ∈ range (c i)
  · obtain ⟨i, ⟨w, t⟩, rfl⟩ := hy
    rw [← (hc i).continuousAt_iff, show F ∘ c i = fun p => c i (p.1, φ p.2) from
      funext fun p => hFc i p.1 p.2]
    exact ((hc i).continuous.comp
      (continuous_fst.prodMk (hφ.comp continuous_snd))).continuousAt
  · have hy' : y ∈ (⋃ i, c i '' (univ ×ˢ Iic a))ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => hy ⟨i, image_subset_range _ _ h⟩
    refine ContinuousAt.congr (f := id) continuousAt_id ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hy'] with z hz
    refine (hFid z fun h => hz ?_).symm
    exact iUnion_mono (fun i => image_mono (prod_mono_right Iio_subset_Iic_self)) h

variable [T2Space B] [SecondCountableTopology B] [SimplyConnectedSpace B]

/-- **A simply connected surface with collared ends is a plane**, with one end. -/
theorem subsingleton_and_nonempty_homeomorph_of_collars (hB : Canon.HasPlaneCharts B)
    [Nonempty ι] {c : ι → Circle × ℝ → B} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise (Disjoint on fun i => range (c i)))
    (hcl : ∀ a, IsClosed (⋃ i, c i '' (univ ×ˢ Iic a)))
    (hK : IsCompact (⋃ i, c i '' (univ ×ˢ Iio 0))ᶜ) :
    Subsingleton ι ∧ Nonempty (B ≃ₜ ℂ) := by
  classical
  have huniq : ∀ {i j p q}, c i p = c j q → i = j ∧ p = q := by
    intro i j p q h
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨p, rfl⟩ ⟨q, h.symm⟩
    exact ⟨rfl, (hc i).injective h⟩
  set K : Set B := (⋃ i, c i '' (univ ×ˢ Iio 0))ᶜ with hKdef
  set V : Set B := (⋃ i, c i '' (univ ×ˢ Iic 0))ᶜ with hVdef
  have hVopen : IsOpen V := (hcl 0).isOpen_compl
  have hVK : V ⊆ K :=
    compl_subset_compl.2 (iUnion_mono fun i => image_mono (prod_mono_right Iio_subset_Iic_self))
  have hcK : ∀ i w t, c i (w, t) ∈ K ↔ 0 ≤ t := by
    intro i w t
    simp only [hKdef, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    refine ⟨fun h => not_lt.1 fun ht => h i (w, t) ⟨mem_univ w, ht⟩ rfl, ?_⟩
    rintro ht j p ⟨-, hp⟩ he
    obtain ⟨-, rfl⟩ := huniq he
    exact not_lt.2 ht hp
  have hcV : ∀ i w t, c i (w, t) ∈ V ↔ 0 < t := by
    intro i w t
    simp only [hVdef, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    refine ⟨fun h => not_le.1 fun ht => h i (w, t) ⟨mem_univ w, ht⟩ rfl, ?_⟩
    rintro ht j p ⟨-, hp⟩ he
    obtain ⟨-, rfl⟩ := huniq he
    exact not_le.2 ht hp
  have hKV : ∀ y ∈ K, y ∈ V ∨ ∃ i w, c i (w, 0) = y := by
    intro y hy
    refine or_iff_not_imp_left.2 fun hyV => ?_
    simp only [hVdef, mem_compl_iff, not_not, mem_iUnion, mem_image] at hyV
    obtain ⟨i, ⟨w, t⟩, ⟨-, ht⟩, rfl⟩ := hyV
    obtain rfl : t = 0 := le_antisymm ht ((hcK i w t).1 hy)
    exact ⟨i, w, rfl⟩
  -- the compact part is simply connected
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨r, hr, hrc, hrid⟩ := exists_collarMove hc hd (φ := fun t => max t 0)
    (continuous_id.max continuous_const) (fun t ht => max_eq_left ht) (hcl 0)
  have hrK : ∀ y, r y ∈ K := by
    intro y
    by_cases hy : y ∈ K
    · rwa [hrid y hy]
    · simp only [hKdef, mem_compl_iff, not_not, mem_iUnion, mem_image] at hy
      obtain ⟨i, ⟨w, t⟩, -, rfl⟩ := hy
      rw [hrc, hcK]
      exact le_max_right _ _
  have : SimplyConnectedSpace K :=
    Canon.simplyConnectedSpace_of_retraction ⟨Subtype.val, continuous_subtype_val⟩
      ⟨fun y => ⟨r y, hrK y⟩, hr.subtype_mk _⟩ fun a => Subtype.ext (hrid a a.2)
  -- charts
  have hBint : ∀ y : B, y ∈ Canon.manifoldInterior 2 B := fun y => by
    obtain ⟨e, he⟩ := hB y
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      by simp [he]⟩
  have hint : ∀ y : K, (y : B) ∈ V → y ∈ Canon.manifoldInterior 2 K := by
    intro y hy
    let e : OpenPartialHomeomorph K B :=
      { toFun := Subtype.val
        invFun := fun z => if h : z ∈ K then ⟨z, h⟩ else y
        source := Subtype.val ⁻¹' V
        target := V
        map_source' := fun _ h => h
        map_target' := fun z hz => by simp [hVK hz, hz]
        left_inv' := fun z _ => by simp
        right_inv' := fun z hz => by simp [hVK hz]
        open_source := hVopen.preimage continuous_subtype_val
        open_target := hVopen
        continuousOn_toFun := continuous_subtype_val.continuousOn
        continuousOn_invFun := by
          refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun z hz => ?_)
          simp [hVK hz] }
    exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff e hy).2 (hBint _)
  have hbdry : ∀ (y : K) i w, c i (w, 0) = y →
      ∃ e : OpenPartialHomeomorph K (EuclideanHalfSpace 2), y ∈ e.source ∧ (e y).val 0 = 0 := by
    intro y i w hy
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨ex, hex, hexe⟩ := isLocalHomeomorph_circleExp θ
    let ψ := (ex.prod (OpenPartialHomeomorph.refl ℝ)).trans ((hc i).toOpenPartialHomeomorph)
    have hψmem : (θ, (0 : ℝ)) ∈ ψ.source := by simp [ψ, hex]
    have hψ : ∀ q, ψ q = c i (Circle.exp q.1, q.2) := fun q => by simp [ψ, ← hexe]
    let toHalf : ℝ × ℝ → EuclideanHalfSpace 2 := fun q =>
      ⟨!₂[max q.2 0, q.1], by simp⟩
    let ofHalf : EuclideanHalfSpace 2 → ℝ × ℝ := fun v => (v.1 1, v.1 0)
    have hof : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ofHalf (toHalf q) = q := fun q hq => by
      simp [toHalf, ofHalf, hq]
    have hto : ∀ v, toHalf (ofHalf v) = v := fun v => Subtype.ext (by
      ext j; fin_cases j <;> simp [toHalf, ofHalf, v.2])
    have hS : ∀ v, c i (Circle.exp (ofHalf v).1, (ofHalf v).2) ∈ K := fun v =>
      (hcK i _ _).2 v.2
    have hnn : ∀ z : K, (z : B) ∈ ψ.target → 0 ≤ (ψ.symm z).2 := fun z hz => by
      have := ψ.right_inv hz
      rw [hψ] at this
      exact (hcK i _ _).1 (by rw [this]; exact z.2)
    let e : OpenPartialHomeomorph K (EuclideanHalfSpace 2) :=
      { toFun := fun z => toHalf (ψ.symm z)
        invFun := fun v => ⟨_, hS v⟩
        source := Subtype.val ⁻¹' ψ.target
        target := ofHalf ⁻¹' ψ.source
        map_source' := fun z hz => by
          show ofHalf (toHalf (ψ.symm z)) ∈ ψ.source
          rw [hof _ (hnn z hz)]
          exact ψ.map_target hz
        map_target' := fun v hv => by
          show c i (Circle.exp (ofHalf v).1, (ofHalf v).2) ∈ ψ.target
          exact hψ _ ▸ ψ.map_source hv
        left_inv' := fun z hz => Subtype.ext (by
          show c i (Circle.exp (ofHalf (toHalf (ψ.symm z))).1,
            (ofHalf (toHalf (ψ.symm z))).2) = z
          rw [hof _ (hnn z hz), ← hψ, ψ.right_inv hz])
        right_inv' := fun v hv => by
          show toHalf (ψ.symm (c i (Circle.exp (ofHalf v).1, (ofHalf v).2))) = v
          rw [← hψ, ψ.left_inv hv, hto]
        open_source := ψ.open_target.preimage continuous_subtype_val
        open_target := ψ.open_source.preimage (by fun_prop)
        continuousOn_toFun := by
          have hcont : Continuous toHalf := by unfold toHalf; fun_prop
          exact hcont.comp_continuousOn
            (ψ.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ hz => hz)
        continuousOn_invFun :=
          (((hc i).continuous.comp (by fun_prop)).subtype_mk _).continuousOn }
    have hyψ : ψ (θ, 0) = y := (hψ (θ, 0)).trans hy
    refine ⟨e, ?_, ?_⟩
    · show (y : B) ∈ ψ.target
      rw [← hyψ]
      exact ψ.map_source hψmem
    · show (toHalf (ψ.symm y)).val 0 = 0
      rw [← hyψ, ψ.left_inv hψmem]
      simp [toHalf]
  have hman : Canon.IsTopologicalManifoldWithBoundary 2 K := by
    refine ⟨inferInstance, inferInstance, fun y => ?_⟩
    rcases hKV y y.2 with hy | ⟨i, w, hy⟩
    · exact Canon.exists_halfSpace_chart_of_mem_manifoldInterior (hint y hy)
    · exact (hbdry y i w hy).imp fun _ h => h.1
  have hbd : ∀ y : K, y ∈ Canon.manifoldBoundary 2 K ↔ ∃ i w, c i (w, 0) = y := fun y =>
    ⟨fun h => (hKV y y.2).resolve_left fun hy => h (hint y hy),
      fun ⟨i, w, hy⟩ => hman.mem_manifoldBoundary_iff.2 (hbdry y i w hy)⟩
  -- the compact part is a disc
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (Canon.manifoldBoundary 2 K).Nonempty :=
    ⟨⟨c i₀ (1, 0), (hcK i₀ 1 0).2 le_rfl⟩, (hbd _).2 ⟨i₀, 1, rfl⟩⟩
  obtain ⟨e₀⟩ := Canon.nonempty_homeomorph_closedBall_of_simplyConnected hman hne
  let e₁ : K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    e₀.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp)
  have hconn : IsConnected (Canon.manifoldBoundary 2 K) := by
    have h := Canon.DiscSurface.isConnected_manifoldBoundary_closedDisc.image e₁.symm
      e₁.symm.continuous.continuousOn
    rwa [Canon.image_manifoldBoundary] at h
  refine ⟨⟨fun i j => by_contra fun hij => ?_⟩, ?_⟩
  · have himg := (hconn.image _ continuous_subtype_val.continuousOn).isPreconnected
    have hsub : Subtype.val '' Canon.manifoldBoundary 2 K ⊆
        range (c i) ∪ ⋃ k ∈ ({i}ᶜ : Set ι), range (c k) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, w, hk⟩ := (hbd y).1 hy
      rcases eq_or_ne k i with rfl | hne
      · exact Or.inl ⟨_, hk⟩
      · exact Or.inr (mem_biUnion hne ⟨_, hk⟩)
    have hdisj : Disjoint (range (c i)) (⋃ k ∈ ({i}ᶜ : Set ι), range (c k)) :=
      disjoint_iUnion₂_right.2 fun k hk => hd (Ne.symm hk)
    have h0 : ∀ k, c k (1, 0) ∈ Subtype.val '' Canon.manifoldBoundary 2 K := fun k =>
      ⟨⟨c k (1, 0), (hcK k 1 0).2 le_rfl⟩, (hbd _).2 ⟨k, 1, rfl⟩, rfl⟩
    have hall := himg.subset_left_of_subset_union (hc i).isOpen_range
      (isOpen_biUnion fun k _ => (hc k).isOpen_range) hdisj hsub ⟨_, h0 i, mem_range_self _⟩
    exact disjoint_left.1 (hd hij) (hall (h0 j)) (mem_range_self _)
  -- the surface is the interior of the disc
  let sq : ℝ → ℝ := fun t => if 1 ≤ t then t else Real.exp (t - 1)
  have hsq : Continuous sq := continuous_if_le continuous_const continuous_id
    continuousOn_id (Continuous.continuousOn (by fun_prop)) fun t ht => by simp [← ht]
  have hsq0 : ∀ t, 0 < sq t := fun t => by
    simp only [sq]; split_ifs with h
    exacts [one_pos.trans_le h, Real.exp_pos _]
  have hsqinj : Injective sq := by
    intro s t h
    simp only [sq] at h
    split_ifs at h with hs ht ht
    · exact h
    · linarith [Real.exp_lt_one_iff.2 (show t - 1 < 0 by linarith [not_le.1 ht])]
    · linarith [Real.exp_lt_one_iff.2 (show s - 1 < 0 by linarith [not_le.1 hs])]
    · linarith [Real.exp_injective h]
  obtain ⟨F, hF, hFc, hFid⟩ := exists_collarMove hc hd hsq (a := 1) (fun t ht => if_pos ht) (hcl 1)
  have hcases : ∀ y, (∃ i w t, c i (w, t) = y) ∨ (y ∈ V ∧ F y = y) := by
    intro y
    by_cases h : ∃ i w t, c i (w, t) = y
    · exact Or.inl h
    · refine Or.inr ⟨?_, hFid y ?_⟩ <;>
        simp only [hVdef, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and] <;>
        exact fun i p _ hp => h ⟨i, p.1, p.2, hp⟩
  have hFinj : Injective F := by
    intro y z hyz
    rcases hcases y with ⟨i, w, t, rfl⟩ | ⟨hyV, hy⟩ <;>
      rcases hcases z with ⟨j, w', t', rfl⟩ | ⟨hzV, hz⟩
    · rw [hFc, hFc] at hyz
      obtain ⟨rfl, h⟩ := huniq hyz
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      rw [hsqinj h]
    · rw [hFc, hz] at hyz
      subst hyz
      rw [hFc] at hz
      rw [hsqinj (Prod.ext_iff.1 ((hc i).injective hz)).2]
    · rw [hy, hFc] at hyz
      subst hyz
      rw [hFc] at hy
      rw [hsqinj (Prod.ext_iff.1 ((hc j).injective hy)).2]
    · rwa [hy, hz] at hyz
  have hFrange : range F = V := by
    refine Subset.antisymm (range_subset_iff.2 fun y => ?_) fun y hy => ?_
    · rcases hcases y with ⟨i, w, t, rfl⟩ | ⟨hyV, h⟩
      · rw [hFc, hcV]
        exact hsq0 t
      · rwa [h]
    · rcases hcases y with ⟨i, w, t, rfl⟩ | ⟨-, h⟩
      · have ht : 0 < t := (hcV i w t).1 hy
        by_cases h1 : 1 ≤ t
        · exact ⟨c i (w, t), by rw [hFc, show sq t = t from if_pos h1]⟩
        · refine ⟨c i (w, 1 + Real.log t), ?_⟩
          have h2 : ¬ 1 ≤ 1 + Real.log t := by
            linarith [Real.log_neg ht (not_le.1 h1)]
          rw [hFc, show sq (1 + Real.log t) = t by simp [sq, h2, Real.exp_log ht]]
      · exact ⟨y, h⟩
  have hFopen : IsOpenEmbedding F := .of_continuous_injective_isOpenMap hF hFinj fun O hO =>
    Canon.isOpen_image_of_planeCharts hB hB hO hF.continuousOn hFinj.injOn
  have hVint : (Subtype.val ⁻¹' V : Set K) = Canon.manifoldInterior 2 K := by
    refine Subset.antisymm (fun y hy => hint y hy) fun y hy => ?_
    refine (hKV y y.2).resolve_right fun h => ?_
    exact (hbd y).2 h hy
  have hball : Canon.manifoldInterior 2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Subtype.val ⁻¹' Metric.ball 0 1 := by
    ext z
    rw [← not_iff_not]
    refine (Canon.mem_manifoldBoundary_closedBall_iff (x := z)).trans ?_
    simp only [mem_preimage, mem_ball_zero_iff, not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm (mem_closedBall_zero_iff.1 z.2) h⟩
  let val₁ : (Subtype.val ⁻¹' V : Set K) ≃ₜ V :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hVK y.2⟩, y.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let val₂ : (Subtype.val ⁻¹' Metric.ball 0 1 :
      Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, Metric.ball_subset_closedBall y.2⟩, y.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact ⟨(((((hFopen.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hFrange)).trans
    val₁.symm).trans (Homeomorph.setCongr hVint)).trans
      (Canon.manifoldInteriorHomeomorph 2 e₁)).trans (Homeomorph.setCongr hball)).trans
    ((val₂.trans Homeomorph.unitBall.symm).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph)⟩

end Manifold3

end

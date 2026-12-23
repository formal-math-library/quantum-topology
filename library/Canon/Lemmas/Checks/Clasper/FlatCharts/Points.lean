/-
Plane charts in which the disk-leaves are crossed near their centres.
-/
import Canon.Lemmas.Checks.Clasper.FlatCharts.Defs
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Manifold.MovePoints

/-!
# Plane charts in which the disk-leaves are crossed near their centres

A closed set that crosses the disk-leaves of a decomposed surface transversally meets them in
finitely many points.  A diffeomorphism of the plane with support in the interior of the standard
disc moves given points of this interior towards the centre, so there are plane charts in which the
crossings have norm less than `1 / 2`.

## Main results

* `Clasper.CrossesAt.eventually_eq_of_mem`: crossings are isolated.
* `Clasper.IsPlaneAtlas.exists_norm_lt`: plane charts with the crossings near the centres.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ : Set M}
  {p : ℂ → M} {ζ : ℂ}

/-- Near a crossing an immersed piece of surface has no further point in common with the set that
crosses it. -/
theorem CrossesAt.eventually_eq_of_mem (h : CrossesAt I γ p ζ)
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) I p ζ) (hinj : Injective (mfderiv 𝓘(ℝ, ℂ) I p ζ)) :
    ∀ᶠ z in 𝓝 ζ, p z ∈ γ → z = ζ := by
  obtain ⟨c, hc, hc0, hcγ, hv⟩ := h
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 := hc.self_of_nhds.mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (fun t => extChartAt I (p ζ) (c t))
      (mfderiv 𝓘(ℝ, ℝ) I c 0 : ℝ →L[ℝ] E) 0 := by
    have h := hcd.hasMFDerivAt.2
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq, hc0] at h
    exact h.hasFDerivAt univ_mem
  have h2 : HasFDerivAt (fun z => extChartAt I (p ζ) (p z))
      (mfderiv 𝓘(ℝ, ℂ) I p ζ : ℂ →L[ℝ] E) ζ := by
    have h := hp.hasMFDerivAt.2
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h
    exact h.hasFDerivAt univ_mem
  set A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I c 0
  set B : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I p ζ
  have h3 : HasFDerivAt (fun w : ℝ × ℂ => extChartAt I (p ζ) (c w.1) - extChartAt I (p ζ) (p w.2))
      (A.comp (ContinuousLinearMap.fst ℝ ℝ ℂ) - B.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
      ((0 : ℝ), ζ) :=
    (HasFDerivAt.comp (g := fun t => extChartAt I (p ζ) (c t)) ((0 : ℝ), ζ) h1 hasFDerivAt_fst).sub
      (HasFDerivAt.comp (g := fun z => extChartAt I (p ζ) (p z)) ((0 : ℝ), ζ) h2 hasFDerivAt_snd)
  have hker : LinearMap.ker ((A.comp (ContinuousLinearMap.fst ℝ ℝ ℂ) -
      B.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) : ℝ × ℂ →L[ℝ] E) : ℝ × ℂ →ₗ[ℝ] E) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    have hw' : A w.1 = B w.2 := sub_eq_zero.1 hw
    have e : A w.1 = w.1 • A 1 := by rw [← A.map_smul, smul_eq_mul, mul_one]
    have hw1 : w.1 = 0 := by
      by_contra h0
      refine hv ⟨w.1⁻¹ • w.2, ?_⟩
      change B (w.1⁻¹ • w.2) = A 1
      rw [B.map_smul, ← hw', e, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have hw2 : w.2 = 0 := hinj (by
      change B w.2 = B 0
      rw [← hw', hw1, A.map_zero, B.map_zero])
    exact Prod.ext hw1 hw2
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have h4 := h3.eventually_ne (c := 0) ⟨K, hK⟩
  rw [eventually_nhdsWithin_iff, nhds_prod_eq] at h4
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h4
  have h5 : {x | ∃ t, P t ∧ c t = x} ∈ 𝓝[γ] (p ζ) := by
    rw [← hcγ]
    exact hP.mono fun t ht => ⟨t, ht, rfl⟩
  filter_upwards [hp.continuousAt.eventually (mem_nhdsWithin_iff_eventually.1 h5), hQ]
    with z hz hQz hzγ
  obtain ⟨t, ht, e⟩ := hz hzγ
  by_contra hne
  exact hPQ ht hQz (fun h => hne (congrArg Prod.snd h)) (by simp [e])

/-- A piece of surface with a change of parameter is crossed by the same sets. -/
theorem CrossesAt.comp {g : ℂ → ℂ} (h : CrossesAt I γ p (g ζ))
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) I p (g ζ)) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g ζ) :
    CrossesAt I γ (p ∘ g) ζ := by
  obtain ⟨c, hc, hc0, hcγ, hv⟩ := h
  refine ⟨c, hc, hc0, hcγ, fun h => hv ?_⟩
  rw [mfderiv_comp ζ hp hg] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨_, hv⟩

/-- The standard bands lie outside the interior of the standard disc. -/
theorem slotRot_snd_notMem_interior {k : Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    (slotRot k q).2 ∉ interior {z : ℂ | ((0 : ℝ), z) ∈ stdDisc} := fun h => by
  have hc : Tendsto (fun t : ℝ => t • (slotRot k q).2) (𝓝 1) (𝓝 (slotRot k q).2) := by
    have : ContinuousAt (fun t : ℝ => t • (slotRot k q).2) 1 := by fun_prop
    simpa [ContinuousAt] using this
  obtain ⟨t, ht, ht1⟩ := ((((hc.eventually (mem_interior_iff_mem_nhds.1 h)).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (1 : ℝ), _)).exists
  have h1 : ((starRingEnd ℂ) (slotDir k) * t • (slotRot k q).2).re ≤ 2 := ht.2.2 k
  rw [mul_smul_comm, show (starRingEnd ℂ) (slotDir k) * (slotRot k q).2 = q.2 from
    congrArg Prod.snd (slotRotInv_slotRot k q), Complex.smul_re, smul_eq_mul] at h1
  have h2 : (1 : ℝ) < t := ht1
  nlinarith [hq.2.1]

variable {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {φ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → M}

/-- The charts of the disk-leaves may be changed by a diffeomorphism of the plane that is the
identity near the complement of the interior of the standard disc. -/
theorem IsPlaneAtlas.comp (h : IsPlaneAtlas I γ leaf diskLeaf node edge ends twist φ)
    (G : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {W : Set ℂ}
    (hW : closure W ⊆ interior {z : ℂ | ((0 : ℝ), z) ∈ stdDisc}) (hG : ∀ z ∉ W, G z = z) :
    IsPlaneAtlas I γ leaf diskLeaf node edge ends twist
      fun c => φ c ∘ Sum.elim (fun _ => id) (Sum.elim (fun _ => G) fun _ => id) c := by
  set g : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → ℂ :=
    Sum.elim (fun _ => id) (Sum.elim (fun _ => G) fun _ => id)
  have hgs : ∀ c, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g c) := by
    rintro (l | d | v)
    exacts [contMDiff_id, G.contMDiff, contMDiff_id]
  have hgi : ∀ c, Injective (g c) := by
    rintro (l | d | v)
    exacts [injective_id, G.injective, injective_id]
  have hgW : ∀ c, ∀ z ∉ W, g c z = z := by
    rintro (l | d | v) z hz
    exacts [rfl, hG z hz, rfl]
  have hgd : ∀ c z, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g c) z) := by
    rintro (l | d | v) z
    · exact (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := z)) ▸ injective_id
    · exact (G.mfderivToContinuousLinearEquiv (by simp) z).injective
    · exact (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := z)) ▸ injective_id
  -- sets that contain `W` are preserved
  have hS : ∀ c, ∀ S : Set ℂ, W ⊆ S → ∀ z, g c z ∈ S ↔ z ∈ S := fun c S hWS z => by
    by_cases hz : z ∈ W
    · refine iff_of_true (hWS ?_) (hWS hz)
      by_contra h1
      exact h1 ((hgi c (hgW c _ h1)).symm ▸ hz)
    · rw [hgW c z hz]
  have hWi : W ⊆ interior {z : ℂ | ((0 : ℝ), z) ∈ stdDisc} := subset_closure.trans hW
  have hnear : ∀ c, ∀ z ∉ interior {z : ℂ | ((0 : ℝ), z) ∈ stdDisc}, ∀ᶠ w in 𝓝 z, g c w = w :=
    fun c z hz => by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hz (hW h)] with w hw
      exact hgW c w fun h => hw (subset_closure h)
  have hstar : ∀ c, ∀ p ∈ stdStar c, ((0 : ℝ), g c p.2) ∈ stdStar c := by
    intro c p hp
    have h0 : ((0 : ℝ), p.2) = p := Prod.ext (fst_eq_zero_of_mem_stdStar hp).symm rfl
    rcases hp with hpc | hpb
    · rcases c with l | d | v
      · exact h0.symm ▸ Or.inl hpc
      · refine Or.inl ((hS (Sum.inr (Sum.inl d)) _ (hWi.trans interior_subset) p.2).2 ?_)
        exact h0.symm ▸ hpc
      · exact h0.symm ▸ Or.inl hpc
    · obtain ⟨⟨x, hx⟩, q, hq, rfl⟩ := mem_iUnion.1 hpb
      rw [(hnear c _ (slotRot_snd_notMem_interior hq)).self_of_nhds, h0]
      exact Or.inr hpb
  refine ⟨fun c p hp => ?_, fun c p hp => ?_, fun c p hp => h.mem_interior c _ (hstar c p hp),
    fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_, fun x y hxy he q hq => ?_,
    fun c c' p hp p' hp' e => ?_, h.disjoint_leaf, h.disjoint_node, h.disjoint_edge,
    fun d z hz hzγ => ?_⟩
  · filter_upwards [(hgs c).continuous.continuousAt.eventually
      (h.contMDiffAt c _ (hstar c p hp))] with w hw
    exact hw.comp w (hgs c w)
  · rw [mfderiv_comp (g := φ c) (f := g c) p.2
      ((h.contMDiffAt c _ (hstar c p hp)).self_of_nhds.mdifferentiableAt (by simp))
      ((hgs c).mdifferentiable (by simp) p.2)]
    exact (h.injective_mfderiv c _ (hstar c p hp)).comp (hgd c p.2)
  · exact h.leaf_eq l
  · rw [h.diskLeaf_eq d]
    ext m
    constructor
    · rintro ⟨p, hp, rfl⟩
      have e : g (Sum.inr (Sum.inl d)) (G.symm p.2) = p.2 := G.apply_symm_apply p.2
      refine ⟨(0, G.symm p.2), (hS (Sum.inr (Sum.inl d)) {z | ((0 : ℝ), z) ∈ stdDisc}
        (hWi.trans interior_subset) _).1 ?_, congrArg _ e⟩
      rw [e]
      exact (Prod.ext hp.1.symm rfl : ((0 : ℝ), p.2) = p) ▸ hp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(0, g (Sum.inr (Sum.inl d)) p.2), (hS _ {z | ((0 : ℝ), z) ∈ stdDisc}
        (hWi.trans interior_subset) _).2 ?_, rfl⟩
      exact (Prod.ext hp.1.symm rfl : ((0 : ℝ), p.2) = p) ▸ hp
  · exact h.node_eq v
  · rw [h.edge_eq x]
    exact image_congr fun q hq =>
      congrArg _ (hnear _ _ (slotRot_snd_notMem_interior hq)).self_of_nhds.symm
  · have hq0 : ((0 : ℝ), q.2) ∈ stdBand := (Prod.ext hq.1.symm rfl : ((0 : ℝ), q.2) = q) ▸ hq
    have h1 : ContinuousAt (fun z : ℂ => (slotRot (endSlot x) ((0 : ℝ), z)).2) q.2 := by
      unfold slotRot
      fun_prop
    have h2 : ContinuousAt
        (fun z : ℂ => (slotRot (endSlot y) (stdFlip (twist (ends x).1) ((0 : ℝ), z))).2) q.2 := by
      unfold slotRot stdFlip
      split_ifs <;> fun_prop
    filter_upwards [h.eventually_eq x y hxy he q hq,
      h1.eventually (hnear (endConstituent x) _ (slotRot_snd_notMem_interior hq0)),
      h2.eventually (hnear (endConstituent y) _
        (slotRot_snd_notMem_interior (stdFlip_mem_stdBand (twist (ends x).1) hq0)))]
      with z a1 a2 a3
    change φ _ (g _ _) = φ _ (g _ _)
    rw [a2, a3, a1]
  · have hfix : ∀ c, ∀ p ∈ stdStar c, ∀ k : Fin 3, ∀ q ∈ stdBand,
        ((0 : ℝ), g c p.2) = slotRot k q → p = slotRot k q := fun c p hp k q hq e => by
      have h1 : g c p.2 ∉ interior {z : ℂ | ((0 : ℝ), z) ∈ stdDisc} := by
        rw [show g c p.2 = (slotRot k q).2 from congrArg Prod.snd e]
        exact slotRot_snd_notMem_interior hq
      rw [← e, (hnear c p.2 fun h2 => h1 ((hS c _ hWi _).2 h2)).self_of_nhds]
      exact Prod.ext (fst_eq_zero_of_mem_stdStar hp) rfl
    rcases h.eq_or_exists c c' _ (hstar c p hp) _ (hstar c' p' hp') e with
      ⟨rfl, e'⟩ | ⟨x, y, hxy, he, hx, hy, q, hq, e1, e2⟩
    · exact Or.inl ⟨rfl, Prod.ext ((fst_eq_zero_of_mem_stdStar hp).trans
        (fst_eq_zero_of_mem_stdStar hp').symm) (hgi c (congrArg Prod.snd e'))⟩
    · exact Or.inr ⟨x, y, hxy, he, hx, hy, q, hq, hfix c p hp _ q hq e1,
        hfix c' p' hp' _ _ (stdFlip_mem_stdBand _ hq) e2⟩
  · have hz' : ((0 : ℝ), G z) ∈ stdDisc := (hS (Sum.inr (Sum.inl d)) {z | ((0 : ℝ), z) ∈ stdDisc}
      (hWi.trans interior_subset) z).2 hz
    obtain ⟨h1, h2⟩ := h.crossesAt d (G z) hz' hzγ
    exact ⟨(hS (Sum.inr (Sum.inl d)) _ hWi z).1 h1, h2.comp
      ((h.contMDiffAt (Sum.inr (Sum.inl d)) _ (Or.inl hz')).self_of_nhds.mdifferentiableAt
        (by simp)) (G.contMDiff.mdifferentiable (by simp) z)⟩

/-- The disk-leaves of a decomposed surface meet a closed set in finitely many points, and in some
plane charts these points are near the centres. -/
theorem IsPlaneAtlas.exists_norm_lt (hγ : IsClosed γ)
    (h : IsPlaneAtlas I γ leaf diskLeaf node edge ends twist φ) :
    ∃ φ', IsPlaneAtlas I γ leaf diskLeaf node edge ends twist φ' ∧
      ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
        ∀ ζ, (0, ζ) ∈ stdDisc → (φ' (Sum.inr (Sum.inl d)) ζ ∈ γ ↔ ζ ∈ F) := by
  set D : Set ℂ := {z | ((0 : ℝ), z) ∈ stdDisc}
  have hDc : IsCompact D := (isCompact_stdDisc.image continuous_snd).of_isClosed_subset
    (isCompact_stdDisc.isClosed.preimage (by fun_prop)) fun z hz => ⟨_, hz, rfl⟩
  have hDconv : Convex ℝ D := convex_stdDisc.affine_preimage
    ((AffineMap.const ℝ ℂ (0 : ℝ)).prod (AffineMap.id ℝ ℂ))
  have hsm : ∀ d, ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (φ (Sum.inr (Sum.inl d))) z := fun d z hz =>
    (h.contMDiffAt (Sum.inr (Sum.inl d)) ((0 : ℝ), z) (Or.inl hz)).self_of_nhds
  have hfin : ∀ d, {z | z ∈ D ∧ φ (Sum.inr (Sum.inl d)) z ∈ γ}.Finite := fun d => by
    refine (hDc.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      (fun z hz => (hsm d z hz).continuousAt.continuousWithinAt) hDc.isClosed hγ)
      inter_subset_left).finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
    have h1 := (h.crossesAt d z hz.1 hz.2).2.eventually_eq_of_mem
      ((hsm d z hz.1).mdifferentiableAt (by simp))
      (h.injective_mfderiv (Sum.inr (Sum.inl d)) ((0 : ℝ), z) (Or.inl hz.1))
    refine (disjoint_principal_right.2 ?_).eq_bot
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w hw hne hwS
    exact hne (hw hwS.2)
  set S : Set ℂ := ⋃ d, {z | z ∈ D ∧ φ (Sum.inr (Sum.inl d)) z ∈ γ}
  have hSf : S.Finite := finite_iUnion hfin
  have hSD : S ⊆ interior D := iUnion_subset fun d z hz => (h.crossesAt d z hz.1 hz.2).1
  have h0 : (0 : ℂ) ∈ interior D := by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) two_pos] with z hz
    have hz' : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
    exact ⟨rfl, by change ‖z‖ ≤ 29 / 10; linarith, fun k => (Complex.re_le_norm _).trans
      ((norm_slotRotInv_snd k ((0 : ℝ), z)).le.trans hz'.le)⟩
  have hKc : IsCompact (convexHull ℝ (insert 0 S)) := (hSf.insert 0).isCompact_convexHull ℝ
  obtain ⟨δ, hδ, hKδ⟩ := hKc.exists_cthickening_subset_open isOpen_interior
    (convexHull_min (insert_subset h0 hSD) hDconv.interior)
  set W := Metric.thickening δ (convexHull ℝ (insert 0 S))
  have hWconv : Convex ℝ W := (convex_convexHull ℝ _).thickening δ
  have hKW : insert 0 S ⊆ W :=
    (subset_convexHull ℝ _).trans (Metric.self_subset_thickening hδ _)
  have := hSf.to_subtype
  have hx : Injective fun i : S => (1 / 20 : ℝ) • (i : ℂ) := fun i j e =>
    Subtype.ext (smul_right_injective ℂ (by norm_num : (1 / 20 : ℝ) ≠ 0) e)
  obtain ⟨G, hGx, hGW, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (by simp) Metric.isOpen_thickening hWconv.isPreconnected
    (fun x _ => BoundarylessManifold.isInteriorPoint) hx Subtype.val_injective
    (fun i => hWconv.segment_subset (hKW (mem_insert 0 S)) (hKW (mem_insert_of_mem 0 i.2))
      ⟨19 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, by simp⟩)
    fun i => hKW (mem_insert_of_mem 0 i.2)
  refine ⟨_, h.comp G ((Metric.closure_thickening_subset_cthickening _ _).trans hKδ) hGW,
    fun d => ⟨(hfin d).toFinset.image fun z => (1 / 20 : ℝ) • z, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    have h1 : ‖z‖ ≤ 29 / 10 := ((hfin d).mem_toFinset.1 hz).1.2.1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · intro w hw
    have hGS : ∀ z, z ∈ D → φ (Sum.inr (Sum.inl d)) z ∈ γ → G ((1 / 20 : ℝ) • z) = z :=
      fun z hz hzγ => hGx ⟨z, mem_iUnion.2 ⟨d, hz, hzγ⟩⟩
    rw [Finset.mem_image]
    constructor
    · intro hwγ
      have hGD : G w ∈ D := by
        by_contra h1
        have h2 : G (G w) = G w := hGW _ fun h2 => h1 (interior_subset
          (hKδ (Metric.thickening_subset_cthickening _ _ h2)))
        exact h1 ((G.injective h2).symm ▸ hw)
      exact ⟨G w, (hfin d).mem_toFinset.2 ⟨hGD, hwγ⟩, G.injective (hGS _ hGD hwγ)⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz1, hz2⟩ := (hfin d).mem_toFinset.1 hz
      change φ _ (G _) ∈ γ
      rwa [hGS z hz1 hz2]

end Clasper

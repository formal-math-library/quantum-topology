import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Canon.Bridge.Proofs.Waldhausen.SurgeryWeight
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing

/-!
# The surgered surface of a disc system and its weight

In a compact manifold the surgered surface is a closed surface.  One more disc is one more cut and
cap of it, so it never raises the weight, keeps it when the new rim bounds a disc in it, and
lowers it otherwise.

* `WaldhausenSphere.DiscSystem.weight_cons_le`, `WaldhausenSphere.DiscSystem.weight_cons_eq`,
  `WaldhausenSphere.DiscSystem.weight_cons_lt`.
* `WaldhausenSphere.DiscSystem.boundsDiscIn_zeros_of_disc`,
  `WaldhausenSphere.exists_disc_of_boundsDiscIn`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3))
    N] in
/-- A circle on the edge of an embedded disc spans a disc inside it. -/
theorem exists_disc_of_boundsDiscIn {A γ : Set N} (hb : BoundsDiscIn A γ) {a : ℂ → N}
    (ha : ContinuousOn a (sphere 0 1)) (haγ : MapsTo a (sphere 0 1) γ) :
    ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) A ∧
      EqOn F a (sphere 0 1) := by
  classical
  obtain ⟨f, hf, hfA, hrim⟩ := hb
  have hmem : ∀ z : sphere (0 : ℂ) 1, a z ∈ range f := fun z => by
    obtain ⟨p, -, hp⟩ := hrim.superset (haγ z.2)
    exact ⟨p, hp⟩
  let g : sphere (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun z => (hf.toHomeomorph.symm ⟨a z, hmem z⟩).1
  have hg : Continuous g := continuous_subtype_val.comp
    (hf.toHomeomorph.symm.continuous.comp (ha.domRestrict.subtype_mk hmem))
  have hfg : ∀ z, ∃ hz : g z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f ⟨g z, hz⟩ = a z :=
    fun z => ⟨(hf.toHomeomorph.symm ⟨a z, hmem z⟩).2,
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨a z, hmem z⟩)⟩
  have hg1 : ∀ z, ‖g z‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 (hfg z).1
  -- the cone on the rim
  let G : ℂ → EuclideanSpace ℝ (Fin 2) := fun v => if hv : v = 0 then 0 else
    ‖v‖ • g ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  have hGle : ∀ v, ‖G v‖ ≤ ‖v‖ := fun v => by
    by_cases hv : v = 0
    · simp [G, hv]
    · simp only [G, dif_neg hv, norm_smul, norm_norm]
      exact mul_le_of_le_one_right (norm_nonneg v) (hg1 _)
  have hG : Continuous G := continuous_iff_continuousAt.2 fun v => by
    by_cases hv : v = 0
    · subst hv
      have h0 : G 0 = 0 := dif_pos rfl
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm hGle ?_
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    · refine ContinuousOn.continuousAt ?_ (isOpen_compl_singleton.mem_nhds hv)
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ?_ fun w => (dif_neg (show (w : ℂ) ≠ 0 from w.2)).symm
      exact continuous_subtype_val.norm.smul (hg.comp (((continuous_subtype_val.norm.inv₀
        fun w => norm_ne_zero_iff.2 w.2).smul continuous_subtype_val).subtype_mk _))
  have hGB : ∀ v ∈ closedBall (0 : ℂ) 1, G v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun v hv => mem_closedBall_zero_iff.2 ((hGle v).trans (mem_closedBall_zero_iff.1 hv))
  refine ⟨fun v => if hv : v ∈ closedBall (0 : ℂ) 1 then f ⟨G v, hGB v hv⟩ else a v, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hf.continuous.comp ((hG.comp continuous_subtype_val).subtype_mk
      fun v : closedBall (0 : ℂ) 1 => hGB v v.2)).congr fun v => ?_
    simp only [comp_apply, domRestrict_apply]
    rw [dif_pos v.2]
  · intro v hv
    simp only [dif_pos hv]
    exact hfA (mem_range_self _)
  · intro v hv
    have hv1 := mem_sphere_zero_iff_norm.1 hv
    simp only [dif_pos (sphere_subset_closedBall hv)]
    rw [← (hfg ⟨v, hv⟩).2]
    refine congrArg f (Subtype.ext ?_)
    simp only [G, dif_neg (show v ≠ 0 from fun h => by simp [h] at hv1), hv1, inv_one, one_smul]

namespace DiscSystem

variable {h : N → ℝ} (D : DiscSystem h)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Systems with one surgered surface have one weight. -/
theorem weight_congr {h' : N → ℝ} {D' : DiscSystem h'} (e : D.zeros = D'.zeros) :
    D.weight = D'.weight :=
  surfaceWeight_congr (Homeomorph.setCongr e)

variable (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
  (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
include hh hreg

/-- The surgered surface is compact. -/
theorem isCompact_zeros : IsCompact D.zeros := by
  obtain ⟨g, hg⟩ := D.exists_isCut hh hreg
  rw [← hg.zeros_eq]
  exact (isClosed_eq hg.contMDiff.continuous continuous_const).isCompact

/-- The surgered surface is a surface. -/
theorem isTopologicalManifold_zeros : IsTopologicalManifoldWithBoundary 2 D.zeros := by
  obtain ⟨g, hg⟩ := D.exists_isCut hh hreg
  rw [← hg.zeros_eq]
  exact isTopologicalManifoldWithBoundary_zeros hg.contMDiff hg.regular
    (isClosed_eq hg.contMDiff.continuous continuous_const).isCompact

omit [CompactSpace N] in
/-- The surgered surface has no boundary. -/
theorem manifoldBoundary_zeros : manifoldBoundary 2 D.zeros = ∅ := by
  obtain ⟨g, hg⟩ := D.exists_isCut hh hreg
  rw [← hg.zeros_eq]
  exact manifoldBoundary_zeros_eq_empty hg.contMDiff hg.regular

/-- A singular disc in the surgered surface with embedded boundary gives an embedded one. -/
theorem boundsDiscIn_zeros_of_disc {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) D.zeros) (hi : InjOn F (sphere 0 1)) :
    BoundsDiscIn D.zeros (F '' sphere 0 1) := by
  classical
  let G : ℂ → D.zeros := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨F z, hFA hz⟩ else
    ⟨F 0, hFA (mem_closedBall_self zero_le_one)⟩
  have hGF : ∀ z ∈ closedBall (0 : ℂ) 1, (G z : N) = F z := fun z hz => by
    simp only [G]
    rw [dif_pos hz]
  have hG : ContinuousOn G (closedBall 0 1) := IsInducing.subtypeVal.continuousOn_iff.2
    (hF.congr fun z hz => hGF z hz)
  obtain ⟨d, hd, -, hrim⟩ := boundsDiscIn_univ_of_injOn_sphere
    (D.isTopologicalManifold_zeros hh hreg) hG fun z hz w hw e =>
      hi hz hw (by rw [← hGF z (sphere_subset_closedBall hz), e, hGF w (sphere_subset_closedBall
        hw)])
  refine ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd, fun x ⟨z, hz⟩ => hz ▸ (d z).2, ?_⟩
  rw [image_comp, hrim, ← image_comp]
  exact image_congr fun z hz => hGF z (sphere_subset_closedBall hz)

omit [CompactSpace N] hh hreg in
/-- Cutting the cut side along one more disc cuts the side along the longer system. -/
theorem IsCut.exists_isHandleCut_cons {g : N → ℝ} {D : DiscSystem h} (hg : D.IsCut g)
    (e : OpenPartialHomeomorph (ℂ × ℝ) N) (he : IsMeridianChart h e)
    {τ : ℝ} (hτ : 0 < τ) (hsub : slab τ ⊆ e.source) (hdisj : Disjoint (e '' slab τ) D.slabs) :
    ∃ (U : Set (ℂ × ℝ)) (hU : IsOpen U) (g' : N → ℝ), IsMeridianChart g (e.restrOpen U hU) ∧
      IsHandleCut g (e.restrOpen U hU) τ g' ∧ (D.cons e he hτ hsub hdisj).IsCut g' := by
  set D' := D.cons e he hτ hsub hdisj with hD'
  have hslabs : D'.slabs = e '' slab τ ∪ D.slabs := by
    rw [hD']
    ext x
    simp [slabs, cons, Fin.exists_fin_succ]
  set U : Set (ℂ × ℝ) := e.source ∩ e ⁻¹' D.slabsᶜ
  have hU : IsOpen U := e.isOpen_inter_preimage
    (isClosed_iUnion_of_finite fun i => D.isClosed_slab i).isOpen_compl
  have hsl : slab τ ⊆ U := fun p hp =>
    ⟨hsub hp, disjoint_left.1 hdisj (mem_image_of_mem _ hp)⟩
  set e' := e.restrOpen U hU
  have he' : IsMeridianChart g e' :=
    { contMDiffOn := he.contMDiffOn.mono fun _ hp => hp.1
      contMDiffOn_symm := he.contMDiffOn_symm.mono fun _ hx => hx.1
      disc_subset := fun p hp => ⟨he.disc_subset hp, hsl
        ⟨closedBall_subset_closedBall (by linarith) hp.1, by
          rw [mem_singleton_iff.1 hp.2]; simp [hτ.le]⟩⟩
      pos_iff := fun p hp => (hg.pos_iff _ hp.2.2).trans (he.pos_iff p hp.1)
      eq_zero_iff := fun p hp => (hg.eq_zero_iff _ hp.2.2).trans (he.eq_zero_iff p hp.1) }
  have hsub' : slab τ ⊆ e'.source := fun p hp => ⟨hsub hp, hsl hp⟩
  obtain ⟨g', hc⟩ := he'.exists_isHandleCut hg.contMDiff hg.regular hτ hsub'
  have hg' : D'.IsCut g' :=
    { contMDiff := hc.contMDiff
      regular := hc.regular
      pos_iff_chart := Fin.cases (fun p hp => hc.pos_iff_chart p (hsub' hp)) fun i p hp =>
        (hc.pos_iff _ fun hm => disjoint_left.1 hdisj hm (D.mem_slabs hp)).trans
          (hg.pos_iff_chart i p hp)
      eq_zero_iff_chart := Fin.cases (fun p hp => hc.eq_zero_iff_chart p (hsub' hp)) fun i p hp =>
        (hc.eq_zero_iff _ fun hm => disjoint_left.1 hdisj hm (D.mem_slabs hp)).trans
          (hg.eq_zero_iff_chart i p hp)
      pos_iff := fun x hx => by
        rw [hslabs] at hx
        exact (hc.pos_iff x fun hm => hx (Or.inl hm)).trans (hg.pos_iff x fun hm => hx (Or.inr hm))
      eq_zero_iff := fun x hx => by
        rw [hslabs] at hx
        exact (hc.eq_zero_iff x fun hm => hx (Or.inl hm)).trans
          (hg.eq_zero_iff x fun hm => hx (Or.inr hm)) }
  exact ⟨U, hU, g', he', hc, hg'⟩

omit [CompactSpace N] in
/-- One more disc is one more cut and cap of the surgered surface. -/
theorem exists_isCutAndCap_cons (e : OpenPartialHomeomorph (ℂ × ℝ) N) (he : IsMeridianChart h e)
    {τ : ℝ} (hτ : 0 < τ) (hsub : slab τ ⊆ e.source) (hdisj : Disjoint (e '' slab τ) D.slabs) :
    ∃ (c : C(Circle × ℝ, D.zeros)) (hco : IsOpenEmbedding c)
      (j : C(Collar.rest c, (D.cons e he hτ hsub hdisj).zeros))
      (p q : (D.cons e he hτ hsub hdisj).zeros),
      IsCutAndCap hco j p q ∧
      Subtype.val '' (c '' (univ ×ˢ {0})) = (fun z : ℂ => e (z, 0)) '' sphere 0 1 := by
  obtain ⟨g, hg⟩ := D.exists_isCut hh hreg
  obtain ⟨U, hU, g', he', hc, hg'⟩ := hg.exists_isHandleCut_cons e he hτ hsub hdisj
  set D' := D.cons e he hτ hsub hdisj
  set e' := e.restrOpen U hU
  obtain ⟨c, hco, j, p, q, hjo, hne, hr, hp, hq, hrest, -, -, -⟩ := hc.exists_cutCap he'
  let φ : {x // g x = 0} ≃ₜ D.zeros := Homeomorph.setCongr hg.zeros_eq
  let ψ : {x // g' x = 0} ≃ₜ D'.zeros := Homeomorph.setCongr hg'.zeros_eq
  let c' : C(Circle × ℝ, D.zeros) := (φ : C({x // g x = 0}, D.zeros)).comp c
  have hwall : c' '' (univ ×ˢ {0}) = φ '' (c '' (univ ×ˢ {0})) := image_comp φ c _
  have hrest' : ∀ x : D.zeros, x ∈ Collar.rest c' ↔ φ.symm x ∈ Collar.rest c := fun x => by
    simp only [Collar.rest, mem_compl_iff, hwall]
    refine not_congr ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨_, hx, φ.apply_symm_apply x⟩⟩
    rwa [← hyx, φ.symm_apply_apply]
  let k : Collar.rest c' ≃ₜ Collar.rest c := φ.symm.subtype hrest'
  let j' : C(Collar.rest c', D'.zeros) :=
    (ψ : C({x // g' x = 0}, D'.zeros)).comp (j.comp (k : C(Collar.rest c', Collar.rest c)))
  have hint : ∀ y : D'.zeros, y ∈ manifoldInterior 2 D'.zeros := fun y =>
    (compl_empty_iff.1 (D'.manifoldBoundary_zeros hh hreg)).symm ▸ mem_univ y
  have hco' : IsOpenEmbedding c' := φ.isOpenEmbedding.comp hco
  refine ⟨c', hco', j', ψ p, ψ q,
    ⟨ψ.isOpenEmbedding.comp (hjo.comp k.isOpenEmbedding), ψ.injective.ne hne, hint _, hint _,
      ?_, ?_, ?_⟩, ?_⟩
  · show range (ψ ∘ j ∘ k) = _
    rw [range_comp, range_comp, k.surjective.range_eq, image_univ, hr,
      image_compl_eq ψ.bijective, image_pair]
  · exact (ψ.continuous.tendsto p).comp hp
  · exact (ψ.continuous.tendsto q).comp hq
  · rw [hwall, image_image]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_contra hn
      exact (hrest y).2 hn hy
    · rintro ⟨z, hz, rfl⟩
      have hsrc : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ e'.source :=
        he'.disc_subset ⟨sphere_subset_closedBall hz, rfl⟩
      have h0 : g (e (z, 0)) = 0 :=
        (he'.eq_zero_iff _ hsrc).2 (mem_sphere_zero_iff_norm.1 hz)
      refine ⟨⟨_, h0⟩, not_not.1 fun hw => (hrest ⟨_, h0⟩).1 hw ⟨z, hz, rfl⟩, rfl⟩

/-- The weight of the surgered surface and components with one homomorphism to `ℤ/2`. -/
theorem nonempty_component_homeomorph_sphere (y : D.zeros)
    (hy : manifoldBoundary 2 (connectedComponent y) = ∅)
    (h1 : homTwoCard (connectedComponent y) = 1) :
    Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  have := isCompact_iff_compactSpace.1 (D.isCompact_zeros hh hreg)
  nonempty_connectedComponent_homeomorph_sphere (D.isTopologicalManifold_zeros hh hreg) y hy h1

variable (e : OpenPartialHomeomorph (ℂ × ℝ) N) (he : IsMeridianChart h e) {τ : ℝ} (hτ : 0 < τ)
  (hsub : slab τ ⊆ e.source) (hdisj : Disjoint (e '' slab τ) D.slabs)

/-- One more disc never raises the weight. -/
theorem weight_cons_le : (D.cons e he hτ hsub hdisj).weight ≤ D.weight := by
  obtain ⟨c, hco, j, p, q, hcc, -⟩ := D.exists_isCutAndCap_cons hh hreg e he hτ hsub hdisj
  set D' := D.cons e he hτ hsub hdisj
  have := isCompact_iff_compactSpace.1 (D.isCompact_zeros hh hreg)
  have := isCompact_iff_compactSpace.1 (D'.isCompact_zeros hh hreg)
  exact IsCutAndCap.surfaceWeight_le hcc (D.isTopologicalManifold_zeros hh hreg)
    (D'.isTopologicalManifold_zeros hh hreg) (D.manifoldBoundary_zeros hh hreg)
    (D'.manifoldBoundary_zeros hh hreg) (D'.nonempty_component_homeomorph_sphere hh hreg)

/-- A disc whose rim bounds a disc in the surgered surface keeps the weight. -/
theorem weight_cons_eq (hd : BoundsDiscIn D.zeros ((fun z : ℂ => e (z, 0)) '' sphere 0 1)) :
    (D.cons e he hτ hsub hdisj).weight = D.weight := by
  obtain ⟨c, hco, j, p, q, hcc, hwall⟩ := D.exists_isCutAndCap_cons hh hreg e he hτ hsub hdisj
  set D' := D.cons e he hτ hsub hdisj
  have := isCompact_iff_compactSpace.1 (D.isCompact_zeros hh hreg)
  have := isCompact_iff_compactSpace.1 (D'.isCompact_zeros hh hreg)
  refine IsCutAndCap.surfaceWeight_eq_of_boundsDiscIn hcc (D.isTopologicalManifold_zeros hh hreg)
    (D'.isTopologicalManifold_zeros hh hreg) (D.manifoldBoundary_zeros hh hreg)
    (D'.manifoldBoundary_zeros hh hreg) ?_
  obtain ⟨f, hf, hfA, hrim⟩ := hd
  have hf' : IsEmbedding fun v => (⟨f v, hfA (mem_range_self v)⟩ : D.zeros) :=
    IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf
  refine ⟨_, hf', subset_univ _, Subtype.val_injective.image_injective ?_⟩
  rw [← image_comp]
  exact hrim.trans hwall.symm

/-- A disc whose rim bounds no disc in the surgered surface lowers the weight. -/
theorem weight_cons_lt (hd : ¬ BoundsDiscIn D.zeros ((fun z : ℂ => e (z, 0)) '' sphere 0 1)) :
    (D.cons e he hτ hsub hdisj).weight < D.weight := by
  obtain ⟨c, hco, j, p, q, hcc, hwall⟩ := D.exists_isCutAndCap_cons hh hreg e he hτ hsub hdisj
  set D' := D.cons e he hτ hsub hdisj
  have := isCompact_iff_compactSpace.1 (D.isCompact_zeros hh hreg)
  have := isCompact_iff_compactSpace.1 (D'.isCompact_zeros hh hreg)
  refine hcc.surfaceWeight_lt (D.isTopologicalManifold_zeros hh hreg)
    (D'.isTopologicalManifold_zeros hh hreg) (fun hb => hd ?_)
    (D'.nonempty_component_homeomorph_sphere hh hreg)
  obtain ⟨f, hf, -, hrim⟩ := hb
  refine ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, fun x ⟨z, hz⟩ => hz ▸ (f z).2, ?_⟩
  rw [image_comp, hrim, hwall]

end DiscSystem

end WaldhausenSphere

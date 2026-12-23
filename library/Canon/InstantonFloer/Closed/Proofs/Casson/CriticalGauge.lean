/-
Critical connections of layers are determined up to gauge by their left tuples.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarGauge
import Canon.InstantonFloer.Closed.Proofs.Casson.LevelTuple
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistedPoincare

/-!
# The left tuple determines a critical connection

Two critical connections of a word of layers are gauge equivalent exactly when the holonomies of
their flat restrictions to the first side are conjugate.  For the existence the first side's gauge
transformation is continued up the collar, and at the top it matches one of the second side, whose
loops come from the surface.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.IsLayerCritical.exists_gaugeTransform`,
  `IsLayerCritical.exists_gaugeTransform_of_leftTuple`: existence.
* `FarTopology.InstantonClosed.Casson.CollarLayers.leftTuple_eq_of_gaugeTransform`: the converse.
-/

noncomputable section

open Set Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o o' : Manifold.Orientation (𝓡 3) M} {g N : ℕ}
  {C : CollarLayers o g} {e : OrientedFrame o'}

omit [T2Space M] in
/-- **Gauge equivalent connections have conjugate left tuples.** -/
theorem leftTuple_eq_of_gaugeTransform {A B : Form M} (hA : IsConnection A)
    (hflat : ∀ x ∈ C.U, ∀ᶠ y in 𝓝 x, ∀ a, starCurvature e A a y = 0) {k : M → unitary ℍ[ℝ]}
    (hk : (fun y => (k y : ℍ[ℝ])) ∈ gaugeGroup M)
    (hB : B = gaugeTransform e (fun y => (k y : ℍ[ℝ])) A)
    {τ τ' : PathTransport C.U (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A Subtype.val τ)
    (hτ' : IsFlatTransport e B Subtype.val τ') :
    C.leftTuple τ' = fun i => unitaryMatrix (k (C.inclusion C.base))⁻¹ * C.leftTuple τ i *
      unitaryMatrix (k (C.inclusion C.base)) := by
  subst hB
  have hflat' : ∀ x : C.U, ∀ᶠ y in 𝓝 (x : M), ∀ a,
      starCurvature e (gaugeTransform e (fun y => (k y : ℍ[ℝ])) A) a y = 0 := fun x =>
    (hflat x x.2).mono fun y hy a => by simp [starCurvature_gaugeTransform e hk hA, hy a]
  obtain rfl := hτ'.unique (isConnection_gaugeTransform e hk hA) continuous_subtype_val hflat'
    (hτ.gauge hA continuous_subtype_val (fun x => hflat x x.2) hk)
  funext i
  simp only [leftTuple, PathTransport.holonomyHom_gauge, map_mul]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {T : Fin N → SU2Rep.TwistCurve g}
  {s : Fin N → ℝ} {A B : Form M}

/-- **Existence**: critical connections with conjugate holonomies below the layers are gauge
equivalent, by a gauge transformation with the conjugating value at the base point. -/
theorem IsLayerCritical.exists_gaugeTransform (hA : C.IsLayerCritical e T s A)
    (hB : C.IsLayerCritical e T s B) (hV : Subgroup.closure (range C.rightWord) = ⊤)
    {x₀ : ↥(C.below (1 / 2))} {τ τ' : PathTransport ↥(C.below (1 / 2)) (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A Subtype.val τ) (hτ' : IsFlatTransport e B Subtype.val τ')
    (c : unitary ℍ[ℝ])
    (hloop : ∀ γ, τ'.holonomyHom x₀ γ = c⁻¹ * τ.holonomyHom x₀ γ * c) :
    ∃ G : M → unitary ℍ[ℝ], (fun y => (G y : ℍ[ℝ])) ∈ gaugeGroup M ∧ G x₀ = c ∧
      B = gaugeTransform e (fun y => (G y : ℍ[ℝ])) A := by
  classical
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hA₀ := hA.1
  have hB₀ := hB.1
  have hlo := C.isOpen_below h12
  obtain ⟨g₀, hg₀c, hg₀s, hg₀e⟩ := exists_gaugeTransform_of_holonomyHom hA₀ hB₀ hlo
    (C.isConnected_below h12) (fun x hx => hA.starCurvature_eq_zero_below hx)
    (fun x hx => hB.starCurvature_eq_zero_below hx) hτ hτ' c hloop
  obtain ⟨k₀, hk₀s, hk₀n, hk₀eq, hline⟩ := C.exists_collarGauge e hA₀ hB₀ h12 hg₀s
    (fun x _ => CStarRing.norm_coe_unitary _) hg₀e
  obtain ⟨k, hk⟩ := exists_unitary_eq hk₀n
  obtain ⟨-, νA, hνA, heA⟩ := id hA
  obtain ⟨-, νB, hνB, heB⟩ := id hB
  have hbottom : ∀ x ∈ C.heights (Iio (1 / 2)), ∀ a, B a x = gaugeTransform e k₀ A a x :=
    fun x hx a => (hg₀e x (Or.inr hx) a).trans (gaugeTransform_congr_germ e
      (eventually_of_mem ((C.isOpen_heights isOpen_Iio).mem_nhds hx) fun y hy => (hk₀eq hy).symm)
      rfl)
  have hcollar : ∀ x ∈ range C.collar, ∀ a, B a x = gaugeTransform e k₀ A a x := by
    rintro _ ⟨⟨p, h⟩, rfl⟩ a
    exact C.eq_gaugeTransform_on_heights hA₀ hB₀ hνA hνB (H := h + 1)
      (fun x _ a => heA a x) (fun x _ a => heB a x) hk₀s hk₀n hline hbottom _
      (C.collar_mem_heights.2 (mem_Iio.2 (lt_add_one h))) a
  have hks : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (k y : ℍ[ℝ])) (range C.collar) := by
    simpa only [hk] using hk₀s
  have hke : ∀ x ∈ range C.collar, ∀ a,
      B a x = gaugeTransform e (fun y => (k y : ℍ[ℝ])) A a x := by
    simpa only [hk] using hcollar
  -- above the layers
  set a₁ : ℝ := 2 * N
  have ha₁ : 0 ≤ a₁ := by positivity
  have hhi := C.isOpen_above a₁
  have hflatA : ∀ x ∈ C.above a₁, ∀ a, starCurvature e A a x = 0 := fun x hx =>
    hA.starCurvature_eq_zero_above fun h => hx (h.imp id fun h =>
      image_mono (prod_mono subset_rfl (Icc_subset_Icc_right (by linarith))) h)
  have hflatB : ∀ x ∈ C.above a₁, ∀ a, starCurvature e B a x = 0 := fun x hx =>
    hB.starCurvature_eq_zero_above fun h => hx (h.imp id fun h =>
      image_mono (prod_mono subset_rfl (Icc_subset_Icc_right (by linarith))) h)
  obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat (X := ↥(C.above a₁)) (e := e)
    (j := Subtype.val) hA₀ continuous_subtype_val
    fun x => eventually_of_mem (hhi.mem_nhds x.2) hflatA
  obtain ⟨σ', hσ'⟩ := exists_isFlatTransport_of_flat (X := ↥(C.above a₁)) (e := e)
    (j := Subtype.val) hB₀ continuous_subtype_val
    fun x => eventually_of_mem (hhi.mem_nhds x.2) hflatB
  obtain ⟨l, hl, hsurj⟩ := C.exists_levelLoops ha₁ (lt_add_one a₁) hV
  have htop : C.heights (Ioi a₁) ⊆ C.above a₁ := by
    rintro _ ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩
    exact (C.collar_mem_above ha₁).2 hh
  have hlev : σ'.comap l = (σ.comap l).gauge (k ∘ (Subtype.val ∘ l)) :=
    IsFlatTransport.eq_gauge hA₀ hB₀ (continuous_subtype_val.comp l.continuous)
      (C.isOpen_heights isOpen_Ioi) (fun p => ⟨(p, a₁ + 1), ⟨mem_univ p, lt_add_one a₁⟩,
        (hl p).symm⟩) (fun x hx => hflatA x (htop hx))
      (fun x hx => hflatB x (htop hx)) (hks.mono (image_subset_range _ _))
      (fun x hx => hke x (image_subset_range _ _ hx)) (hσ.comap l) (hσ'.comap l)
  obtain ⟨g₁, hg₁c, hg₁s, hg₁e⟩ := exists_gaugeTransform_of_holonomyHom hA₀ hB₀ hhi
    (C.isConnected_above ha₁) hflatA hflatB hσ hσ' (x₀ := l C.base) (k (l C.base)) fun γ => by
      obtain ⟨z, rfl⟩ := hsurj γ
      rw [← holonomyHom_comap σ' l, ← holonomyHom_comap σ l, hlev,
        PathTransport.holonomyHom_gauge]
      rfl
  have htopeq : EqOn g₁ k (C.heights (Ioi a₁)) :=
    eqOn_of_gaugeTransform_eq hA₀ hB₀ (C.isOpen_heights isOpen_Ioi)
      (C.isConnected_heights isConnected_Ioi) (fun x hx => hflatA x (htop hx))
      (fun x hx => hflatB x (htop hx)) (hg₁s.mono htop) (hks.mono (image_subset_range _ _))
      (fun x hx => hg₁e x (htop hx)) (fun x hx => hke x (image_subset_range _ _ hx))
      (x₀ := (l C.base : M)) ((hl C.base).symm ▸ C.collar_mem_heights.2
        (mem_Ioi.2 (lt_add_one a₁))) hg₁c
  set G : M → unitary ℍ[ℝ] :=
    fun x => if x ∈ range C.collar then k x else if x ∈ C.U then g₀ x else g₁ x
  have hGr : EqOn G k (range C.collar) := fun x hx => if_pos hx
  have hGlo : EqOn G g₀ (C.below (1 / 2)) := fun x hx => by
    by_cases hr : x ∈ range C.collar
    · obtain ⟨⟨p, h⟩, rfl⟩ := hr
      refine (hGr (mem_range_self _)).trans (Subtype.ext ((hk _).trans (hk₀eq ?_)))
      exact C.collar_mem_heights.2 ((C.collar_mem_below h12).1 hx)
    · rcases hx with hx | hx
      · exact (if_neg hr).trans (if_pos hx)
      · exact absurd (image_subset_range _ _ hx) hr
  have hGhi : EqOn G g₁ (C.above a₁) := fun x hx => by
    by_cases hr : x ∈ range C.collar
    · obtain ⟨⟨p, h⟩, rfl⟩ := hr
      exact (hGr (mem_range_self _)).trans
        (htopeq (C.collar_mem_heights.2 ((C.collar_mem_above ha₁).1 hx))).symm
    · exact (if_neg hr).trans (if_neg fun h => hx (Or.inl h))
  have hloc : ∀ x, ∃ (O : Set M) (k' : M → unitary ℍ[ℝ]), IsOpen O ∧ x ∈ O ∧ EqOn G k' O ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (k' y : ℍ[ℝ])) O ∧
      ∀ y ∈ O, ∀ a, B a y = gaugeTransform e (fun z => (k' z : ℍ[ℝ])) A a y := fun x => by
    by_cases hr : x ∈ range C.collar
    · exact ⟨_, k, C.isLocalDiffeomorph.isOpen_range, hr, hGr, hks, hke⟩
    · by_cases hU : x ∈ C.U
      · exact ⟨_, g₀, hlo, Or.inl hU, hGlo, hg₀s, hg₀e⟩
      · exact ⟨_, g₁, hhi, fun h => h.elim hU fun h => hr (image_subset_range _ _ h), hGhi,
          hg₁s, hg₁e⟩
  refine ⟨G, ⟨fun x => ?_, fun x => CStarRing.norm_coe_unitary _⟩, (hGlo x₀.2).trans hg₀c, ?_⟩
  · obtain ⟨O, k', hO, hxO, heq, hs, -⟩ := hloc x
    exact (hs.contMDiffAt (hO.mem_nhds hxO)).congr_of_eventuallyEq
      (eventually_of_mem (hO.mem_nhds hxO) fun y hy => congrArg Subtype.val (heq hy))
  · funext a x
    obtain ⟨O, k', hO, hxO, heq, -, hBe⟩ := hloc x
    exact (hBe x hxO a).trans (gaugeTransform_congr_germ e
      (eventually_of_mem (hO.mem_nhds hxO) fun y hy => congrArg Subtype.val (heq hy).symm) rfl)

/-- **The left tuple determines the connection**: critical connections whose tuples on the first
side are conjugate are gauge equivalent, with the conjugating value at the base point. -/
theorem IsLayerCritical.exists_gaugeTransform_of_leftTuple (hA : C.IsLayerCritical e T s A)
    (hB : C.IsLayerCritical e T s B) (hV : Subgroup.closure (range C.rightWord) = ⊤)
    {τ τ' : PathTransport C.U (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A Subtype.val τ)
    (hτ' : IsFlatTransport e B Subtype.val τ') (c : unitary ℍ[ℝ])
    (hconj : C.leftTuple τ' = fun i => unitaryMatrix c⁻¹ * C.leftTuple τ i * unitaryMatrix c) :
    ∃ G : M → unitary ℍ[ℝ], (fun y => (G y : ℍ[ℝ])) ∈ gaugeGroup M ∧
      G (C.inclusion C.base) = c ∧ B = gaugeTransform e (fun y => (G y : ℍ[ℝ])) A := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hnhds : ∀ x ∈ C.below (1 / 2), C.below (1 / 2) ∈ 𝓝 x := fun x hx =>
    (C.isOpen_below h12).mem_nhds hx
  obtain ⟨ρ, hρ⟩ := exists_isFlatTransport_of_flat (X := ↥(C.below (1 / 2))) (e := e)
    (j := Subtype.val) hA.1 continuous_subtype_val
    fun x => eventually_of_mem (hnhds x x.2) fun y hy => hA.starCurvature_eq_zero_below hy
  obtain ⟨ρ', hρ'⟩ := exists_isFlatTransport_of_flat (X := ↥(C.below (1 / 2))) (e := e)
    (j := Subtype.val) hB.1 continuous_subtype_val
    fun x => eventually_of_mem (hnhds x x.2) fun y hy => hB.starCurvature_eq_zero_below hy
  set ι : C(↥C.U, ↥(C.below (1 / 2))) :=
    ⟨Set.inclusion subset_union_left, continuous_inclusion subset_union_left⟩
  have h1 : τ = ρ.comap ι := hτ.unique hA.1 continuous_subtype_val
    (fun x => eventually_of_mem (hnhds x (Or.inl x.2))
      fun y hy => hA.starCurvature_eq_zero_below hy) (hρ.comap ι)
  have h2 : τ' = ρ'.comap ι := hτ'.unique hB.1 continuous_subtype_val
    (fun x => eventually_of_mem (hnhds x (Or.inl x.2))
      fun y hy => hB.starCurvature_eq_zero_below hy) (hρ'.comap ι)
  set x₁ : ↥C.U := Set.inclusion Set.inter_subset_left (C.inclusion C.base)
  have hhom : (τ'.holonomyHom x₁).comp C.freeLeft.toMonoidHom =
      ((MulAut.conj c⁻¹).toMonoidHom.comp (τ.holonomyHom x₁)).comp C.freeLeft.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun i => unitaryMatrix_injective ?_
    have h := congrFun hconj i
    simp only [leftTuple] at h
    simpa [map_mul] using h
  obtain ⟨G, hG, hGc, hGB⟩ := hA.exists_gaugeTransform hB hV hρ hρ' (x₀ := ι x₁) c fun γ => by
    obtain ⟨z, rfl⟩ := C.surjective_map_below x₁ γ
    have h := congrArg (fun f => f (C.freeLeft.symm z)) hhom
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulEquiv.apply_symm_apply, MulAut.conj_apply, inv_inv] at h
    rw [← holonomyHom_comap ρ' ι, ← holonomyHom_comap ρ ι, ← h1, ← h2]
    exact h
  exact ⟨G, hG, hGc, hGB⟩

end FarTopology.InstantonClosed.Casson.CollarLayers

end

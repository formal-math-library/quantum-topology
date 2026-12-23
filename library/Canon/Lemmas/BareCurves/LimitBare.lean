/-
Limits of maps of Riemann surfaces without constant components.
-/
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.RiemannSurface.OpenMapping

/-!
# Constant components of limits

If no component of the Riemann surfaces `D a` has a small image, then the components of the limit on
which the map is constant can be dropped.

## Main result

* `BareCurves.IsLimit.exists_ne`: a limit without constant components
-/

open Filter Set TopologicalSpace Topology
open scoped Manifold

namespace BareCurves

section Topology

variable {Y V : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]

/-- The points on whose components the map `h` is not constant form an open and closed set. -/
private theorem isClopen_setOf_exists_ne (h : Y → V) :
    IsClopen {y | ∃ z ∈ connectedComponent y, h z ≠ h y} := by
  have h1 {y z : Y} (hz : z ∈ connectedComponent y) (hy : ∃ w ∈ connectedComponent y, h w ≠ h y) :
      ∃ w ∈ connectedComponent z, h w ≠ h z := by
    rw [← connectedComponent_eq hz]
    obtain ⟨w, hw, hwy⟩ := hy
    by_cases h2 : h w = h z
    · exact ⟨y, mem_connectedComponent, h2 ▸ hwy.symm⟩
    · exact ⟨w, hw, h2⟩
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
  · filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with z hz
    exact fun h2 => hy (h1 (by rw [← connectedComponent_eq hz]; exact mem_connectedComponent) h2)
  · filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with z hz
      using h1 hz hy

/-- The map `h` has finitely many values on the other components of a compact space. -/
private theorem finite_image [CompactSpace Y] (h : Y → V) :
    (h '' {y | ∃ z ∈ connectedComponent y, h z ≠ h y}ᶜ).Finite := by
  have : DiscreteTopology (ConnectedComponents Y) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents Y) := finite_of_compact_of_discrete
  refine (finite_range fun c : ConnectedComponents Y => h c.out).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, by_contra fun h1 => hy ⟨_, ?_, h1⟩⟩
  exact ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _)

end Topology

/-- The part of `D` off the image of `Wᶜ` has values near those on the frontier of `W`, if all its
values are near a discrete set and no component of `D` has a small image. -/
private theorem exists_norm_sub_lt {Y D V : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D]
    [NormedAddCommGroup V] {g : D → V} (hg : Continuous g) {ψ : Y → D} {O W : Set Y}
    (hW : IsOpen W) (hWO : Wᶜ ⊆ O) (hψ : InjOn ψ O)
    (hψO : ∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ y) {F F' : Set V} (hF' : F' ⊆ F) {η : ℝ}
    (hη : 0 < η) (hF : ∀ v ∈ F, ∀ w ∈ F, ‖v - w‖ < 6 * η → v = w)
    (h1 : ∀ x ∉ ψ '' Wᶜ, ∃ v ∈ F, ‖g x - v‖ ≤ 2 * η)
    (h2 : ∀ y ∈ frontier W, ∃ v ∈ F', ‖g (ψ y) - v‖ ≤ 2 * η)
    (hD : ∀ x, ∃ y ∈ connectedComponent x, 6 * η ≤ ‖g y - g x‖) {x : D} (hx : x ∉ ψ '' Wᶜ) :
    ∃ v ∈ F', ‖g x - v‖ < 3 * η := by
  have : LocallyConnectedSpace D := ChartedSpace.locallyConnectedSpace ℂ D
  have hψc : ContinuousOn ψ O := fun y hy => (hψO y hy).continuousAt.continuousWithinAt
  have hK : IsOpen (ψ '' Wᶜ)ᶜ :=
    (hW.isClosed_compl.isCompact.image_of_continuousOn (hψc.mono hWO)).isClosed.isOpen_compl
  set C := connectedComponentIn (ψ '' Wᶜ)ᶜ x
  have hCx : x ∈ C := mem_connectedComponentIn hx
  have hCK : C ⊆ (ψ '' Wᶜ)ᶜ := connectedComponentIn_subset _ _
  have hCo : IsOpen C := hK.connectedComponentIn
  obtain ⟨v, hv, hvx⟩ := h1 x hx
  -- the values on the component
  have h3 : C ⊆ {p | ‖g p - v‖ < 3 * η} := by
    have ho (w : V) : IsOpen {p | ‖g p - w‖ < 3 * η} := isOpen_lt (by fun_prop) continuous_const
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho v)
      (isOpen_biUnion fun w (_ : w ∈ F \ {v}) => ho w) (disjoint_left.2 fun p hp hp' => ?_)
      (fun p hp => ?_) ⟨x, hCx, hvx.trans_lt (by linarith)⟩
    · obtain ⟨w, ⟨hw, hwv⟩, hpw⟩ := mem_iUnion₂.1 hp'
      exact hwv (hF w hw v hv ((norm_sub_le_norm_sub_add_norm_sub w (g p) v).trans_lt (by
        rw [norm_sub_rev w]
        exact (add_lt_add hpw hp).trans_eq (by ring))))
    · obtain ⟨w, hw, hpw⟩ := h1 p (hCK hp)
      replace hpw := hpw.trans_lt (by linarith : 2 * η < 3 * η)
      by_cases hwv : w = v
      · exact .inl (hwv ▸ hpw)
      · exact .inr (mem_iUnion₂.2 ⟨w, ⟨hw, hwv⟩, hpw⟩)
  -- it is not a component of `D`
  obtain ⟨z, hz, hzC⟩ : ∃ z ∈ closure C, z ∉ C := by
    by_contra! h4
    obtain ⟨y, hy, hxy⟩ := hD x
    have h5 := h3 (IsClopen.connectedComponent_subset ⟨isClosed_of_closure_subset h4, hCo⟩ hCx hy)
    have h6 := norm_sub_le_norm_sub_add_norm_sub (g y) v (g x)
    rw [norm_sub_rev v] at h6
    linarith [h3 hCx, h5.out]
  -- so it reaches the image of the frontier
  have hzK : z ∈ ψ '' Wᶜ := by
    by_contra hzK
    obtain ⟨p, hp, hpC⟩ := mem_closure_iff.1 hz _ (hK.connectedComponentIn (x := z))
      (mem_connectedComponentIn hzK)
    exact hzC (((connectedComponentIn_eq hpC).trans (connectedComponentIn_eq hp).symm).ge
      (mem_connectedComponentIn hzK))
  obtain ⟨y, hy, rfl⟩ := hzK
  obtain ⟨w, hw, hwy⟩ := h2 y ⟨by_contra fun h4 => by
    have h5 : (closure W)ᶜ ⊆ Wᶜ := compl_subset_compl.2 subset_closure
    obtain ⟨_, ⟨p, hp, rfl⟩, hpC⟩ := mem_closure_iff.1 hz _
      (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
        isClosed_closure.isOpen_compl (fun p hp => (hψO p (hWO (h5 hp))).mdifferentiableWithinAt)
        (hψ.mono (h5.trans hWO))) ⟨y, h4, rfl⟩
    exact hCK hpC ⟨p, h5 hp, rfl⟩, by rwa [hW.interior_eq]⟩
  have h4 : ‖g (ψ y) - v‖ ≤ 3 * η := closure_minimal (fun p hp => (h3 hp).out.le)
    (isClosed_le (f := fun p => ‖g p - v‖) (by fun_prop) continuous_const) hz
  have h5 : v = w := hF v hv w (hF' hw) ((norm_sub_le_norm_sub_add_norm_sub v (g (ψ y)) w).trans_lt
    (by
      rw [norm_sub_rev v]
      linarith))
  exact ⟨v, h5 ▸ hw, h3 hCx⟩

/-- Small numbers separate the points of a finite set. -/
private theorem eventually_eq_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V] {F : Set V}
    (hF : F.Finite) : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ v ∈ F, ∀ w ∈ F, ‖v - w‖ < 6 * η → v = w := by
  refine (eventually_all_finite hF).2 fun v _ => (eventually_all_finite hF).2 fun w _ => ?_
  by_cases h : v = w
  · exact .of_forall fun _ _ => h
  · have h1 : Tendsto (fun η : ℝ => 6 * η) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul (6 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually_lt_const (norm_sub_pos_iff.2 h)] with η h2 h3 using
      absurd h3 h2.not_gt

variable {V : Type*} [NormedAddCommGroup V]

/-- **Constant components** of the limit can be dropped if no component of the surfaces `D a` has a
small image. -/
theorem IsLimit.exists_ne {α : Type*} {l : Filter α} {D : α → Type}
    [∀ a, TopologicalSpace (D a)] [∀ a, ChartedSpace ℂ (D a)] [∀ a, RiemannSurface (D a)]
    {τ : ∀ a, D a → D a} {g : ∀ a, D a → V} (hg : ∀ a, Continuous (g a))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
    {σ : Y → Y} {Q : Finset Y} {h : Y → V} {ψ : ∀ a, Y → D a} (H : IsLimit l τ g σ Q h ψ) {δ : ℝ}
    (hδ : 0 < δ) (hD : ∀ a x, ∃ y ∈ connectedComponent x, δ ≤ ‖g a y - g a x‖) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : ChartedSpace ℂ Y') (_ : RiemannSurface Y')
      (_ : CompactSpace Y') (σ' : Y' → Y') (Q' : Finset Y') (h' : Y' → V) (ψ' : ∀ a, Y' → D a),
      IsLimit l τ g σ' Q' h' ψ' ∧ ∀ y, ∃ z ∈ connectedComponent y, h' z ≠ h' y := by
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
  have hU := isClopen_setOf_exists_ne h
  let U : Opens Y := ⟨{y | ∃ z ∈ connectedComponent y, h z ≠ h y}, hU.isOpen⟩
  have hc : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  have hσ {y : Y} (hy : y ∈ U) : σ y ∈ U := by
    obtain ⟨z, hz, hzy⟩ := hy
    refine ⟨σ z, H.isRealStructure.continuous.image_connectedComponent_subset y ⟨z, hz, rfl⟩, ?_⟩
    rwa [H.apply_apply, H.apply_apply]
  have hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  let Q' : Finset U := Q.preimage Subtype.val Subtype.val_injective.injOn
  have hQ' (y : U) : y ∈ Q' ↔ y.1 ∈ Q := Finset.mem_preimage
  -- neighbourhoods of the finite set
  have hW {W : Set U} (hW : IsOpen W) (hQ : ↑Q' ⊆ W) :
      IsOpen (Subtype.val '' W ∪ (U : Set Y)ᶜ) ∧ ↑Q ⊆ Subtype.val '' W ∪ (U : Set Y)ᶜ := by
    refine ⟨(U.isOpen.isOpenMap_subtype_val W hW).union hU.isClosed.isOpen_compl, fun q hq => ?_⟩
    by_cases hqU : q ∈ U
    · exact .inl ⟨⟨q, hqU⟩, hQ ((hQ' _).2 hq), rfl⟩
    · exact .inr hqU
  have hWc {W : Set U} {y : U} : y.1 ∈ Subtype.val '' W ∪ (U : Set Y)ᶜ ↔ y ∈ W := by
    simp
  refine ⟨U, inferInstance, inferInstance, inferInstance, hc, fun y => ⟨σ y, hσ y.2⟩, Q',
    fun y => h y, fun a y => ψ a y,
    ⟨⟨fun y => Subtype.ext (H.isRealStructure.involutive y),
      (H.isRealStructure.continuous.comp continuous_subtype_val).subtype_mk _,
      fun p => (H.isRealStructure.mdifferentiableAt_conj p.1).comp p (hv p)⟩,
      fun y => by rw [hQ', hQ', H.mem_iff], H.continuous.comp continuous_subtype_val,
      fun y => H.apply_apply y, fun W hWo hQW => ?_, fun W hWo hQW ε hε => ?_⟩, fun y => ?_⟩
  · obtain ⟨h1, h2⟩ := hW hWo hQW
    filter_upwards [H.eventually_embedding _ h1 h2] with a ⟨O, hO, hWO, hψ, hd⟩
    exact ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, fun y hy => hWO (mt hWc.1 hy),
      fun y hy z hz hyz => Subtype.ext (hψ hy hz hyz), fun y hy =>
        ⟨(hd y hy).1.comp y (hv y), (hd y hy).2⟩⟩
  · -- a small neighbourhood, on which `h` has nearly the values at the finite set
    have hF : (h '' (Q ∪ (U : Set Y)ᶜ)).Finite :=
      image_union h _ _ ▸ (Q.finite_toSet.image h).union (finite_image h)
    obtain ⟨η, hFη, hηδ, hηε, hη : 0 < η⟩ := ((eventually_eq_of_norm_sub_lt hF).and
      ((((continuous_const_mul (6 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds |>.eventually_le_const hδ).and
          ((((continuous_const_mul (3 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left
            nhdsWithin_le_nhds |>.eventually_le_const hε).and self_mem_nhdsWithin))).exists
    have hh := H.continuous
    let W₂ : Set U := W ∩ ⋃ q ∈ Q', {y | ‖h y - h q‖ < η}
    have hW₂ : IsOpen W₂ := hWo.inter (isOpen_biUnion fun q _ =>
      isOpen_lt (f := fun y : U => ‖h y - h q‖) (by fun_prop) continuous_const)
    obtain ⟨h1, h2⟩ := hW hW₂ fun q hq => ⟨hQW hq, mem_iUnion₂.2 ⟨q, hq, by simpa⟩⟩
    have hc₂ : closure (Subtype.val '' W₂) ⊆ ⋃ q ∈ Q', {y | ‖h y - h q‖ ≤ η} := by
      refine closure_minimal ?_ (Q'.finite_toSet.isClosed_biUnion fun q _ =>
        isClosed_le (f := fun y => ‖h y - h q‖) (by fun_prop) continuous_const)
      rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨q, hq, hy.out.le⟩
    filter_upwards [H.eventually_embedding _ h1 h2, H.eventually_norm_le _ h1 h2 η hη] with a
      ⟨O, hO, hWO, hψ, hd⟩ ⟨h3, h4⟩
    refine ⟨fun y hy => (h3 y (mt hWc.1 fun h5 => hy h5.1)).trans (by linarith), fun x hx => ?_⟩
    by_cases hx' : x ∈ ψ a '' (Subtype.val '' W₂ ∪ (U : Set Y)ᶜ)ᶜ
    · obtain ⟨y, hy, rfl⟩ := hx'
      have hyU : y ∈ U := by_contra fun h5 => hy (.inr h5)
      exact ⟨⟨y, hyU⟩, by_contra fun h5 => hx ⟨_, h5, rfl⟩, (h3 y hy).trans (by linarith)⟩
    · have h5 (x) (hx : x ∉ ψ a '' (Subtype.val '' W₂ ∪ (U : Set Y)ᶜ)ᶜ) :
          ∃ v ∈ h '' (Q ∪ (U : Set Y)ᶜ), ‖g a x - v‖ ≤ 2 * η := by
        obtain ⟨y, ⟨y, hy, rfl⟩ | hy, hxy⟩ := h4 x hx
        · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
          exact ⟨h q, ⟨q, .inl ((hQ' q).1 hq), rfl⟩,
            (norm_sub_le_norm_sub_add_norm_sub _ (h y) _).trans (by linarith [hyq.out])⟩
        · exact ⟨h y, ⟨y, .inr hy, rfl⟩, hxy.trans (by linarith)⟩
      have h6 (y) (hy : y ∈ frontier (Subtype.val '' W₂ ∪ (U : Set Y)ᶜ)) :
          ∃ v ∈ (fun y : U => h y) '' Q', ‖g a (ψ a y) - v‖ ≤ 2 * η := by
        rw [h1.frontier_eq, closure_union, U.isOpen.isClosed_compl.closure_eq] at hy
        obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (hc₂ (hy.1.resolve_right fun h7 => hy.2 (.inr h7)))
        exact ⟨h q, ⟨q, hq, rfl⟩,
          (norm_sub_le_norm_sub_add_norm_sub _ (h y) _).trans (by linarith [h3 y hy.2, hyq.out])⟩
      obtain ⟨_, ⟨q, hq, rfl⟩, hxq⟩ := exists_norm_sub_lt (hg a) h1 hWO hψ (fun y hy => (hd y hy).1)
        (by
          rintro _ ⟨q, hq, rfl⟩
          exact ⟨q, .inl ((hQ' q).1 hq), rfl⟩) hη hFη h5 h6
        (fun x => (hD a x).imp fun y hy => ⟨hy.1, hηδ.trans hy.2⟩) hx'
      exact ⟨q, hQW hq, hxq.le.trans hηε⟩
  · obtain ⟨z, hz, hzy⟩ := y.2
    have hzU : connectedComponent y.1 ⊆ U := hU.connectedComponent_subset y.2
    exact ⟨⟨z, hzU hz⟩, (isPreconnected_connectedComponent.preimage_of_isOpenMap
      Subtype.val_injective U.isOpen.isOpenMap_subtype_val fun p hp =>
        ⟨⟨p, hzU hp⟩, rfl⟩).subset_connectedComponent mem_connectedComponent hz, hzy⟩

end BareCurves

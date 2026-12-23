/-
A split gives a polyhedral sphere cut transversally by any triangulation of a ball around it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SphereBand

/-!
# A separating sphere cut by a triangulation

When a bicollared sphere of space separates two points of a compact set in its complement, and the
set lies inside a convex polyhedral ball, the sphere theorem in a thin bicollar gives a polyhedral
sphere inside the ball, off the set, which separates them and is a piece of the zero set of a
function affine on the faces of a subdivision of any given triangulation of the ball and zero at
none of its vertices.

## Main results

* `LowDimensionalTopology.Tower.exists_separating_zeroPiece`
-/

open Set Metric Filter Topology Canon Canon.SphereTheorem
open scoped Manifold Pointwise Topology.Homotopy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- When a function on a bicollar is not zero far out and neither of its closed sides is compact,
it has opposite signs on the two ends. -/
theorem exists_end_sign {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
    (EuclideanSpace ℝ (Fin 3))} (hc : IsOpenEmbedding c) {H : range c → ℝ}
    (hH : Continuous H) {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsCompact T) (hTc : T ⊆ range c)
    (hH0 : ∀ w, H w = 0 → (w : (EuclideanSpace ℝ (Fin 3))) ∈ T) (hpos : ¬ IsCompact {w | 0 ≤ H w})
    (hneg : ¬ IsCompact {w | H w ≤ 0}) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ z t, r < t → 0 < s * H ⟨c (z, t), mem_range_self _⟩) ∧
      ∀ z t, t < -r → s * H ⟨c (z, t), mem_range_self _⟩ < 0 := by
  have := Manifold3.simplyConnectedSpace_sphere_prod_real
  have hS2 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  let e : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ ≃ₜ range c := hc.isEmbedding.toHomeomorph
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ z t, r < |t| → H (e (z, t)) ≠ 0 := by
    obtain ⟨r, hr⟩ := ((hc.isInducing.isCompact_preimage' hT hTc).image
      continuous_snd).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max r 0, le_max_right _ _, fun z t ht h0 => ?_⟩
    have h1 := mem_closedBall_zero_iff.1
      (hr (mem_image_of_mem Prod.snd (show (z, t) ∈ c ⁻¹' T from hH0 (e (z, t)) h0)))
    exact ht.not_ge (h1.trans (le_max_left _ _))
  have hconst : ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, r < |t|) →
      (∀ z, ∀ t ∈ I, 0 < H (e (z, t))) ∨ ∀ z, ∀ t ∈ I, H (e (z, t)) < 0 := fun I hI hIr => by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨z, t, ht, h1⟩, z', t', ht', h2⟩ := hcon
    obtain ⟨⟨u, t''⟩, hu, h0⟩ := (isPreconnected_univ.prod hI).intermediate_value
      (show (z, t) ∈ univ ×ˢ I from ⟨trivial, ht⟩) (show (z', t') ∈ univ ×ˢ I from ⟨trivial, ht'⟩)
      (hH.comp e.continuous).continuousOn ⟨h1, h2⟩
    exact hr u t'' (hIr t'' hu.2) h0
  have hmid : IsCompact (univ ×ˢ Icc (-r) r : Set ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ))
      :=
    isCompact_univ.prod isCompact_Icc
  have hcompact : ∀ P : range c → Prop, IsClosed {w | P w} →
      (∀ z t, r < |t| → ¬ P (e (z, t))) → IsCompact {w | P w} := fun P hP hout => by
    refine (hmid.image e.continuous).of_isClosed_subset hP fun w hw => ?_
    refine ⟨e.symm w, ⟨trivial, abs_le.1 (not_lt.1 fun h => ?_)⟩, e.apply_symm_apply w⟩
    have := hout (e.symm w).1 _ h
    rw [Prod.mk.eta, e.apply_symm_apply] at this
    exact this hw
  refine ⟨r, hr0, ?_⟩
  have habs : ∀ t, r < |t| → t ∈ Ioi r ∨ t ∈ Iio (-r) := fun t ht =>
    (lt_abs.1 ht).imp id fun h => show t < -r by linarith
  rcases hconst _ isPreconnected_Ioi (fun t ht => lt_of_lt_of_le ht (le_abs_self t)) with h1 | h1
      <;>
    rcases hconst _ isPreconnected_Iio
      (fun t ht => lt_of_lt_of_le (lt_neg.1 ht) (neg_le_abs t)) with h2 | h2
  · exact absurd (hcompact _ (isClosed_le hH continuous_const) fun z t ht =>
      (habs t ht).elim (fun h => (h1 z t h).not_ge) fun h => (h2 z t h).not_ge) hneg
  · exact ⟨1, .inl rfl, fun z t ht => by rw [one_mul]; exact h1 z t ht,
      fun z t ht => by rw [one_mul]; exact h2 z t ht⟩
  · exact ⟨-1, .inr rfl, fun z t ht => by rw [neg_one_mul, neg_pos]; exact h1 z t ht,
      fun z t ht => by rw [neg_one_mul, neg_lt_zero]; exact h2 z t ht⟩
  · exact absurd (hcompact _ (isClosed_le continuous_const hH) fun z t ht =>
      (habs t ht).elim (fun h => (h1 z t h).not_ge) fun h => (h2 z t h).not_ge) hpos

/-- A component of a set off a sphere, changed inside the bicollar to the positive side of a
function with opposite signs on the two ends, is open and has its frontier in the zero set. -/
theorem exists_side_component {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
    (EuclideanSpace ℝ (Fin 3))} (hc : IsOpenEmbedding c) {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : x ∉ range c)
    (hA : c '' (univ ×ˢ Ioi 0) ⊆ connectedComponentIn (range fun z => c (z, 0))ᶜ x)
    (hA' : Disjoint (c '' (univ ×ˢ Iio 0)) (connectedComponentIn (range fun z => c (z, 0))ᶜ x))
    {H : range c → ℝ} (hH : Continuous H) {r : ℝ} (hr : 0 ≤ r)
    (hpos : ∀ z t, r < t → 0 < H ⟨c (z, t), mem_range_self _⟩)
    (hneg : ∀ z t, t < -r → H ⟨c (z, t), mem_range_self _⟩ < 0) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ x ∈ W ∧
      (∀ p, p ∉ range c → (p ∈ W ↔ p ∈ connectedComponentIn (range fun z => c (z, 0))ᶜ x)) ∧
      (∀ w : range c, (w : (EuclideanSpace ℝ (Fin 3))) ∈ W ↔ 0 < H w) ∧
      ∀ p ∈ closure W, p ∉ W → ∃ w : range c, (w : (EuclideanSpace ℝ (Fin 3))) = p ∧ H w = 0 := by
  set Z := range fun z => c (z, (0 : ℝ))
  set A := connectedComponentIn Zᶜ x
  have hZc : IsCompact Z := isCompact_range (hc.continuous.comp (by fun_prop))
  have hZV : Z ⊆ range c := range_subset_iff.2 fun z => mem_range_self _
  have hAo : IsOpen A := hZc.isClosed.isOpen_compl.connectedComponentIn
  have hKc : IsCompact (c '' (univ ×ˢ Icc (-r) r)) :=
    (isCompact_univ.prod isCompact_Icc).image hc.continuous
  have hKV : c '' (univ ×ˢ Icc (-r) r) ⊆ range c := image_subset_range _ _
  have hopen : ∀ Q : Set (range c), IsOpen Q → IsOpen (Subtype.val '' Q) :=
    hc.isOpen_range.isOpenMap_subtype_val
  let W := A \ range c ∪ Subtype.val '' {w | 0 < H w}
  have hend : ∀ w ∈ range c, w ∉ c '' (univ ×ˢ Icc (-r) r) →
      (w ∈ A ∧ ∃ hw, 0 < H ⟨w, hw⟩) ∨ (w ∉ A ∧ ∃ hw, H ⟨w, hw⟩ < 0) := by
    rintro _ ⟨⟨z, t⟩, rfl⟩ hw
    rcases lt_or_ge r t with h | h
    · exact .inl ⟨hA (mem_image_of_mem c ⟨trivial, hr.trans_lt h⟩), _, hpos z t h⟩
    · have ht : t < -r := lt_of_not_ge fun h' => hw (mem_image_of_mem c ⟨trivial, h', h⟩)
      exact .inr ⟨fun h' => disjoint_left.1 hA'
        (mem_image_of_mem c (mk_mem_prod trivial (ht.trans_le (neg_nonpos.2 hr)))) h', _,
            hneg z t ht⟩
  have hWV : ∀ w : range c, (w : (EuclideanSpace ℝ (Fin 3))) ∈ W ↔ 0 < H w := fun w =>
    ⟨fun h => h.elim (fun h => absurd w.2 h.2) fun ⟨w', hw', he⟩ => Subtype.ext he ▸ hw',
      fun h => .inr ⟨w, h, rfl⟩⟩
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    rcases hp with hp | hp
    · refine mem_of_superset ((hAo.sdiff hKc.isClosed).mem_nhds
        ⟨hp.1, fun hk => hp.2 (hKV hk)⟩) fun v hv => ?_
      by_cases hvV : v ∈ range c
      · rcases hend v hvV hv.2 with ⟨-, hw, h⟩ | ⟨h, -⟩
        exacts [(hWV ⟨v, hw⟩).2 h, absurd hv.1 h]
      · exact .inl ⟨hv.1, hvV⟩
    · exact mem_of_superset
        ((hopen _ (isOpen_lt continuous_const hH)).mem_nhds hp) subset_union_right
  refine ⟨W, hWo, .inl ⟨mem_connectedComponentIn (fun h => hx (hZV h)), hx⟩, fun p hp => ?_, hWV,
    fun p hp hpW => ?_⟩
  · exact ⟨fun h => h.elim (·.1) fun ⟨w, _, he⟩ => absurd (he ▸ w.2) hp, fun h => .inl ⟨h, hp⟩⟩
  by_cases hpV : p ∈ range c
  · refine ⟨⟨p, hpV⟩, rfl, le_antisymm (not_lt.1 fun h => hpW ((hWV _).2 h)) (not_lt.1 fun h => ?_)⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hvW⟩ :=
      mem_closure_iff.1 hp _ (hopen _ (isOpen_lt hH continuous_const)) ⟨_, h, rfl⟩
    exact lt_asymm hw ((hWV w).1 hvW)
  · exfalso
    have hpA : p ∉ closure A := fun h => hpW (.inl
      ⟨mem_connectedComponentIn_of_mem_closure hZc h fun hz => hpV (hZV hz), hpV⟩)
    obtain ⟨v, hv, hvW⟩ := mem_closure_iff.1 hp _
      (isClosed_closure.isOpen_compl.sdiff hKc.isClosed) ⟨hpA, fun hk => hpV (hKV hk)⟩
    rcases hvW with hvW | ⟨w, hw, rfl⟩
    · exact hv.1 (subset_closure hvW.1)
    · rcases hend w w.2 hv.2 with ⟨h, -⟩ | ⟨-, _, h⟩
      exacts [hv.1 (subset_closure h), lt_asymm hw h]

/-- A bounded bicollar which separates two points off it holds a regular level family of
polyhedral spheres each of which separates them. -/
theorem exists_regular_spheres {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
    (EuclideanSpace ℝ (Fin 3))} (hc : IsOpenEmbedding c)
    (hb : Bornology.IsBounded (range c)) {x y : (EuclideanSpace ℝ (Fin 3))} (hx : x ∉ range c)
        (hy : y ∉ range c)
    (hxy : y ∉ connectedComponentIn (range fun z => c (z, 0))ᶜ x) :
    ∃ (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
        (f : (EuclideanSpace ℝ (Fin 3)) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) (η : ℝ),
      R.faces.Finite ∧ R.space ⊆ range c ∧ IsPiecewiseAffineOn f R.space ∧ IsOpen U ∧
      U ⊆ R.space ∧ 0 < η ∧ ∀ δ ∈ Ioo 0 η,
        IsCompact (U ∩ f ⁻¹' {δ}) ∧ SimplyConnectedSpace ↥(U ∩ f ⁻¹' {δ}) ∧
        LocallyPathConnectedSpace ↥(U ∩ f ⁻¹' {δ}) ∧
        ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ frontier W ⊆ U ∩ f ⁻¹'
            {δ} ∧ x ∈ W ∧ y ∉ W ∧
          ∀ z ∈ U ∩ f ⁻¹' {δ}, ∀ᶠ w in 𝓝 z, (w ∈ W ↔ δ < f w) := by
  have hS2 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hS2l : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨d, hd, hdr, hd0, hA, hA'⟩ := exists_turned_bicollar hc hx hy hxy
  obtain ⟨R, f, U, η, Φ, H, hR, hRV, hf, hU, hUR, hη, hΦ, hΦU, hUΦ, hΦi, hH, hH0, hnear, hp, hn⟩ :=
    exists_sphere_band hd (hdr ▸ hb)
  have hseg : ∀ t ∈ Ioo (-η) η, ∀ r ∈ Icc (0 : ℝ) 1, r * t ∈ Ioo (-η) η := fun t ht r hr => by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hr.2).trans_lt (abs_lt.2 ht)
  have hzero : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.2 hη, hη⟩
  have hT : IsCompact (U ∩ f ⁻¹' {0}) := by
    have : U ∩ f ⁻¹' {0} = (fun z => Φ (z, 0)) '' univ := by
      refine Subset.antisymm (fun w hw => ?_) ?_
      · obtain ⟨-, z, hz⟩ := hUΦ w hw.1
        rw [hw.2] at hz
        exact ⟨z, trivial, hz⟩
      · rintro _ ⟨z, -, rfl⟩
        exact hΦU z 0 hzero
    rw [this]
    exact isCompact_univ.image_of_continuousOn
      (hΦ.comp (Continuous.continuousOn (by fun_prop)) fun z _ => ⟨trivial, hzero⟩)
  obtain ⟨r₀, hr₀, s, hs, hspos, hsneg⟩ := exists_end_sign hd hH hT
    (fun w hw => hRV (hUR hw.1)) (fun w h0 => (hH0 w).1 h0) hp hn
  have hs2 : s * s = 1 := by rcases hs with h | h <;> simp [h]
  -- the sign of the function on the band is that of the level
  have hsign : ∀ w : range d, (w : (EuclideanSpace ℝ (Fin 3))) ∈ U → SignType.sign
      (H w) = SignType.sign (f w) := by
    intro w hw
    obtain ⟨hfη, z, hz⟩ := hUΦ w hw
    rcases eq_or_ne (f w) 0 with h0 | h0
    · rw [h0, (hH0 w).2 ⟨hw, h0⟩]
    have hΦd : ∀ r ∈ Icc (0 : ℝ) 1, Φ (z, r * f w) ∈ range d := fun r hr =>
      hRV (hUR (hΦU z _ (hseg _ hfη r hr)).1)
    let Γ : Icc (0 : ℝ) 1 → range d := fun r => ⟨_, hΦd r r.2⟩
    have hΓ : Continuous Γ := (hΦ.comp_continuous (f := fun r : Icc (0 : ℝ) 1 => (z, r.1 * f w))
      (by fun_prop) fun r => ⟨trivial, hseg _ hfη r r.2⟩).subtype_mk _
    obtain ⟨r, hr, hr01⟩ := ((hnear w hw).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    let r' : Icc (0 : ℝ) 1 := ⟨r, hr01.1.le, hr01.2.le⟩
    have h1 := hr (Γ r') z hz rfl
    rw [show f (Γ r' : (EuclideanSpace ℝ (Fin 3))) = r * f w from (hΦU z _ (hseg _ hfη r r'.2)).2,
        sign_mul,
      sign_pos hr01.1, one_mul] at h1
    have hw1 : Γ ⟨1, zero_le_one, le_rfl⟩ = w :=
      Subtype.ext (show Φ (z, 1 * f w) = w by rwa [one_mul])
    rw [← h1, ← hw1]
    have hne : ∀ u ∈ Ici r', H (Γ u) ≠ 0 := fun u hu h' => by
      have h2 := ((hH0 (Γ u)).1 h').2
      rw [(hΦU z _ (hseg _ hfη u u.2)).2] at h2
      exact mul_ne_zero (hr01.1.trans_le hu).ne' h0 h2
    have hpre : IsPreconnected (Ici r') := isPreconnected_Ici
    by_contra hdiff
    obtain ⟨u, hu, hu0⟩ : (0 : ℝ) ∈ (H ∘ Γ) '' Ici r' := by
      have ha := hne r' self_mem_Ici
      have hb := hne ⟨1, zero_le_one, le_rfl⟩ hr01.2.le
      rcases ha.lt_or_gt with h1 | h1 <;> rcases hb.lt_or_gt with h2 | h2
      · simp [sign_neg h1, sign_neg h2] at hdiff
      · exact hpre.intermediate_value self_mem_Ici
          (show (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ _
          from hr01.2.le) (hH.comp hΓ).continuousOn ⟨h1.le, h2.le⟩
      · exact hpre.intermediate_value (show (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ _
          from hr01.2.le) self_mem_Ici (hH.comp hΓ).continuousOn ⟨h2.le, h1.le⟩
      · simp [sign_pos h1, sign_pos h2] at hdiff
    exact hne u hu hu0
  have hZ : (range fun z => d (z, (0 : ℝ))) = range fun z => c (z, (0 : ℝ)) :=
    congrArg range (funext hd0)
  rw [← hZ] at hA hA'
  obtain ⟨W₀, hW₀, hxW₀, hout, hWH, hfr⟩ := exists_side_component hd (hdr ▸ hx) hA hA'
    (H := fun w => s * H w) (continuous_const.mul hH) hr₀ hspos hsneg
  have hWU : ∀ w ∈ U, (w ∈ W₀ ↔ 0 < s * f w) := fun w hw => by
    rw [hWH ⟨w, hRV (hUR hw)⟩, ← sign_eq_one_iff, sign_mul, hsign _ hw, ← sign_mul, sign_eq_one_iff]
  have hfc : ContinuousOn (fun w => s * f w) U := (continuousOn_const.mul hf.1).mono hUR
  refine ⟨R, fun w => s * f w, U, η, hR, hdr ▸ hRV, ?_, hU, hUR, hη, fun δ hδ => ?_⟩
  · exact (isPiecewiseAffineOn_continuousAffineMap (s • ContinuousAffineMap.id ℝ ℝ) univ).comp hf
      (mapsTo_univ _ _)
  have hst : ∀ t : ℝ, s * (s * t) = t := fun t => by rw [← mul_assoc, hs2, one_mul]
  have hIoo : ∀ t ∈ Icc 0 δ, s * t ∈ Ioo (-η) η := fun t ht => by
    have : t < η := ht.2.trans_lt hδ.2
    rcases hs with rfl | rfl <;> simp only [mem_Ioo] <;> constructor <;> linarith [ht.1]
  have hparam : ∀ w ∈ U, ∃ z, Φ (z, s * (s * f w)) = w := fun w hw => by
    rw [hst]
    exact (hUΦ w hw).2
  let C := U ∩ (fun w => s * f w) ⁻¹' Icc 0 δ
  have hΦC : ContinuousOn (fun zt : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ => Φ
      (zt.1, s * zt.2)) (univ ×ˢ Icc 0 δ) :=
    hΦ.comp (Continuous.continuousOn (by fun_prop)) fun zt hzt => ⟨trivial, hIoo _ hzt.2⟩
  have hCc : IsCompact C := by
    have : C = (fun zt : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ => Φ (zt.1, s * zt.2)) ''
        (univ ×ˢ Icc 0 δ) := by
      refine Subset.antisymm (fun w hw => ?_) ?_
      · obtain ⟨z, hz⟩ := hparam w hw.1
        exact ⟨(z, s * f w), ⟨trivial, hw.2⟩, hz⟩
      · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
        obtain ⟨h1, h2⟩ := hΦU z _ (hIoo t ht)
        refine ⟨h1, ?_⟩
        rw [mem_preimage, h2, hst]
        exact ht
    rw [this]
    exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hΦC
  let D := U ∩ (fun w => s * f w) ⁻¹' {δ}
  have hδI : δ ∈ Icc 0 δ := right_mem_Icc.2 hδ.1.le
  let lift : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      D := fun z => ⟨Φ (z, s * δ), (hΦU z _ (hIoo δ hδI)).1,
    show s * f _ = δ by rw [(hΦU z _ (hIoo δ hδI)).2, hst]⟩
  have hliftc : Continuous lift :=
    (hΦC.comp_continuous (f := fun z : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => (z, δ))
        (by fun_prop) fun z =>
      ⟨trivial, hδI⟩).subtype_mk _
  have hliftb : Function.Bijective lift :=
    ⟨fun a b hab => hΦi a b _ (hIoo δ hδI) (congrArg Subtype.val hab), fun w => by
      obtain ⟨z, hz⟩ := hparam w w.2.1
      exact ⟨z, Subtype.ext (by rwa [show s * f w = δ from w.2.2] at hz)⟩⟩
  let hom : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ D := hliftc.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective lift hliftb)
  refine ⟨isCompact_iff_compactSpace.2 hom.compactSpace,
    hom.symm.toHomotopyEquiv.simplyConnectedSpace,
    hom.symm.isOpenEmbedding.locallyPathConnectedSpace, W₀ \ C, hW₀.sdiff hCc.isClosed,
    fun p hp => ?_, ⟨hxW₀, fun h => hx (hdr ▸ hRV (hUR h.1))⟩, fun h => hxy ?_, fun z hz => ?_⟩
  · rw [(hW₀.sdiff hCc.isClosed).frontier_eq] at hp
    by_cases hpW : p ∈ W₀
    · have hpC : p ∈ C := by_contra fun h => hp.2 ⟨hpW, h⟩
      refine ⟨hpC.1, by_contra fun hne => ?_⟩
      obtain ⟨v, hv, hvW⟩ := mem_closure_iff.1 hp.1 _
        (hfc.isOpen_inter_preimage hU (isOpen_Ioo (a := (0 : ℝ)) (b := δ)))
        ⟨hpC.1, (hWU p hpC.1).1 hpW, lt_of_le_of_ne hpC.2.2 hne⟩
      exact hvW.2 ⟨hv.1, hv.2.1.le, hv.2.2.le⟩
    · exfalso
      obtain ⟨w, rfl, hw0⟩ := hfr p (closure_mono sdiff_subset hp.1) hpW
      obtain ⟨hwU, hf0⟩ := (hH0 w).1
        ((mul_eq_zero.1 hw0).resolve_left (left_ne_zero_of_mul_eq_one hs2))
      obtain ⟨v, hv, hvW⟩ := mem_closure_iff.1 hp.1 _
        (hfc.isOpen_inter_preimage hU (isOpen_Iio (a := δ)))
        ⟨hwU, show s * f w < δ by rw [hf0, mul_zero]; exact hδ.1⟩
      exact hvW.2 ⟨hv.1, ((hWU v hv.1).1 hvW.1).le, le_of_lt hv.2⟩
  · exact hZ ▸ (hout y (hdr ▸ hy)).1 h.1
  · filter_upwards [(hfc.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))).mem_nhds
      ⟨hz.1, show (0 : ℝ) < s * f z by rw [show s * f z = δ from hz.2]; exact hδ.1⟩] with w hw
    exact ⟨fun h => lt_of_not_ge fun hle => h.2 ⟨hw.1, le_of_lt hw.2, hle⟩,
      fun h => ⟨(hWU w hw.1).2 hw.2, fun hC => h.not_ge hC.2.2⟩⟩

/-- Two points of a compact set inside a triangulated convex ball which a bicollared sphere off
the set separates are separated by a polyhedral sphere inside the ball and off the set that is a
piece of the zero set of a function affine on the faces of a subdivision, zero at no vertex. -/
theorem exists_separating_zeroPiece {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
    (hK : K.faces.Finite)
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : K.space = B) (hBc : Convex ℝ B) (hBk : IsCompact B)
        {L : Set (EuclideanSpace ℝ (Fin 3))}
    (hL : IsCompact L) (hLB : L ⊆ interior B) {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
        (EuclideanSpace ℝ (Fin 3))} (hc : IsOpenEmbedding c)
    (hcL : ∀ y, c (y, 0) ∉ L) {x y : (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : y ∉ connectedComponentIn (range fun z => c (z, 0))ᶜ x) :
    ∃ (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
        (h : (EuclideanSpace ℝ (Fin 3)) → ℝ) (D W : Set (EuclideanSpace ℝ (Fin 3))),
      IsSubdivision K' K ∧ IsZeroPiece K' h D ∧ SimplyConnectedSpace D ∧
      LocallyPathConnectedSpace D ∧ D ⊆ interior B ∧ Disjoint D L ∧ IsOpen W ∧ frontier W ⊆ D ∧
      x ∈ W ∧ y ∉ W ∧ ∀ z ∈ D, ∀ᶠ w in 𝓝 z, (w ∈ W ↔ 0 < vertexMap K' h w) := by
  classical
  obtain ⟨φ, hφ, hφB, hφL⟩ := exists_squeeze_into_ball hBc hBk hL hLB ⟨x, hx⟩
  -- a thin bicollar off the set
  have hφc : ∀ z, φ (c (z, 0)) ∉ L := fun z hz =>
    hcL z (hφ.injective (hφL hz) ▸ hz)
  obtain ⟨ε, hε, hεL⟩ : ∃ ε > 0, ∀ z : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ∀ t ∈ Icc
      (-ε) ε, φ (c (z, t)) ∉ L := by
    have hopen : IsOpen ((fun zt => φ (c zt)) ⁻¹' Lᶜ) :=
      hL.isClosed.isOpen_compl.preimage (hφ.continuous.comp hc.continuous)
    obtain ⟨O, T, -, hT, hO, hT0, hsub⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : ℝ))) hopen (fun zt ⟨_, ht⟩ => by
        rw [mem_singleton_iff] at ht
        rw [← Prod.mk.eta (p := zt), ht]
        exact hφc zt.1)
    obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hT 0 (hT0 rfl)
    refine ⟨ε / 2, half_pos hε, fun z t ht => hsub ⟨hO trivial, hεT ?_⟩⟩
    rw [mem_ball, Real.dist_0_eq_abs]
    exact (abs_le.2 ⟨ht.1, ht.2⟩).trans_lt (half_lt_self hε)
  let κ : ℝ → ℝ := fun t => ε * (t / (1 + |t|))
  have hden : ∀ t : ℝ, 0 < 1 + |t| := fun t => by positivity
  have hκc : Continuous κ := continuous_const.mul
    (continuous_id.div (by fun_prop) fun t => (hden t).ne')
  have hκi : Function.Injective κ := fun a b hab => by
    have h1 : a / (1 + |a|) = b / (1 + |b|) := mul_left_cancel₀ hε.ne' hab
    rw [div_eq_div_iff (hden a).ne' (hden b).ne'] at h1
    rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases abs_cases b with ⟨hb, hb'⟩ |
        ⟨hb, hb'⟩ <;>
      rw [ha, hb] at h1 <;> nlinarith
  have hκb : ∀ t, κ t ∈ Icc (-ε) ε := fun t => by
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos hε, abs_div, abs_of_pos (hden t)]
    exact mul_le_of_le_one_right hε.le ((div_le_one (hden t)).2 (by linarith))
  have hκ : IsOpenEmbedding κ := .of_continuous_injective_isOpenMap hκc hκi fun O hO => by
    exact isOpen_image_of_continuousOn_injOn hO hκc.continuousOn hκi.injOn
  let c₁ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun zt =>
      φ (c (zt.1, κ zt.2))
  have hc₁ : IsOpenEmbedding c₁ :=
    hφ.comp (hc.comp (IsOpenEmbedding.id.prodMap hκ))
  have hc₁0 : (fun z => c₁ (z, 0)) = φ ∘ fun z => c (z, 0) := by
    funext z
    simp [c₁, κ]
  have hc₁L : Disjoint (range c₁) L := disjoint_left.2 fun p ⟨zt, hzt⟩ hp =>
    hεL zt.1 _ (hκb zt.2) (by
      show c₁ zt ∈ L
      rw [hzt]
      exact hp)
  have hc₁B : range c₁ ⊆ interior B := range_subset_iff.2 fun zt => hφB _
  have hS0 : IsCompact (range fun z => c (z, 0)) :=
    isCompact_range (hc.continuous.comp (by fun_prop))
  have hnotS : ∀ p ∈ L, p ∉ range fun z => c (z, 0) := fun p hp ⟨z, (hz : c (z, 0) = p)⟩ =>
    hcL z (hz.symm ▸ hp)
  obtain ⟨R, f, U, η, hR, hRV, hf, hU, hUR, hη, hlev⟩ := exists_regular_spheres hc₁
    (hBk.isBounded.subset (hc₁B.trans interior_subset))
    (fun h => disjoint_left.1 hc₁L h hx) (fun h => disjoint_left.1 hc₁L h hy) (by
      rw [hc₁0, range_comp]
      exact notMem_connectedComponentIn_image hφ hS0 (hφL hx) (hφL hy) (hnotS x hx) (hnotS y hy)
        hxy)
  obtain ⟨R', hR', hRsub, haff⟩ := exists_subdivision_affineOn hR hf
  obtain ⟨K', hK', hKsub, -, hfull⟩ := exists_subdivision hK ∅ (S := R'.faces) hR'
  obtain ⟨δ, hδ, hδv⟩ := ((Ioo_infinite (lt_min hη one_pos)).sdiff
    ((hK'.biUnion fun s _ => s.finite_toSet).image f)).nonempty
  have hδη : δ ∈ Ioo 0 η := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  let h : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun v => if v ∈ R.space ∧ f v ≠ δ then f v - δ else 1
  have hh : ∀ v, h v ≠ 0 := fun v => by
    simp only [h]
    split_ifs with hv
    exacts [sub_ne_zero.2 hv.2, one_ne_zero]
  -- on the polyhedron the function is the given one
  have heq : ∀ z ∈ R.space, z ∈ K'.space ∧ vertexMap K' h z = f z - δ := fun z hz => by
    have hzK : z ∈ K'.space := by
      rw [hKsub.space_eq, hB]
      exact interior_subset (hc₁B (hRV hz))
    obtain ⟨s, hs, hzs⟩ := exists_face_mem_openFace K' hzK
    rw [← hRsub.space_eq] at hz
    obtain ⟨t, ht, hzt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
    have hst : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ
        (t : Set (EuclideanSpace ℝ (Fin 3))) := by
      have := hfull {t} (singleton_subset_iff.2 ht) s hs (.inr ⟨z, hzs, by simpa using hzt⟩)
      simpa using this
    obtain ⟨a, ha⟩ := haff t ht
    obtain ⟨b, hb⟩ : ∃ b : (EuclideanSpace ℝ (Fin 3)) →ᴬ[ℝ] ℝ, b = a - ContinuousAffineMap.const ℝ
        (EuclideanSpace ℝ (Fin 3)) δ := ⟨_, rfl⟩
    have hv : ∀ v ∈ s, b v = h v := fun v hv => by
      have hvt := hst (subset_convexHull ℝ _ (Finset.mem_coe.2 hv))
      have hvR : v ∈ R.space := hRsub.space_eq ▸ R'.convexHull_subset_space ht hvt
      have hne : f v ≠ δ := fun he => hδv ⟨v, mem_biUnion hs (Finset.mem_coe.2 hv), he⟩
      simp [h, hb, hvR, hne, ← ha hvt]
    refine ⟨hzK, ?_⟩
    rw [vertexMap_eq_affine hs (openFace_subset_convexHull s hzs) hv, hb]
    simp [← ha hzt]
  obtain ⟨hDc, hDs, hDl, W, hW, hWf, hxW, hyW, hWev⟩ := hlev δ hδη
  have hDeq : U ∩ f ⁻¹' {δ} = U ∩ {z | z ∈ K'.space ∧ vertexMap K' h z = 0} := by
    ext z
    refine and_congr_right fun hz => ?_
    obtain ⟨h1, h2⟩ := heq z (hUR hz)
    simp [h1, h2, sub_eq_zero]
  refine ⟨K', h, _, W, hKsub, ⟨hK', hh, hDc, U, hU, hDeq⟩, hDs, hDl,
    fun z hz => hc₁B (hRV (hUR hz.1)), hc₁L.mono_left fun z hz => hRV (hUR hz.1), hW, hWf, hxW,
    hyW, fun z hz => ?_⟩
  filter_upwards [hWev z hz, hU.mem_nhds hz.1] with w hw hwU
  rw [hw, (heq w (hUR hwU)).2, sub_pos]

end LowDimensionalTopology.Tower

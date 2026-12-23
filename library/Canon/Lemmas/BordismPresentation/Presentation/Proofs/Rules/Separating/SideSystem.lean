/-
A system on a side of a separating curve gives the twists of that side.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.BandThrough
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Sides
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Twists

/-!
# A system on a side

Let curves in the part of the surface below a capped side form a Humphries system of its genus,
let `y` cross the second once and miss the rest of the chain, and let `y` and the first curve
separate the curve cut along from the third.  If the twists about all of these are in a subgroup,
the side has the twists of a system.

## Main results

* `BordismPresentation.Separating.nonempty_sideTwists`.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology Manifold ContDiff
open Surface (humphriesIndices humphriesMeets)
open Canon.Band renaming twistClass → bandClass

namespace BordismPresentation.Separating

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  {C : γ.CutAndCap} {p : C.surface.carrier}

/-- A curve below the component, read on the component. -/
theorem exists_curve_side (δ : SimpleClosedCurve (𝓡 2) S.carrier) (hδ : δ.range ⊆ sideSet C p) :
    ∃ δ' : SimpleClosedCurve (𝓡 2) (side C p).carrier, ∀ t, incl C p (δ' t) = C.toFun (δ t) := by
  obtain ⟨δ₁, hδ₁, -⟩ := C.exists_curve_toFun δ fun x hx => (hδ hx).1
  let f : ℝ → (side C p).carrier := fun t => ⟨δ₁ t, by rw [hδ₁]; exact (hδ ⟨t, rfl⟩).2⟩
  have hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 δ₁.contMDiff_toFun
  refine ⟨⟨f, hf, fun t => Subtype.ext (δ₁.periodic t),
    fun s t h => δ₁.injective_mod s t (congrArg Subtype.val h), fun t h => δ₁.immersion t ?_⟩, hδ₁⟩
  rw [show δ₁.toFun = Subtype.val ∘ f from rfl, mfderiv_comp t
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact (congrArg (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : component C p → C.surface.carrier) (f t))
    h).trans (map_zero _)

variable {δ ε : SimpleClosedCurve (𝓡 2) S.carrier}
  {δ' ε' : SimpleClosedCurve (𝓡 2) (side C p).carrier}

/-- The range of a curve read on the component. -/
theorem incl_image_range (h : ∀ t, incl C p (δ' t) = C.toFun (δ t)) :
    incl C p '' δ'.range = C.toFun '' δ.range := by
  show incl C p '' range δ'.toFun = C.toFun '' range δ.toFun
  rw [← range_comp, ← range_comp]
  exact congrArg range (funext h)

/-- The range of a curve read back. -/
theorem invFun_image_range (hδ : δ.range ⊆ sideSet C p)
    (h : ∀ t, incl C p (δ' t) = C.toFun (δ t)) :
    C.invFun '' (incl C p '' δ'.range) = δ.range := by
  rw [incl_image_range h]
  exact (C.leftInvOn.mono fun x hx => (hδ hx).1).image_image

/-- A point of the component off a curve. -/
theorem notMem_range_of_centre (hpc : p ∈ C.centres) (hδ : δ.range ⊆ sideSet C p)
    (h : ∀ t, incl C p (δ' t) = C.toFun (δ t)) : sidePoint C p ∉ δ'.range := fun hp => by
  obtain ⟨x, hx, hxp⟩ : p ∈ C.toFun '' δ.range := incl_image_range h ▸ ⟨_, hp, rfl⟩
  exact toFun_ne (hδ hx).1 hpc hxp

/-- Transversality is kept on the component. -/
theorem isTransverse_side (ht : δ.IsTransverse ε) (hδ : δ.range ⊆ sideSet C p)
    (hε : ε.range ⊆ sideSet C p) (h : ∀ t, incl C p (δ' t) = C.toFun (δ t))
    (h' : ∀ t, incl C p (ε' t) = C.toFun (ε t)) : δ'.IsTransverse ε' := by
  obtain ⟨δ₁, hδ₁, -⟩ := C.exists_curve_toFun δ fun x hx => (hδ hx).1
  obtain ⟨ε₁, hε₁, -⟩ := C.exists_curve_toFun ε fun x hx => (hε hx).1
  have ht₁ := SimpleClosedCurve.CutAndCap.isTransverse_toFun ht (fun x hx => (hδ hx).1)
    (fun x hx => (hε hx).1) hδ₁ hε₁
  have hvel : ∀ {κ : SimpleClosedCurve (𝓡 2) (side C p).carrier}
      {κ₁ : SimpleClosedCurve (𝓡 2) C.surface.carrier}, (∀ t, κ₁ t = incl C p (κ t)) → ∀ t,
      κ₁.velocity t = mfderiv (𝓡 2) (𝓡 2)
        (Subtype.val : component C p → C.surface.carrier) (κ t) (κ.velocity t) :=
    fun {κ κ₁} hκ t => by
      have hcomp := mfderiv_comp (I' := 𝓡 2)
        (g := (Subtype.val : component C p → C.surface.carrier)) (f := κ.toFun) t
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (κ.contMDiff_toFun.mdifferentiableAt (by simp))
      rw [SimpleClosedCurve.velocity, show κ₁.toFun = Subtype.val ∘ κ.toFun from funext hκ]
      exact congrArg (fun L => L (1 : ℝ)) hcomp
  intro s t hst
  have he : δ₁ s = ε₁ t := by rw [hδ₁, hε₁, ← h, ← h', hst]
  have htop := ht₁ s t he
  rw [hvel (fun t => (hδ₁ t).trans (h t).symm), hvel (fun t => (hε₁ t).trans (h' t).symm),
    show ε' t = δ' s from hst.symm] at htop
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (Subtype.val : component C p → C.surface.carrier) (δ' s)
  change Submodule.span ℝ {D (δ'.velocity s), D (ε'.velocity t)} = ⊤ at htop
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image] at htop
  have hinj : Injective (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (ManifoldOrientation.bijective_differential_val (component C p) (δ' s)).1
  exact Submodule.map_injective_of_injective hinj (htop.trans ((Submodule.map_top _).trans
    (LinearMap.range_eq_top.2
      (ManifoldOrientation.bijective_differential_val (component C p) (δ' s)).2)).symm)

/-- The common points of curves read on the component. -/
theorem ncard_inter_side (hδ : δ.range ⊆ sideSet C p) (hε : ε.range ⊆ sideSet C p)
    (h : ∀ t, incl C p (δ' t) = C.toFun (δ t)) (h' : ∀ t, incl C p (ε' t) = C.toFun (ε t)) :
    (δ'.range ∩ ε'.range).ncard = (δ.range ∩ ε.range).ncard := by
  rw [← ncard_image_of_injective _ (injective_incl (C := C) (p := p)),
    image_inter injective_incl, incl_image_range h, incl_image_range h',
    SimpleClosedCurve.CutAndCap.ncard_inter_image_toFun (fun x hx => (hδ hx).1)
      fun x hx => (hε hx).1]

/-- Disjoint curves read on the component. -/
theorem disjoint_side (hd : Disjoint δ.range ε.range) (hδ : δ.range ⊆ sideSet C p)
    (hε : ε.range ⊆ sideSet C p) (h : ∀ t, incl C p (δ' t) = C.toFun (δ t))
    (h' : ∀ t, incl C p (ε' t) = C.toFun (ε t)) : Disjoint δ'.range ε'.range := by
  rw [Set.disjoint_iff_inter_eq_empty, ← image_eq_empty (f := incl C p),
    image_inter injective_incl, incl_image_range h, incl_image_range h',
    ← C.leftInvOn.injOn.image_inter (fun x hx => (hδ hx).1) fun x hx => (hε hx).1,
    hd.inter_eq, image_empty]

/-- **The twists of a side.** -/
theorem nonempty_sideTwists {H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier))}
    {a : ℕ} (ha : 1 ≤ a) (hT : IsSurfaceOfType a 0 (side C p).carrier) (hpc : p ∈ C.centres)
    (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}
    (hc : ∀ i ∈ humphriesIndices a, (c i).range ⊆ sideSet C p)
    (hmeets : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    {y : SimpleClosedCurve (𝓡 2) S.carrier} (hy : y.range ⊆ sideSet C p)
    (hyt : y.IsTransverse (c 2)) (hy1 : (y.range ∩ (c 2).range).ncard = 1)
    (hyd : ∀ i, 1 ≤ i → i ≤ 2 * a → i ≠ 2 → Disjoint y.range (c i).range)
    (hcH : ∀ i ∈ humphriesIndices a, ∀ (b : ℝ × ℝ → S.carrier) (hb : IsAnnularBand (𝓡 2) b),
      range (fun x : ℝ => b (x, 0)) = (c i).range → bandClass S.orientation hb 1 ∈ H)
    (hyH : ∀ (b : ℝ × ℝ → S.carrier) (hb : IsAnnularBand (𝓡 2) b),
      range (fun x : ℝ => b (x, 0)) = y.range → bandClass S.orientation hb 1 ∈ H)
    (hsepW : 2 ≤ a → ∀ W : Set S.carrier, IsPreconnected W → (W ∩ γ.range).Nonempty →
      (W ∩ (c 3).range).Nonempty → (W ∩ ((c 1).range ∪ y.range)).Nonempty) :
    Nonempty (SideTwists C H p) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hidx : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → i ∈ humphriesIndices (n + 1) := fun i h1 h2 => by
    unfold humphriesIndices; split <;> simp <;> omega
  have hex : ∀ i, ∃ δ : SimpleClosedCurve (𝓡 2) (side C p).carrier, i ∈ humphriesIndices (n + 1) →
      ∀ t, incl C p (δ t) = C.toFun (c i t) := fun i => by
    by_cases hi : i ∈ humphriesIndices (n + 1)
    · exact (exists_curve_side (c i) (hc i hi)).imp fun _ h _ => h
    · exact ⟨(exists_curve_side y hy).choose, fun h => absurd h hi⟩
  choose d hd using hex
  obtain ⟨y', hy'⟩ := exists_curve_side y hy
  have hmeets' : ∀ i ∈ humphriesIndices (n + 1), ∀ j ∈ humphriesIndices (n + 1),
      humphriesMeets i j → (d i).IsTransverse (d j) ∧ ((d i).range ∩ (d j).range).ncard = 1 :=
    fun i hi j hj h => ⟨isTransverse_side (hmeets i hi j hj h).1 (hc i hi) (hc j hj) (hd i hi)
      (hd j hj), (ncard_inter_side (hc i hi) (hc j hj) (hd i hi) (hd j hj)).trans
        (hmeets i hi j hj h).2⟩
  have hdisj' : ∀ i ∈ humphriesIndices (n + 1), ∀ j ∈ humphriesIndices (n + 1), i ≠ j →
      ¬ humphriesMeets i j → Disjoint (d i).range (d j).range := fun i hi j hj hne h =>
    disjoint_side (hdisj i hi j hj hne h) (hc i hi) (hc j hj) (hd i hi) (hd j hj)
  have hchain : IsTransverseChain d (2 * (n + 1)) :=
    ⟨fun i h1 h2 => (hmeets' i (hidx i h1 (by omega)) (i + 1) (hidx _ (by omega) h2)
        (.inl ⟨h1, rfl⟩)).1,
      fun i h1 h2 => (hmeets' i (hidx i h1 (by omega)) (i + 1) (hidx _ (by omega) h2)
        (.inl ⟨h1, rfl⟩)).2,
      fun i j h1 h2 h3 => hdisj' i (hidx i h1 (by omega)) j (hidx j (by omega) h3) (by omega)
        (by unfold humphriesMeets; omega)⟩
  have h2 : 2 ∈ humphriesIndices (n + 1) := hidx 2 (by omega) (by omega)
  have hcard : homTwoCard (side C p).carrier = 2 ^ (2 * (n + 1)) := by
    obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType (side C p) hT
    exact (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface (n + 1))
  have hout : 1 ≤ n →
      Disjoint (connectedComponentIn ((d 1).range ∪ y'.range)ᶜ (sidePoint C p)) (d 3).range := by
    intro hn
    have h1 := hidx 1 le_rfl (by omega)
    have h3 := hidx 3 (by omega) (by omega)
    set W := connectedComponentIn ((d 1).range ∪ y'.range)ᶜ (sidePoint C p)
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
    have hWo : IsOpen W :=
      ((d 1).isCompact_range.isClosed.union y'.isCompact_range.isClosed).isOpen_compl
        |>.connectedComponentIn
    have hpW : sidePoint C p ∈ W := mem_connectedComponentIn fun h => h.elim
      (notMem_range_of_centre hpc (hc 1 h1) (hd 1 h1)) (notMem_range_of_centre hpc hy hy')
    refine disjoint_left.2 fun z hz hz3 => ?_
    have hW := isPreconnected_open_diff_finite hWo isPreconnected_connectedComponentIn
      (finite_singleton (sidePoint C p))
    set W' := (C.invFun ∘ incl C p) '' (W \ {sidePoint C p}) with hW'
    have hW'c : IsPreconnected W' := hW.image _ (C.contMDiffOn_invFun.continuousOn.comp
      (incl C p).continuous.continuousOn fun w hw => incl_notMem_centres hp hw.2)
    have hback : ∀ {κ : SimpleClosedCurve (𝓡 2) S.carrier}
        {κ' : SimpleClosedCurve (𝓡 2) (side C p).carrier}, κ.range ⊆ sideSet C p →
        (∀ t, incl C p (κ' t) = C.toFun (κ t)) → ∀ w ∈ W \ {sidePoint C p},
        C.invFun (incl C p w) ∈ κ.range → w ∈ κ'.range := fun {κ κ'} hκ h w hw hm => by
      have : incl C p w ∈ incl C p '' κ'.range := by
        rw [incl_image_range h]
        exact ⟨_, hm, C.rightInvOn (incl_notMem_centres hp hw.2)⟩
      exact injective_incl.mem_set_image.1 this
    have hmiss : ∀ x ∈ W', x ∉ (c 1).range ∪ y.range := by
      rintro _ ⟨w, hw, rfl⟩ (h | h)
      · exact connectedComponentIn_subset _ _ hw.1 (.inl (hback (hc 1 h1) (hd 1 h1) w hw h))
      · exact connectedComponentIn_subset _ _ hw.1 (.inr (hback hy hy' w hw h))
    -- the curve cut along is next to the part below
    have hcl : γ 0 ∈ closure W' := by
      obtain ⟨δ, σ, hσ, hδl, hδi, hδ0, hδband⟩ := C.exists_disc hpc
      have hlim : Tendsto (fun r : ℝ => C.band (0, σ * r)) (𝓝[>] 0) (𝓝 (γ 0)) :=
        ((C.isAnnularBand_band.contMDiff.continuous.comp (continuous_const.prodMk
          (continuous_const.mul continuous_id))).tendsto' (0 : ℝ) (γ 0) (by
            simp [C.band_core])).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), δ (turnPolar (0, r)) ∈ incl C p '' W := by
        refine (((hδl.contMDiff.continuous.comp (by unfold turnPolar; fun_prop :
          Continuous fun r : ℝ => turnPolar (0, r))).tendsto' 0 p (by
            rw [comp_apply, show turnPolar ((0 : ℝ), (0 : ℝ)) = 0 from
              norm_eq_zero.1 (by simp [norm_turnPolar]), hδ0])).mono_left
            nhdsWithin_le_nhds).eventually_mem ?_
        exact ((component C p).isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hWo).mem_nhds
          ⟨_, hpW, rfl⟩
      filter_upwards [hnear, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
      obtain ⟨w, hw, hwe⟩ := hr
      have hoff : C.band (0, σ * r) ∉ γ.range := fun ⟨t, ht⟩ => by
        have := (C.isAnnularBand_band.injective_mod (t, 0) (0, σ * r)
          ((C.band_core t).trans ht)).1
        rcases mul_eq_zero.1 this.symm with h | h
        · exact hσ h
        · exact hr0.ne' h
      refine ⟨w, ⟨hw, fun h => ?_⟩, ?_⟩
      · have hwp : δ (turnPolar (0, r)) = δ 0 := by
          rw [← hwe, mem_singleton_iff.1 h, hδ0]
          rfl
        simpa [norm_turnPolar, hr0.ne'] using congrArg (‖·‖) (hδi hwp)
      · rw [comp_apply, hwe, ← hδband 0 r hr0, C.leftInvOn hoff]
    have hz' : z ≠ sidePoint C p := fun h =>
      notMem_range_of_centre hpc (hc 3 h3) (hd 3 h3) (h ▸ hz3)
    have hmeet := hsepW (by omega) (insert (γ 0) W')
      (hW'c.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure))
      ⟨γ 0, mem_insert _ _, 0, rfl⟩
      ⟨C.invFun (incl C p z), mem_insert_of_mem _ ⟨z, ⟨hz, hz'⟩, rfl⟩,
        invFun_image_range (hc 3 h3) (hd 3 h3) ▸ ⟨_, ⟨z, hz3, rfl⟩, rfl⟩⟩
    obtain ⟨x, hx, hxu⟩ := hmeet
    rcases hx with rfl | hx
    · exact hxu.elim (fun h => (hc 1 h1 h).1 ⟨0, rfl⟩) fun h => (hy h).1 ⟨0, rfl⟩
    · exact hmiss x hx hxu
  obtain ⟨e, he, he0, hup, hlow, ⟨q, hqe, hqd⟩, r, v, hv⟩ := exists_band_through_point hcard
    hchain (isTransverse_side hyt hy (hc 2 h2) hy' (hd 2 h2))
    ((ncard_inter_side hy (hc 2 h2) hy' (hd 2 h2)).trans hy1)
    (fun i h1 h2 hi => disjoint_side (hyd i h1 h2 hi) hy (hc i (hidx i h1 h2)) hy'
      (hd i (hidx i h1 h2)))
    (fun i h1 h2 => notMem_range_of_centre hpc (hc i (hidx i h1 h2)) (hd i (hidx i h1 h2)))
    (notMem_range_of_centre hpc hy hy') hout
  exact ⟨{
    genus := n + 1
    one_le_genus := by omega
    isSurfaceOfType := hT
    curve := d
    meets := hmeets'
    disjoint := hdisj'
    notMem_curve := fun i hi => notMem_range_of_centre hpc (hc i hi) (hd i hi)
    hasTwists_curve := fun i hi b hb hr =>
      hcH i hi b hb (hr.trans (invFun_image_range (hc i hi) (hd i hi)))
    band := e
    isAnnularBand_band := he
    band_zero := he0
    range_band_one := hup
    hasTwists_lower := fun b hb hr => by
      refine hyH b hb (hr.trans ?_)
      rw [hlow]
      exact invFun_image_range hy hy'
    far := q
    far_notMem_band := hqe
    far_notMem_chain := hqd
    shift := r
    path := v
    path_avoids := hv }⟩

end BordismPresentation.Separating

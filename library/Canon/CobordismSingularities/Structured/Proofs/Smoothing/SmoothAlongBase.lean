import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothAlongFst

/-!
# Families smooth along a base

The parameters of a family are split into a base and the others.  With the base moved into the
fibre space a family smooth along the base is a fibrewise submanifold over the other parameters
whose tangent spaces map onto the base.  A field of projections smooth along the base, with
lifts of the tangent vectors of the base, has a defect smooth along the base.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsSmoothAlongBase f W`
* `CobordismSingularities.StrataSmoothing.IsLiftedField S C Λ W`

## Main results

* `IsSmoothAlongBase.isControlled`: such maps are smooth along the fibres.
* `IsFieldDefect.exists_isSmoothAlongBase`: the defects of such fields are smooth along the base.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {f f' : E × X × Y → F} {S W W' : Set (E × X × Y)}

/-- A map is smooth along the fibre space and the base, continuously in the other parameters. -/
def IsSmoothAlongBase (f : E × X × Y → F) (W : Set (E × X × Y)) : Prop :=
  IsSmoothAlongFibres (fun q : (E × X) × Y ↦ f (q.1.1, q.1.2, q.2)) (overSnd W)

/-- A field of projections along a family with lifts of the tangent vectors of the base, both
smooth along the base. -/
structure IsLiftedField (S : Set (E × X × Y)) (C : E × X × Y → E →L[ℝ] E)
    (Λ : E × X × Y → X →L[ℝ] E) (W : Set (E × X × Y)) : Prop where
  field : IsProjectionField ∅ S C W
  smooth_field : IsSmoothAlongBase C W
  smooth_lift : IsSmoothAlongBase Λ W
  lift_mem : ∀ q ∈ overSnd S, ∀ v : X,
    (Λ (q.1.1, q.1.2, q.2) v, v) ∈ StrataCoords.tangent (overSnd S) q

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The members over a set of parameters have the tangent spaces of the family. -/
theorem tangent_inter_preimage {U : Set (X × Y)} {q : E × X × Y} (hq : q.2 ∈ U) :
    StrataCoords.tangent (S ∩ Prod.snd ⁻¹' U) q = StrataCoords.tangent S q := by
  rw [StrataCoords.tangent,
    show {e | (e, q.2) ∈ S ∩ Prod.snd ⁻¹' U} = {e | (e, q.2) ∈ S} from
      Set.ext fun e ↦ and_iff_left hq]

omit [NormedSpace ℝ Y] in
/-- With the base in the fibre space, the family over an open set of parameters has there the
tangent spaces of the family. -/
theorem tangent_overSnd_inter_preimage {U : Set (X × Y)} (hU : IsOpen U) {q : (E × X) × Y}
    (hq : (q.1.2, q.2) ∈ U) : StrataCoords.tangent (overSnd (S ∩ Prod.snd ⁻¹' U)) q =
      StrataCoords.tangent (overSnd S) q := by
  have hnhds : {z : E × X | (z.2, q.2) ∈ U} ∈ 𝓝 q.1 :=
    (hU.preimage (continuous_snd.prodMk continuous_const)).mem_nhds hq
  rw [StrataCoords.tangent, StrataCoords.tangent,
    show {z | (z, q.2) ∈ overSnd (S ∩ Prod.snd ⁻¹' U)} =
      {z | (z, q.2) ∈ overSnd S} ∩ {z : E × X | (z.2, q.2) ∈ U} from rfl,
    tangentConeAt_inter_nhds hnhds]

namespace IsSmoothAlongBase

omit [NormedSpace ℝ Y] in
/-- Smoothness along the base passes to smaller sets. -/
theorem mono (h : IsSmoothAlongBase f W) (hW : W' ⊆ W) : IsSmoothAlongBase f W' :=
  IsSmoothAlongFibres.mono h fun _ hq ↦ hW hq

/-- A smooth function of the parameters is smooth along the base. -/
theorem of_param {ρ : X × Y → F} {M : Set (X × Y)} (hM : IsOpen M) (hρ : ContDiffOn ℝ ∞ ρ M)
    (hW : ∀ q ∈ W, q.2 ∈ M) : IsSmoothAlongBase (fun q ↦ ρ q.2) W := by
  refine IsSmoothAlongFibres.mono (IsSmoothAlongFibres.of_contDiffOn_prod
    (U := (fun q : (E × X) × Y ↦ (q.1.2, q.2)) ⁻¹' M)
    (g := fun q : (E × X) × Y ↦ ρ (q.1.2, q.2))
    (hM.preimage (continuous_fst.snd.prodMk continuous_snd))
    (hρ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h ↦ h))
    fun q hq ↦ hW _ hq

/-- A map smooth along the base is smooth along the fibres. -/
theorem isControlled (h : IsSmoothAlongBase f W) (hW : IsOpen W) : IsControlled ∅ f W := by
  refine ⟨?_, fun ψ hψ ↦ hψ.elim⟩
  have hin : IsSmoothAlongFibres (fun q : E × X × Y ↦ (q.1, q.2.1)) W :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × X ↦ x) contDiff_id continuous_fst W
  exact (IsSmoothAlongFibres.pullback (P' := X × Y) h continuous_snd).comp hin hW
    ((isOpen_overSnd hW).preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))) fun q hq ↦ hq

end IsSmoothAlongBase

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] {d : ℕ}

omit [NormedSpace ℝ Y] in
/-- A fibre tangent vector is tangent to the family with the base in the fibre space, and
conversely. -/
theorem IsSmoothAlongFst.mem_tangent_iff (h : IsSmoothAlongFst d S)
    (hS : IsFibrewiseSubmanifold d S) {e : E} {x : X} {y : Y} (hq : (e, x, y) ∈ S) (v : E) :
    (v, (0 : X)) ∈ StrataCoords.tangent (overSnd S) ((e, x), y) ↔
      v ∈ StrataCoords.tangent S (e, x, y) := by
  have hle : (StrataCoords.tangent S (e, x, y)).map (LinearMap.inl ℝ E X) ≤
      StrataCoords.tangent (overSnd S) ((e, x), y) := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    refine fun w hw ↦ Submodule.subset_span (tangentConeAt_mono ?_
      ((hasFDerivAt_prodMk_left (𝕜 := ℝ) e x).hasFDerivWithinAt.mapsTo_tangent_cone hw))
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  refine ⟨fun hv ↦ ?_, fun hv ↦ hle ⟨v, hv, rfl⟩⟩
  set T := StrataCoords.tangent (overSnd S) ((e, x), y)
  have hrank := ((LinearMap.snd ℝ E X).domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, h.submersive ((e, x), y) hq, finrank_top,
    LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective _ (Submodule.injective_subtype T) _).finrank_eq,
    Submodule.map_comap_subtype, h.submanifold.finrank_span_tangentConeAt hq] at hrank
  have hker : T ⊓ LinearMap.ker (LinearMap.snd ℝ E X) =
      (StrataCoords.tangent S (e, x, y)).map (LinearMap.inl ℝ E X) := by
    refine (Submodule.eq_of_le_of_finrank_le (le_inf hle ?_) ?_).symm
    · rintro _ ⟨w, -, rfl⟩
      rfl
    · rw [(Submodule.equivMapOfInjective _ LinearMap.inl_injective _).symm.finrank_eq,
        hS.finrank_span_tangentConeAt hq]
      omega
  obtain ⟨w, hw, hwv⟩ := hker.le ⟨hv, rfl⟩
  rwa [← (Prod.mk.inj hwv).1]

/-- Over an open set of parameters the defect of a field of projections equal to a lifted field is
smooth along the base near the family. -/
theorem IsFieldDefect.exists_isSmoothAlongBase [FiniteDimensional ℝ Y] {Γ : Set (X × Y → X × Y)}
    {D₀ : Set (X × Y)} {W₀ : Set (E × X × Y)} {C C₀ : E × X × Y → E →L[ℝ] E}
    {Λ : E × X × Y → X →L[ℝ] E} {g : E × X × Y → E} (hg : IsFieldDefect Γ S C g W)
    (hsub : IsFibrewiseSubmanifold d (S ∩ Prod.snd ⁻¹' D₀)) (hD₀ : IsOpen D₀)
    (hT : IsSmoothAlongFst d (S ∩ Prod.snd ⁻¹' D₀))
    (h₀ : IsLiftedField (S ∩ Prod.snd ⁻¹' D₀) C₀ Λ W₀)
    (hC : ∀ q ∈ S, q.2 ∈ D₀ → C q = C₀ q) :
    ∃ U, IsOpen U ∧ S ∩ Prod.snd ⁻¹' D₀ ⊆ U ∧ IsSmoothAlongBase g U := by
  set S₀ := S ∩ Prod.snd ⁻¹' D₀
  obtain ⟨⟨hW₀, hSW₀, -, hidem, hker⟩, hC₀, hΛ, hlift⟩ := h₀
  let G : (E × X) × Y → E × X →L[ℝ] E × X := fun q ↦
    (ContinuousLinearMap.inl ℝ E X).comp ((C₀ (q.1.1, q.1.2, q.2)).comp
      (ContinuousLinearMap.fst ℝ E X -
        (Λ (q.1.1, q.1.2, q.2)).comp (ContinuousLinearMap.snd ℝ E X)))
  have hG : ∀ (e : E) (x : X) (y : Y) (u : E) (v : X),
      G ((e, x), y) (u, v) = (C₀ (e, x, y) (u - Λ (e, x, y) v), 0) := fun _ _ _ _ _ ↦ rfl
  have hW₀' : IsOpen (overSnd W₀) := isOpen_overSnd hW₀
  have hcC : IsControlled ∅ (fun q : (E × X) × Y ↦ C₀ (q.1.1, q.1.2, q.2)) (overSnd W₀) :=
    ⟨hC₀, fun _ h ↦ h.elim⟩
  have hcΛ : IsControlled ∅ (fun q : (E × X) × Y ↦ Λ (q.1.1, q.1.2, q.2)) (overSnd W₀) :=
    ⟨hΛ, fun _ h ↦ h.elim⟩
  have hGc : IsControlled ∅ G (overSnd W₀) :=
    (IsControlled.of_contDiff (g := fun _ : E × X ↦ ContinuousLinearMap.inl ℝ E X)
      contDiff_const).clm_comp (hcC.clm_comp ((IsControlled.of_contDiff
        (g := fun _ : E × X ↦ ContinuousLinearMap.fst ℝ E X) contDiff_const).sub
          (hcΛ.clm_comp (IsControlled.of_contDiff
            (g := fun _ : E × X ↦ ContinuousLinearMap.snd ℝ E X) contDiff_const) hW₀') hW₀')
              hW₀') hW₀'
  have hfield : IsProjectionField ∅ (overSnd S₀) G (overSnd W₀) := by
    refine ⟨hW₀', fun q hq ↦ hSW₀ hq, hGc, ?_, ?_⟩
    · rintro ⟨⟨e, x⟩, y⟩ hq
      refine ContinuousLinearMap.ext fun u ↦ ?_
      show G ((e, x), y) (G ((e, x), y) u) = G ((e, x), y) u
      rw [← Prod.mk.eta (p := u), hG, hG, map_zero, sub_zero,
        show ∀ z, C₀ (e, x, y) (C₀ (e, x, y) z) = C₀ (e, x, y) z from
          fun z ↦ DFunLike.congr_fun (hidem _ hq).eq z]
    · rintro ⟨⟨e, x⟩, y⟩ hq
      ext ⟨u, v⟩
      have hl := hlift ((e, x), y) hq v
      show G ((e, x), y) (u, v) = 0 ↔ _
      rw [hG, Prod.mk_eq_zero, and_iff_left rfl]
      trans u - Λ (e, x, y) v ∈ StrataCoords.tangent S₀ (e, x, y)
      · exact SetLike.ext_iff.1 (hker (e, x, y) hq) _
      rw [← hT.mem_tangent_iff hsub hq,
        show (u - Λ (e, x, y) v, (0 : X)) = (u, v) - (Λ (e, x, y) v, v) by simp]
      refine ⟨fun h ↦ ?_, fun h ↦ Submodule.sub_mem _ h hl⟩
      have huv := Submodule.add_mem _ h hl
      rwa [sub_add_cancel] at huv
  let b := Module.finBasis ℝ (E × X)
  let β : E × X →L[ℝ] E × X →L[ℝ] ℝ := ∑ i, (b.coord i).toContinuousLinearMap.smulRight
    (b.coord i).toContinuousLinearMap
  have hβ : ∀ v, v ≠ 0 → 0 < β v v := fun v hv ↦ by
    have hval : β v v = ∑ i, b.coord i v * b.coord i v := by simp [β]
    rw [hval]
    obtain ⟨i, hi⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 hv)
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  obtain ⟨g₀, V₀, h₀, hg₀, -⟩ := exists_normalField (Γ := (∅ : Set (Y → Y)))
    (fun ψ h ↦ h.elim) hβ hT.submanifold
  obtain ⟨g', U, hg'⟩ := exists_fieldDefect (fun ψ h ↦ h.elim) h₀ hg₀ hfield
  have hloc : ∀ p ∈ S₀, ∃ N, IsOpen N ∧ p ∈ N ∧ IsSmoothAlongBase g N := by
    intro p hp
    have hpT : ((p.1, p.2.1), p.2.2) ∈ overSnd S₀ := hp
    let q' : E × X × Y → (E × X) × Y := fun q ↦ ((q.1, q.2.1), q.2.2)
    have hq' : Continuous q' := by fun_prop
    have hfoot : Tendsto (fun q ↦ q.1 - (g' (q' q)).1) (𝓝 p) (𝓝 p.1) :=
      (continuous_fst.fst.tendsto _).comp ((hg'.tendsto_foot hpT).comp (hq'.tendsto p))
    have hev : ∀ᶠ q in 𝓝 p, q' q ∈ U ∧ g q = (g' (q' q)).1 := by
      filter_upwards [(hq'.tendsto p).eventually (hg'.isOpen.mem_nhds (hg'.subset hpT)),
        (tendsto_id.prodMk_nhds hfoot).eventually (hg.eventually_unique p hp.1),
        (continuous_snd.tendsto p).eventually (hD₀.mem_nhds hp.2)] with q hqU huq hqD
      refine ⟨hqU, ?_⟩
      have hfix := hg'.fixed _ hqU
      have hfm := hg'.foot_mem _ hqU
      obtain ⟨a, b', hab⟩ : ∃ a b, g' (q' q) = (a, b) := ⟨_, _, rfl⟩
      obtain rfl : b' = 0 := by
        have := congrArg Prod.snd hfix
        rw [hab] at this
        exact this.symm
      simp only [hab, q'] at hfix hfm ⊢
      rw [Prod.mk_sub_mk, sub_zero] at hfix hfm
      have hmem : (q.1 - a, q.2) ∈ S₀ := hfm
      rw [hG, map_zero, sub_zero] at hfix
      have := huq (by rw [hab]; exact hmem.1)
        (by simp only [id, hab]; rw [hC _ hmem.1 hqD, sub_sub_cancel]; exact (Prod.mk.inj hfix).1)
      simpa [hab] using this
    obtain ⟨N, hNev, hN, hpN⟩ := eventually_nhds_iff.1 hev
    refine ⟨N, hN, hpN, IsSmoothAlongFibres.congr ?_ (isOpen_overSnd hN)
      fun q hq ↦ (hNev _ hq).2⟩
    exact (hg'.controlled.smooth.comp_left (ContinuousLinearMap.fst ℝ E X)).mono
      fun q hq ↦ (hNev _ hq).1
  choose N hN hpN hgN using hloc
  refine ⟨⋃ p, ⋃ hp, N p hp, isOpen_iUnion fun p ↦ isOpen_iUnion fun hp ↦ hN p hp,
    fun p hp ↦ mem_iUnion₂.2 ⟨p, hp, hpN p hp⟩, IsSmoothAlongFibres.of_local fun q hq ↦ ?_⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
  exact ⟨_, isOpen_overSnd (hN p hp), hqp, hgN p hp⟩

end CobordismSingularities.StrataSmoothing

/-
Extending an equivariant complex over the translates of a chart.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Model.Complex
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Step

/-!
# Extending an equivariant complex over the translates of a chart

An equivariant complex is made affine in a chart with disjoint translates.  The faded cube
coordinates of the complex and of the chart, read at all the translates of a point, then merge it
with the translates of the cube of the chart, and the periodic map permutes these coordinates.

## Main results

* `SmithConjecture.IsEquivariantComplex.exists_extend`: the merged equivariant complex.
-/

open Set Function Filter Geometry Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmithConjecture

open Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : M → M} {p : ℕ}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A periodic permutation of the coordinates of the translates of a point. -/
theorem exists_shift {ι : Type*} [Fintype ι] [NeZero p] (hper : g^[p] = id) (F : ι → M → ℝ)
    (ν : Fin (Fintype.card (ι × ZMod p)) ≃ ι × ZMod p) :
    ∃ L : (Fin (Fintype.card (ι × ZMod p)) → ℝ) ≃L[ℝ] (Fin (Fintype.card (ι × ZMod p)) → ℝ),
      (∀ x, L^[p] x = x) ∧ ∀ z, L (fun i ↦ F (ν i).1 (g^[(ν i).2.val] z)) =
        fun i ↦ F (ν i).1 (g^[(ν i).2.val] (g z)) := by
  let e := ν.trans (((Equiv.refl ι).prodCongr (Equiv.addRight (1 : ZMod p))).trans ν.symm)
  refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv, fun x ↦ ?_, fun z ↦ ?_⟩
  · have key : ∀ (n : ℕ) (k), (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv^[n] x k =
        x (ν.symm ((ν k).1, (ν k).2 + n)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro k
        rw [iterate_succ_apply']
        show _^[n] x (e k) = _
        rw [ih]
        simp [e, add_assoc, add_comm (1 : ZMod p) n]
    funext k
    rw [key]
    simp
  · funext k
    show F (ν (e k)).1 (g^[(ν (e k)).2.val] z) = _
    rw [← iterate_succ_apply]
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq, Equiv.coe_addRight]
    congr 1
    refine congrFun (iterate_eq_of_modEq hper ?_) z
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).1 (by simp)

namespace IsEquivariantComplex

/-- An equivariant complex covering an invariant compact set in its interior is merged with the
translates of the cube of a chart with disjoint translates. -/
theorem exists_extend {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    {L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)} {h : (Fin m → ℝ) → M}
    (hK : IsEquivariantComplex K L h g p) (hp : 0 < p) (hper : g^[p] = id)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) {C : Set M} (hC : IsCompact C) (hCg : MapsTo g C C)
    (hCK : C ⊆ interior (h '' K.space)) {φ : OpenPartialHomeomorph M (Fin 3 → ℝ)}
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target)
    (hdisj : ∀ i, 0 < i → i < p → Disjoint (g^[i] '' φ.source) φ.source)
    (hball : closedBall 0 3 ⊆ φ.target) :
    ∃ (m' : ℕ) (K' : SimplicialComplex ℝ (Fin m' → ℝ))
      (L' : (Fin m' → ℝ) ≃L[ℝ] (Fin m' → ℝ)) (h' : (Fin m' → ℝ) → M),
      IsEquivariantComplex K' L' h' g p ∧
      C ∪ ⋃ j : ℕ, g^[j] '' (φ.symm '' closedBall 0 (1 / 2)) ⊆ interior (h' '' K'.space) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have : Nonempty M := ⟨φ.symm 0⟩
  have : NeZero p := ⟨hp.ne'⟩
  have hgc := hg.continuous
  have hh := hK.smooth
  have hLper : (⇑L)^[p] = id := funext hK.iterate_eq
  let A' : ℕ → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun j ↦
    (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) ^ j
  have hA' : ∀ j x, A' j x = L^[j] x := fun j x ↦ by
    simp only [A', FunLike.coe_pow_eq_iterate, ContinuousLinearEquiv.coe_coe]
  set Ω := interior (h '' K.space)
  have hΩg : ∀ j, MapsTo g^[j] Ω Ω := hK.mapsTo_interior hp hper hgc
  obtain ⟨D, hD, hCD, hDΩ⟩ := exists_compact_between hC isOpen_interior hCK
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hh.continuousOn Ω isOpen_interior
  have hclosed : ∀ {S : Set M}, IsClosed S → IsClosed (K.space ∩ h ⁻¹' S) := fun hS ↦
    hh.continuousOn.preimage_isClosed_of_isClosed hh.isCompact_space.isClosed hS
  obtain ⟨r, hr, t, htU, hXt⟩ := exists_finset_closedBall
    (hh.isCompact_space.of_isClosed_subset (hclosed hD.isClosed) inter_subset_left) hU
    fun x hx ↦ (hUeq.subset ⟨hDΩ hx.2, hx.1⟩).1
  set A := K.space ∩ ⋃ a ∈ t, ⋃ i ∈ Finset.range p, A' i ⁻¹' closedBall a (2 * r)
  have hAmem : ∀ {x}, x ∈ K.space → ∀ a ∈ t, ∀ i, L^[i] x ∈ closedBall a (2 * r) → x ∈ A :=
    fun {x} hx a ha i hi ↦ ⟨hx, mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2 ⟨i % p,
      Finset.mem_range.2 (Nat.mod_lt _ hp), by
        rw [mem_preimage, hA', iterate_eq_of_modEq hLper (Nat.mod_mod i p)]
        exact hi⟩⟩⟩
  have hAex : ∀ {x}, x ∈ A → ∃ a ∈ t, ∃ i, L^[i] x ∈ closedBall a (2 * r) := fun {x} hx ↦ by
    obtain ⟨a, ha, hx'⟩ := mem_iUnion₂.1 hx.2
    obtain ⟨i, -, hxi⟩ := mem_iUnion₂.1 hx'
    exact ⟨a, ha, i, hA' i x ▸ hxi⟩
  have hAg : ∀ {x} (j : ℕ), x ∈ K.space → L^[j] x ∈ A → x ∈ A := fun {x} j hxK hx ↦ by
    obtain ⟨a, ha, i, hxi⟩ := hAex hx
    exact hAmem hxK a ha (i + j) (by rwa [iterate_add_apply])
  have hA : ∀ x ∈ A, h x ∈ Ω := fun x hx ↦ by
    obtain ⟨a, ha, i, hxi⟩ := hAex hx
    have := (hUeq.superset ⟨htU a ha hxi, hK.iterate_mem i hx.1⟩).1
    rw [mem_preimage, hK.comm_iterate i hx.1] at this
    have := hΩg (p * i - i) this
    rwa [iterate_mul_sub hp hper] at this
  -- the part of the complex which must be affine in the chart
  have hball' : closedBall (0 : Fin 3 → ℝ) (5 / 2) ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  set T₀ := A ∩ h ⁻¹' (φ.symm '' closedBall 0 (5 / 2))
  have hT₀ : IsCompact T₀ := by
    have h1 : IsClosed (K.space ∩ h ⁻¹' (φ.symm '' closedBall 0 (5 / 2))) :=
      hclosed ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono hball')).isClosed
    have h2 : IsClosed (⋃ a ∈ t, ⋃ i ∈ Finset.range p, A' i ⁻¹' closedBall a (2 * r)) :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_biUnion_finset fun i _ ↦
        isClosed_closedBall.preimage (A' i).continuous
    refine hh.isCompact_space.of_isClosed_subset ?_ (inter_subset_left.trans inter_subset_left)
    have hT₀eq : T₀ = K.space ∩ h ⁻¹' (φ.symm '' closedBall 0 (5 / 2)) ∩
        ⋃ a ∈ t, ⋃ i ∈ Finset.range p, A' i ⁻¹' closedBall a (2 * r) := inter_right_comm _ _ _
    exact hT₀eq ▸ h1.inter h2
  have hT₀s : ∀ x ∈ T₀, h x ∈ φ.source ∩ Ω := fun x hx ↦ by
    obtain ⟨q, hq, hqx⟩ := hx.2
    exact ⟨hqx ▸ φ.map_target (hball' hq), hA x hx.1⟩
  set Q := φ '' (φ.source ∩ Ω)
  have hQ : IsOpen Q :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  have hST : IsCompact (φ '' (h '' T₀)) :=
    (hT₀.image_of_continuousOn (hh.continuousOn.mono fun x hx ↦ hx.1.1)).image_of_continuousOn
      (φ.continuousOn.mono (image_subset_iff.2 fun x hx ↦ (hT₀s x hx).1))
  obtain ⟨Lc, hLc, hSTL, hLQ⟩ := exists_compact_between hST hQ
    (image_mono (image_subset_iff.2 hT₀s))
  obtain ⟨β, hβ1, hβ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, Fin 3 → ℝ) (n := ⊤) hST.isClosed hSTL
  have hβd : ContDiff ℝ ∞ β := β.contMDiff.contDiff
  have hβL : tsupport β ⊆ Lc :=
    closure_minimal (fun q hq ↦ by_contra fun h ↦ hq (hβ0 q h)) hLc.isClosed
  have hβc : HasCompactSupport β := hLc.of_isClosed_subset (isClosed_tsupport _) hβL
  obtain ⟨V, hV, hSTV, hV1⟩ := eventually_nhdsSet_iff_exists.1 hβ1
  obtain ⟨U₂, hU₂, hU₂eq⟩ := continuousOn_iff'.1 hh.continuousOn (φ.source ∩ φ ⁻¹' V ∩ Ω)
    ((φ.continuousOn.isOpen_inter_preimage φ.open_source hV).inter isOpen_interior)
  obtain ⟨r₂, hr₂, t₂, ht₂U, hTt₂⟩ := exists_finset_closedBall hT₀ hU₂ fun x hx ↦
    (hU₂eq.subset ⟨⟨⟨(hT₀s x hx).1, hSTV ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩, (hT₀s x hx).2⟩, hx.1.1⟩).1
  -- the equivariant motion
  have hsuppT : tsupport β ⊆ φ.target := fun q hq ↦ by
    obtain ⟨w, hw, rfl⟩ := hLQ (hβL hq)
    exact φ.map_source hw.1
  have hsuppS : φ.symm '' tsupport β ⊆ φ.source := by
    rintro _ ⟨q, hq, rfl⟩
    exact φ.map_target (hsuppT hq)
  set D' := ⋃ i ∈ Finset.range p, g^[i] '' D
  have hD'Ω : D' ⊆ Ω := iUnion₂_subset fun i _ ↦ image_subset_iff.2 fun z hz ↦ hΩg i (hDΩ hz)
  have hCD' : C ⊆ interior D' := fun z hz ↦ interior_mono
    (fun w hw ↦ mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hp, mem_image_of_mem (g^[0]) hw⟩) (hCD hz)
  have hD'g : ∀ j, MapsTo g^[j] (interior D') (interior D') := fun j z hz ↦ by
    obtain ⟨e, he⟩ := exists_homeomorph_iterate hp hper hgc j
    have := mem_image_of_mem e hz
    rw [e.image_interior, he] at this
    refine interior_mono ?_ this
    rintro _ ⟨_, hw, rfl⟩
    obtain ⟨i, -, w, hw', rfl⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨(j + i) % p, Finset.mem_range.2 (Nat.mod_lt _ hp), w, hw',
      by rw [iterate_eq_of_modEq hper (Nat.mod_mod _ p), iterate_add_apply]⟩
  have hCs : IsCompact (φ '' (C ∩ φ.symm '' tsupport β)) := by
    refine (hC.inter_right (hβc.image_of_continuousOn
      (φ.continuousOn_symm.mono hsuppT)).isClosed).image_of_continuousOn
      (φ.continuousOn.mono fun w hw ↦ hsuppS hw.2)
  obtain ⟨δ₀, hδ₀, hδ₀D⟩ := hCs.exists_cthickening_subset_open
    (φ.isOpen_image_of_subset_source (φ.open_source.inter (isOpen_interior (s := D')))
      inter_subset_left) (image_mono fun w ⟨hwC, hw⟩ ↦ ⟨hsuppS hw, hCD' hwC⟩)
  obtain ⟨K₀, Ψ, su, hsp, hK₀, hsu, hΨg, hΨid, hΨ⟩ := hK.exists_perturbation hp hper hg hφ hφ'
    hdisj hβd hβc (hβL.trans hLQ) (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1 / 4))
  have hΨgj : ∀ j z, Ψ (g^[j] z) = g^[j] (Ψ z) := fun j z ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', hΨg, ih, ← iterate_succ_apply' g j]
  set h₀ := Ψ ∘ h
  have hinj₀ : InjOn h₀ K.space := hsp ▸ hK₀.smooth.injOn
  have hcont₀ : ContinuousOn h₀ K.space := Ψ.continuous.comp_continuousOn hh.continuousOn
  have hcomm₀ : ∀ j, ∀ x ∈ K.space, h₀ (L^[j] x) = g^[j] (h₀ x) := fun j x hx ↦
    hK₀.comm_iterate j (hsp.symm ▸ hx)
  have hsrc : ∀ w, Ψ w ∈ φ.source → w ∈ φ.source ∧ ‖φ (Ψ w) - φ w‖ ≤ min δ₀ (1 / 4) := by
    intro w hw
    have hws : w ∈ φ.source := by
      by_cases hall : ∀ i, g^[i] w ∉ φ.symm '' tsupport β
      · rwa [hΨid w hall] at hw
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have h1 := (hΨ _ (hsuppS hi)).1
        rw [hΨgj] at h1
        by_cases hi0 : i % p = 0
        · have := congrFun (iterate_eq_of_modEq hper (hi0.trans (Nat.zero_mod p).symm)) w
          rw [this] at hi
          exact hsuppS hi
        · refine absurd h1 fun h1 ↦ (hdisj (i % p) (Nat.pos_of_ne_zero hi0) (Nat.mod_lt _
            hp)).le_bot
            ⟨⟨_, hw, ?_⟩, h1⟩
          rw [iterate_eq_of_modEq hper (Nat.mod_mod i p)]
    exact ⟨hws, (hΨ w hws).2.2⟩
  set W := K.space ∩ ⋃ a ∈ t₂, closedBall a r₂
  have hW : ∀ x ∈ W, h₀ x ∈ φ.source ∧ φ (h₀ x) = su x := fun x hx ↦ by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx.2
    have hx' := (hU₂eq.superset
      ⟨ht₂U a ha (closedBall_subset_closedBall (by linarith) hxa), hx.1⟩).1
    refine ⟨(hΨ _ hx'.1.1).1, ?_⟩
    change φ (Ψ (h x)) = su x
    rw [(hΨ _ hx'.1.1).2.1, hV1 _ hx'.1.2,
      hh.injOn.leftInvOn_invFunOn hx.1, one_smul, add_sub_cancel]
  have hTW : ∀ x ∈ A, h₀ x ∈ φ.source → ‖φ (h₀ x)‖ ≤ 2 → x ∈ W := fun x hx hxs hx2 ↦ by
    obtain ⟨hps, hd⟩ := hsrc (h x) hxs
    refine ⟨hx.1, hTt₂ ⟨hx, ⟨φ (h x), ?_, φ.left_inv hps⟩⟩⟩
    rw [mem_closedBall_zero_iff]
    have hd' := hd.trans (min_le_right _ _)
    rw [norm_sub_rev] at hd'
    have hx2' : ‖φ (Ψ (h x))‖ ≤ 2 := hx2
    linarith [norm_le_norm_add_norm_sub' (φ (h x)) (φ (Ψ (h x)))]
  -- the coordinates
  set Ω₀ := Ψ '' Ω
  have hΩ₀ : IsOpen Ω₀ := Ψ.isOpenMap _ isOpen_interior
  have hΩ₀im : Ω₀ ⊆ h₀ '' K.space := by
    rw [show h₀ '' K.space = Ψ '' (h '' K.space) from image_comp _ _ _]
    exact image_mono interior_subset
  have hΩ₀g : ∀ j, MapsTo g^[j] Ω₀ Ω₀ := by
    rintro j _ ⟨w, hw, rfl⟩
    exact ⟨_, hΩg j hw, hΨgj j w⟩
  let σ : (Fin m → ℝ) → (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) := fun a ↦
    r⁻¹ • (ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ a)
  have hσ : ∀ a x, ‖σ a x‖ = r⁻¹ * dist x a := fun a x ↦ by
    simp [σ, norm_smul, dist_eq_norm, abs_of_pos hr]
  let fA : t → Option (Fin m) → M → ℝ := fun a o ↦
    Ω₀.indicator fun z ↦ cubeChart o (σ a (Function.invFunOn h₀ K.space z))
  let fB : Option (Fin 3) → M → ℝ := fun o ↦ φ.source.indicator fun z ↦ cubeChart o (φ z)
  have hfA : ∀ a o, ∀ x ∈ K.space, fA a o (h₀ x) = cubeChart o (σ a x) := fun a o x hx ↦ by
    by_cases hxΩ : h₀ x ∈ Ω₀
    · simp only [fA, indicator_of_mem hxΩ, hinj₀.leftInvOn_invFunOn hx]
    · simp only [fA, indicator_of_notMem hxΩ]
      refine (cubeChart_of_two_le o ?_).symm
      by_contra hlt
      refine hxΩ (mem_image_of_mem Ψ (hA x (hAmem hx a a.2 0 ?_)))
      rw [hσ, not_le, inv_mul_lt_iff₀ hr] at hlt
      exact mem_closedBall.2 (by simp only [iterate_zero, id_eq]; linarith)
  have hAsupp : ∀ (a : t) (x : Fin m → ℝ), x ∈ K.space → ∀ o, cubeChart o (σ a x) ≠ 0 →
      x ∈ A := fun a x hx o ho ↦ by
    refine hAmem hx a a.2 0 ?_
    by_contra hlt
    refine ho (cubeChart_of_two_le o ?_)
    rw [hσ, le_inv_mul_iff₀ hr]
    rw [mem_closedBall, not_le, iterate_zero, id_eq] at hlt
    linarith
  have hfAc : ∀ a o, Continuous (fA a o) := fun a o ↦ by
    refine continuous_indicator_of_isCompact hΩ₀
      ((hh.isCompact_space.inter_right (isClosed_closedBall (x := (a : Fin m → ℝ))
        (ε := 2 * r))).image_of_continuousOn (hcont₀.mono inter_subset_left)) ?_
      ((isPiecewiseAffineOn_cubeChart o univ).1.comp ((σ a).continuous.comp_continuousOn
        ((continuousOn_invFunOn hh.isCompact_space hcont₀ hinj₀).mono hΩ₀im))
          (mapsTo_univ _ _)) fun z hz hzS ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_image_of_mem Ψ (hA x (hAmem hx.1 a a.2 0 hx.2))
    · obtain ⟨x, hx, rfl⟩ := hΩ₀im hz
      rw [hinj₀.leftInvOn_invFunOn hx]
      refine cubeChart_of_two_le o ?_
      rw [hσ, le_inv_mul_iff₀ hr]
      by_contra hlt
      exact hzS (mem_image_of_mem h₀ ⟨hx, mem_closedBall.2 (by linarith)⟩)
  have hfBc : ∀ o, Continuous (fB o) := fun o ↦ by
    refine continuous_indicator_of_isCompact φ.open_source
      ((isCompact_closedBall (0 : Fin 3 → ℝ) 2).image_of_continuousOn
        (φ.continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans hball))) ?_
      ((isPiecewiseAffineOn_cubeChart o univ).1.comp φ.continuousOn (mapsTo_univ _ _))
      fun z hz hzS ↦ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact φ.map_target (hball (closedBall_subset_closedBall (by norm_num) hq))
    · refine cubeChart_of_two_le o ?_
      by_contra hlt
      exact hzS ⟨φ z, mem_closedBall_zero_iff.2 (le_of_not_ge hlt), φ.left_inv hz⟩
  -- the complexes
  choose P hP using fun a : t ↦ exists_halfSpaceInter_eq_closedBall (a : Fin m → ℝ) hr.le
  obtain ⟨K₁, hK₁, hK₁s, hK₁f⟩ := exists_complex_inter hK₀.smooth.finite
    fun ai : t × Fin p ↦ (P ai.1).image fun ℓ ↦ ℓ.comp (A' ai.2).toContinuousAffineMap
  have hK₁mem : ∀ x, x ∈ K₁.space ↔
      x ∈ K.space ∧ ∃ a : t, ∃ i, L^[i] x ∈ closedBall (a : Fin m → ℝ) r := by
    intro x
    rw [hK₁s, hsp, mem_inter_iff, mem_iUnion]
    have hQmem : ∀ (a : t) (i : Fin p),
        x ∈ halfSpaceInter ((P a).image fun ℓ ↦ ℓ.comp (A' i).toContinuousAffineMap) ↔
          L^[i] x ∈ closedBall (a : Fin m → ℝ) r := fun a i ↦ by
      rw [← hP a, ← hA']
      simp [halfSpaceInter]
    refine and_congr_right fun _ ↦ ⟨fun ⟨⟨a, i⟩, hi⟩ ↦ ⟨a, i, (hQmem a i).1 hi⟩,
      fun ⟨a, i, hi⟩ ↦ ⟨⟨a, ⟨i % p, Nat.mod_lt _ hp⟩⟩, (hQmem a _).2 ?_⟩⟩
    show L^[i % p] x ∈ _
    rwa [iterate_eq_of_modEq hLper (Nat.mod_mod i p)]
  have hK₁L : ∀ j, MapsTo L^[j] K₁.space K₁.space := fun j x hx ↦ by
    obtain ⟨hxK, a, i, hi⟩ := (hK₁mem x).1 hx
    exact (hK₁mem _).2 ⟨hK.iterate_mem j hxK, a, i + (p * j - j),
      by rwa [iterate_add_apply, iterate_mul_sub hp hLper]⟩
  choose P₂ hP₂ using fun a : t₂ ↦ exists_halfSpaceInter_eq_closedBall (a : Fin m → ℝ) hr₂.le
  obtain ⟨K₂, hK₂, hK₂s, -⟩ := exists_complex_inter hh.finite P₂
  have hK₂s' : K₂.space = W := by simp [hK₂s, hP₂, W, iUnion_subtype]
  have hWK : W ⊆ K.space := inter_subset_left
  obtain ⟨K₂', f, hK₂', hK₂'s, hf, hfinv⟩ := exists_inverse_of_injOn hK₂
    (f := su) (hsu.mono (hK₂s' ▸ hWK)) (by
      rw [hK₂s']
      intro x hx y hy hxy
      refine hinj₀ hx.1 hy.1 (φ.injOn (hW x hx).1 (hW y hy).1 ?_)
      rw [(hW x hx).2, (hW y hy).2, hxy])
  rw [hK₂s'] at hK₂'s hf hfinv
  have hWc : IsClosed W := hh.isCompact_space.isClosed.inter
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)
  have hsuW : IsClosed (su '' W) :=
    ((hh.isCompact_space.of_isClosed_subset hWc hWK).image_of_continuousOn
      (hsu.1.mono hWK)).isClosed
  obtain ⟨B, hB, hBs⟩ := exists_isSmoothComplex_cube hφ hφ'
    ((closedBall_subset_closedBall (by norm_num)).trans hball)
  have hBt : ∀ q ∈ B.space, q ∈ φ.target ∧ ‖q‖ ≤ 1 := fun q hq ↦ by
    rw [hBs] at hq
    exact ⟨hball (closedBall_subset_closedBall (by norm_num) hq), mem_closedBall_zero_iff.1 hq⟩
  have hh₁ := hK₀.smooth.of_exists_face hK₁ hK₁f
  let ι := (t × Option (Fin m)) ⊕ Option (Fin 3)
  let F : ι → M → ℝ := Sum.elim (fun i ↦ fA i.1 i.2) fB
  let ν := (Fintype.equivFin (ι × ZMod p)).symm
  let Φ : M → Fin (Fintype.card (ι × ZMod p)) → ℝ := fun z i ↦ F (ν i).1 (g^[(ν i).2.val] z)
  obtain ⟨L', hL'per, hL'Φ⟩ := exists_shift hper F ν
  have hPA₁ : ∀ i, IsPiecewiseAffineOn (fun x ↦ F i (h₀ x)) K₁.space := by
    rintro (⟨a, o⟩ | o)
    · refine ((isPiecewiseAffineOn_cubeChart o univ).comp
        (isPiecewiseAffineOn_continuousAffineMap (σ a) K₁.space) (mapsTo_univ _ _)).congr
        fun x hx ↦ ?_
      exact hfA a o x ((hK₁mem x).1 hx).1
    · refine isPiecewiseAffineOn_of_finite_cover
        (s := fun b : Bool ↦ bif b then W else K₁.space ∩ h₀ ⁻¹' {z | fB o z = 0}) ?_ ?_ ?_
      · rintro (_ | _)
        · exact (hcont₀.mono fun x hx ↦ ((hK₁mem x).1 hx).1).preimage_isClosed_of_isClosed
            (hh₁.isCompact_space.isClosed) (isClosed_eq (hfBc o) continuous_const)
        · exact hWc
      · intro x hx
        by_cases h0 : fB o (h₀ x) = 0
        · exact mem_iUnion.2 ⟨false, hx, h0⟩
        have hxs : h₀ x ∈ φ.source := by
          by_contra hxs
          exact h0 (indicator_of_notMem hxs _)
        have hx2 : ‖φ (h₀ x)‖ ≤ 2 := by
          by_contra hx2
          exact h0 ((indicator_of_mem hxs _).trans (cubeChart_of_two_le o (le_of_not_ge hx2)))
        obtain ⟨hxK, a, i, hi⟩ := (hK₁mem x).1 hx
        exact mem_iUnion.2 ⟨true, hTW x (hAmem hxK a a.2 i
          (closedBall_subset_closedBall (by linarith) hi)) hxs hx2⟩
      · rintro (_ | _)
        · exact (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun x hx ↦ hx.2.2
        · refine (((isPiecewiseAffineOn_cubeChart o univ).comp hsu (mapsTo_univ _ _)).mono
            fun x hx ↦ hWK hx.2).congr fun x hx ↦ ?_
          simp only [F, Sum.elim_inr, fB, indicator_of_mem (hW x hx.2).1, (hW x hx.2).2]
          rfl
  have hPA₂ : ∀ i (n : ℕ), IsPiecewiseAffineOn (fun q ↦ F i (g^[n] (φ.symm q))) B.space := by
    rintro (⟨a, o⟩ | o) n
    · refine isPiecewiseAffineOn_of_finite_cover
        (s := fun b : Bool ↦ bif b then su '' W else
          B.space ∩ φ.symm ⁻¹' {z | fA a o (g^[n] z) = 0}) ?_ ?_ ?_
      · rintro (_ | _)
        · exact (φ.continuousOn_symm.mono fun q hq ↦ (hBt q hq).1).preimage_isClosed_of_isClosed
            hB.isCompact_space.isClosed
            (isClosed_eq ((hfAc a o).comp (hgc.iterate n)) continuous_const)
        · exact hsuW
      · intro q hq
        by_cases h0 : fA a o (g^[n] (φ.symm q)) = 0
        · exact mem_iUnion.2 ⟨false, hq, h0⟩
        have hqΩ : φ.symm q ∈ Ω₀ := by
          have : g^[n] (φ.symm q) ∈ Ω₀ := by
            by_contra hqΩ
            exact h0 (indicator_of_notMem hqΩ _)
          simpa only [iterate_mul_sub hp hper] using hΩ₀g (p * n - n) this
        obtain ⟨x, hx, hxq⟩ := hΩ₀im hqΩ
        rw [← hxq, ← hcomm₀ n x hx, hfA a o _ (hK.iterate_mem n hx)] at h0
        have hxs : h₀ x ∈ φ.source := hxq ▸ φ.map_target (hBt q hq).1
        have hval : φ (h₀ x) = q := by rw [hxq, φ.right_inv (hBt q hq).1]
        have hxW := hTW x (hAg n hx (hAsupp a _ (hK.iterate_mem n hx) o h0)) hxs
          (hval.symm ▸ (hBt q hq).2.trans one_le_two)
        exact mem_iUnion.2 ⟨true, x, hxW, (hW x hxW).2.symm.trans hval⟩
      · rintro (_ | _)
        · exact (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun x hx ↦ hx.2.2
        · refine ((isPiecewiseAffineOn_cubeChart o univ).comp
            ((isPiecewiseAffineOn_continuousAffineMap
              ((σ a).comp (A' n).toContinuousAffineMap) univ).comp hf (mapsTo_univ _ _))
              (mapsTo_univ _ _) |>.mono inter_subset_right).congr ?_
          rintro q ⟨-, x, hx, rfl⟩
          have hval : φ.symm (su x) = h₀ x := by rw [← (hW x hx).2, φ.left_inv (hW x hx).1]
          simp only [F, Sum.elim_inl, hval, ← hcomm₀ n x hx.1, hfA a o _ (hK.iterate_mem n hx.1),
            Function.comp_apply, hfinv hx, ContinuousAffineMap.comp_apply,
            ContinuousLinearMap.coe_toContinuousAffineMap, hA']
    · by_cases hn : n % p = 0
      · rw [iterate_eq_of_modEq hper (b := 0) (hn.trans (Nat.zero_mod p).symm)]
        refine (isPiecewiseAffineOn_cubeChart o B.space).congr fun q hq ↦ ?_
        simp only [F, Sum.elim_inr, fB, iterate_zero, id_eq,
          indicator_of_mem (φ.map_target (hBt q hq).1), φ.right_inv (hBt q hq).1]
      · refine (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousAffineMap.const ℝ _ (0 : ℝ)) _).congr fun q hq ↦ ?_
        simp only [F, Sum.elim_inr, fB, ContinuousAffineMap.coe_const, Function.const_apply]
        refine indicator_of_notMem (fun hs ↦ ?_) _
        rw [iterate_eq_of_modEq hper (Nat.mod_mod n p).symm] at hs
        exact (hdisj _ (Nat.pos_of_ne_zero hn) (Nat.mod_lt _
            hp)).le_bot
          ⟨mem_image_of_mem _ (φ.map_target (hBt q hq).1), hs⟩
  -- the union of the images
  set S := h₀ '' K₁.space ∪ ⋃ j : ℕ, g^[j] '' (φ.symm '' B.space)
  have hkey : ∀ (z z' : M), Φ z = Φ z' → ∀ (j : ℕ) i, F i (g^[j] z) = F i (g^[j] z') := by
    intro z z' hzz j i
    have := congrFun hzz (ν.symm (i, (j : ZMod p)))
    simp only [Φ, Equiv.apply_symm_apply, ZMod.val_natCast] at this
    rwa [iterate_eq_of_modEq hper (Nat.mod_mod j p)] at this
  have hinjΦ : InjOn Φ S := by
    intro z hz z' _ hzz
    suffices ∃ j : ℕ, g^[j] z = g^[j] z' by
      obtain ⟨j, hj⟩ := this
      rw [← iterate_mul_sub hp hper j z, hj, iterate_mul_sub hp hper]
    rcases hz with ⟨x, hx, rfl⟩ | hz
    · obtain ⟨hxK, a, i, ha⟩ := (hK₁mem x).1 hx
      refine ⟨i, ?_⟩
      have hF := hkey _ _ hzz i
      rw [← hcomm₀ i x hxK] at hF ⊢
      set y := L^[i] x
      have hyK : y ∈ K.space := hK.iterate_mem i hxK
      have hx1 : ‖σ a y‖ ≤ 1 := by
        rw [hσ, inv_mul_le_iff₀ hr, mul_one]; exact mem_closedBall.1 ha
      have h1 : fA a none (g^[i] z') = 1 := by
        rw [← cubeChart_none hx1, ← hfA a none y hyK]; exact (hF (.inl (a, none))).symm
      have hz' : g^[i] z' ∈ Ω₀ := by
        by_contra hz'
        rw [show fA a none (g^[i] z') = 0 from indicator_of_notMem hz' _] at h1
        exact zero_ne_one h1
      obtain ⟨x', hx', hxz⟩ := hΩ₀im hz'
      rw [← hxz] at h1 hF ⊢
      rw [hfA a none x' hx'] at h1
      have hxx : σ a y = σ a x' := funext fun j ↦ by
        rw [← cubeChart_some j hx1, ← cubeChart_some j (norm_le_one_of_cubeChart_none h1),
          ← hfA a _ y hyK, ← hfA a _ x' hx']
        exact hF (.inl (a, some j))
      have : y = x' := by
        simpa [σ, smul_right_injective _ (inv_ne_zero hr.ne') |>.eq_iff] using hxx
      rw [this]
    · obtain ⟨k, _, ⟨q, hq, rfl⟩, rfl⟩ := mem_iUnion.1 hz
      refine ⟨p * k - k, ?_⟩
      have hF := hkey _ _ hzz (p * k - k)
      rw [iterate_mul_sub hp hper] at hF ⊢
      set w := g^[p * k - k] z'
      obtain ⟨hqt, hq1⟩ := hBt q hq
      have hval : ∀ o, fB o (φ.symm q) = cubeChart o q := fun o ↦ by
        simp only [fB, indicator_of_mem (φ.map_target hqt), φ.right_inv hqt]
      have h1 : fB none w = 1 := by
        rw [← cubeChart_none hq1, ← hval none]; exact (hF (.inr none)).symm
      have hw : w ∈ φ.source := by
        by_contra hw
        rw [show fB none w = 0 from indicator_of_notMem hw _] at h1
        exact zero_ne_one h1
      have hval' : ∀ o, fB o w = cubeChart o (φ w) := fun o ↦ indicator_of_mem hw _
      rw [hval'] at h1
      have : q = φ w := funext fun j ↦ by
        rw [← cubeChart_some j hq1, ← cubeChart_some j (norm_le_one_of_cubeChart_none h1),
          ← hval, ← hval']
        exact hF (.inr (some j))
      rw [this, φ.left_inv hw]
  set h' := Function.invFunOn Φ S
  obtain ⟨A₁, hA₁, hA₁s⟩ := hh₁.exists_image (Φ := Φ) (isPiecewiseAffineOn_pi fun i ↦ by
      refine ((hPA₁ (ν i).1).comp (isPiecewiseAffineOn_continuousAffineMap
        (A' (ν i).2.val).toContinuousAffineMap K₁.space) fun x hx ↦ ?_).congr fun x hx ↦ ?_
      · rw [ContinuousLinearMap.coe_toContinuousAffineMap, hA']
        exact hK₁L _ hx
      · simp only [Function.comp_apply, Φ, ContinuousLinearMap.coe_toContinuousAffineMap, hA',
          hcomm₀ _ x ((hK₁mem x).1 hx).1]) (S := S) subset_union_left hinjΦ
  have hstep : ∀ n : ℕ, ∃ A₂ : SimplicialComplex ℝ (Fin (Fintype.card (ι × ZMod p)) → ℝ),
      IsSmoothComplex A₂ h' ∧
      A₂.space = Φ '' (h₀ '' K₁.space ∪ ⋃ j ∈ Finset.range n, g^[j] '' (φ.symm '' B.space)) := by
    intro n
    induction n with
    | zero => exact ⟨A₁, hA₁, by simpa using hA₁s⟩
    | succ n ih =>
      obtain ⟨A₂, hA₂, hA₂s⟩ := ih
      have hsub : (g^[n] ∘ φ.symm) '' B.space ⊆ S := by
        rw [image_comp]
        exact subset_union_right.trans' (subset_iUnion (fun j ↦ g^[j] '' (φ.symm '' B.space)) n)
      obtain ⟨B₁, hB₁, hB₁s⟩ := (isSmoothComplex_iterate_comp hB hp hper hg n).exists_image
        (Φ := Φ) (isPiecewiseAffineOn_pi fun i ↦
          (hPA₂ (ν i).1 ((ν i).2.val + n)).congr fun q _ ↦ by
            simp only [Function.comp_apply, Φ, iterate_add_apply]) hsub hinjΦ
      obtain ⟨A₃, hA₃, hA₃s⟩ := hA₂.exists_union hB₁ (by
        rw [hA₂s, hB₁s, ← image_union]
        rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
        have hS : ∀ w, (w ∈ h₀ '' K₁.space ∪ ⋃ j ∈ Finset.range n, g^[j] '' (φ.symm '' B.space)) ∨
            w ∈ (g^[n] ∘ φ.symm) '' B.space → w ∈ S := fun w hw ↦ by
          rcases hw with (hw | hw) | hw
          · exact .inl hw
          · obtain ⟨j, -, hw⟩ := mem_iUnion₂.1 hw
            exact .inr (mem_iUnion.2 ⟨j, hw⟩)
          · exact hsub hw
        rw [show h' (Φ z) = z from hinjΦ.leftInvOn_invFunOn (hS z hz),
          show h' (Φ z') = z' from hinjΦ.leftInvOn_invFunOn (hS z' hz')] at e
        rw [e])
      refine ⟨A₃, hA₃, ?_⟩
      rw [hA₃s, hA₂s, hB₁s, ← image_union, Finset.range_add_one, Finset.set_biUnion_insert,
        image_comp g^[n] φ.symm, union_assoc, union_comm (⋃ j ∈ Finset.range n, _)]
  obtain ⟨A₃, hA₃, hA₃s⟩ := hstep p
  have hSeq : h₀ '' K₁.space ∪ ⋃ j ∈ Finset.range p, g^[j] '' (φ.symm '' B.space) = S := by
    refine subset_antisymm (union_subset_union_right _ (iUnion₂_subset fun j _ ↦
      subset_iUnion (fun j ↦ g^[j] '' (φ.symm '' B.space)) j))
      (union_subset_union_right _ (iUnion_subset fun j ↦ ?_))
    rw [iterate_eq_of_modEq hper (Nat.mod_mod j p).symm]
    exact subset_iUnion₂ (s := fun j _ ↦ g^[j] '' (φ.symm '' B.space)) (j % p)
      (Finset.mem_range.2 (Nat.mod_lt _ hp))
  rw [hSeq] at hA₃s
  have hSg : MapsTo g S S := by
    rintro z (⟨x, hx, rfl⟩ | hz)
    · exact .inl ⟨_, hK₁L 1 hx, hcomm₀ 1 x ((hK₁mem x).1 hx).1⟩
    · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hz
      exact .inr (mem_iUnion.2 ⟨j + 1, w, hw, iterate_succ_apply' g j w⟩)
  have himg : h' '' A₃.space = S := by
    rw [hA₃s]
    exact hinjΦ.leftInvOn_invFunOn.image_image
  refine ⟨_, A₃, L', h', ⟨hA₃, ?_, hL'per, ?_⟩, ?_⟩
  · rw [hA₃s]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨g z, hSg hz, (hL'Φ z).symm⟩
  · rw [hA₃s]
    rintro _ ⟨z, hz, rfl⟩
    rw [show L' (Φ z) = Φ (g z) from hL'Φ z, show h' (Φ (g z)) = g z from
      hinjΦ.leftInvOn_invFunOn (hSg hz), show h' (Φ z) = z from hinjΦ.leftInvOn_invFunOn hz]
  rw [himg]
  refine union_subset (fun z hz ↦ ?_) (iUnion_subset fun j ↦ ?_)
  · have hDimg : Ψ '' interior D' ⊆ h₀ '' K₁.space := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨i, -, d, hd, rfl⟩ := mem_iUnion₂.1 (interior_subset hw)
      obtain ⟨x, hx, hxd⟩ := interior_subset (hDΩ hd)
      refine ⟨L^[i] x, (hK₁mem _).2 ⟨hK.iterate_mem i hx, ?_⟩, ?_⟩
      · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hXt ⟨hx, (hxd ▸ hd : h x ∈ D)⟩)
        exact ⟨⟨a, ha⟩, p * i - i, by rwa [iterate_mul_sub hp hLper]⟩
      · rw [hcomm₀ i x hx, hΨgj]
        exact congrArg g^[i] (congrArg Ψ hxd)
    refine interior_maximal (hDimg.trans subset_union_left) (Ψ.isOpenMap _ isOpen_interior) ?_
    by_cases hall : ∀ i, g^[i] z ∉ φ.symm '' tsupport β
    · exact ⟨z, hCD' hz, hΨid z hall⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    set w := g^[i] z
    have hwC : w ∈ C := hCg.iterate i hz
    obtain ⟨hps, hd⟩ := hsrc (Ψ.symm w) (by rw [Ψ.apply_symm_apply]; exact hsuppS hi)
    obtain ⟨v, hv, hve⟩ := hδ₀D (mem_cthickening_of_dist_le (φ (Ψ.symm w)) (φ w) δ₀ _
      ⟨w, ⟨hwC, hi⟩, rfl⟩ (by
        rw [dist_eq_norm, norm_sub_rev]
        rw [Ψ.apply_symm_apply] at hd
        exact hd.trans (min_le_left _ _)))
    have hwD : Ψ.symm w ∈ interior D' := φ.injOn hv.1 hps hve ▸ hv.2
    refine ⟨g^[p * i - i] (Ψ.symm w), hD'g _ hwD, ?_⟩
    rw [hΨgj, Ψ.apply_symm_apply, iterate_mul_sub hp hper]
  · obtain ⟨e, he⟩ := exists_homeomorph_iterate hp hper hgc j
    have hin : φ.symm '' closedBall 0 (1 / 2) ⊆ interior (φ.symm '' B.space) :=
      interior_maximal (image_mono (hBs ▸ ball_subset_closedBall))
        (φ.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num))).trans hball)) |>.trans'
        (image_mono (closedBall_subset_ball (by norm_num)))
    refine (image_mono hin).trans ?_
    rw [← he, e.image_interior, he]
    exact interior_mono (subset_union_right.trans'
      (subset_iUnion (fun j ↦ g^[j] '' (φ.symm '' B.space)) j))

end IsEquivariantComplex

end SmithConjecture

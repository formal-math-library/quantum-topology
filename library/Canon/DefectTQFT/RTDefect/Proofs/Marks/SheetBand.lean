/-
A bicollar of a wall over the surface of its sheets, equal to the end bands near the boundary.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Marks.SheetSurface
import Canon.Lemmas.FieldTheoryResults.RTDefect.FibreSqueeze

/-!
# The band of the sheets

The bicollar of a wall is carried to the surface of the sheets, the collar of that surface being
pushed out to the ends, so that it becomes a band which near the boundary is the product of the
annuli with the depth at every height.

## Main results

* `FieldTheoryResults.RTDefect.IsEndFlat.exists_sheetBand`
-/

open Set Filter Function Topology TopologicalSpace BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- A squeeze approaches zero from the side from which its argument does. -/
theorem tendsto_squeeze_nhdsWithin {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (squeeze κ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) ∧ Tendsto (squeeze κ) (𝓝[<] (0 : ℝ)) (𝓝[<] 0) := by
  have hc : Continuous (squeeze κ) := by
    unfold squeeze
    exact continuous_id.div (by fun_prop) fun r => (Real.sqrt_pos.2 (by positivity)).ne'
  have h0 : Tendsto (squeeze κ) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
  exact ⟨tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun r hr => (squeeze_pos_iff hκ).2 hr),
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun r hr => (squeeze_neg_iff hκ).2 hr)⟩

variable {M N : ClosedOrientedManifold 2} {ι ι' : Type*} {V : BordismB M N}
  {e : ι → Circle × ℝ → M.carrier} {e' : ι' → Circle × ℝ → N.carrier}
  [Finite ι] [Finite ι'] [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace ι']
  [DiscreteTopology ι'] {S F : Set V.carrier} {ε : ℝ}

/-- **The band of the sheets**: an open band over the surface of the sheets with middle the wall
and positive half beginning on the side, which near the boundary is smooth and, at small depths,
is the product of the annuli with the depth. -/
theorem IsEndFlat.exists_sheetBand (h : IsEndFlat V e e' S F ε)
    (he : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (e a))
    (he' : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (e' a))
    (hei : Injective fun p : ι × (Circle × ℝ) => e p.1 p.2)
    (hei' : Injective fun p : ι' × (Circle × ℝ) => e' p.1 p.2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : T2Space L) (_ : CompactSpace L)
      (_ : ChartedSpace (EuclideanHalfSpace 2) L) (_ : IsManifold (𝓡∂ 2) ∞ L)
      (B : L × ℝ → V.carrier) (η : ι ⊕ ι' → EuclideanHalfSpace 1 × Circle → L) (O : Set L),
      IsOpenEmbedding B ∧
      (∀ i q, Manifold.halfLineCoord q.1 < ε / 2 →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (η i) q) ∧
      (∀ i j q q', Manifold.halfLineCoord q.1 < ε / 2 → Manifold.halfLineCoord q'.1 < ε / 2 →
        η i q = η j q' → i = j ∧ q = q') ∧
      (∀ x ∈ (𝓡∂ 2).boundary L, ∃ i z, η i (Manifold.halfLineMk 0, z) = x) ∧
      (∀ i u z r, Manifold.halfLineCoord u ≤ ε / 24 →
        B (η i (u, z), r) = endBand V e e' (u, (i, z), r)) ∧
      IsOpen O ∧ (𝓡∂ 2).boundary L ⊆ O ∧
      (∀ x ∈ O, ∀ r, IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ B (x, r)) ∧
      (range fun x => B (x, 0)) = S ∧
      ∀ x, (∀ᶠ r in 𝓝[>] (0 : ℝ), B (x, r) ∈ F) ∧ ∀ᶠ r in 𝓝[<] (0 : ℝ), B (x, r) ∉ F := by
  classical
  have hε := h.pos
  have hb : IsOpenEmbedding (endBand V e e') := isOpenEmbedding_endBand he he' hei hei'
  obtain ⟨c, δ, hδ, hce, hc0, -, hcF, hcagree, hcdeep⟩ := h.exists_bicollar hb
  obtain ⟨L, _, _, _, _, _, v, hv, hvr, hcoord, hbd⟩ := h.exists_sheetSurface hb
  have hvS : ∀ x, v x ∈ S ∧ v x ∉ endZone V (Iio (ε / 4)) := fun x => by
    have := mem_range_self (f := v) x
    rwa [hvr] at this
  -- the coordinates of the collar of the surface
  have hpt : ∀ (i : ι ⊕ ι') (q : EuclideanHalfSpace 1 × Circle), ∃ x : L,
      v x = endBand V e e'
        (Manifold.halfLineMk (min (Manifold.halfLineCoord q.1) (ε / 2) + ε / 4), (i, q.2), 0) := by
    intro i q
    have h0 : 0 ≤ min (Manifold.halfLineCoord q.1) (ε / 2) :=
      le_min (Manifold.halfLineCoord_nonneg _) (by linarith)
    have hc := Manifold.halfLineCoord_mk_of_nonneg
      (show 0 ≤ min (Manifold.halfLineCoord q.1) (ε / 2) + ε / 4 by linarith)
    refine (?_ : _ ∈ range v)
    rw [hvr]
    refine ⟨(h.endBand_mem_iff _ ?_).2 rfl, ?_⟩
    · rw [hc]; linarith [min_le_right (Manifold.halfLineCoord q.1) (ε / 2)]
    · rw [endBand_mem_endZone, hc, mem_Iio]; linarith
  choose η hη using hpt
  have hηv : ∀ i q, Manifold.halfLineCoord q.1 ≤ ε / 2 →
      v (η i q) = endBand V e e' (depthShift (ε / 4) q.1, (i, q.2), 0) := fun i q hq => by
    rw [hη, min_eq_left hq]; rfl
  have hηA : ∀ i q A, Manifold.halfLineCoord q.1 ≤ ε / 2 →
      (v (η i q) ∈ endZone V A ↔ Manifold.halfLineCoord q.1 + ε / 4 ∈ A) := fun i q A hq => by
    rw [hηv i q hq, endBand_mem_endZone, halfLineCoord_depthShift (by linarith)]
  have hηinj : ∀ i j q q', Manifold.halfLineCoord q.1 < ε / 2 →
      Manifold.halfLineCoord q'.1 < ε / 2 → η i q = η j q' → i = j ∧ q = q' := by
    intro i j q q' hq hq' e₁
    have e₂ := congrArg v e₁
    rw [hηv i q hq.le, hηv j q' hq'.le] at e₂
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 (hb.injective e₂)
    obtain ⟨hij, hz⟩ := Prod.ext_iff.1 (Prod.ext_iff.1 e₄).1
    refine ⟨hij, Prod.ext (Manifold.halfLine_ext ?_) hz⟩
    have := congrArg Manifold.halfLineCoord e₃
    simp only [halfLineCoord_depthShift (show (0 : ℝ) ≤ ε / 4 by linarith)] at this
    linarith
  have hcover : ∀ x, v x ∈ endZone V (Iio (3 * ε / 4)) → ∃ (i : ι ⊕ ι') (q :
      EuclideanHalfSpace 1 × Circle), Manifold.halfLineCoord q.1 < ε / 2 ∧ η i q = x := by
    intro x hx
    obtain ⟨⟨u, ⟨i, z⟩, r⟩, hq⟩ := h.exists_endBand _ (hvS x).1
      (endZone_mono (fun t (ht : t < 3 * ε / 4) => show t < ε by linarith) hx)
    rw [← hq, endBand_mem_endZone] at hx
    have hx' : Manifold.halfLineCoord u < 3 * ε / 4 := hx
    obtain rfl : r = 0 := (h.endBand_mem_iff _ (show Manifold.halfLineCoord u < ε by linarith)).1
      (hq ▸ (hvS x).1)
    have hu : ε / 4 ≤ Manifold.halfLineCoord u := not_lt.1 fun hlt =>
      (hvS x).2 (hq ▸ (endBand_mem_endZone _).2 hlt)
    refine ⟨i, (Manifold.halfLineMk (Manifold.halfLineCoord u - ε / 4), z), ?_, hv.injective ?_⟩
    · rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]; linarith
    · rw [hηv _ _ (by rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]; linarith)]
      simp only [depthShift]
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith), sub_add_cancel,
        Manifold.halfLineMk_coord, hq]
  choose idx crd hcrd hidx using hcover
  -- pushing the collar out to the ends and squeezing away from them
  obtain ⟨ψ, hψm, hψd, hψ0, hψ1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := ε / 24) (b := ε / 12) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := ε / 4)
    (by linarith) one_pos one_pos (by linarith)
  have hψz : ψ 0 = 0 := by rw [hψ0 0 (by linarith)]; ring
  have hψnn : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t ht => hψz ▸ hψm.monotone ht
  have hψlt : ∀ t, t < ε / 2 → ψ t < 3 * ε / 4 := fun t ht => by
    have := hψm ht
    rwa [hψ1 (ε / 2) (by linarith), one_mul, show ε / 2 + ε / 4 = 3 * ε / 4 by ring] at this
  let K : ℝ := (δ ^ 2)⁻¹
  have hK : 0 ≤ K := inv_nonneg.2 (sq_nonneg δ)
  let κ : EuclideanHalfSpace 1 → ℝ := fun u =>
    K * SmoothReparam.step (ε / 24) (ε / 12) (Manifold.halfLineCoord u)
  have hκ : ∀ u, 0 ≤ κ u := fun u => mul_nonneg hK (SmoothReparam.step_nonneg _ _ _)
  let near : ι ⊕ ι' → (EuclideanHalfSpace 1 × Circle) × ℝ → V.carrier := fun i q =>
    endBand V e e' (Manifold.halfLineMap ψ q.1.1, (i, q.1.2), squeeze (κ q.1.1) q.2)
  have hψc : ∀ u, Manifold.halfLineCoord (Manifold.halfLineMap ψ u) =
      ψ (Manifold.halfLineCoord u) := fun u =>
    Manifold.halfLineCoord_map (hψnn _ (Manifold.halfLineCoord_nonneg u))
  let ex : L → ↥(S \ endZone V (Icc 0 (ε / 5))) := fun x => ⟨v x, (hvS x).1, fun h' =>
    (hvS x).2 (endZone_mono (fun t ht => show t < ε / 4 by linarith [ht.2]) h')⟩
  let B : L × ℝ → V.carrier := fun p =>
    if hp : v p.1 ∈ endZone V (Iio (3 * ε / 4)) then near (idx p.1 hp) (crd p.1 hp, p.2)
    else c (ex p.1, squeeze K p.2)
  have hBη : ∀ i q r, Manifold.halfLineCoord q.1 < ε / 2 → B (η i q, r) = near i (q, r) := by
    intro i q r hq
    have hp : v (η i q) ∈ endZone V (Iio (3 * ε / 4)) :=
      (hηA i q _ hq.le).2 (show Manifold.halfLineCoord q.1 + ε / 4 < 3 * ε / 4 by linarith)
    obtain ⟨h1, h2⟩ := hηinj _ _ _ _ (hcrd _ hp) hq (hidx _ hp)
    simp only [B, dif_pos hp, h1, h2]
  -- away from the boundary it is the bicollar
  let Far : Set L := v ⁻¹' (endZone V (Icc 0 (ε / 3)))ᶜ
  have hFar : IsOpen Far :=
    (isClosed_endZone isClosed_Icc fun _ h' => h'.2).isOpen_compl.preimage hv.continuous
  have hBfar : ∀ x ∈ Far, ∀ r, B (x, r) = c (ex x, squeeze K r) := by
    intro x hx r
    by_cases hp : v x ∈ endZone V (Iio (3 * ε / 4))
    · have hq := hcrd x hp
      set u := (crd x hp).1
      have hvx : v x = endBand V e e' (depthShift (ε / 4) u, (idx x hp, (crd x hp).2), 0) := by
        rw [← hηv _ _ hq.le, hidx x hp]
      have hu : ε / 12 < Manifold.halfLineCoord u := not_le.1 fun hle => hx (by
        rw [hvx, endBand_mem_endZone, halfLineCoord_depthShift (by linarith)]
        exact ⟨by linarith [Manifold.halfLineCoord_nonneg u], by linarith⟩)
      have hk : κ u = K := by
        simp only [κ, SmoothReparam.step_of_ge (by linarith : ε / 24 < ε / 12) hu.le, mul_one]
      have hm : Manifold.halfLineMap ψ u = depthShift (ε / 4) u :=
        Manifold.halfLine_ext (by
          rw [hψc, halfLineCoord_depthShift (by linarith), hψ1 _ hu.le, one_mul])
      simp only [B, dif_pos hp]
      show endBand V e e' (Manifold.halfLineMap ψ u, _, squeeze (κ u) r) = _
      rw [hm, hk]
      refine (hcagree (ex x) _ _ _ hvx ?_ (abs_squeeze_lt hδ le_rfl r).le).symm
      rw [halfLineCoord_depthShift (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · simp only [B, dif_neg hp]
  have hnearD : ∀ i, IsLocalDiffeomorph (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞
      (near i) := by
    intro i q
    have hκs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) ∞
        fun y : EuclideanHalfSpace 1 × Circle => κ y.1 :=
      ((contDiff_const.mul (SmoothReparam.contDiff_step _ _)).contMDiff.comp
        (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst))
    have h1 := isLocalDiffeomorph_squeeze hκs (fun y => hκ y.1) q
    let assoc : Diffeomorph (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ)))
        ((EuclideanHalfSpace 1 × Circle) × ℝ) (EuclideanHalfSpace 1 × Circle × ℝ) ∞ :=
      { toEquiv := Equiv.prodAssoc _ _ _
        contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
        contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd) }
    have h2 := assoc.isLocalDiffeomorph (q.1, squeeze (κ q.1.1) q.2)
    have h3 := Manifold.isLocalDiffeomorph_prodMap_halfLineMap (J := (𝓡 1).prod 𝓘(ℝ))
      (N := Circle × ℝ) ψ.contMDiff_toFun.contDiff hψd hψz
      (q.1.1, (q.1.2, squeeze (κ q.1.1) q.2))
    exact ((h1.comp _ _ h2).comp _ _ h3).comp (𝓡∂ (2 + 1)) V.carrier
      (isLocalDiffeomorph_endBand he he' i _)
  have hBloc : ∀ x, v x ∈ endZone V (Iio (3 * ε / 4)) → ∀ r,
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ B (x, r) := by
    intro x hx r
    set i := idx x hx
    set q := crd x hx
    have hq : Manifold.halfLineCoord q.1 < ε / 2 := hcrd x hx
    have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (η i) q := by
      refine hcoord i (η i) q hq ?_
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds hq] with p hp
      exact hηv i p (le_of_lt hp)
    have hprod : IsLocalDiffeomorphAt (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
        (Prod.map (η i) id) (q, r) :=
      hd.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r)
    have hc' : IsLocalDiffeomorphAt (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞
        (B ∘ Prod.map (η i) id) (q, r) := by
      refine (hnearD i (q, r)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp
        (continuous_fst.comp continuous_fst)) continuous_const).mem_nhds
        (show (q, r) ∈ {p : (EuclideanHalfSpace 1 × Circle) × ℝ |
          Manifold.halfLineCoord p.1.1 < ε / 2} from hq)] with p hp
      exact hBη i p.1 p.2 hp
    have hpt : Prod.map (η i) id (q, r) = (x, r) := Prod.ext (hidx x hx) rfl
    exact hpt ▸ IsLocalDiffeomorphAt.of_comp_right hprod hc'
  have hfarE : IsOpenEmbedding fun p : Far × ℝ => c (ex p.1, squeeze K p.2) := by
    have hexe : IsOpenEmbedding fun x : Far => ex x := by
      refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
        (hv.comp IsEmbedding.subtypeVal), ?_⟩
      convert (isClosed_endZone (V := V) (isClosed_Icc (a := (0 : ℝ)) (b := ε / 3))
        fun _ h' => h'.2).isOpen_compl.preimage (continuous_subtype_val :
          Continuous (Subtype.val : ↥(S \ endZone V (Icc 0 (ε / 5))) → V.carrier)) using 1
      ext y
      refine ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hy => ?_⟩
      obtain ⟨x, hx⟩ : y.1 ∈ range v := by
        rw [hvr]
        refine ⟨y.2.1, fun h' => ?_⟩
        rcases h' with ⟨p, hp, e₁⟩ | ⟨p, hp, e₁⟩
        · exact hy (.inl ⟨p, ⟨Manifold.halfLineCoord_nonneg _, by
            linarith [(show Manifold.halfLineCoord p.1 < ε / 4 from hp)]⟩, e₁⟩)
        · exact hy (.inr ⟨p, ⟨Manifold.halfLineCoord_nonneg _, by
            linarith [(show Manifold.halfLineCoord p.1 < ε / 4 from hp)]⟩, e₁⟩)
      exact ⟨⟨x, show v x ∈ (endZone V (Icc 0 (ε / 3)))ᶜ by rw [hx]; exact hy⟩, Subtype.ext hx⟩
    exact hce.comp ((hexe.prodMap IsOpenEmbedding.id).comp
      (isOpenEmbedding_squeeze (Y := Far) (c := fun _ => K) continuous_const fun _ => hK))
  have hmap : ∀ p, ContinuousAt B p ∧ map B (𝓝 p) = 𝓝 (B p) := by
    rintro ⟨x, r⟩
    by_cases hx : x ∈ Far
    · have hval : IsOpenEmbedding fun p : Far × ℝ => ((p.1 : L), p.2) :=
        hFar.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have hcomp : B ∘ (fun p : Far × ℝ => ((p.1 : L), p.2)) =
          fun p : Far × ℝ => c (ex p.1, squeeze K p.2) := funext fun p => hBfar p.1 p.1.2 p.2
      refine ⟨(hval.continuousAt_iff (x := (⟨x, hx⟩, r))).1
        (hcomp ▸ hfarE.continuous.continuousAt), ?_⟩
      have := hfarE.map_nhds_eq (⟨x, hx⟩, r)
      rw [← hcomp, ← Filter.map_map, hval.map_nhds_eq] at this
      exact this.trans (congrArg 𝓝 (congrFun hcomp (⟨x, hx⟩, r)).symm)
    · have hd := hBloc x (endZone_mono (fun t ht => show t < 3 * ε / 4 by linarith [ht.2])
        (not_not.1 hx)) r
      obtain ⟨Φ, hp, heq⟩ := hd
      have hev : B =ᶠ[𝓝 (x, r)] Φ := eventually_of_mem (Φ.open_source.mem_nhds hp) heq
      refine ⟨(Φ.toOpenPartialHomeomorph.continuousAt hp).congr hev.symm, ?_⟩
      rw [Filter.map_congr hev, show B (x, r) = Φ (x, r) from heq hp]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hp
  have hBinj : Injective B := by
    have key : ∀ x y r s, v x ∉ endZone V (Iio (3 * ε / 4)) → B (x, r) = B (y, s) →
        (x, r) = (y, s) := by
      intro x y r s hx hxy
      have hxF : x ∈ Far := fun h' => hx (endZone_mono (fun t ht => show t < _ by linarith [ht.2]) h')
      by_cases hy : y ∈ Far
      · rw [hBfar x hxF, hBfar y hy] at hxy
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hce.injective hxy)
        exact Prod.ext (hv.injective (congrArg Subtype.val h1)) (injective_squeeze hK h2)
      · exfalso
        have hy' : v y ∈ endZone V (Iio (3 * ε / 4)) :=
          endZone_mono (fun t ht => show t < _ by linarith [ht.2]) (not_not.1 hy)
        have hu : Manifold.halfLineCoord (crd y hy').1 ≤ ε / 12 := by
          have := (not_not.1 hy : v y ∈ endZone V (Icc 0 (ε / 3)))
          rw [← hidx y hy', hηA _ _ _ (hcrd y hy').le] at this
          linarith [this.2]
        have hψu : ψ (Manifold.halfLineCoord (crd y hy').1) ≤ ε / 12 + ε / 4 := by
          have := hψm.monotone hu
          rwa [hψ1 (ε / 12) le_rfl, one_mul] at this
        refine hcdeep (ex x) hx (squeeze K r) (abs_squeeze_lt hδ le_rfl r).le ?_
        rw [← hBfar x hxF, hxy, ← hidx y hy', hBη _ _ _ (hcrd y hy'), endBand_mem_endZone, hψc]
        exact ⟨hψnn _ (Manifold.halfLineCoord_nonneg _), by linarith⟩
    rintro ⟨x, r⟩ ⟨y, s⟩ hxy
    by_cases hx : v x ∈ endZone V (Iio (3 * ε / 4))
    swap
    · exact key x y r s hx hxy
    by_cases hy : v y ∈ endZone V (Iio (3 * ε / 4))
    swap
    · exact (key y x s r hy hxy.symm).symm
    rw [← hidx x hx, ← hidx y hy] at hxy ⊢
    rw [hBη _ _ _ (hcrd x hx), hBη _ _ _ (hcrd y hy)] at hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb.injective hxy)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    obtain ⟨hij, hz⟩ := Prod.ext_iff.1 h3
    have hu : (crd x hx).1 = (crd y hy).1 := Manifold.halfLine_ext (hψm.injective (by
      rw [← hψc, ← hψc]; exact congrArg Manifold.halfLineCoord h1))
    have h4' : squeeze (κ (crd x hx).1) r = squeeze (κ (crd y hy).1) s := h4
    rw [← hu] at h4'
    have hxy' : crd x hx = crd y hy := Prod.ext hu hz
    rw [show idx x hx = idx y hy from hij, hxy', injective_squeeze (hκ _) h4']
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, B, η,
    v ⁻¹' endZone V (Iio (3 * ε / 4)),
    .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun p => (hmap p).1) hBinj
      (isOpenMap_iff_nhds_le.2 fun p => (hmap p).2.ge),
    fun i q hq => hcoord i (η i) q hq ?_, hηinj, fun x hx => ?_, fun i u z r hu => ?_,
    (isOpen_endZone isOpen_Iio).preimage hv.continuous, fun x hx => ?_,
    fun x hx r => hBloc x hx r, ?_, fun x => ?_⟩
  · filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hq] with p hp
    exact hηv i p (le_of_lt hp)
  · have hx' := (hbd x).1 hx
    have hp : v x ∈ endZone V (Iio (3 * ε / 4)) := endZone_mono (singleton_subset_iff.2
      (show ε / 4 ∈ Iio (3 * ε / 4) by simp; linarith)) hx'
    rw [← hidx x hp, hηA _ _ _ (hcrd x hp).le] at hx'
    have h0 : Manifold.halfLineCoord (crd x hp).1 = 0 := by
      have := mem_singleton_iff.1 hx'; linarith
    refine ⟨idx x hp, (crd x hp).2, ?_⟩
    rw [← h0, Manifold.halfLineMk_coord]
    exact hidx x hp
  · rw [hBη _ _ _ (show Manifold.halfLineCoord u < ε / 2 by linarith)]
    show endBand V e e' (Manifold.halfLineMap ψ u, _, squeeze (κ u) r) = _
    rw [Manifold.halfLineMap_eq_self (by rw [hψ0 _ hu]; ring),
      show κ u = 0 by simp [κ, SmoothReparam.step_of_le (by linarith : ε / 24 < ε / 12) hu],
      squeeze_zero_left]
  · exact endZone_mono (singleton_subset_iff.2 (show ε / 4 ∈ Iio (3 * ε / 4) by simp; linarith))
      ((hbd x).1 hx)
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
    · by_cases hx : v x ∈ endZone V (Iio (3 * ε / 4))
      · rw [← hidx x hx, hBη _ _ _ (hcrd x hx)]
        refine (h.endBand_mem_iff _ ?_).2 (squeeze_zero_right _)
        rw [hψc]
        linarith [hψlt _ (hcrd x hx)]
      · simp only [B, dif_neg hx, squeeze_zero_right, hc0]
        exact (hvS x).1
    · by_cases hyz : y ∈ endZone V (Iio (3 * ε / 4))
      · obtain ⟨⟨u, ⟨i, z⟩, r⟩, rfl⟩ := h.exists_endBand y hy
          (endZone_mono (fun t (ht : t < 3 * ε / 4) => show t < ε by linarith) hyz)
        rw [endBand_mem_endZone] at hyz
        have hu : Manifold.halfLineCoord u < 3 * ε / 4 := hyz
        obtain rfl : r = 0 :=
          (h.endBand_mem_iff _ (show Manifold.halfLineCoord u < ε by linarith)).1 hy
        have hs : ψ (ψ.symm (Manifold.halfLineCoord u)) = Manifold.halfLineCoord u :=
          ψ.apply_symm_apply _
        have h0 : 0 ≤ ψ.symm (Manifold.halfLineCoord u) := hψm.le_iff_le.1 (by
          rw [hs, hψz]; exact Manifold.halfLineCoord_nonneg u)
        have h1 : ψ.symm (Manifold.halfLineCoord u) < ε / 2 := hψm.lt_iff_lt.1 (by
          rw [hs, hψ1 (ε / 2) (by linarith)]; linarith)
        refine ⟨η i (Manifold.halfLineMk (ψ.symm (Manifold.halfLineCoord u)), z), ?_⟩
        show B (_, 0) = _
        rw [hBη _ _ _ (by rw [Manifold.halfLineCoord_mk_of_nonneg h0]; exact h1)]
        show endBand V e e' (Manifold.halfLineMap ψ _, _, squeeze _ 0) = _
        rw [squeeze_zero_right, Manifold.halfLineMap_mk _ h0, hs, Manifold.halfLineMk_coord]
      · obtain ⟨x, rfl⟩ : y ∈ range v := by
          rw [hvr]
          exact ⟨hy, fun h' => hyz
            (endZone_mono (fun t (ht : t < ε / 4) => show t < 3 * ε / 4 by linarith) h')⟩
        refine ⟨x, ?_⟩
        simp only [B, dif_neg hyz, squeeze_zero_right, hc0]
        rfl
  · by_cases hx : v x ∈ endZone V (Iio (3 * ε / 4))
    · have hf := h.front (Manifold.halfLineMap ψ (crd x hx).1) (idx x hx, (crd x hx).2) (by
        rw [hψc]; linarith [hψlt _ (hcrd x hx)])
      constructor
      · filter_upwards [(tendsto_squeeze_nhdsWithin (hκ (crd x hx).1)).1.eventually hf.1] with r hr
        rwa [← hidx x hx, hBη _ _ _ (hcrd x hx)]
      · filter_upwards [(tendsto_squeeze_nhdsWithin (hκ (crd x hx).1)).2.eventually hf.2] with r hr
        rwa [← hidx x hx, hBη _ _ _ (hcrd x hx)]
    · constructor
      · filter_upwards [(tendsto_squeeze_nhdsWithin hK).1.eventually (hcF (ex x)).1] with r hr
        simpa only [B, dif_neg hx] using hr
      · filter_upwards [(tendsto_squeeze_nhdsWithin hK).2.eventually (hcF (ex x)).2] with r hr
        simpa only [B, dif_neg hx] using hr

end FieldTheoryResults.RTDefect

end

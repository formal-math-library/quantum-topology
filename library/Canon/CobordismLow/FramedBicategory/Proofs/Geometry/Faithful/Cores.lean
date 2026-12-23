import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BandTwistUnique
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleGeneration
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleSystem
import Canon.Other.Proofs.Lemmas.Manifold.ConeHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus

/-!
# Cores of handles in a surface with ends

A closed connected oriented surface has a cut system of as many curves as its genus. For a capped
surface the system is moved off the centres of the caps; bands about its curves then cut the
surface with ends into a connected piece, and each may be made positive for a given coframing.

## Main results

* `CobordismLow.exists_cores`
-/

noncomputable section

open Set Function Filter Topology Bundle Canon
open scoped Manifold ContDiff

namespace CobordismLow

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band turned upside down is a band with vectors across the core reversed. -/
theorem bandVector_flip {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (q w : ℝ × ℝ) :
    bandVector (fun p ↦ e (p.1, -p.2)) (q, w) = bandVector e ((q.1, -q.2), (w.1, -w.2)) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, -p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.fun_neg
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2)
    (f := fun p : ℝ × ℝ ↦ (p.1, -p.2)) (g := e) ⟨q, w⟩
    ((he.contMDiff _).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine h.trans ?_
  simp only [bandVector, tangentMap, mfderiv_eq_fderiv, hd.fderiv]
  rfl

omit [T2Space F] in
/-- Every band is positive for a coframing, or becomes so when turned upside down. -/
theorem isPositiveFor_or_flip {Θ : TangentBundle (𝓡 2) F → ℂ} (hΘ : IsCoframing Θ)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) :
    (∀ x, IsPositiveFor Θ (bandVector e (x, (1, 0))) (bandVector e (x, (0, 1)))) ∨
      ∀ x, IsPositiveFor Θ (bandVector (fun p ↦ e (p.1, -p.2)) (x, (1, 0)))
        (bandVector (fun p ↦ e (p.1, -p.2)) (x, (0, 1))) := by
  set a : ℝ × ℝ → ℂ := fun x ↦ Θ (bandVector e (x, (1, 0)))
  set b : ℝ × ℝ → ℂ := fun x ↦ Θ (bandVector e (x, (0, 1)))
  set f : ℝ × ℝ → ℝ := fun x ↦ ((starRingEnd ℂ) (a x) * b x).im with hf
  have hlin : ∀ x (c : ℝ), Θ (bandVector e (x, (c, 1))) = c • a x + b x := fun x c ↦ by
    have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x ((c, 1) : ℝ × ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x ((1, 0) : ℝ × ℝ) +
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x ((0, 1) : ℝ × ℝ) := by
      refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x)
        (show ((c, 1) : ℝ × ℝ) = c • ((1, 0) : ℝ × ℝ) + (0, 1) by simp)).trans ?_
      exact ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x).map_add _ _).trans
        (congrArg (· + _) ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x).map_smul c _))
    change Θ ⟨e x, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e x ((c, 1) : ℝ × ℝ)⟩ = _
    rw [hv, hΘ.map_add, hΘ.map_smul]
    rfl
  have hne : ∀ x, f x ≠ 0 := fun x h ↦ by
    have hp := (hΘ.bandVector_props he).2.1
    have ha : a x ≠ 0 := hp (x, (1, 0)) (by simp)
    have hba : b x = ((b x / a x).re : ℝ) • a x := by
      have him : (b x / a x).im = 0 := by
        simp only [hf, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
        rw [Complex.div_im, ← sub_div, show (b x).im * (a x).re - (b x).re * (a x).im = 0 by
          linarith, zero_div]
      conv_lhs => rw [← div_mul_cancel₀ (b x) ha, ← Complex.re_add_im (b x / a x), him]
      simp
    refine hp (x, (-(b x / a x).re, 1)) (by simp) ?_
    show Θ (bandVector e (x, (-(b x / a x).re, 1))) = 0
    rw [hlin, neg_smul, ← hba, neg_add_cancel]
  have hc : Continuous f := by
    have h := (hΘ.bandVector_props he).1
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (h.comp (continuous_id.prodMk continuous_const))).mul
        (h.comp (continuous_id.prodMk continuous_const)))
  by_cases h0 : 0 < f 0
  · refine .inl fun x ↦ ?_
    by_contra hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0)
      hc.continuousOn ⟨not_lt.1 hx, h0.le⟩
    exact hne y hy
  · refine .inr fun x ↦ ?_
    have hneg : f (x.1, -x.2) < 0 := by
      by_contra hx
      obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ 0)
        (mem_univ (x.1, -x.2)) hc.continuousOn ⟨not_lt.1 h0, not_lt.1 hx⟩
      exact hne y hy
    rw [IsPositiveFor, bandVector_flip he, bandVector_flip he]
    simp only [neg_zero]
    have hm : Θ (bandVector e ((x.1, -x.2), (0, -1))) = -b (x.1, -x.2) := by
      have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x.1, -x.2) ((0, -1) : ℝ × ℝ) =
          (-1 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x.1, -x.2) ((0, 1) : ℝ × ℝ) :=
        (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x.1, -x.2))
          (show ((0, -1) : ℝ × ℝ) = (-1 : ℝ) • (0, 1) by simp)).trans
            ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x.1, -x.2)).map_smul _ _)
      change Θ ⟨e (x.1, -x.2), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x.1, -x.2) ((0, -1) : ℝ × ℝ)⟩ = _
      rw [hv, hΘ.map_smul, neg_one_smul]
      rfl
    rw [hm, mul_neg, Complex.neg_im, neg_pos]
    exact hneg

/-- An open connected set of a surface less finitely many points is connected. -/
theorem isConnected_sdiff_finite {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {U P : Set S}
    (hU : IsOpen U) (hUc : IsConnected U) (hP : P.Finite) : IsConnected (U \ P) := by
  let O : TopologicalSpace.Opens S := ⟨U, hU⟩
  have : ConnectedSpace O := isConnected_iff_connectedSpace.1 hUc
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast one_lt_two
  have h := (isPreconnected_compl_finite (M := O) (E := EuclideanSpace ℝ (Fin 2)) hrank
    (hP.preimage Subtype.val_injective.injOn)).image Subtype.val continuous_subtype_val.continuousOn
  have heq : (Subtype.val : O → S) '' (Subtype.val ⁻¹' P)ᶜ = U \ P := by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ⟨z.2, hz⟩, fun hy ↦ ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
  refine ⟨?_, heq ▸ h⟩
  obtain ⟨a, ha⟩ := hUc.nonempty
  obtain ⟨c, -, hemb, hcU, -⟩ :=
    exists_modelSpace_embedding_subset (E := EuclideanSpace ℝ (Fin 2)) hU ha
  obtain ⟨v, hv⟩ := (hP.preimage hemb.injective.injOn).infinite_compl.nonempty
  exact ⟨c v, hcU ⟨v, rfl⟩, hv⟩

namespace EndCapping

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The capped surface of a connected surface is connected. -/
theorem connectedSpace [ConnectedSpace F] (C : EndCapping F ι) :
    ConnectedSpace C.surface.carrier := by
  refine connectedSpace_iff_univ.2 ((isConnected_range
    C.isLocalDiffeomorph_incl.contMDiff.continuous).subset_closure (subset_univ _) fun y _ ↦ ?_)
  by_cases hy : y ∈ range fun l ↦ C.disc l 0
  · obtain ⟨l, rfl⟩ := hy
    have : NeBot (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2))) := Module.punctured_nhds_neBot ℝ _ 0
    exact mem_closure_of_tendsto
      (((C.isLocalDiffeomorph_disc l).contMDiff.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((eventually_mem_nhdsWithin (s := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))))).mono
        fun v hv ↦ C.disc_mem_range l hv)
  · exact subset_closure (by rwa [C.range_incl])

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band of the capped surface off the centres of the caps is a band of the surface. -/
theorem exists_band_incl_comp_eq [Nonempty F] (C : EndCapping F ι)
    {e : ℝ × ℝ → C.surface.carrier} (he : IsAnnularBand (𝓡 2) e) (hr : range e ⊆ range C.incl) :
    ∃ b : ℝ × ℝ → F, IsAnnularBand (𝓡 2) b ∧ C.incl ∘ b = e := by
  let back : C.surface.carrier → F := invFunOn C.incl univ
  have hb : ∀ q, C.incl (back (e q)) = e q := fun q ↦ by
    obtain ⟨x, hx⟩ := hr ⟨q, rfl⟩
    exact invFunOn_eq ⟨x, mem_univ x, hx⟩
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (back ∘ e) := fun q ↦ by
    obtain ⟨x, hx⟩ := hr ⟨q, rfl⟩
    have h := TQFT.isLocalDiffeomorphAt_invFunOn isOpen_univ C.injective_incl.injOn (mem_univ x)
      (C.isLocalDiffeomorph_incl x)
    exact (hx ▸ h.contMDiffAt : ContMDiffAt (𝓡 2) (𝓡 2) ∞ back (e q)).comp q (he.contMDiff q)
  refine ⟨back ∘ e, ⟨hsm, fun x s ↦ congrArg back (he.periodic x s), fun p q h ↦ ?_, fun q ↦ ?_⟩,
    funext hb⟩
  · exact he.injective_mod p q (by rw [← hb p, ← hb q]; exact congrArg C.incl h)
  · have h := he.bijective_mfderiv q
    have hi : Bijective (mfderiv (𝓡 2) (𝓡 2) C.incl (back (e q))) := by
      have h := ((C.isLocalDiffeomorph_incl (back (e q))).mfderivToContinuousLinearEquiv
        (by simp)).bijective
      rwa [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
        at h
    rw [← show C.incl ∘ (back ∘ e) = e from funext hb, mfderiv_comp q
      ((C.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
      ((hsm q).mdifferentiableAt (by simp))] at h
    exact (hi.of_comp_iff' _).1 h

end EndCapping

omit [T2Space F] in
/-- A connected surface with a capping has disjoint bands, as many as the genus of the capped
surface, positive for a given coframing, with connected complement of the cores and off small
discs about the ends. -/
theorem exists_cores [ConnectedSpace F] [Finite ι] (C : EndCapping F ι)
    {Θ₀ : TangentBundle (𝓡 2) F → ℂ} (hΘ : IsCoframing Θ₀) :
    ∃ (g : ℕ) (e : Fin g → ℝ × ℝ → F), (∀ i, IsAnnularBand (𝓡 2) (e i)) ∧
      Pairwise (Disjoint on fun i ↦ range (e i)) ∧ IsConnected (coreCompl e) ∧
      HasEulerChar C.surface.carrier (2 - 2 * (g : ℤ)) ∧
      (∀ i x, IsPositiveFor Θ₀ (bandVector (e i) (x, (1, 0))) (bandVector (e i) (x, (0, 1)))) ∧
      ∃ ρ > (0 : ℝ), ∀ l v, ‖v‖ ≤ ρ → ∀ i, C.disc l v ∉ range (C.incl ∘ e i) := by
  classical
  have := C.connectedSpace
  -- a cut system of the capped surface
  obtain ⟨g, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface C.surface
  have : ConnectedSpace (HandlebodyProfile.Surface g) :=
    inferInstanceAs (ConnectedSpace (RegularFunction.ZeroSet _))
  obtain ⟨x₀, hx₀⟩ := StandardSurface.exists_isCutSystem (g := g)
  let x : Fin g → SimpleClosedCurve (𝓡 2) C.surface.carrier :=
    fun i ↦ (x₀ i).mapDiffeomorph D.symm
  have hx : IsCutSystem x := hx₀.mapDiffeomorph D.symm
  have hχ : HasEulerChar C.surface.carrier (2 - 2 * (g : ℤ)) :=
    (StandardSurface.hasEulerChar_surface g).of_homeomorph D.toHomeomorph.symm
  -- it is moved off the centres
  set U : Set C.surface.carrier := (⋃ i, (x i).range)ᶜ with hUdef
  have hUo : IsOpen U :=
    (isClosed_iUnion_of_finite fun i ↦ (x i).isCompact_range.isClosed).isOpen_compl
  obtain ⟨a, ha⟩ := hx.2.nonempty
  obtain ⟨c, -, hemb, hcU, -⟩ :=
    exists_modelSpace_embedding_subset (E := EuclideanSpace ℝ (Fin 2)) hUo ha
  obtain ⟨k, ⟨q⟩⟩ := Finite.exists_equiv_fin ι
  let p : ι → C.surface.carrier := fun l ↦ c (Infinite.natEmbedding _ (q l : ℕ))
  have hp : Injective p := hemb.injective.comp
    ((Infinite.natEmbedding _).injective.comp (Fin.val_injective.comp q.injective))
  have hcentre : Injective fun l ↦ C.disc l 0 := fun l l' h ↦ by_contra fun hne ↦
    disjoint_left.1 (C.disjoint_disc hne) ⟨0, rfl⟩ ⟨0, h.symm⟩
  obtain ⟨h, hh, hhp⟩ := exists_isIsotopicToIdIn_apply_eq_finite le_rfl hp hcentre
  obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
  let y : Fin g → SimpleClosedCurve (𝓡 2) C.surface.carrier := fun i ↦ (x i).mapDiffeomorph φ
  have hy : IsCutSystem y := hx.mapDiffeomorph φ
  set P := range fun l ↦ C.disc l 0 with hP
  have hyP : Disjoint (⋃ i, (y i).range) P := disjoint_right.2 fun z ⟨l, hl⟩ hz ↦ by
    simp only [y, SimpleClosedCurve.range_mapDiffeomorph, ← image_iUnion] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hwz' : φ w = φ (p l) := by rw [hwz, hhp]; exact hl.symm
    exact hcU ⟨_, rfl⟩ (φ.injective hwz' ▸ hw)
  obtain ⟨Wy, Wp, hWy, hWp, hyW, hPW, hW⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_iUnion fun i ↦ (y i).isCompact_range) (finite_range _).isCompact hyP
  obtain ⟨W, hWo, hyW', hWd⟩ := exists_disjoint_nhds hy.1
  choose b hb hb0 hbW using fun i ↦ (y i).exists_band_subset C.surface.orientation
    ((hWo i).inter hWy) (subset_inter (hyW' i) ((subset_iUnion (fun i ↦ (y i).range) i).trans hyW))
  have : Nonempty F := ConnectedSpace.toNonempty
  choose e₀ he₀ hce using fun i ↦ C.exists_band_incl_comp_eq (hb i) (fun z hz ↦ by
    rw [C.range_incl]
    exact fun hzP ↦ disjoint_left.1 hW (hbW i hz).2 (hPW hzP))
  -- each is made positive
  have hflip : ∀ i, IsAnnularBand (𝓡 2) fun p : ℝ × ℝ ↦ e₀ i (p.1, -p.2) := fun i ↦
    isAnnularBand_comp_height (he₀ i) contDiff_neg neg_injective
      fun s ↦ by simp
  let e : Fin g → ℝ × ℝ → F := fun i ↦
    if ∀ x, IsPositiveFor Θ₀ (bandVector (e₀ i) (x, (1, 0))) (bandVector (e₀ i) (x, (0, 1)))
    then e₀ i else fun p ↦ e₀ i (p.1, -p.2)
  have he : ∀ i, IsAnnularBand (𝓡 2) (e i) := fun i ↦ by
    simp only [e]
    split
    · exact he₀ i
    · exact hflip i
  have her : ∀ i, range (C.incl ∘ e i) ⊆ W i ∩ Wy := fun i ↦ by
    refine Subset.trans ?_ (hbW i)
    rw [← hce i]
    simp only [e]
    split
    · rfl
    · rintro _ ⟨p, rfl⟩
      exact ⟨(p.1, -p.2), rfl⟩
  have he0 : ∀ i t, C.incl (e i (t, 0)) = y i t := fun i t ↦ by
    rw [← hb0 i t, ← hce i]
    simp only [e]
    split <;> simp
  refine ⟨g, e, he, fun i j hij ↦ ?_, ?_, hχ, fun i ↦ ?_, ?_⟩
  · refine disjoint_left.2 fun z ⟨p, hp⟩ ⟨p', hp'⟩ ↦ disjoint_left.1 (hWd hij)
      (her i ⟨p, rfl⟩).1 ?_
    rw [comp_apply, hp, ← hp']
    exact (her j ⟨p', rfl⟩).1
  · have himg : C.incl '' coreCompl e = (⋃ i, (y i).range)ᶜ \ P := by
      ext z
      simp only [coreCompl, mem_image, mem_ofPred_eq, Set.mem_sdiff, mem_compl_iff, mem_iUnion,
        SimpleClosedCurve.range, mem_range, not_exists]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨fun i t ht ↦ hu i t (C.injective_incl ((he0 i t).trans ht)), ?_⟩
        rw [hP, ← mem_compl_iff, ← C.range_incl]
        exact mem_range_self u
      · rintro ⟨hz, hzP⟩
        obtain ⟨u, rfl⟩ : z ∈ range C.incl := by rwa [C.range_incl]
        exact ⟨u, fun i t ht ↦ hz i t (by rw [← ht]; exact (he0 i t).symm), rfl⟩
    have hcon : IsConnected (C.incl '' coreCompl e) := himg ▸ isConnected_sdiff_finite
      (isClosed_iUnion_of_finite fun i ↦ (y i).isCompact_range.isClosed).isOpen_compl hy.2
      (finite_range _)
    exact ⟨image_nonempty.1 hcon.nonempty,
      (C.isLocalDiffeomorph_incl.isLocalHomeomorph.isOpenEmbedding_of_injective
        C.injective_incl).isEmbedding.isInducing.isPreconnected_image.1 hcon.isPreconnected⟩
  · simp only [e]
    split
    · assumption
    · rename_i hn
      exact (isPositiveFor_or_flip hΘ (he₀ i)).resolve_left hn
  · have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ l, C.disc l v ∈ Wp :=
      eventually_all.2 fun l ↦ (C.isLocalDiffeomorph_disc l).contMDiff.continuous.continuousAt
        (hWp.mem_nhds (hPW ⟨l, rfl⟩))
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
    exact ⟨ρ, hρ, fun l v hv i hm ↦
      disjoint_left.1 hW (her i hm).2 (hball (mem_closedBall_zero_iff.2 hv) l)⟩

end CobordismLow

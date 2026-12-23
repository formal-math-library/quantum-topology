/-
Residual finiteness along tori from the boundary quotients of the pieces.
-/
import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Cut
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Piece
import Canon.Lemmas.Topology.CircleClass
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.TorusDecomposition.Proofs.ProductLeftOut

/-!
# The pieces of a cut

The complement of a collared set deformation retracts onto the manifold cut along it.  So the
group of a piece of the complement is that of a compact piece, and the groups of its ends are
groups of boundary components of that piece.  Hence a manifold cut along tori has a residually
finite group as soon as each of its compact pieces has boundary quotients.

## Main results

* `Canon.TwoSidedCut.exists_piece_hom`: the group of a piece with its ends.
* `Canon.TwoSidedCut.residuallyFinite_of_hasBoundaryQuotients`: the criterion on compact pieces.
* `Manifold3.residuallyFinite_of_isTorusDecomposition`: the criterion along a torus decomposition.
-/

noncomputable section

open Set Topology Function FundamentalGroup
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusUniqueness (cutSet IsToralPiece)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] (C : TwoSidedCut M) {x₀ : M}

/-- The complement of a collared set deformation retracts onto the cut manifold. -/
theorem exists_homotopy_cutSet :
    ∃ (r : C(↥C.surfaceᶜ, ↥C.surfaceᶜ)) (F : (ContinuousMap.id ↥C.surfaceᶜ).Homotopy r),
      (∀ y, (r y : M) ∈ cutSet C.collar) ∧
        ∀ y : ↥C.surfaceᶜ, (y : M) ∈ cutSet C.collar → ∀ t, F (t, y) = y := by
  classical
  have hc := C.isOpenEmbedding
  -- the height in the collar, pushed out of the band
  let g : ℝ → ℝ → ℝ := fun t u => u * (1 - t + t / min 1 |u|)
  have hfac : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, u ≠ 0 → 1 ≤ 1 - t + t / min 1 |u| := by
    intro t ht u hu
    have hm : 0 < min 1 |u| := lt_min one_pos (abs_pos.2 hu)
    have : t ≤ t / min 1 |u| := le_div_self ht.1 hm (min_le_left _ _)
    linarith
  have hg0 : ∀ u, g 0 u = u := fun u => by simp [g]
  have hg1 : ∀ t u, 1 ≤ |u| → g t u = u := fun t u h => by simp [g, min_eq_left h]
  have hgne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, u ≠ 0 → g t u ≠ 0 := fun t ht u hu =>
    mul_ne_zero hu (ne_of_gt (lt_of_lt_of_le one_pos (hfac t ht u hu)))
  have hgout : ∀ u, u ≠ 0 → g 1 u ∉ Ioo (-1 : ℝ) 1 := fun u hu h => by
    refine absurd (abs_lt.2 h) (not_lt.2 ?_)
    rcases le_or_gt 1 |u| with h1 | h1
    · rwa [hg1 1 u h1]
    · simp [g, min_eq_right h1.le, abs_mul, abs_inv, ne_of_gt (abs_pos.2 hu)]
  let G : I × M → M := fun q => extend C.collar (fun p => C.collar (p.1, g q.1 p.2)) id q.2
  have hGon : ∀ (t : I) p, G (t, C.collar p) = C.collar (p.1, g t p.2) := fun t p =>
    hc.injective.extend_apply _ _ p
  have hGoff : ∀ (t : I) y, y ∈ cutSet C.collar → G (t, y) = y := fun t y hy => by
    by_cases h : y ∈ range C.collar
    · obtain ⟨p, rfl⟩ := h
      rw [hGon, hg1 _ _ (not_lt.1 fun h => hy ⟨p, abs_lt.1 h, rfl⟩)]
    · exact extend_apply' _ _ y h
  have hne : ∀ p, C.collar p ∈ C.surfaceᶜ → p.2 ≠ 0 := fun p hp h =>
    hp (C.collar_mem_surface_iff.2 h)
  have hmem : ∀ (t : I) (y : ↥C.surfaceᶜ), G (t, y) ∈ C.surfaceᶜ := fun t y hy => by
    by_cases h : (y : M) ∈ range C.collar
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hGon, C.collar_mem_surface_iff] at hy
      exact hgne t t.2 p.2 (hne p (hp.symm ▸ y.2)) hy
    · rw [show G (t, (y : M)) = y from extend_apply' _ _ _ h] at hy
      exact y.2 hy
  have hcut : ∀ y : ↥C.surfaceᶜ, G (1, y) ∈ cutSet C.collar := fun y => by
    by_cases h : (y : M) ∈ cutSet C.collar
    · rwa [hGoff 1 y h]
    obtain ⟨p, -, hp⟩ := not_notMem.1 h
    rw [← hp, hGon]
    rintro ⟨q, hq, he⟩
    rw [hc.injective he] at hq
    exact hgout p.2 (hne p (hp.symm ▸ y.2)) hq
  have hcl := NormalSurfaces.TorusUniqueness.isClosed_band C.isCompact hc
  have hcont : Continuous fun q : I × ↥C.surfaceᶜ => G (q.1, (q.2 : M)) := by
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    refine ContinuousAt.comp (x := (t, y)) (g := G) ?_ (by fun_prop)
    show ContinuousAt G (t, (y : M))
    by_cases hy : (y : M) ∈ range C.collar
    · obtain ⟨p, hp⟩ := hy
      rw [← hp]
      refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (t, p))).1 ?_
      rw [show G ∘ Prod.map id C.collar = fun q : I × (↥C.surface × ℝ) =>
        C.collar (q.2.1, g q.1 q.2.2) from funext fun q => hGon q.1 q.2]
      refine hc.continuous.continuousAt.comp (ContinuousAt.prodMk (by fun_prop) ?_)
      have hp0 : min (1 : ℝ) |p.2| ≠ 0 :=
        ne_of_gt (lt_min one_pos (abs_pos.2 (hne p (hp.symm ▸ y.2))))
      exact ContinuousAt.mul (by fun_prop) (ContinuousAt.add (by fun_prop)
        (ContinuousAt.div (by fun_prop) (by fun_prop) hp0))
    · refine continuousAt_snd.congr (Filter.eventually_of_mem
        ((continuous_snd (X := I)).continuousAt.preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h))) fun q hq => ?_)
      exact (hGoff q.1 q.2 fun ⟨p, hp, e⟩ => hq ⟨p, Ioo_subset_Icc_self hp, e⟩).symm
  refine ⟨⟨fun y => ⟨G (1, y), hmem 1 y⟩,
      (hcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    { toFun := fun q => ⟨G (q.1, q.2), hmem q.1 q.2⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun y => Subtype.ext ?_
      map_one_left := fun y => rfl }, hcut, fun y hy t => Subtype.ext (hGoff t y hy)⟩
  show G (0, (y : M)) = y
  by_cases h : (y : M) ∈ range C.collar
  · obtain ⟨p, hp⟩ := h
    rw [← hp, hGon, show ((0 : I) : ℝ) = 0 from rfl, hg0]
  · exact extend_apply' _ _ _ h

/-- **The group of a piece.**  The group of a piece of the complement is the injective image of
the group of a compact piece, and the groups of its ends are images of boundary groups. -/
theorem exists_piece_hom (hinj : IsPi1Injective C.surfaceᶜ) {A : Set M} (hA : IsClosed A)
    (hAc : Disjoint A (range C.collar))
    (hbd : ∀ p ∈ cutSet C.collar,
      manifoldBoundary 3 ↥(connectedComponentIn (cutSet C.collar) p) =
        Subtype.val ⁻¹' (C.collar '' {q | q.2 = 1 ∨ q.2 = -1} ∪ A))
    {x : M} (hx : x ∈ C.surfaceᶜ) (γ : Path x₀ x) :
    ∃ (p : M) (hp : p ∈ cutSet C.collar)
      (ψ : FundamentalGroup ↥(connectedComponentIn (cutSet C.collar) p)
        ⟨p, mem_connectedComponentIn hp⟩ →* FundamentalGroup M x₀),
      Injective ψ ∧ ψ.range = CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ ∧
        ∀ E, C.IsEndSubgroup γ E → ∃ j, (_root_.Manifold3.boundaryGroup j).map ψ = E := by
  obtain ⟨r, F, hr, hfix⟩ := C.exists_homotopy_cutSet
  set x' : ↥C.surfaceᶜ := ⟨x, hx⟩
  set p : M := (r x' : M)
  have hp : p ∈ cutSet C.collar := hr x'
  set P := connectedComponentIn (cutSet C.collar) p with hP
  have hPsub : P ⊆ cutSet C.collar := connectedComponentIn_subset _ _
  set p₀ : P := ⟨p, mem_connectedComponentIn hp⟩
  have hcutS : cutSet C.collar ⊆ C.surfaceᶜ := fun y hy hyS =>
    hy ⟨(⟨y, hyS⟩, 0), by norm_num, C.collar_zero _⟩
  let ι : C(P, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let vU : C(↥C.surfaceᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let vZ : C(↥(cutSet C.collar), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : C(P, ↥(cutSet C.collar)) := ⟨inclusion hPsub, continuous_inclusion hPsub⟩
  let j : C(P, ↥C.surfaceᶜ) :=
    ⟨inclusion (hPsub.trans hcutS), continuous_inclusion (hPsub.trans hcutS)⟩
  let ρ : C(↥C.surfaceᶜ, ↥(cutSet C.collar)) := ⟨fun y => ⟨r y, hr y⟩, by fun_prop⟩
  have hfix' : ∀ y : ↥C.surfaceᶜ, (y : M) ∈ cutSet C.collar → r y = y := fun y hy =>
    (F.apply_one y).symm.trans (hfix y hy 1)
  have hk : Bijective (FundamentalGroup.map k p₀) :=
    bijective_map_inclusion_of_connectedComponentIn_subset hPsub (mem_connectedComponentIn hp)
      subset_rfl
  let ζ : Path x p := (F.evalAt x').map continuous_subtype_val
  have hkey : ∀ a : FundamentalGroup ↥C.surfaceᶜ x',
      FundamentalGroup.map (vU.comp r) x' a =
        fundamentalGroupMulEquivOfPath ζ (FundamentalGroup.map vU x' a) := fun a => by
    rw [map_comp_apply, map_eq_mulEquivOfPath_of_homotopy F x' a, map_id_apply]
    exact map_fundamentalGroupMulEquivOfPath vU _ a
  let ψ : FundamentalGroup P p₀ →* FundamentalGroup M x₀ :=
    (fundamentalGroupMulEquivOfPath (γ.trans ζ)).symm.toMonoidHom.comp
      (FundamentalGroup.map ι p₀)
  have hψapp : ∀ m, ψ m =
      (fundamentalGroupMulEquivOfPath (γ.trans ζ)).symm (FundamentalGroup.map ι p₀ m) :=
    fun m => rfl
  have hsymm : ∀ {u v w : M} (q : Path u v) (q' : Path v w) (z : FundamentalGroup M w),
      (fundamentalGroupMulEquivOfPath (q.trans q')).symm z =
        (fundamentalGroupMulEquivOfPath q).symm ((fundamentalGroupMulEquivOfPath q').symm z) :=
    fun q q' z => by
      apply (fundamentalGroupMulEquivOfPath (q.trans q')).injective
      rw [MulEquiv.apply_symm_apply, fundamentalGroupMulEquivOfPath_trans,
        MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  refine ⟨p, hp, ψ, ?_, ?_, ?_⟩
  · refine (fundamentalGroupMulEquivOfPath (γ.trans ζ)).symm.injective.comp ?_
    have hj : Injective (FundamentalGroup.map j p₀) := by
      refine fundamentalGroup_map_injective_of_comp (g := ρ) ?_
      rw [show ρ.comp j = k from ContinuousMap.ext fun w => Subtype.ext (by
        show (r (j w) : M) = (j w : M)
        rw [hfix' (j w) (hPsub w.2)])]
      exact hk.1
    intro a b hab
    exact hj (hinj _ ((map_comp_apply vU j p₀ a).symm.trans
      (hab.trans (map_comp_apply vU j p₀ b))))
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨m, rfl⟩
      refine ⟨(fundamentalGroupMulEquivOfPath (F.evalAt x')).symm
        (FundamentalGroup.map j p₀ m), ?_⟩
      show (fundamentalGroupMulEquivOfPath γ).symm (FundamentalGroup.map vU x' _) = ψ m
      rw [hψapp, hsymm]
      refine congrArg _ ((fundamentalGroupMulEquivOfPath ζ).injective ?_)
      rw [MulEquiv.apply_symm_apply]
      refine (map_fundamentalGroupMulEquivOfPath vU (F.evalAt x') _).symm.trans ?_
      rw [MulEquiv.apply_symm_apply]
      exact (map_comp_apply vU j p₀ m).symm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨m, hm⟩ := hk.2 (FundamentalGroup.map ρ x' a)
      refine ⟨m, ?_⟩
      show ψ m = (fundamentalGroupMulEquivOfPath γ).symm (FundamentalGroup.map vU x' a)
      rw [hψapp, hsymm]
      refine congrArg _ ((fundamentalGroupMulEquivOfPath ζ).injective ?_)
      rw [MulEquiv.apply_symm_apply, ← hkey]
      refine (map_comp_apply vZ k p₀ m).trans ?_
      rw [hm]
      exact (map_comp_apply vZ ρ x' a).symm
  · rintro E ⟨s, a, η, δ, ha, hη, hδ, rfl⟩
    let e : M := C.collar (s, a)
    have he : e ∈ cutSet C.collar := fun ⟨q, hq, hqe⟩ => by
      rw [C.isOpenEmbedding.injective hqe] at hq
      rcases ha with rfl | rfl
      exacts [lt_irrefl _ hq.2, lt_irrefl _ hq.1]
    -- the path of the piece
    let ηU : Path x' (⟨e, hcutS he⟩ : ↥C.surfaceᶜ) :=
      { toFun := fun t => ⟨η t, hη t⟩
        continuous_toFun := η.continuous.subtype_mk _
        source' := Subtype.ext η.source
        target' := Subtype.ext η.target }
    have hre : (r ⟨e, hcutS he⟩ : M) = e := congrArg Subtype.val (hfix' _ he)
    let μM : Path p e := ((ηU.map r.continuous).map continuous_subtype_val).cast rfl hre.symm
    have hμP : ∀ t, μM t ∈ P := fun t =>
      (isPreconnected_range μM.continuous).subset_connectedComponentIn ⟨0, μM.source⟩
        (range_subset_iff.2 fun u => hr (ηU u)) ⟨t, rfl⟩
    have heP : e ∈ P := μM.target ▸ hμP 1
    let e₀ : P := ⟨e, heP⟩
    have he₀ : e₀ ∈ manifoldBoundary 3 P := by
      rw [hbd p hp]
      exact Or.inl ⟨(s, a), ha, rfl⟩
    let μ : Path p₀ e₀ :=
      { toFun := fun t => ⟨μM t, hμP t⟩
        continuous_toFun := μM.continuous.subtype_mk _
        source' := Subtype.ext μM.source
        target' := Subtype.ext μM.target }
    -- the square swept by the path
    have hcast : ∀ {u v v' : M} (h : v' = v) {q q' : Path u v}, q.Homotopic q' →
        (q.cast rfl h).Homotopic (q'.cast rfl h) := by
      rintro u v v' rfl q q' hq
      exact hq
    have htc : ∀ {u v w w' : M} (h : w' = w) (q : Path u v) (q' : Path v w),
        (q.trans q').cast rfl h = q.trans (q'.cast rfl h) := by
      rintro u v w w' rfl q q'
      rfl
    have hsq : η.Homotopic (ζ.trans μM) := by
      have h := hcast hre.symm ((Path.Homotopic.map_trans_evalAt F ηU).map vU)
      simp only [Path.map_trans] at h
      rw [htc, htc] at h
      have h1 : ((F.evalAt ⟨e, hcutS he⟩).map vU.continuous).cast rfl hre.symm = Path.refl e :=
        Path.ext (funext fun t => congrArg Subtype.val (hfix ⟨e, hcutS he⟩ he t))
      rw [h1] at h
      exact Path.Homotopic.trans ⟨(Path.Homotopy.transRefl η).symm⟩ h
    -- the push of the set to the end
    let valS : C(C.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let gS : C(C.surface, M) :=
      ⟨fun z => C.collar (z, a), C.isOpenEmbedding.continuous.comp (by fun_prop)⟩
    let K : valS.Homotopy gS :=
      { toFun := fun q => C.collar (q.2, (q.1 : ℝ) * a)
        continuous_toFun := C.isOpenEmbedding.continuous.comp (by fun_prop)
        map_zero_left := fun z => by simp [valS, C.collar_zero]
        map_one_left := fun z => by simp [gS] }
    let fib : Path (s : M) e := K.evalAt s
    have hout : qmk fib = C.out s a := by
      refine congrArg qmk (Path.ext (funext fun t => ?_))
      show C.collar (s, (t : ℝ) * a) = _
      simp [fibrePath_apply, AffineMap.lineMap_apply_ring']
    have hpath : (δ.trans fib).Homotopic ((γ.trans ζ).trans μM) := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, hδ, hout, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.eq.2 hsq, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc]
    -- both groups are read from the loops at the end
    have hE : ∀ l : FundamentalGroup C.surface s,
        (fundamentalGroupMulEquivOfPath δ).symm (FundamentalGroup.map valS s l) =
          (fundamentalGroupMulEquivOfPath (δ.trans fib)).symm (FundamentalGroup.map gS s l) :=
      fun l => by rw [hsymm, map_eq_mulEquivOfPath_of_homotopy K s l, MulEquiv.symm_apply_apply]
    let b₀ : manifoldBoundary 3 P := ⟨e₀, he₀⟩
    let ιB : C(manifoldBoundary 3 P, M) := ⟨fun z => z.1.1, by fun_prop⟩
    have hB : ∀ l : FundamentalGroup (manifoldBoundary 3 P) b₀,
        ψ ((fundamentalGroupMulEquivOfPath μ).symm
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ b₀ l)) =
          (fundamentalGroupMulEquivOfPath (δ.trans fib)).symm
            (FundamentalGroup.map ιB b₀ l) := fun l => by
      rw [fundamentalGroupMulEquivOfPath_congr hpath, hsymm, hψapp]
      refine congrArg _ ((fundamentalGroupMulEquivOfPath μM).injective ?_)
      rw [MulEquiv.apply_symm_apply]
      refine (map_fundamentalGroupMulEquivOfPath ι μ _).symm.trans ?_
      rw [MulEquiv.apply_symm_apply]
      exact (map_comp_apply ι ⟨Subtype.val, continuous_subtype_val⟩ b₀ l).symm
    refine ⟨⟨b₀, μ⟩, le_antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      induction l using Quotient.inductionOn with | _ q => ?_
      -- the loop stays at its end
      let W : ℝ → Set M := fun c => C.collar '' {z | z.2 = c}
      have hWc : ∀ c, IsClosed (W c) := fun c => by
        have := isCompact_iff_compactSpace.1 C.isCompact
        rw [show W c = range fun z : C.surface => C.collar (z, c) from Set.ext fun y =>
          ⟨fun ⟨⟨z, u⟩, hu, h⟩ => ⟨z, by rw [← h, show u = c from hu]⟩,
            fun ⟨z, h⟩ => ⟨(z, c), rfl, h⟩⟩]
        exact (isCompact_range (C.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
      have hsplit : ∀ t, (ιB (q t) : M) ∈ W a ∨ (ιB (q t) : M) ∈ W (-a) ∪ A := fun t => by
        rcases (hbd p hp).subset (q t).2 with ⟨z, hz, h⟩ | h
        · rcases hz with hz | hz <;> rcases ha with rfl | rfl
          exacts [.inl ⟨z, hz, h⟩, .inr (.inl ⟨z, by simpa using hz, h⟩),
            .inr (.inl ⟨z, by simpa using hz, h⟩), .inl ⟨z, hz, h⟩]
        · exact .inr (.inr h)
      have hW : ∀ t, ιB (q t) ∈ W a := by
        let Q : Set I := (fun t => ιB (q t)) ⁻¹' W a
        have hcq : Continuous fun t => ιB (q t) := ιB.continuous.comp q.continuous
        have hQ : Q = ((fun t => ιB (q t)) ⁻¹' (W (-a) ∪ A))ᶜ := by
          ext t
          refine ⟨fun h h' => ?_, fun h => (hsplit t).resolve_right h⟩
          obtain ⟨z, hz, hzt⟩ : ιB (q t) ∈ W a := h
          rcases h' with ⟨z', hz', hzt'⟩ | h'
          · rw [C.isOpenEmbedding.injective (hzt.trans hzt'.symm)] at hz
            have : a = -a := hz.symm.trans hz'
            rcases ha with rfl | rfl <;> norm_num at this
          · exact disjoint_left.1 hAc h' ⟨z, hzt⟩
        have hQu : Q = univ := IsClopen.eq_univ
          ⟨(hWc a).preimage hcq,
            hQ ▸ (((hWc (-a)).union hA).preimage hcq).isOpen_compl⟩
          ⟨0, (s, a), rfl, (congrArg ιB q.source).symm⟩
        exact fun t => hQu.superset (mem_univ t)
      have hrange : ∀ t, ιB (q t) ∈ range C.collar := fun t => image_subset_range _ _ (hW t)
      let f : I → C.surface := fun t => (C.coord ⟨ιB (q t), hrange t⟩).1
      have hf : ∀ t, C.collar (f t, a) = ιB (q t) := fun t => by
        obtain ⟨⟨z, u⟩, hu, h⟩ := hW t
        have hu' : u = a := hu
        subst hu'
        have h2 : C.coord ⟨ιB (q t), hrange t⟩ = (z, u) :=
          C.isOpenEmbedding.injective ((C.collar_coord _).trans h.symm)
        show C.collar ((C.coord _).1, u) = _
        rw [h2, h]
      have hend : ∀ t, (ιB (q t) : M) = e → f t = s := fun t ht =>
        congrArg Prod.fst (C.isOpenEmbedding.injective ((hf t).trans ht))
      let qS : Path s s :=
        { toFun := f
          continuous_toFun := continuous_fst.comp (C.continuous_coord.comp
            ((ιB.continuous.comp q.continuous).subtype_mk hrange))
          source' := hend 0 (by rw [q.source]; rfl)
          target' := hend 1 (by rw [q.target]; rfl) }
      refine ⟨fromPath (qmk qS), ?_⟩
      show (fundamentalGroupMulEquivOfPath δ).symm _ = _
      rw [hE]
      refine Eq.trans ?_ (hB _).symm
      exact congrArg _ (congrArg qmk (Path.ext (funext hf)))
    · rintro _ ⟨l, rfl⟩
      induction l using Quotient.inductionOn with | _ q => ?_
      have hqP : ∀ t, C.collar (q t, a) ∈ P := fun t => by
        rw [show P = connectedComponentIn (cutSet C.collar) e from connectedComponentIn_eq heP]
        refine (isPreconnected_range
          (gS.continuous.comp q.continuous)).subset_connectedComponentIn
            ⟨0, by simp [gS, q.source, e]⟩ ?_ ⟨t, rfl⟩
        rintro _ ⟨u, rfl⟩ ⟨z, hz, hzu⟩
        rw [C.isOpenEmbedding.injective hzu] at hz
        rcases ha with rfl | rfl
        exacts [lt_irrefl _ hz.2, lt_irrefl _ hz.1]
      let qB : Path b₀ b₀ :=
        { toFun := fun t => ⟨⟨C.collar (q t, a), hqP t⟩,
            (hbd p hp).superset (Or.inl ⟨(q t, a), ha, rfl⟩)⟩
          continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
            (gS.continuous.comp q.continuous) _) _
          source' := Subtype.ext (Subtype.ext (by simp [b₀, e₀, e]))
          target' := Subtype.ext (Subtype.ext (by simp [b₀, e₀, e])) }
      refine ⟨_, ⟨fromPath (qmk qB), rfl⟩, ?_⟩
      refine (hB _).trans (Eq.trans ?_ (hE (fromPath (qmk q))).symm)
      exact congrArg _ (congrArg qmk (Path.ext (funext fun t => rfl)))

/-- **The criterion on the compact pieces.** -/
theorem residuallyFinite_of_hasBoundaryQuotients [CompactSpace M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hinj : IsPi1Injective C.surfaceᶜ) {A : Set M} (hA : IsClosed A)
    (hAc : Disjoint A (range C.collar))
    (hbd : ∀ p ∈ cutSet C.collar,
      manifoldBoundary 3 ↥(connectedComponentIn (cutSet C.collar) p) =
        Subtype.val ⁻¹' (C.collar '' {q | q.2 = 1 ∨ q.2 = -1} ∪ A))
    (hpieces : ∀ p (hp : p ∈ cutSet C.collar), _root_.Manifold3.HasBoundaryQuotients
      (⟨p, mem_connectedComponentIn hp⟩ : ↥(connectedComponentIn (cutSet C.collar) p))) :
    Group.ResiduallyFinite (FundamentalGroup M x₀) := by
  classical
  refine C.residuallyFinite_fundamentalGroup hloc (l := Nat.primePairs)
    fun x hx γ S T hS hT => ?_
  obtain ⟨p, hp, ψ, hψ, hrange, hend⟩ := C.exists_piece_hom hinj hA hAc hbd hx γ
  choose jE hjE using hend
  have hmem : ∀ {g}, g ∈ CharacterVariety.pi1Image C.surfaceᶜ ⟨x, hx⟩ γ → ∃ m, ψ m = g :=
    fun hg => (hrange.symm ▸ hg :)
  choose pre hpre using fun q : {q // q ∈ T} => hmem (hT q.1 q.2).2.1
  refine (hpieces p hp (S.preimage ψ hψ.injOn)
    (T.attach.image fun q => (jE q.1.1 (hT q.1 q.2).1, pre q)) ?_ ?_).mono ?_
  · rw [Finset.mem_preimage, map_one]
    exact fun h => (hS 1 h).1 rfl
  · intro q hq
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hq
    intro h
    have h' : ψ (pre q') ∈ (_root_.Manifold3.boundaryGroup (jE q'.1.1 (hT q'.1 q'.2).1)).map ψ :=
      ⟨_, h, rfl⟩
    rw [hjE, hpre] at h'
    exact (hT q'.1 q'.2).2.2 h'
  rintro n ⟨K, hKn, hKf, hKP, hKS, hKT⟩
  refine ⟨K.map ψ, hrange ▸ Subgroup.map_le_range ψ K, ?_, ?_, fun E hE g => ?_, fun s hs h => ?_,
    fun q hq g hg h => ?_⟩
  · refine ⟨fun g hg u => ?_⟩
    obtain ⟨m, hm, hmg⟩ := hg
    obtain ⟨v, hv⟩ := hmem u.2
    exact ⟨v * m * v⁻¹, hKn.conj_mem m hm v, by
      simp only [map_mul, map_inv, hv, hmg]
      rfl⟩
  · rw [← hrange]
    have he : (K.map ψ).subgroupOf ψ.range = K.map (MonoidHom.ofInjective hψ).toMonoidHom := by
      ext u
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.mem_map]
      exact exists_congr fun m => and_congr_right fun _ =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [he]
    exact ⟨(Subgroup.index_map_equiv K (MonoidHom.ofInjective hψ)).trans_ne hKf.index_ne_zero⟩
  · rw [← hjE E hE]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, m', hm', hmm⟩
      rw [hψ hmm] at hm'
      obtain ⟨y, hy, rfl⟩ := (hKP _ m hm').1 hm
      exact ⟨ψ y, ⟨y, hy, rfl⟩, (map_pow ψ y n).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hyn := Subgroup.pow_mem _ hy n
      exact ⟨⟨y ^ n, (hKP _ _ hyn).2 ⟨y, hy, rfl⟩, map_pow ψ y n⟩, y ^ n, hyn, map_pow ψ y n⟩
  · obtain ⟨m, hm, rfl⟩ := h
    exact hKS m (Finset.mem_preimage.2 hs) hm
  · obtain ⟨m, hm, rfl⟩ := hg
    refine hKT _ (Finset.mem_image.2 ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩) ?_
    obtain ⟨u, hu, hue⟩ : (ψ m)⁻¹ * q.2 ∈
        (_root_.Manifold3.boundaryGroup (jE q.1 (hT q hq).1)).map ψ := by
      rw [hjE]
      exact h
    show pre ⟨q, hq⟩ ∈ _
    rw [show pre ⟨q, hq⟩ = m * u from hψ (by rw [hpre, map_mul, hue, mul_inv_cancel_left])]
    exact Subgroup.mul_mem_sup hm hu

end Canon.TwoSidedCut

namespace Manifold3

open scoped Manifold ContDiff

/-- **Residual finiteness along a torus decomposition.**  The group of an irreducible orientable
manifold with toral boundary is residually finite if every toral piece in it that is Seifert fibred
or atoroidal has boundary quotients at a point. -/
theorem residuallyFinite_of_isTorusDecomposition {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty)
    (hpiece : ∀ (X : Type) [TopologicalSpace X] (f : X → M), IsEmbedding f → IsToralPiece X →
      (Nonempty (SeifertFibration X) ∨ IsAtoroidal X) → ∃ x : X, HasBoundaryQuotients x)
    (x₀ : M) : Group.ResiduallyFinite (FundamentalGroup M x₀) := by
  have hfin := NormalSurfaces.TorusFamily.finite h
  have hd := NormalSurfaces.TorusFamily.pairwiseDisjoint h
  have hinc := fun S (hS : S ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hS
  have hcpt := fun S (hS : S ∈ 𝒯) => NormalSurfaces.TorusFamily.isCompact (hinc S hS)
  obtain ⟨c, hc, h0, -⟩ := NormalSurfaces.TorusFamily.exists_collar h
  have hint : range c ⊆ (𝓡∂ 3).interior M := range_subset_iff.2 fun p => by
    rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact fun hp => hp (NormalSurfaces.TorusUniqueness.collar_mem_interior hfin hd hinc hc p)
  let C : Canon.TwoSidedCut M := ⟨⋃₀ 𝒯, c, hfin.isCompact_sUnion hcpt, hc, h0⟩
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have := hMt.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hSinj : Canon.IsPi1Injective C.surface := Canon.isPi1Injective_sUnion hfin
    (fun S hS => (hcpt S hS).isClosed) hd fun S hS =>
      NormalSurfaces.TorusFamily.isPi1Injective (hinc S hS)
  refine C.residuallyFinite_of_hasBoundaryQuotients
    (fun z => Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) z)
    (C.isPi1Injective_compl hMt hSinj) (A := (𝓡∂ 3).boundary M) ?_ ?_
    (fun p hp => NormalSurfaces.TorusUniqueness.manifoldBoundary_piece C.isCompact hc hp)
    fun p hp => ?_
  · exact Canon.manifoldBoundary_eq_boundary (n := 3) (M := M) ▸ Canon.isClosed_manifoldBoundary
  · refine disjoint_right.2 ?_
    rintro _ ⟨q, rfl⟩
    exact NormalSurfaces.TorusUniqueness.notMem_boundary_band hint q
  · obtain ⟨hP, hk⟩ :=
      NormalSurfaces.TorusUniqueness.piece_of_collar hM hirr hbd h hne hc h0 hint hp
    have := hP.connectedSpace
    have := hP.isOrientableManifold.1.locallyPathConnectedSpace
    have := pathConnectedSpace_iff_connectedSpace.2 hP.connectedSpace
    obtain ⟨y, hy⟩ := hpiece _ Subtype.val IsEmbedding.subtypeVal hP hk
    exact hasBoundaryQuotients_of_path (PathConnectedSpace.somePath y _) hy

end Manifold3

end

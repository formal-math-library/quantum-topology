/-
The space of a Heegaard splitting as an image of the state space of the standard handlebody,
over any ring.
-/
import Canon.Bridge.Proofs.Export.TQFT.RoundedRadical
import Canon.Bridge.Proofs.Export.TQFT.RoundedSplitting
import Canon.Bridge.Proofs.Export.TQFT.SplittingFiniteness
import Canon.Bridge.Proofs.Heegaard.Waldhausen.SphereIsotopy
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Waldhausen.Classification
import Canon.Bridge.Proofs.Waldhausen.Homeomorphism
import Canon.Bridge.Proofs.Waldhausen.WeakReducible
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates

/-!
# A splitting as the standard one

By Waldhausen's theorem a diffeomorphism of the sphere carries the rounded handlebody onto the
first handlebody of any Heegaard splitting of its genus.  So the standard handlebody is carried
onto that side by a diffeomorphism under which a skein that pairs to zero outside it does so with
the second side, over every ring and at every parameter.

## Main results

* `Export.exists_standardSide`: the diffeomorphism, through a chart of the sphere.
* `Export.exists_stateSpace_surjection`: the map of the state space onto that of the splitting.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Export

open Canon Canon.BHMVPlanar Canon.HandlebodyProfile Skein.OtherBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : WRT.HeegaardSplitting oF g)

/-- A Heegaard splitting is the pair of sides of a free splitting, the first handlebody being
the positive side. -/
theorem exists_isFreeSplitting :
    ∃ k : SphereThree → ℝ, WaldhausenSphere.IsFreeSplitting k ∧
      WaldhausenSphere.HasGenus k g ∧ {x | 0 < k x} = (s.lower : Set SphereThree) := by
  have : ConnectedSpace (Surface g) := (StandardSurface.isSurfaceOfType g).connectedSpace
  have : ConnectedSpace (StandardCollar.surface g).carrier := ‹ConnectedSpace (Surface g)›
  have htop := s.isHeegaardSplitting
  have ho := Bridge.isHeegaardSplitting_iff_other.1 htop
  obtain ⟨h, ψ, -⟩ := ho.isHandlebody_left.exists_isSideParametrisation
    ho.inter_eq_boundary_left
  obtain ⟨e, -⟩ := WRT.exists_homeomorph_inter_of_bicollar s.isLocalDiffeomorph s.injective
    s.image_zero
  let ψF : Surface g ≃ₜ F := ψ.trans e.symm
  have : T2Space F := ψF.t2Space
  obtain ⟨φ, -⟩ := exists_diffeomorph_areIsotopic ψF
  obtain ⟨k, hk, -, hcl, hpos, hzero, -⟩ :=
    IsSideCollar.exists_regularSide (S := StandardCollar.surface g) (s.isSideCollar φ)
  rw [s.closure_lower] at hcl
  have hnp : {x | k x ≤ 0} = (s.lower : Set SphereThree)ᶜ := by
    rw [← hpos]
    ext x
    simp
  have hinter : {x | k x = 0} = ((s.upper : Set SphereThree)ᶜ ∩ (s.lower : Set SphereThree)ᶜ) := by
    rw [← hcl, ← hnp]
    ext x
    simp [le_antisymm_iff, and_comm]
  have hb₁ : Canon.IsHandlebody g {x | 0 ≤ k x} := hcl.symm ▸ ho.isHandlebody_left
  have hb₂ : Canon.IsHandlebody g {x | k x ≤ 0} := hnp.symm ▸ ho.isHandlebody_right
  refine ⟨k, ⟨hk.contMDiff, hk.regular, hk.isConnected_zeros,
    isPathConnected_iff_pathConnectedSpace.2 hb₁.pathConnectedSpace,
    isPathConnected_iff_pathConnectedSpace.2 hb₂.pathConnectedSpace, fun x => ?_, fun x => ?_⟩,
    Surface.IsOfType.of_homeomorph htop.isOfType_inter (Homeomorph.setCongr hinter.symm), hpos⟩
  · obtain ⟨a⟩ := hb₁.nonempty_mulEquiv_freeGroup x
    exact IsFreeGroup.ofMulEquiv a
  · obtain ⟨a⟩ := hb₂.nonempty_mulEquiv_freeGroup x
    exact IsFreeGroup.ofMulEquiv a

/-- A diffeomorphism of the sphere carries the inside of the rounded handlebody onto the first
handlebody. -/
theorem exists_diffeomorph_rounded :
    ∃ Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      Φ '' (toSphereThree '' {q | 0 < HandlebodyProfile.rounded g q}) =
        (s.lower : Set SphereThree) ∧ Φ SphereThree.northPole ∈ s.upper := by
  obtain ⟨k, hk, hkg, hlow⟩ := exists_isFreeSplitting s
  obtain ⟨k₀, hk₀, hk₀g, hR, hR'⟩ := RoundedSplitting.exists_isFreeSplitting_rounded g
  have : SimplyConnectedSpace SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hred : ∀ f : SphereThree → ℝ, WaldhausenSphere.IsFreeSplitting f →
      WaldhausenSphere.IsWeaklyReducible f → WaldhausenSphere.IsReducible f := fun f hf hw =>
    WaldhausenSphere.isReducible_of_isWeaklyReducible
      (Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3)) hf hw
  obtain ⟨T, hT₁, hT₂, -⟩ := WaldhausenSphere.exists_motion
    (fun a b ha hag hb hbg => WaldhausenSphere.exists_homeomorph_sides hred ha hag hb hbg)
    hk₀ hk₀g hk hkg
  obtain ⟨ψ, -, hψ⟩ := Manifold3.exists_isotopy_of_motion T
  refine ⟨ψ 1, ?_, ?_⟩
  · have hst : toSphereThree = Knot.stereoInv := _root_.Knot.toSphereThree_eq_stereoInv
    have hin : {x | 0 < k₀ x} = toSphereThree '' {q | 0 < HandlebodyProfile.rounded g q} := by
      have hint : interior (Knot.stereoInv '' roundedRegion g) =
          Knot.stereoInv '' interior (roundedRegion g) := by
        refine Subset.antisymm (fun y hy => ?_)
          (interior_maximal (image_mono interior_subset)
            (Knot.isOpenEmbedding_stereoInv.isOpenMap _ isOpen_interior))
        obtain ⟨x, -, rfl⟩ := interior_subset hy
        refine ⟨x, interior_maximal (fun z hz => ?_)
          (isOpen_interior.preimage Knot.isOpenEmbedding_stereoInv.continuous) hy, rfl⟩
        exact Knot.isOpenEmbedding_stereoInv.injective.mem_set_image.1 (interior_subset hz)
      rw [show {x | 0 < k₀ x} = {x | k₀ x ≤ 0}ᶜ by ext x; simp, hR', closure_compl,
        compl_compl, hst, hint]
      rw [← self_sdiff_frontier, frontier_roundedRegion]
      congr 1
      ext q
      exact ⟨fun h => lt_of_le_of_ne (show 0 ≤ HandlebodyProfile.rounded g q from h.1) fun e => h.2 e.symm,
        fun (h : 0 < HandlebodyProfile.rounded g q) => ⟨h.le, h.ne'⟩⟩
    rw [← hin, ← hlow, show {x | 0 < k₀ x} = {x | k₀ x ≤ 0}ᶜ by ext x; simp,
      image_compl_eq (show Bijective ⇑(ψ 1) from (ψ 1).bijective), show ⇑(ψ 1) = T.toFun 1 from funext (hψ 1), hT₂]
    ext x
    simp
  · have hn : SphereThree.northPole ∉ {x | 0 ≤ k₀ x} := by
      rw [hR]
      rintro ⟨q, -, hq⟩
      exact toSphereThree_ne_northPole q ((congrFun _root_.Knot.toSphereThree_eq_stereoInv q).trans hq)
    by_contra hu
    refine hn ?_
    have hkv : 0 ≤ k ((ψ 1) SphereThree.northPole) := by
      by_contra! hlt
      exact hu (by
        by_contra hu'
        rcases (s.closure_lower.superset hu' : _ ∈ closure (s.lower : Set SphereThree)) with hc
        have : (ψ 1) SphereThree.northPole ∈ {x | 0 ≤ k x} :=
          closure_minimal (fun x hx => le_of_lt (show 0 < k x from hlow.superset hx))
            (isClosed_le continuous_const hk.contMDiff.continuous) hc
        exact hlt.not_ge this)
    obtain ⟨z, hz, hze⟩ := hT₁.superset (show (ψ 1) SphereThree.northPole ∈ {x | 0 ≤ k x} from hkv)
    rw [← hψ 1 z] at hze
    rwa [(ψ 1).injective hze] at hz

/-- Unsqueezing keeps the orientation of the open standard handlebody. -/
theorem isOrientationPreserving_unsqueeze (g : ℕ) :
    IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3)
      (fun q : standardHandlebodyUnion [g] => unsqueeze g q) := by
  let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1 / 2]
  have hfac : ∀ k, 1 / 2 < factor g k q₀ := fun k => by
    cases k with
    | none => simp [factor, q₀]; nlinarith [Nat.cast_nonneg (α := ℝ) g]
    | some i => simp [factor, q₀]; nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  have hmem : q₀ ∈ standardHandlebodyUnion [g] := mem_handlebody.2
    ⟨by rw [profile_eq_edge fun k => (hfac k).le]; exact edge_pos,
      by simp [q₀], by simp [q₀]; norm_num⟩
  have hd : ∀ q : standardHandlebodyUnion [g], ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun q : standardHandlebodyUnion [g] => unsqueeze g q) q := fun q =>
    (contDiffAt_unsqueeze q.2).contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt
  have hbij : ∀ q : standardHandlebodyUnion [g], Bijective (differential (𝓡 3) (𝓡 3)
      (fun q : standardHandlebodyUnion [g] => unsqueeze g q) q) := fun q => by
    have hv := (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv q
    have hinj : Injective (differential (𝓡 3) (𝓡 3)
        (fun q : standardHandlebodyUnion [g] => unsqueeze g q) q) := by
      intro a b hab
      refine hv ?_
      have hsq := (HandlebodyProfile.contDiffAt_squeeze (rounded_unsqueeze_pos q.2)).contMDiffAt
      have e := mfderiv_comp q (hsq.mdifferentiableAt (by simp))
        ((hd q).mdifferentiableAt (by simp))
      rw [show HandlebodyProfile.squeeze g ∘ (fun q : standardHandlebodyUnion [g] => unsqueeze g q) = Subtype.val
        from funext fun q => squeeze_unsqueeze q.2] at e
      exact (DFunLike.congr_fun e a).trans
        ((congrArg _ hab).trans (DFunLike.congr_fun e b).symm)
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 3) (𝓡 3)
        (fun q : standardHandlebodyUnion [g] => unsqueeze g q) q).toLinearMap)).1 hinj⟩
  suffices h : PreservesOrientationAt (standardHandlebodyOrientation [g]) (standardOrientation 3)
      (fun q : standardHandlebodyUnion [g] => unsqueeze g q) ⟨q₀, hmem⟩ from fun q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hd y).of_le (by simp)) (fun y _ => hbij y) (mem_univ _) h (mem_univ q)
  refine PreservesOrientationAt.comp (g := unsqueeze g) (f := Subtype.val) ?_
    (isOrientationPreserving_standardHandlebodyOrientation [g] _)
    ((contDiffAt_unsqueeze hmem).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  -- near the point the profile is constant, so the map is linear with positive determinant
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 1, 2 * √edge]))
  have hD : ∀ p, D p = !₂[p 0, p 1, 2 * √edge * p 2] := fun p => by
    ext i
    fin_cases i <;> simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hev : unsqueeze g =ᶠ[𝓝 q₀] fun p => D p - √edge • EuclideanSpace.single 2 1 := by
    have ho : ∀ᶠ p in 𝓝 q₀, ∀ k, 1 / 2 < factor g k p := Filter.eventually_all.2 fun k =>
      (contDiff_factor g k).continuous.continuousAt.eventually_const_lt (hfac k)
    filter_upwards [ho] with p hp
    rw [hD]
    ext i
    fin_cases i <;> simp [unsqueeze, profile_eq_edge fun k => (hp k).le]
    ring
  have hder : HasFDerivAt (unsqueeze g) D q₀ :=
    (D.hasFDerivAt.sub_const _).congr_of_eventuallyEq hev
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) (unsqueeze g) q₀).toLinearMap
    ((standardOrientation 3).orient _) ((standardOrientation 3).orient _)
  rw [show differential (𝓡 3) (𝓡 3) (unsqueeze g) q₀ = D from
    mfderiv_eq_fderiv.trans hder.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  show 0 < LinearMap.det D.toLinearMap
  simp only [D, LinearMap.coe_toContinuousLinearMap, Matrix.toLpLin_eq_toLin,
    LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
  have := Real.sqrt_pos.2 edge_pos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  positivity

/-- **The standard side.**  The first handlebody is the image of the standard one under a
diffeomorphism that a chart of the sphere missing one point of the second handlebody reads as
unsqueezing. -/
theorem exists_standardSide :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
      (σ : EuclideanSpace ℝ (Fin 3) → SphereThree) (q : SphereThree),
      IsOrientationPreserving (standardHandlebodyOrientation [g]) s.lowerOrientation.toOther e ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ ∧ Injective σ ∧ range σ = {q}ᶜ ∧ q ∈ s.upper ∧
      IsOrientationPreserving (standardOrientation 3) s.orientation.toOther σ ∧
      ∀ x, (e x : SphereThree) = σ (unsqueeze g x.1) := by
  obtain ⟨Φ, hΦ, hpole⟩ := exists_diffeomorph_rounded s
  let L := reverseAxis (1 : Fin 3)
  have hLr : ∀ q, HandlebodyProfile.rounded g (L q) = HandlebodyProfile.rounded g q := fun q => by
    have hf : ∀ k, factor g k (L q) = factor g k q := fun k => by
      cases k <;> simp [factor, L, reverseAxis_apply]
    simp [HandlebodyProfile.rounded, profile, hf, L, reverseAxis_apply]
  have hrange : range toSphereThree = {SphereThree.northPole}ᶜ := by
    ext y
    refine ⟨?_, fun hy => ⟨_, toSphereThree_ofSphereThree hy⟩⟩
    rintro ⟨x, rfl⟩
    exact toSphereThree_ne_northPole x
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Φ ∘ toSphereThree) := fun x =>
    (isLocalDiffeomorphAt_toSphereThree x).comp _ _ (Φ.isLocalDiffeomorph _)
  have hLd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (L : EuclideanSpace ℝ (Fin 3) → _) :=
    L.toDiffeomorph.isLocalDiffeomorph
  have key : ∀ {σ : EuclideanSpace ℝ (Fin 3) → SphereThree},
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ →
      PreservesOrientationAt (standardOrientation 3) s.orientation.toOther σ 0 →
        IsOrientationPreserving (standardOrientation 3) s.orientation.toOther σ := fun hl h x =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hl.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hl y) (by simp)) (mem_univ 0) h (mem_univ x)
  obtain ⟨σ, hσ, hσi, hσr, hσo, hσR⟩ : ∃ σ : EuclideanSpace ℝ (Fin 3) → SphereThree,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ ∧ Injective σ ∧
      range σ = {Φ SphereThree.northPole}ᶜ ∧
      IsOrientationPreserving (standardOrientation 3) s.orientation.toOther σ ∧
      σ '' {q | 0 < HandlebodyProfile.rounded g q} = (s.lower : Set SphereThree) := by
    have hr : range (Φ ∘ toSphereThree) = {Φ SphereThree.northPole}ᶜ := by
      rw [range_comp, hrange, image_compl_eq (show Bijective ⇑Φ from Φ.bijective), image_singleton]
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3)
      (o' := s.orientation.toOther) (bijective_differential (hloc 0) (by simp)) with h | h
    · exact ⟨_, hloc, Φ.injective.comp toSphereThree_injective, hr, key hloc h,
        by rw [image_comp, hΦ]⟩
    have hlocL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((Φ ∘ toSphereThree) ∘ L) := fun x =>
      (hLd x).comp _ _ (hloc _)
    refine ⟨_, hlocL, (Φ.injective.comp toSphereThree_injective).comp L.injective,
      (L.surjective.range_comp _).trans hr, key hlocL ?_, ?_⟩
    · have hLn : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) L 0 := by
        refine (preservesOrientationAt_or_neg
          (bijective_differential (hLd 0) (by simp))).resolve_left fun hp => ?_
        have hdet := (preservesOrientation_self_iff_det_pos _ _).1
          (show PreservesOrientation (differential (𝓡 3) (𝓡 3) L 0).toLinearMap _ _ from hp)
        rw [show differential (𝓡 3) (𝓡 3) L 0 = (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) from by
          show mfderiv (𝓡 3) (𝓡 3) L 0 = _
          rw [mfderiv_eq_fderiv]
          exact L.fderiv, det_reverseAxis] at hdet
        norm_num at hdet
      refine PreservesOrientationAt.comp (g := Φ ∘ toSphereThree) (f := L) ?_ hLn
        (hloc.mdifferentiable (by simp) _) (hLd.mdifferentiable (by simp) _)
      rw [map_zero]
      exact preservesOrientationAt_neg_left_iff.2 h
    · rw [image_comp, show L '' {q | 0 < HandlebodyProfile.rounded g q} =
        {q | 0 < HandlebodyProfile.rounded g q} from ?_, image_comp, hΦ]
      ext q
      refine ⟨?_, fun hq => ⟨L q, ?_, reverseAxis_reverseAxis _ _⟩⟩
      · rintro ⟨a, ha, rfl⟩
        show 0 < HandlebodyProfile.rounded g (L a)
        rwa [hLr]
      · show 0 < HandlebodyProfile.rounded g (L q)
        rwa [hLr]
  have : Nonempty (EuclideanSpace ℝ (Fin 3)) := ⟨0⟩
  set τ := IsLocalDiffeomorph.toPartialDiffeomorphOfInjective hσ hσi
  have hτ : ∀ x, τ.symm (σ x) = x := fun x => Function.leftInverse_invFun hσi x
  have hto : ∀ x : standardHandlebodyUnion [g], σ (unsqueeze g x.1) ∈ s.lower := fun x =>
    hσR.subset (mem_image_of_mem σ (rounded_unsqueeze_pos x.2))
  have hpre : ∀ y : s.lower, 0 < HandlebodyProfile.rounded g (τ.symm (y : SphereThree)) ∧
      σ (τ.symm (y : SphereThree)) = y := fun y => by
    obtain ⟨x, hx, hxy⟩ := hσR.superset y.2
    rw [← hxy, hτ]
    exact ⟨hx, rfl⟩
  let e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower :=
    { toFun := fun x => ⟨σ (unsqueeze g x.1), hto x⟩
      invFun := fun y => ⟨HandlebodyProfile.squeeze g (τ.symm (y : SphereThree)), squeeze_mem (hpre y).1⟩
      left_inv := fun x => Subtype.ext (by simp only [hτ, squeeze_unsqueeze x.2])
      right_inv := fun y => Subtype.ext (by
        simp only [unsqueeze_squeeze (hpre y).1]
        exact (hpre y).2)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 fun x =>
        (hσ.contMDiff.contMDiffAt.comp _ (contDiffAt_unsqueeze x.2).contMDiffAt).comp x
          contMDiff_subtype_val.contMDiffAt
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 fun y =>
        ContMDiffAt.comp (g := HandlebodyProfile.squeeze g) (f := fun y : s.lower => τ.symm (y : SphereThree))
          y (contDiffAt_squeeze (hpre y).1).contMDiffAt
          ((τ.symm.contMDiffOn.contMDiffAt (τ.open_target.mem_nhds
            ⟨_, (hpre y).2⟩)).comp y contMDiff_subtype_val.contMDiffAt) }
  refine ⟨e, σ, _, fun x => ?_, hσ, hσi, hσr, hpole, hσo, fun _ => rfl⟩
  have hval : PreservesOrientationAt (standardHandlebodyOrientation [g]) s.orientation.toOther
      (Subtype.val ∘ e) x :=
    PreservesOrientationAt.comp (g := σ)
      (f := fun x : standardHandlebodyUnion [g] => unsqueeze g x) (hσo _)
      (isOrientationPreserving_unsqueeze g x) (hσ.mdifferentiable (by simp) _)
      ((((contDiffAt_unsqueeze x.2).contMDiffAt.comp x
        contMDiff_subtype_val.contMDiffAt)).mdifferentiableAt (n := ∞) (by simp))
  exact PreservesOrientationAt.of_comp_left (s.isOrientationPreserving_val_lower _) hval
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (e.mdifferentiable (by simp) _)

variable {R : Type*} [CommRing R] {A : Rˣ}

set_option maxHeartbeats 800000 in
/-- The copy of the radical of the standard handlebody under the standard side pairs to zero
with the second handlebody. -/
theorem hopfPairing_standardSide_eq_zero
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.lowerOrientation R A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.lowerOrientation R A V)
    (ΦS : Canon.SkeinModule s.orientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.orientation R A)
    (hΦS : ∀ L V,
      linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) SphereThree) V →
      ΦS (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.orientation R A V)
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    {σ : EuclideanSpace ℝ (Fin 3) → SphereThree} {q : SphereThree}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    (hσ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ) (hσi : Injective σ) (hσr : range σ = {q}ᶜ)
    (hq : q ∈ s.upper)
    (hσo : IsOrientationPreserving (standardOrientation 3) s.orientation.toOther σ)
    (hσe : ∀ x, (e x : SphereThree) = σ (unsqueeze g x.1))
    {x : Canon.SkeinModule (standardHandlebodyOrientation [g]) R A}
    (hx : x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g])) :
    WRT.BHMVSpace.hopfPairing s R A
      (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he x)) = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine Skein.SkeinModule.hom_ext s.upperOrientation R A fun U => ?_
  rw [LinearMap.zero_apply]
  obtain ⟨K, hK⟩ :=
    exists_linkClass_eq (Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.upper) U)
  -- move the missing point off the link
  obtain ⟨q', hq', hq'K⟩ : ∃ q' ∈ s.upper, q' ∉ Subtype.val '' K.image := by
    obtain ⟨a⟩ := s.nonempty_surface
    have hcl : IsClosed (Subtype.val '' K.image : Set SphereThree) :=
      ((Canon.FramedLink.isCompact_image K).image continuous_subtype_val).isClosed
    have h0 : s.bicollar (a, 0) ∉ Subtype.val '' K.image := fun ⟨u, _, hu⟩ =>
      lt_irrefl (0 : ℝ) ((s.isSplittingCollar.mem_right_iff a 0).1
        (show s.bicollar (a, 0) ∈ s.upper from hu ▸ u.2))
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), s.bicollar (a, t) ∉ Subtype.val '' K.image :=
      ((s.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds h0))
    obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨_, s.mem_upper a (δ / 2) (half_pos hδ),
      hδK (by rw [dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]; linarith)⟩
  have hconn : IsPreconnected (s.upper : Set SphereThree) := by
    obtain ⟨k, hk, -, hlow⟩ := exists_isFreeSplitting s
    have hpos := (WaldhausenSphere.isPreconnected_pos hk.neg.contMDiff hk.neg.regular
      hk.neg.isPathConnected_nonneg.isConnected.isPreconnected)
    have : (s.upper : Set SphereThree) = {x | 0 < -k x} := by
      have h1 : closure {x | 0 < k x} = (s.upper : Set SphereThree)ᶜ := hlow ▸ s.closure_lower
      rw [← compl_compl (s.upper : Set SphereThree), ← h1]
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, neg_pos]
      refine ⟨fun hx => lt_of_le_of_ne (le_of_not_gt fun h => hx (subset_closure h)) fun h0 => ?_,
        fun hx h => hx.not_ge (closure_lt_subset_le continuous_const hk.contMDiff.continuous h)⟩
      refine hx (closure_mono (fun z (hz : -k z < 0) => neg_lt_zero.1 hz)
        (hk.neg.isCompactSide.zero_mem_closure_neg (show -k x = 0 by rw [h0, neg_zero])))
    rw [this]
    exact hpos
  obtain ⟨h, hh, hhq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) s.upper.isOpen hconn hq hq'
  obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, C, -, hCU, hfix⟩ := hh
  have hσ₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Ψ 1 ∘ σ) := fun y =>
    (hσ y).comp _ _ ((Ψ 1).isLocalDiffeomorph _)
  have hσ₁i : Injective (Ψ 1 ∘ σ) := (Ψ 1).injective.comp hσi
  have hσ₁r : range (Ψ 1 ∘ σ) = {q'}ᶜ := by
    rw [range_comp, hσr, image_compl_eq (show Bijective ⇑(Ψ 1) from (Ψ 1).bijective), image_singleton, hΨ1, hhq]
  have hσ₁o : IsOrientationPreserving (standardOrientation 3) s.orientation.toOther (Ψ 1 ∘ σ) := by
    have hΨo : IsOrientationPreserving s.orientation.toOther s.orientation.toOther (Ψ 1) := by
      have : ConnectedSpace SphereThree := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
      obtain ⟨a⟩ := s.nonempty_surface
      have hev : ⇑(Ψ 1) =ᶠ[𝓝 (s.bicollar (a, -1))] id :=
        Filter.eventually_of_mem (s.lower.isOpen.mem_nhds (s.mem_lower a (-1) (by norm_num)))
          fun u hu => hfix 1 u fun hu' =>
            Set.disjoint_left.1 s.isSplittingCollar.disjoint hu (hCU hu')
      exact fun y => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun z _ => (Ψ 1).contMDiff.contMDiffAt.of_le (by simp))
        (fun z _ => bijective_differential ((Ψ 1).isLocalDiffeomorph z) (by simp)) (mem_univ _)
        ((preservesOrientationAt_id (o := s.orientation.toOther) (s.bicollar (a, -1))).congr hev) (mem_univ y)
    exact hΨo.comp hσo ((Ψ 1).mdifferentiable (by simp)) (hσ.mdifferentiable (by simp))
  have hfix' : ∀ u ∈ s.lower, Ψ 1 u = u := fun u hu =>
    hfix 1 u fun hu' => Set.disjoint_left.1 s.isSplittingCollar.disjoint hu (hCU hu')
  obtain ⟨f, hf, hfi, hfo, hσf⟩ := exists_lift_chart hσ₁ hσ₁i hσ₁o
    (contMDiff_subtype_val.comp e.contMDiff) (Subtype.val_injective.comp e.injective)
    (s.isOrientationPreserving_val_lower.comp he
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      (e.mdifferentiable (by simp))) (by
      rw [hσ₁r]; rintro _ ⟨u, rfl⟩ h
      exact Set.disjoint_left.1 s.isSplittingCollar.disjoint (e u).2
        ((show ((e u : s.lower) : SphereThree) = q' from h) ▸ hq'))
  have hfu : ∀ u, f u = unsqueeze g u.1 := fun u => hσ₁i (by
    refine (congrFun hσf u).trans ?_
    show (e u : SphereThree) = Ψ 1 (σ (unsqueeze g u.1))
    rw [← hσe u, hfix' _ (e u).2])
  -- the link lies in the chart
  let V : TopologicalSpace.Opens s.upper :=
    ⟨{u | (u : SphereThree) ≠ q'}, isOpen_ne_fun continuous_subtype_val continuous_const⟩
  obtain ⟨K₀, hK₀⟩ := K.exists_map_subtypeVal_eq V fun u hu h => hq'K ⟨u, hu, h⟩
  have hjo : IsOrientationPreserving (s.upperOrientation.toOther.restrict V)
      s.orientation.toOther (fun v : V => ((v : s.upper) : SphereThree)) :=
    s.isOrientationPreserving_val_upper.comp
      (ManifoldOrientation.isOrientationPreserving_restrict _ _)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
  obtain ⟨f₂, hf₂, hfi₂, hfo₂, hσf₂⟩ := exists_lift_chart hσ₁ hσ₁i hσ₁o
    (contMDiff_subtype_val.comp contMDiff_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) hjo (by
      rw [hσ₁r]; rintro _ ⟨u, rfl⟩; exact u.2)
  have hd : ∀ (u : s.lower) (v : s.upper), (u : SphereThree) ≠ v := fun u v h =>
    Set.disjoint_left.1 s.isSplittingCollar.disjoint u.2 (h ▸ v.2)
  have hK₂ : Disjoint (K₀.map hf₂ hfi₂ hfo₂.injective_mfderiv).image (range f) := by
    rw [Canon.FramedLink.image_map, Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, hv⟩
    exact hd (e v) u
      ((congrFun hσf v).symm.trans ((congrArg (Ψ 1 ∘ σ) hv).trans (congrFun hσf₂ u)))
  refine (LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (g := ((WRT.BHMVSpace.hopfPairing s R A).flip
      (Skein.SkeinModule.mk s.upperOrientation R A U)).comp
      (ΦL.comp (Canon.SkeinModule.map R A e.contMDiff e.injective he)))
    (h := ΦS.comp ((Canon.SkeinModule.map R A hσ₁.contMDiff hσ₁i hσ₁o).comp
      (Canon.SkeinModule.unionMap R A hf hfi hfo (K₀.map hf₂ hfi₂ hfo₂.injective_mfderiv) hK₂)))
    fun L => ?_) x).trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, Canon.SkeinModule.map_mk,
      Canon.SkeinModule.unionMap_mk]
    let L' := L.map e.contMDiff e.injective he.injective_mfderiv
    have hh : Disjoint (L'.map contMDiff_subtype_val
        Subtype.val_injective s.isOrientationPreserving_val_lower.injective_mfderiv).image
        (K.map contMDiff_subtype_val Subtype.val_injective
          s.isOrientationPreserving_val_upper.injective_mfderiv).image := by
      simp only [L', Canon.FramedLink.image_map]
      rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨v, -, hv⟩
      exact hd u v hv.symm
    rw [hopfPairing_thicken s ΦL hΦL ΦS hΦS L' K U hK hh]
    refine congrArg ΦS (congrArg _ ?_)
    rw [← chart_map_union hf hfi hfo.injective_mfderiv hf₂ hfi₂ hfo₂.injective_mfderiv
      hσ₁.contMDiff hσ₁i hσ₁o.injective_mfderiv
      (contMDiff_subtype_val.comp e.contMDiff) (Subtype.val_injective.comp e.injective)
      (s.isOrientationPreserving_val_lower.comp he
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
        (e.mdifferentiable (by simp))).injective_mfderiv
      e.contMDiff e.injective he.injective_mfderiv contMDiff_subtype_val Subtype.val_injective
      s.isOrientationPreserving_val_lower.injective_mfderiv
      (contMDiff_subtype_val.comp contMDiff_subtype_val)
      (Subtype.val_injective.comp Subtype.val_injective) hjo.injective_mfderiv
      hσf hσf₂ L K₀ _ _]
    · refine Canon.FramedLink.union_congr rfl ?_ _ _
      conv_lhs => rw [← hK₀ Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict s.upperOrientation.toOther
          V).injective_mfderiv]
      exact Canon.FramedLink.map_map ..
    · simp only [Canon.FramedLink.image_map]
      rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨v, -, hv⟩
      exact hd u v hv.symm
  · simp only [LinearMap.comp_apply, unionMap_unsqueeze_eq_zero hf hfi hfo hfu hx, map_zero]

include s in
/-- **The state space maps onto the space of the splitting**, over any ring: the standard side
carries the vector of a link to that of its thickened image. -/
theorem exists_stateSpace_surjection
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.lowerOrientation R A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.lowerOrientation R A V) :
    ∃ e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower,
    ∃ he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e,
    ∃ Θ : bhmvStateSpace R A [g] →ₗ[R] WRT.BHMVSpace s R A, Surjective Θ ∧
      ∀ x, Θ (Submodule.mkQ _ x) =
        WRT.BHMVSpace.mk s R A (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he x)) := by
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨e, σ, q, he, hσ, hσi, hσr, hq, hσo, hσe⟩ := exists_standardSide s
  refine ⟨e, he, Submodule.liftQ _
    ((WRT.BHMVSpace.mk s R A).comp (ΦL.comp (Canon.SkeinModule.map R A e.contMDiff e.injective he)))
    (fun x hx => (Submodule.Quotient.mk_eq_zero _).2
      (hopfPairing_standardSide_eq_zero s ΦL hΦL ΦS hΦS he hσ hσi hσr hq hσo hσe hx)), ?_,
    fun _ => rfl⟩
  intro y
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (WRT.BHMVSpace.kernel s R A) y
  obtain ⟨v, rfl⟩ := surjective_of_thickens ΦL hΦL u
  induction v using Canon.SkeinModule.induction_on with
  | h0 => exact ⟨0, by rw [map_zero, map_zero, map_zero]; rfl⟩
  | hadd a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, hx, hy, map_add, map_add]; rfl⟩
  | hmk r K =>
    refine ⟨Submodule.mkQ _ (r • Canon.SkeinModule.mk _ R A (K.map e.symm.contMDiff
      e.symm.injective he.symm_diffeomorph.injective_mfderiv)), ?_⟩
    show (WRT.BHMVSpace.mk s R A) (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he
      (r • Canon.SkeinModule.mk _ R A _))) = _
    simp only [map_smul, Canon.SkeinModule.map_mk]
    refine congrArg (r • ·) (congrArg _ (congrArg ΦL (congrArg _ ?_)))
    rw [Canon.FramedLink.map_map (hgf := e.contMDiff.comp e.symm.contMDiff)
      (hgfinj := e.injective.comp e.symm.injective)
      (hgfimm := injective_mfderiv_comp e.contMDiff e.symm.contMDiff he.injective_mfderiv
        he.symm_diffeomorph.injective_mfderiv)]
    exact (Canon.FramedLink.map_congr _ (funext e.apply_symm_apply)
      (hf' := contMDiff_id) (hinj' := injective_id)
      (himm' := fun x => by
          change Injective (mfderiv (𝓡 3) (𝓡 3) (id : s.lower → s.lower) x)
          rw [mfderiv_id]; exact injective_id)).trans
        (Canon.FramedLink.map_id_eq K)

end Export

end

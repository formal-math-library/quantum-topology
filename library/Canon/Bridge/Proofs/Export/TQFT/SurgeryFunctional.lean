/-
The functional of a surgery presentation in the 3-sphere on the skein module of the manifold.
-/
import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Bridge.Proofs.Export.TQFT.PairFunctional
import Canon.Bridge.Proofs.Kirby.SlideSpace
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Skein.SphereProjection
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Knot.SurgerySignature
import Canon.Bridge.Proofs.Surgery.PeriodOne
import Canon.WRT.LinkTrace

/-!
# The functional of a surgery presentation in the 3-sphere

Surgery along the solid tori of a tube in the 3-sphere gives one functional on the skein module
of the manifold.  On a link carried from the exterior of the tori it takes the normalised bracket
of that link beside the surgery link with the Kirby colour, read in space after a rotation that
moves both off the pole.

## Main results

* `Export.exists_presentationFunctional_space`: the value of the functional of a manifold glued
  in space on a link given by bands.
* `Export.exists_surgeryFunctional_bridge`: the functional of a surgery in the sphere.
-/

open Set Function Metric Polynomial Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Canon Skein.OtherBridge

/-- The strips of the radii of a tube in space, in period one. -/
def radialStrip {k : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (S : Knot.Tube K)
    (i : Fin k) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  S.toPeriodOne i (q.1, (q.2 : ℂ))

/-- The strips of the radii of a tube, beside bands that avoid its closed solid tori, form a family
of bands. -/
theorem isBandFamily_append_radialStrip {k l : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (S : Knot.Tube K)
    {b : Fin l → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : Skein.IsBandFamily (𝓡 3) b)
    (hd : ∀ j q i (q' : ℝ × ℝ), |q.2| ≤ 1 → |q'.2| ≤ 1 → b j q ≠ radialStrip S i q') :
    Skein.IsBandFamily (𝓡 3) (Fin.append b (radialStrip S)) := by
  have hτ := S.isOpenTubeFamily_toPeriodOne
  have hι : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (q.1, (q.2 : ℂ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    fun q => hasFDerivAt_fst.prodMk (Complex.ofRealCLM.hasFDerivAt.comp q hasFDerivAt_snd)
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) x
    · simpa only [Fin.append_left] using hb.1 j
    · simp only [Fin.append_right]
      exact ((hτ.smooth i).comp (contDiff_fst.prodMk
        (Complex.ofRealCLM.contDiff.comp contDiff_snd))).contMDiff
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) x
    · simpa only [Fin.append_left] using hb.2.1 j
    · simp only [Fin.append_right]
      exact fun s t => hτ.periodic i s (t : ℂ)
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) x
    · intro s t ht
      rw [show Fin.append b (radialStrip S) (Fin.castAdd k j) = b j from Fin.append_left _ _ _]
      exact hb.2.2.1 j s t ht
    · intro s t _
      rw [show Fin.append b (radialStrip S) (Fin.natAdd l i) = radialStrip S i from
        Fin.append_right _ _ _]
      have h : HasFDerivAt (radialStrip S i) _ (s, t) :=
        ((hτ.smooth i).differentiable (by simp) _).hasFDerivAt.comp (s, t) (hι (s, t))
      rw [mfderiv_eq_fderiv, h.fderiv]
      refine (hτ.deriv_bijective i _).1.comp fun u v huv => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huv
      exact Prod.ext h1 (Complex.ofReal_injective h2)
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) x <;>
      refine Fin.addCases (fun j' => ?_) (fun i' => ?_) y <;>
      intro s t s' t' ht ht' h <;> simp only [Fin.append_left, Fin.append_right] at h
    · obtain ⟨rfl, h2⟩ := hb.2.2.2.1 j j' s t s' t' ht ht' h
      exact ⟨rfl, h2⟩
    · exact absurd h (hd j (s, t) i' (s', t') ht ht')
    · exact absurd h.symm (hd j' (s', t') i (s, t) ht' ht)
    · obtain ⟨hij, hw, m, hm⟩ := hτ.eq_imp _ _ _ _ h
      exact ⟨congrArg _ hij, Complex.ofReal_injective hw, m, hm⟩

variable {p : ℕ} {a : ℂˣ}

open Canon.Skein.SpaceBracket in
/-- In a manifold glued in space along a tube the functional of the presentation takes on a link
carried from space the normalised bracket of the link beside the radii of the tube. -/
theorem exists_presentationFunctional_space (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {k l : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (S : Knot.Tube K)
    {N : Canon.ClosedOrientedManifold 3} {ψ : SphereThree → N.carrier}
    {σ : Fin k → ℝ × ℂ → N.carrier}
    (gN : S.toSpatial.toLink.IsSurgeryGluing N.orientation S.toPeriodOne ψ σ)
    {b : Fin l → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : Skein.IsBandFamily (𝓡 3) b)
    (hc : Skein.IsBandFamily (𝓡 3) (Fin.append b (radialStrip S)))
    {e : Fin l → ℝ × ℝ → N.carrier} (he : Skein.IsBandGerm (𝓡 3) e)
    (heb : ∀ j t, e j =ᶠ[𝓝 (t, 0)] fun q => ψ (toSphereThree (b j q))) :
    ∃ Φ : Canon.SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ,
      S.toSpatial.IsPresentationFunctional ψ p Φ ∧
      Φ (Canon.SkeinModule.mk N.orientation ℂ a (bandLink he)) =
        (WRT.eta p a ^ (1 + k) *
          WRT.kappa p a ^ (-((S.toSpatial.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature))) *
        _root_.Skein.SkeinModule.bracketEquiv a
          (_root_.Skein.threadFamily (Manifold.Orientation.euclidean 3) a
            (Fin.append (fun _ : Fin l => (X : ℂ[X]))
              fun _ : Fin k => WRT.twistedColor a (WRT.levelColours p) 0)
            (Fin.append b (radialStrip S))) := by
  classical
  have ht : S.toSpatial.toLink.HasTubeFramings S.toPeriodOne S.toSpatial.framingNumber :=
    (S.hasTubeFramings_toPeriodOne_iff _).2 fun i => (S.framingNumber_toSpatial i).symm
  obtain ⟨Φ, hΦ⟩ := gN.exists_presentationFunctional (G := S.toSpatial) hp ha ht
  refine ⟨Φ, hΦ, ?_⟩
  set R := Canon.bandCoreLink hb with hR
  have hτ := S.isOpenTubeFamily_toPeriodOne
  have hcore : ∀ (j : Fin l) (t : ℝ), b j (t, 0) ∉ S.toSpatial.toLink.image := by
    intro j t hm
    obtain ⟨(i : Fin k), s, hs⟩ := mem_iUnion.1 hm
    have h : Fin.append b (radialStrip S) (Fin.castAdd k j) (t, 0) =
        Fin.append b (radialStrip S) (Fin.natAdd l i) (s, 0) := by
      rw [Fin.append_left, Fin.append_right]
      exact hs.symm.trans (hτ.core i s).symm
    have := congrArg Fin.val (hc.2.2.2.1 _ _ t 0 s 0 (by simp) (by simp) h).1
    rw [Fin.val_castAdd, Fin.val_natAdd] at this
    have := j.isLt
    omega
  have hd : Disjoint R.image S.toSpatial.toFramedLink.image := disjoint_left.2 fun y hy hy' => by
    obtain ⟨j, s, rfl⟩ := FramedLink.mem_image.1 hy
    exact hcore j s (S.toSpatial.image_toFramedLink ▸ hy')
  have hband : ∀ (j : Fin l) t, (bandLink he).band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.band j t) := fun j t => by
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) (b j (t, 0)) :=
      gN.isLocalDiffeomorphAt_exterior (hcore j t)
    have hev : e j =ᶠ[𝓝 (t, 0)] (ψ ∘ toSphereThree) ∘ b j := heb j t
    show tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (e j) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b j) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩)
    rw [← tangentMap_comp_at _ (hl.mdifferentiableAt (by simp))
      ((hb.1 j).mdifferentiableAt (by simp))]
    refine Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (e j) (t, 0) ((0 : ℝ), (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((ψ ∘ toSphereThree) ∘ b j) (t, 0) ((0 : ℝ), (1 : ℝ))
    rw [hev.mfderiv_eq]
    rfl
  have hX := hΦ.apply_threadEach_of_band_eq gN R hd (bandLink he) (Equiv.refl (Fin l)) hband
    fun _ => (X : ℂ[X])
  refine (congrArg Φ (Canon.SkeinModule.threadEach_X (bandLink he))).symm.trans (hX.trans ?_)
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [WRT.eta_eq_so3Eta, WRT.kappa_eq_bhmvKappa, Matrix.signature_map_intCast _
      S.toSpatial.isSymm_linkingMatrix]
    rfl
  rw [bracketEquiv_threadFamily a hc]
  refine Eq.trans (congrArg (spaceBracket a) ?_)
    (spaceBracket_threadEach a (Canon.bandCoreLink hc) _)
  have hω : WRT.twistedColor a (WRT.levelColours p) 0 = Canon.Skein.levelKirbyColour a p := by
    rw [WRT.twistedColor_levelColours, Canon.Skein.levelKirbyColour_eq_sum, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_C_mul]
  rw [hω]
  refine (Canon.SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := a)
    (K := R.union S.toSpatial.toFramedLink hd) (K' := Canon.bandCoreLink hc)
    (Equiv.refl (Fin (l + k))) (fun _ => false) (fun c t => ?_)
    (Fin.append (fun _ : Fin l => (X : ℂ[X]))
      fun _ : Fin k => Canon.Skein.levelKirbyColour a p)).symm.trans ?_
  · refine Fin.addCases (m := l) (n := k) (fun (j : Fin l) => ?_) (fun (i : Fin k) => ?_) c
    · refine Eq.trans ?_ (congrFun (Fin.append_left R.band _ j) t).symm
      show bandLongitude (𝓡 3) (Fin.append b (radialStrip S) (Fin.castAdd k j)) 0 t = _
      rw [Fin.append_left]
      rfl
    · refine Eq.trans ?_ (congrFun (Fin.append_right R.band S.toSpatial.toFramedLink.band i) t).symm
      show bandLongitude (𝓡 3) (Fin.append b (radialStrip S) (Fin.natAdd l i)) 0 t = _
      rw [Fin.append_right]
      have h : HasFDerivAt (radialStrip S i) _ (t, 0) :=
        ((hτ.smooth i).differentiable (by simp) _).hasFDerivAt.comp (t, 0)
          (hasFDerivAt_fst.prodMk (Complex.ofRealCLM.hasFDerivAt.comp (t, 0) hasFDerivAt_snd))
      refine Bundle.TotalSpace.ext (hτ.core i t) (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (radialStrip S i) (t, 0) ((0, 1) : ℝ × ℝ) = _
      rw [mfderiv_eq_fderiv, h.fderiv]
      rfl
  · rfl

/-- Surgery along the solid tori of a tube in the sphere gives a functional on the skein module
of the manifold, whose values are those of the pairs of the manifold and its links: on the image of
bands off the closed tori it is the normalised bracket of the bands beside the surgery link with the
Kirby colour, both moved into space by one rotation. -/
theorem exists_surgeryFunctional_bridge (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (T : Knot.Tube L.toLink) (hfr : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : WRT.IsSurgeryAlong T o g) :
    ∃ Φ : _root_.Skein.SkeinModule o ℂ a →ₗ[ℂ] ℂ,
      (∀ (Λ : _root_.Skein.FramedLink (𝓡 3) M) (z : ℂ), WRT.IsPairValue p a M o Λ z →
        z = Φ (_root_.Skein.SkeinModule.mk o ℂ a Λ)) ∧
      ∀ (l : ℕ) (b : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Skein.IsBandFamily (𝓡 3) b → (∀ j q, b j q ∉ T.closedTube) →
        ∃ (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
          (c : Fin (l + k) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
          (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
            (Manifold.sphereEquiv A) ∧
          (∃ R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
            R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) ∧ R 1 = A ∧
              ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2) ∧
          Skein.IsBandFamily (𝓡 3) c ∧
          (∀ j q, Knot.stereoInv (c (Fin.castAdd k j) q) = Manifold.sphereEquiv A (b j q)) ∧
          (∀ (i : Fin k) (q : ℝ × ℝ), |q.2| ≤ 1 → Knot.stereoInv (c (Fin.natAdd l i) q) =
            Manifold.sphereEquiv A (T.periodOne i (q.1, (q.2 : ℂ)))) ∧
          ∀ Λ : _root_.Skein.FramedLink (𝓡 3) M, (Λ : Set M) = g '' _root_.Skein.bandSet b →
            Φ (_root_.Skein.SkeinModule.mk o ℂ a Λ) =
              (WRT.eta p a ^ (1 + k) * WRT.kappa p a ^ (-L.surgerySignature)) *
              _root_.Skein.SkeinModule.bracketEquiv a
                (_root_.Skein.threadFamily (Manifold.Orientation.euclidean 3) a
                  (Fin.append (fun _ : Fin l => (X : ℂ[X]))
                    fun _ : Fin k => WRT.twistedColor a (WRT.levelColours p) 0) c) := by
  classical
  have hsm := h.choose_spec.2.1
  have hor := h.choose_spec.2.2
  have hCS : ConnectedSpace M := by
    obtain ⟨e, -⟩ := h
    have : ConnectedSpace (Kirby.Trace.surgeredSphere (Kirby.attachingMap T)) :=
      Kirby.Trace.connectedSpace_boundary_attachingMap T
    exact e.symm.surjective.connectedSpace e.symm.continuous
  have hCM : CompactSpace M := by
    obtain ⟨N, σ₀, ψ₀, g₀⟩ :=
      T.isTubeSystem_periodOne.exists_isSurgeryExchange (ManifoldOrientation.sphere 3)
    obtain ⟨e', -⟩ := Kirby.Trace.exists_homeomorph_boundary_tube T g₀.isDehnSurgeryVia
    obtain ⟨e, -⟩ := h
    exact (e'.trans e.symm).compactSpace
  let Mc : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have hoo : Manifold.Orientation.ofOther Mc.orientation = o :=
    Manifold.Orientation.ofOther_toOther o
  have : ConnectedSpace Mc.carrier := hCS
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨ΦM, hΦM, -⟩ := Mc.exists_pairFunctional hp ha
  let E := skeinModuleEquiv o finrank_euclideanSpace_fin ℂ a
  refine ⟨ΦM.comp E.symm.toLinearMap, fun Λ z hz => ?_, fun l b hb hbT => ?_⟩
  · obtain ⟨K, hK⟩ := exists_linkClass_eq
      (Quotient.mk (_root_.Skein.FramedLink.isotopySetoid (𝓡 3) M) Λ)
    rw [hΦM K z (WRT.isPairValue_toOther hp ha hK hz),
      ← skeinModuleEquiv_mk o finrank_euclideanSpace_fin ℂ a K Λ hK]
    exact congrArg ΦM (E.symm_apply_apply _).symm
  have hsS : WRT.IsSurgeryOnTori (fun i => T i) M o g := h
  have hFact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- a point off the bands and the tubes of radius two
  obtain ⟨q, hq, hqi, hqd, hqlt, hqfix⟩ := Canon.exists_discSquash
  obtain ⟨U, hU, ⟨x₀, hx₀⟩, hUT⟩ := T.exists_open_compl 2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨P₀, hP1, hPd, hP⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ)
    (G := fun j q => (b j q : EuclideanSpace ℝ (Fin 4)))
    (fun j => (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (hb.1 j))).of_le (by simp))
    (by simp [Module.finrank_prod]) (x := (x₀ : EuclideanSpace ℝ (Fin 4))) (by simp) hδ
  let P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨P₀, mem_sphere_zero_iff_norm.2 hP1⟩
  have hPb : ∀ j q, b j q ≠ P := fun j q e => hP j ⟨q, congrArg Subtype.val e⟩
  have hPT : ∀ i x, ‖(x : ℝ × ℂ).2‖ ≤ 2 → T i x ≠ P := fun i x hx e =>
    hUT i x hx (e ▸ hball hPd)
  obtain ⟨R, hR0, hR1, hRs⟩ := _root_.Skein.exists_rotation_path_pole P
  set A := R 1 with hAdef
  have hA : ∀ y, y ≠ P → Manifold.sphereEquiv A y ≠ Knot.spherePole := fun y hy e => by
    refine hy (Subtype.ext (A.injective ?_))
    refine (congrArg Subtype.val e).trans (Eq.trans ?_ hR1.symm)
    simp [Knot.spherePole]
  have hAo := _root_.Skein.preserves_sphereEquiv_of_det_pos (Manifold.sphereOrientation 3) A
    (_root_.Skein.det_pos_of_path hR0 hRs 1)
  have hrot : ∀ {n : ℕ} (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      J.IsotopicB (J.rotate A) := fun J => by
    refine ⟨fun u => J.rotate (R u),
      Knot.Link.IsSmoothFamily.rotate (Knot.Link.isSmoothFamily_const J) hRs, ?_, rfl⟩
    show J.rotate (R 0) = J
    rw [hR0, Knot.Link.rotate_refl]
  -- the tube in space
  obtain ⟨K, hK, -⟩ := Knot.Link.exists_toSphere_eq (L.toLink.rotate A) fun i t =>
    hA _ (T.core i t ▸ hPT i (t, 0) (by simp))
  let T₁ := T.reparamDisc q hq hqi (fun z => (hqd z).1) (hqfix 0 (by simp))
  let T₂ : Knot.Tube K.toSphere := (T₁.rotate A).copy _ fun i t => by rw [hK]
  obtain ⟨S, hS⟩ := Knot.Tube.exists_toSphere_eq T₂ fun i x =>
    hA _ (hPT i (x.1, q x.2) (by linarith [hqlt x.2]))
  have hSv : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Knot.stereoInv (S i (t, w)) = Manifold.sphereEquiv A (T i (t, w)) := fun i t w hw => by
    have := congrArg (fun Z : Knot.Tube _ => Z i (t, w)) hS
    refine this.trans ?_
    show Manifold.sphereEquiv A (T i (t, q w)) = _
    rw [hqfix w hw]
  -- linking numbers
  have hlk : S.toSpatial.linkingMatrix = L.toLink.linkingMatrix L.framing :=
    Matrix.ext fun (i j : Fin k) => by
      rcases eq_or_ne i j with rfl | hij
      · refine (dif_pos rfl).trans ((S.framingNumber_toSpatial i).trans ?_)
        rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl,
          ← S.sphereLinkingNumber_corePair_toSphere, ← hfr i]
        refine Knot.Link.IsotopicB.sphereLinkingNumber_eq ?_ 0 1
        rw [hS, show T₂.corePair i = (T.corePair i).rotate A from Knot.Link.ext fun x t => ?_]
        · exact (hrot _).symm
        · show Manifold.sphereEquiv A (T i (t, q ((x : ℕ) : ℂ))) =
            Manifold.sphereEquiv A (T i (t, ((x : ℕ) : ℂ)))
          rw [hqfix _ (by fin_cases x <;> simp)]
      · refine (dif_neg hij).trans ?_
        rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_neg hij]
        refine (K.sphereLinkingNumber_toSphere_eq_toPeriodOne hij).symm.trans ?_
        rw [hK]
        exact (hrot L.toLink).symm.sphereLinkingNumber_eq i j
  -- the bands in space
  let b' : Fin l → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j x =>
    Knot.stereoProj (Manifold.sphereEquiv A (b j x) : EuclideanSpace ℝ (Fin 4))
  have hb' : ∀ j x, Knot.stereoInv (b' j x) = Manifold.sphereEquiv A (b j x) := fun j x =>
    Knot.stereoInv_stereoProj_of_ne_spherePole (hA _ (hPb j x))
  have hb's : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b' j) := fun j =>
    Knot.contMDiffOn_stereoProj_coe.comp_contMDiff
      ((Manifold.contMDiff_sphereEquiv A).of_le (by simp) |>.comp (hb.1 j))
      fun x => hA _ (hPb j x)
  have hb'B : Skein.IsBandFamily (𝓡 3) b' := by
    refine ⟨hb's, fun j s t => ?_, fun j s t ht => ?_, fun i j s t s' t' ht ht' e => ?_,
      fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
    · simp only [b', hb.2.1 j s t]
    · intro v v' hv
      have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Knot.stereoInv ∘ b' j) (s, t) =
          (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (b' j (s, t))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b' j) (s, t)) :=
        mfderiv_comp (s, t) (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
          ((hb's j).mdifferentiable (by simp) _)
      have hc' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Manifold.sphereEquiv A ∘ b j) (s, t) =
          (mfderiv (𝓡 3) (𝓡 3) (Manifold.sphereEquiv A) (b j (s, t))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b j) (s, t)) :=
        mfderiv_comp (s, t) ((Manifold.sphereDiffeomorph (n := 3) A).mdifferentiable (by simp) _)
          ((hb.1 j).mdifferentiableAt (by simp))
      apply hb.2.2.1 j s t ht
      refine (((Manifold.sphereDiffeomorph (n := 3) A).isLocalDiffeomorph
        (b j (s, t))).mfderivToContinuousLinearEquiv (by simp)).injective ?_
      have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Knot.stereoInv ∘ b' j) (s, t) v =
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Knot.stereoInv ∘ b' j) (s, t) v' := by
        rw [hc]
        exact congrArg (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv _) hv
      rw [show Knot.stereoInv ∘ b' j = Manifold.sphereEquiv A ∘ b j from funext (hb' j), hc'] at h2
      exact h2
    · exact hb.2.2.2.1 i j s t s' t' ht ht'
        ((Manifold.sphereEquiv A).injective ((hb' i _).symm.trans ((congrArg _ e).trans (hb' j _))))
  have hc : Skein.IsBandFamily (𝓡 3) (Fin.append b' (radialStrip S)) :=
    isBandFamily_append_radialStrip S hb'B fun j x i x' _ hx' e => by
      have hw : ‖(x'.2 : ℂ)‖ ≤ 1 := by simpa using hx'
      have e' := congrArg Knot.stereoInv e
      rw [hb' j x] at e'
      have := (Manifold.sphereEquiv A).injective (e'.trans (hSv i _ _ hw))
      exact hbT j x (this ▸ T.apply_mem_closedTube_iff.2 hw)
  refine ⟨A, Fin.append b' (radialStrip S), hAo, ⟨R, hR0, rfl, hRs⟩, hc, fun j x => ?_, fun i x hx => ?_,
    fun Λ hΛ => ?_⟩
  · rw [Fin.append_left, hb']
  · rw [Fin.append_right]
    exact hSv i _ _ (by simpa using hx)
  -- the surgery on the tube in space and a gluing along it
  let Θ := Manifold.sphereDiffeomorph (n := 3) A
  let Θ' : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    { toEquiv := Θ.toEquiv
      contMDiff_toFun := Θ.contMDiff.of_le (by simp)
      contMDiff_invFun := Θ.symm.contMDiff.of_le (by simp) }
  have hS₁ : WRT.IsSurgeryOnTori (fun i => S.toSphere i) M o (g ∘ Θ'.symm) :=
    WRT.IsSurgeryOnTori.of_diffeomorph (T := T) (T' := S.toSphere) hsS Θ' hAo fun i =>
      ⟨false, fun t w hw => (hSv i t w hw).symm⟩
  obtain ⟨N, ψ, σ, gN⟩ := S.isOpenTubeFamily_toPeriodOne.exists_isSurgeryGluing
  have : ConnectedSpace N.carrier := gN.connectedSpace
  have hN : WRT.IsSurgeryOnTori (fun i => S.toSphere i) N.carrier
      (Manifold.Orientation.ofOther N.orientation) ψ := by
    have h' := gN.isSurgeryOnTori (Equiv.refl (Fin k))
    convert h' using 1
    funext i x
    show Knot.stereoInv _ = Knot.stereoInv (S i (2 * Real.pi * ((2 * Real.pi)⁻¹ * x.1), x.2))
    rw [mul_inv_cancel_left₀ (by positivity)]
  let C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⋃ j : Fin l, (fun x => Manifold.sphereEquiv A (b j x)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hC : IsCompact C := isCompact_iUnion fun j =>
    (isCompact_Icc.prod isCompact_Icc).image
      ((Manifold.contMDiff_sphereEquiv A (n := 3) |>.continuous).comp (hb.1 j).continuous)
  have hCT : Disjoint C S.toSphere.closedTube := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, y, -, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hx'
    have hw' := mem_closedBall_zero_iff.1 hw
    have := (Manifold.sphereEquiv A).injective ((hSv i t w hw').symm.trans e)
    exact hbT j y (this ▸ T.apply_mem_closedTube_iff.2 hw')
  obtain ⟨Ψ, hΨo, hΨ⟩ := hS₁.exists_diffeomorph_eqOn hN hC hCT
  -- the bands in the two manifolds
  have hgb : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun x => g (b j x) := fun j =>
    hsm.comp_contMDiff (hb.1 j) (hbT j)
  have hopen : IsOpen T.closedTubeᶜ := T.isClosed_closedTube.isOpen_compl
  have hginj : InjOn g T.closedTubeᶜ := fun x hx y hy e => by
    have hout : ∀ z, z ∉ T.closedTube → z ∉ T.openTube := fun z hz hm =>
      hz (by rw [T.closedTube_eq]; exact Or.inl hm)
    obtain ⟨e₀, he₀, -, -⟩ := h
    have h1 := (he₀ x (hout x hx)).symm.trans ((congrArg (fun z => (e₀ z).1) e).trans
      (he₀ y (hout y hy)))
    exact Subtype.ext (Subtype.mk.inj (Kirby.Trace.ball_injective _ h1))
  have hfam : Skein.IsBandFamily (𝓡 3) fun j x => g (b j x) := by
    refine ⟨hgb, fun j s t => congrArg g (hb.2.1 j s t), fun j s t ht => ?_,
      fun i j s t s' t' ht ht' e => hb.2.2.2.1 i j s t s' t' ht ht'
        (hginj (hbT i _) (hbT j _) e),
      fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
    have hgd : MDifferentiableAt (𝓡 3) (𝓡 3) g (b j (s, t)) :=
      (hsm.contMDiffAt (hopen.mem_nhds (hbT j _))).mdifferentiableAt (by simp)
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun x => g (b j x)) (s, t) =
        (mfderiv (𝓡 3) (𝓡 3) g (b j (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b j) (s, t)) :=
      mfderiv_comp (s, t) hgd ((hb.1 j).mdifferentiableAt (by simp))
    rw [hc]
    obtain ⟨D, hD, -⟩ := hor _ (hbT j (s, t))
    refine Injective.comp (g := mfderiv (𝓡 3) (𝓡 3) g (b j (s, t))) (fun v v' hv => D.injective ?_)
      (hb.2.2.1 j s t ht)
    exact (hD v).trans (Eq.trans hv (hD v').symm)
  have hgerm := hfam.isBandGerm
  have himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) Ψ x) := fun x =>
    ((Ψ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hΨfam : Skein.IsBandFamily (𝓡 3) fun j x => Ψ (g (b j x)) :=
    hfam.comp_of_injOn Ψ.contMDiff Ψ.injective.injOn (fun x _ => himm x)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have hagree : ∀ (j : Fin l) (x : ℝ × ℝ), |x.2| ≤ 1 →
      Ψ (g (b j x)) = ψ (toSphereThree (b' j x)) := fun j x hx => by
    have hper : ∀ (f : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ s t, f (s + 1, t) = f (s, t)) → f x = f (Int.fract x.1, x.2) := fun f hf => by
      have h := (show Periodic (fun v => f (v, x.2)) 1 from fun v => hf v x.2).sub_int_mul_eq
        ⌊x.1⌋ (x := x.1)
      simp only [mul_one] at h
      exact h.symm
    have hmem : Manifold.sphereEquiv A (b j x) ∈ C := mem_iUnion.2 ⟨j, (Int.fract x.1, x.2),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hx⟩,
      congrArg (Manifold.sphereEquiv A) (hper (b j) (hb.2.1 j)).symm⟩
    have h1 := hΨ _ hmem
    rw [show (g ∘ Θ'.symm) (Manifold.sphereEquiv A (b j x)) = g (b j x) from
      congrArg g (Θ'.symm_apply_apply (b j x))] at h1
    rw [h1, Knot.toSphereThree_eq_stereoInv, hb']
  obtain ⟨Φ', hΦ', hval⟩ := exists_presentationFunctional_space hp ha S gN hb'B hc
    hΨfam.isBandGerm fun j t => by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show |((t, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp)] with x hx
      exact hagree j x hx.le
  obtain ⟨D, Sd, hDS⟩ := Mc.exists_isLinkPresentedBy (bandLink hgerm)
  have hv : Mc.IsPairValue p a (bandLink hgerm) (D.pairValue p a Sd) :=
    ⟨⟨hp, ha⟩, D, Sd, hDS, rfl⟩
  have hvN : N.IsPairValue p a (bandLink hΨfam.isBandGerm) (D.pairValue p a Sd) := by
    refine hv.of_diffeomorph (φ := Ψ) ?_ ?_
    · rw [← Manifold.Orientation.toOther_ofOther N.orientation]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hΨo
    · simp only [Canon.FramedLink.support, image_iUnion, ← range_comp]
      refine iUnion_congr fun j => congrArg range (funext fun t => ?_)
      exact (tangentMap_comp_at _ (Ψ.mdifferentiable (by simp) _)
        ((hgb j).mdifferentiableAt (by simp))).symm
  have hvN' := hvN.eq_apply hp ha ((S.hasTubeFramings_toPeriodOne_iff _).2 fun i =>
    (S.framingNumber_toSpatial i).symm) gN hΦ'
  have hcls : linkClass (bandLink hgerm) =
      Quotient.mk (_root_.Skein.FramedLink.isotopySetoid (𝓡 3) M) Λ := by
    rw [linkClass_eq_germClass (isGermOf_bandLink hgerm)]
    refine germClass_eq_of_isBandFamily hfam Λ ?_
    rw [hΛ]
    exact (_root_.Skein.bandSet_comp g b).symm
  show ΦM (E.symm _) = _
  rw [← skeinModuleEquiv_mk o finrank_euclideanSpace_fin ℂ a _ Λ hcls]
  simp only [E, LinearEquiv.symm_apply_apply]
  refine ((hΦM _ _ hv).symm.trans hvN').trans (hval.trans ?_)
  rw [hlk]
  rfl

end Export

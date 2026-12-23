/-
Configurations along an isotopy step and on the empty link.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Components
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Support
import Canon.Lemmas.FiniteTypeFoundations.Topology.RelativeKirby.ShrinkSupport
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingChain

/-!
# Normal forms along an isotopy step and without a link

An isotopy step carries a configuration to one whose normal form differs by an isotopy move.  On
the empty link a normal form is the tangle moved by a diffeomorphism of compact support in the box.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.exists_isotopyStep`
* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.eqvGen_of_numComponents_eq_zero`
-/

open Set Filter Topology Function
open Canon (SphereThree SpatialFramedLink toSphereThree ofSphereThree IsOrientationPreserving
  ManifoldOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a m : ℕ} {P : FramedTangleB a m} {L L' : SpatialFramedLink}
  {ψ ψ' : SphereThree → SphereThree} {G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
  {u : ℝ × ℝ × ℝ → E}

/-- The reversed components are run by the reversed parameter. -/
theorem reverseComponents_apply (r : Fin L.numComponents → Bool) (i : Fin L.numComponents)
    (t : ℝ) : (L.reverseComponents r).curve i t = L.curve i (TangleB.negParam (r i) t) ∧
      (L.reverseComponents r).framing i t = L.framing i (TangleB.negParam (r i) t) := by
  show (if r i then L.curve i (-t) else L.curve i t) = _ ∧
    (if r i then L.framing i (-t) else L.framing i t) = _
  cases r i <;> simp [TangleB.negParam]

namespace IsConfiguration

/-- **Along an isotopy step a configuration is carried to one whose normal form is one isotopy
move away.** -/
theorem exists_isotopyStep (hc : IsConfiguration P L ψ G A u) (hs : L.IsIsotopyStep ψ L' ψ')
    (g' : L'.IsGluedBy (ManifoldOrientation.sphere 3) ψ')
    {S : FramedTangleB a (m + L.numComponents)} (hS : IsNormalForm P L A u S) :
    ∃ (G' A' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (u' : ℝ × ℝ × ℝ → E)
      (S' : FramedTangleB a (m + L'.numComponents)),
      IsConfiguration P L' ψ' G' A' u' ∧ IsNormalForm P L' A' u' S' ∧
        TangleMove ⟨_, S⟩ ⟨_, S'⟩ := by
  obtain ⟨r, φ, Φ, e, hφ, hΦ, hcurve, hnum, hmem, hψ⟩ := hs
  have hsm : ContDiff ℝ ∞ (φ.toFun 1) := φ.smooth_at 1
  let h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E :=
    { toFun := φ.toFun 1, invFun := φ.invFun 1, left_inv := φ.left_inv 1,
      right_inv := φ.right_inv 1, contMDiff_toFun := hsm.contMDiff,
      contMDiff_invFun := (φ.smooth_inv_at 1).contMDiff }
  obtain ⟨K, hK, hKfix⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hφ
  obtain ⟨H, hHo, hH, hHN⟩ := exists_sphereDiffeomorph_of_support h hK fun x hx => hKfix hx
  have hN : Φ SphereThree.northPole = SphereThree.northPole := by
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y, toSphereThree y = Φ SphereThree.northPole :=
      ⟨_, Canon.toSphereThree_ofSphereThree hne⟩
    have : Φ (toSphereThree (h.symm y)) = toSphereThree y :=
      (hΦ _).trans (congrArg toSphereThree (h.apply_symm_apply y))
    exact Canon.toSphereThree_ne_northPole _ (Φ.injective (this.trans hy))
  have hΦH : ∀ q, Φ q = H q := fun q => by
    by_cases hq : q = SphereThree.northPole
    · rw [hq, hN, hHN.self_of_nhds]
    · rw [← Canon.toSphereThree_ofSphereThree hq, hΦ, hH]
      rfl
  have hΦo : IsOrientationPreserving (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) Φ := by rwa [show ⇑Φ = ⇑H from funext hΦH]
  have hread : ∀ x, readBox (A.trans Φ) (h x) = readBox A x := fun x => by
    show spaceEquiv.symm (ofSphereThree (A.symm (Φ.symm (toSphereThree (h x))))) = _
    rw [show toSphereThree (h x) = Φ (toSphereThree x) from (hΦ x).symm, Φ.symm_apply_apply]
    rfl
  have hc' : IsConfiguration P L' ψ' G (A.trans Φ) (h ∘ u) := by
    refine ⟨hΦo.comp hc.orientation (Φ.contMDiff.mdifferentiable (by simp))
      (A.contMDiff.mdifferentiable (by simp)), fun q hq e1 =>
        hc.exterior_finite q hq (Φ.injective (e1.trans hN.symm)), ?_, ?_⟩
    · filter_upwards [hc.exterior] with q hq
      exact ⟨fun hm => hq.1 ((hmem _).1 hm), (hψ _ hq.1).trans hq.2⟩
    · filter_upwards [hc.passive] with p hp
      have hp' : toSphereThree (u p) ∉ L.toLink.sphereImage := fun hm =>
        hp.2.1 (toSphereThree_mem_sphereImage.1 hm)
      refine ⟨hsm.contDiffAt.comp p hp.1, fun hm => hp' ((hmem _).1 ?_), ?_⟩
      · rw [hΦ]
        exact mem_image_of_mem _ hm
      · rw [← hp.2.2, ← hψ _ hp', hΦ]
        rfl
  obtain ⟨S', hS'⟩ := hc'.exists_isNormalForm g'
  refine ⟨G, _, _, S', hc', hS', ?_⟩
  obtain ⟨hw, hh, harc, hcirc, hlink⟩ := hS
  obtain ⟨hw', hh', harc', hcirc', hlink'⟩ := hS'
  have hu : readBox (A.trans Φ) ∘ (h ∘ u) = readBox A ∘ u := funext fun p => hread (u p)
  rw [hu] at harc' hcirc'
  let Lr := L.reverseComponents r
  let e' : Fin (m + L.numComponents) ≃ Fin (m + L'.numComponents) :=
    finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr e).trans finSumFinEquiv)
  let r' : Fin (m + L.numComponents) → Bool := Fin.addCases (fun _ => false) r
  have hkey : ∀ i t, readBox (A.trans Φ) (L'.curve (e i) t) =
      S.circle (Fin.natAdd m i) (TangleB.negParam (r i) t) := fun i t => by
    rw [← hcurve i t, (hlink i _).1, ← (reverseComponents_apply r i t).1]
    exact hread _
  refine tangleMove_of_components e' r' (hw'.trans hw.symm) (hh'.trans hh.symm)
    (fun i t ht => ⟨(harc' i t ht).1.trans ((hread _).trans (harc i t ht).1.symm),
      (harc' i t ht).2.trans (harc i t ht).2.symm⟩) (fun j t => ?_) fun j => ?_
  · induction j using Fin.addCases with
    | left j =>
      simpa [e', r', TangleB.negParam] using
        (hcirc' j t).1.trans ((hread _).trans (hcirc j t).1.symm)
    | right i => simpa [e', r'] using (hlink' (e i) t).1.trans (hkey i t)
  induction j using Fin.addCases with
  | left j =>
    refine ⟨fun _ => S.circleFrame (Fin.castAdd _ j),
      (S.circleFrame_contDiff _).comp contDiff_snd, fun _ => S.circleFrame_periodic _,
      fun _ t c => ?_, fun t => by simp [r', TangleB.negParam], fun t => ?_⟩
    · simpa [r', TangleB.negParam] using S.circleFrame_not_tangent (Fin.castAdd _ j) t c
    · simpa [e'] using ((hcirc' j t).2.trans (hcirc j t).2.symm).symm
  | right i =>
    set w : Fin L'.numComponents → ℝ → E := fun k t =>
      fderiv ℝ (φ.toFun 1) (Lr.curve (e.symm k) t) (Lr.framing (e.symm k) t) with hwdef
    have hwf : ∀ k, Canon.IsFraming (L'.curve k) (w k) := fun k => by
      rw [show L'.curve k = fun t => φ.toFun 1 (Lr.curve (e.symm k) t) from funext fun t =>
        ((hcurve (e.symm k) t).trans (by rw [e.apply_symm_apply])).symm]
      exact (Lr.isFraming _).map hsm (φ.smooth_inv_at 1) (φ.left_inv 1) (Lr.smooth _)
        (Lr.periodic _)
    have hwe : ∀ i, w (e i) = fun t => fderiv ℝ (φ.toFun 1) (Lr.curve i t) (Lr.framing i t) :=
      fun i => by simp only [hwdef, e.symm_apply_apply]
    obtain ⟨F, hF, hFf, hF0, hF1⟩ : Canon.AreFramingsHomotopic (L'.curve (e i)) (w (e i))
        (L'.framing (e i)) := by
      refine Canon.SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq hwf L'.isFraming
        (e i) ?_
      refine (Canon.SpatialFramedLink.framingNumber_eq_of_isotopy (F := Lr)
        (G := ⟨L'.toLink, w, hwf⟩) e φ (fun _ => .id) hcurve (fun k => ?_) i).trans
        ((L.framingNumber_reverseComponents r i).trans (hnum i).symm)
      show Canon.AreFramingsHomotopic (L'.curve (e k)) _ (w (e k))
      rw [← hwe k]
      exact (hwf (e k)).homotopic_refl
    have himg : ∀ t, L'.curve (e i) t ∈ L'.toLink.image := fun t =>
      mem_iUnion.2 ⟨e i, t, rfl⟩
    have hd := fun t => hc'.fderiv_readBox_injective (himg t)
    have hcd : (fun t => S.circle (Fin.natAdd m i) (TangleB.negParam (r i) t)) =
        fun t => readBox (A.trans Φ) (L'.curve (e i) t) := funext fun t => (hkey i t).symm
    refine ⟨fun s t => fderiv ℝ (readBox (A.trans Φ)) (L'.curve (e i) t) (F s t),
      contDiff_iff_contDiffAt.2 fun p => (((hd p.2).1.fderiv_right (m := ∞) (by simp)).comp p
        ((L'.smooth (e i)).contDiffAt.comp p contDiffAt_snd)).clm_apply hF.contDiffAt,
      fun s t => by simp only [(hFf s).periodic t, L'.periodic (e i) t],
      fun s t c => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [r', Fin.addCases_right]
      rw [hcd, show deriv (fun t => readBox (A.trans Φ) (L'.curve (e i) t)) t =
          fderiv ℝ (readBox (A.trans Φ)) (L'.curve (e i) t) (deriv (L'.curve (e i)) t) from
        fderiv_comp_deriv t ((hd t).1.differentiableAt (by simp))
          ((L'.smooth (e i)).differentiable (by simp) t), ← map_smul]
      exact fun e1 => (hFf s).ne_smul_deriv t c ((hd t).2 e1)
    · show _ = S.circleFrame (Fin.natAdd m i) (TangleB.negParam (r' (Fin.natAdd m i)) t)
      rw [show r' (Fin.natAdd m i) = r i from Fin.addCases_right i, (hlink i _).2]
      simp only [hF0, hwe]
      rw [← (reverseComponents_apply r i t).1, ← (reverseComponents_apply r i t).2,
        ← show (fun x => readBox (A.trans Φ) (φ.toFun 1 x)) = readBox A from funext hread,
        ← hcurve i t]
      exact (DFunLike.congr_fun (fderiv_comp (g := readBox (A.trans Φ)) _
        (by rw [hcurve i t]; exact (hd t).1.differentiableAt (by simp))
        (hsm.differentiable (by simp) _)) _).symm
    · simp only [e', Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
        Sum.map_inr, finSumFinEquiv_apply_right, (hlink' (e i) t).2, hF1]

/-- **On the empty link a normal form is isotopic to the tangle.** -/
theorem eqvGen_of_numComponents_eq_zero (hc : IsConfiguration P L ψ G A u)
    (g : L.IsGluedBy (ManifoldOrientation.sphere 3) ψ) (h0 : L.numComponents = 0)
    {S : FramedTangleB a (m + L.numComponents)} (hS : IsNormalForm P L A u S) :
    Relation.EqvGen TangleMove ⟨_, S⟩ ⟨m, P⟩ := by
  obtain ⟨D, -, rfl⟩ := g.exists_diffeomorph_of_numComponents_eq_zero h0
  let Θ := (G.trans D.symm).trans A.symm
  have hΘ : ∀ᶠ q in 𝓝ˢ (boxExterior P.width P.height), Θ q = q :=
    hc.exterior.mono fun q hq => by
      show A.symm (D.symm (G q)) = q
      rw [← hq.2, D.symm_apply_apply, A.symm_apply_apply]
  obtain ⟨V, hV, hXV, hVe⟩ := eventually_nhdsSet_iff_exists.1 hΘ
  have hNX := (isCompact_boxExterior P.width P.height).2
  set C : Set (ℝ × ℝ × ℝ) := boxSphere ⁻¹' Vᶜ with hCdef
  have hC : IsCompact C :=
    (Canon.isOpenEmbedding_toSphereThree.comp
      spaceEquiv.toHomeomorph.isOpenEmbedding).isInducing.isCompact_preimage'
        hV.isClosed_compl.isCompact fun q hq =>
      ⟨spaceEquiv.symm (ofSphereThree q), by
        show boxSphere _ = q
        rw [boxSphere, spaceEquiv.apply_symm_apply,
          Canon.toSphereThree_ofSphereThree fun e => hq (by rw [e]; exact hXV hNX)]⟩
  have hCb : C ⊆ TangleB.openBox P.width P.height := fun p hp => by
    by_contra hb
    exact hp (hXV fun ⟨q, hq, e⟩ => hb ((boxSphere_spec q).1 e ▸ hq))
  have hid : ∀ q ∈ V, Θ q = q := hVe
  have hNfix : Θ SphereThree.northPole = SphereThree.northPole := hid _ (hXV hNX)
  let Φ : (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun T p =>
    spaceEquiv.symm (ofSphereThree (T (boxSphere p)))
  have hne : ∀ T : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, T SphereThree.northPole =
      SphereThree.northPole → ∀ p, T (boxSphere p) ≠ SphereThree.northPole := fun T hT p e =>
    (boxSphere_spec p).2.2.2 (T.injective (e.trans hT.symm))
  have hsmooth : ∀ T : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, T SphereThree.northPole =
      SphereThree.northPole → ContDiff ℝ ∞ (Φ T) := fun T hT =>
    contDiff_iff_contDiffAt.2 fun p => by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (ofSphereThree ∘ T ∘ boxSphere) p :=
        (Canon.isLocalDiffeomorphAt_ofSphereThree (hne T hT p)).1.contMDiffAt.comp p
          (T.contMDiff.contMDiffAt.comp p (Canon.contMDiff_toSphereThree.contMDiffAt.comp _
            spaceEquiv.contDiff.contMDiff.contMDiffAt))
      exact spaceEquiv.symm.contDiff.contDiffAt.comp p (contMDiffAt_iff_contDiffAt.1 h1)
  have hNs : Θ.symm SphereThree.northPole = SphereThree.northPole :=
    (congrArg Θ.symm hNfix).symm.trans (Θ.symm_apply_apply _)
  obtain ⟨hT, hiso⟩ := exists_fixedEndIsotopic_image_of_support P (hsmooth Θ hNfix)
    (hsmooth Θ.symm hNs) (fun p => by
      show spaceEquiv.symm (ofSphereThree (Θ.symm (boxSphere (spaceEquiv.symm
        (ofSphereThree (Θ (boxSphere p))))))) = p
      rw [show boxSphere (spaceEquiv.symm (ofSphereThree (Θ (boxSphere p)))) = Θ (boxSphere p) by
        rw [boxSphere, spaceEquiv.apply_symm_apply,
          Canon.toSphereThree_ofSphereThree (hne Θ hNfix p)], Θ.symm_apply_apply, boxSphere,
        Canon.ofSphereThree_toSphereThree, spaceEquiv.symm_apply_apply])
    hC hCb fun p hp => by
      show spaceEquiv.symm (ofSphereThree (Θ (boxSphere p))) = p
      rw [hid _ (not_not.1 hp), boxSphere, Canon.ofSphereThree_toSphereThree,
        spaceEquiv.symm_apply_apply]
  have hu : ∀ p ∈ P.carrier, readBox A ∘ u =ᶠ[𝓝 p] Φ Θ := fun p hp => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hc.passive p hp] with q hq
    show spaceEquiv.symm (ofSphereThree (A.symm (toSphereThree (u q)))) =
      spaceEquiv.symm (ofSphereThree (A.symm (D.symm (G (boxSphere q)))))
    rw [← hq.2.2, D.symm_apply_apply]
  obtain ⟨hw, hh, harc, hcirc, -⟩ := hS
  have hE : IsEmpty (Fin L.numComponents) := by rw [h0]; infer_instance
  let e' : Fin (m + L.numComponents) ≃ Fin m :=
    finSumFinEquiv.symm.trans (Equiv.sumEmpty _ _)
  refine (Relation.EqvGen.rel _ _ (tangleMove_of_eq e' (S' := hT.image) hw.symm hh.symm
    (fun i t ht => ?_) fun j t => ?_)).trans _ _ _ (Relation.EqvGen.symm _ _
      (.rel _ _ (.isotopy (fun _ => false) (by rw [FramedTangleB.reverse_false]; exact hiso))))
  · have hp : P.arc i t ∈ P.carrier := .inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    rw [(harc i t ht).1, (harc i t ht).2]
    exact ⟨(hu _ hp).self_of_nhds.symm, by rw [(hu _ hp).fderiv_eq]; rfl⟩
  · induction j using Fin.addCases with
    | left j =>
      have hp : P.circle j t ∈ P.carrier := .inr (mem_iUnion.2 ⟨j, t, rfl⟩)
      rw [(hcirc j t).1, (hcirc j t).2, (hu _ hp).fderiv_eq]
      simp only [e', Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumEmpty_apply_inl]
      exact ⟨(hu _ hp).self_of_nhds.symm, rfl⟩
    | right i => exact hE.elim i

end IsConfiguration

end FiniteTypeFoundations.RelativeKirby

end

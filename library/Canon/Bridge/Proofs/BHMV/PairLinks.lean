/-
Bands of a link in the result of surgery on part of a tube in space, and their pair value.
-/
import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Bridge.Proofs.BHMV.PairTori
import Canon.Bridge.Proofs.Skein.ClassEquiv
import Canon.Bridge.Proofs.Surgery.TubeRadii
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationExistence

/-!
# Links carried by a surgery from part of a tube in space

Let a tube in space be given around a link of `k + l` components.  Surgery on the first `k`
solid tori carries the strips of the other `l` tori to a family of bands in the surgered
manifold.  The value of the invariant of pairs on the link along these bands is the normalised
bracket of the whole link threaded with the Kirby colour on the first `k` components.

## Main definitions and results

* `Knot.Tube.surgeryTubes`, `Knot.Tube.gluedBand`.
* `Knot.Tube.isBandFamily_gluedBand`: the strips give bands in the surgered manifold.
* `Knot.Tube.isPairValue_gluedBand`: the value of the pair.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Real Canon Polynomial

namespace Knot.Tube

variable {k l : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + l)} (S : Tube K)

/-- The first `k` tori of the tube, in period one. -/
def surgeryTubes : Fin k → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
  (S.relabel (Fin.castAddEmb l) fun _ => false).toPeriodOne

/-- The link of the first `k` components, in period one. -/
abbrev surgeryLink (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + l)) : Canon.Link :=
  ((K.sublink (Fin.castAddEmb l)).reorient fun _ => false).toPeriodOne

/-- The first `k` tori are tubes of their cores. -/
theorem isOpenTubeFamily_surgeryTubes :
    (surgeryLink K).IsOpenTubeFamily S.surgeryTubes :=
  (S.relabel (Fin.castAddEmb l) fun _ => false).isOpenTubeFamily_toPeriodOne

/-- The first `k` components framed by the first vectors of their discs. -/
def surgeryFramedLink : SpatialFramedLink :=
  ⟨surgeryLink K, Canon.Link.normalField S.surgeryTubes 1,
    S.isOpenTubeFamily_surgeryTubes.isFraming_normalField⟩

/-- The first tubes realise the framing numbers of these components. -/
theorem hasTubeFramings_surgeryTubes :
    (surgeryLink K).HasTubeFramings S.surgeryTubes S.surgeryFramedLink.framingNumber := by
  have h := ((S.relabel (Fin.castAddEmb l) fun _ => false).hasTubeFramings_toPeriodOne_iff
    fun i => ((S.relabel (Fin.castAddEmb l) fun _ => false).corePair i).linkingNumber 0 1).2
    fun _ => rfl
  exact (funext h.framingNumber_eq).symm ▸ h

/-- The linking matrix of the first `k` components is the corner of the linking matrix. -/
theorem linkingMatrix_surgeryFramedLink :
    S.surgeryFramedLink.linkingMatrix =
      S.toSpatial.linkingMatrix.submatrix (Fin.castAdd l) (Fin.castAdd l) := by
  refine Matrix.ext fun (i j : Fin k) => ?_
  have hc : ∀ i : Fin k, S.surgeryFramedLink.curve i =
      S.toSpatial.curve (Fin.castAdd l i) := fun i => rfl
  show S.surgeryFramedLink.linkingMatrix i j =
    S.toSpatial.linkingMatrix (Fin.castAdd l i) (Fin.castAdd l j)
  rcases eq_or_ne i j with rfl | h
  · refine (dif_pos rfl).trans ((SpatialFramedLink.framingNumber_eq_of_curve_eq
      (congrFun (hc i)) fun _ => rfl).trans ?_)
    symm
    exact dif_pos rfl
  · refine (dif_neg h).trans (Eq.trans ?_ (dif_neg ((Fin.castAdd_injective k l).ne h)).symm)
    show round (gaussLinkingIntegral (S.surgeryFramedLink.curve i)
      (S.surgeryFramedLink.curve j)) = _
    rw [hc, hc]
    rfl

/-- The strip of the `j`-th remaining torus, carried by `ψ`. -/
def gluedBand {M : Type*} (ψ : SphereThree → M) (j : Fin l) (q : ℝ × ℝ) : M :=
  ψ (toSphereThree (S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ))))

/-- The remaining tori miss the cores of the surgery tori. -/
theorem toPeriodOne_natAdd_notMem (j : Fin l) (p : ℝ × ℂ) :
    S.toPeriodOne (Fin.natAdd k j) p ∉ (surgeryLink K).image := by
  intro h
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
  have hs' : S.toPeriodOne (Fin.castAdd l i) (s, 0) = S.toPeriodOne (Fin.natAdd k j) p :=
    (S.core (Fin.castAdd l i) _).trans hs
  have he := (S.isOpenTubeFamily_toPeriodOne.eq_imp _ _ _ _ hs').1
  have hv : (i : ℕ) = k + j := congrArg (fun x : Fin (k + l) => (x : ℕ)) he
  have hi : (i : ℕ) < k := i.isLt
  omega

/-- The framed link in space along the remaining tori. -/
def restLink : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numComponents := l
  band j := S.toSpatial.toFramedLink.band (Fin.natAdd k j)
  isFramedLinkBand :=
    have h := S.toSpatial.toFramedLink.isFramedLinkBand
    ⟨fun _ => h.smooth _, fun _ => h.periodic _,
      fun _ _ s t hst => ⟨Fin.natAdd_injective l k (h.injective _ _ s t hst).1,
        (h.injective _ _ s t hst).2⟩,
      fun _ => h.independent _⟩

variable {M : Canon.ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin k → ℝ × ℂ → M.carrier}

/-- Surgery carries the remaining strips to a family of bands. -/
theorem isBandFamily_gluedBand
    (g : (surgeryLink K).IsSurgeryGluing M.orientation S.surgeryTubes ψ σ) :
    Skein.IsBandFamily (𝓡 3) (S.gluedBand ψ) := by
  have hout : ∀ x ∉ (surgeryLink K).image, toSphereThree x ∉ (surgeryLink K).sphereImage :=
    fun x hx ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy)
  have hτ := S.isOpenTubeFamily_toPeriodOne
  have hι : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (q.1, (q.2 : ℂ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    fun q => hasFDerivAt_fst.prodMk (Complex.ofRealCLM.hasFDerivAt.comp q hasFDerivAt_snd)
  have hη : ∀ j : Fin l, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ)) := fun j =>
    (hτ.smooth _).comp (contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hloc : ∀ (j : Fin l) (q : ℝ × ℝ), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (ψ ∘ toSphereThree) (S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ))) :=
    fun j q => g.isLocalDiffeomorphAt_exterior (S.toPeriodOne_natAdd_notMem j _)
  refine ⟨fun j q => ContMDiffAt.comp (g := ψ ∘ toSphereThree) q (hloc j q).contMDiffAt
    (hη j).contMDiff.contMDiffAt,
    fun j s t => ?_, fun j s t _ => ?_, fun i j s t s' t' _ _ h => ?_,
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · exact congrArg (fun x => ψ (toSphereThree x)) (hτ.periodic (Fin.natAdd k j) s (t : ℂ))
  · show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      ((ψ ∘ toSphereThree) ∘ fun q : ℝ × ℝ => S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ)))
        (s, t))
    rw [mfderiv_comp (g := ψ ∘ toSphereThree)
      (f := fun q : ℝ × ℝ => S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ))) (s, t)
      ((hloc j (s, t)).mdifferentiableAt (by simp))
      ((hη j).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    have hd : Injective (fderiv ℝ (fun q : ℝ × ℝ =>
        S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ))) (s, t)) := by
      have hd' : HasFDerivAt (fun q : ℝ × ℝ => S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ)))
          _ (s, t) :=
        ((hτ.smooth _).differentiable (by simp) _).hasFDerivAt.comp (s, t) (hι (s, t))
      rw [hd'.fderiv]
      refine (hτ.deriv_bijective _ _).1.comp fun a b hab => ?_
      simp only [Prod.ext_iff] at hab
      exact Prod.ext hab.1 (by simpa using hab.2)
    exact ((hloc j (s, t)).mfderivToContinuousLinearEquiv (by simp)).injective.comp hd
  · have h' := toSphereThree_injective (g.exterior_injective
      (hout _ (S.toPeriodOne_natAdd_notMem i _)) (hout _ (S.toPeriodOne_natAdd_notMem j _)) h)
    obtain ⟨hij, hw, m, hm⟩ := hτ.eq_imp _ _ _ _ h'
    refine ⟨Fin.natAdd_injective l k hij, Complex.ofReal_injective hw, ?_⟩
    exact ⟨m, hm⟩

/-- The link along the carried strips is carried from the framed link in space. -/
theorem band_bandLink_gluedBand
    (g : (surgeryLink K).IsSurgeryGluing M.orientation S.surgeryTubes ψ σ) (j : Fin l) (t : ℝ) :
    (_root_.Skein.OtherBridge.bandLink (S.isBandFamily_gluedBand g).isBandGerm).band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (S.restLink.band j t) := by
  let η : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    S.toPeriodOne (Fin.natAdd k j) (q.1, (q.2 : ℂ))
  have hη : HasFDerivAt η _ (t, 0) :=
    ((S.isOpenTubeFamily_toPeriodOne.smooth _).differentiable (by simp) _).hasFDerivAt.comp (t, 0)
      (hasFDerivAt_fst.prodMk (Complex.ofRealCLM.hasFDerivAt.comp (t, 0) hasFDerivAt_snd))
  have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) (η (t, 0)) :=
    g.isLocalDiffeomorphAt_exterior (S.toPeriodOne_natAdd_notMem j _)
  show tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((ψ ∘ toSphereThree) ∘ η) _ = _
  rw [tangentMap_comp_at _ (hl.mdifferentiableAt (by simp)) hη.hasMFDerivAt.mdifferentiableAt]
  refine congrArg _ (Bundle.TotalSpace.ext (S.isOpenTubeFamily_toPeriodOne.core _ t) (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) η (t, 0) (0, 1) = _
  rw [mfderiv_eq_fderiv, hη.fderiv]
  rfl

open Canon.Skein Canon.Skein.SpaceBracket in
/-- The invariant of pairs on the link along the carried strips is the normalised bracket of the
whole link with the Kirby colour on the surgery components. -/
theorem isPairValue_gluedBand [ConnectedSpace M.carrier] {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (g : (surgeryLink K).IsSurgeryGluing M.orientation S.surgeryTubes ψ σ) :
    M.IsPairValue p a
      (_root_.Skein.OtherBridge.bandLink (S.isBandFamily_gluedBand g).isBandGerm)
      (LinkDiagram.so3Eta p a ^ (1 + k) * LinkDiagram.bhmvKappa p a ^
          (-(IntegralForm.signature
            (S.toSpatial.linkingMatrix.submatrix (Fin.castAdd l) (Fin.castAdd l)))) *
        threadValue a S.toSpatial.toFramedLink
          (Fin.addCases (fun _ : Fin k => levelKirbyColour a p) fun _ => X)) := by
  set L : Canon.FramedLink (𝓡 3) M.carrier :=
    _root_.Skein.OtherBridge.bandLink (S.isBandFamily_gluedBand g).isBandGerm with hL_def
  have ht := S.hasTubeFramings_surgeryTubes
  obtain ⟨Φ, hΦ⟩ := g.exists_presentationFunctional (G := S.surgeryFramedLink) hp ha ht
  obtain ⟨D, T, hDT⟩ := M.exists_isLinkPresentedBy L
  have hv : M.IsPairValue p a L (D.pairValue p a T) := ⟨⟨hp, ha⟩, D, T, hDT, rfl⟩
  suffices h : D.pairValue p a T = _ by rw [h] at hv; exact hv
  rw [hv.eq_apply hp ha ht g hΦ]
  have hd : Disjoint S.restLink.image S.surgeryFramedLink.toFramedLink.image :=
    disjoint_left.2 fun y hy hy' => by
      obtain ⟨j, s, rfl⟩ := FramedLink.mem_image.1 hy
      obtain ⟨i, t, ht'⟩ := FramedLink.mem_image.1 hy'
      refine S.toPeriodOne_natAdd_notMem j (s, 0) (mem_iUnion.2 ⟨i, t, ?_⟩)
      exact ht'.trans (S.core _ _).symm
  have hband : ∀ (j : Fin l) t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (S.restLink.band j t) :=
    S.band_bandLink_gluedBand g
  have hX := hΦ.apply_threadEach_of_band_eq g S.restLink hd L (Equiv.refl (Fin l)) hband
    fun _ => X
  refine (congrArg Φ (SkeinModule.threadEach_X L)).symm.trans (hX.trans ?_)
  rw [S.linkingMatrix_surgeryFramedLink]
  refine congrArg₂ (· * ·) rfl (Eq.trans (congrArg (spaceBracket a) ?_)
    (spaceBracket_threadEach a S.toSpatial.toFramedLink _))
  let P : Fin (k + l) → ℂ[X] := Fin.addCases (fun _ : Fin k => levelKirbyColour a p) fun _ => X
  refine Eq.trans (congrArg (SkeinModule.threadEach (standardOrientation 3) a _)
    (funext fun c : Fin (l + k) => (?_ : _ = P (finAddFlip c))))
    ((SkeinModule.threadEach_of_band_eq (K := S.restLink.union S.surgeryFramedLink.toFramedLink hd)
      (K' := S.toSpatial.toFramedLink) (finAddFlip : Fin (l + k) ≃ Fin (k + l))
      (fun _ => false) (fun c t => ?_) (P ∘ finAddFlip)).symm.trans
      (congrArg (SkeinModule.threadEach (standardOrientation 3) a S.toSpatial.toFramedLink)
        (funext fun c => congrArg P (Equiv.apply_symm_apply _ c))))
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) c
    · exact (Fin.append_left (fun _ : Fin l => (X : ℂ[X]))
        (fun _ : Fin k => levelKirbyColour a p) j).trans (by simp [P])
    · exact (Fin.append_right (fun _ : Fin l => (X : ℂ[X]))
        (fun _ : Fin k => levelKirbyColour a p) i).trans (by simp [P])
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) c
    · exact (congrArg (fun i => S.toSpatial.toFramedLink.band i t)
        (finAddFlip_apply_castAdd j k)).trans
        (congrFun (Fin.append_left S.restLink.band _ j) t).symm
    · exact (congrArg (fun i => S.toSpatial.toFramedLink.band i t)
        (finAddFlip_apply_natAdd i l)).trans
        (congrFun (Fin.append_right S.restLink.band S.surgeryFramedLink.toFramedLink.band i) t).symm

end Knot.Tube

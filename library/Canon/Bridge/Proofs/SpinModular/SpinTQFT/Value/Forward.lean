/-
The forward formula of the spin values with fermion loops.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Parities
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Twisted
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Unique
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationUnique

/-!
# The forward formula

In a connected manifold the value of level `2 r` of a link with odd colours together with framed
loops off it coloured by the fermion is the sum over the classes twisted on the link of the spin
values, each with the product of the signs of the class on the loops.

## Main definitions

* `Canon.SpinModular.IsBandFrameCurve`: the curves of frames of a framed link in a manifold.

## Main results

* `Canon.SpinModular.IsSpinRoot.apply_fermionLoops_eq_sum`
-/

noncomputable section

open Polynomial Function Set
open scoped Manifold ContDiff Real

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue existsUnique_linkingValues)
open Canon.Skein Canon.Skein.SpaceBracket

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3}

/-- A curve of positive frames begins with the velocity and the framing of a component. -/
def IsBandFrameCurve (L : FramedLink (𝓡 3) M.carrier) (j : Fin L.numComponents)
    (γ : C(Circle, PositiveFrames M.orientation 3)) : Prop :=
  ∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1 0 =
      tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (fun u => (L.band j u).proj)
        (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) ∧
    (γ (Circle.exp (2 * π * t))).1 1 = L.band j t

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → M.carrier} {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}

/-- The curves of frames of a link read off a surgery link are those of the components read. -/
theorem IsBandFrameCurve.isFrameCurve (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    {K : SpatialFramedLink} (hKF : K.IsApart F) {Λ : FramedLink (𝓡 3) M.carrier}
    {κ : Fin Λ.numComponents ≃ Fin K.numComponents}
    (hK : ∀ j t, Λ.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band (κ j) t))
    {j : Fin Λ.numComponents} {γ : C(Circle, PositiveFrames M.orientation 3)}
    (hγ : IsBandFrameCurve Λ j γ) : K.IsFrameCurve (ψ ∘ toSphereThree) (κ j) γ := by
  intro t
  refine ⟨(hγ t).1.trans ?_, (hγ t).2.trans (hK j t)⟩
  have hoff : K.curve (κ j) t ∉ F.toLink.image := fun hm => by
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    exact hKF (κ j) l t u hu.symm
  rw [show (fun u => (Λ.band j u).proj) = (ψ ∘ toSphereThree) ∘ K.curve (κ j) from
    funext fun u => congrArg Bundle.TotalSpace.proj (hK j u)]
  refine (tangentMap_comp_at _
    ((g.isLocalDiffeomorphAt_exterior hoff).mdifferentiableAt (by simp))
    ((K.smooth (κ j)).contMDiff.mdifferentiableAt (by simp))).trans (congrArg _ ?_)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (K.curve (κ j)) t (1 : ℝ) = deriv (K.curve (κ j)) t
  rw [mfderiv_eq_fderiv]
  rfl

/-- Two links of a manifold are read off one gluing apart from each other. -/
theorem exists_readings (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (L Λ : FramedLink (𝓡 3) M.carrier) (hd : Disjoint L.image Λ.image) :
    ∃ (D : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier)
      (_ : F.toLink.IsSurgeryGluing M.orientation τ (D ∘ ψ) fun i => D ∘ σ i)
      (R K : SpatialFramedLink) (_ : R.IsApart F) (_ : K.IsApart F) (_ : R.IsApart K)
      (ι : Fin L.numComponents ≃ Fin R.numComponents)
      (κ : Fin Λ.numComponents ≃ Fin K.numComponents),
      (∀ j t, L.band j t =
        tangentMap (𝓡 3) (𝓡 3) ((D ∘ ψ) ∘ toSphereThree) (R.toFramedLink.band (ι j) t)) ∧
      ∀ j t, Λ.band j t =
        tangentMap (𝓡 3) (𝓡 3) ((D ∘ ψ) ∘ toSphereThree) (K.toFramedLink.band (κ j) t) := by
  obtain ⟨D, -, g', -, hoff⟩ := g.exists_general_position (n := 0) (σ := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ (L.union Λ hd)
  obtain ⟨R₀, ι, hdR, hR⟩ := g'.exists_reading L fun i t => by
    obtain ⟨x, hx, e⟩ := hoff (Fin.castAdd Λ.numComponents i) t
    exact ⟨x, hx, e.trans (congrArg Bundle.TotalSpace.proj
      (congrFun (Fin.append_left L.band Λ.band i) t))⟩
  obtain ⟨K₀, κ, hdK, hK⟩ := g'.exists_reading Λ fun i t => by
    obtain ⟨x, hx, e⟩ := hoff (Fin.natAdd L.numComponents i) t
    exact ⟨x, hx, e.trans (congrArg Bundle.TotalSpace.proj
      (congrFun (Fin.append_right L.band Λ.band i) t))⟩
  refine ⟨D, g', WritheForm.toSpatial R₀, WritheForm.toSpatial K₀,
    fun i j x y e => disjoint_left.1 hdR (FramedLink.mem_image.2 ⟨i, x, rfl⟩)
      (mem_iUnion.2 ⟨j, y, e.symm⟩),
    fun i j x y e => disjoint_left.1 hdK (FramedLink.mem_image.2 ⟨i, x, rfl⟩)
      (mem_iUnion.2 ⟨j, y, e.symm⟩),
    fun (i : Fin R₀.numComponents) (j : Fin K₀.numComponents) x y e => ?_, ι, κ, hR, hK⟩
  refine disjoint_left.1 hd (FramedLink.mem_image.2 ⟨ι.symm i, x, rfl⟩)
    (FramedLink.mem_image.2 ⟨κ.symm j, y, ?_⟩)
  simp only [hK, hR, Equiv.apply_symm_apply]
  exact congrArg (fun q => D (ψ (toSphereThree q))) e.symm

/-- Parities with one class are equal. -/
theorem parities_eq_of_class {R : SpatialFramedLink} {L : FramedLink (𝓡 3) M.carrier}
    {ι : Fin L.numComponents ≃ Fin R.numComponents}
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {s : OffClass M.orientation L.image} (hs : HasTurnValue (1 : ZMod 2) s)
    {u v : Fin F.numComponents → ZMod 2} {e : Fin R.numComponents → ZMod 2}
    (hu : HasParitiesBeside F R ψ s u e) (hv : HasParitiesBeside F R ψ s v e) : u = v := by
  obtain ⟨eJ, he⟩ := exists_offField g hRF hR
  obtain ⟨T, hT⟩ := (R.join F hRF).toLink.exists_isOpenTubeFamily
  obtain ⟨w, -, huniq⟩ := existsUnique_linkingValues hT (s.comp (singularHomologyMap 1 eJ))
  have h := (huniq _ ((hasParitiesBeside_iff g hRF hR he hs u e).1 hu)).trans
    (huniq _ ((hasParitiesBeside_iff g hRF hR he hs v e).1 hv)).symm
  funext i
  have h' : Fin.append e u (Fin.natAdd R.numComponents i) =
      Fin.append e v (Fin.natAdd R.numComponents i) := congrFun h (surgeryIndex hRF i)
  simpa only [Fin.append_right] using h'

variable {a : ℂˣ} {r : ℕ} {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}

/-- The value of coloured links read off a surgery link in one union. -/
theorem apply_union_eq_threadValue {R K : SpatialFramedLink} {L Λ : FramedLink (𝓡 3) M.carrier}
    (hd : Disjoint L.image Λ.image) (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hΦ : F.IsPresentationFunctional ψ (2 * r) Φ) (hRK : R.IsApart K)
    (h3 : (R.join K hRK).IsApart F) {ι : Fin L.numComponents ≃ Fin R.numComponents}
    {κ : Fin Λ.numComponents ≃ Fin K.numComponents}
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    (hK : ∀ j t, Λ.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band (κ j) t))
    (P : Fin R.numComponents → ℂ[X]) (P' : Fin K.numComponents → ℂ[X]) :
    Φ (SkeinModule.threadEach M.orientation a (L.union Λ hd)
        (Fin.append (P ∘ ι) (P' ∘ κ) : Fin (L.numComponents + Λ.numComponents) → ℂ[X])) =
      surgeryNorm a (2 * r) F * threadValue a ((R.join K hRK).join F h3).toFramedLink
        (Fin.append (Fin.append P P') fun _ => levelKirbyColour a (2 * r) :
          Fin (R.numComponents + K.numComponents + F.numComponents) → ℂ[X]) := by
  have hdRK := disjoint_image_of_isApart h3
  let e₀ : Fin (L.numComponents + Λ.numComponents) ≃ Fin (R.numComponents + K.numComponents) :=
    finSumFinEquiv.symm.trans ((ι.sumCongr κ).trans finSumFinEquiv)
  have he₀l : ∀ j, e₀ (Fin.castAdd _ j) = Fin.castAdd _ (ι j) := fun j => by simp [e₀]
  have he₀r : ∀ j, e₀ (Fin.natAdd _ j) = Fin.natAdd _ (κ j) := fun j => by simp [e₀]
  have hband : ∀ c t, (L.union Λ hd).band c t = tangentMap (𝓡 3) (𝓡 3)
      (ψ ∘ toSphereThree) ((R.join K hRK).toFramedLink.band (e₀ c) t) := fun c t => by
    change Fin (L.numComponents + Λ.numComponents) at c
    induction c using Fin.addCases with
    | left j =>
      refine (congrFun (Fin.append_left L.band Λ.band j) t).trans ((hR j t).trans ?_)
      rw [he₀l]
      exact congrArg _ (congrArg₂ (fun p w => (⟨p, w⟩ : TangentBundle (𝓡 3) E3))
        (congrFun (SpatialFramedLink.join_curve_left hRK _) t).symm
        (congrFun (SpatialFramedLink.join_framing_left hRK _) t).symm)
    | right j =>
      refine (congrFun (Fin.append_right L.band Λ.band j) t).trans ((hK j t).trans ?_)
      rw [he₀r]
      exact congrArg _ (congrArg₂ (fun p w => (⟨p, w⟩ : TangentBundle (𝓡 3) E3))
        (congrFun (SpatialFramedLink.join_curve_right hRK _) t).symm
        (congrFun (SpatialFramedLink.join_framing_right hRK _) t).symm)
  have hQ : (Fin.append (P ∘ ι) (P' ∘ κ) :
      Fin (L.numComponents + Λ.numComponents) → ℂ[X]) = Fin.append P P' ∘ e₀ :=
    funext fun c => by
      induction c using Fin.addCases with
      | left j => simp [he₀l]
      | right j => simp [he₀r]
  rw [hQ]
  refine (hΦ.apply_threadEach_of_band_eq g (R.join K hRK).toFramedLink hdRK (L.union Λ hd) e₀
    hband (Fin.append P P')).trans ?_
  refine congrArg (surgeryNorm a (2 * r) F * ·) ?_
  exact (congrArg (spaceBracket a) (threadEach_join_eq_union h3 hdRK _).symm).trans
    (spaceBracket_threadEach a _ _)

/-- The admissible parities on a gluing number the classes twisted on the link read. -/
theorem exists_bijOn_classes (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) {R : SpatialFramedLink}
    (hRF : R.IsApart F) {L : FramedLink (𝓡 3) M.carrier}
    {ι : Fin L.numComponents ≃ Fin R.numComponents}
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t)) :
    ∃ Cls : (Fin F.numComponents → ZMod 2) → OffClass M.orientation L.image,
      (∀ u, IsAdmissibleBeside hRF u (fun _ => 1) →
        HasParitiesBeside F R ψ (Cls u) u fun _ => 1) ∧
      BijOn Cls {u | IsAdmissibleBeside hRF u fun _ => 1}
        {s | HasTurnValue (1 : ZMod 2) s ∧ IsTwistedClass s} := by
  classical
  choose cls hcls huniq using fun u : {u // IsAdmissibleBeside hRF u fun _ => (1 : ZMod 2)} =>
    existsUnique_class_parities hτ g hRF hR (e := fun _ => (1 : ZMod 2)) u.2
  let Cls : (Fin F.numComponents → ZMod 2) → OffClass M.orientation L.image :=
    fun u => if hu : IsAdmissibleBeside hRF u fun _ => 1 then cls ⟨u, hu⟩ else 0
  have hCls : ∀ u, (hu : IsAdmissibleBeside hRF u fun _ => 1) → Cls u = cls ⟨u, hu⟩ :=
    fun u hu => dif_pos hu
  refine ⟨Cls, fun u hu => hCls u hu ▸ (hcls ⟨u, hu⟩).2, fun u hu => ?_,
    fun u hu v hv h => ?_, fun s hs => ?_⟩
  · rw [hCls u hu]
    exact ⟨(hcls ⟨u, hu⟩).1,
      isTwistedClass_of_hasParitiesBeside g hRF hR (hcls ⟨u, hu⟩).1 (hcls ⟨u, hu⟩).2⟩
  · rw [hCls u hu, hCls v hv] at h
    exact parities_eq_of_class g hRF hR (hcls ⟨u, hu⟩).1 (hcls ⟨u, hu⟩).2
      (h ▸ (hcls ⟨v, hv⟩).2)
  · obtain ⟨v, hv, hv'⟩ := exists_parities_of_isTwistedClass hτ g hRF hR hs.1 hs.2
    exact ⟨v, hv', (hCls v hv').trans (huniq ⟨v, hv'⟩ s ⟨hs.1, hv⟩).symm⟩

/-- **The forward formula.** In a connected manifold the value of level `2 r` of a link with odd
colours beside framed loops coloured by the fermion is the sum over the classes twisted on the link
of their spin values, each times the product over the loops of the sign of one plus the value of
the class on the curve of frames of the loop. -/
theorem IsSpinRoot.apply_fermionLoops_eq_sum [ConnectedSpace M.carrier] (ha : IsSpinRoot r a)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hΦ : F.IsPresentationFunctional ψ (2 * r) Φ)
    {L Λ : FramedLink (𝓡 3) M.carrier} (hd : Disjoint L.image Λ.image)
    {P : Fin L.numComponents → ℂ[X]} (hP : ∀ c, HasParity 1 (P c))
    {γ : Fin Λ.numComponents → C(Circle, ↥(framesOver M.orientation L.imageᶜ))}
    (hγ : ∀ c, IsBandFrameCurve Λ c
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(framesOver M.orientation L.imageᶜ), PositiveFrames M.orientation 3)).comp (γ c)))
    {z : OffClass M.orientation L.image → ℂ}
    (hz : ∀ s : OffClass M.orientation L.image, HasTurnValue (1 : ZMod 2) s → IsTwistedClass s →
      IsSpinPairValue r a M.orientation L P (fun _ => 1) s (z s)) :
    Φ (SkeinModule.threadEach M.orientation a (L.union Λ hd)
        (Fin.append P fun _ => fermionColour r :
          Fin (L.numComponents + Λ.numComponents) → ℂ[X])) =
      ∑ᶠ s ∈ {s : OffClass M.orientation L.image | HasTurnValue (1 : ZMod 2) s ∧ IsTwistedClass s},
        (∏ c, paritySign (1 + s (closedCurveClass (γ c)))) * z s := by
  classical
  have hp : 3 ≤ 2 * r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  have hA : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    exact ha.primitive
  obtain ⟨D, g', R, K, hRF, hKF, hRK, ι, κ, hR, hK⟩ := exists_readings g L Λ hd
  obtain ⟨Φ', hΦ'⟩ := Link.IsSurgeryGluing.exists_presentationFunctional hp hA hτ g'
  obtain rfl := hΦ.eq hp hA hτ g hτ g' hΦ'
  have h3 : (R.join K hRK).IsApart F := isApart_join hRK hRF hKF
  have hQ := apply_union_eq_threadValue hd g' hΦ' hRK h3 hR hK (P ∘ ι.symm)
    fun c => if c ∈ Finset.univ then fermionColour r else 1
  rw [show (P ∘ ι.symm) ∘ ι = P from funext fun c => by simp,
    show (fun c => if c ∈ (Finset.univ : Finset (Fin K.numComponents)) then fermionColour r
      else (1 : ℂ[X])) ∘ κ = fun _ => fermionColour r from funext fun c => by simp] at hQ
  rw [hQ, ha.threadValue_fermionLoops hRF hRK hKF h3 (P := P ∘ ι.symm) (e := fun _ => 1)
    (fun c => hP _) Finset.univ, Finset.mul_sum]
  obtain ⟨Cls, hCls, hbij⟩ := exists_bijOn_classes hτ g' hRF hR
  rw [← finsum_mem_eq_of_bijOn Cls hbij (fun u _ => rfl), finsum_mem_eq_finite_toFinset_sum _
    (Set.toFinite _),
    ← Finset.sum_filter_of_ne (p := fun u => IsAdmissibleBeside hRF u fun _ => 1) fun u _ hne => ?_]
  · refine Finset.sum_congr (Finset.ext fun u => by simp) fun u hu => ?_
    have huA : IsAdmissibleBeside hRF u fun _ => 1 := by simpa using hu
    have hval : z (Cls u) = surgeryNorm a (2 * r) F * threadValue a (R.join F hRF).toFramedLink
        (Fin.append (P ∘ ι.symm) fun i => spinKirbyColour a r (u i) :
          Fin (R.numComponents + F.numComponents) → ℂ[X]) :=
      IsSpinPairValue.unique ha (e := fun _ => (1 : ZMod 2)) hP
        (hz _ (hbij.mapsTo huA).1 (hbij.mapsTo huA).2)
        ⟨F, R, hRF, τ, D ∘ ψ, fun i => D ∘ σ i, ι, u, hτ, g', hR, hCls u huA, huA, rfl⟩
    rw [hval, ← mul_assoc (∏ c, paritySign _), mul_comm _ (surgeryNorm a (2 * r) F), mul_assoc]
    refine congrArg (surgeryNorm a (2 * r) F * ·) (congrArg (· * _) ?_)
    rw [← Equiv.prod_comp κ]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [(hCls u huA).loopParity_eq hKF hRK (κ c) (γ c) ((hγ c).isFrameCurve g' hKF hK)]
  · by_contra hna
    rw [ha.threadValue_eq_zero_of_not_isAdmissibleBeside hRF (P := P ∘ ι.symm) (e := fun _ => 1)
      (fun c => hP _) hna,
      mul_zero, mul_zero] at hne
    exact hne rfl

end Canon.SpinModular

end

/-
Brane data at the shifted conormal that move with flat structures.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Deformation
import Canon.Lemmas.BareCurves.Path.FlatChain
import Canon.Lemmas.BareCurves.Path.FlatEmbedding
import Canon.Lemmas.BareCurves.Path.FlatStructure
import Canon.Lemmas.BareCurves.SheetChains

/-!
# Sheets at the shifted conormal in the resolved conifold

In the resolved conifold the shifted conormal of a knot bounds a chain of two sheets, which lies
where the almost complex structure is flat. The sheets do not depend on the slope of the structure,
so they give brane data that move with flat structures. The linking numbers are the numbers of hits
with the sheets in the cotangent bundle of three-space.

## Main results

* `BareCurves.IsFlatConormal.linkingNumber_eq`: the linking numbers.
* `BareCurves.IsFlatConormal.exists_sheetBrane`: the brane data.
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount SkeinsOnBranes.Flat Topology
open Homfly (Annulus.region vertical)
open scoped ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {X' : Type} [TopologicalSpace X'] [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X']
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ∀ x : X', TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x}
  {i : M → X'} {v : ∀ m : M, TangentSpace IM m} {o : Manifold.Orientation IM M}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {w : Manifold.Orientation (𝓡∂ 4) W} {f : W → X'} {e : M ⊕ M → W}

/-- Holomorphic injective maps carry four-chains to four-chains if their images are closed and the
image of the threefold is Lagrangian. -/
theorem IsFourChain.map (h : IsFourChain J' i o v w f e) {Φ : X' → X}
    (hJ : IsAlmostComplexStructure J) (hL : ∃ σ : SymplecticForm 𝓘(ℝ, E) X,
      σ.IsTamed J ∧ σ.IsLagrangianEmbedding IM (Φ ∘ i))
    (hΦ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ Φ) (hΦi : Function.Injective Φ)
    (hΦJ : ∀ x (a : E'), (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ x (J' x a) : E) =
      J (Φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ x a)) (hi : MDifferentiable IM 𝓘(ℝ, E') i)
    (hp : IsProperMap (Φ ∘ f)) : IsFourChain J (Φ ∘ i) o v w (Φ ∘ f) e where
  isAlmostComplexStructure := hJ
  exists_isLagrangianEmbedding := hL
  contMDiff_field := h.contMDiff_field
  field_ne_zero := h.field_ne_zero
  contMDiff := hΦ.comp h.contMDiff
  isProperMap := hp
  isBoundary := h.isBoundary
  apply_edge m := congrArg Φ (h.apply_edge m)
  mem_range p := by
    rintro ⟨m, hm⟩
    exact h.mem_range p ⟨m, hΦi hm⟩
  exists_ray m := by
    obtain ⟨ν, h1, h2⟩ := h.exists_ray m
    let D (m : M) : E' →L[ℝ] E := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (i m)
    have h3 (m : M) : turnedField J (Φ ∘ i) v m = D m (turnedField J' i v m) := by
      refine Eq.trans ?_ (hΦJ (i m) (mfderiv IM 𝓘(ℝ, E') i m (v m))).symm
      exact congrArg (J (Φ (i m))) (DFunLike.congr_fun (mfderiv_comp m
        (hΦ.mdifferentiable (by simp) _) (hi m)) (v m))
    refine ⟨ν, h1, ?_⟩
    have h4 := DFunLike.congr_fun (mfderiv_comp (e m) (hΦ.mdifferentiable (by simp) _)
      (h.contMDiff.mdifferentiable (by simp) _)) ν
    refine h4.trans ((congrArg (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (f (e m))) h2).trans ?_)
    rw [h.apply_edge m]
    obtain m | m := m
    · exact (map_neg (D m) _).trans (congrArg Neg.neg (h3 m).symm)
    · exact (h3 m).symm

end SkeinCount

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h : ℝ} {e : X → Coord}
  {i : thickening Annulus.region → X}

section FlatPart

variable {J : EndoField E X} {κ : ℝ} {φ : Phase → X} (hh : 0 < h)
  (hφs : ContMDiffOn 𝓘(ℝ, Phase) 𝓘(ℝ, E) ∞ φ {q | q.2 ≠ 0})

include hh hφs

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The flat part is mapped smoothly to `X`. -/
private theorem contMDiff_flatPart :
    ContMDiff 𝓘(ℝ, Phase) 𝓘(ℝ, E) ∞ fun q : flatPart R h => φ q := fun q =>
  (hφs.contMDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
    (norm_pos_iff.1 (hh.trans q.2.2)))).comp q contMDiff_subtype_val.contMDiffAt

variable (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
  (hφ : ∀ q, q.2 ≠ 0 → e (φ q) = flatPoint q)

include he hφ

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of the map from the flat part. -/
private theorem mfderiv_mfderiv_flatPart (q : flatPart R h) (v : Phase) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (φ q)
      (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) (fun q : flatPart R h => φ q) q v) : Coord) =
        fderiv ℝ flatPoint q v := by
  have h0 (q : flatPart R h) : (q : Phase).2 ≠ 0 := norm_pos_iff.1 (hh.trans q.2.2)
  have h1 := mfderiv_comp q (g := e) (f := fun q : flatPart R h => φ q)
    (he.contMDiff.mdifferentiable (by simp) _)
    ((contMDiff_flatPart hh hφs).mdifferentiable (by simp) q)
  have h2 := mfderiv_comp q (g := flatPoint) (f := (Subtype.val : flatPart R h → Phase))
    (I' := 𝓘(ℝ, Phase)) ((contDiffOn_flatPoint.contDiffAt ((isOpen_ne_fun continuous_snd
      continuous_const).mem_nhds (h0 q))).contMDiffAt.mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) q)
  rw [show e ∘ (fun q : flatPart R h => φ q) = flatPoint ∘ Subtype.val from
    funext fun q => hφ q (h0 q), h2, mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h1
  exact (DFunLike.congr_fun h1 v).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The map from the flat part is an immersion. -/
private theorem injective_mfderiv_flatPart (q : flatPart R h) : Function.Injective
    (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) (fun q : flatPart R h => φ q) q) := fun v w hvw =>
  injective_fderiv_flatPoint (norm_pos_iff.1 (hh.trans q.2.2))
    ((mfderiv_mfderiv_flatPart hh hφs he hφ q v).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (φ q)) hvw).trans
        (mfderiv_mfderiv_flatPart hh hφs he hφ q w)))

omit [FiniteDimensional ℝ E] in
/-- The map from the flat part is holomorphic. -/
private theorem mfderiv_flatPart_slopeField (hJ : IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖})
    (q : flatPart R h) (v : Phase) :
    (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) (fun q : flatPart R h => φ q) q (slopeField κ q v) : E) =
      J (φ q) (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) (fun q : flatPart R h => φ q) q v) :=
  he.isImmersion.injective_mfderiv (by simp) (φ q)
    ((mfderiv_mfderiv_flatPart hh hφs he hφ q _).trans
      (hJ q ⟨q.2.1.le, q.2.2.le⟩ _ (hφ q (norm_pos_iff.1 (hh.trans q.2.2))) v _
        (mfderiv_mfderiv_flatPart hh hφs he hφ q v)).symm)

end FlatPart

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The threefold lies in the flat part. -/
private theorem IsFlatConormal.exists_map (hK : IsFlatConormal E K b g N N' R h e i) :
    ∃ i' : thickening Annulus.region → flatPart R h,
      ∀ m, (i' m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m) := by
  refine ⟨fun m => ⟨conormalPoint K b g N N' 0 0 0 (torusCoord 0 m), ?_, ?_⟩, fun _ => rfl⟩
  · simpa [conormalPoint] using hK.norm_lt _
  · have h1 := K.deriv_ne_zero 0 (torusCoord 0 m).1
    refine (by linarith [hK.height_pos] : h < 4 * h).trans_le
      (hK.le_norm _ ⟨(torusCoord 0 m).1, by simp [conormalPoint], ?_⟩)
    simp [conormalPoint, inner_add_left, real_inner_smul_left, h1]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The sheets move smoothly, and their covectors do not move. -/
private theorem IsFlatConormal.contMDiff_conormalSheet (hK : IsFlatConormal E K b g N N' R h e i) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Phase) ∞
        (fun q : ℝ × wall (thickening Annulus.region) => conormalSheet K b g N N' q.1 0 q.2) ∧
      (∀ r (p : wall (thickening Annulus.region)),
        h < ‖(conormalSheet K b g N N' r 0 p).2‖) ∧
      ∀ M, ∃ P : Set (wall (thickening Annulus.region)), IsCompact P ∧
        ∀ r p, ‖(conormalSheet K b g N N' r 0 p).2‖ ≤ M → p ∈ P := by
  have h0 := hK.height_pos
  obtain ⟨i', hi'⟩ := hK.exists_map
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).exists_isMaxOn (range_nonempty (K 0)) continuous_norm.continuousOn
  have hM (t : ℝ) : ‖K 0 t‖ ≤ ‖K 0 t₀‖ := ht₀ (mem_range_self t)
  have hMR := hK.norm_lt t₀
  generalize ‖K 0 t₀‖ = M₀ at hM hMR
  obtain ⟨δ, hδ0, -, hδ⟩ := exists_tube_radius hK.toIsSpaceFrame
  obtain ⟨r₁, hr₁, hr⟩ := exists_between (lt_min hδ0 (sub_pos.2 hMR))
  obtain ⟨hr2, hr3⟩ := lt_min_iff.1 hr
  have hr4 : |r₁| = r₁ := abs_of_pos hr₁
  obtain ⟨f, hf, hfp, hfc, hfb, -⟩ := exists_sheet (r := 0) hK.toIsConormalFrame h0 hM
    (by simpa using hMR) (by simpa using hδ0) hδ hK.le_norm hi'
  obtain ⟨f', hf', -, hfc', -⟩ := exists_sheet (r := r₁) hK.toIsConormalFrame h0 hM
    (by rw [hr4]; linarith) (by rwa [hr4]) hδ hK.le_norm hi'
  have h1 (r : ℝ) (p : wall (thickening Annulus.region)) : conormalSheet K b g N N' r 0 p =
      (f p : Phase) + (r / r₁) • ((f' p : Phase) - (f p : Phase)) := by
    have h2 : r * p.1.1 0 / √(1 + p.1.1 0 ^ 2) =
        r / r₁ * (r₁ * p.1.1 0 / √(1 + p.1.1 0 ^ 2)) := by field_simp
    rw [hfc, hfc']
    simp [conormalSheet, conormalPoint, h2, mul_smul]
  have h2 (r : ℝ) (p : wall (thickening Annulus.region)) :
      (conormalSheet K b g N N' r 0 p).2 = (f p : Phase).2 := by
    rw [hfc]
    simp [conormalSheet, conormalPoint]
  refine ⟨?_, fun r p => ?_, fun M => ?_⟩
  · simp only [h1]
    have h3 : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Phase) ∞ fun p => (f p : Phase) :=
      contMDiff_subtype_val.comp hf
    have h4 : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Phase) ∞ fun p => (f' p : Phase) :=
      contMDiff_subtype_val.comp hf'
    exact (h3.comp contMDiff_snd).add ((contMDiff_fst.div_const r₁).smul
      ((h4.comp contMDiff_snd).sub (h3.comp contMDiff_snd)))
  · rw [h2]
    linarith [(hfb p).2]
  · refine ⟨_, hfp.isCompact_preimage (isCompact_closedBall 0 (max M₀ M)), fun r p hp => ?_⟩
    rw [h2] at hp
    refine mem_closedBall_zero_iff.2 (max_le_max ?_ hp)
    simpa using (hfb p).1

/-- The shifted conormal is totally real for flat structures. -/
private theorem IsFlatConormal.eq_zero (hK : IsFlatConormal E K b g N N' R h e i)
    {J : EndoField E X} {κ : ℝ} (hκ : 0 < κ) (hJ : IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖})
    (m : thickening Annulus.region) (v w : TangentSpace (𝓡 3) m)
    (hvw : J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m v) = mfderiv (𝓡 3) 𝓘(ℝ, E) i m w) : v = 0 := by
  have hh := hK.height_pos
  have he := hK.isSmoothEmbedding
  obtain ⟨φ, hφ, hφs, -⟩ := exists_flatMap he hK.range_eq
  obtain ⟨i', hi'⟩ := hK.exists_map
  obtain ⟨σ, -, -, hσJ, hσ, -⟩ := exists_flatForm hK.toIsConormalFrame hκ hh hi'
  obtain rfl : (fun q : flatPart R h => φ q) ∘ i' = i := funext fun m =>
    he.isEmbedding.injective ((hφ _ (norm_pos_iff.1 (hh.trans (i' m).2.2))).trans
      (hi' m ▸ (hK.apply_eq m).symm))
  rw [mfderiv_comp m ((contMDiff_flatPart hh hφs).mdifferentiable (by simp) _)
    (hσ.1.contMDiff.mdifferentiable (by simp) _)] at hvw
  exact eq_zero_of_isLagrangianEmbedding hσJ hσ m v w
    (injective_mfderiv_flatPart hh hφs he hφ (i' m)
      ((mfderiv_flatPart_slopeField hh hφs he hφ hJ (i' m) _).trans hvw))

/-- **Linking numbers** with the shifted conormal are numbers of hits in the cotangent bundle. -/
theorem IsFlatConormal.linkingNumber_eq (hK : IsFlatConormal E K b g N N' R h e i)
    {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {κ : ℝ} (hκ : 0 < κ)
    (hJκ : IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖})
    {o : Manifold.Orientation (𝓡 3) (thickening Annulus.region)}
    {w : ∀ m : thickening Annulus.region, TangentSpace (𝓡 3) m} (C : FourChain J i o w)
    {F : C.carrier → flatPart R h} (hF : ∀ p, e (C.toFun p) = flatPoint (F p))
    {u : BareMap (range i)} {v : u.carrier → Phase}
    (hv : ∀ p, (v p).2 ≠ 0 ∧ e (u.toFun p) = flatPoint (v p)) (hu : IsEdgeHolomorphic J u.toFun)
    (hut : C.IsTransverse u.toFun) : C.linkingNumber hJ u.toFun =
      hitNumber C.orientation univ (phaseRoom ∘ v) fun p => phaseRoom (F p) := by
  have hh := hK.height_pos
  have he := hK.isSmoothEmbedding
  have hq (q : flatPart R h) : (q : Phase).2 ≠ 0 := norm_pos_iff.1 (hh.trans q.2.2)
  have : T2Space X := he.isEmbedding.t2Space
  obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
  have hE : Module.finrank ℝ E = 6 := finrank_eq_six he hK.range_eq
  obtain ⟨U, ψ, hU, hψs, hψ, hUe⟩ := exists_flatCoordinates he hK.range_eq
  have hψe {x : X} {q : Phase} (hq : q.2 ≠ 0) (hx : e x = flatPoint q) : x ∈ U ∧ ψ x = q :=
    ⟨hUe x q hq hx, injOn_flatPoint (hψ x (hUe x q hq hx)).1 hq
      ((hψ x (hUe x q hq hx)).2.symm.trans hx)⟩
  have hu' (p) := hψe (hv p).1 (hv p).2
  have hC (p) := hψe (hq (F p)) (hF p)
  have hψT : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ (phaseRoom ∘ ψ) U :=
    hT ▸ T.contDiff.contMDiff.comp_contMDiffOn hψs
  have h1 := hasHits_linkingNumber_of_totallyReal hJ hE hK.isClosedEmbedding.isEmbedding
    ?_ C hU (fun p => (hC p).1) (Ψ := phaseRoom ∘ ψ) ?_ hψT (fun p => ?_) (fun p => (hu' p).1) hut
    hu.2
  · refine (h1.hitNumber_eq isOpen_univ (hψT.continuousOn.comp_continuous hu.1.continuous
      fun p => (hu' p).1).continuousOn (hψT.continuousOn.comp_continuous
        C.isFourChain.contMDiff.continuous fun p => (hC p).1)).symm.trans ?_
    exact congrArg₂ (hitNumber _ univ) (funext fun p => congrArg phaseRoom (hu' p).2)
      (funext fun p => congrArg phaseRoom (hC p).2)
  · exact hK.eq_zero hκ hJκ
  · exact hT ▸ T.injective.comp_injOn fun x hx y hy hxy => he.isEmbedding.injective
      ((hψ x hx).2.trans ((congrArg flatPoint hxy).trans (hψ y hy).2.symm))
  · obtain ⟨h1, h2⟩ := hC p
    have h3 := injective_mfderiv_flatCoordinates he hU hψs hψ h1
    have h4 := fderiv_flatPoint_mfderiv hU hψs hψ h1
    refine preservesAt_phaseRoom hJ
      ((hψs.contMDiffAt (hU.mem_nhds h1)).mdifferentiableAt (by simp))
      ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (show E →L[ℝ] Phase from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ (C.toFun p)).toLinearMap) (hE.trans (by simp))).1 h3⟩
      fun v hv => ?_
    refine (phaseForm_slopeStructure_pos (mul_pos hκ (norm_pos_iff.2 (hq (F p))))
      fun h5 => hv (h3 (h5.trans (map_zero _).symm))).trans_eq
        (congrArg (fun a : Phase => phaseForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ (C.toFun p) v, a])
          (injective_fderiv_flatPoint (hq (F p)) ?_))
    rw [h2] at h4
    exact (hJκ (F p) ⟨(F p).2.1.le, (F p).2.2.le⟩ _ (hF p) _ v (h4 v).symm).symm.trans (h4 _).symm

/-- **Brane data at the shifted conormal** that move with flat structures. -/
theorem IsFlatConormal.exists_sheetBrane (hK : IsFlatConormal E K b g N N' R h e i)
    {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} (𝔰 : SpinStructureB _ p₀) :
    ∃ r₀ > (0 : ℝ), ∃ B : ∀ (r : ℝ) (J : EndoField E X),
        (r ∈ Ioo 0 r₀ ∧ IsAlmostComplexStructure J ∧
          (∃ σ : SymplecticForm 𝓘(ℝ, E) X, σ.IsTamed J ∧ σ.IsLagrangianEmbedding (𝓡 3) i) ∧
          ∃ κ > 0, IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖}) → Brane J i 𝔰,
      (∀ r J hJ, (∀ m, (B r J hJ).field m = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
        (∀ w, (e ((B r J hJ).chain.toFun w)).2 ≠ 0) ∧
        ∀ (hJ' : IsAlmostComplexStructure J) (u : BareMap (range i)) (v : u.carrier → Phase),
          (∀ p, (v p).2 ≠ 0 ∧ e (u.toFun p) = flatPoint (v p)) → IsEdgeHolomorphic J u.toFun →
          (B r J hJ).chain.IsTransverse u.toFun →
            (B r J hJ).chain.linkingNumber hJ' u.toFun =
              sheetHits (U := thickening Annulus.region) (conormalSheet K b g N N' r 0)
                (conormalSheet K b g N N' (-r) 0) v) ∧
      ∀ (r : ℝ → ℝ) (J : ℝ → EndoField E X) (hJ : ∀ _, _), ContDiff ℝ ∞ r →
        (∀ t, IsSmoothFamily J t) → IsDeformation fun t => B (r t) (J t) (hJ t) := by
  have hh := hK.height_pos
  have he := hK.isSmoothEmbedding
  have : T2Space X := he.isEmbedding.t2Space
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨φ, hφ, hφs, hφi, -⟩ := exists_flatMap he hK.range_eq
  obtain ⟨i', hi'⟩ := hK.exists_map
  obtain ⟨hs, hs0, hsP⟩ := hK.contMDiff_conormalSheet
  have hs' (r) (p : wall (thickening Annulus.region)) : (conormalSheet K b g N N' r 0 p).2 ≠ 0 :=
    norm_pos_iff.1 (hh.trans (hs0 r p))
  have hq (q : flatPart R h) : (q : Phase).2 ≠ 0 := norm_pos_iff.1 (hh.trans q.2.2)
  obtain ⟨R₁, -, r₀, hr₀, hC⟩ := exists_isFourChain_conormalSheet hK.toIsConormalFrame hh
    hK.norm_lt hK.le_norm hi' (v := upward _) fun m => show field = vertical by
      ext j
      fin_cases j <;> simp [field, vertical]
  -- the sheets in `X`
  let s (r : ℝ) (p : wall (thickening Annulus.region)) : X := φ (conormalSheet K b g N N' r 0 p)
  have hsn (r) (p : wall (thickening Annulus.region)) : (e (s r p)).2 ≠ 0 := fun h0 =>
    (image_flatPoint.le (mem_image_of_mem _ (hs' r p))).2.1 (hφ _ (hs' r p) ▸ h0)
  have hsm {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞
      fun q : ℝ × wall (thickening Annulus.region) => s (c q.1) q.2 :=
    fun q => (hφs.contMDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
      (hs' _ _))).comp q (hs.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) q)
  have hsp {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
      IsProperMap fun q : ℝ × wall (thickening Annulus.region) => (q.1, s (c q.1) q.2) := by
    have h1 := continuous_fst.prodMk (hsm hc).continuous
    refine isProperMap_iff_isCompact_preimage.2 ⟨h1, fun Z hZ => ?_⟩
    obtain ⟨M, hM⟩ := (hZ.image (contDiff_level.continuous.comp
      (he.isEmbedding.continuous.comp continuous_snd))).bddAbove
    obtain ⟨P, hP, hPM⟩ := hsP M
    refine ((hZ.image continuous_fst).prod hP).of_isClosed_subset (hZ.isClosed.preimage h1) ?_
    rintro ⟨t, p⟩ hp
    refine ⟨⟨_, hp, rfl⟩, hPM (c t) p (le_trans ?_ (hM ⟨_, hp, rfl⟩))⟩
    rw [Function.comp_apply, Function.comp_apply, hφ _ (hs' (c t) p), level_flatPoint (hs' (c t) p)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hF {r} (hr : r ∈ Ioo 0 r₀) : ∃ F : wall _ ⊕ wall _ → flatPart R h, (∀ w, (F w : Phase) =
      Sum.elim (conormalSheet K b g N N' r 0) (conormalSheet K b g N N' (-r) 0) w) ∧
      (fun q : flatPart R h => φ q) ∘ F = Sum.elim (s r) (s (-r)) ∧ ∀ κ > 0,
        IsFourChain (slopeField κ) i' (thickeningOrientation Annulus.region) (upward _)
          ((halfOrientation.restrictOpens (wall _)).sum (halfOrientation.restrictOpens (wall _))) F
          (Sum.map (wallEdge _) (wallEdge _)) := by
    obtain ⟨f, f', h1, -, -, hf⟩ := hC r hr
    refine ⟨Sum.elim f f', hf, funext fun w => (congrArg φ (hf w)).trans ?_, h1⟩
    cases w <;> rfl
  have hB {r : ℝ} {J : EndoField E X} (hJ : r ∈ Ioo 0 r₀ ∧ IsAlmostComplexStructure J ∧
      (∃ σ : SymplecticForm 𝓘(ℝ, E) X, σ.IsTamed J ∧ σ.IsLagrangianEmbedding (𝓡 3) i) ∧
      ∃ κ > 0, IsFlatOn e J κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖}) :
      IsFourChain J i (thickeningOrientation Annulus.region) (upward _)
        ((halfOrientation.restrictOpens (wall _)).sum (halfOrientation.restrictOpens (wall _)))
        (Sum.elim (s r) (s (-r))) (Sum.map (wallEdge _) (wallEdge _)) := by
    obtain ⟨hr, hJ, hL, κ, hκ, hJκ⟩ := hJ
    obtain ⟨F, -, hF, hF'⟩ := hF hr
    obtain ⟨σ, -, -, -, hσ, -⟩ := exists_flatForm hK.toIsConormalFrame hκ hh hi'
    have hi : (fun q : flatPart R h => φ q) ∘ i' = i := funext fun m =>
      he.isEmbedding.injective ((hφ _ (hq (i' m))).trans (hi' m ▸ (hK.apply_eq m).symm))
    have h1 := (hF' κ hκ).map hJ (hi ▸ hL) (contMDiff_flatPart hh hφs)
      (fun q q' hqq => Subtype.ext (hφi (hq q) (hq q') hqq))
      (mfderiv_flatPart_slopeField hh hφs he hφ hJκ) (hσ.1.contMDiff.mdifferentiable (by simp))
      (hF ▸ TopologicalFour.HalfSpaceModels.isProperMap_sumElim
        (isProperMap_at (f := fun _ => s r) (hsp contDiff_const) 0)
        (isProperMap_at (f := fun _ => s (-r)) (hsp contDiff_const) 0))
    rwa [hF, hi] at h1
  refine ⟨r₀, hr₀, fun r J hJ => .ofChain 𝔰 (.ofSheets (hB hJ)), fun r J hJ => ⟨fun _ => rfl,
    Sum.forall.2 ⟨hsn r, hsn (-r)⟩, fun hJ' u v hv hu hut => ?_⟩, fun r J hJ hr hJs =>
      ⟨fun q => (hJs q.1).elim fun _ h => h.2.2.contMDiffAt (prod_mem_nhds h.1 Filter.univ_mem),
      (contMDiff_upward _).comp contMDiff_snd,
      fun _ => .refl _ _ _, fun _ => Orientation.preserves_diffeomorph_refl _,
      contMDiff_pair (f := fun t => s (r t)) (g := fun t => s (-r t)) (hsm hr) (hsm hr.neg),
      isProperMap_pair (f := fun t => s (r t)) (g := fun t => s (-r t)) (hsp hr) (hsp hr.neg)⟩⟩
  obtain ⟨hr, -, -, κ, hκ, hJκ⟩ := id hJ
  obtain ⟨F, hF, hF', -⟩ := hF hr
  refine (hK.linkingNumber_eq hJ' hκ hJκ (.ofSheets (hB hJ)) (F := F) (fun w => ?_) hv hu hut).trans
    (congrArg (hitNumber _ univ _) (funext fun w => congrArg phaseRoom (hF w)))
  exact (congrArg e (congrFun hF' w)).symm.trans (hφ _ (hq (F w)))

end BareCurves

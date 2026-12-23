/-
The trivial component relation of the two skein algebras of a marked surface.
-/
import Canon.Bridge.Proofs.Skein.Marked.Assembly
import Canon.Bridge.Proofs.Skein.Marked.EdgePush
import Canon.Bridge.Proofs.Skein.Marked.EndPush
import Canon.Bridge.Proofs.Skein.Marked.LoopAxis
import Canon.Bridge.Proofs.Skein.Marked.PinnedClass
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Relations

/-!
# Trivial components under a correspondence of classes

A correspondence of classes which takes a link to the class of the lowered axis of good bands of
it respects trivial components both ways.  A trivial knot of marked links is moved into a column
and becomes a trivial loop beside the lowered axis.  A trivial loop of tangles is shrunk to a
height without ends, stays while the ends move over the dual points, and then moves to a place
in its column left free by the bands.

## Main results

* `Skein.MarkedBridge.tangleSkein_eq_of_isTrivialUnion`.
* `Skein.MarkedBridge.linkSkein_eq_of_isStatedTrivialLoop`.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The standard ball goes onto itself by the cube of a crossing blown up by three. -/
theorem exists_mem_smul_cubeMap {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    ∃ p ∈ standardBall, (3 : ℝ) • cubeMap (1 / 3) p = q := by
  obtain ⟨p, hp, e⟩ : (1 / 3 : ℝ) • q ∈ cubeMap (1 / 3) '' standardBall := by
    rw [cubeMap_image_standardBall (by norm_num)]
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    norm_num
    linarith [hq i]
  exact ⟨p, hp, by rw [e, smul_smul]; norm_num⟩

/-- An oriented ball read through the blown up cube of a crossing is an oriented ball. -/
theorem isOrientedBall_comp_cubeMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    IsOrientedBall o fun p => φ ((3 : ℝ) • cubeMap (1 / 3) p) := by
  have hk : (1 : ℝ) / 8 ≤ 1 / 3 := by norm_num
  have hs : ContDiff ℝ ∞ fun p => (3 : ℝ) • cubeMap (1 / 3) p :=
    (contDiff_cubeMap (1 / 3)).const_smul 3
  have hso : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      fun p => (3 : ℝ) • cubeMap (1 / 3) p := fun p => by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have hd : differential (𝓡 3) (𝓡 3) (fun p => (3 : ℝ) • cubeMap (1 / 3) p) p =
        (3 : ℝ) • fderiv ℝ (cubeMap (1 / 3)) p :=
      (((contDiff_cubeMap _).differentiable (by simp) p).hasFDerivAt.const_smul
        (3 : ℝ)).hasMFDerivAt.mfderiv
    rw [hd, show ((3 : ℝ) • fderiv ℝ (cubeMap (1 / 3)) p).toLinearMap =
      (3 : ℝ) • (fderiv ℝ (cubeMap (1 / 3)) p).toLinearMap from rfl, LinearMap.det_smul]
    exact mul_pos (pow_pos (by norm_num) _) (det_fderiv_cubeMap_pos hk p)
  have hmem : ∀ p ∈ standardBall, (3 : ℝ) • cubeMap (1 / 3) p ∈ standardBall := fun p hp i => by
    have h := (cubeMap_image_standardBall hk).le (mem_image_of_mem _ hp) i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    norm_num at h ⊢
    linarith
  refine ⟨hφ.1.comp hs.contMDiff, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    fun x hx y hy h => (bijective_cubeMap hk).1
      (smul_right_injective _ (by norm_num : (3 : ℝ) ≠ 0) (hφ.2.2 (hmem x hx) (hmem y hy) h))⟩
  rw [Manifold.Orientation.toOther_euclidean]
  exact (OtherBridge.isOrientationPreserving_of_isOrientedBall hφ).comp hso
    (hφ.1.mdifferentiable (by simp))
    (hs.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- The interior lies in the surface without its marked points. -/
theorem IsDual.interior_subset_punctured (hB : IsDual S B) :
    (𝓡∂ 2).interior S.carrier ⊆ (S.punctured : Set S.carrier) :=
  fun _ hx => hB.notMem_marked_of_isInteriorPoint hx

variable (hB : IsDual S B) (o : Manifold.Orientation (𝓡∂ 2) S.carrier)
  (ho : S.orientation = o.toOther) (R : Type*) [CommRing R] (A : Rˣ)
  (e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ)
  (he : ∀ (T : MarkedCurves S.carrier B) (c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ)
    (a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ) (L : MarkedLink (𝓡∂ 2) B),
    IsGoodParam B c a → IsAxis B c a T.loop T.arc → L.1 = bandSystemSet c a →
      e (MarkedLinkClass.mk L) = .op (lowerClass hB (Quot.mk _ T)))

include he in
/-- The correspondence takes a link to the class of a tangle isotopic to a lowered axis of it. -/
theorem apply_mk_eq_of_isAxis {T : MarkedCurves S.carrier B}
    {c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ} {a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ}
    {L : MarkedLink (𝓡∂ 2) B} (hg : IsGoodParam B c a) (hax : IsAxis B c a T.loop T.arc)
    (hL : L.1 = bandSystemSet c a) {α : Canon.Skein.StatedTangle S.punctured} (hα : S.IsLink α)
    (hiso : (T.toTangle hB).IsIsotopic α) :
    e (MarkedLinkClass.mk L) =
      .op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, hα, rfl⟩⟩ := by
  rw [he T c a L hg hax hL]
  exact congrArg _ (Subtype.ext ((coe_lowerClass_mk hB T).trans (Quotient.sound hiso)))

include ho he in
/-- **A trivial component of links is a trivial loop of tangles.** -/
theorem tangleSkein_eq_of_isTrivialUnion (L L' : MarkedLink (𝓡∂ 2) B)
    (h : MarkedLink.IsTrivialUnion o L L') :
    tangleSkein R A e (MarkedLinkClass.mk L') =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • tangleSkein R A e (MarkedLinkClass.mk L) := by
  obtain ⟨φ, hφ, hdis, hL'⟩ := h
  obtain ⟨ψ, c, r, Ψ, hψ, hr, h0, h1, hchart, hΨs, hΨb, hΨ0, ⟨C, -, hCi, hfix⟩, hΨ⟩ :=
    exists_isotopy_ball_column o S.punctured hB.interior_subset_punctured
      (isOrientedBall_comp_cubeMap hφ)
  have hψ' : IsPositivePlaneChart S.puncturedOrientation ψ := by
    rw [show S.puncturedOrientation = o.toOther.restrict S.punctured by
      rw [MarkedSurface.puncturedOrientation, ho]]
    exact hψ
  have hΨ' : EqOn (Ψ 1 ∘ φ) (trivialBall ψ c r) standardBall := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := exists_mem_smul_cubeMap hq
    rw [comp_apply, hΨ p hp, trivialBall, smul_smul]
    norm_num
  obtain ⟨L₁, hL₁, hcl⟩ := exists_markedLink_image hΨs hΨb hΨ0 hCi hfix L
  obtain ⟨L₁', hL₁', hcl'⟩ := exists_markedLink_image hΨs hΨb hΨ0 hCi hfix L'
  set χ := trivialBall ψ c r
  have hball := isOrientedBall_trivialBall o hchart
  have hdis₁ : Disjoint (χ '' standardBall) L₁.1 := by
    rw [← hΨ'.image_eq, image_comp, hL₁]
    exact (disjoint_image_iff (hΨb 1).1.1).2 hdis
  have hL₁'' : L₁'.1 = L₁.1 ∪ χ '' standardAnnulus := by
    rw [hL₁', hL', image_union, hL₁,
      ← (hΨ'.mono standardAnnulus_subset_standardBall).image_eq, image_comp]
  obtain ⟨n, m, cL, aL, hP, hPset⟩ := L₁.2
  -- good bands, with and without the annulus, by one push
  set g : Fin 1 → ℝ × ℝ → S.carrier × ℝ := fun _ q => χ (tiltedBand 0 q)
  have hgset : bandSet g = χ '' standardAnnulus := by
    rw [Skein.bandSet_comp χ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hannK : χ '' standardAnnulus ⊆ χ '' standardBall :=
    image_mono standardAnnulus_subset_standardBall
  obtain ⟨hP', hPset'⟩ := isMarkedLinkParam_append hP
    (SkeinModule.isBandFamily_comp_tiltedBand hball 0) (hgset ▸ hPset ▸ (hdis₁.mono_left
        hannK).symm)
  let N : Bool → ℕ := fun b => cond b (n + 1) n
  let cc : ∀ b, Fin (N b) → ℝ × ℝ → S.carrier × ℝ := fun b => match b with
    | false => cL
    | true => Fin.append cL g
  have hK : IsCompact (χ '' standardBall) := isCompact_standardBall.image hball.1.continuous
  have hKi : ∀ x ∈ χ '' standardBall, (𝓡∂ 2).IsInteriorPoint x.1 := by
    rintro _ ⟨q, -, rfl⟩
    exact (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1
      (hψ'.isPlaneChartMap.isInteriorPoint _)
  have hsets : ∀ b, bandSystemSet (cc b) aL \ χ '' standardBall =
      bandSystemSet cL aL \ χ '' standardBall := by
    rintro (_ | _)
    · rfl
    · show bandSystemSet (Fin.append cL g) aL \ _ = _
      rw [hPset', union_sdiff_distrib, hgset, sdiff_eq_empty.2 hannK, union_empty]
  obtain ⟨a', hgood, hclass, hout, hin, -⟩ := exists_endPush (ι := Bool) (N := N) (M := fun _ => m)
    (c := cc) (a := fun _ => aL) (by rintro (_ | _); exacts [hP, hP']) hK hKi
    fun i i' => (hsets i).trans (hsets i').symm
  have hmiss : Disjoint (χ '' standardBall) (bandSystemSet (cc false) (a' false)) := by
    rw [disjoint_iff_inter_eq_empty, inter_comm, hin false]
    show bandSystemSet cL aL ∩ _ = ∅
    rw [← hPset, inter_comm, ← disjoint_iff_inter_eq_empty]
    exact hdis₁
  have htrue : bandSystemSet (cc true) (a' true) =
      bandSystemSet (cc false) (a' false) ∪ χ '' standardAnnulus := by
    rw [← sdiff_union_inter (bandSystemSet (cc true) (a' true)) (χ '' standardBall), hin true,
      hout true false, sdiff_eq_left.2 hmiss.symm]
    show _ ∪ bandSystemSet (Fin.append cL g) aL ∩ _ = _
    rw [hPset', union_inter_distrib_right, ← hPset, hgset,
      disjoint_iff_inter_eq_empty.1 hdis₁.symm, empty_union, inter_eq_left.2 hannK]
  let L₂ : MarkedLink (𝓡∂ 2) B := ⟨_, _, _, _, _, (hgood false).1, rfl⟩
  obtain ⟨loop, arc, hax⟩ := exists_isAxis o.toOther (hgood false)
  let T : MarkedCurves S.carrier B := ⟨_, _, loop, arc, hax.1⟩
  obtain ⟨hcol, α, T', c', a'', hagree, hg', hax', hset', hα, hiso⟩ :=
    exists_loopAxis hB o ho hψ' hr h0 h1 T (hgood false) hax hmiss
  let L₂' : MarkedLink (𝓡∂ 2) B := ⟨_, _, _, _, _, (hgood true).1, rfl⟩
  have e₁ : MarkedLinkClass.mk L = MarkedLinkClass.mk L₂ :=
    hcl.symm.trans (hclass false L₁ L₂ hPset rfl)
  have e₂ : MarkedLinkClass.mk L' = MarkedLinkClass.mk L₂' :=
    hcl'.symm.trans (hclass true L₁' L₂' (by
      rw [hL₁'', hPset, ← hgset]
      exact hPset'.symm) rfl)
  have hαβ : S.IsLink (T.toTangle hB) := T.isLink_toTangle hB
  have k₁ := apply_mk_eq_of_isAxis hB e he (L := L₂) (hgood false) hax rfl hαβ (.refl _)
  have k₂ := apply_mk_eq_of_isAxis hB e he (L := L₂') hg' hax' (htrue.trans hset'.symm) hα hiso
  rw [e₁, e₂]
  show RingQuot.mkAlgHom R _ (MonoidAlgebra.single (e _) 1) =
    _ • RingQuot.mkAlgHom R _ (MonoidAlgebra.single (e _) 1)
  rw [k₁, k₂]
  exact MarkedSurface.MarkedSkeinAlgebra.mk_trivialLoop (R := R) (A := A)
    ⟨ψ, c, r / 5, hψ', hcol, hagree⟩ hα hαβ

/-- Raising and lowering keeps the framed points and signed ends of a tangle with signs `+`. -/
theorem support_toTangle_curvesOf (hB : IsDual S B) (α : Canon.Skein.StatedTangle S.punctured)
    (h : EndsOver S B α) (hp : α.IsPlus) :
    ((curvesOf hB α h).toTangle hB).support = α.support ∧
      ((curvesOf hB α h).toTangle hB).statedEnds = α.statedEnds := by
  have hl : ∀ i t, ((curvesOf hB α h).toTangle hB).loop i t = α.loop i t := fun i t =>
    injective_inclPoint (((curvesOf hB α h).inclPoint_lowerLoop hB i t).trans
      (squashPoint_raisePoint_inclPoint (α.isTangleBand.loop_height i t)))
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((curvesOf hB α h).toTangle hB).arc i t = α.arc i t :=
    fun i t ht => injective_inclPoint (((curvesOf hB α h).inclPoint_lowerArc hB i ht).trans
      (squashPoint_raisePoint_inclPoint (α.isTangleBand.arc_height i t ht)))
  refine ⟨congrArg₂ (· ∪ ·) (iUnion_congr fun i => congrArg range (funext (hl i)))
    (iUnion_congr fun i => image_congr (ha i)), congrArg range (funext fun p => ?_)⟩
  exact Prod.ext (congrArg Bundle.TotalSpace.proj (ha p.1 _ (endTime_mem_Icc p.2))) (hp p).symm

/-- The framed points of a tangle moved by a map of the thickened surface. -/
theorem inclPoint_image_support {α : Canon.Skein.StatedTangle S.punctured}
    {loop : Fin α.numLoops → ℝ → FramedPoint S.punctured}
    {arc : Fin α.numArcs → ℝ → FramedPoint S.punctured} {hb : IsTangleBand loop arc}
    {G : FramedPoint S.carrier → FramedPoint S.carrier}
    (hl : ∀ i t, inclPoint (loop i t) = G (inclPoint (α.loop i t)))
    (ha : ∀ i t, inclPoint (arc i t) = G (inclPoint (α.arc i t))) :
    inclPoint '' (StatedTangle.mk (F := S.punctured) ⟨_, _, loop, arc, hb⟩ α.state).support =
      G '' (inclPoint '' α.support) := by
  simp only [Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
  exact congrArg₂ (· ∪ ·) (iUnion_congr fun i => congrArg range (funext (hl i)))
    (iUnion_congr fun i => image_congr fun t _ => ha i t)

/-- A layered motion rests at heights near which it is the identity. -/
theorem eventuallyEq_layerMap_id {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {Ψ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F} {z : F × ℝ} (h : ∀ᶠ v in 𝓝 z.2, ∀ x, Ψ v x = x) :
    layerMap Ψ id =ᶠ[𝓝 z] id := by
  filter_upwards [continuous_snd.continuousAt.eventually h] with y hy
  exact Prod.ext (hy y.1) rfl

include ho he in
/-- **A trivial loop of tangles is a trivial component of links.** -/
theorem linkSkein_eq_of_isStatedTrivialLoop
    (hgood : ∀ T : MarkedCurves S.carrier B,
      ∃ (c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ) (a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ),
        IsGoodParam B c a ∧ IsAxis B c a T.loop T.arc)
    {α β : Canon.Skein.StatedTangle S.punctured} (hα : S.IsLink α) (hβ : S.IsLink β)
    (ht : IsStatedTrivialLoop S.puncturedOrientation β α) :
    linkSkein o R A e (.op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, hα, rfl⟩⟩) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) •
        linkSkein o R A e (.op ⟨TangleClass.mk β, Submonoid.subset_closure ⟨β, hβ, rfl⟩⟩) := by
  obtain ⟨ψ, c, r, hψ, hK, hsupp, hends⟩ := ht
  obtain ⟨hr, h0, h1, hd⟩ := hK
  -- a small column at a height without ends
  set hgt : β.End → ℝ := fun p => (β.endPoint p).proj.2
  obtain ⟨z, hz, hzH⟩ : ∃ z ∈ Ioo (-1 / 8 : ℝ) (1 / 8), c + r * z ∉ range hgt := by
    obtain ⟨z, hz⟩ := ((Ioo_infinite (by norm_num : (-1 / 8 : ℝ) < 1 / 8)).sdiff
      ((finite_range hgt).preimage (f := fun z => c + r * z) fun x _ y _ e =>
        mul_left_cancel₀ hr.ne' (add_left_cancel e))).nonempty
    exact ⟨z, hz.1, hz.2⟩
  obtain ⟨δ, hδ, hδ', hδH⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ u ∈ range hgt, u ∉ Icc (c + r * z - r * δ) (c + r * z + r * δ) := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (finite_range hgt).isClosed.isOpen_compl _ hzH
    refine ⟨min (1 / 2) (ε / (2 * r)), lt_min (by norm_num) (by positivity), min_le_left _ _,
      fun u hu hI => hsub ?_ hu⟩
    have : r * min (1 / 2) (ε / (2 * r)) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans (le_of_eq (by field_simp))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨a, b⟩ := hI
    constructor <;> linarith
  set ψ₁ : EuclideanSpace ℝ (Fin 2) → S.punctured := fun v => ψ (0 + δ • v)
  set c₁ := c + r * z
  set r₁ := r * δ with hr₁def
  have hψ₁ : IsPositivePlaneChart S.puncturedOrientation ψ₁ := isPositivePlaneChart_subChart hψ 0 hδ
  have hr₁ : 0 < r₁ := by positivity
  have hb₁ : 0 ≤ c₁ - r₁ ∧ c₁ + r₁ ≤ 1 := by
    constructor <;> nlinarith [hz.1, hz.2]
  have hsub : ∀ p ∈ modelBox, ∃ p' ∈ modelBox,
      column (ψ ∘ Canon.Skein.planePoint) c r p' =
        column (ψ₁ ∘ Canon.Skein.planePoint) c₁ r₁ p := by
    intro p hp
    refine ⟨!₂[δ * p 0, δ * p 1, z + δ * p 2], fun i => ?_, Prod.ext (congrArg ψ ?_) ?_⟩
    · have hp' : ∀ j, |δ * p j| < 1 / 2 := fun j => by
        rw [abs_mul, abs_of_pos hδ]
        nlinarith [abs_nonneg (p j), hp j]
      fin_cases i
      · simpa using (hp' 0).trans (by norm_num)
      · simpa using (hp' 1).trans (by norm_num)
      · obtain ⟨a, b⟩ := abs_lt.1 (hp' 2)
        simp only [abs_lt]
        simp
        constructor <;> linarith [hz.1, hz.2]
    · ext i
      fin_cases i <;> simp [Canon.Skein.planePoint]
    · simp [column, c₁, hr₁def]
      ring
  have hK₁ : IsColumn (ψ₁ ∘ Canon.Skein.planePoint) modelBox c₁ r₁ β.support := by
    refine ⟨hr₁, hb₁.1, hb₁.2, disjoint_left.2 ?_⟩
    rintro x hx ⟨p, hp, rfl⟩
    obtain ⟨p', hp', e⟩ := hsub p hp
    exact hd.notMem_of_mem_left hx ⟨p', hp', e⟩
  -- the tangle with the small loop
  set γ := unknotLoop ψ₁ c₁ r₁
  have hγ := range_unknotLoop ψ₁ c₁ r₁
  have hoff : ∀ t, (γ t).proj ∉ β.image := fun t ht => by
    obtain ⟨p, ⟨-, hp⟩, e⟩ := hγ.le ⟨t, rfl⟩
    exact hK₁.2.2.2.notMem_of_mem_left ht ⟨p, hp, congrArg Bundle.TotalSpace.proj e⟩
  have hT := β.isTangle_withLoop (isFramedLinkBand_unknotLoop hψ₁.isPlaneChartMap c₁ hr₁.ne')
    (fun _ => (show c₁ ∈ Ioo (0 : ℝ) 1 by constructor <;> linarith [hb₁.1, hb₁.2]))
    (fun _ => hψ₁.isPlaneChartMap.isInteriorPoint _) hoff
  set α₁ : Canon.Skein.StatedTangle S.punctured :=
    Canon.Skein.StatedTangle.ofStrands (β.withLoop γ) hT β.state
  obtain ⟨hs₁, he₁⟩ := β.support_withLoop hT
  have hα₁ : α.IsIsotopic α₁ := isIsotopic_subColumn hψ ⟨hr, h0, h1, hd⟩ hδ hδ
    (fun i => by simp; linarith) (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩) hsupp
    (hends.trans (by simp [columnEnds])) (hs₁.trans (congrArg _ hγ)) he₁
  -- the ends move over the dual points, the small column stays
  set J := Icc (c₁ - r₁) (c₁ + r₁)
  obtain ⟨Ψ, -, hΨJ, hmove⟩ := exists_layerMotion_endsOver hB β hβ isClosed_Icc
    fun p hp => hδH _ ⟨p, rfl⟩ hp
  obtain ⟨lb, ab, hbb, hisob, hBb, hlb, hab⟩ := hmove β rfl
  obtain ⟨la, aa, hba, hisoa, -, hla, haa⟩ := hmove α₁ he₁
  set β' : Canon.Skein.StatedTangle S.punctured := ⟨⟨_, _, lb, ab, hbb⟩, β.state⟩
  set α' : Canon.Skein.StatedTangle S.punctured := ⟨⟨_, _, la, aa, hba⟩, α₁.state⟩
  set G := tangentMap thickeningModel thickeningModel (layerMap Ψ id)
  have hsb : inclPoint '' β'.support = G '' (inclPoint '' β.support) :=
    inclPoint_image_support hlb hab
  have hsa : inclPoint '' α'.support = G '' (inclPoint '' α₁.support) :=
    inclPoint_image_support hla haa
  have hrest : ∀ w : FramedPoint S.carrier, w.proj.2 ∈ J → G w = w := fun w hw => by
    have h := eventuallyEq_layerMap_id (hΨJ _ hw)
    refine Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq ?_)
    show mfderiv thickeningModel thickeningModel (layerMap Ψ id) w.proj w.2 = w.2
    rw [h.mfderiv_eq, mfderiv_id]
    rfl
  have hsupp' : α'.support = β'.support ∪
      columnPiece (ψ₁ ∘ Canon.Skein.planePoint) c₁ r₁ (unknotModel ∩ modelBox) := by
    refine image_injective.2 injective_inclPoint ?_
    rw [hsa, hs₁, image_union, image_union, image_union, hsb, ← hγ]
    refine congrArg _ ((image_congr fun w hw => hrest w ?_).trans (image_id' _))
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hw
    exact ⟨by show c₁ - r₁ ≤ c₁; linarith, by show c₁ ≤ c₁ + r₁; linarith⟩
  have hends' : α'.statedEnds = β'.statedEnds := by
    refine congrArg range (funext fun p => Prod.ext ?_ rfl)
    refine congrArg Bundle.TotalSpace.proj (injective_inclPoint (((haa p.1 _).trans ?_)))
    exact (hab p.1 _).symm
  have hK' : IsColumn (ψ₁ ∘ Canon.Skein.planePoint) modelBox c₁ r₁ β'.support := by
    refine ⟨hr₁, hb₁.1, hb₁.2, disjoint_left.2 ?_⟩
    rintro x ⟨w, hw, rfl⟩ ⟨p, hp, ex⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, eu⟩ := hsb.le (mem_image_of_mem _ hw)
    have hh : u.proj.2 = c₁ + r₁ * p 2 :=
      (congrArg (fun v : FramedPoint S.carrier => v.proj.2) eu).trans (congrArg Prod.snd ex).symm
    have hJ : (inclPoint u).proj.2 ∈ J := by
      obtain ⟨a, b⟩ := abs_lt.1 (hp 2)
      show u.proj.2 ∈ J
      rw [hh]
      constructor <;> nlinarith
    rw [hrest _ hJ] at eu
    exact hK₁.2.2.2.notMem_of_mem_left (mem_image_of_mem _ hu)
      ⟨p, hp, (injective_inclPoint eu) ▸ ex⟩
  -- bands along the moved tangle and a free place in the column
  have hlb' : S.IsLink β' := hβ.of_isIsotopic hisob
  set T := curvesOf hB β' hBb
  obtain ⟨hTs, hTe⟩ := support_toTangle_curvesOf hB β' hBb hlb'.1
  obtain ⟨cT, aT, hgT, haxT⟩ := hgood T
  have hψ₁o : IsPositivePlaneChart (o.toOther.restrict S.punctured) ψ₁ := by
    rw [← ho]; exact hψ₁
  have hχ := isVerticalChart_columnChart o hψ₁o hr₁ hb₁.1 hb₁.2
  set χ := columnChart ψ₁ c₁ r₁
  set O : Set (EuclideanSpace ℝ (Fin 3)) := {v | ∀ i, |v i| < 1 / 8}
  have hOo : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨v, hv, hfree⟩ := exists_mem_notMem_bandSystemSet hgT.1 hχ.1.2.1 hχ.1.1
    (fun v => hχ.1.bijective_mfderiv v) (notMem_boundary_columnChart hψ₁ c₁ r₁) hOo
    ⟨0, fun i => by simp⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1
    ((isCompact_bandSystemSet hgT.1).isClosed.isOpen_compl.preimage hχ.1.2.1.continuous) v hfree
  set η := min (ε / 2) (1 / 16)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1 / 16 := min_le_right _ _
  set w : EuclideanSpace ℝ (Fin 2) := Canon.Skein.planePoint v
  set ψ₂ : EuclideanSpace ℝ (Fin 2) → S.punctured := fun q => ψ₁ (w + η • q)
  set c₂ := c₁ + r₁ * v 2
  set r₂ := r₁ * η
  have hψ₂ : IsPositivePlaneChart S.puncturedOrientation ψ₂ := isPositivePlaneChart_subChart hψ₁ w
      hη
  have hv2 := abs_lt.1 (hv 2)
  have hfree₂ : Disjoint (trivialBall ψ₂ c₂ r₂ '' standardBall) (bandSystemSet cT aT) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    set s := StatedClosed.squeeze ((1 / 3 : ℝ) * q 2)
    set p : EuclideanSpace ℝ (Fin 3) :=
      !₂[v 0 + η * (1 / 3 * q 0), v 1 + η * (1 / 3 * q 1), v 2 + η * s]
    have hs : |s| ≤ 1 := (StatedClosed.abs_squeeze_lt _).le
    have hq' : ∀ i, |1 / 3 * q i| ≤ 1 := fun i => by
      rw [abs_mul]; norm_num; linarith [hq i]
    have hp : p ∈ Metric.ball v ε := by
      have hc : ∀ i, |p i - v i| ≤ η := fun i => by
        have key : ∀ x : ℝ, |x| ≤ 1 → |η * x| ≤ η := fun x hx => by
          rw [abs_mul, abs_of_pos hη]
          exact mul_le_of_le_one_right hη.le hx
        fin_cases i
        · simpa [p] using key _ (hq' 0)
        · simpa [p] using key _ (hq' 1)
        · simpa [p] using key _ hs
      have hsq : ∀ i, dist (p i) (v i) ^ 2 ≤ η ^ 2 := fun i => by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
      have hηε : η ≤ ε / 2 := min_le_left _ _
      nlinarith [hsq 0, hsq 1, hsq 2]
    have e : trivialBall ψ₂ c₂ r₂ q = χ p := by
      have hp2 : |v 2 + η * s| < 1 / 4 := by
        obtain ⟨a, b⟩ := abs_le.1 hs
        rw [abs_lt]
        constructor <;> nlinarith
      refine Prod.ext (congrArg (fun u => ((ψ₁ u : S.punctured) : S.carrier)) ?_) ?_
      · ext i
        fin_cases i <;> simp [Canon.Skein.planePoint, w, p]
      · show Real.log _ = Real.log _
        rw [show p 2 = v 2 + η * s by simp [p], StatedClosed.squeeze_eq_self hp2,
          show c₂ + r₂ * StatedClosed.squeeze (((1 / 3 : ℝ) • q) 2) = c₁ + r₁ * (v 2 + η * s) by
            simp only [PiLp.smul_apply, smul_eq_mul, c₂, r₂, s]; ring]
    rw [e]
    exact hεsub hp
  obtain ⟨hcol, α'', T', c', a', hagree, hg', hax', hset', hα'', hiso''⟩ :=
    exists_loopAxis hB o ho hψ₂ (by positivity) (by nlinarith) (by nlinarith) T hgT haxT hfree₂
  -- the two small loops
  have hiso' : α'.IsIsotopic α'' := by
    refine isIsotopic_subColumn (w := w) (z := v 2) (k := η / 5) hψ₁ hK' hη
        (by positivity) (fun i => ?_)
      ((hv 2).trans (by norm_num)) hsupp' hends' ?_ ?_
    · fin_cases i
      · simp [w, Canon.Skein.planePoint]; linarith [hv 0]
      · simp [w, Canon.Skein.planePoint]; linarith [hv 1]
    · rw [hagree.1, hTs, show r₁ * (η / 5) = r₂ / 5 by ring]
    · rw [hagree.2, hTe]
      simp [columnEnds]
  -- the links
  let L : MarkedLink (𝓡∂ 2) B := ⟨_, _, _, _, _, hgT.1, rfl⟩
  let L' : MarkedLink (𝓡∂ 2) B := ⟨_, _, _, _, _, hg'.1, rfl⟩
  have hunion : MarkedLink.IsTrivialUnion o L L' :=
    ⟨_, isOrientedBall_trivialBall o (isVerticalChart_columnChart o (by rw [← ho]; exact hψ₂)
      (by positivity) (by nlinarith) (by nlinarith)), hfree₂, hset'⟩
  have k₁ := apply_mk_eq_of_isAxis hB e he (L := L) hgT haxT rfl hβ
    ((StatedTangle.isIsotopic_of_statedEnds_eq hTs hTe).trans _ _ _ hisob.symm)
  have k₂ := apply_mk_eq_of_isAxis hB e he (L := L') hg' hax' rfl hα
    (hiso''.trans _ _ _ ((hα₁.trans _ _ _ (hisoa.trans _ _ _ hiso')).symm))
  rw [← k₁, ← k₂, linkSkein_apply, linkSkein_apply]
  refine (Submodule.Quotient.eq _).2 ?_
  refine Submodule.subset_span (.inr ⟨L, L', hunion, ?_⟩)
  simp [sq]
  module

end Skein.MarkedBridge

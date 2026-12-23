import Canon.CyclicExpansion.Proofs.Existence.PointValue
import Canon.CyclicExpansion.Proofs.Existence.SaddleGeometry
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading

/-!
# The saddle relation beside coloured fibres

Fibres over points outside a window see the relation of the strands, the turns and their wound
forms: the window is shrunk into an open piece of the surface which misses the points, and a linear
form on the skeins of the piece times the circle puts the fibres back.

## Main result

* `Canon.CurveSystem.exists_saddle_values`
-/

noncomputable section

open Set Filter Function Topology Polynomial Module
open scoped Manifold ContDiff

namespace Canon

open Skein.Torus (squash planeManifoldOrientation)

namespace Saddle

/-- The plane shrunk into `(-3,3) × (-6,6)`, fixed on `[-1,1] × [-2,2]`. -/
def shrink (p : ℝ × ℝ) : ℝ × ℝ := (squash p.1, 2 * squash (p.2 / 2))

/-- The window. -/
abbrev rectangle : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-2) 2

/-- A compact rectangle round the window. -/
abbrev bigRect : Set (ℝ × ℝ) := Icc (-3) 3 ×ˢ Icc (-6) 6

theorem shrink_eq_self {p : ℝ × ℝ} (h1 : |p.1| ≤ 1) (h2 : |p.2| ≤ 2) : shrink p = p := by
  rw [shrink, Skein.Torus.squash_eq_self h1, Skein.Torus.squash_eq_self
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)]
  exact Prod.ext rfl (by ring)

theorem shrink_mem (p : ℝ × ℝ) : shrink p ∈ bigRect := by
  obtain ⟨a, a'⟩ := abs_lt.1 (Skein.Torus.squash_abs_lt p.1)
  obtain ⟨b, b'⟩ := abs_lt.1 (Skein.Torus.squash_abs_lt (p.2 / 2))
  exact ⟨⟨a.le, a'.le⟩, ⟨by rw [shrink]; linarith, by rw [shrink]; linarith⟩⟩

theorem injective_shrink : Injective shrink := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := Skein.Torus.squash_injective (mul_left_cancel₀ two_ne_zero h2)
  exact Prod.ext (Skein.Torus.squash_injective h1) (by linarith)

theorem contDiff_shrink : ContDiff ℝ ∞ shrink :=
  (Skein.Torus.contDiff_squash.comp contDiff_fst).prodMk
    (contDiff_const.mul (Skein.Torus.contDiff_squash.comp (contDiff_snd.div_const 2)))

theorem isOrientationPreserving_shrink :
    IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation shrink := by
  intro p
  set a := deriv squash p.1
  set b := deriv squash (p.2 / 2)
  have hd : HasFDerivAt shrink (planeScale a b) p := by
    have h1 :=
      (Skein.Torus.contDiff_squash.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt
      p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have h2 := ((Skein.Torus.contDiff_squash.differentiable (by simp)
      (p.2 / 2)).hasDerivAt.comp_hasFDerivAt p
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul_const (2 : ℝ)⁻¹)).const_mul 2
    refine (h1.prodMk h2).congr_fderiv ?_
    ext <;> simp [planeScale, a, b]; ring
  change PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) shrink p).toLinearMap
    Skein.Torus.planeOrientation Skein.Torus.planeOrientation
  rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) shrink p = planeScale a b from
    (mfderiv_eq_fderiv (𝕜 := ℝ)).trans hd.fderiv, preservesOrientation_self_iff_det_pos,
    ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeScale]
  exact mul_pos (Skein.Torus.deriv_squash_pos _) (Skein.Torus.deriv_squash_pos _)

theorem isOpenEmbedding_shrink : IsOpenEmbedding shrink :=
  .of_continuous_injective_isOpenMap contDiff_shrink.continuous injective_shrink
    (isOpenMap_of_bijective_mfderiv (contDiff_shrink.contMDiff.of_le (by simp))
      fun p => (isOrientationPreserving_shrink p).bijective)

theorem mem_strandPair_iff {p : ℝ × ℝ} :
    p ∈ strandPair ↔ p.1 = 1 / 2 ∨ p.1 = -(1 / 2) := by
  change 4 * p.1 ^ 2 = 1 ↔ _
  constructor
  · intro h
    have h' : p.1 ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h'
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem turnPair_iff_of_notMem {p : ℝ × ℝ} (hp : p ∉ rectangle) :
    p ∈ turnPair ↔ p ∈ strandPair := by
  change 4 * p.1 ^ 2 = saddleProfile p.2 ↔ 4 * p.1 ^ 2 = 1
  rcases lt_or_ge |p.2| 1 with h | h
  · have hx : 1 ≤ |p.1| := by
      by_contra hx
      obtain ⟨a, a'⟩ := abs_lt.1 (not_le.1 hx)
      obtain ⟨b, b'⟩ := abs_lt.1 h
      exact hp ⟨⟨a, a'⟩, ⟨by linarith, by linarith⟩⟩
    have h4 : 4 ≤ 4 * p.1 ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
    have := Real.smoothTransition.le_one (2 * p.2 ^ 2)
    rw [saddleProfile]
    constructor <;> intro e <;> linarith
  · rw [saddleProfile, Real.smoothTransition.one_of_one_le
      (by nlinarith [sq_abs p.2, abs_nonneg p.2])]
    norm_num

/-- The heights of the turns are below two inside the window only. -/
theorem turnHeight_lt_two_iff (u : ℝ) : turnHeight u < 2 ↔ |u| < 31 / 20 := by
  rcases lt_or_ge |u| (2 / 5) with h | h
  · have h1 : turnHeight |u| ≤ turnHeight (2 / 5) :=
      monotoneOn_turnHeight (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 2 / 5) h.le
    rw [turnHeight_abs, turnHeight_of_ge (u := 2 / 5) (by norm_num),
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)] at h1
    exact iff_of_true (by linarith) (by linarith)
  · rw [turnHeight_of_ge h]
    constructor <;> intro e <;> linarith

end Saddle

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- The framed point over a point of the surface with angle zero and the velocity of the circle. -/
def circleTangentPoint (x : X) : TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
    (⟨x, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush 0)

theorem CurveSystem.support_windLift_zero (C : CurveSystem X) :
    (C.windLift 0).support = circleTangentPoint '' C.support := by
  rw [CurveSystem.support, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [SimpleClosedCurve.range, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  change (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm (_, circlePush (_ * t)) = _
  rw [show (((0 : Fin C.numCurves → ℤ) i : ℤ) : ℝ) * t = 0 by simp]
  rfl

end

namespace CurveSystem

open Saddle (rectangle bigRect strandArc turnArc turnHeight windStep shrink)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ}

/-- A link over the curves beside the fibres has the value of the curves' polynomial `X` and of
those at the points. -/
theorem threadEach_union_eq_projValue
    (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ) {C : CurveSystem X}
    (m : FibreMarks C.support) {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (hL : L.image ⊆ C.support ×ˢ univ) (hd : Disjoint L.image m.link.image) (c : X → ℂ[X]) :
    Ψ (SkeinModule.threadEach (o.prod TQFT.circleOrientation) A (L.union m.link hd)
      (Fin.append (fun _ => Polynomial.X) fun j => c (m.frame j).proj)) =
      projValue Ψ (L.union m.link hd) (C.liftColour c) := by
  refine congrArg Ψ (congrArg (SkeinModule.threadEach _ A _) (funext fun i => ?_))
  change Fin (L.numComponents + m.num) at i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    symm
    refine liftColour_of_mem c (hL ?_).1
    change (Fin.append L.band m.link.band (Fin.castAdd _ i) 0).proj ∈ L.image
    rw [Fin.append_left]
    exact FramedLink.mem_image.2 ⟨i, 0, rfl⟩
  | right j =>
    rw [Fin.append_right]
    symm
    change C.liftColour c (Fin.append L.band m.link.band (Fin.natAdd _ j) 0).proj.1 = _
    rw [Fin.append_right]
    exact liftColour_of_notMem c (m.notMem j)

/-- Beside fibres outside the window, two strands and two turns are related to their wound
forms. -/
theorem exists_saddle_values (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    {C C' : CurveSystem X} {w : ℝ × ℝ → X} (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving planeManifoldOrientation o w)
    (hC : w ⁻¹' C.support = strandPair) (hC' : w ⁻¹' C'.support = turnPair)
    (hout : C.support \ range w = C'.support \ range w) {S : Finset X}
    (hS : ∀ x ∈ S, x ∉ C.support ∪ C'.support ∪ w '' bigRect) (c : X → ℂ[X]) :
    ∃ (LS LT : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle))
      (hdS : Disjoint LS.image (fibreMarksOf C.support S).link.image)
      (hdT : Disjoint LT.image (fibreMarksOf C'.support S).link.image),
      LS.support = circleTangentPoint '' (C.support \ w '' rectangle) ∪
        (strandArc w (windStep 1) 1 '' Ioo (-2) 2 ∪
          strandArc w (windStep (-1)) (-1) '' Ioo (-2) 2) ∧
      LT.support = circleTangentPoint '' (C'.support \ w '' rectangle) ∪
        (turnArc w turnHeight (windStep 1) (fun _ => 1) 1 '' Ioo (-(31 / 20)) (31 / 20) ∪
          turnArc w turnHeight (windStep (-1)) (fun _ => 1) (-1) '' Ioo (-(31 / 20)) (31 / 20)) ∧
      (A : ℂ) * pointsValue Ψ C 0 S c + ((A⁻¹ : ℂˣ) : ℂ) * pointsValue Ψ C' 0 S c =
        ((A⁻¹ : ℂˣ) : ℂ) *
            projValue Ψ (LS.union (fibreMarksOf C.support S).link hdS) (C.liftColour c) +
          (A : ℂ) *
            projValue Ψ (LT.union (fibreMarksOf C'.support S).link hdT) (C'.liftColour c) := by
  classical
  set m := fibreMarksOf C.support S
  set m' := fibreMarksOf C'.support S
  -- an open piece round the curves and the window, apart from the points
  set K := C.support ∪ C'.support ∪ w '' bigRect
  have hK : IsCompact K :=
    (C.isCompact_support.union C'.isCompact_support).union
      ((isCompact_Icc.prod isCompact_Icc).image hws.continuous)
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU, hSU, hU⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK S.finite_toSet.isCompact
      (Set.disjoint_left.2 fun x hx hxS => hS x hxS hx)
  let Y : TopologicalSpace.Opens X := ⟨U₁, hU₁⟩
  let f : Y × Circle → X × Circle := Prod.map Subtype.val id
  have hf : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞ f :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hfinj : Injective f := Subtype.val_injective.prodMap injective_id
  have hfo : IsOrientationPreserving ((o.restrict Y).prod TQFT.circleOrientation)
      (o.prod TQFT.circleOrientation) f :=
    (o.isOrientationPreserving_restrict Y).prodMap (isOrientationPreserving_id _)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) mdifferentiable_id
  let V : TopologicalSpace.Opens (X × Circle) := ⟨U₂ ×ˢ univ, hU₂.prod isOpen_univ⟩
  have hVo := (o.prod TQFT.circleOrientation).isOrientationPreserving_restrict V
  have hfV : Disjoint (range f) (range (Subtype.val : V → X × Circle)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨⟨_, hv, -⟩, rfl⟩
    exact hU.notMem_of_mem_left q.1.2 hv
  have hmU : ∀ {K : Set X} (m : FibreMarks K), (∀ j, (m.frame j).proj ∈ S) →
      m.link.image ⊆ range (Subtype.val : V → X × Circle) := fun m hm q hq => by
    obtain ⟨j, hj⟩ := m.fst_mem_of_mem_image hq
    rw [Subtype.range_coe]
    exact ⟨hSU (hj ▸ hm j), trivial⟩
  -- the shrunk window in the piece
  have hmemY : ∀ p, w (shrink p) ∈ U₁ := fun p =>
    hKU (.inr (mem_image_of_mem w (Saddle.shrink_mem p)))
  let wY : ℝ × ℝ → Y := fun p => ⟨w (shrink p), hmemY p⟩
  have hwYs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ wY :=
    (ContMDiff.subtypeVal_comp_iff Y wY).1 (hws.comp Saddle.contDiff_shrink.contMDiff)
  have hwYo : IsOpenEmbedding wY :=
    IsOpenEmbedding.of_comp _ hU₁.isOpenEmbedding_subtypeVal
      (hwo.comp Saddle.isOpenEmbedding_shrink :)
  have hwYp : IsOrientationPreserving planeManifoldOrientation (o.restrict Y) wY := fun p =>
    PreservesOrientationAt.of_comp_left (g := (Subtype.val : Y → X))
      (o.isOrientationPreserving_restrict Y _)
      ((hwp.comp Saddle.isOrientationPreserving_shrink (hws.mdifferentiable (by simp))
        (Saddle.contDiff_shrink.contMDiff.mdifferentiable (by simp))) p)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hwYs.mdifferentiableAt (by simp))
  have hrect : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, shrink p = p := fun p hp =>
    Saddle.shrink_eq_self (abs_le.2 hp.1) (abs_le.2 hp.2)
  -- the image of an arc of the piece
  have hpush : ∀ (γ v : ℝ → ℝ × ℝ) (θ c : ℝ → ℝ) (R : ℝ),
      (∀ u ∈ Ioo (-R) R, γ u ∈ rectangle) → (∀ u ∈ Ioo (-R) R, v u = 0 ∧ c u = 1) →
      tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f ''
          (Saddle.chartBand wY γ θ v c '' Ioo (-R) R) =
        Saddle.chartBand w γ θ v c '' Ioo (-R) R := by
    intro γ v θ c R hγ hv
    rw [image_image]
    refine image_congr fun u hu => ?_
    obtain ⟨hv0, hc1⟩ := hv u hu
    have hwY : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun p => w (shrink p) :=
      hws.comp Saddle.contDiff_shrink.contMDiff
    have e : tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f (Saddle.chartBand wY γ θ v c u) =
        Saddle.chartPoint (fun p => w (shrink p)) (γ u) (θ u) (v u) (c u) :=
      (tangentMap_comp_at (I := 𝓘(ℝ, (ℝ × ℝ) × ℝ))
        (⟨(γ u, θ u), ((v u, c u) : (ℝ × ℝ) × ℝ)⟩ : TangentBundle 𝓘(ℝ, (ℝ × ℝ) × ℝ) _)
        (hf.mdifferentiableAt (by simp))
        ((Saddle.contMDiff_turn hwYs).mdifferentiableAt (by simp))).symm
    rw [e, Saddle.chartBand, hv0, hc1, Saddle.chartPoint_flat hwY, Saddle.chartPoint_flat hws,
      hrect _ ⟨Ioo_subset_Icc_self (hγ u hu).1, Ioo_subset_Icc_self (hγ u hu).2⟩]
  -- the strands in the piece
  have hCK : C.support ⊆ U₁ := fun x hx => hKU (.inl (.inl hx))
  have himage : (C.windLift 0).image ⊆ range f := fun q hq =>
    ⟨(⟨q.1, hCK (fst_mem_support_of_mem_image hq)⟩, q.2), rfl⟩
  have hfb : ∀ x, Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f x) := fun x =>
    (hfo x).bijective
  obtain ⟨L, hL⟩ := FramedLink.exists_map_eq hf hfinj hfb (C.windLift 0) himage
  have hTinj : Injective (tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f) := fun z z' e => by
    obtain ⟨x, v⟩ := z
    obtain ⟨x', v'⟩ := z'
    obtain rfl : x = x' := hfinj (congrArg Bundle.TotalSpace.proj e)
    have e2 : mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f x v =
        mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f x v' := by
      simpa [tangentMap] using e
    rw [(hfb x).injective e2]
  have hslab : ∀ q : Y × Circle, q ∈ Saddle.slab wY ↔ (q.1 : X) ∈ w '' rectangle := fun q => by
    change q.1 ∈ wY '' rectangle ↔ _
    constructor
    · rintro ⟨p, hp, e⟩
      refine ⟨p, hp, (congrArg w (hrect p ?_)).symm.trans (congrArg Subtype.val e)⟩
      exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, Subtype.ext ((congrArg w (hrect p
        ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)).trans e)⟩
  have hflat : ∀ p, circleTangentPoint (w p) = Saddle.chartPoint w p 0 0 1 := fun p =>
    (Saddle.chartPoint_flat hws p 0).symm
  -- the flat strands fill the curves inside the window
  have hstr : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f ''
          (strandArc wY (fun _ => 0) ε '' Ioo (-2) 2) =
        (fun u => circleTangentPoint (w (ε / 2, u))) '' Ioo (-2) 2 := fun ε hε => by
    refine (hpush _ _ _ _ 2 (fun u hu => ⟨by rcases hε with rfl | rfl <;> norm_num, hu⟩)
      fun u _ => ⟨rfl, rfl⟩).trans ?_
    exact image_congr fun u _ => (hflat _).symm
  have hin : circleTangentPoint '' (C.support ∩ w '' rectangle) =
      (fun u => circleTangentPoint (w ((1 : ℝ) / 2, u))) '' Ioo (-2) 2 ∪
        (fun u => circleTangentPoint (w ((-1 : ℝ) / 2, u))) '' Ioo (-2) 2 := by
    ext z
    constructor
    · rintro ⟨_, ⟨hx, p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
      rcases Saddle.mem_strandPair_iff.1 (hC.subset hx) with h | h
      · exact .inl ⟨p.2, hp2, congrArg (fun q => circleTangentPoint (w q))
          (show ((1 : ℝ) / 2, p.2) = p from Prod.ext h.symm rfl)⟩
      · exact .inr ⟨p.2, hp2, congrArg (fun q => circleTangentPoint (w q))
          (show ((-1 : ℝ) / 2, p.2) = p from Prod.ext (by rw [h]; norm_num) rfl)⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
        exact ⟨_, ⟨hC.symm.subset (Saddle.mem_strandPair_iff.2 (by norm_num)),
          _, ⟨by norm_num, hu⟩, rfl⟩, rfl⟩
  -- the link in the piece holds the strands
  set Cst := {z ∈ L.support | z.proj ∉ Saddle.slab wY}
  have hLf : tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f '' L.support =
      circleTangentPoint '' C.support := by
    rw [← FramedLink.support_map L hf hfinj (fun x => (hfb x).1), hL, C.support_windLift_zero]
  have hsplit : circleTangentPoint '' C.support =
      circleTangentPoint '' (C.support \ w '' rectangle) ∪ circleTangentPoint '' (C.support ∩ w '' rectangle) := by
    rw [← image_union, sdiff_union_inter]
  have hCst : tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f '' Cst =
      circleTangentPoint '' (C.support \ w '' rectangle) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := hLf.subset ⟨z, hz, rfl⟩
      refine ⟨x, ⟨hx, fun h => hz' ((hslab _).2 ?_)⟩, e⟩
      rwa [show ((z.proj.1 : Y) : X) = x from (congrArg (fun y => y.proj.1) e).symm]
    · rintro _ ⟨x, ⟨hx, hxr⟩, rfl⟩
      obtain ⟨z, hz, e⟩ := hLf.symm.subset ⟨x, hx, rfl⟩
      refine ⟨z, ⟨hz, fun h => hxr ?_⟩, e⟩
      have h' := (hslab _).1 h
      rwa [show ((z.proj.1 : Y) : X) = x from congrArg (fun y => y.proj.1) e] at h'
  have hhold : Saddle.HoldsPair wY Cst 2 (strandArc wY (fun _ => 0) 1)
      (strandArc wY (fun _ => 0) (-1)) L := by
    refine ⟨?_, image_injective.2 hTinj ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    · rw [image_union, image_union, hstr 1 (.inl rfl), hstr (-1) (.inr rfl), hCst, ← hin, ← hsplit,
        hLf]
  obtain ⟨LT₀, LS, LT, hT₀, hS₁, hT₁, hrel⟩ :=
    Saddle.exists_saddle_relation A hwYo hwYs hwYp hhold
  -- their images
  have hmapsupp : ∀ (R : ℝ) (P Q : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (Y × Circle))
      (L' : FramedLink ((𝓡 2).prod (𝓡 1)) (Y × Circle)), Saddle.HoldsPair wY Cst R P Q L' →
      (L'.map hf hfinj fun x => (hfb x).1).support =
        circleTangentPoint '' (C.support \ w '' rectangle) ∪
          (tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f '' (P '' Ioo (-R) R) ∪
            tangentMap ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) f '' (Q '' Ioo (-R) R)) :=
    fun R P Q L' h => by
      rw [FramedLink.support_map, h.2, image_union, image_union, hCst]
  have hrest : C.support \ w '' rectangle = C'.support \ w '' rectangle := by
    ext x
    by_cases hx : x ∈ range w
    · obtain ⟨p, rfl⟩ := hx
      have e1 : w p ∈ C.support ↔ p ∈ strandPair := Set.ext_iff.1 hC p
      have e2 : w p ∈ C'.support ↔ p ∈ turnPair := Set.ext_iff.1 hC' p
      simp only [Set.mem_sdiff, hwo.injective.mem_set_image, e1, e2]
      exact and_congr_left fun hp => (Saddle.turnPair_iff_of_notMem hp).symm
    · have := Set.ext_iff.1 hout x
      simp only [Set.mem_sdiff, hx, not_false_eq_true, and_true] at this
      simp only [Set.mem_sdiff, this]
  have hturn : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ u ∈ Ioo (-(31 / 20) : ℝ) (31 / 20),
      (Saddle.turnAbscissa u, ε * turnHeight u) ∈ rectangle := fun ε hε u hu => by
    obtain ⟨a, a'⟩ := abs_le.1 (Saddle.abs_turnAbscissa_le u)
    have h2 := (Saddle.turnHeight_lt_two_iff u).2 (abs_lt.2 hu)
    have h0 := Saddle.turnHeight_pos u
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases hε with rfl | rfl <;> constructor <;> linarith
  have hin' : circleTangentPoint '' (C'.support ∩ w '' rectangle) =
      Saddle.turnArc w turnHeight (fun _ => 0) (fun _ => 1) 1 '' Ioo (-(31 / 20)) (31 / 20) ∪
        Saddle.turnArc w turnHeight (fun _ => 0) (fun _ => 1) (-1) ''
          Ioo (-(31 / 20)) (31 / 20) := by
    have he : ∀ (ε : ℝ) u, Saddle.turnArc w turnHeight (fun _ => 0) (fun _ => 1) ε u =
        circleTangentPoint (w (Saddle.turnAbscissa u, ε * turnHeight u)) := fun ε u => (hflat _).symm
    ext z
    constructor
    · rintro ⟨_, ⟨hx, p, hp, rfl⟩, rfl⟩
      have hp' : p ∈ turnPair := hC'.subset hx
      rw [Saddle.turnPair_eq] at hp'
      rcases hp' with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · refine .inl ⟨u, abs_lt.1 ((Saddle.turnHeight_lt_two_iff u).1 hp.2.2), ?_⟩
        rw [he, one_mul]
      · refine .inr ⟨u, abs_lt.1 ((Saddle.turnHeight_lt_two_iff u).1 ?_), by rw [he, neg_one_mul]⟩
        have : -2 < -turnHeight u := hp.2.1
        linarith
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> rw [he] <;>
        refine ⟨_, ⟨hC'.symm.subset ?_, _, hturn _ (by norm_num) u hu, rfl⟩, rfl⟩ <;>
        rw [Saddle.turnPair_eq]
      exacts [.inl ⟨u, by simp⟩, .inr ⟨u, by simp⟩]
  have hsuppT₀ : (LT₀.map hf hfinj fun x => (hfb x).1).support = (C'.windLift 0).support := by
    rw [hmapsupp _ _ _ _ hT₀, hpush _ _ _ _ _ (hturn 1 (.inl rfl)) fun u _ => ⟨rfl, rfl⟩,
      hpush _ _ _ _ _ (hturn (-1) (.inr rfl)) fun u _ => ⟨rfl, rfl⟩, ← hin', hrest, ← image_union,
      sdiff_union_inter, C'.support_windLift_zero]
  have hsuppS : (LS.map hf hfinj fun x => (hfb x).1).support =
      circleTangentPoint '' (C.support \ w '' rectangle) ∪
        (strandArc w (windStep 1) 1 '' Ioo (-2) 2 ∪
          strandArc w (windStep (-1)) (-1) '' Ioo (-2) 2) := by
    rw [hmapsupp _ _ _ _ hS₁]
    exact congrArg _ (congrArg₂ (· ∪ ·)
      (hpush _ _ _ _ 2 (fun u hu => ⟨by norm_num, hu⟩) fun u _ => ⟨rfl, rfl⟩)
      (hpush _ _ _ _ 2 (fun u hu => ⟨by norm_num, hu⟩) fun u _ => ⟨rfl, rfl⟩))
  have hsuppT : (LT.map hf hfinj fun x => (hfb x).1).support =
      circleTangentPoint '' (C'.support \ w '' rectangle) ∪
        (turnArc w turnHeight (windStep 1) (fun _ => 1) 1 '' Ioo (-(31 / 20)) (31 / 20) ∪
          turnArc w turnHeight (windStep (-1)) (fun _ => 1) (-1) ''
            Ioo (-(31 / 20)) (31 / 20)) := by
    rw [hmapsupp _ _ _ _ hT₁, hpush _ _ _ _ _ (hturn 1 (.inl rfl)) fun u _ => ⟨rfl, rfl⟩,
      hpush _ _ _ _ _ (hturn (-1) (.inr rfl)) fun u _ => ⟨rfl, rfl⟩, hrest]
  -- the form on the piece
  have hm : ∀ j, (m.frame j).proj ∈ S := proj_fibreMarksOf_mem
  have hm' : ∀ j, (m'.frame j).proj ∈ S := proj_fibreMarksOf_mem
  obtain ⟨K₀, hK₀⟩ := FramedLink.exists_map_eq (f := (Subtype.val : V → X × Circle))
    contMDiff_subtype_val Subtype.val_injective (ManifoldOrientation.bijective_differential_val V)
    m.link (hmU m hm)
  obtain ⟨K₁, hK₁⟩ := FramedLink.exists_map_eq (f := (Subtype.val : V → X × Circle))
    contMDiff_subtype_val Subtype.val_injective (ManifoldOrientation.bijective_differential_val V)
    m'.link (hmU m' hm')
  have hrange : range m.frame = range m'.frame := by
    have key : ∀ K : Set X, ↑S ⊆ Kᶜ → range (fibreMarksOf K S).frame =
        (fun x => (⟨x, markVector⟩ : TangentBundle (𝓡 2) X)) '' ↑S := fun K hK => by
      rw [show (fibreMarksOf K S).frame = (fun x => (⟨x, markVector⟩ : TangentBundle (𝓡 2) X)) ∘
        (fun j => ((fibreMarksOf K S).frame j).proj) from rfl, range_comp, range_proj_fibreMarksOf,
        sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx => hK hx)]
    rw [key _ fun x hx h => hS x hx (.inl (.inl h)), key _ fun x hx h => hS x hx (.inl (.inr h))]
  have hdisj : ∀ {M : Set X} (m₀ : FibreMarks M), (∀ j, (m₀.frame j).proj ∈ S) →
      ∀ L' : FramedLink ((𝓡 2).prod (𝓡 1)) (Y × Circle),
        Disjoint (L'.map hf hfinj fun x => (hfb x).1).image m₀.link.image := fun m₀ h₀ L' =>
    L'.disjoint_image_map _ _ _ (hfV.symm.mono_left (hmU m₀ h₀))
  let F : SkeinModule ((o.restrict Y).prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ :=
    Ψ ∘ₗ (SkeinModule.union₂ ℂ A hf hfinj hfo contMDiff_subtype_val Subtype.val_injective hVo
      hfV).flip (SkeinModule.threadEach ((o.prod TQFT.circleOrientation).restrict V) A K₀
        fun j => c ((K₀.map contMDiff_subtype_val Subtype.val_injective
          hVo.injective_mfderiv).curve j 0).1)
  -- a link over the curves of a system
  have hF : ∀ (L' : FramedLink ((𝓡 2).prod (𝓡 1)) (Y × Circle)) (C₁ : CurveSystem X)
      (m₁ : FibreMarks C₁.support) (h₁ : ∀ j, (m₁.frame j).proj ∈ S),
      range m₁.frame = range m.frame →
      (L'.map hf hfinj fun x => (hfb x).1).image ⊆ C₁.support ×ˢ univ →
      F (SkeinModule.mk _ ℂ A L') =
        projValue Ψ ((L'.map hf hfinj fun x => (hfb x).1).union m₁.link (hdisj m₁ h₁ L'))
          (C₁.liftColour c) := by
    intro L' C₁ m₁ h₁ hr hsub
    have hd₀ : Disjoint (L'.map hf hfinj fun x => (hfb x).1).image
        (K₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv).image := by
      rw [hK₀]; exact hdisj m hm L'
    have e := SkeinModule.threadEach_union_map (A := A) L' K₀ (fun _ => Polynomial.X)
      (fun j => c ((K₀.map contMDiff_subtype_val Subtype.val_injective
        hVo.injective_mfderiv).curve j 0).1)
      hf hfinj hfo contMDiff_subtype_val Subtype.val_injective hVo hfV hd₀
    rw [SkeinModule.threadEach_X] at e
    refine (congrArg Ψ e.symm).trans ?_
    rw [← threadEach_union_eq_projValue Ψ m₁ hsub]
    have hsupp : m₁.link.support =
        (K₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv).support := by
      rw [hK₀, m₁.support_link_eq, m.support_link_eq, hr]
    refine congrArg Ψ (SkeinModule.threadEach_eq_of_support_eq ?_ _ _ fun i j t hij => ?_)
    · rw [FramedLink.support_union, FramedLink.support_union, hsupp]
    · change (Fin.append _ _ i : ℂ[X]) = Fin.append _ _ j
      change (Fin.append (L'.map hf hfinj fun x => (hfb x).1).band
          (K₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv).band
            i 0).proj =
        (Fin.append (L'.map hf hfinj fun x => (hfb x).1).band m₁.link.band j t).proj at hij
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => erw [Fin.append_left, Fin.append_left]
        | right j =>
          erw [Fin.append_left, Fin.append_right] at hij
          exact absurd (hij ▸ FramedLink.mem_image.2 ⟨j, t, rfl⟩ :)
            ((hdisj m₁ h₁ L').notMem_of_mem_left (FramedLink.mem_image.2 ⟨i, 0, rfl⟩))
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          erw [Fin.append_right, Fin.append_left] at hij
          exact absurd (hij.symm ▸ FramedLink.mem_image.2 ⟨i, 0, rfl⟩ :)
            (hd₀.notMem_of_mem_left (FramedLink.mem_image.2 ⟨j, t, rfl⟩))
        | right j =>
          erw [Fin.append_right, Fin.append_right] at hij ⊢
          exact congrArg (fun q => c q.1) hij
  have hsub : ∀ {C₁ : CurveSystem X} {L' : FramedLink ((𝓡 2).prod (𝓡 1)) (Y × Circle)},
      (∀ z ∈ (L'.map hf hfinj fun x => (hfb x).1).support, z.proj.1 ∈ C₁.support) →
      (L'.map hf hfinj fun x => (hfb x).1).image ⊆ C₁.support ×ˢ univ := fun h q hq => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hq
    exact ⟨h _ (mem_iUnion.2 ⟨i, t, rfl⟩), trivial⟩
  have hsubS := hsub (C₁ := C) (L' := LS) fun z hz => by
    rw [hsuppS] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
    · exact hx.1
    all_goals exact hC.symm.subset (Saddle.mem_strandPair_iff.2 (by norm_num))
  have hsubT := hsub (C₁ := C') (L' := LT) fun z hz => by
    rw [hsuppT] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
    · exact hx.1
    all_goals refine hC'.symm.subset (Saddle.turnPair_eq.symm.subset ?_)
    exacts [.inl ⟨u, by simp⟩, .inr ⟨u, by simp⟩]
  have hsubL := hsub (C₁ := C) (L' := L) fun z hz => by
    rw [hL] at hz
    obtain ⟨x, hx, rfl⟩ := (C.support_windLift_zero).subset hz
    exact hx
  have hsubT₀ := hsub (C₁ := C') (L' := LT₀) fun z hz => by
    rw [hsuppT₀] at hz
    obtain ⟨x, hx, rfl⟩ := (C'.support_windLift_zero).subset hz
    exact hx
  refine ⟨LS.map hf hfinj fun x => (hfb x).1, LT.map hf hfinj fun x => (hfb x).1, hdisj m hm LS,
    hdisj m' hm' LT, hsuppS, hsuppT, ?_⟩
  have key := congrArg F hrel
  simp only [map_add, map_smul, smul_eq_mul] at key
  rw [hF L C m hm rfl hsubL, hF LT₀ C' m' hm' hrange.symm hsubT₀, hF LS C m hm rfl hsubS,
    hF LT C' m' hm' hrange.symm hsubT] at key
  rw [pointsValue, pointsValue]
  have e1 := projValue_eq_markedValue (Ψ := Ψ) (C := C) (b := 0) m
    (L := (L.map hf hfinj fun x => (hfb x).1).union m.link (hdisj m hm L))
    (by rw [markedLink, FramedLink.support_union, FramedLink.support_union, hL]) c
  have e2 := projValue_eq_markedValue (Ψ := Ψ) (C := C') (b := 0) m'
    (L := (LT₀.map hf hfinj fun x => (hfb x).1).union m'.link (hdisj m' hm' LT₀))
    (by rw [markedLink, FramedLink.support_union, FramedLink.support_union, hsuppT₀]) c
  rw [e1, e2] at key
  exact key

end CurveSystem

end Canon

end

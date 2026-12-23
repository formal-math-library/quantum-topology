/-
The gluing of the quadratic model to a line times a surface along two discs.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SurfaceDiscPairs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Model

/-!
# The glued space of a surgery

Two embedded discs of a surface glue the tube `|x| ‖y‖ < 1` of the model, off its middle plane,
to the product of the line and the surface, cut along the half lines of nonnegative heights over
the two centres.

## Main definitions

* `BordismPresentation.Trace.half`, `BordismPresentation.Trace.footMap`: a half of the tube and
  its map into the product.
* `BordismPresentation.Trace.tube`, `BordismPresentation.Trace.cutProduct`: the two pieces.

## Main results

* `BordismPresentation.Trace.exists_oriented_feet`: discs with given centres whose maps preserve
  orientations.
* `BordismPresentation.Trace.exists_openGluing`: the gluing, Hausdorff and oriented.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric BordismB

noncomputable section

namespace BordismPresentation.Trace

variable {L : ClosedOrientedManifold 2} (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)

/-- The sign of a half of the model. -/
def halfSign (b : Bool) : ℝ := bif b then 1 else -1

/-- A half of the tube. -/
def half (b : Bool) : Set Model := {z | 0 < halfSign b * z.1 ∧ |z.1| * ‖z.2‖ < 1}

/-- The map of the model into the product of the line and the surface by one disc. -/
def footMap (b : Bool) : Model → ℝ × L.carrier := Prod.map id (d b) ∘ branch

/-- The tube in the model. -/
def tube : TopologicalSpace.Opens Model :=
  ⟨{z | |z.1| * ‖z.2‖ < 1},
    isOpen_lt (continuous_fst.abs.mul continuous_snd.norm) continuous_const⟩

/-- The product of the line and the surface, cut along the two half lines. -/
def cutProduct : TopologicalSpace.Opens (ℝ × L.carrier) :=
  ⟨{q | 0 ≤ q.1 → q.2 ∉ range fun b => d b 0}, by
    have h : IsClosed {q : ℝ × L.carrier | 0 ≤ q.1 ∧ q.2 ∈ range fun b => d b 0} :=
      (isClosed_le continuous_const continuous_fst).inter
        ((finite_range fun b => d b 0).isClosed.preimage continuous_snd)
    convert h.isOpen_compl using 1
    ext q
    simp⟩

/-- The sign of a half squares to one. -/
theorem halfSign_sq (b : Bool) : halfSign b ^ 2 = 1 := by cases b <;> simp [halfSign]

/-- A half misses the middle plane. -/
theorem ne_zero_of_mem_half {b : Bool} {z : Model} (hz : z ∈ half b) : z.1 ≠ 0 := fun h => by
  simp [half, h] at hz

/-- A point of the tube off the middle plane lies in the half of its sign. -/
theorem mem_half_decide {z : Model} (hz : |z.1| * ‖z.2‖ < 1) (h0 : z.1 ≠ 0) :
    z ∈ half (decide (0 < z.1)) := by
  refine ⟨?_, hz⟩
  by_cases h : 0 < z.1
  · simp [halfSign, h]
  · simp only [h, decide_false, halfSign, cond_false]
    linarith [lt_of_le_of_ne (not_lt.1 h) h0]

/-- The map of a half is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_footMap (hd : Handle.IsDiscPair d) (b : Bool) {z : Model}
    (hz : z.1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (footMap d b) z :=
  IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × L.carrier) (isLocalDiffeomorphAt_branch hz)
    (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _) (hd.isLocalDiffeomorph b _))

/-- Some discs with the given centres preserve the orientations in both halves. -/
theorem exists_oriented_feet (hd : Handle.IsDiscPair d) :
    ∃ e : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier, Handle.IsDiscPair e ∧
      (∀ b, e b 0 = d b 0) ∧ ∀ b, ∀ z ∈ half b,
        (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
          (Manifold.lineOrientation.prod L.orientation) (footMap e b) z := by
  classical
  let P : Bool → Prop := fun b => ∀ z ∈ half b,
    (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (Manifold.lineOrientation.prod L.orientation) (footMap d b) z
  let ρ : Bool → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun b =>
    if P b then ContinuousLinearEquiv.refl ℝ _ else Canon.Cone.reflectPlane
  refine ⟨fun b => d b ∘ ρ b, ⟨fun b =>
    (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff (ρ b).toDiffeomorph).2
      (hd.isLocalDiffeomorph b), ?_⟩, fun b => by simp, fun b z hz => ?_⟩
  · rintro ⟨a, u⟩ ⟨a', u'⟩ h
    obtain ⟨rfl, hu⟩ := Prod.mk.inj (@hd.injective (a, ρ a u) (a', ρ a' u') h)
    rw [(ρ a).injective hu]
  by_cases hP : P b
  · simpa [ρ, if_pos hP, footMap, Function.comp_def] using hP z hz
  have hpre : IsPreconnected (half b) := isPreconnected_half (halfSign_sq b)
  have hneg := ((Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)
    ).forall_preservesAt_or_forall_neg (Manifold.lineOrientation.prod L.orientation)
      (n := ∞) (by simp) hpre fun y hy =>
        isLocalDiffeomorphAt_footMap d hd b (ne_zero_of_mem_half hy)).resolve_left hP
  let R : Model → Model := Prod.map id Canon.Cone.reflectPlane
  have hR : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-(Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2))) R z := by
    rw [← Manifold.Orientation.prod_neg]
    refine Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_id _ _) ?_ mdifferentiableAt_id
      (Canon.Cone.reflectPlane.toDiffeomorph.mdifferentiable (by simp) _)
    exact (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2
      (Canon.Cone.det_reflectPlane.trans_lt (by norm_num)) _
  have hRz : R z ∈ half b := ⟨hz.1, by
    show |z.1| * ‖Canon.Cone.reflectPlane z.2‖ < 1
    rw [Generation.norm_reflectPlane]
    exact hz.2⟩
  have h2 : (-(Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2))).PreservesAt
      (Manifold.lineOrientation.prod L.orientation) (footMap d b) (R z) := by
    have h := hneg (R z) hRz
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg] at h
    exact h
  have hcomp := Manifold.Orientation.PreservesAt.comp (g := footMap d b) (f := R) h2 hR
    ((isLocalDiffeomorphAt_footMap d hd b (ne_zero_of_mem_half hRz)).mdifferentiableAt (by simp))
    (MDifferentiableAt.prodMap mdifferentiableAt_id
      (Canon.Cone.reflectPlane.toDiffeomorph.mdifferentiable (by simp) _))
  have he : footMap (fun b => d b ∘ ρ b) b = footMap d b ∘ R := funext fun y => by
    show (modelQuad (-1) y, d b (ρ b (|y.1| • y.2))) =
      (modelQuad (-1) (R y), d b (|(R y).1| • (R y).2))
    simp [ρ, if_neg hP, R, modelQuad, Generation.norm_reflectPlane]
  rw [he]
  exact hcomp

/-- The map of a half has values in the cut product. -/
theorem footMap_mem_cutProduct (hd : Handle.IsDiscPair d) {b : Bool} {z : Model}
    (hz : z.1 ≠ 0) : footMap d b z ∈ cutProduct d := by
  rintro ht ⟨c, hc⟩
  have h := @hd.injective (c, 0) (b, |z.1| • z.2) hc
  exact branch_notMem_slit hz ⟨(Prod.mk.inj h).2.symm, ht⟩

/-- Points of the two halves with the same value are equal. -/
theorem footMap_injective (hd : Handle.IsDiscPair d) {b c : Bool} {z w : Model} (hz : z ∈ half b)
    (hw : w ∈ half c) (h : footMap d b z = footMap d c w) : z = w := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨rfl, h3⟩ := Prod.mk.inj (@hd.injective (b, (branch z).2) (c, (branch w).2) h2)
  rw [← branchInv_branch (halfSign_sq b) hz.1, ← branchInv_branch (halfSign_sq b) hw.1,
    Prod.ext (show (branch z).1 = (branch w).1 from h1) h3]

/-- **The gluing of the tube to the cut product**, Hausdorff; the gluing map preserves the
orientations. -/
theorem exists_openGluing (hd : Handle.IsDiscPair d)
    (ho : ∀ b, ∀ z ∈ half b,
      (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
        (Manifold.lineOrientation.prod L.orientation) (footMap d b) z) :
    ∃ D : Manifold.OpenGluing ↥tube ↥(cutProduct d),
      D.IsSmooth (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ ∧ (∀ z, z ∈ D.U ↔ z.1.1 ≠ 0) ∧
      (∀ b z, z.1 ∈ half b → (D.σ z).1 = footMap d b z.1) ∧ T2Space D.Space ∧
      ∀ z ∈ D.U,
        ((Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).restrictOpens tube
          ).PreservesAt ((Manifold.lineOrientation.prod L.orientation).restrictOpens (cutProduct d))
            D.σ z := by
  classical
  let a : Model → ℝ × L.carrier := fun z => footMap d (decide (0 < z.1)) z
  let junk : cutProduct d := ⟨(-1, d false 0), fun h => absurd h (by norm_num)⟩
  let σ : ↥tube → cutProduct d := fun z =>
    if h : a z.1 ∈ cutProduct d then ⟨a z.1, h⟩ else junk
  have hσ : ∀ z : ↥tube, z.1.1 ≠ 0 → (σ z).1 = a z.1 :=
    fun z hz => congrArg Subtype.val (dif_pos (c := a z.1 ∈ cutProduct d)
      (footMap_mem_cutProduct d hd (b := decide (0 < z.1.1)) hz))
  have hahalf : ∀ {b : Bool} {z : Model}, z ∈ half b → a z = footMap d b z := fun {b z} hz => by
    show footMap d (decide (0 < z.1)) z = _
    obtain ⟨h, -⟩ := hz
    cases b
    · rw [decide_eq_false (by simp [halfSign] at h; linarith)]
    · rw [decide_eq_true (by simpa [halfSign] using h)]
  let U : TopologicalSpace.Opens ↥tube :=
    ⟨{z | z.1.1 ≠ 0}, isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const⟩
  have hmem : ∀ z : ↥tube, z.1.1 ≠ 0 →
      z.1 ∈ half (decide (0 < z.1.1)) := fun z hz => mem_half_decide z.2 hz
  have hinj : InjOn σ U := fun z hz w hw h => by
    have h' : a z.1 = a w.1 := by rw [← hσ z hz, ← hσ w hw, h]
    exact Subtype.ext (footMap_injective d hd (hmem z hz) (hmem w hw) h')
  have hev : ∀ z : ↥tube, z.1.1 ≠ 0 →
      (fun y => (σ y).1) =ᶠ[𝓝 z] footMap d (decide (0 < z.1.1)) ∘ Subtype.val := fun z hz => by
    have hopen : IsOpen {y : ↥tube |
        0 < halfSign (decide (0 < z.1.1)) * y.1.1} :=
      isOpen_lt continuous_const
        (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
    filter_upwards [hopen.mem_nhds (hmem z hz).1] with y hy
    have hy' : y.1 ∈ half (decide (0 < z.1.1)) := ⟨hy, y.2⟩
    rw [hσ y (ne_zero_of_mem_half hy'), hahalf hy']
    rfl
  have hσd : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ σ z :=
    fun z hz => Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × L.carrier)
          (Manifold.isLocalDiffeomorph_subtype_val _ z)
          (isLocalDiffeomorphAt_footMap d hd _ hz)) (hev z hz).symm)
  have : Nonempty ↥tube := ⟨⟨0, by simp [tube]⟩⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ hinj hσd
  have hUmem : ∀ z, z ∈ D.U ↔ z.1.1 ≠ 0 := fun z => by rw [hDU]; rfl
  have hT2 : T2Space D.Space := D.t2Space fun z q hz hq => by
    have hz0 : z.1.1 = 0 := not_not.1 fun h => hz ((hUmem z).2 h)
    have hne : ∀ b, q.1 ≠ (‖z.1.2‖ ^ 2, d b 0) := fun b h =>
      q.2 (by rw [h]; positivity) ⟨b, by rw [h]⟩
    choose B O hB hO hqB hO' hdis using fun b => t2_separation (hne b)
    have hlim : ∀ b, footMap d b z.1 = (‖z.1.2‖ ^ 2, d b 0) := fun b => by
      simp [footMap, branch, modelQuad, hz0]
    have hcont : ∀ b, Continuous fun y : ↥tube =>
        footMap d b y.1 := fun b =>
      ((continuous_id.prodMap (hd.isLocalDiffeomorph b).contMDiff.continuous).comp
        ((contDiff_modelQuad _).continuous.prodMk
          (continuous_fst.abs.smul continuous_snd))).comp continuous_subtype_val
    refine ⟨⋂ b, (fun y : ↥tube => footMap d b y.1) ⁻¹' O b,
      Subtype.val ⁻¹' ⋂ b, B b, isOpen_iInter_of_finite fun b => (hO b).preimage (hcont b),
      (isOpen_iInter_of_finite hB).preimage continuous_subtype_val,
      mem_iInter.2 fun b => by rw [mem_preimage, hlim]; exact hO' b, mem_iInter.2 hqB,
      fun y hy hyU hyB => ?_⟩
    have h0 : y.1.1 ≠ 0 := (hUmem y).1 hyU
    rw [hDσ] at hyB
    refine disjoint_left.1 (hdis (decide (0 < y.1.1))) ?_ (mem_iInter.1 hy _)
    have := mem_iInter.1 hyB (decide (0 < y.1.1))
    rwa [hσ y h0] at this
  refine ⟨D, hD, hUmem, fun b z hz => ?_, hT2, ?_⟩
  · rw [hDσ, hσ z (ne_zero_of_mem_half hz), hahalf hz]
  intro z hzU
  have hz := (hUmem z).1 hzU
  rw [hDσ]
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (Manifold.Orientation.restrictOpens_preserves _ _ _) ?_
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _ _).mdifferentiableAt (by simp))
    ((hσd z hz).mdifferentiableAt (by simp))
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (hev z hz).symm
  exact Manifold.Orientation.PreservesAt.comp (ho _ _ (hmem z hz))
    (Manifold.Orientation.restrictOpens_preserves _ _ z)
    ((isLocalDiffeomorphAt_footMap d hd _ hz).mdifferentiableAt (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _ z).mdifferentiableAt (by simp))

end BordismPresentation.Trace

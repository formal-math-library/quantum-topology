import Canon.Bridge.Proofs.SpinModular.Pair.Encircled
import Canon.Bridge.Proofs.SpinModular.Pair.StraightStrand
import Canon.Bridge.Proofs.SpinModular.Pair.Turn
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Framing.Negation
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient

/-!
# A meridian framed along its strand as a circle round a bundle of one strand

Where a positive copy of space meets a coloured graph in the vertical axis, along one strand, the
circle of the copy framed by vertical vectors is a meridian of the strand. It is isotopic, with
the graph, to the flat circle with framing number zero round a bundle of one upward strand of the
same colour.

## Main results

* `Canon.RibbonValue.framingNumber_eq_zero_of_vertical`
* `Canon.RibbonValue.exists_meridian_bundle`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open Skein.Encircled (side side_mul_self)
open CylinderProfile (point flat)

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertical unit vector. -/
private abbrev vert : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The flat circle framed by a vertical vector has framing number zero. -/
theorem framingNumber_eq_zero_of_vertical (o : Bool) (K : SpatialFramedLink)
    (i : Fin K.numComponents) (hK : K.numComponents = 1)
    (hcurve : ∀ j t, K.curve j t = point o (2 * π * t) 0) {c : ℝ} (hc : c ≠ 0)
    (hfield : ∀ j t, K.framing j t = c • vert) : K.framingNumber i = 0 := by
  have hn : ∀ t, (fun _ : ℝ => π / 2) (t + 1) = π / 2 + (0 : ℤ) * (2 * π) := fun t => by simp
  set P := flat (fun _ => π / 2) 0 contDiff_const hn
  set F := P.toLink o
  have hnormal : ∀ t, P.field o t = (-1 : ℝ) • vert := fun t => by
    have hu : deriv P.angle t = 2 * π := by
      show deriv (fun t : ℝ => 2 * π * t) t = _
      simp
    have hw : deriv P.height t = 0 := deriv_const t (0 : ℝ)
    have hq : P.speed t = 2 * π := by
      rw [CylinderProfile.speed, hu, hw]
      simpa using Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * π)
    have hθ : P.turn t = π / 2 := rfl
    ext j
    fin_cases j <;>
      simp [CylinderProfile.field, CylinderProfile.normal, hq, hu, hw, hθ] <;>
      field_simp [Real.pi_ne_zero]
  have hγ : ∀ j, F.curve j = K.curve i := fun j => funext fun t => (hcurve i t).symm
  have hdz : ∀ t, deriv (K.curve i) t 2 = 0 := fun t => by
    have h := ((K.smooth i).differentiable (by simp) t).hasDerivAt
    have hp : HasDerivAt (fun t => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (K.curve i t))
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (deriv (K.curve i) t)) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h
    have h0 : (fun t => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (K.curve i t)) = fun _ => 0 :=
      funext fun t => by simp [hcurve, point]
    rw [h0] at hp
    simpa using hp.unique (hasDerivAt_const t (0 : ℝ))
  have hseg : ∀ a b : ℝ, 0 < a * b → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t r : ℝ,
      (1 - s) • (a • vert) + s • (b • vert) ≠ r • deriv (K.curve i) t := by
    intro a b hab s hs t r he
    have e2 := congrArg (fun x : E3 => x 2) he
    simp [hdz t] at e2
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | h1
      · simp [hb.ne'] at e2
      · nlinarith [mul_pos (sub_pos.2 h1) ha, mul_nonneg hs.1 hb.le]
    · rcases eq_or_lt_of_le hs.2 with rfl | h1
      · simp [hb.ne] at e2
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h1) ha,
          mul_nonpos_of_nonneg_of_nonpos hs.1 hb.le]
  have hfr : ∀ j, IsFraming (K.curve i) (F.framing j) := fun j => hγ j ▸ F.isFraming j
  have hFf : ∀ j, F.framing j = fun _ => (-1 : ℝ) • vert := fun j => funext hnormal
  have hKf : K.framing i = fun _ => c • vert := funext (hfield i)
  have hhom : ∀ j, AreFramingsHomotopic (K.curve i) (K.framing i) (F.framing j) := fun j => by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · refine areFramingsHomotopic_of_segment (K.isFraming i) (hfr j) fun s hs t r => ?_
      rw [hKf, hFf]
      exact hseg c (-1) (by nlinarith) s hs t r
    · have hneg' := (hfr j).homotopic_neg (K.smooth i) (K.periodic i) (K.deriv_ne_zero i)
      refine AreFramingsHomotopic.trans ?_ hneg'.symm
      have hf : IsFraming (K.curve i) fun t => -F.framing j t := by
        obtain ⟨W, -, hW, -, h1⟩ := hneg'
        exact h1 ▸ hW 1
      refine areFramingsHomotopic_of_segment (K.isFraming i) hf fun s hs t r => ?_
      rw [hKf]
      show (1 - s) • (c • vert) + s • -F.framing j t ≠ _
      rw [hFf]
      simpa using hseg c 1 (by linarith) s hs t r
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  let e : Fin K.numComponents ≃ Fin F.numComponents := finCongr hK
  have h := SpatialFramedLink.framingNumber_eq_of_isotopy (F := K) (G := F) e .refl (fun _ => .id)
    (fun j t => by
      rw [Subsingleton.elim j i]
      exact (congrFun (hγ (e i)) t).symm)
    (fun j => by
      rw [Subsingleton.elim j i]
      have hid : (fun t => fderiv ℝ (AmbientIsotopy.refl.toFun 1) (K.curve i t) (K.framing i t)) =
          K.framing i := funext fun t => by
        show fderiv ℝ (fun y : E3 => y) _ _ = _
        simp
      rw [hid]
      show AreFramingsHomotopic (F.curve (e i)) _ _
      rw [hγ]
      exact hhom (e i)) i
  rw [← h]
  exact (CylinderProfile.framingNumber_flat o _ 0 contDiff_const hn _).trans (by cases o <;> simp)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The meridian in standard position.** A circle of a positive copy of space framed by vertical
vectors, round a strand that is the axis of the copy run upwards, is isotopic with its graph to the
flat circle with framing number zero round a bundle of that one strand. -/
theorem exists_meridian_bundle (R : ClosedGraph C) (a : R.1.Strand) (o : Bool)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) {φ : E3 → E3}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain a) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve a (s z))
    (hcurve : ∀ i t, K.curve i t = φ (point o (2 * π * t) 0)) {c : ℝ} (hc : c ≠ 0)
    (hfield : ∀ i t, K.framing i t = fderiv ℝ φ (point o (2 * π * t) 0) (c • vert))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ (R' : ClosedGraph C) (K' : SpatialFramedLink)
      (hd' : Disjoint K'.toFramedLink.image R'.1.image),
      K'.numComponents = 1 ∧ R'.1.IsDiscBundle 2 [(R.1.strandColour a, true)] ∧
      (∀ i, K'.framingNumber i = 0) ∧
      (∀ i t, K'.curve i t = !₂[cos (2 * π * t), side o * sin (2 * π * t), 0]) ∧
      R.IsIsotopic R' ∧
      ∀ V : C, (withLoops R K.toFramedLink (fun _ => V) hd).IsIsotopic
        (withLoops R' K'.toFramedLink (fun _ => V) hd') := by
  set B : Set E3 := Metric.closedBall 0 4
  set p : ℝ → E3 := fun t => point o (2 * π * t) 0
  have hp : ∀ t, ‖p t‖ = 1 := fun t => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp [p, point, mul_pow, show side o ^ 2 = 1 by rw [sq, side_mul_self]]
  have hpn : ∀ t, ¬(p t 0 = 0 ∧ p t 1 = 0) := fun t h => by
    have hs' : side o ≠ 0 := fun h0 => by simpa [h0] using side_mul_self o
    simp [p, point, hs'] at h
    simpa [h.1, h.2] using sin_sq_add_cos_sq (2 * π * t)
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id
    (Skein.isPositiveEmbedding_of_isOrientationPreserving (fun x => (hφ x).contMDiffAt) hinj ho)
    (isCompact_closedBall (0 : E3) 4)
  set R₁ := moved R ψ
  set K' := K.stage ψ 1
  have hB : ∀ t, p t ∈ B := fun t => mem_closedBall_zero_iff.2 (by rw [hp]; norm_num)
  have hcirc : ∀ i t, K'.curve i t = p t := fun i t => by
    change Fin K.numComponents at i
    show ψ.toFun 1 (K.curve i t) = _
    rw [hcurve]
    exact hψ _ (hB t)
  have hframe : ∀ i t, K'.framing i t = c • vert := fun i t => by
    change Fin K.numComponents at i
    show fderiv ℝ (ψ.toFun 1) (K.curve i t) (K.framing i t) = _
    rw [hfield, hcurve]
    have hev : ψ.toFun 1 ∘ φ =ᶠ[𝓝 (p t)] id :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, hp]; norm_num : p t ∈ Metric.ball (0 : E3) 4))
        fun x hx => hψ x (Metric.ball_subset_closedBall hx)
    have hd₁ : DifferentiableAt ℝ φ (p t) :=
      ((hφ _).mdifferentiableAt (by simp)).differentiableAt
    have hcomp := fderiv_comp (p t) ((ψ.smooth_at 1).differentiable (by simp) (φ (p t))) hd₁
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact (congrFun (congrArg DFunLike.coe hcomp) (c • vert)).symm
  have hiR : R.IsIsotopic R₁ := isIsotopic_moved R ψ
  have haxis' : ∀ x ∈ B, x ∈ R₁.1.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x hx => by
    rw [image_moved, ← haxis x]
    conv_lhs => rw [← hψ x hx, (ψ.injective_at 1).mem_set_image]
  have hd₁ : Disjoint K'.toFramedLink.image R₁.1.image := by
    rw [K'.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx hxR => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [hcirc] at hxR
    exact hpn t ((haxis' _ (hB t)).1 hxR)
  have hloops : ∀ V : C, (withLoops R K.toFramedLink (fun _ => V) hd).IsIsotopic
      (withLoops R₁ K'.toFramedLink (fun _ => V) hd₁) := fun V =>
    withLoops_isIsotopic_of_motion K K' (Equiv.refl _) ψ
      (fun i => ⟨.id, fun _ => rfl, (K'.isFraming i).homotopic_refl⟩)
      (isCarriedBy_moved R ψ) (fun _ => V) hd hd₁
  have hcol₁ : R₁.1.strandColour a = R.1.strandColour a := by rcases a with i | i <;> rfl
  have hnorm : ∀ z : ℝ, ‖(!₂[0, 0, z] : E3)‖ = |z| := fun z => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs]
  have hrun₁ : ∀ z, |z| ≤ (4 : ℝ) → R₁.1.curve a (s z) = !₂[0, 0, z] := fun z hz => by
    refine (R.1.curve_map (ψ.smooth_at 1).contMDiff (ψ.injective_at 1)
      (injective_mfderiv_end ψ) a (s z)).trans ?_
    rw [← hrun z]
    exact hψ _ (mem_closedBall_zero_iff.2 ((hnorm z).trans_le hz))
  obtain ⟨R', a', him, hcol, hcoupon, hstrand, hcar, hunion⟩ :=
    exists_straight_strand R₁ a (a := 3) (ρ := 4) (by norm_num) (by norm_num)
      (fun x hx hxR => (haxis' x (mem_closedBall_zero_iff.2 hx)).1 hxR) hs hsc
      (fun z => by rcases a with i | i <;> exact hsd z) hrun₁
  have hd' : Disjoint K'.toFramedLink.image R'.1.image := by rw [him]; exact hd₁
  have hcyl : ∀ x ∈ bundleCylinder 2, ‖x‖ ≤ 3 := fun x hx => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := sq_le_sq' (abs_le.1 hx.2).1 (abs_le.1 hx.2).2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hx.1]
  have hlane : ∀ j : Fin [(R.1.strandColour a, true)].length,
      Skein.lanePlace [(R.1.strandColour a, true)].length j = 0 := fun j => by
    simp [Skein.lanePlace]
    norm_num
  refine ⟨R', K', hd', hK, ⟨one_lt_two, fun d q hq hqC => ?_, fun a₂ u hu huC => ?_,
    fun j z hz => ?_⟩, fun i => framingNumber_eq_zero_of_vertical o K' i hK hcirc hc hframe,
    fun i t => (hcirc i t).trans rfl, hiR.trans _ _ _ (isIsotopic_of_isCarriedBy_motion .refl hcar),
    fun V => ?_⟩
  · exact absurd (hcyl _ hqC) (not_le.2 (hcoupon d q hq))
  · obtain ⟨rfl, ⟨z, hz⟩, -, ⟨v, hv, hvel⟩, hband⟩ := hstrand a₂ u hu (hcyl _ huC)
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, ?_, hcol.trans hcol₁, v, -1, by linarith, hv, hvel, hband⟩
    · rw [hlane, hz]; simp
    · rw [hz]; simp
  · have hz2 : |z| ≤ 2 := abs_le.2 hz
    have hx : (!₂[0, 0, z] : E3) ∈ R'.1.image := by
      rw [him]
      exact (haxis' _ (mem_closedBall_zero_iff.2 ((hnorm z).trans_le (by linarith)))).2
        ⟨by simp, by simp⟩
    rw [hlane]
    rcases hx with hx | hx
    · obtain ⟨a₂, u, hu, hau⟩ := mem_iUnion.1 hx
      exact ⟨a₂, u, hu, hau⟩
    · obtain ⟨d, q, hq, hdq⟩ := mem_iUnion.1 hx
      have := hcoupon d q hq
      rw [hdq, hnorm] at this
      linarith
  · -- the loops come first in the union
    set L : ClosedGraph C := K'.toFramedLink.toRibbonGraph fun _ => V
    have hL : L.1.image = K'.toFramedLink.image := FramedLink.image_toRibbonGraph _ _
    have h₁ : Disjoint R₁.1.image L.1.image := hL.symm ▸ hd₁.symm
    have h₂ : Disjoint R'.1.image L.1.image := hL.symm ▸ hd'.symm
    have first : ClosedEmbeddedRibbonGraph.IsIsotopic
        (withLoops R₁ K'.toFramedLink (fun _ => V) hd₁) (R₁.union L h₁) :=
      .rel _ _ (.of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm L.1 R₁.1 h₁.symm))
    have last : ClosedEmbeddedRibbonGraph.IsIsotopic (R'.union L h₂)
        (withLoops R' K'.toFramedLink (fun _ => V) hd') :=
      .rel _ _ (.of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm R'.1 L.1 h₂))
    exact (hloops V).trans _ _ _ (first.trans _ _ _ ((hunion L h₁ h₂).trans _ _ _ last))

end Canon.RibbonValue

end

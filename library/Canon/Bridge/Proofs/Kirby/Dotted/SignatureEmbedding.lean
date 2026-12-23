/-
The open handlebody of a copy of a hollowed trace.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.HollowCopy
import Canon.Bridge.Proofs.Kirby.OpenHandlebody.Basic
import Canon.Lemmas.Knot.TubeShrink
import Canon.Models.InvarianceOfDomain.Final

/-!
# The open handlebody of a copy of a hollowed trace

Let a manifold contain a closed copy of a trace hollowed along flat discs, and let a map carry the
dotted ball of a framed link onto the interior of the hollow ball, fixing the attaching regions.
Then the copy contains the interior of the handlebody of the framed link, openly embedded: the
ball goes by this map, and a handle by the smaller handle `D² × ball z₀ (1/4)` continued by the
radial collar.

## Main definitions

* `Kirby.IsStraightened`: the hypotheses on the framed link and on the map of its dotted ball.
* `Kirby.extendedHandle`: a handle continued by its collar.

## Main results

* `Kirby.IsStraightened.isOpenHandlebodyEmbedding`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

open Canon.Link (collarRadius)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The plane shrunk onto the open disc of radius `1 / 4` about `z₀`. -/
def shiftShrink (z₀ z : ℂ) : ℂ := z₀ + Knot.radialShrink 16 z

/-- The shrunk plane is within `1 / 4` of the centre. -/
theorem norm_shiftShrink_sub_lt (z₀ z : ℂ) : ‖shiftShrink z₀ z - z₀‖ < 1 / 4 := by
  have h := Knot.mul_normSq_radialShrink_lt (s := 16) (by norm_num) z
  rw [Complex.normSq_eq_norm_sq] at h
  rw [shiftShrink, add_sub_cancel_left]
  nlinarith [norm_nonneg (Knot.radialShrink 16 z)]

/-- The shrunk plane is in the open unit disc. -/
theorem norm_shiftShrink_lt {z₀ : ℂ} (hz : ‖z₀‖ ≤ 1 / 2) (z : ℂ) : ‖shiftShrink z₀ z‖ < 1 := by
  have := norm_le_insert' (shiftShrink z₀ z) z₀
  linarith [norm_shiftShrink_sub_lt z₀ z]

/-- The shrinking is continuous. -/
theorem continuous_shiftShrink (z₀ : ℂ) : Continuous (shiftShrink z₀) :=
  continuous_const.add (Knot.contDiff_radialShrink (g := fun _ : ℂ => (16 : ℝ)) contDiff_const
    contDiff_id fun _ => by norm_num).continuous

/-- The shrinking is injective. -/
theorem shiftShrink_injective (z₀ : ℂ) : Function.Injective (shiftShrink z₀) := fun _ _ e =>
  Knot.radialShrink_injective (by norm_num) (add_left_cancel e)

/-- The shrunk plane is the whole open disc. -/
theorem exists_shiftShrink_eq {z₀ w : ℂ} (hw : ‖w - z₀‖ < 1 / 4) :
    ∃ z, shiftShrink z₀ z = w := by
  refine ⟨Knot.radialGrow 16 (w - z₀), ?_⟩
  have hn : 16 * Complex.normSq (w - z₀) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w - z₀)]
  have h1 : 0 < 1 - 16 * Complex.normSq (w - z₀) := by linarith
  have h2 : 1 + 16 * Complex.normSq (Knot.radialGrow 16 (w - z₀)) =
      (1 - 16 * Complex.normSq (w - z₀))⁻¹ := by
    rw [Knot.radialGrow, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
      inv_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [shiftShrink, Knot.radialShrink, h2, Real.sqrt_inv, inv_inv, Knot.radialGrow, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul, add_sub_cancel]

variable {m : ℕ} {W : Type} [TopologicalSpace W]

/-- The handle of radius one continued by the radial collar of its attaching map. -/
def extendedHandle (t : Circle × closedBall (0 : ℂ) 1 → S3) (ψ : E4 → W) (η : ℂ × ℂ → W)
    {z₀ : ℂ} (hz : ‖z₀‖ ≤ 1 / 2) (q : ℂ × ℂ) : W :=
  if ‖q.1‖ ≤ 1 then η (q.1, shiftShrink z₀ q.2)
  else ψ (collarRadius ‖q.1‖ • (t (Circle.exp (Complex.arg q.1),
    ⟨shiftShrink z₀ q.2, mem_closedBall_zero_iff.2 (norm_shiftShrink_lt hz q.2).le⟩)).1)

/-- The attaching maps `t` belong to the components without dots of the framed link `F`, its tubes
being their restrictions to the discs of radius `1 / 4` about `z₀`, and the map `H` carries the
dotted ball of `F` bijectively and continuously onto the interior of the hollow ball, fixing the
attaching regions. -/
structure IsStraightened (t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3) (S : Set ℂ) (ε : ℝ)
    (F : Canon.SpatialFramedLink) (SF : Finset (Fin F.numComponents))
    (τ : Fin F.numComponents → ℝ × ℂ → E3) (Δ : Fin F.numComponents → ℂ → E3)
    (k : {i // i ∉ SF} ≃ Fin m) {z₀ : ℂ} (hz : ‖z₀‖ ≤ 1 / 2) (H : E4 → E4) : Prop where
  tubes : F.toLink.HasTubeFramings τ F.framingNumber
  discs : F.toLink.IsSpanningDiscs SF Δ
  tube_eq : ∀ (i : {i // i ∉ SF}) (s : ℝ) (z : ℂ), (Canon.toSphereThree (τ i (s, z))).1 =
    (t (k i) (Circle.exp (2 * Real.pi * s),
      ⟨shiftShrink z₀ z, mem_closedBall_zero_iff.2 (norm_shiftShrink_lt hz z).le⟩)).1
  bijOn : BijOn H (F.toLink.dottedBall SF Δ) (interior (hollowBall S ε))
  continuousOn : ContinuousOn H (F.toLink.dottedBall SF Δ ∪ ⋃ j, range fun p => (t j p).1)
  fixes : ∀ j p, H (t j p).1 = (t j p).1

variable {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {S : Set ℂ} {ε : ℝ}
  {F : Canon.SpatialFramedLink} {SF : Finset (Fin F.numComponents)}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {Δ : Fin F.numComponents → ℂ → E3}
  {k : {i // i ∉ SF} ≃ Fin m} {z₀ : ℂ} {hz : ‖z₀‖ ≤ 1 / 2} {H : E4 → E4}
  {φ : Trace.hollow t S ε → W} {g : E4 → W} {η : Fin m → ℂ × ℂ → W}

namespace IsStraightened

/-- The collar of a handle is in the dotted ball. -/
theorem smul_mem (hF : IsStraightened t S ε F SF τ Δ k hz H) (i : {i // i ∉ SF}) (a z : ℂ)
    {r : ℝ} (hr : 1 < r) :
    collarRadius r • (t (k i) (Circle.exp (Complex.arg a),
        ⟨shiftShrink z₀ z, mem_closedBall_zero_iff.2 (norm_shiftShrink_lt hz z).le⟩)).1 ∈
      F.toLink.dottedBall SF Δ := by
  rw [← mul_div_cancel₀ (Complex.arg a) (mul_ne_zero two_ne_zero Real.pi_ne_zero),
    ← hF.tube_eq i (Complex.arg a / (2 * Real.pi)) z]
  have hs := Canon.Link.collarRadius_mem hr
  refine ⟨?_, fun hp => disjoint_left.1 (hF.tubes.1.disjoint_pushedDiscs_tubeCone ‖z‖) hp
    ⟨i, i.2, _, z, le_rfl, _, Ioo_subset_Icc_self hs, rfl⟩⟩
  rw [mem_ball_zero_iff, Canon.Link.norm_smul_toSphereThree (Canon.Link.collarRadius_nonneg _)]
  exact hs.2

/-- The composite map of the ball is continuous on the dotted ball and the attaching regions. -/
theorem continuousOn_comp (hF : IsStraightened t S ε F SF τ Δ k hz H)
    (hc : IsHollowCopy t S ε φ g η) :
    ContinuousOn (g ∘ H) (F.toLink.dottedBall SF Δ ∪ ⋃ j, range fun p => (t j p).1) := by
  refine hc.continuousOn_ball.comp hF.continuousOn ?_
  rintro x (hx | hx)
  · exact interior_subset (hF.bijOn.mapsTo hx)
  · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
    rw [hF.fixes]
    exact hc.attach_mem j p

/-- The composite map of the ball is injective on the dotted ball. -/
theorem injOn_comp (hF : IsStraightened t S ε F SF τ Δ k hz H) (hc : IsHollowCopy t S ε φ g η) :
    InjOn (g ∘ H) (F.toLink.dottedBall SF Δ) :=
  hc.injOn_ball.comp hF.bijOn.injOn fun _ hx => interior_subset (hF.bijOn.mapsTo hx)

/-- A continued handle is continuous. -/
theorem continuous_extendedHandle (hF : IsStraightened t S ε F SF τ Δ k hz H)
    (hc : IsHollowCopy t S ε φ g η) (i : {i // i ∉ SF}) :
    Continuous (extendedHandle (t (k i)) (g ∘ H) (η (k i)) hz) := by
  have hb : ∀ z, shiftShrink z₀ z ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (norm_shiftShrink_lt hz z).le
  have he : ContinuousOn (fun q : ℂ × ℂ => Circle.exp (Complex.arg q.1))
      {q | 1 ≤ ‖q.1‖} := by
    refine continuousOn_iff_continuous_domRestrict.2
      (Topology.IsInducing.subtypeVal.continuous_iff.2
      ((((Complex.continuous_ofReal.comp continuous_norm).comp
        (continuous_fst.comp continuous_subtype_val)).inv₀ fun q => ?_).mul
          (continuous_fst.comp continuous_subtype_val) |>.congr fun q => ?_))
    · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (show 1 ≤ ‖q.1.1‖ from q.2)).ne'
    · show ((‖q.1.1‖ : ℝ) : ℂ)⁻¹ * q.1.1 = (Circle.exp (Complex.arg q.1.1) : ℂ)
      rw [Circle.coe_exp]
      rw [inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.2
        (lt_of_lt_of_le one_pos (show 1 ≤ ‖q.1.1‖ from q.2)).ne'),
        Complex.norm_mul_exp_arg_mul_I]
  have hu : ContinuousOn (fun q : ℂ × ℂ => (t (k i) (Circle.exp (Complex.arg q.1),
      ⟨shiftShrink z₀ q.2, hb q.2⟩)).1) {q | 1 ≤ ‖q.1‖} :=
    continuous_subtype_val.comp_continuousOn ((hc.continuous_attach (k i)).comp_continuousOn
      (he.prodMk (((continuous_shiftShrink z₀).comp continuous_snd).subtype_mk fun q =>
        hb q.2).continuousOn))
  have hr : ContinuousOn (fun q : ℂ × ℂ => collarRadius ‖q.1‖) {q | 1 ≤ ‖q.1‖} :=
    ((((continuous_fst.norm.continuousOn (s := {q : ℂ × ℂ | 1 ≤ ‖q.1‖})).pow 2).inv₀
      fun q hq => pow_ne_zero 2 (lt_of_lt_of_le one_pos hq).ne').const_add 1
        |>.div_const 2).sqrt
  refine continuous_if_le continuous_fst.norm continuous_const
    ((hc.continuousOn_handle (k i)).comp (continuous_fst.prodMk
      ((continuous_shiftShrink z₀).comp continuous_snd)).continuousOn
        fun q hq => ⟨mem_closedBall_zero_iff.2 hq, hb q.2⟩)
    ((hF.continuousOn_comp hc).comp (hr.smul hu) fun q hq => ?_) fun q hq => ?_
  · rcases eq_or_lt_of_le (show 1 ≤ ‖q.1‖ from hq) with h1 | h1
    · refine Or.inr (mem_iUnion.2
        ⟨k i, (Circle.exp (Complex.arg q.1), ⟨shiftShrink z₀ q.2, hb q.2⟩), ?_⟩)
      show _ = collarRadius ‖q.1‖ • _
      rw [← h1, Canon.Link.collarRadius_one, one_smul]
    · exact Or.inl (hF.smul_mem i q.1 q.2 h1)
  · show η (k i) _ = g (H (collarRadius ‖q.1‖ • _))
    rw [hq, Canon.Link.collarRadius_one, one_smul, hF.fixes]
    refine ((hc.ball_eq_handle (hc.attach_mem _ _) (q := (q.1, shiftShrink z₀ q.2))
      ⟨mem_closedBall_zero_iff.2 hq.le, hb q.2⟩).2 ⟨hq, ?_⟩).symm
    congr 3
    refine Subtype.ext ?_
    show (Circle.exp (Complex.arg q.1) : ℂ) = q.1
    rw [Circle.coe_exp]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I q.1, hq, Complex.ofReal_one, one_mul]

/-- The part of a handle over the disc is off the image of the ball. -/
theorem core_notMem (hF : IsStraightened t S ε F SF τ Δ k hz H) (hc : IsHollowCopy t S ε φ g η)
    (i : {i // i ∉ SF}) {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1) :
    η (k i) (p.1, shiftShrink z₀ p.2) ∉ (g ∘ H) '' F.toLink.dottedBall SF Δ := by
  rintro ⟨x, hx, e⟩
  obtain ⟨_, he⟩ := (hc.ball_eq_handle (interior_subset (hF.bijOn.mapsTo hx))
    (q := (p.1, shiftShrink z₀ p.2)) ⟨mem_closedBall_zero_iff.2 hp,
      mem_closedBall_zero_iff.2 (norm_shiftShrink_lt hz p.2).le⟩).1 e
  have h1 := mem_ball_zero_iff.1 (interior_hollowBall_subset_ball _ _ (hF.bijOn.mapsTo hx))
  rw [he, mem_sphere_zero_iff_norm.1 (t (k i) _).2] at h1
  exact lt_irrefl _ h1

/-- The continued handles are jointly injective. -/
theorem extendedHandle_eq (hF : IsStraightened t S ε F SF τ Δ k hz H)
    (hc : IsHollowCopy t S ε φ g η) {i j : {i // i ∉ SF}} {p q : ℂ × ℂ}
    (e : extendedHandle (t (k i)) (g ∘ H) (η (k i)) hz p =
      extendedHandle (t (k j)) (g ∘ H) (η (k j)) hz q) : i = j ∧ p = q := by
  have hb : ∀ z, shiftShrink z₀ z ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (norm_shiftShrink_lt hz z).le
  simp only [extendedHandle] at e
  split_ifs at e with hp hq hq
  · obtain ⟨h1, h2⟩ := hc.handle_eq (p := (p.1, shiftShrink z₀ p.2))
      (q := (q.1, shiftShrink z₀ q.2)) ⟨mem_closedBall_zero_iff.2 hp, hb _⟩
      ⟨mem_closedBall_zero_iff.2 hq, hb _⟩ e
    simp only [Prod.mk.injEq] at h2
    exact ⟨k.injective h1, Prod.ext h2.1 (shiftShrink_injective z₀ h2.2)⟩
  · exact absurd ⟨_, hF.smul_mem j q.1 q.2 (not_le.1 hq), e.symm⟩ (hF.core_notMem hc i hp)
  · exact absurd ⟨_, hF.smul_mem i p.1 p.2 (not_le.1 hp), e⟩ (hF.core_notMem hc j hq)
  · rw [not_le] at hp hq
    have h := hF.injOn_comp hc (hF.smul_mem i p.1 p.2 hp) (hF.smul_mem j q.1 q.2 hq) e
    have hn := congrArg norm h
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 (t (k i) _).2,
      mem_sphere_zero_iff_norm.1 (t (k j) _).2, mul_one, mul_one,
      Real.norm_of_nonneg (Canon.Link.collarRadius_nonneg _),
      Real.norm_of_nonneg (Canon.Link.collarRadius_nonneg _)] at hn
    have hpq : ‖p.1‖ = ‖q.1‖ := le_antisymm
      ((Canon.Link.collarRadius_le_iff (by linarith) (by linarith)).1 hn.ge)
      ((Canon.Link.collarRadius_le_iff (by linarith) (by linarith)).1 hn.le)
    rw [hn] at h
    obtain ⟨h1, h2⟩ := hc.attach_injective _ _ _ _ (Subtype.ext (smul_right_injective E4
      (lt_trans (by positivity) (Canon.Link.collarRadius_mem hq).1).ne' h))
    simp only [Prod.ext_iff, Subtype.ext_iff] at h2
    refine ⟨k.injective h1, Prod.ext ?_ (shiftShrink_injective z₀ h2.2)⟩
    have h3 : Complex.exp (Complex.arg p.1 * Complex.I) =
        Complex.exp (Complex.arg q.1 * Complex.I) := by
      simpa only [Circle.coe_exp] using congrArg Subtype.val h2.1
    rw [← Complex.norm_mul_exp_arg_mul_I p.1, h3, hpq, Complex.norm_mul_exp_arg_mul_I]

omit [TopologicalSpace W] in
/-- The ball and the continued handles cover the interior of the hollow ball and the narrowed
handles. -/
theorem image_union_range_eq (hF : IsStraightened t S ε F SF τ Δ k hz H) (g : E4 → W)
    (η : Fin m → ℂ × ℂ → W) :
    (g ∘ H) '' F.toLink.dottedBall SF Δ ∪
        (⋃ i, range (extendedHandle (t (k i)) (g ∘ H) (η (k i)) hz)) =
      g '' interior (hollowBall S ε) ∪
        ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ (1 / 4)) := by
  rw [image_comp, hF.bijOn.image_eq]
  refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun i => ?_))
    (union_subset subset_union_left (iUnion_subset fun j => ?_))
  · rintro _ ⟨q, rfl⟩
    by_cases hq : ‖q.1‖ ≤ 1
    · exact Or.inr (mem_iUnion.2 ⟨k i, (q.1, shiftShrink z₀ q.2),
        ⟨mem_closedBall_zero_iff.2 hq, mem_ball_iff_norm.2 (norm_shiftShrink_sub_lt z₀ q.2)⟩,
        (if_pos hq).symm⟩)
    · refine Or.inl ⟨_, hF.bijOn.mapsTo (hF.smul_mem i q.1 q.2 (not_le.1 hq)), (if_neg hq).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz'⟩ := exists_shiftShrink_eq (mem_ball_iff_norm.1 hq.2)
    refine Or.inr (mem_iUnion.2 ⟨k.symm j, (q.1, z), ?_⟩)
    rw [extendedHandle, if_pos (mem_closedBall_zero_iff.1 hq.1), hz', k.apply_symm_apply]

variable [ChartedSpace E4 W]

/-- The continued handles and the composite map of the ball openly embed the handlebody. -/
theorem isOpenHandlebodyEmbedding (hF : IsStraightened t S ε F SF τ Δ k hz H)
    (hc : IsHollowCopy t S ε φ g η) :
    F.IsOpenHandlebodyEmbedding SF τ Δ (g ∘ H)
      fun i => extendedHandle (t (k i)) (g ∘ H) (η (k i)) hz := by
  have hd := Canon.Link.isOpen_dottedBall hF.discs
  refine ⟨hF.tubes, hF.discs, ?_, fun i => ?_, fun i s z r hr => ?_,
    fun i j p q e => hF.extendedHandle_eq hc e, fun i p hp => ?_⟩
  · have hcb := (hF.continuousOn_comp hc).mono subset_union_left
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hcb)
      (fun x y e => Subtype.ext (hF.injOn_comp hc x.2 y.2 e)) fun U hU => ?_
    rw [show (fun x : ↥(F.toLink.dottedBall SF Δ) => (g ∘ H) x) '' U =
      (g ∘ H) '' (Subtype.val '' U) from (image_image _ _ U).symm]
    exact InvarianceOfDomain.isOpen_image_of_charted (E := E4) (F := E4) rfl
      (hd.isOpenMap_subtype_val U hU) (hcb.mono (Subtype.coe_image_subset _ U))
      ((hF.injOn_comp hc).mono (Subtype.coe_image_subset _ U))
  · have hinj : Function.Injective (extendedHandle (t (k i)) (g ∘ H) (η (k i)) hz) :=
      fun p q e => (hF.extendedHandle_eq hc e).2
    exact .of_continuous_injective_isOpenMap (hF.continuous_extendedHandle hc i) hinj
      (InvarianceOfDomain.isOpenMap_of_charted (E := ℂ × ℂ) (F := E4)
        (by simp [Complex.finrank_real_complex]) (hF.continuous_extendedHandle hc i) hinj)
  · have hn : ‖((r : ℂ) * Canon.unitPoint s, z).1‖ = r := by
      rw [show ((r : ℂ) * Canon.unitPoint s, z).1 = (r : ℂ) * Canon.unitPoint s from rfl,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Canon.unitPoint,
        Circle.norm_coe, mul_one]
    have he : Circle.exp (Complex.arg ((r : ℂ) * Canon.unitPoint s)) =
        Circle.exp (2 * Real.pi * s) := by
      rw [Complex.arg_real_mul _ (zero_lt_one.trans hr), Canon.unitPoint, Circle.exp_arg]
    simp only [extendedHandle, hn, not_le.2 hr, if_false]
    rw [hF.tube_eq i s z, he]
  · show extendedHandle _ _ _ hz p ∉ _
    simp only [extendedHandle, hp, if_true]
    exact hF.core_notMem hc i hp

end IsStraightened

end Kirby

end

/-
The compactness and the monodromy of the end of the gadget with a ball centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Ball
import Canon.Lemmas.CassonGordon.Gadget.End.Loops

/-!
# The end of the gadget with a ball centre, as a covering of the pretzel cover

If balls of the centre are compact up to bounded parts of the arms, what is below a height of the
end is compact off balls round the origins of the legs, so the section of the end is a compact
manifold covering the glued space regularly.  Along the loop round the centre of the `i`-th disc
the monodromy is the value of the character of the leg at minus the power, along the fibre it is
the primitive root `exp (2 π i / n)`.

## Main results

* `CassonGordon.BallEndData.isCompact_rest`, `CassonGordon.BallEndData.compactSpace_section`.
* `CassonGordon.BallEndData.monodromy_centreLoop`, `CassonGordon.BallEndData.monodromy_fibreLoop`.
-/

open Set Function Topology Manifold
open Knot.CassonGordon.SquareSurface Knot.PretzelCover
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

namespace BallEndData

open BallCentre

variable {n : ℕ} [NeZero n] {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}
  {L : Fin 3 → Leg (rootsOfUnity n ℂ)} {K : Centre L BallCentre} (E : BallEndData σ p K)
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W]
  [ContinuousConstSMul (rootsOfUnity n ℂ) W] [Nonempty W] [Nonempty (space σ p)]
  (Γ : Gadget K W)
  (hcover : ∀ R : ℝ, ∃ Kc : Set BallCentre, IsCompact Kc ∧
    {x : BallCentre | ballRadius (ballPos (x : EuclideanSpace ℝ (Fin 4))) ≤ R} ⊆
      Kc ∪ ⋃ i, K.arm i '' (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ 2}))

/-- The balls of radius `δ` round the origins of the legs. -/
def tips (δ : ℝ) (i : Fin 3) : Set (L i).Plane :=
  {v | ‖(v : EuclideanSpace ℝ (Fin 4))‖ < δ}

omit [NeZero n] in
/-- The tips are open. -/
theorem isOpen_tips (δ : ℝ) (i : Fin 3) : IsOpen (tips (L := L) δ i) :=
  isOpen_lt continuous_subtype_val.norm continuous_const

omit [Nonempty (space σ p)] in
/-- The primitive root rotates by `2 π / n`. -/
theorem exists_twist_eq (n : ℕ) [NeZero n] :
    ∃ ζ : rootsOfUnity n ℂ, twist ζ = Circle.exp (2 * Real.pi / n) :=
  ⟨rootsOfUnity.mkOfPowEq (Circle.exp (2 * Real.pi / n) : ℂ) (by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), Circle.exp_two_pi, Circle.coe_one]),
    Circle.ext rfl⟩

include hσ hσ1 E hcover

omit [T2Space W] in
/-- **What is below a height is compact**, off small tips. -/
theorem isCompact_rest (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact ((E.endMaps hσ hσ1).endEmbedding Γ '' (univ ×ˢ Ioi t) ∪
      ⋃ i, ⋃ g : rootsOfUnity n ℂ,
        (fun v => Γ.leg i (inducedClass (L i).char g v)) '' tips δ i)ᶜ := by
  set T := ballLevel + Real.exp t
  have hT : ballLevel ≤ T := by linarith [Real.exp_pos t]
  have hhigh : ∀ {r : ℝ}, T < r → ballLevel < r ∧ t < Real.log (r - ballLevel) := fun {r} hr => by
    have h1 : ballLevel < r := hT.trans_lt hr
    exact ⟨h1, (Real.lt_log_iff_exp_lt (sub_pos.2 h1)).2 (by linarith)⟩
  obtain ⟨Kc, hKc, hsub⟩ := hcover T
  let K₁ : ∀ i, Set (L i).Plane := fun i => {v | ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ ≤ 2 ∧
    ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ≤ T ∧ δ ≤ ‖(v : EuclideanSpace ℝ (Fin 4))‖}
  have hK₁ : ∀ i, IsCompact (K₁ i) := fun i => by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    have himg : Subtype.val '' K₁ i =
        {v : EuclideanSpace ℝ (Fin 4) | ‖Leg.fst v‖ ≤ 2 ∧ ‖Leg.snd v‖ ≤ T ∧ δ ≤ ‖v‖} := by
      ext v
      refine ⟨?_, fun hv => ⟨⟨v, Or.inl fun h => ?_⟩, hv, rfl⟩⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · obtain ⟨-, -, h3⟩ := hv
        rw [h, norm_zero] at h3
        linarith
    refine (congrArg IsCompact himg).mpr ?_
    refine (((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) T)).image
      pairEquiv.continuous).of_isClosed_subset ?_ fun v hv =>
        ⟨(Leg.fst v, Leg.snd v), ⟨by simpa using hv.1, by simpa using hv.2.1⟩,
          Leg.pairEquiv_fst_snd v⟩
    simp only [Set.ofPred_and]
    exact (isClosed_le Leg.contDiff_fst.continuous.norm continuous_const).inter
      ((isClosed_le Leg.contDiff_snd.continuous.norm continuous_const).inter
        (isClosed_le continuous_const continuous_norm))
  refine (E.endMaps hσ hσ1).isCompact_rest Γ t (tips δ) (isOpen_tips δ) Kc hKc K₁ hK₁
    (fun z => ?_) fun i v => ?_
  · rcases le_or_gt (ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4)))) T with hz | hz
    · rcases hsub hz with h | h
      · exact Or.inl h
      · obtain ⟨i, v, ⟨hv, hv2⟩, rfl⟩ := mem_iUnion.1 h
        refine Or.inr (Or.inr ⟨i, 1, ⟨v, (L i).mem_points_of_mem_region hv⟩, hv,
          one_smul _ _, ?_⟩)
        rcases lt_or_ge ‖v‖ δ with hd | hd
        · exact Or.inr hd
        · exact Or.inl ⟨hv2, not_lt.1 fun h' =>
            (not_lt.2 hz) ((E.lt_ballRadius_arm_iff hσ hσ1 i hv hT).2 h'), hd⟩
    · exact Or.inr (Or.inl (hhigh hz))
  · rcases le_or_gt ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ T with h | h
    · rcases le_or_gt ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ 2 with h2 | h2
      · rcases lt_or_ge ‖(v : EuclideanSpace ℝ (Fin 4))‖ δ with hd | hd
        · exact Or.inr (Or.inl hd)
        · exact Or.inl ⟨h2, h, hd⟩
      · have hr : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region := by
          rw [Leg.mem_region]; linarith
        have hle := not_lt.1 fun h' =>
          (not_lt.2 h) ((E.lt_ballRadius_arm_iff hσ hσ1 i hr hT).1 h')
        refine Or.inr (Or.inr (Or.inr ⟨hr, (hsub hle).resolve_right fun h' => ?_⟩))
        obtain ⟨j, w, ⟨hw, hw2⟩, hwe⟩ := mem_iUnion.1 h'
        obtain ⟨rfl, g, -, hg⟩ := K.exists_rot_of_smul_arm_eq 1 j i w hw _ hr
          ((one_smul _ _).trans hwe)
        rw [← hg, Leg.fst_rot, norm_mul, Circle.norm_coe, one_mul] at h2
        exact absurd (show ‖Leg.fst w‖ ≤ 2 from hw2) (not_le.2 h2)
    · exact Or.inr (Or.inr (Or.inl (hhigh h)))

omit [T2Space W] in
/-- **The section is compact.** -/
theorem compactSpace_section : CompactSpace ((E.endMaps hσ hσ1).Section Γ) :=
  (E.endMaps hσ hσ1).compactSpace_section Γ (tips 1)
    (fun _ v (hv : ‖(v : EuclideanSpace ℝ (Fin 4))‖ < 1) hmem => by
      have h1 : ballLevel < ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ := hmem
      linarith [Leg.norm_snd_le (v : EuclideanSpace ℝ (Fin 4)), one_le_ballLevel])
    (E.isCompact_rest hσ hσ1 Γ hcover 0 one_pos)

/-- **The monodromy round a centre** is the value of the character at minus the power. -/
theorem monodromy_centreLoop (i : Fin 3)
    (lift : C(unitInterval, (E.endMaps hσ hσ1).Section Γ))
    (hlift : ∀ r : unitInterval, (E.endMaps hσ hσ1).sectionProj Γ (lift r) =
      centreLoop hσ hσ1 p i (Circle.exp (2 * Real.pi * r))) :
    lift 1 =
      (L i).char (Multiplicative.ofAdd ((-E.power i : ℤ) : ZMod (L i).order)) • lift 0 := by
  have := E.compactSpace_section hσ hσ1 Γ hcover
  have h := (E.endMaps hσ hσ1).monodromy_centreLoop hσ hσ1 Γ i ballLevel_pos.le
    (c := (E.sign i : ℤ) * E.power i) (εa := -E.sign i) (εb := -E.sign i) (E.mul_weight i) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) lift hlift
  have he : (E.sign i : ℤ) * E.power i * ((-E.sign i : ℤˣ) : ℤ) = -E.power i := by
    rw [Units.val_neg]
    rcases Int.units_eq_one_or (E.sign i) with e | e <;> simp [e]
  rwa [he] at h

/-- **The monodromy along the fibre** is `exp (2 π i / n)`. -/
theorem monodromy_fibreLoop {ζ : rootsOfUnity n ℂ}
    (hζ : twist ζ = Circle.exp (2 * Real.pi / n))
    (lift : C(unitInterval, (E.endMaps hσ hσ1).Section Γ))
    (hlift : ∀ r : unitInterval, (E.endMaps hσ hσ1).sectionProj Γ (lift r) =
      fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * r))) :
    lift 1 = ζ • lift 0 := by
  have := E.compactSpace_section hσ hσ1 Γ hcover
  let D := E.endMaps hσ hσ1
  have hpole : ((0, 1) : ℂ × ℝ) ∈ sphereTwo := by simp [sphereTwo]
  have hrad : ∀ j, discRadius σ j ((0, 1) : ℂ × ℝ) = 1 := fun j =>
    discRadius_eq_one_of_fst_eq_zero hσ hσ1 hpole rfl
  have hX : (ballLevel + 1) • ((0, 1) : ℂ × ℝ) ∈ ballDomain := fun j h => by
    have h1 := (mem_centreRay.1 h).1
    simp only [Prod.smul_fst, smul_zero, norm_zero] at h1
    linarith
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
    ((((E.angleMap (0, 1))⁻¹ : Circle)) : ℂ) (NeZero.pos n)
  have hy1 : ‖y‖ = 1 := by
    have h := congrArg norm hy
    rw [norm_pow, Circle.norm_coe] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) (NeZero.ne n)).1 h
  let a₀ : Circle := ⟨y, mem_sphere_zero_iff_norm.2 hy1⟩
  have ha₀ : a₀ ^ n = (E.angleMap (0, 1))⁻¹ := Circle.ext hy
  let z : ℝ → BallCentre := fun r =>
    ⟨point ((ballLevel + 1) • ((0, 1) : ℂ × ℝ)) (a₀ * Circle.exp (2 * Real.pi * r / n)),
      point_mem hX _⟩
  have hzp : ∀ r, ballPos (z r : EuclideanSpace ℝ (Fin 4)) =
      (ballLevel + 1) • ((0, 1) : ℂ × ℝ) := fun r => ballPos_point _ _
  have hza : ∀ r, angle (z r) = a₀ * Circle.exp (2 * Real.pi * r / n) := fun r =>
    axisUnit_snd_point _ _
  have hzr : ∀ r, ballRadius (ballPos (z r : EuclideanSpace ℝ (Fin 4))) = ballLevel + 1 :=
    fun r => by rw [hzp, ballRadius_smul (add_pos ballLevel_pos one_pos).le hpole]
  have hz : ∀ r, z r ∈ BallCentre.endSet := fun r => by
    show ballLevel < _
    rw [hzr]
    linarith
  have hhgt : ∀ r, BallCentre.endHeight (z r) = 0 := fun r => by
    rw [BallCentre.endHeight, hzr, add_sub_cancel_left, Real.log_one]
  have hprj : ∀ r, E.endProjection hσ hσ1 (z r) =
      fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * r)) := fun r => by
    have hq : (ballRadius (ballPos (z r : EuclideanSpace ℝ (Fin 4))))⁻¹ •
        ballPos (z r : EuclideanSpace ℝ (Fin 4)) = ((0, 1) : ℂ × ℝ) := by
      rw [hzr, hzp, inv_smul_smul₀ (add_pos ballLevel_pos one_pos).ne']
    rw [E.endProjection_of_mem hσ hσ1 (hz r)]
    refine Subtype.ext (Eq.trans ?_ (coe_fibreLoop hσ hσ1 _).symm)
    refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext ?_) ?_)
    · show squeeze σ _ = ((0, 1) : ℂ × ℝ)
      rw [hq]
      exact squeeze_of_forall fun j => (hrad j).ge
    · show angle (z r) ^ n * E.angleMap _ = Circle.exp (2 * Real.pi * r)
      rw [hq, hza, mul_pow, ha₀, ← Circle.exp_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), mul_right_comm, inv_mul_cancel,
        one_mul]
  have hzc : Continuous z := by
    refine Continuous.subtype_mk (pairEquiv.continuous.comp (continuous_const.prodMk
      (continuous_const.mul (continuous_subtype_val.comp (continuous_const.mul
        (Circle.exp.continuous.comp (by fun_prop))))))) _
  have hper : z 1 = ζ • z 0 := by
    refine coords.injective ?_
    rw [coords_smul]
    refine Prod.ext (Subtype.ext ((hzp 1).trans (hzp 0).symm)) ?_
    show angle (z 1) = twist ζ * angle (z 0)
    rw [hza, hza, hζ, mul_one, mul_zero, zero_div, Circle.exp_zero, mul_one, mul_comm]
  let P : C(unitInterval, W) := ⟨fun r => Γ.centre (z r),
    Γ.isOpenEmbedding_centre.continuous.comp (hzc.comp continuous_subtype_val)⟩
  let γ : C(unitInterval, space σ p) :=
    ⟨fun r => fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * r)),
      (fibreLoop hσ hσ1 p).continuous.comp (Circle.exp.continuous.comp (by fun_prop))⟩
  have hP : ∀ r : unitInterval, ∃ line, D.IsOver Γ (P r) (0, γ r, line) := fun r =>
    ⟨(D.centreValue Γ (z r)).2.2, Or.inl ⟨z r, hz r, rfl,
      Prod.ext (hhgt r) (Prod.ext (hprj r) rfl)⟩⟩
  have hend : P 1 = ζ • P 0 := (congrArg Γ.centre hper).trans (Γ.centre_smul _ _)
  exact D.sectionProj_monodromy Γ hP hend lift hlift

end BallEndData

end CassonGordon

end

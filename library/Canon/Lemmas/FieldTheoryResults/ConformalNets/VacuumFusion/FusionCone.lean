/-
The natural cone of a fusion of two vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.FusedDuality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.EdgeSector
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.FusionTotal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Middle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.MiddleMove
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.SlicePositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.ConeMap

/-!
# The natural cone of a fusion of two vacuum sectors

Over a finite conformal middle net the fused upper half has on a fusion of two vacuum sectors a
cyclic separating vector whose natural cone contains every `ξ ⊠ k` with `ξ` completely positive
from the cone of the middle space to that of the first sector and `k` in the cone of the second,
and whose conjugation sends `ξ ⊠ k` to the conjugate of `ξ` times the conjugate of `k`. These
vectors are total.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusion_cone`: the cone.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace
open VonNeumannAlgebra.StandardForm
open HilbertTensor (rightAmp_eq_map map_tensorVector tensorCLM)
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval (standard isUpper_standard isUpper_leftPart isUpper_rightPart
  isLower_standard_reverse isLower_leftPart isLower_rightPart)

variable {A B C : Net}

/-- A map is a bounded vector exactly when, read in the vacuum space, it intertwines the gluing
arc. -/
theorem comp_gluing_of_mem {D : BicolouredNet A B} {H : Sector D D} {V : B.CircleRep}
    {S : StandardForm (B.alg gluingInterval).alg} (u : S.space ≃ₗᵢ[ℂ] V.space) {G : Interval}
    (hG : G.hi - G.lo < 4) (hG₀ : G.lo = 1) (hG₁ : G.hi = 3)
    (ρ : Interval.Emb gluingInterval G) (hρ : ∀ t, (ρ t : ℝ) = 2 - 3 / 2 * t)
    (e : Interval.Emb G gluingBlack) (he : ∀ t, (e t : ℝ) = (2 * (t : ℝ) - 1) / 3)
    (hu : ∀ n v, u ((S.right n).unop v) = V.act G hG (B.map ρ n) (u v))
    (ξ : S.space →L[ℂ] H.space) :
    ξ ∈ S.boundedVectors H.firstBimodule ↔ ∀ x,
      H.black _ isBlack_gluingBlack (B.map e x) ∘L
          (ξ ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) =
        (ξ ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) ∘L V.act G hG x := by
  have hsurj : ∀ x, ∃ n, B.map ρ n = x := fun x => by
    let ρ' : Interval.Emb G gluingInterval := Interval.Emb.ofFun (fun t => 2 / 3 * (2 - t))
        (contDiff_const.mul (contDiff_const.sub contDiff_id))
        (fun t _ => by simp)
        (fun t ht => by
          simp only [Interval.carrier, gluingInterval, mem_Icc] at ht ⊢
          rw [hG₀, hG₁] at ht
          constructor <;> linarith)
    refine ⟨B.map ρ' x, ?_⟩
    rw [← B.map_comp, B.map_congr (g := Interval.Emb.id G) (fun t => ?_), B.map_id]
    show (ρ (ρ' t) : ℝ) = t
    rw [hρ]
    show 2 - 3 / 2 * (2 / 3 * (2 - (t : ℝ))) = t
    ring
  have heq : ∀ n, B.map e (B.map ρ n) = B.map toGluingBlack n := fun n => by
    rw [← B.map_comp]
    refine B.map_congr (fun t => ?_) n
    show (e (ρ t) : ℝ) = 1 - (t : ℝ)
    rw [he, hρ]
    ring
  have hu' : ∀ n w, u.symm (V.act G hG (B.map ρ n) w) = (S.right n).unop (u.symm w) := fun n w =>
    u.injective (by rw [u.apply_symm_apply, hu, u.apply_symm_apply])
  refine ⟨fun h x => ?_, fun h => mem_boundedVectors.2 fun n => ContinuousLinearMap.ext fun v => ?_⟩
  · obtain ⟨n, rfl⟩ := hsurj x
    refine ContinuousLinearMap.ext fun w => ?_
    show H.black _ _ (B.map e (B.map ρ n)) (ξ (u.symm w)) = ξ (u.symm (V.act G hG (B.map ρ n) w))
    rw [heq, hu']
    exact (DFunLike.congr_fun (mem_boundedVectors.1 h n) (u.symm w)).symm
  · have hv := DFunLike.congr_fun (h (B.map ρ n)) (u v)
    simp only [ContinuousLinearMap.comp_apply, heq] at hv
    show ξ ((S.right n).unop v) = H.black _ _ (B.map toGluingBlack n) (ξ v)
    rw [← u.symm_apply_apply ((S.right n).unop v), hu]
    refine hv.symm.trans ?_
    exact congrArg (fun w => H.black _ _ (B.map toGluingBlack n) (ξ w)) (u.symm_apply_apply v)

/-- The conjugation carries the lower left part to the upper one. -/
theorem exists_conjOp_lower_leftPart {D : BicolouredNet A B} {H : Sector D D}
    {W : StandardSubspace H.space}
    (hW : ∀ y, W.conjOp (H.upper _ isUpper_standard y) =
      H.lower _ isLower_standard_reverse (D.map standard.flip (star y)))
    (x : (D.alg standard.reverse.leftPart).Elements) :
    ∃ z, W.conjOp (H.lower _ isLower_leftPart x) = H.upper _ isUpper_leftPart z := by
  let f : BiInterval.Emb standard.leftPart standard.reverse.leftPart := standard.leftPart.flip
  let f' : BiInterval.Emb standard.reverse.leftPart standard.leftPart :=
    standard.reverse.leftPart.flip
  have hx : D.map f (star (star (D.map f' x))) = x := by
    rw [star_star, ← D.map_comp,
      show f.comp f' = BiInterval.Emb.id _ from BiInterval.Emb.ext (funext fun t => Subtype.ext rfl),
      D.map_id]
  refine ⟨star (D.map f' x), ?_⟩
  conv_lhs => rw [← hx]
  rw [← conjOp_upper hW isUpper_leftPart isLower_leftPart le_rfl
    (show (1 / 3 : ℝ) ≤ 1 by norm_num) le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num) f (fun _ => rfl),
    StandardSubspace.conjOp_conjOp]

/-- The conjugation carries the lower right part to the upper one. -/
theorem exists_conjOp_lower_rightPart {D : BicolouredNet A B} {H : Sector D D}
    {W : StandardSubspace H.space}
    (hW : ∀ y, W.conjOp (H.upper _ isUpper_standard y) =
      H.lower _ isLower_standard_reverse (D.map standard.flip (star y)))
    (x : (D.alg standard.reverse.rightPart).Elements) :
    ∃ z, W.conjOp (H.lower _ isLower_rightPart x) = H.upper _ isUpper_rightPart z := by
  let f : BiInterval.Emb standard.rightPart standard.reverse.rightPart := standard.rightPart.flip
  let f' : BiInterval.Emb standard.reverse.rightPart standard.rightPart :=
    standard.reverse.rightPart.flip
  have hx : D.map f (star (star (D.map f' x))) = x := by
    rw [star_star, ← D.map_comp,
      show f.comp f' = BiInterval.Emb.id _ from BiInterval.Emb.ext (funext fun t => Subtype.ext rfl),
      D.map_id]
  refine ⟨star (D.map f' x), ?_⟩
  conv_lhs => rw [← hx]
  rw [← conjOp_upper hW isUpper_rightPart isLower_rightPart
    (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl f
    (fun _ => rfl), StandardSubspace.conjOp_conjOp]

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {H : Sector D D} {K : Sector E E}
  {V : B.CircleRep}

set_option maxHeartbeats 1600000 in
-- the Connes fusion and the Hilbert tensor products make the unification of instances slow
/-- **The natural cone of a fusion of two vacuum sectors.** -/
theorem exists_fusion_cone (hB : B.IsConformal) (hfin : B.IsFinite)
    (hV : V.IsVacuum) (hD : D.IsDefect) (hE : E.IsDefect)
    (hH : H.IsVacuum) (hK : K.IsVacuum) [SeparableSpace H.space] [SeparableSpace K.space]
    {ζ : H.space} (hζ : IsCyclicSeparating
      (IsNormalMap.range (H.upper _ isUpper_standard) (H.upper_normal _ isUpper_standard)) ζ)
    (hW : ∀ y, hζ.subspace.conjOp (H.upper _ isUpper_standard y) =
      H.lower _ isLower_standard_reverse (D.map standard.flip (star y)))
    {ζ' : K.space} (hζ' : IsCyclicSeparating
      (IsNormalMap.range (K.upper _ isUpper_standard) (K.upper_normal _ isUpper_standard)) ζ')
    (hW' : ∀ y, hζ'.subspace.conjOp (K.upper _ isUpper_standard y) =
      K.lower _ isLower_standard_reverse (E.map standard.flip (star y)))
    {U : Interval} (hU : U.hi - U.lo < 4) (hU₀ : U.lo = 0) (hU₂ : U.hi = 2) {η : V.space}
    (hη : IsCyclicSeparating (V.algebra U hU) η)
    (hηr : ∀ {I J : Interval} (hI : I.hi - I.lo < 4) (hJ : J.hi - J.lo < 4), 0 ≤ I.lo →
      I.hi ≤ 2 → ∀ (k : ℤ) (r : Interval.Emb I J), (∀ t, (r t : ℝ) = 4 * k - t) →
        ∀ x, hη.subspace.conjOp (V.act I hI x) = V.act J hJ (B.map r (star x)))
    {S : StandardForm (B.alg gluingInterval).alg} (u : S.space ≃ₗᵢ[ℂ] V.space)
    {Gl Gr : Interval} (hl : Gl.hi - Gl.lo < 4) (hr : Gr.hi - Gr.lo < 4) (hl₀ : Gl.lo = -1)
    (hl₁ : Gl.hi = 1) (hr₀ : Gr.lo = 1) (hr₁ : Gr.hi = 3)
    (β : Interval.Emb gluingInterval Gl) (ρ : Interval.Emb gluingInterval Gr)
    (hβ : ∀ t, (β t : ℝ) = 3 / 2 * t) (hρ : ∀ t, (ρ t : ℝ) = 2 - 3 / 2 * t)
    (hul : ∀ n v, u (S.rep n v) = V.act Gl hl (B.map β n) (u v))
    (hur : ∀ n v, u ((S.right n).unop v) = V.act Gr hr (B.map ρ n) (u v))
    (R : RelativeTensorProduct S H.firstBimodule K.secondBimodule) :
    ∃ (Φ₀ : R.toBimodule.space)
      (h : IsCyclicSeparating (generated (upperGenerators (⟨S, R⟩ : Sector.Gluing H K))) Φ₀),
      (∀ (ξ : S.boundedVectors H.firstBimodule) k,
        IsPositiveMap hη hζ (ξ.1 ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) →
          k ∈ hζ'.naturalCone → R.tmul ξ k ∈ h.naturalCone) ∧
      (∀ ξ : S.boundedVectors H.firstBimodule, ∃ ξ' : S.boundedVectors H.firstBimodule,
        (∀ v, ξ'.1 (u.symm (hη.subspace.J (u v))) = hζ.subspace.J (ξ.1 v)) ∧
          ∀ k, h.subspace.J (R.tmul ξ k) = R.tmul ξ' (hζ'.subspace.J k)) ∧
      Dense (Submodule.span ℂ {z | ∃ (ξ : S.boundedVectors H.firstBimodule) (k : K.space),
        IsPositiveMap hη hζ (ξ.1 ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) ∧
          k ∈ hζ'.naturalCone ∧ R.tmul ξ k = z} : Set R.toBimodule.space) ∧
      ∀ (ξ : S.boundedVectors H.firstBimodule) (L : K.space →L[ℂ] R.toBimodule.space),
        IsPositiveMap hη hζ (ξ.1 ∘L (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space)) →
          (∀ k, L k = R.tmul ξ k) → IsPositiveMap hζ' h L := by
  classical
  let us : V.space →L[ℂ] S.space := u.symm.toContinuousLinearEquiv
  have hus : ∀ w, us w = u.symm w := fun _ => rfl
  let N := IsNormalMap.range (H.upper _ isUpper_standard) (H.upper_normal _ isUpper_standard)
  -- the white edge of the second sector
  let Gn : Interval := ⟨0, 1, by norm_num⟩
  let P : Interval := ⟨-1, -(1 / 3), by norm_num⟩
  have hn : Gn.hi - Gn.lo < 4 := by norm_num [Gn]
  have hP : P.IsWhite := ⟨by norm_num [P], by norm_num [P]⟩
  have heW : ∀ t, (Interval.affine Gn P t : ℝ) = (2 * (t : ℝ) - 3) / 3 := fun t => by
    rw [Interval.coe_affine_apply]
    norm_num [Gn, P]
    ring
  let eG : Interval.Emb Gl gluingWhite := Interval.affine Gl gluingWhite
  have heG : ∀ t, (eG t : ℝ) = (2 * (t : ℝ) - 3) / 3 := fun t => by
    rw [show (eG t : ℝ) = _ from Interval.coe_affine_apply Gl gluingWhite t]
    norm_num [gluingWhite, hl₀, hl₁]
    ring
  obtain ⟨X, iX₁, iX₂, iX₃, A₁, ξX, hξX, v, hvc, hvJ, hvG, hvU⟩ :=
    exists_edge_white hB hfin hV hE hζ' hW' hU hU₀ hU₂ hη hηr hn rfl rfl hP rfl
      (show P.hi = -1 / 3 by norm_num [P]) (Interval.affine Gn P) heW hl hl₀ hl₁ eG heG
  let hΩ₁ := isCyclicSeparating_tensorVector hξX hη
  let hΩ₂ := isCyclicSeparating_tensorVector hξX hζ
  let KT := hΩ₂.subspace
  let MT := spatialTensor A₁ N
  let eB : Interval.Emb Gr gluingBlack := Interval.affine Gr gluingBlack
  have heB : ∀ t, (eB t : ℝ) = (2 * (t : ℝ) - 1) / 3 := fun t => by
    rw [show (eB t : ℝ) = _ from Interval.coe_affine_apply Gr gluingBlack t]
    norm_num [gluingBlack, hr₀, hr₁]
    ring
  have hbd := fun ξ => comp_gluing_of_mem (H := H) u hr hr₀ hr₁ ρ hρ eB heB hur ξ
  -- the isometry
  let f : S.boundedVectors H.firstBimodule →ₗ[ℂ] K.space →ₗ[ℂ] HilbertTensor X H.space :=
    LinearMap.mk₂ ℂ (fun ξ k => HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us) (v k))
      (fun a b k => by
        rw [show ((a + b : S.boundedVectors H.firstBimodule).1 ∘L us) = a.1 ∘L us + b.1 ∘L us from
          ContinuousLinearMap.add_comp _ _ _, HilbertTensor.map_add_right, add_apply]
        rfl)
      (fun c a k => by
        rw [show ((c • a : S.boundedVectors H.firstBimodule).1 ∘L us) = c • (a.1 ∘L us) from
          ContinuousLinearMap.smul_comp _ _ _, HilbertTensor.map_smul_right, smul_apply]
        rfl)
      (fun a x y => (congrArg _ (map_add v x y)).trans (map_add _ _ _))
      (fun c a x => (congrArg _ (map_smul v c x)).trans (map_smul _ _ _))
  have hK_left : ∀ n k, v (K.secondBimodule.left n k) =
      HilbertTensor.map 1 (V.act Gl hl (B.map β n)) (v k) := fun n k => by
    refine Eq.trans ?_ (hvG (B.map β n) k)
    show v (K.white _ isWhite_gluingWhite (B.map toGluingWhite n) k) = _
    refine congrArg (fun z => v (K.white _ isWhite_gluingWhite z k)) ?_
    rw [← B.map_comp]
    refine B.map_congr (fun t => ?_) n
    show (t : ℝ) + -1 = eG (β t)
    rw [heG, hβ]
    ring
  obtain ⟨w, hw⟩ := R.exists_lift f fun ξ ξ' k k' => by
    show ⟪HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us) (v k),
      HilbertTensor.map (1 : X →L[ℂ] X) (ξ'.1 ∘L us) (v k')⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, HilbertTensor.adjoint_map,
      ← ContinuousLinearMap.comp_apply]
    refine Eq.trans ?_ (v.inner_map_map _ _)
    refine congrArg (fun z => ⟪v k, z⟫_ℂ) ?_
    refine Eq.trans ?_ (hK_left _ _).symm
    refine DFunLike.congr_fun (HilbertTensor.ext fun p q => ?_) (v k')
    rw [ContinuousLinearMap.comp_apply, map_tensorVector, map_tensorVector, map_tensorVector,
      ← ContinuousLinearMap.star_eq_adjoint, star_one, one_apply_eq_self, one_apply_eq_self,
      ContinuousLinearMap.adjoint_comp]
    refine congrArg (tensorVector p) ?_
    rw [show ContinuousLinearMap.adjoint us = (u.toContinuousLinearEquiv : S.space →L[ℂ] V.space)
      from u.symm.adjoint_eq_symm]
    show u ((ContinuousLinearMap.adjoint ξ.1 ∘L ξ'.1) (u.symm q)) = _
    rw [← rep_innerN, hul, u.apply_symm_apply]
  have hwt : ∀ ξ k, w (R.tmul ξ k) = HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us) (v k) := hw
  -- the generators above
  have hmapmap : ∀ (a : H.space →L[ℂ] H.space) (b : V.space →L[ℂ] H.space) z,
      HilbertTensor.map (1 : X →L[ℂ] X) (a ∘L b) z =
        HilbertTensor.map (1 : X →L[ℂ] X) a (HilbertTensor.map (1 : X →L[ℂ] X) b z) :=
    fun a b z => DFunLike.congr_fun (HilbertTensor.ext (f := HilbertTensor.map (1 : X →L[ℂ] X)
      (a ∘L b)) (g := HilbertTensor.map (1 : X →L[ℂ] X) a ∘L HilbertTensor.map (1 : X →L[ℂ] X) b)
      fun p q => by
        simp only [ContinuousLinearMap.comp_apply, map_tensorVector, one_apply_eq_self]) z
  have hfirst : ∀ a ha z, w (R.mapFirst R a ha z) =
      HilbertTensor.map (1 : X →L[ℂ] X) a (w z) := fun a ha z => by
    refine DFunLike.congr_fun (R.ext_tmul (A := w.toContinuousLinearMap ∘L R.mapFirst R a ha)
      (B := HilbertTensor.map (1 : X →L[ℂ] X) a ∘L w.toContinuousLinearMap) fun ξ k => ?_) z
    show w (R.mapFirst R a ha (R.tmul ξ k)) = HilbertTensor.map _ a (w (R.tmul ξ k))
    refine ((congrArg w (R.mapFirst_tmul R a ha ξ k)).trans (hwt _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (HilbertTensor.map _ a) (hwt ξ k)).symm
    exact hmapmap a (ξ.1 ∘L us) (v k)
  let M : Interval := ⟨1, 2, by norm_num⟩
  let P' : Interval := ⟨1 / 3, 1, by norm_num⟩
  have hM : M.hi - M.lo < 4 := by norm_num [M]
  have hP' : P'.IsBlack := ⟨by norm_num [P'], by norm_num [P']⟩
  let eM : Interval.Emb M P' := Interval.affine M P'
  have heM : ∀ t, (eM t : ℝ) = (2 * (t : ℝ) - 1) / 3 := fun t => by
    rw [show (eM t : ℝ) = _ from Interval.coe_affine_apply M P' t]
    norm_num [M, P']
    ring
  let π : (B.alg M).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space) :=
    (H.black P' hP').comp (B.mapHom eM (Interval.isPreserving_affine _ _))
  have hπ : IsNormalMap fun x => π x :=
    IsNormalMap.comp (H.black_normal P' hP') (B.normalMapHom eM (Interval.isPreserving_affine _ _))
  have hπN : ∀ x, π x ∈ N := fun x => by
    show H.black P' hP' (B.map eM x) ∈ N
    rw [← H.upper_black hP' isUpper_standard (show P'.hi ≤ (1 : ℝ) from le_rfl)]
    exact IsNormalMap.mem_range.2 ⟨_, rfl⟩
  have hπξ : ∀ (ξ : S.boundedVectors H.firstBimodule) x,
      π x ∘L (ξ.1 ∘L us) = (ξ.1 ∘L us) ∘L V.act M hM x := fun ξ x => by
    have mG : Gr.lo ≤ M.lo ∧ M.hi ≤ Gr.hi := by norm_num [M, hr₀, hr₁]
    have pG : gluingBlack.lo ≤ P'.lo ∧ P'.hi ≤ gluingBlack.hi := by norm_num [P', gluingBlack]
    rw [← V.act_incl hM hr (Interval.Emb.incl mG.1 mG.2) (fun _ => rfl) x]
    refine Eq.trans ?_ ((hbd ξ.1).1 ξ.2 _)
    refine congrArg (· ∘L (ξ.1 ∘L us)) ?_
    show H.black P' hP' (B.map eM x) = _
    rw [← H.black_incl hP' isBlack_gluingBlack pG.1 pG.2, ← B.map_comp, ← B.map_comp]
    refine congrArg (H.black _ isBlack_gluingBlack) (B.map_congr (fun t => ?_) x)
    exact ((heB _).trans (heM t).symm).symm
  have hgens : ∀ g ∈ upperGenerators (⟨S, R⟩ : Sector.Gluing H K), ∃ m ∈ MT,
      (∀ z, w (g z) = m (w z)) ∧ ∀ z, w (star g z) = star m (w z) := by
    rintro _ (⟨x, ha, rfl⟩ | ⟨y, hb, rfl⟩)
    · have has := adjoint_comp_right (X := H.firstBimodule) (X' := H.firstBimodule) ha
      refine ⟨rightAmp (H.upper _ isUpper_leftPart x), rightAmp_mem_spatialTensor ?_,
        fun z => ?_, fun z => ?_⟩
      · rw [← H.upper_incl isUpper_leftPart isUpper_standard le_rfl
          (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
        exact IsNormalMap.mem_range.2 ⟨_, rfl⟩
      · rw [rightAmp_eq_map]
        exact hfirst _ ha z
      · rw [rightAmp_eq_map, HilbertTensor.star_map, star_one,
          show star (R.mapFirst R (H.upper _ isUpper_leftPart x) ha) =
            R.mapFirst R (star (H.upper _ isUpper_leftPart x)) has from R.adjoint_mapFirst R _ ha]
        exact hfirst _ has z
    · have hbs := comm_left_adjoint (Y := K.secondBimodule) hb
      have hy : K.upper _ isUpper_standard (E.map (BiInterval.Emb.incl
          (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))) y) =
          K.upper _ isUpper_rightPart y := K.upper_incl _ _ _ _ y
      obtain ⟨m, hm, hm₁, hm₂, hm₃⟩ := hvU (E.map (BiInterval.Emb.incl
        (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))) y)
      rw [hy] at hm₁ hm₂ hm₃
      have hc := hm₃ fun x => K.white_upper_comm hP isUpper_rightPart
        (show -(1 / 3 : ℝ) ≤ -(1 / 3) from le_rfl) x y
      obtain ⟨m', hm', hmm⟩ := exists_carried_tensor (A₁ := A₁) hB hV hM π hπ hπN
        (mem_spatialTensor_half hB hV hU hn hM hU₀ hU₂ rfl rfl rfl rfl hm hc)
      have key : ∀ (b : K.space →L[ℂ] K.space) hb' (n : HilbertTensor X V.space →L[ℂ] _)
          (n' : HilbertTensor X H.space →L[ℂ] HilbertTensor X H.space), (∀ k, v (b k) = n (v k)) →
          (∀ ξ : S.boundedVectors H.firstBimodule,
            n' ∘L HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us) =
              HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us) ∘L n) →
          ∀ z, w (R.mapSecond R b hb' z) = n' (w z) := fun b hb' n n' h₁ h₂ z => by
        refine DFunLike.congr_fun (R.ext_tmul
          (A := w.toContinuousLinearMap ∘L R.mapSecond R b hb')
          (B := n' ∘L w.toContinuousLinearMap) fun ξ k => ?_) z
        show w (R.mapSecond R b hb' (R.tmul ξ k)) = n' (w (R.tmul ξ k))
        refine ((congrArg w (R.mapSecond_tmul R b hb' ξ k)).trans (hwt _ _)).trans ?_
        refine Eq.trans ?_ (congrArg n' (hwt ξ k)).symm
        refine (congrArg (HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us)) (h₁ k)).trans ?_
        exact (DFunLike.congr_fun (h₂ ξ) (v k)).symm
      refine ⟨m', hm', key _ hb m m' hm₁ fun ξ => (hmm (ξ.1 ∘L us) (hπξ ξ)).1, fun z => ?_⟩
      rw [show star (R.mapSecond R (K.upper _ isUpper_rightPart y) hb) =
        R.mapSecond R (star (K.upper _ isUpper_rightPart y)) hbs from
          R.adjoint_mapSecond _ hb hbs]
      exact key _ hbs (star m) (star (m' : HilbertTensor X H.space →L[ℂ] HilbertTensor X H.space))
        hm₂ (fun ξ => (hmm (ξ.1 ∘L us) (hπξ ξ)).2) z
  -- conjugate vectors
  let cj : S.boundedVectors H.firstBimodule → (V.space →L[ℂ] H.space) := fun ξ =>
    conjugateMap hη.subspace hζ.subspace (ξ.1 ∘L us)
  have hcj : ∀ ξ y, cj ξ (hη.subspace.J y) = hζ.subspace.J (ξ.1 (u.symm y)) := fun ξ y => by
    show hζ.subspace.J (ξ.1 (u.symm (hη.subspace.J (hη.subspace.J y)))) = _
    rw [StandardSubspace.J_J]
  have hcjmem : ∀ ξ, cj ξ ∘L (u.toContinuousLinearEquiv : S.space →L[ℂ] V.space) ∈
      S.boundedVectors H.firstBimodule := fun ξ => by
    refine (hbd _).2 fun x => ?_
    have h := conjugate_gluing (H := H) hB hW hηr hr hr₀ hr₁ eB heB (f := ξ.1 ∘L us)
      (f' := cj ξ) (hcj ξ) ((hbd ξ.1).1 ξ.2) x
    convert h using 2 <;> exact ContinuousLinearMap.ext fun y => by
      show cj ξ (u (u.symm y)) = cj ξ y
      rw [u.apply_symm_apply]
  let cv : S.boundedVectors H.firstBimodule → S.boundedVectors H.firstBimodule :=
    fun ξ => ⟨_, hcjmem ξ⟩
  have hcv : ∀ ξ, (cv ξ).1 ∘L us = cj ξ := fun ξ => ContinuousLinearMap.ext fun y => by
    show cj ξ (u (u.symm y)) = cj ξ y
    rw [u.apply_symm_apply]
  have hwJ : ∀ ξ k, KT.J (w (R.tmul ξ k)) = w (R.tmul (cv ξ) (hζ'.subspace.J k)) :=
    fun ξ k => by
    refine ((congrArg KT.J (hwt ξ k)).trans ?_).trans (hwt _ _).symm
    refine (J_map_one hξX hη hζ hΩ₁ hΩ₂ (f := ξ.1 ∘L us) (hcj ξ) (v k)).trans ?_
    exact (congrArg (HilbertTensor.map (1 : X →L[ℂ] X) (cj ξ)) (hvJ k).symm).trans
      (congrArg (fun f => HilbertTensor.map (1 : X →L[ℂ] X) f (v (hζ'.subspace.J k))) (hcv ξ).symm)
  -- positive vectors
  let pos : Set (S.boundedVectors H.firstBimodule) :=
    {ξ | IsPositiveMap hη hζ (ξ.1 ∘L us)}
  have hwc : ∀ ξ ∈ pos, ∀ k ∈ hζ'.naturalCone, w (R.tmul ξ k) ∈ hΩ₂.naturalCone :=
    fun ξ hξ k hk => by
    exact (congrArg (fun z => z ∈ hΩ₂.naturalCone) (hwt ξ k)).mpr
      (map_one_mem_naturalCone hξX hη hζ hΩ₁ hΩ₂ _ hξ (hvc k hk))
  -- their ranges are total
  let Gn' : Interval := ⟨1, 2, by norm_num⟩
  let P'' : Interval := ⟨1 / 3, 1, by norm_num⟩
  obtain ⟨X', iY₁, iY₂, iY₃, A₁', ξY, hξY, v', hv'c, hv'J, hv'G, hv'U⟩ :=
    exists_edge_black hB hfin hV hD hζ hW hU hU₀ hU₂ hη hηr (Gn := Gn')
      (show Gn'.hi - Gn'.lo < 4 by norm_num [Gn']) rfl rfl (P := P'')
      ⟨by norm_num [P''], by norm_num [P'']⟩ rfl rfl (Interval.affine Gn' P'') (fun t => by
        rw [Interval.coe_affine_apply]
        norm_num [Gn', P'']
        ring) hr hr₀ hr₁ eB heB
  have htot : Dense (Submodule.span ℂ {x : H.space | ∃ ξ ∈ pos, ∃ y,
      (ξ.1 : S.space →L[ℂ] H.space) y = x} : Set H.space) := by
    refine (dense_span_slices hξY v').mono (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, y, rfl⟩
    let r := v'.toContinuousLinearMap.adjoint ∘L tensorCLM (K := V.space) x
    have hru : (r ∘L (u.toContinuousLinearEquiv : S.space →L[ℂ] V.space)) ∘L
        (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space) = r :=
      ContinuousLinearMap.ext fun z => congrArg r (u.apply_symm_apply z)
    have hr' : r ∘L (u.toContinuousLinearEquiv : S.space →L[ℂ] V.space) ∈
        S.boundedVectors H.firstBimodule := by
      refine (hbd _).2 fun z => ?_
      rw [hru]
      exact (slice_comp v' (g := V.act Gr hr z)
        (n := H.black _ isBlack_gluingBlack (B.map eB z)) (fun a => by
          rw [← map_star (H.black _ isBlack_gluingBlack), ← map_star (V.act Gr hr),
            ← B.map_star eB]
          exact hv'G (star z) a) x).symm
    refine ⟨⟨_, hr'⟩, ?_, u.symm y, ?_⟩
    · show IsPositiveMap hη hζ ((r ∘L (u.toContinuousLinearEquiv : S.space →L[ℂ] V.space)) ∘L
        (u.symm.toContinuousLinearEquiv : V.space →L[ℂ] S.space))
      rw [hru]
      exact fun {Q} _ p q hp hq => slice_nonneg hξY hη hζ
        (isCyclicSeparating_tensorVector hξY hη) v' hv'c hv'J
        (fun n hn' => by
          obtain ⟨n', rfl⟩ := IsNormalMap.mem_range.1 hn'
          obtain ⟨m, hm, hm₁, -, -⟩ := hv'U n'
          exact ⟨m, hm, hm₁⟩) hx p q hp hq
    · show r (u (u.symm y)) = _
      rw [u.apply_symm_apply]
  -- a countable total family
  obtain ⟨C₀, hC₀, hC₀c, hC₀d⟩ := (IsSeparable.of_separableSpace
    {x : H.space | ∃ ξ ∈ pos, ∃ y, (ξ.1 : S.space →L[ℂ] H.space) y = x}).exists_countable_dense_subset
  obtain ⟨T₀, hT₀, hT₀c, hT₀d⟩ :=
    (IsSeparable.of_separableSpace hζ'.naturalCone).exists_countable_dense_subset
  choose q hq hqy using hC₀
  have := hC₀c.to_subtype
  have := hT₀c.to_subtype
  let Φ : C₀ × T₀ → R.toBimodule.space := fun p => R.tmul (q p.1.2) p.2.1
  have hT₀t : Dense (Submodule.span ℂ T₀ : Set K.space) := by
    refine dense_iff_closure_eq.2 (eq_univ_of_univ_subset ?_)
    rw [← (dense_span_naturalCone hζ').closure_eq]
    refine closure_minimal ?_ isClosed_closure
    rw [← Submodule.topologicalClosure_coe, SetLike.coe_subset_coe, Submodule.span_le]
    exact fun x hx => closure_mono Submodule.subset_span (hT₀d hx)
  have hC₀t : Dense (Submodule.span ℂ {x : H.space | ∃ ξ ∈ Set.range (fun c : C₀ => q c.2), ∃ y,
      (ξ.1 : S.space →L[ℂ] H.space) y = x} : Set H.space) := by
    refine dense_iff_closure_eq.2 (eq_univ_of_univ_subset ?_)
    rw [← htot.closure_eq]
    refine closure_minimal ?_ isClosed_closure
    rw [← Submodule.topologicalClosure_coe, SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    refine closure_mono ?_ (hC₀d hx)
    intro c hc
    exact Submodule.subset_span ⟨q hc, ⟨⟨c, hc⟩, rfl⟩, hqy hc⟩
  have hΦd : Dense (Submodule.span ℂ (Set.range Φ) : Set R.toBimodule.space) := by
    refine (dense_span_tmul R hC₀t hT₀t).mono (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨c, rfl⟩, t, ht, rfl⟩
    exact ⟨(c, ⟨t, ht⟩), rfl⟩
  have hΦc : ∀ p, w (Φ p) ∈ hΩ₂.naturalCone := fun p =>
    hwc _ (hq p.1.2) _ (hT₀ p.2.2)
  obtain ⟨j, hjj, hj⟩ := exists_conjugation_of_isometry hΩ₂ w hΦc hΦd
  have hjt : ∀ ξ k, j (R.tmul ξ k) = R.tmul (cv ξ) (hζ'.subspace.J k) := fun ξ k =>
    w.injective ((hj _).trans (hwJ ξ k))
  have hcvcv : ∀ ξ, cv (cv ξ) = ξ := fun ξ => Subtype.ext <| ContinuousLinearMap.ext fun y => by
    show cj (cv ξ) (u y) = ξ.1 y
    rw [← hη.subspace.J_J (u y), hcj]
    show hζ.subspace.J (cj ξ (u (u.symm (hη.subspace.J (u y))))) = _
    refine (congrArg hζ.subspace.J ((congrArg (cj ξ) (u.apply_symm_apply _)).trans
      (hcj ξ _))).trans ((hζ.subspace.J_J (ξ.1 (u.symm (u y)))).trans ?_)
    exact congrArg ξ.1 (u.symm_apply_apply y)
  -- the generators below go above
  have hfin₁ : ∀ a ∈ (IsNormalMap.range (H.upper _ isUpper_leftPart)
      (H.upper_normal _ isUpper_leftPart)).commutant, ∀ ha,
      antiConj j (R.mapFirst R a ha) ∈ generated (upperGenerators (⟨S, R⟩ : Sector.Gluing H K)) := by
    intro a hac ha
    have hI : (toBlackEnd standard).IsUpper :=
      ⟨rfl, show (-2 : ℝ) < -1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
    obtain ⟨x, hx⟩ := exists_lower_of_commute_blackEnd hH hB hD hI a
      (commute_blackEnd_of_parts hD hI
        (fun z => (mem_commutant_iff.1 hac _ (IsNormalMap.mem_range.2 ⟨z, rfl⟩)).symm)
        (fun z => by
          obtain ⟨n, rfl⟩ : ∃ n, B.map toGluingBlack n = z := ⟨B.map (Interval.Emb.reflect 1
            (by norm_num [gluingInterval, gluingBlack]) (by norm_num [gluingInterval, gluingBlack]) :
              Interval.Emb gluingBlack gluingInterval) z, by
            rw [← B.map_comp, B.map_congr (g := Interval.Emb.id gluingBlack) (fun t => by
              show 1 - (1 - (t : ℝ)) = t
              ring), B.map_id]⟩
          exact ha n))
    obtain ⟨z, hz⟩ := exists_conjOp_lower_leftPart hW x
    rw [← hx] at hz
    have hzc := comm_right_upper (H := H) isUpper_leftPart le_rfl
      (IsNormalMap.mem_range.2 ⟨z, rfl⟩)
    refine subset_generated _ (Or.inl ⟨z, hzc, ?_⟩)
    refine R.ext_tmul fun ξ k => ?_
    refine (antiConj_apply _ _ _).trans ((congrArg j ((congrArg (R.mapFirst R a ha) (hjt ξ k)).trans
      (R.mapFirst_tmul R a ha _ _))).trans ((hjt _ _).trans ?_))
    refine Eq.trans ?_ (R.mapFirst_tmul R (H.upper _ isUpper_leftPart z) hzc ξ k).symm
    refine congrArg₂ R.tmul (Subtype.ext (ContinuousLinearMap.ext fun y => ?_))
      (hζ'.subspace.J_J k)
    show cj ⟨_, _⟩ (u y) = H.upper _ isUpper_leftPart z (ξ.1 y)
    rw [← hη.subspace.J_J (u y), hcj]
    show hζ.subspace.J (a ((cv ξ).1 (u.symm (hη.subspace.J (u y))))) = _
    refine (congrArg (fun t => hζ.subspace.J (a t)) ((DFunLike.congr_fun (hcv ξ) _).trans
      (hcj ξ (u y)))).trans ?_
    refine (StandardSubspace.conjOp_apply _ _ _).symm.trans ?_
    exact (DFunLike.congr_fun hz _).trans
      (congrArg (fun t => H.upper _ isUpper_leftPart z (ξ.1 t)) (u.symm_apply_apply y))
  have hfin₂ : ∀ b ∈ (IsNormalMap.range (K.upper _ isUpper_rightPart)
      (K.upper_normal _ isUpper_rightPart)).commutant, ∀ hb,
      antiConj j (R.mapSecond R b hb) ∈
        generated (upperGenerators (⟨S, R⟩ : Sector.Gluing H K)) := by
    intro b hbc hb
    have hI : (toWhiteEnd standard).IsUpper :=
      ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (1 : ℝ) < 2 by norm_num⟩
    obtain ⟨x, hx⟩ := exists_lower_of_commute_whiteEnd hK hB hE hI b
      (commute_whiteEnd_of_parts hE hI
        (fun z => (mem_commutant_iff.1 hbc _ (IsNormalMap.mem_range.2 ⟨z, rfl⟩)).symm)
        (fun z => by
          obtain ⟨n, rfl⟩ : ∃ n, B.map toGluingWhite n = z := ⟨B.map (Interval.Emb.shift 1
            (by norm_num [gluingInterval, gluingWhite]) (by norm_num [gluingInterval, gluingWhite]) :
              Interval.Emb gluingWhite gluingInterval) z, by
            rw [← B.map_comp, B.map_congr (g := Interval.Emb.id gluingWhite) (fun t => by
              show (t : ℝ) + 1 + -1 = t
              ring), B.map_id]⟩
          exact hb n))
    obtain ⟨z, hz⟩ := exists_conjOp_lower_rightPart hW' x
    rw [← hx] at hz
    have hzc := comm_left_upper (K := K) isUpper_rightPart
      (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) (IsNormalMap.mem_range.2 ⟨z, rfl⟩)
    refine subset_generated _ (Or.inr ⟨z, hzc, ?_⟩)
    refine R.ext_tmul fun ξ k => ?_
    refine (antiConj_apply _ _ _).trans ((congrArg j ((congrArg (R.mapSecond R b hb) (hjt ξ k)).trans
      (R.mapSecond_tmul R b hb _ _))).trans ((hjt _ _).trans ?_))
    refine Eq.trans ?_ (R.mapSecond_tmul R (K.upper _ isUpper_rightPart z) hzc ξ k).symm
    exact congrArg₂ R.tmul (hcvcv ξ)
      ((StandardSubspace.conjOp_apply hζ'.subspace b (k : K.space)).symm.trans
        (DFunLike.congr_fun hz (k : K.space)))
  have hN : ∀ z ∈ generated (upperGenerators (⟨S, R⟩ : Sector.Gluing H K)),
      ∃ m ∈ MT, ∀ y, w (z y) = m (w y) := fun z hz => by
    obtain ⟨m, hm, hm₁, -⟩ := exists_intertwined_of_generated (M := MT) w le_rfl hgens hz
    exact ⟨m, hm, hm₁⟩
  have hN' : ∀ b ∈ (generated (upperGenerators (⟨S, R⟩ : Sector.Gluing H K))).commutant,
      antiConj j b ∈ generated (upperGenerators (⟨S, R⟩ : Sector.Gluing H K)) := fun b hb => by
    refine antiConj_mem_of_generated j hjj ?_ ?_
      (commutant_fused_le hB hfin hD hE ⟨S, R⟩ _ ⟨subset_generated _, fun _ h => generated_le h⟩ hb)
    · rintro _ (⟨a, hac, ha, rfl⟩ | ⟨c, hcc, hc, rfl⟩)
      exacts [hfin₁ a hac ha, hfin₂ c hcc hc]
    · rintro _ (⟨a, hac, ha, rfl⟩ | ⟨c, hcc, hc, rfl⟩)
      · rw [show star (R.mapFirst R a ha) =
          R.mapFirst R (star a) (adjoint_comp_right (X := H.firstBimodule)
            (X' := H.firstBimodule) ha) from R.adjoint_mapFirst R _ ha]
        exact hfin₁ _ (star_mem hac) _
      · rw [show star (R.mapSecond R c hc) =
          R.mapSecond R (star c) (comm_left_adjoint (Y := K.secondBimodule) hc) from
            R.adjoint_mapSecond _ hc (comm_left_adjoint (Y := K.secondBimodule) hc)]
        exact hfin₂ _ (star_mem hcc) _
  obtain ⟨Φ₀, h, hwΦ, hJ⟩ := exists_cyclicSeparating_of_isometry hΩ₂ w hΦc hΦd hjj hj hN hN'
  -- the cone is pulled back
  have hle : ∀ z ∈ h.naturalCone, w z ∈ hΩ₂.naturalCone := by
    have hconv : Convex ℝ {z | w z ∈ hΩ₂.naturalCone} := fun a ha b hb s t hs ht hst => by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [map_add, ← Complex.coe_smul s, ← Complex.coe_smul t, map_smul, map_smul,
        Complex.coe_smul, Complex.coe_smul]
      exact (convex_convexHull ℝ hΩ₂.coneGenerators).closure ha hb hs ht hst
    refine fun z hz => (hΩ₂.standardForm.isClosed_cone.preimage
      w.continuous).closure_subset_iff.2 (convexHull_min ?_ hconv) hz
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨m, hm, hma⟩ := hN a ha
    show w (a (h.subspace.J (a Φ₀))) ∈ hΩ₂.naturalCone
    rw [hma, hJ, hj, hma]
    have := hΩ₂.mul_conjOp_mem_naturalCone hm hwΦ
    rwa [StandardSubspace.conjOp_apply, hΩ₂.J_of_mem_naturalCone hwΦ] at this
  refine ⟨Φ₀, h, fun ξ k hξ hk => h.mem_naturalCone_iff.2 fun z hz => ?_, fun ξ =>
    ⟨cv ξ, fun y => ?_, fun k => (hJ _).trans (hjt ξ k)⟩, ?_, ?_⟩
  · rw [← w.inner_map_map]
    exact hΩ₂.inner_naturalCone_nonneg (hwc ξ hξ k hk) (hle z hz)
  · show cj ξ (u (u.symm (hη.subspace.J (u y)))) = _
    rw [u.apply_symm_apply, hcj, u.symm_apply_apply]
  · refine hΦd.mono (Submodule.span_mono ?_)
    rintro _ ⟨p, rfl⟩
    exact ⟨q p.1.2, p.2.1, hq p.1.2, hT₀ p.2.2, rfl⟩
  · intro ξ L hξ hL Q _ y z hy hz
    choose n hn hnv using fun p => hN (z p) (hz p)
    have hy' : ∀ p, ∃ m ∈ spatialTensor A₁ (V.algebra U hU), ∀ k, v (y p k) = m (v k) := fun p => by
      obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (hy p)
      obtain ⟨m, hm, hm₁, -, -⟩ := hvU x
      exact ⟨m, hm, fun k => by rw [← hx]; exact hm₁ k⟩
    choose m hm hmv using hy'
    have hF : IsPositiveMap hΩ₁ hΩ₂ (HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us)) :=
      fun y z hy hz => map_one_nonneg hξX hη hζ hΩ₁ hΩ₂ _ hξ y z hy hz
    refine (hF.nonneg hm hn (hvc ζ' hζ'.self_mem_naturalCone) hwΦ).trans_eq
      (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    refine (Eq.trans ?_ (w.inner_map_map _ _))
    rw [hnv p, hJ, hj, hnv q, hL]
    refine congrArg (fun t => ⟪n p (hΩ₂.subspace.J (n q (w Φ₀))), t⟫_ℂ) ?_
    refine Eq.trans ?_ (hwt ξ _).symm
    exact congrArg (HilbertTensor.map (1 : X →L[ℂ] X) (ξ.1 ∘L us))
      (((hmv p _).trans (congrArg (m p) ((hvJ _).trans
        (congrArg hΩ₁.subspace.J (hmv q ζ'))))).symm)

end FieldTheoryResults.ConformalNets

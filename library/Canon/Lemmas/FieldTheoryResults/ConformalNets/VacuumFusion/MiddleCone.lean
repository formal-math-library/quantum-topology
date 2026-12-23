/-
The cone that a real gap unit puts on the middle standard space.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCyclic
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Realisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Middle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Reflection

/-!
# The cone of a real gap unit in the vacuum space

A gap unit identifies the middle standard space with the vacuum sector of the identity defect. In
the vacuum space of the circle the upper half of that sector is the arc `[0, 2]`. When the unit
carries a reflecting conjugation `Θ` of the middle space to the modular conjugation, the cone of
the sector becomes the natural cone of a vector of that arc whose conjugation reflects the circle.

## Main results

* `FieldTheoryResults.ConformalNets.exists_middleCone`: the vector, its reflection and its cone.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval (standard isUpper_standard isUpper_leftPart)

/-- A conjugation that keeps the cone of a standard form commutes with its conjugation. -/
theorem conj_J_comm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (S : StandardForm M) {Θ : S.space ≃ₗᵢ⋆[ℂ] S.space}
    (hC : ∀ v, v ∈ S.cone ↔ Θ v ∈ S.cone) (v : S.space) : Θ (S.J v) = S.J (Θ v) := by
  refine S.cone_induction (P := fun v => Θ (S.J v) = S.J (Θ v))
    (isClosed_eq (Θ.continuous.comp S.J.continuous) (S.J.continuous.comp Θ.continuous))
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp [map_smulₛₗ, ha]) (fun ξ hξ => ?_) v
  rw [S.J_of_mem_cone ξ hξ, S.J_of_mem_cone _ ((hC ξ).1 hξ)]

/-- Two conjugations that agree on the two halves of an arc agree on the arc. -/
theorem conjOp_eq_of_halves {A : Net} {C : A.CircleRep} (hA : A.IsConformal)
    {W W₀ : StandardSubspace C.space} {J : Interval} (hJ : J.hi - J.lo < 4) {m : ℝ}
    (h₁ : J.lo < m) (h₂ : m < J.hi) (hJ₁ : (J.initial h₁).hi - (J.initial h₁).lo < 4)
    (hJ₂ : (J.final h₂).hi - (J.final h₂).lo < 4)
    (he₁ : ∀ x, W.conjOp (C.act _ hJ₁ x) = W₀.conjOp (C.act _ hJ₁ x))
    (he₂ : ∀ x, W.conjOp (C.act _ hJ₂ x) = W₀.conjOp (C.act _ hJ₂ x))
    {a : C.space →L[ℂ] C.space} (ha : a ∈ C.algebra J hJ) : W.conjOp a = W₀.conjOp a := by
  let T : C.space →L[ℂ] C.space := LinearMap.mkContinuous
    { toFun := fun v => W₀.J (W.J v)
      map_add' := fun u v => by rw [map_add, map_add]
      map_smul' := fun c v => by
        rw [StandardSubspace.J_smul, StandardSubspace.J_smul, star_star]
        rfl }
    1 fun v => by
      show ‖W₀.J (W.J v)‖ ≤ _
      rw [StandardSubspace.norm_J, StandardSubspace.norm_J, one_mul]
  have hT : ∀ v, T v = W₀.J (W.J v) := fun _ => rfl
  have hcomm : ∀ g, W.conjOp g = W₀.conjOp g → g * T = T * g := fun g h =>
    ContinuousLinearMap.ext fun v => by
      have e := congrArg (fun f : C.space →L[ℂ] C.space => W₀.J (f (W.J v))) h
      simp only [StandardSubspace.conjOp_apply, StandardSubspace.J_J] at e
      simp only [mul_apply_eq_comp, hT]
      exact e.symm
  have hTJ : T ∈ (C.algebra J hJ).commutant := by
    rw [Net.CircleRep.algebra_eq_generated hA J hJ h₁ h₂ hJ₁ hJ₂]
    refine mem_commutant_generated_iff.2 ?_
    rintro g (hg | hg)
    · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
      refine ⟨hcomm _ (he₁ x), ?_⟩
      rw [← map_star]
      exact hcomm _ (he₁ (star x))
    · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
      refine ⟨hcomm _ (he₂ x), ?_⟩
      rw [← map_star]
      exact hcomm _ (he₂ (star x))
  refine ContinuousLinearMap.ext fun v => ?_
  have e := DFunLike.congr_fun (mem_commutant_iff.1 hTJ a ha) (W.J v)
  simp only [mul_apply_eq_comp, hT, StandardSubspace.J_J] at e
  rw [StandardSubspace.conjOp_apply, StandardSubspace.conjOp_apply]
  have e' := congrArg W₀.J e
  rw [StandardSubspace.J_J] at e'
  exact e'.symm

set_option maxHeartbeats 800000 in
-- the chains of intervals make the unification of the embeddings slow
/-- **The cone of a real gap unit.** -/
theorem exists_middleCone {B : Net} {C : B.CircleRep} (hB : B.IsConformal) (hC : C.IsVacuum)
    (hid : (BicolouredNet.identity B).IsDefect)
    [SeparableSpace ((BicolouredNet.identity B).alg standard).space]
    {S : StandardForm (B.alg gluingInterval).alg}
    {S₀ : StandardForm ((BicolouredNet.identity B).alg standard).alg}
    {V : Sector (BicolouredNet.identity B) (BicolouredNet.identity B)}
    (uV : S₀.space ≃ₗᵢ[ℂ] V.space) (huV : IsBimoduleUnitary S₀.toBimodule V.toBimodule uV)
    {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hci : ∀ y, -(2 / 3) ≤ y → c y = y)
    {U : S.space ≃ₗᵢ[ℂ] V.space} (hU : IsGapUnit c d S U)
    {r : Interval.Emb gluingInterval gluingInterval} (hr : ∀ t, (r t : ℝ) = -t)
    {Θ : S.space ≃ₗᵢ⋆[ℂ] S.space} (hΘC : ∀ v, v ∈ S.cone ↔ Θ v ∈ S.cone)
    (hΘ : ∀ x v, Θ (S.rep x v) = S.rep (B.map r (star x)) (Θ v))
    (hUΘ : ∀ v, uV.symm (U (Θ v)) = S₀.J (uV.symm (U v)))
    {Gl Gr Uo : Interval} (hl : Gl.hi - Gl.lo < 4) (hrr : Gr.hi - Gr.lo < 4)
    (hUo : Uo.hi - Uo.lo < 4) (hl₀ : Gl.lo = -1) (hl₁ : Gl.hi = 1) (hr₀ : Gr.lo = 1)
    (hr₁ : Gr.hi = 3) (hUo₀ : Uo.lo = 0) (hUo₁ : Uo.hi = 2) (u : S.space ≃ₗᵢ[ℂ] C.space)
    (β : Interval.Emb gluingInterval Gl) (ρ : Interval.Emb gluingInterval Gr)
    (hβ : ∀ t, (β t : ℝ) = 3 / 2 * t) (hρ : ∀ t, (ρ t : ℝ) = 2 - 3 / 2 * t)
    (hul : ∀ n v, u (S.rep n v) = C.act Gl hl (B.map β n) (u v))
    (hur : ∀ n v, u ((S.right n).unop v) = C.act Gr hrr (B.map ρ n) (u v)) :
    ∃ (η : C.space) (hη : IsCyclicSeparating (C.algebra Uo hUo) η),
      (∀ {I J : Interval} (hI : I.hi - I.lo < 4) (hJ : J.hi - J.lo < 4), 0 ≤ I.lo → I.hi ≤ 2 →
        ∀ (k : ℤ) (f : Interval.Emb I J), (∀ t, (f t : ℝ) = 4 * k - t) →
          ∀ x, hη.subspace.conjOp (C.act I hI x) = C.act J hJ (B.map f (star x))) ∧
      (∀ v, hη.subspace.J (u v) = u (Θ v)) ∧
      (∀ v, uV.symm (U v) ∈ S₀.cone ↔ u v ∈ hη.naturalCone) ∧
      (∀ x, ∃ a ∈ C.algebra Uo hUo, ∀ v,
        u (U.symm (uV (S₀.rep x v))) = a (u (U.symm (uV v)))) ∧
      ∀ a ∈ C.algebra Uo hUo, ∃ x, ∀ v,
        u (U.symm (uV (S₀.rep x v))) = a (u (U.symm (uV v))) := by
  -- the sector in the vacuum space
  let T : V.space ≃ₗᵢ[ℂ] C.space := U.symm.trans u
  have hTU : ∀ v, T (U v) = u v := fun v => congrArg u (U.symm_apply_apply v)
  let G₁ : Interval := ⟨0, 1, by norm_num⟩
  let M : Interval := ⟨1, 2, by norm_num⟩
  let H₁ : Interval := ⟨0, 2 / 3, by norm_num⟩
  let P : Interval := ⟨1 / 3, 1, by norm_num⟩
  have h₁ : G₁.hi - G₁.lo < 4 := by norm_num [G₁]
  have hM : M.hi - M.lo < 4 := by norm_num [M]
  have hP : P.IsBlack := ⟨by norm_num [P], by norm_num [P]⟩
  have g₁U : Uo.lo ≤ G₁.lo ∧ G₁.hi ≤ Uo.hi := by norm_num [G₁, hUo₀, hUo₁]
  have mU : Uo.lo ≤ M.lo ∧ M.hi ≤ Uo.hi := by norm_num [M, hUo₀, hUo₁]
  obtain ⟨k, hk⟩ := exists_upperGapEmb hc hci
  obtain ⟨hcp, -⟩ := id hc
  have hc₀ : c (-1 - 2 / 3) = -1 := by
    rw [hcp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  have hbound : ∀ t ∈ standard.leftPart.oriented.carrier,
      c ((t : ℝ) - 2 / 3) + 1 ∈ H₁.carrier := fun t ht => by
    obtain ⟨a₁, a₂⟩ : -1 ≤ t ∧ t ≤ 1 / 3 := ht
    exact ⟨show (0 : ℝ) ≤ _ by
        linarith [hcp.strictMono.monotone (show -1 - 2 / 3 ≤ t - 2 / 3 by linarith), hc₀],
      show _ ≤ (2 / 3 : ℝ) by
        linarith [hcp.strictMono.monotone (show t - 2 / 3 ≤ -(1 / 3) by linarith),
          hci (-(1 / 3)) (by norm_num)]⟩
  let k₁ : Interval.Emb standard.leftPart.oriented H₁ :=
    Interval.Emb.ofFun (fun t => c (t - 2 / 3) + 1)
      ((hcp.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
      (fun t _ => by rw [deriv_add_const, deriv_comp_sub_const]; exact (hcp.deriv_pos _).ne')
      hbound
  have hk₁p : k₁.IsPreserving := fun a b hab => by
    show c ((a : ℝ) - 2 / 3) + 1 < c ((b : ℝ) - 2 / 3) + 1
    have : (a : ℝ) < b := hab
    linarith [hcp.strictMono (show (a : ℝ) - 2 / 3 < b - 2 / 3 by linarith)]
  have hk₁r : k₁.range = H₁.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (k₁ x).2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 / 3 by norm_num)
      ((hcp.contDiff.continuous.comp (continuous_id.sub continuous_const)).add
        continuous_const).continuousOn
      (show y ∈ Icc (c (-1 - 2 / 3) + 1) (c (1 / 3 - 2 / 3) + 1) by
        rw [hc₀, hci (1 / 3 - 2 / 3) (by norm_num)]
        have h₁ : (0 : ℝ) ≤ y := hy.1
        have h₂ : y ≤ (2 / 3 : ℝ) := hy.2
        exact ⟨by linarith, by linarith⟩)
    exact ⟨⟨x, hx⟩, rfl⟩
  let e₁ : Interval.Emb H₁ G₁ := Interval.affine H₁ G₁
  have he₁ : ∀ t, (e₁ t : ℝ) = 3 / 2 * t := fun t => by
    rw [show (e₁ t : ℝ) = _ from Interval.coe_affine_apply H₁ G₁ t]
    norm_num [H₁, G₁]
  let eM : Interval.Emb P M := Interval.affine P M
  have heM : ∀ t, (eM t : ℝ) = (3 * (t : ℝ) + 1) / 2 := fun t => by
    rw [show (eM t : ℝ) = _ from Interval.coe_affine_apply P M t]
    norm_num [P, M]
    ring
  have hleft : ∀ x w, T (V.upper _ isUpper_leftPart x w) =
      C.act G₁ h₁ (B.map e₁ (B.map k₁ x)) (T w) := fun x w => by
    obtain ⟨v, rfl⟩ := U.surjective w
    rw [← hU.2.1 k hk x v, hTU, hTU, hul]
    have gL : Gl.lo ≤ G₁.lo ∧ G₁.hi ≤ Gl.hi := by norm_num [G₁, hl₀, hl₁]
    rw [← C.act_incl h₁ hl (Interval.Emb.incl gL.1 gL.2) (fun _ => rfl)]
    refine congrArg (fun z => C.act Gl hl z (u v)) ?_
    have key : ∀ y : (B.alg standard.leftPart.oriented).Elements, B.map β (B.map k y) =
        B.map (Interval.Emb.incl gL.1 gL.2) (B.map e₁ (B.map k₁ y)) := fun y => by
      rw [← B.map_comp, ← B.map_comp, ← B.map_comp]
      refine B.map_congr (fun t => ?_) y
      show (β (k t) : ℝ) = e₁ (k₁ t)
      rw [hβ, he₁, hk]
      rfl
    exact key x
  have hblack : ∀ x w, T (V.black P hP x w) = C.act M hM (B.map eM x) (T w) := fun x w => by
    obtain ⟨v, rfl⟩ := U.surjective w
    let q : Interval.Emb P gluingInterval := Interval.Emb.reflect 1
      (by norm_num [P, gluingInterval]) (by norm_num [P, gluingInterval])
    have pG : gluingBlack.lo ≤ P.lo ∧ P.hi ≤ gluingBlack.hi := by norm_num [P, gluingBlack]
    have mG : Gr.lo ≤ M.lo ∧ M.hi ≤ Gr.hi := by norm_num [M, hr₀, hr₁]
    have hb : V.black P hP x (U v) = U ((S.right (B.map q x)).unop v) := by
      rw [hU.1 (B.map q x) v, ← V.black_incl hP isBlack_gluingBlack pG.1 pG.2]
      refine congrArg (fun z => V.black _ isBlack_gluingBlack z (U v)) ?_
      rw [← B.map_comp]
      refine B.map_congr (fun t => ?_) x
      show (t : ℝ) = 1 - (1 - (t : ℝ))
      ring
    rw [hb, hTU, hTU, hur, ← C.act_incl hM hrr (Interval.Emb.incl mG.1 mG.2) (fun _ => rfl),
      ← B.map_comp, ← B.map_comp]
    refine congrArg (fun z => C.act Gr hrr z (u v)) (B.map_congr (fun t => ?_) x)
    show (ρ (q t) : ℝ) = eM t
    rw [hρ, heM]
    show 2 - 3 / 2 * (1 - (t : ℝ)) = _
    ring
  let N := IsNormalMap.range (V.upper _ isUpper_standard) (V.upper_normal _ isUpper_standard)
  have hsl₁ : standard.lo ≤ standard.leftPart.lo := le_refl (-1 : ℝ)
  have hsl₂ : standard.leftPart.hi ≤ standard.hi := show (1 / 3 : ℝ) ≤ 1 by norm_num
  have hPs : P.hi ≤ standard.hi := le_refl (1 : ℝ)
  let φ : ((BicolouredNet.identity B).alg standard).Elements →⋆ₐ[ℂ]
      (C.space →L[ℂ] C.space) :=
    T.conjStarAlgEquiv.toStarAlgHom.comp (V.upper _ isUpper_standard)
  have hφ : IsNormalMap fun z => φ z := by
    have h := (V.upper_normal _ isUpper_standard).compress
      (T.symm.toContinuousLinearEquiv : C.space →L[ℂ] V.space)
      T.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [T.symm.adjoint_eq_symm] at h
  have hφv : ∀ z w, φ z (T w) = T (V.upper _ isUpper_standard z w) := fun z w => by
    show T (V.upper _ isUpper_standard z (T.symm (T w))) = _
    rw [T.symm_apply_apply]
  let j : BiInterval.Emb standard.leftPart standard := BiInterval.Emb.incl hsl₁ hsl₂
  let l : BiInterval.BlackEmb P standard := BiInterval.BlackEmb.incl hP.1 hPs
  have hgen := hid.additivity_black j l <| by
    rw [show j.toEmb.range = Icc (-1 : ℝ) (1 / 3) from Subtype.range_coe,
      show l.toEmb.range = Icc (1 / 3 : ℝ) 1 from Subtype.range_coe]
    exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hup : ∀ x, V.upper _ isUpper_standard ((BicolouredNet.identity B).map j x) =
      V.upper _ isUpper_leftPart x := fun x =>
    V.upper_incl isUpper_leftPart isUpper_standard hsl₁ hsl₂ x
  have hupb : ∀ x, V.upper _ isUpper_standard ((BicolouredNet.identity B).black l x) =
      V.black P hP x := fun x => V.upper_black hP isUpper_standard hPs x
  have hφU : ∀ z, φ z ∈ C.algebra Uo hUo := by
    refine IsNormalMap.apply_mem_of_generators (hgen.2 (subset_generated _)) φ hφ _ ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · refine ⟨(BicolouredNet.identity B).map j x, rfl, ?_⟩
      convert Net.CircleRep.algebra_mono h₁ hUo g₁U.1 g₁U.2
        (C.act_mem_algebra G₁ h₁ (B.map e₁ (B.map k₁ x))) using 1
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨w, rfl⟩ := T.surjective w
      rw [hφv]
      exact (congrArg (fun g => T (g w)) (hup x)).trans (hleft x w)
    · refine ⟨(BicolouredNet.identity B).black l x, rfl, ?_⟩
      convert Net.CircleRep.algebra_mono hM hUo mU.1 mU.2
        (C.act_mem_algebra M hM (B.map eM x)) using 1
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨w, rfl⟩ := T.surjective w
      rw [hφv]
      exact (congrArg (fun g => T (g w)) (hupb x)).trans (hblack x w)
  have hUφ : C.algebra Uo hUo ≤ IsNormalMap.range φ hφ := by
    have hU₁ : (Uo.initial (show Uo.lo < 1 by rw [hUo₀]; norm_num)).hi -
        (Uo.initial (show Uo.lo < 1 by rw [hUo₀]; norm_num)).lo < 4 := by
      simp only [Interval.initial, hUo₀]; norm_num
    have hU₂ : (Uo.final (show 1 < Uo.hi by rw [hUo₁]; norm_num)).hi -
        (Uo.final (show 1 < Uo.hi by rw [hUo₁]; norm_num)).lo < 4 := by
      simp only [Interval.final, hUo₁]; norm_num
    rw [Net.CircleRep.algebra_eq_generated hB Uo hUo _ _ hU₁ hU₂]
    refine generated_le ?_
    rintro z (hz | hz)
    · obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 (Net.CircleRep.algebra_mono hU₁ h₁
        (by simp [G₁, Interval.initial, hUo₀]) (by simp [G₁, Interval.initial]) hz)
      obtain ⟨y₁, rfl⟩ : ∃ y₁, B.map e₁ y₁ = y := ⟨B.map (Interval.affine G₁ H₁) y, by
        rw [← B.map_comp, Interval.affine_comp_affine_self, B.map_id]⟩
      obtain ⟨x, rfl⟩ := hB.map_surjective_of_range k₁ hk₁p hk₁r y₁
      refine IsNormalMap.mem_range.2 ⟨(BicolouredNet.identity B).map j x, ?_⟩
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨w, rfl⟩ := T.surjective w
      rw [hφv]
      exact (congrArg (fun g => T (g w)) (hup x)).trans (hleft x w)
    · obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 (Net.CircleRep.algebra_mono hU₂ hM
        (by simp [M, Interval.final]) (by simp [M, Interval.final, hUo₁]) hz)
      obtain ⟨x, rfl⟩ : ∃ x, B.map eM x = y := ⟨B.map (Interval.affine M P) y, by
        rw [← B.map_comp, Interval.affine_comp_affine_self, B.map_id]⟩
      refine IsNormalMap.mem_range.2 ⟨(BicolouredNet.identity B).black l x, ?_⟩
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨w, rfl⟩ := T.surjective w
      rw [hφv]
      exact (congrArg (fun g => T (g w)) (hupb x)).trans (hblack x w)
  -- the vector
  have hrep : ∀ x v, T (uV (S₀.rep x v)) = φ x (T (uV v)) := fun x v => by
    rw [hφv]
    exact congrArg T (huV.1 x v)
  have hmem : ∀ x, ∃ a ∈ C.algebra Uo hUo, ∀ v, T (uV (S₀.rep x v)) = a (T (uV v)) := fun x =>
    ⟨φ x, hφU x, hrep x⟩
  have hmem' : ∀ a ∈ C.algebra Uo hUo, ∃ x, ∀ v, T (uV (S₀.rep x v)) = a (T (uV v)) :=
    fun a ha => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 (hUφ ha)
      exact ⟨x, hrep x⟩
  obtain ⟨η, hη, hJ, hcone⟩ := exists_cyclicSeparating_of_standard S₀ (uV.trans T) hmem hmem'
  have huvv : ∀ v, T (uV (uV.symm (U v))) = u v := fun v => by
    rw [uV.apply_symm_apply, hTU]
  have hJu : ∀ v, hη.subspace.J (u v) = u (Θ v) := fun v => by
    rw [← huvv v, ← huvv (Θ v), hUΘ]
    exact hJ (uV.symm (U v))
  refine ⟨η, hη, ?_, hJu, fun v => by rw [← huvv v]; exact hcone _, hmem, hmem'⟩
  -- the reflection
  obtain ⟨η₀, hη₀, hrefl⟩ := exists_cyclicSeparating_arc hB hC hUo hUo₀ hUo₁
  let L₁ : Interval := ⟨-1, 0, by norm_num⟩
  let M' : Interval := ⟨2, 3, by norm_num⟩
  have hL₁ : L₁.hi - L₁.lo < 4 := by norm_num [L₁]
  have hM' : M'.hi - M'.lo < 4 := by norm_num [M']
  have hrstar : ∀ n v, Θ ((S.right n).unop v) = (S.right (B.map r (star n))).unop (Θ v) := by
    intro n v
    rw [S.right_apply, S.right_apply, conj_J_comm S hΘC, hΘ, conj_J_comm S hΘC, star_star,
      B.map_star, star_star]
  have hconjl : ∀ n, hη.subspace.conjOp (C.act Gl hl (B.map β n)) =
      C.act Gl hl (B.map β (B.map r (star n))) := fun n => ContinuousLinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ : ∃ v, u (Θ v) = w := ⟨Θ.symm (u.symm w), by simp⟩
    rw [StandardSubspace.conjOp_apply, ← hJu, StandardSubspace.J_J, ← hul, hJu, hΘ, hul, ← hJu]
  have hconjr : ∀ n, hη.subspace.conjOp (C.act Gr hrr (B.map ρ n)) =
      C.act Gr hrr (B.map ρ (B.map r (star n))) := fun n => ContinuousLinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ : ∃ v, u (Θ v) = w := ⟨Θ.symm (u.symm w), by simp⟩
    rw [StandardSubspace.conjOp_apply, ← hJu, StandardSubspace.J_J, ← hur, hJu, hrstar, hur, ← hJu]
  let f₁ : Interval.Emb G₁ L₁ := Interval.Emb.reflect 0 (by norm_num [G₁, L₁]) (by norm_num [G₁, L₁])
  let f₂ : Interval.Emb M M' := Interval.Emb.reflect 4 (by norm_num [M, M']) (by norm_num [M, M'])
  have hh₁ : ∀ x, hη.subspace.conjOp (C.act G₁ h₁ x) = hη₀.subspace.conjOp (C.act G₁ h₁ x) :=
    fun x => by
    have hG : gluingInterval.lo ≤ H₁.lo ∧ H₁.hi ≤ gluingInterval.hi := by
      norm_num [H₁, gluingInterval]
    have gL : Gl.lo ≤ G₁.lo ∧ G₁.hi ≤ Gl.hi := by norm_num [G₁, hl₀, hl₁]
    have lL : Gl.lo ≤ L₁.lo ∧ L₁.hi ≤ Gl.hi := by norm_num [L₁, hl₀, hl₁]
    rw [hrefl h₁ hL₁ (le_refl (0 : ℝ)) (show (1 : ℝ) ≤ 2 by norm_num) 0 f₁ (fun t => by
      show 0 - (t : ℝ) = _
      norm_num)]
    let n : (B.alg gluingInterval).Elements :=
      B.map (Interval.Emb.incl hG.1 hG.2) (B.map (Interval.affine G₁ H₁) x)
    have hn : C.act Gl hl (B.map β n) = C.act G₁ h₁ x := by
      rw [← C.act_incl h₁ hl (Interval.Emb.incl gL.1 gL.2) (fun _ => rfl), ← B.map_comp,
        ← B.map_comp]
      refine congrArg (C.act Gl hl) (B.map_congr (fun t => ?_) x)
      show (β _ : ℝ) = t
      rw [hβ]
      show 3 / 2 * (Interval.affine G₁ H₁ t : ℝ) = t
      rw [Interval.coe_affine_apply]
      norm_num [G₁, H₁]
      ring
    rw [← hn, hconjl, ← C.act_incl hL₁ hl (Interval.Emb.incl lL.1 lL.2) (fun _ => rfl)]
    simp only [n, ← B.map_star, ← B.map_comp]
    refine congrArg (C.act Gl hl) (B.map_congr (fun t => ?_) _)
    show (β (r _) : ℝ) = 0 - (t : ℝ)
    rw [hβ, hr]
    show 3 / 2 * -(Interval.affine G₁ H₁ t : ℝ) = _
    rw [Interval.coe_affine_apply]
    norm_num [G₁, H₁]
    ring
  have hh₂ : ∀ x, hη.subspace.conjOp (C.act M hM x) = hη₀.subspace.conjOp (C.act M hM x) :=
    fun x => by
    have hG : gluingInterval.lo ≤ H₁.lo ∧ H₁.hi ≤ gluingInterval.hi := by
      norm_num [H₁, gluingInterval]
    have mG : Gr.lo ≤ M.lo ∧ M.hi ≤ Gr.hi := by norm_num [M, hr₀, hr₁]
    have mG' : Gr.lo ≤ M'.lo ∧ M'.hi ≤ Gr.hi := by norm_num [M', hr₀, hr₁]
    rw [hrefl hM hM' (show (0 : ℝ) ≤ 1 by norm_num) (le_refl (2 : ℝ)) 1 f₂ (fun t => by
      show 4 - (t : ℝ) = _
      norm_num)]
    let q : Interval.Emb M H₁ := Interval.Emb.ofFun (fun t => 2 / 3 * (2 - t))
      (contDiff_const.mul (contDiff_const.sub contDiff_id)) (fun t _ => by simp)
      (fun t ht => by
        simp only [Interval.carrier, M, H₁, mem_Icc] at ht ⊢
        constructor <;> linarith)
    let n : (B.alg gluingInterval).Elements :=
      B.map (Interval.Emb.incl hG.1 hG.2) (B.map q x)
    have hn : C.act Gr hrr (B.map ρ n) = C.act M hM x := by
      rw [← C.act_incl hM hrr (Interval.Emb.incl mG.1 mG.2) (fun _ => rfl), ← B.map_comp,
        ← B.map_comp]
      refine congrArg (C.act Gr hrr) (B.map_congr (fun t => ?_) x)
      show (ρ _ : ℝ) = t
      rw [hρ]
      show 2 - 3 / 2 * (2 / 3 * (2 - (t : ℝ))) = t
      ring
    rw [← hn, hconjr, ← C.act_incl hM' hrr (Interval.Emb.incl mG'.1 mG'.2) (fun _ => rfl)]
    simp only [n, ← B.map_star, ← B.map_comp]
    refine congrArg (C.act Gr hrr) (B.map_congr (fun t => ?_) _)
    show (ρ (r _) : ℝ) = 4 - (t : ℝ)
    rw [hρ, hr]
    show 2 - 3 / 2 * -(2 / 3 * (2 - (t : ℝ))) = _
    ring
  intro I J hI hJ hI₀ hI₂ k f hf x
  have ha : C.act I hI x ∈ C.algebra Uo hUo :=
    Net.CircleRep.algebra_mono hI hUo (by rw [hUo₀]; exact hI₀) (by rw [hUo₁]; exact hI₂)
      (C.act_mem_algebra I hI x)
  rw [← hrefl hI hJ hI₀ hI₂ k f hf x]
  have hm₁ : Uo.lo < 1 := by rw [hUo₀]; norm_num
  have hm₂ : 1 < Uo.hi := by rw [hUo₁]; norm_num
  refine conjOp_eq_of_halves hB hUo hm₁ hm₂ (by simp only [Interval.initial, hUo₀]; norm_num)
    (by simp only [Interval.final, hUo₁]; norm_num) (fun y => ?_) (fun y => ?_) ha
  · rw [← C.act_incl _ h₁ (Interval.Emb.incl (I := Uo.initial hm₁) (J := G₁)
      (by simp [G₁, Interval.initial, hUo₀]) (by simp [G₁, Interval.initial])) (fun _ => rfl) y]
    exact hh₁ _
  · rw [← C.act_incl _ hM (Interval.Emb.incl (I := Uo.final hm₂) (J := M)
      (by simp [M, Interval.final]) (by simp [M, Interval.final, hUo₁])) (fun _ => rfl) y]
    exact hh₂ _

end FieldTheoryResults.ConformalNets

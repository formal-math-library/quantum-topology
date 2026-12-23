/-
Naturality of left identity sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.TwistedCalculus
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Quasi
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Realisation
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# Naturality of left identity sectors

Fused on the left with a vacuum sector of the white net, a sector `H` from `D` to `E` is `H` read
through a collapse of the gap on each half, and a left identity sector is a standard space read
through any such collapse. So fusing `H` above with the identity sector of `D`, and the fused
sector below with that of `E`, give equivalent sectors.

## Main results

* `FieldTheoryResults.ConformalNets.quasiIdentity_intertwines`: what the quasi-identity intertwines.
* `FieldTheoryResults.ConformalNets.exists_horizontal_vacuum`: horizontal fusion with the vacuum.
* `FieldTheoryResults.ConformalNets.isTwistedStandard_of_inner`: twists by inner automorphisms.
* `FieldTheoryResults.ConformalNets.isTwistedStandard_of_collapse`: identity sectors and collapses.
* `FieldTheoryResults.ConformalNets.leftIdentity_natural`: naturality.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Twisted

variable {H₁ K₁ L₁ E₁ : Type}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  {M : VonNeumannAlgebra H₁} {P : VonNeumannAlgebra L₁} {Q : VonNeumannAlgebra E₁}
  {N : VonNeumannAlgebra K₁}

/-- A fusion whose first factor is twisted standard is the second factor, twisted on the left. -/
theorem exists_unitary_fusion_twisted_left {X : Bimodule M N} {Y : Bimodule N Q}
    {S : StandardForm N} {α : NormalStarAlgHom M N}
    (hX : X.IsTwistedStandard S α (NormalStarAlgHom.id _)) {T : StandardForm N}
    (R : RelativeTensorProduct T X Y) {Z : Bimodule M Q}
    (hR : R.toBimodule.IsUnitarilyEquivalent Z) :
    ∃ U : Y.space ≃ₗᵢ[ℂ] Z.space, (∀ x v, U (Y.left (α x) v) = Z.left x (U v)) ∧
      ∀ y v, U ((Y.right y).unop v) = (Z.right y).unop (U v) := by
  obtain ⟨W, hl, hr⟩ := hX
  obtain ⟨j, hj⟩ := hR
  obtain ⟨V, hVl, -, hVr, -⟩ := T.exists_unitary S
  have hU : ∀ y v, V.trans W ((T.right y).unop v) = (X.right y).unop (V.trans W v) :=
    fun y v => (congrArg W (hVr y v)).trans (hr y (V v))
  obtain ⟨U, h⟩ := exists_isFirstUnit (M := ⟨_, M⟩) (N := ⟨_, N⟩) (P := ⟨_, Q⟩) hU R j
  have hn := fun x v => (congrArg W (hVl (α x) v)).trans (hl x (V v))
  exact ⟨U, fun x v => (h.intertwines hU hj (hn x) v).1,
    fun y v => (h.intertwines hU hj (hn 1) v).2 y⟩

/-- A fusion whose second factor is twisted standard is the first factor, twisted on the
right. -/
theorem exists_unitary_fusion_twisted_right {X : Bimodule M P} {Y : Bimodule P N}
    {S : StandardForm N} {β : NormalStarAlgHom P N}
    (hY : Y.IsTwistedStandard S β (NormalStarAlgHom.id _))
    (hβ : Function.Bijective β.toStarAlgHom) {T : StandardForm P}
    (R : RelativeTensorProduct T X Y) {Z : Bimodule M N}
    (hR : R.toBimodule.IsUnitarilyEquivalent Z) :
    ∃ U : X.space ≃ₗᵢ[ℂ] Z.space, (∀ x v, U (X.left x v) = Z.left x (U v)) ∧
      ∀ y v, U ((X.right y).unop v) = (Z.right (β y)).unop (U v) := by
  obtain ⟨W, hl, hr⟩ := hY
  obtain ⟨j, hj⟩ := hR
  obtain ⟨V, hVl, -, hVr, -⟩ := T.exists_unitary (S.pullback β hβ)
  have hU : ∀ n v, V.trans W (T.rep n v) = Y.left n (V.trans W v) :=
    fun n v => (congrArg W (hVl n v)).trans (hl n (V v))
  obtain ⟨U, h⟩ := exists_isSecondUnit (M := ⟨_, M⟩) (N := ⟨_, P⟩) (P := ⟨_, N⟩) hU R j
  have hn := fun y v => (congrArg W (hVr y v)).trans (hr (β y) (V v))
  exact ⟨U, fun x v => (h.intertwines hj (hn 1) v).2 x,
    fun y v => (h.intertwines hj (hn y) v).1⟩

/-- A unitary intertwining two right actions on generators intertwines them. -/
theorem intertwine_right_of_generators {H₂ L₂ : Type}
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
    {M' : VonNeumannAlgebra H₂} {P' : VonNeumannAlgebra L₂} {X : Bimodule M' P'}
    {Y : Bimodule M P} (β : NormalStarAlgHom P P') (U : X.space ≃ₗᵢ[ℂ] Y.space)
    {G : Set P.toStarSubalgebra} (hG : ∀ z ∈ G, star z ∈ G)
    (hgen : P ≤ generated (Subtype.val '' G))
    (h : ∀ z ∈ G, ∀ v, U ((X.right (β z)).unop v) = (Y.right z).unop (U v)) (y : P.toStarSubalgebra)
    (v : X.space) : U ((X.right (β y)).unop v) = (Y.right y).unop (U v) := by
  obtain ⟨i, hi⟩ := exists_conjugation X.space
  obtain ⟨j, hj⟩ := exists_conjugation Y.space
  let X' := X.conjugate i hi
  let Y' := Y.conjugate j hj
  let U' : X'.space ≃ₗᵢ[ℂ] Y'.space := (i.trans U).trans j
  have hX : ∀ z w, X'.left z w = i ((X.right (star z)).unop (i w)) := fun z w =>
    X.conjugate_left_apply i hi z w
  have hY : ∀ z w, Y'.left z w = j ((Y.right (star z)).unop (j w)) := fun z w =>
    Y.conjugate_left_apply j hj z w
  have hU' : ∀ w, U' w = j (U (i w)) := fun w => rfl
  have onG : ∀ z ∈ G, ∀ w, U' (X'.left (β z) w) = Y'.left z (U' w) := fun z hz w => by
    refine ((hU' _).trans (congrArg (fun t => j (U (i t))) (hX _ w))).trans
      (Eq.trans ?_ ((congrArg (Y'.left z) (hU' w)).trans (hY z _)).symm)
    refine congrArg j ((congrArg U (hi _)).trans (Eq.trans ?_ (congrArg (Y.right (star z)).unop
      (hj _)).symm))
    exact (congrArg (fun t => U ((X.right t).unop (i w)))
      (StarHomClass.map_star β.toStarAlgHom z).symm).trans (h _ (hG z hz) (i w))
  have key : ∀ z, (U'.toContinuousLinearEquiv : X'.space →L[ℂ] Y'.space) ∘L X'.left (β z) =
      Y'.left z ∘L (U'.toContinuousLinearEquiv : X'.space →L[ℂ] Y'.space) := fun z =>
    IsNormalMap.comp_eq_comp_of_generators (Q := P) hgen (X'.left.comp β.toStarAlgHom) Y'.left
      (X'.left_normal.comp β) Y'.left_normal _
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, rfl, ContinuousLinearMap.ext (onG z hz),
          ContinuousLinearMap.ext (onG _ (hG z hz))⟩) z
  have h₁ : U' (X'.left (β (star y)) (i v)) = Y'.left (star y) (U' (i v)) :=
    DFunLike.congr_fun (key (star y)) (i v)
  have e₁ : U' (X'.left (β (star y)) (i v)) = j (U ((X.right (β y)).unop v)) := by
    refine ((hU' _).trans (congrArg (fun t => j (U (i t))) (hX _ _))).trans
      (congrArg j (congrArg U ((hi _).trans ?_)))
    exact congrArg₂ (fun a b => (X.right a).unop b)
      ((congrArg star (StarHomClass.map_star β.toStarAlgHom y)).trans (star_star _)) (hi v)
  have e₂ : Y'.left (star y) (U' (i v)) = j ((Y.right y).unop (U v)) := by
    refine ((congrArg (Y'.left (star y)) (hU' _)).trans (hY _ _)).trans (congrArg j ?_)
    exact congrArg₂ (fun a b => (Y.right a).unop b) (star_star _)
      ((hj _).trans (congrArg U (hi v)))
  exact j.injective (e₁.symm.trans (h₁.trans e₂))

end Twisted

variable {A B : Net} {D E F G : BicolouredNet A B}

/-- A bijection from the fused defect acting on its generators through a collapse. -/
def IsCollapseHom (φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F) {c : ℝ → ℝ}
    (hc : IsGapCollapse c) (α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg) :
    Prop :=
  Function.Bijective α.toStarAlgHom ∧
    (∀ x, α (φ.left standard x) = D.white (hc.1.standardEmb.compWhite standard.leftUnit) x) ∧
      ∀ y, α (φ.right standard y) = D.map (hc.1.standardEmb.comp standard.rightIncl) y

/-- Every collapse gives such a bijection. -/
theorem exists_isCollapseHom (hA : A.IsConformal) (hD : D.IsDefect)
    (hV : ∃ K : Sector D D, K.IsVacuum)
    (φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F) {c : ℝ → ℝ} (hc : IsGapCollapse c) :
    ∃ α, IsCollapseHom φ hc α := by
  obtain ⟨κ, hκ₁, hκ₂⟩ := φ.exists_iso hA (BicolouredNet.leftUnitFusion hA hD hV)
  let σ : NormalStarAlgHom ((D.padded unitGap 0).alg standard).alg (D.alg standard).alg :=
    (D.map_oriented hc.1.standardEmb).toNormalStarAlgHom rfl
  refine ⟨σ.comp (κ.hom standard), (hc.1.bijective_map D).comp (κ.bijective standard),
    fun x => ?_, fun y => ?_⟩
  · show D.map hc.1.standardEmb (κ.hom standard (φ.left standard x)) = _
    rw [hκ₁]
    exact (D.map_white hc.1.standardEmb standard.leftUnit x).symm
  · show D.map hc.1.standardEmb (κ.hom standard (φ.right standard y)) = _
    rw [hκ₂]
    exact (D.map_comp hc.1.standardEmb standard.rightIncl y).symm

/-- A vacuum sector read through a map that an inner automorphism takes to `α` on generators is
a standard space read through `α`. -/
theorem isTwistedStandard_of_inner {H : Sector D D} (hH : H.IsVacuum) {L : Sector F D}
    (U : H.space ≃ₗᵢ[ℂ] L.space)
    (h₃ : ∀ x v, U (H.lower _ isLower_standard_reverse x v) =
      L.lower _ isLower_standard_reverse x (U v))
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    {u : (D.alg standard).Elements} (hu : u ∈ unitary (D.alg standard).Elements)
    {G : Set (F.alg standard).Elements} (hG : ∀ z ∈ G, star z ∈ G)
    (hgen : (F.alg standard).alg ≤ generated (Subtype.val '' G))
    (hθ : ∀ z ∈ G, ∀ v, ∃ y, α z * u = u * y ∧
      U (H.upper _ isUpper_standard y v) = L.upper _ isUpper_standard z (U v))
    (S : StandardForm (D.alg standard).alg) :
    L.toBimodule.IsTwistedStandard S α (NormalStarAlgHom.id _) := by
  let π := H.upper _ isUpper_standard
  have hR : π u ∈ unitary (H.space →L[ℂ] H.space) :=
    ⟨by rw [← StarHomClass.map_star π, ← _root_.map_mul, hu.1, _root_.map_one],
      by rw [← StarHomClass.map_star π, ← _root_.map_mul, hu.2, _root_.map_one]⟩
  let R : H.space ≃ₗᵢ[ℂ] H.space := Unitary.linearIsometryEquiv ⟨π u, hR⟩
  let V : H.space ≃ₗᵢ[ℂ] L.space := R.symm.trans U
  have onG : ∀ z ∈ G, (V.toContinuousLinearEquiv : H.space →L[ℂ] L.space) ∘L π (α z) =
      L.upper _ isUpper_standard z ∘L (V.toContinuousLinearEquiv : H.space →L[ℂ] L.space) := by
    intro z hz
    ext v
    obtain ⟨w, rfl⟩ := R.surjective v
    obtain ⟨y, hy, hy'⟩ := hθ z hz w
    show U (R.symm (π (α z) (R w))) = L.upper _ isUpper_standard z (U (R.symm (R w)))
    rw [R.symm_apply_apply, ← hy']
    refine congrArg U (R.injective ?_)
    rw [R.apply_symm_apply]
    exact (DFunLike.congr_fun (map_mul π _ _) w).symm.trans
      ((congrArg (fun z => π z w) hy).trans (DFunLike.congr_fun (map_mul π _ _) w))
  have hup : ∀ z v, V (π (α z) v) = L.upper _ isUpper_standard z (V v) :=
    fun z => DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators (Q := (F.alg standard).alg)
      hgen (π.comp α.toStarAlgHom) (L.upper _ isUpper_standard)
      (isNormalMap_comp (φ := fun x => α.toStarAlgHom x) α.isNormal (H.upper_normal _ _))
      (L.upper_normal _ _) (V.toContinuousLinearEquiv : H.space →L[ℂ] L.space)
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, rfl, onG z hz, onG _ (hG z hz)⟩) z)
  have hlow : ∀ y v, V (H.lower _ isLower_standard_reverse (D.map standard.flip y) v) =
      L.lower _ isLower_standard_reverse (D.map standard.flip y) (V v) := fun y v => by
    obtain ⟨w, rfl⟩ := R.surjective v
    show U (R.symm (H.lower _ isLower_standard_reverse (D.map standard.flip y) (R w))) = _
    rw [show H.lower _ isLower_standard_reverse (D.map standard.flip y) (R w) =
        R (H.lower _ isLower_standard_reverse (D.map standard.flip y) w) from
      (DFunLike.congr_fun (H.toBimodule.left_right_comm u y) w).symm, R.symm_apply_apply]
    exact (h₃ _ w).trans (congrArg (fun t => L.lower _ isLower_standard_reverse _ (U t))
      (R.symm_apply_apply w).symm)
  obtain ⟨T, U₀, hTl, hTr⟩ := hH
  obtain ⟨W, hWl, -, hWr, -⟩ := S.exists_unitary T
  exact ⟨(W.trans U₀).trans V,
    fun z v => ((congrArg (fun w => V (U₀ w)) (hWl (α z) v)).trans
      (congrArg V (hTl (α z) (W v)))).trans (hup z (U₀ (W v))),
    fun y v => ((congrArg (fun w => V (U₀ w)) (hWr y v)).trans
      (congrArg V (hTr y (W v)))).trans (hlow y (U₀ (W v)))⟩

/-- **An identity sector is a standard space read through any collapse.** -/
theorem isTwistedStandard_of_collapse (hD : HasInnerCollapses D)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L : Sector F D}
    (h : L.IsLeftIdentity φ) {c : ℝ → ℝ} (hc : IsGapCollapse c)
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    (hα : IsCollapseHom φ hc α) (S : StandardForm (D.alg standard).alg) :
    L.toBimodule.IsTwistedStandard S α (NormalStarAlgHom.id _) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  have hΦg := isGapCollapse_of_isLeftCollapse hΦ
  obtain ⟨u, hu, hθ⟩ := hD hΦg hc
  obtain ⟨G, hG, hgen, hmem⟩ := Sector.generators_fusion φ standard
  refine isTwistedStandard_of_inner hH U h₃ hu hG hgen (fun z hz v => ?_) S
  rcases hmem z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨_, (congrArg (· * u) ((hα.2.1 x).trans
      (D.map_white hc.1.standardEmb standard.leftUnit x))).trans
        (hθ (D.white standard.leftUnit x)), ?_⟩
    refine Eq.trans ?_ (h₁ x v)
    refine congrArg (fun e => U (H.upper _ isUpper_standard e v)) ((D.map_white _ _ x).symm.trans
      (congrArg (fun e => D.white e x) (WhiteEmb.ext (funext fun t => Subtype.ext ?_))))
    refine Eq.trans (congrArg Φ ?_) (hl t).symm
    show standard.leftPart.sign * (t : ℝ) + -(unitGap : ℝ) + 1 / 3 = (t : ℝ) - 1 / 3
    rw [show standard.leftPart.sign = (1 : ℝ) from rfl, coe_unitGap]
    ring
  · refine ⟨_, (congrArg (· * u) ((hα.2.2 y).trans
      (D.map_comp hc.1.standardEmb standard.rightIncl y))).trans
        (hθ (D.map standard.rightIncl y)), ?_⟩
    refine Eq.trans ?_ (h₂ y v)
    exact congrArg (fun e => U (H.upper _ isUpper_standard e v)) ((D.map_comp _ _ y).symm.trans
      (congrArg (fun e => D.map e y) (Emb.ext (funext fun t => Subtype.ext (hr t).symm))))

/-- The white part above, read through a collapse, acts through the gluing interval. -/
theorem upper_white_collapse {H : Sector D E} {c : ℝ → ℝ} (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    {k : Interval.Emb standard.leftPart.oriented gluingInterval}
    (hk : ∀ t, (k t : ℝ) = c ((t : ℝ) - 2 / 3) + 1)
    (x : (A.alg standard.leftPart.oriented).Elements) :
    H.upper _ isUpper_standard (D.white (hc.1.standardEmb.compWhite standard.leftUnit) x) =
      H.secondBimodule.left (A.map k x) := by
  obtain ⟨hcp, -⟩ := id hc
  let J₀ : Interval := ⟨-1, -(1 / 3), by norm_num⟩
  have hJ₀ : J₀.IsWhite := ⟨by norm_num [J₀], by norm_num [J₀]⟩
  have h₀ : c (-1 - 2 / 3) = -1 := by
    rw [hcp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  let q : Interval.Emb standard.leftPart.oriented J₀ := Interval.Emb.ofFun
    (fun t => c (t - 2 / 3)) (hcp.contDiff.comp (contDiff_id.sub contDiff_const))
    (fun t _ => by rw [deriv_comp_sub_const]; exact (hcp.deriv_pos _).ne')
    fun t (ht : t ∈ Set.Icc (-1 : ℝ) (1 / 3)) =>
      ⟨show (-1 : ℝ) ≤ c (t - 2 / 3) from h₀ ▸ hcp.strictMono.monotone (by linarith [ht.1]),
        (hcp.strictMono.monotone (show t - 2 / 3 ≤ -(1 / 3) by linarith [ht.2])).trans_eq
          (hid _ (by norm_num))⟩
  rw [show hc.1.standardEmb.compWhite standard.leftUnit =
    (WhiteEmb.incl (J := J₀) (I := standard) (le_refl (-1 : ℝ)) hJ₀.2).comp q from
      WhiteEmb.ext (funext fun t => Subtype.ext (by
        show c (standard.leftPart.sign * (t : ℝ) + -(unitGap : ℝ)) = c ((t : ℝ) - 2 / 3)
        rw [show standard.leftPart.sign = (1 : ℝ) from rfl, coe_unitGap, one_mul, sub_eq_add_neg]))]
  refine (congrArg (H.upper _ isUpper_standard)
    (D.white_comp (WhiteEmb.incl (le_refl (-1 : ℝ)) hJ₀.2) q x)).trans
    ((H.upper_white hJ₀ isUpper_standard (le_refl (-1 : ℝ)) _).trans
      ((H.white_incl hJ₀ isWhite_gluingWhite (show (-5 / 3 : ℝ) ≤ -1 by norm_num)
        (show (-(1 / 3) : ℝ) ≤ -1 / 3 by norm_num) _).symm.trans
          (congrArg (H.white _ isWhite_gluingWhite) ?_)))
  refine (A.map_comp _ q x).symm.trans
    ((A.map_congr (fun t => ?_) x).trans (A.map_comp toGluingWhite k x))
  show c ((t : ℝ) - 2 / 3) = (k t : ℝ) + -1
  rw [hk]
  ring

/-- The white part below, read through a collapse, acts through the gluing interval. -/
theorem lower_white_collapse {H : Sector D E} {d : ℝ → ℝ} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → d y = y)
    {k : Interval.Emb standard.reverse.leftPart.oriented gluingInterval}
    (hk : ∀ t, (k t : ℝ) = -1 - d (-(t : ℝ) - 2 / 3))
    {l : WhiteEmb standard.reverse.leftPart.oriented standard.reverse}
    (hl : ∀ t, (l.toFun t : ℝ) = d (-(t : ℝ) - 2 / 3))
    (x : (A.alg standard.reverse.leftPart.oriented).Elements) :
    H.lower _ isLower_standard_reverse (E.white l x) = H.secondBimodule.left (A.map k x) := by
  obtain ⟨hdp, -⟩ := id hd
  have h₀ : d (-1 - 2 / 3) = -1 := by
    rw [hdp.apply_of_le _ (by rw [coe_unitGap]), coe_unitGap]
    ring
  have hderiv : ∀ t, deriv (fun t => d (-t - 2 / 3)) t = -deriv d (-t - 2 / 3) := fun t => by
    have e₀ : HasDerivAt (fun t : ℝ => -t - 2 / 3) (-1) t :=
      ((hasDerivAt_id t).neg).sub_const (2 / 3)
    rw [show deriv (fun t => d (-t - 2 / 3)) t = _ from
      (((hdp.contDiff.differentiable (by simp)) (-t - 2 / 3)).hasDerivAt.comp t e₀).deriv]
    ring
  let J₁ : Interval := ⟨-(5 / 3), -1, by norm_num⟩
  have hJ₁ : J₁.IsWhite := ⟨by norm_num [J₁], by norm_num [J₁]⟩
  let q : Interval.Emb standard.reverse.leftPart.oriented J₁ := Interval.Emb.ofFun
    (fun t => -2 - d (-t - 2 / 3))
    (contDiff_const.sub (hdp.contDiff.comp (contDiff_id.neg.sub contDiff_const)))
    (fun t _ => by
      rw [deriv_const_sub, hderiv, neg_neg]
      exact (hdp.deriv_pos _).ne')
    fun t ht => by
      obtain ⟨h₁, h₂⟩ : -(1 / 3) ≤ t ∧ t ≤ 1 := by
        simpa [BiInterval.oriented, standard, leftPart, reverse, Interval.carrier] using ht
      exact ⟨show (-(5 / 3) : ℝ) ≤ -2 - d (-t - 2 / 3) by
          linarith [hdp.strictMono.monotone (show -t - 2 / 3 ≤ -(1 / 3) by linarith),
            hid (-(1 / 3)) (by norm_num)],
        show -2 - d (-t - 2 / 3) ≤ -1 by
          linarith [hdp.strictMono.monotone (show -1 - 2 / 3 ≤ -t - 2 / 3 by linarith), h₀]⟩
  have hb₁ : standard.reverse.lo ≤ -2 - J₁.hi := show (-1 : ℝ) ≤ -2 - -1 by norm_num
  rw [show l = (WhiteEmb.below hJ₁.1 hb₁).comp q from
    WhiteEmb.ext (funext fun t => Subtype.ext ((hl t).trans
      (show d (-(t : ℝ) - 2 / 3) = -2 - (-2 - d (-(t : ℝ) - 2 / 3)) by ring)))]
  refine (congrArg (H.lower _ isLower_standard_reverse)
    (E.white_comp (WhiteEmb.below hJ₁.1 hb₁) q x)).trans
    ((H.lower_white hJ₁ isLower_standard_reverse hb₁ _).trans
      ((H.white_incl hJ₁ isWhite_gluingWhite (show (-5 / 3 : ℝ) ≤ -(5 / 3) by norm_num)
        (show (-1 : ℝ) ≤ -1 / 3 by norm_num) _).symm.trans
          (congrArg (H.white _ isWhite_gluingWhite) ?_)))
  refine (A.map_comp _ q x).symm.trans
    ((A.map_congr (fun t => ?_) x).trans (A.map_comp toGluingWhite k x))
  show -2 - d (-(t : ℝ) - 2 / 3) = (k t : ℝ) + -1
  rw [hk]
  ring

/-- **The quasi-identity of a realised fusion reads a sector through the collapses of its gap
unit.** -/
theorem IsRealisedBy.quasiIdentity_intertwines {c d : ℝ → ℝ} (hc : IsGapCollapse c)
    (hd : IsGapCollapse d) (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E G}
    {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    {S : StandardForm (A.alg gluingInterval).alg} {U₀ : S.space ≃ₗᵢ[ℂ] V.space}
    (hU₀ : IsGapUnit c d S U₀) {H : Sector D E} {W : Sector F G}
    {R : RelativeTensorProduct S V.firstBimodule H.secondBimodule}
    {U₁ : R.toBimodule.space ≃ₗᵢ[ℂ] W.space}
    (hU₁ : IsRealisedBy φ ψ (⟨S, R⟩ : Sector.Gluing V H) W U₁) {U : H.space ≃ₗᵢ[ℂ] W.space}
    (hU : IsFirstUnit (X := V.firstBimodule) (Y := H.secondBimodule) U₀ R U₁ U)
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    {β : NormalStarAlgHom (G.alg standard).alg (E.alg standard).alg}
    (hα : IsCollapseHom φ hc α) (hβ : IsCollapseHom ψ hd β) :
    (∀ x v, U (H.toBimodule.left (α x) v) = W.toBimodule.left x (U v)) ∧
      ∀ y v, U ((H.toBimodule.right (β y)).unop v) = (W.toBimodule.right y).unop (U v) := by
  obtain ⟨hR, hk, hk'⟩ := hU₀
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hU₁
  obtain ⟨k, hkc⟩ := exists_upperGapEmb hc hid
  obtain ⟨k', hkd⟩ := exists_lowerGapEmb hd hid'
  have hφl : ∀ x v, U (H.upper _ isUpper_standard (α (φ.left standard x)) v) =
      W.upper _ isUpper_standard (φ.left standard x) (U v) := fun x v => by
    refine Eq.trans ?_ (hU.apply_first hR
      (Sector.upper_comp_mem_boundedVectors ⟨S, R⟩ x (unitVector U₀ hR))
      (fun v => hk k hkc x v) (k₁ x) v).symm
    rw [hα.2.1]
    exact congrArg (fun T : H.space →L[ℂ] H.space => U (T v)) (upper_white_collapse hc hid hkc x)
  have hφr : ∀ y v, U (H.upper _ isUpper_standard (α (φ.right standard y)) v) =
      W.upper _ isUpper_standard (φ.right standard y) (U v) := fun y v => by
    refine Eq.trans ?_ (hU.apply_second hR (k₂ y) v).symm
    have e₀ : H.upper _ isUpper_standard (α (φ.right standard y)) =
        H.upper _ isUpper_rightPart y := by
      rw [hα.2.2]
      refine Eq.trans (congrArg (fun e' => H.upper _ isUpper_standard (D.map e' y))
        (Emb.ext (funext fun t => Subtype.ext ?_))) (H.upper_incl isUpper_rightPart isUpper_standard
          (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)) y)
      exact hid _ ((show (-(2 / 3) : ℝ) ≤ -(1 / 3) by norm_num).trans t.2.1)
    exact congrArg (fun T : H.space →L[ℂ] H.space => U (T v)) e₀
  have hψl : ∀ x v, U ((H.toBimodule.right (β (ψ.left standard x))).unop v) =
      (W.toBimodule.right (ψ.left standard x)).unop (U v) := fun x v => by
    let l₀ : WhiteEmb standard.leftPart.oriented standard :=
      hd.1.standardEmb.compWhite standard.leftUnit
    let back : Emb standard.reverse.leftPart standard.leftPart :=
      ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
    let l : WhiteEmb standard.reverse.leftPart.oriented standard.reverse :=
      (standard.flip.compWhite l₀).comp back.oriented
    let x' := (BicolouredNet.identity A).map standard.leftPart.flip x
    have hx : (BicolouredNet.identity A).map back x' = x :=
      ((BicolouredNet.identity A).map_comp _ _ x).symm.trans ((BicolouredNet.identity A).map_id _ x)
    have hl : ∀ t, (l.toFun t : ℝ) = d (-(t : ℝ) - 2 / 3) := fun t => by
      show d (standard.leftPart.sign * (standard.leftPart.sign *
        (standard.reverse.leftPart.sign * (t : ℝ))) + -(unitGap : ℝ)) = _
      rw [show standard.leftPart.sign = (1 : ℝ) from rfl,
        show standard.reverse.leftPart.sign = (-1 : ℝ) from rfl, coe_unitGap]
      ring_nf
    have e₁ : H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.left standard x))) =
        H.lower _ isLower_standard_reverse (E.white l x') := by
      refine congrArg (H.lower _ isLower_standard_reverse) ?_
      refine (congrArg (E.map standard.flip) (hβ.2.1 x)).trans ((E.map_white standard.flip l₀ x
        ).symm.trans ((congrArg (E.white (standard.flip.compWhite l₀)) hx.symm).trans
          (E.white_comp (standard.flip.compWhite l₀) back.oriented x').symm))
    have e₂ : W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.left standard x)) =
        W.lower _ isLower_standard_reverse (ψ.left standard.reverse x') :=
      congrArg (W.lower _ isLower_standard_reverse)
        (ψ.left_natural _ _ (BicolouredNet.isLeftContinuation_flip standard) x).symm
    show U (H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.left standard x))) v) =
      W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.left standard x)) (U v)
    rw [e₁, e₂]
    refine Eq.trans ?_ (hU.apply_first hR
      (comp_mem_boundedVectors ⟨S, R⟩ (lower_leftPart_comp_right V x') (unitVector U₀ hR))
      (fun v => hk' k' hkd x' v) (k₃ x') v).symm
    exact congrArg (fun T : H.space →L[ℂ] H.space => U (T v))
      (lower_white_collapse hd hid' hkd hl x')
  have hψr : ∀ y v, U ((H.toBimodule.right (β (ψ.right standard y))).unop v) =
      (W.toBimodule.right (ψ.right standard y)).unop (U v) := fun y v => by
    let y' := E.map standard.rightPart.flip y
    have e₁ : H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.right standard y))) =
        H.lower _ isLower_rightPart y' := by
      refine Eq.trans (congrArg (H.lower _ isLower_standard_reverse) ?_)
        (H.lower_incl isLower_rightPart isLower_standard_reverse
          (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ)) y')
      refine (congrArg (E.map standard.flip) (hβ.2.2 y)).trans
        ((E.map_comp _ _ y).symm.trans (Eq.trans ?_ (E.map_comp _ _ y)))
      exact congrArg (fun e' => E.map e' y) (Emb.ext (funext fun t => Subtype.ext
        (hid' _ ((show (-(2 / 3) : ℝ) ≤ -(1 / 3) by norm_num).trans t.2.1))))
    have e₂ : W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.right standard y)) =
        W.lower _ isLower_standard_reverse (ψ.right standard.reverse y') :=
      congrArg (W.lower _ isLower_standard_reverse)
        (ψ.right_natural _ _ (BicolouredNet.isRightContinuation_flip standard) y).symm
    show U (H.lower _ isLower_standard_reverse (E.map standard.flip (β (ψ.right standard y))) v) =
      W.lower _ isLower_standard_reverse (G.map standard.flip (ψ.right standard y)) (U v)
    rw [e₁, e₂]
    exact (hU.apply_second hR (k₄ y') v).symm
  obtain ⟨Gu, hGu, hgen, hmem⟩ := Sector.generators_fusion φ standard
  obtain ⟨Gd, hGd, hgen', hmem'⟩ := Sector.generators_fusion ψ standard
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators (Q := (F.alg standard).alg)
      hgen ((H.upper _ isUpper_standard).comp α.toStarAlgHom) (W.upper _ isUpper_standard)
      (isNormalMap_comp (φ := fun x => α.toStarAlgHom x) α.isNormal (H.upper_normal _ _))
      (W.upper_normal _ _) (U.toContinuousLinearEquiv : H.space →L[ℂ] W.space) ?_ x)
    have onG : ∀ z ∈ Gu, (U.toContinuousLinearEquiv : H.space →L[ℂ] W.space) ∘L
        H.upper _ isUpper_standard (α z) =
          W.upper _ isUpper_standard z ∘L (U.toContinuousLinearEquiv : H.space →L[ℂ] W.space) :=
      fun z hz => ContinuousLinearMap.ext fun v => by
        rcases hmem z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
        exacts [hφl x v, hφr y v]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, rfl, onG z hz, onG _ (hGu z hz)⟩
  · refine fun v => intertwine_right_of_generators (X := H.toBimodule) (Y := W.toBimodule) β U hGd
      hgen' (fun z hz w => ?_) y v
    rcases hmem' z hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [hψl x w, hψr x w]

/-- **The quasi-identity reads a sector through the collapses of its gap unit.** -/
theorem quasiIdentity_intertwines {c d : ℝ → ℝ} (hc : IsGapCollapse c) (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E G}
    {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    {S : StandardForm (A.alg gluingInterval).alg} {U₀ : S.space ≃ₗᵢ[ℂ] V.space}
    (hU₀ : IsGapUnit c d S U₀) {H : Sector D E} {W : Sector F G}
    {C : HorizontalFusion S φ ψ V H W} {U : H.space ≃ₗᵢ[ℂ] W.space}
    (hU : IsFirstUnit (X := V.firstBimodule) (Y := H.secondBimodule) U₀ C.product C.iso U)
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    {β : NormalStarAlgHom (G.alg standard).alg (E.alg standard).alg}
    (hα : IsCollapseHom φ hc α) (hβ : IsCollapseHom ψ hd β) :
    (∀ x v, U (H.toBimodule.left (α x) v) = W.toBimodule.left x (U v)) ∧
      ∀ y v, U ((H.toBimodule.right (β y)).unop v) = (W.toBimodule.right y).unop (U v) :=
  IsRealisedBy.quasiIdentity_intertwines hc hd hid hid' hU₀ C.isHorizontalFusionUnitary.halves hU
    hα hβ

/-- **Horizontal fusion with the vacuum reads a sector through two collapses.** -/
theorem exists_horizontal_vacuum (hA : A.IsConformal)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E G}
    {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)} (hV : V.IsVacuum)
    {H : Sector D E} {W : Sector F G} (h : Sector.IsHorizontalFusion φ ψ V H W) :
    ∃ (c d : ℝ → ℝ) (hc : IsGapCollapse c) (hd : IsGapCollapse d), ∀ α β,
      IsCollapseHom φ hc α → IsCollapseHom ψ hd β → ∃ U : H.space ≃ₗᵢ[ℂ] W.space,
        (∀ x v, U (H.toBimodule.left (α x) v) = W.toBimodule.left x (U v)) ∧
          ∀ y v, U ((H.toBimodule.right (β y)).unop v) = (W.toBimodule.right y).unop (U v) := by
  obtain ⟨⟨S, R⟩, U₁, hU₁⟩ := h.hasFusedHalves
  obtain ⟨c, d, hc, hd, hid, hid', hex⟩ := exists_isGapUnit
  obtain ⟨U₀, hU₀⟩ := hex hA hV S
  obtain ⟨U, hU⟩ := exists_isFirstUnit (X := V.firstBimodule) hU₀.1 R U₁
  exact ⟨c, d, hc, hd, fun α β hα hβ =>
    ⟨U, IsRealisedBy.quasiIdentity_intertwines hc hd hid hid' hU₀ hU₁ hU hα hβ⟩⟩

/-- Naturality of left identity sectors, for defects with the collapses at hand. -/
theorem leftIdentity_natural_of_collapses (hA : A.IsConformal) (hD : HasInnerCollapses D)
    (hE : HasInnerCollapses E)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E G}
    (hφ : ∀ {c : ℝ → ℝ} (hc : IsGapCollapse c), ∃ α, IsCollapseHom φ hc α)
    (hψ : ∀ {c : ℝ → ℝ} (hc : IsGapCollapse c), ∃ β, IsCollapseHom ψ hc β)
    (S : StandardForm (E.alg standard).alg)
    {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)} (hV : V.IsVacuum)
    {H : Sector D E} {W : Sector F G} (hW : Sector.IsHorizontalFusion φ ψ V H W)
    {L : Sector F D} (hL : L.IsLeftIdentity φ) {L' : Sector G E} (hL' : L'.IsLeftIdentity ψ)
    {X Y : Sector F E} (hX : Sector.IsVerticalFusion L H X)
    (hY : Sector.IsVerticalFusion W L' Y) :
    X.toBimodule.IsUnitarilyEquivalent Y.toBimodule := by
  obtain ⟨c, d, hc, hd, hU⟩ := exists_horizontal_vacuum hA hV hW
  obtain ⟨α, hα⟩ := hφ hc
  obtain ⟨β, hβ⟩ := hψ hd
  obtain ⟨U, hU₁, hU₂⟩ := hU α β hα hβ
  obtain ⟨S₁, R₁, hR₁⟩ := hX
  obtain ⟨S₂, R₂, hR₂⟩ := hY
  obtain ⟨U₁, k₁, k₂⟩ := exists_unitary_fusion_twisted_left
    (isTwistedStandard_of_collapse hD hL hc hα S₁) R₁ hR₁
  obtain ⟨U₂, m₁, m₂⟩ := exists_unitary_fusion_twisted_right
    (isTwistedStandard_of_collapse hE hL' hd hβ S) hβ.1 R₂ hR₂
  refine ⟨U₁.symm.trans (U.trans U₂), fun x v => ?_, fun y v => ?_⟩
  · obtain ⟨v, rfl⟩ := U₁.surjective v
    show U₂ (U (U₁.symm (X.toBimodule.left x (U₁ v)))) =
      Y.toBimodule.left x (U₂ (U (U₁.symm (U₁ v))))
    rw [← k₁, U₁.symm_apply_apply, U₁.symm_apply_apply]
    exact (congrArg U₂ (hU₁ x v)).trans (m₁ x (U v))
  · obtain ⟨v, rfl⟩ := U₁.surjective v
    obtain ⟨z, rfl⟩ := hβ.1.2 y
    show U₂ (U (U₁.symm ((X.toBimodule.right (β z)).unop (U₁ v)))) =
      (Y.toBimodule.right (β z)).unop (U₂ (U (U₁.symm (U₁ v))))
    rw [← k₂, U₁.symm_apply_apply, U₁.symm_apply_apply]
    exact (congrArg U₂ (hU₂ z v)).trans (m₂ z (U v))

/-- **Left identity sectors are natural.** -/
theorem leftIdentity_natural (hA : A.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (hD₀ : ∃ K : Sector D D, K.IsVacuum) (hE₀ : ∃ K : Sector E E, K.IsVacuum)
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E G}
    {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)} (hV : V.IsVacuum)
    {H : Sector D E} {W : Sector F G} (hW : Sector.IsHorizontalFusion φ ψ V H W)
    {L : Sector F D} (hL : L.IsLeftIdentity φ) {L' : Sector G E} (hL' : L'.IsLeftIdentity ψ)
    {X Y : Sector F E} (hX : Sector.IsVerticalFusion L H X)
    (hY : Sector.IsVerticalFusion W L' Y) :
    X.toBimodule.IsUnitarilyEquivalent Y.toBimodule := by
  obtain ⟨K, hK⟩ := id hE₀
  exact leftIdentity_natural_of_collapses hA
    (hasInnerCollapses_of hA hD.locality_white hD.additivity_white)
    (hasInnerCollapses_of hA hE.locality_white hE.additivity_white)
    (fun hc => exists_isCollapseHom hA hD hD₀ φ hc)
    (fun hc => exists_isCollapseHom hA hE hE₀ ψ hc) hK.choose hV hW hL hL' hX hY

/-- Left identity sectors are natural between finite nets. -/
theorem leftIdentity_natural_defectSector {A B : FiniteNet} {D E F G : Defect A B}
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A.net) D.net F.net}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A.net) E.net G.net}
    {V : Sector (BicolouredNet.identity A.net) (BicolouredNet.identity A.net)} (hV : V.IsVacuum)
    {H : DefectSector D E} {W : DefectSector F G}
    (hW : Sector.IsHorizontalFusion φ ψ V H.sector W.sector) {L : DefectSector F D}
    (hL : L.sector.IsLeftIdentity φ) {L' : DefectSector G E} (hL' : L'.sector.IsLeftIdentity ψ)
    {X Y : DefectSector F E} (hX : Sector.IsVerticalFusion L.sector H.sector X.sector)
    (hY : Sector.IsVerticalFusion W.sector L'.sector Y.sector) :
    X.sector.toBimodule.IsUnitarilyEquivalent Y.sector.toBimodule :=
  leftIdentity_natural A.isConformal D.isDefect E.isDefect (exists_isVacuum D) (exists_isVacuum E)
    hV hW hL hL' hX hY

end FieldTheoryResults.ConformalNets

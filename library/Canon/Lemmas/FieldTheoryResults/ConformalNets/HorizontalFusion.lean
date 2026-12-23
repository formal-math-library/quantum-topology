/-
Existence of horizontal fusions of sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.HorizontalTurned
import Canon.Lemmas.ConformalNet.FusedHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionOperators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalUpper
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorBuild
import Canon.Lemmas.VonNeumann.ConnesFusion.FirstFactorRep
import Canon.Lemmas.VonNeumann.ConnesFusion.SecondFactorRep
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# Horizontal fusions of sectors exist

The two fused defects act on the fusion of any two sectors: around the upper defect point by
resolutions through vacuum sectors, around the lower one by the same for the turned sectors. The
two actions commute, white intervals act through the first and black intervals through the second
factor, so they are the halves of a sector.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fused_lower`: the action around the lower defect point.
* `FieldTheoryResults.ConformalNets.exists_hasFusedHalves`: the horizontal fusion of two sectors.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval FusionAxioms

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F F₁ F₂ : BicolouredNet A C} {H : Sector D₁ E₁} {K : Sector D₂ E₂}

/-- An operator of the lower left part commutes with the gluing interval of the first sector. -/
theorem lower_leftPart_comp_right (H : Sector D₁ E₁)
    (x : (E₁.alg standard.reverse.leftPart).Elements) (y : (B.alg gluingInterval).Elements) :
    H.lower _ isLower_leftPart x ∘L (H.firstBimodule.right y).unop =
      (H.firstBimodule.right y).unop ∘L H.lower _ isLower_leftPart x :=
  (H.black_lower_comm isBlack_gluingBlack isLower_leftPart
    (show (1 / 3 : ℝ) ≤ 2 - 5 / 3 by norm_num) (B.map toGluingBlack y) x).symm

/-- An operator of the lower right part commutes with the gluing interval of the second
sector. -/
theorem lower_rightPart_comp_left (K : Sector D₂ E₂)
    (x : (E₂.alg standard.reverse.rightPart).Elements) (n : (B.alg gluingInterval).Elements) :
    K.lower _ isLower_rightPart x ∘L K.secondBimodule.left n =
      K.secondBimodule.left n ∘L K.lower _ isLower_rightPart x :=
  (K.white_lower_comm isWhite_gluingWhite isLower_rightPart
    (show -2 - (-5 / 3 : ℝ) ≤ -(1 / 3) by norm_num) (B.map toGluingWhite n) x).symm

/-- An operator commuting with the gluing interval preserves bounded vectors. -/
theorem comp_mem_boundedVectors (G : Sector.Gluing H K) {a : H.space →L[ℂ] H.space}
    (ha : ∀ y, a ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L a)
    (ξ : G.std.boundedVectors H.firstBimodule) :
    a ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈ G.std.boundedVectors H.firstBimodule :=
  (G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H.firstBimodule) a ha ξ).2

/-- Turning the circle around the lower defect point: the first factor. -/
theorem turnedBack_left (H : Sector D₁ E₁) {j : H.space ≃ₗᵢ⋆[ℂ] H.space}
    (hj : ∀ v, j (j v) = v) (x : (E₁.alg standard.reverse.leftPart).Elements) :
    (H.turned hj).upper _ BiInterval.isUpper_leftPart
        (E₁.map standard.reverse.leftPart.flip x) =
      transpose j (H.lower _ isLower_leftPart x) := by
  refine congrArg (transpose j) ?_
  refine congrArg (H.lower _ isLower_leftPart) ?_
  exact map_flipBack_flip (D := E₁) x

/-- Turning the circle around the lower defect point: the second factor. -/
theorem turnedBack_right (K : Sector D₂ E₂) {k : K.space ≃ₗᵢ⋆[ℂ] K.space}
    (hk : ∀ v, k (k v) = v) (x : (E₂.alg standard.reverse.rightPart).Elements) :
    (K.turned hk).upper _ BiInterval.isUpper_rightPart
        (E₂.map standard.reverse.rightPart.flip x) =
      transpose k (K.lower _ isLower_rightPart x) := by
  refine congrArg (transpose k) ?_
  refine congrArg (K.lower _ isLower_rightPart) ?_
  exact map_flipBack_flip (D := E₂) x

/-- **The fused defect acts around the lower defect point of a fusion of sectors.** -/
theorem exists_fused_lower (ψ : BicolouredNet.Fusion E₁ E₂ F) (G : Sector.Gluing H K)
    (hB : B.IsConformal) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) :
    ∃ Ψ : (F.alg standard.reverse).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space),
      IsNormalMap (fun z => Ψ z) ∧
      (∀ x, G.ActsOnFirst (H.lower _ isLower_leftPart x) (Ψ (ψ.left standard.reverse x))) ∧
        ∀ y, G.ActsOnSecond (K.lower _ isLower_rightPart y) (Ψ (ψ.right standard.reverse y)) := by
  obtain ⟨j, hj⟩ := exists_conjugation H.space
  obtain ⟨k, hk⟩ := exists_conjugation K.space
  obtain ⟨l, hl⟩ := exists_conjugation G.space
  obtain ⟨G', e, he₁, he₂⟩ := G.exists_turned hj hk
  obtain ⟨Φ, hΦn, hΦ₁, hΦ₂⟩ := exists_fused_upper ψ G' hB hE₁ hE₂ isUpper_standard
  let U : G'.space ≃ₗᵢ[ℂ] G.space := e.trans l
  let Φ' : (F.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    U.conjStarAlgEquiv.toStarAlgHom.comp Φ
  have hΦ'n : IsNormalMap fun z => Φ' z := by
    have h := hΦn.compress (U.symm.toContinuousLinearEquiv : G.space →L[ℂ] G'.space)
      U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [U.symm.adjoint_eq_symm] at h
  let Ψ : (F.alg standard.reverse).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space) :=
    transposedHom hl Φ' (F.map standard.reverse.flip) (F.map_oriented _)
      (BiInterval.not_isPreserving_flip _)
  have hcl : IsLeftContinuation standard.reverse.flip
      (standard.reverse.leftPart.flip : Emb standard.reverse.leftPart standard.leftPart) :=
    fun x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  have hcr : IsRightContinuation standard.reverse.flip
      (standard.reverse.rightPart.flip : Emb standard.reverse.rightPart standard.rightPart) :=
    fun x' => ⟨fun _ => rfl, fun x hx _ => hx.symm⟩
  -- an operator of a turned factor is the transpose of one of the factor
  have key : ∀ (T : G.space →L[ℂ] G.space) (T' : G'.space →L[ℂ] G'.space),
      (∀ z, e (T' z) = star T (e z)) → transpose l (U.conjStarAlgEquiv T') = T := by
    intro T T' h
    have hc : U.conjStarAlgEquiv T' = transpose l T := by
      refine ContinuousLinearMap.ext fun v => ?_
      show l (e (T' (e.symm (l.symm v)))) = l (star T (l v))
      rw [h, e.apply_symm_apply, show l.symm v = l v from
        l.injective ((l.apply_symm_apply v).trans (hl v).symm)]
    rw [hc, transpose_transpose hl]
  -- the operator of the turned gluing
  let back : (G.space →L[ℂ] G.space) → (G'.space →L[ℂ] G'.space) :=
    fun T => U.symm.conjStarAlgEquiv (transpose l T)
  have hback : ∀ T z, e (back T z) = star T (e z) := fun T z => by
    show e (e.symm (l.symm (l (star T (l (l (e z))))))) = _
    rw [e.apply_symm_apply, l.symm_apply_apply, hl]
  refine ⟨Ψ, isNormalMap_transposedHom hl Φ' _ _ _ hΦ'n, fun x => ?_, fun y => ?_⟩
  · have ha := lower_leftPart_comp_right H x
    let T := G.product.mapFirst G.product (H.lower _ isLower_leftPart x) ha
    have hT : G.ActsOnFirst (H.lower _ isLower_leftPart x) T := fun ξ ξ' η h =>
      (G.product.mapFirst_tmul G.product _ ha ξ η).trans
        (congrArg (fun ζ => G.product.tmul ζ η) (Subtype.ext h.symm))
    have hT' : G.ActsOnFirst (star (H.lower _ isLower_leftPart x)) (star T) := by
      intro ξ ξ' η h
      refine ((DFunLike.congr_fun (G.product.adjoint_mapFirst G.product
        (H.lower _ isLower_leftPart x) ha) _).trans
          (G.product.mapFirst_tmul G.product _ _ ξ η)).trans ?_
      exact congrArg (fun ζ => G.product.tmul ζ η) (Subtype.ext h.symm)
    have hG' : G'.ActsOnFirst (transpose j (H.lower _ isLower_leftPart x)) (back T) :=
      he₁ _ _ _ _ (fun v => hj _) (hback T) hT'
    have hx := hΦ₁ (E₁.map standard.reverse.leftPart.flip x)
    replace hx := (congrArg (fun z => G'.ActsOnFirst _ (Φ z))
      (ψ.left_natural standard.reverse.flip _ hcl x)).mp hx
    have heq : Φ (F.map standard.reverse.flip (ψ.left standard.reverse x)) = back T := by
      refine G'.actsOnFirst_unique (comp_mem_boundedVectors G' fun z => ?_) ?_ hG'
      · rw [← turnedBack_left H hj]
        exact upper_leftPart_comp_right (H.turned hj) isUpper_standard _ z
      · rw [← turnedBack_left H hj]
        exact hx
    show G.ActsOnFirst _ (transpose l (U.conjStarAlgEquiv
      (Φ (F.map standard.reverse.flip (ψ.left standard.reverse x)))))
    rw [heq, key T _ (hback T)]
    exact hT
  · have hb := lower_rightPart_comp_left K y
    have hb' : ∀ n, ContinuousLinearMap.adjoint (K.lower _ isLower_rightPart y) ∘L
        K.secondBimodule.left n = K.secondBimodule.left n ∘L
          ContinuousLinearMap.adjoint (K.lower _ isLower_rightPart y) := fun n => by
      have h := lower_rightPart_comp_left K (star y) n
      rwa [map_star, ContinuousLinearMap.star_eq_adjoint] at h
    let T := G.product.mapSecond G.product (K.lower _ isLower_rightPart y) hb
    have hT : G.ActsOnSecond (K.lower _ isLower_rightPart y) T :=
      fun ξ η => G.product.mapSecond_tmul G.product _ hb ξ η
    have hT' : G.ActsOnSecond (star (K.lower _ isLower_rightPart y)) (star T) := by
      intro ξ η
      exact (DFunLike.congr_fun (G.product.adjoint_mapSecond (K.lower _ isLower_rightPart y)
        hb hb') _).trans (G.product.mapSecond_tmul G.product _ hb' ξ η)
    have hG' : G'.ActsOnSecond (transpose k (K.lower _ isLower_rightPart y)) (back T) :=
      he₂ _ _ _ _ (fun v => hk _) (hback T) hT'
    have hy := hΦ₂ (E₂.map standard.reverse.rightPart.flip y)
    replace hy := (congrArg (fun z => G'.ActsOnSecond _ (Φ z))
      (ψ.right_natural standard.reverse.flip _ hcr y)).mp hy
    have heq : Φ (F.map standard.reverse.flip (ψ.right standard.reverse y)) = back T := by
      refine G'.actsOnSecond_unique ?_ hG'
      rw [← turnedBack_right K hk]
      exact hy
    show G.ActsOnSecond _ (transpose l (U.conjStarAlgEquiv
      (Φ (F.map standard.reverse.flip (ψ.right standard.reverse y)))))
    rw [heq, key T _ (hback T)]
    exact hT

/-- Two normal representations of fusions commute when their generators do. -/
theorem commute_of_fused {I : BiInterval} (φ : BicolouredNet.Fusion D₁ D₂ F) {X : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (π : (F.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)) (hπ : IsNormalMap fun z => π z) (T : X →L[ℂ] X)
    (hl : ∀ x, Commute T (π (φ.left I x))) (hr : ∀ y, Commute T (π (φ.right I y)))
    (z : (F.alg I).Elements) : Commute T (π z) :=
  Sector.comp_eq_of_generated (f₁ := φ.left I)
    (f₂ := φ.right I) hπ hπ
    (fun x => map_star (φ.left I).toStarAlgHom x) (fun y => map_star (φ.right I).toStarAlgHom y)
    (φ.generate I) T hl hr z

/-- **Horizontal fusions of sectors exist.** -/
theorem exists_hasFusedHalves (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (hD₁ : D₁.IsDefect) (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect)
    (hF₁ : F₁.IsDefect) (hF₂ : F₂.IsDefect) (H : Sector D₁ E₁) (K : Sector D₂ E₂) :
    ∃ L : Sector F₁ F₂, Sector.HasFusedHalves φ ψ H K L := by
  have := hB.separable gluingInterval
  obtain ⟨S⟩ := nonempty_standardForm (B.alg gluingInterval).alg
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.firstBimodule K.secondBimodule
  let G : Sector.Gluing H K := ⟨S, R⟩
  obtain ⟨u, hu, hu₁, hu₂⟩ := exists_fused_upper φ G hB hD₁ hD₂ isUpper_standard
  obtain ⟨l, hl, hl₁, hl₂⟩ := exists_fused_lower ψ G hB hE₁ hE₂
  have hmu : ∀ x ξ, H.upper _ BiInterval.isUpper_leftPart x ∘L (ξ : G.std.boundedVectors
      H.firstBimodule).1 ∈ G.std.boundedVectors H.firstBimodule :=
    fun x => comp_mem_boundedVectors G (upper_leftPart_comp_right H isUpper_standard x)
  have hml : ∀ x ξ, H.lower _ isLower_leftPart x ∘L (ξ : G.std.boundedVectors
      H.firstBimodule).1 ∈ G.std.boundedVectors H.firstBimodule :=
    fun x => comp_mem_boundedVectors G (lower_leftPart_comp_right H x)
  have hul : ∀ x y, Commute (u x) (l y) := fun x y => by
    refine commute_of_fused ψ l hl (u x) (fun a => ?_) (fun b => ?_) y
    · refine (commute_of_fused φ u hu _ (fun a' => ?_) (fun b' => ?_) x).symm
      · refine G.product.ext_tmul fun ξ η => ?_
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hu₁ a' ξ ⟨_, hmu a' ξ⟩ η rfl,
          hl₁ a ξ ⟨_, hml a ξ⟩ η rfl, hl₁ a ⟨_, hmu a' ξ⟩ ⟨_, hml a ⟨_, hmu a' ξ⟩⟩ η rfl,
          hu₁ a' ⟨_, hml a ξ⟩ ⟨_, hmu a' ⟨_, hml a ξ⟩⟩ η rfl]
        refine congrArg (fun ζ => G.product.tmul ζ η) (Subtype.ext ?_)
        exact ContinuousLinearMap.ext fun v =>
          DFunLike.congr_fun (H.upper_lower_comm BiInterval.isUpper_leftPart isLower_leftPart
            (show (1 / 3 + 1 / 3 : ℝ) ≤ 2 by norm_num)
            (show (-2 : ℝ) ≤ -1 + -1 by norm_num) a' a).symm (ξ.1 v)
      · exact Sector.Gluing.commute_actsOn G (hml a) (hl₁ a) (hu₂ b')
    · refine (commute_of_fused φ u hu _ (fun a' => ?_) (fun b' => ?_) x).symm
      · exact (Sector.Gluing.commute_actsOn G (hmu a') (hu₁ a') (hl₂ b)).symm
      · refine G.product.ext_tmul fun ξ η => ?_
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hu₂ b' ξ η, hl₂ b ξ η, hl₂ b ξ, hu₂ b' ξ]
        refine congrArg (fun v => G.product.tmul ξ v) ?_
        exact (DFunLike.congr_fun (K.upper_lower_comm BiInterval.isUpper_rightPart
          isLower_rightPart (show (1 + 1 : ℝ) ≤ 2 by norm_num)
          (show (-2 : ℝ) ≤ -(1 / 3) + -(1 / 3) by norm_num) b' b) η).symm
  have hw : ∀ J : Interval, J.IsWhite → ∃ π, IsWhiteAction u l J π := by
    intro J hJ
    have hc : ∀ z y, H.white J hJ z ∘L (H.firstBimodule.right y).unop =
        (H.firstBimodule.right y).unop ∘L H.white J hJ z :=
      fun z y => H.white_black_comm hJ isBlack_gluingBlack z _
    obtain ⟨π, hπ, hπ'⟩ := G.product.exists_rep_first (H.white J hJ) (H.white_normal J hJ) hc
    refine ⟨π, hπ, fun P f hf => ?_⟩
    have hb := Net.bounds_of_forall_eq hf
    have hP : P.IsWhite := ⟨hJ.1.trans_le hb.1, hb.2.trans_lt hJ.2⟩
    have hfJ : f = Interval.Emb.incl hb.1 hb.2 :=
      Interval.Emb.ext (funext fun t => Subtype.ext (hf t))
    have hfw : ∀ x, H.white J hJ (A.map f x) = H.white P hP x := fun x => by
      rw [hfJ]; exact H.white_incl hP hJ hb.1 hb.2 x
    have hact : ∀ x, G.ActsOnFirst (H.white P hP x) (π (A.map f x)) := fun x ξ ξ' η h =>
      hπ' _ ξ ξ' η (h.trans (congrArg
        (fun T : H.space →L[ℂ] H.space => T ∘L (ξ.1 : G.std.space →L[ℂ] H.space)) (hfw x).symm))
    refine ⟨fun g hg x => ?_, fun g hg x => ?_⟩
    · have hlo : standard.lo ≤ P.lo := (g.toFun ⟨P.lo, P.lo_mem⟩).2.1.trans_eq (hg ⟨P.lo, P.lo_mem⟩)
      have hg' : inLeftPart g = WhiteEmb.incl (J := P) (I := standard.leftPart) hlo hP.2 :=
        WhiteEmb.ext (funext fun t => Subtype.ext (hg t))
      refine G.actsOnFirst_unique (comp_mem_boundedVectors G fun y =>
        H.white_black_comm hP isBlack_gluingBlack x _) (hact x) ?_
      rw [white_eq φ g x, hg', ← H.upper_white hP BiInterval.isUpper_leftPart hlo x]
      exact hu₁ _
    · have hlo : standard.reverse.lo ≤ -2 - P.hi :=
        (hg ⟨P.hi, P.hi_mem⟩) ▸ (g.toFun ⟨P.hi, P.hi_mem⟩).2.1
      have hg' : inLeftPart g =
          WhiteEmb.below (J := P) (I := standard.reverse.leftPart) hP.1 hlo :=
        WhiteEmb.ext (funext fun t => Subtype.ext (hg t))
      refine G.actsOnFirst_unique (comp_mem_boundedVectors G fun y =>
        H.white_black_comm hP isBlack_gluingBlack x _) (hact x) ?_
      rw [white_eq ψ g x, hg', ← H.lower_white hP isLower_leftPart hlo x]
      exact hl₁ _
  have hbk : ∀ J : Interval, J.IsBlack → ∃ π, IsBlackAction u l J π := by
    intro J hJ
    have hc : ∀ z n, K.black J hJ z ∘L K.secondBimodule.left n =
        K.secondBimodule.left n ∘L K.black J hJ z :=
      fun z n => (K.white_black_comm isWhite_gluingWhite hJ _ z).symm
    obtain ⟨π, hπ, hπ'⟩ := G.product.exists_rep_second (K.black J hJ) (K.black_normal J hJ) hc
    refine ⟨π, hπ, fun P f hf => ?_⟩
    have hb := Net.bounds_of_forall_eq hf
    have hP : P.IsBlack := ⟨hJ.1.trans_le hb.1, hb.2.trans_lt hJ.2⟩
    have hfJ : f = Interval.Emb.incl hb.1 hb.2 :=
      Interval.Emb.ext (funext fun t => Subtype.ext (hf t))
    have hfb : ∀ x, K.black J hJ (C.map f x) = K.black P hP x := fun x => by
      rw [hfJ]; exact K.black_incl hP hJ hb.1 hb.2 x
    have hact : ∀ x, G.ActsOnSecond (K.black P hP x) (π (C.map f x)) := fun x ξ η =>
      (hπ' _ ξ η).trans (congrArg
        (fun T : K.space →L[ℂ] K.space => G.product.tmul ξ (T η)) (hfb x))
    refine ⟨fun g hg x => ?_, fun g hg x => ?_⟩
    · have hhi : P.hi ≤ standard.hi :=
        (hg ⟨P.hi, P.hi_mem⟩).symm.trans_le (g.toFun ⟨P.hi, P.hi_mem⟩).2.2
      have hg' : inRightPart g =
          BlackEmb.incl (J := P) (I := standard.rightPart) hP.1 hhi :=
        BlackEmb.ext (funext fun t => Subtype.ext (hg t))
      refine G.actsOnSecond_unique (hact x) ?_
      rw [black_eq φ g x, hg', ← K.upper_black hP BiInterval.isUpper_rightPart hhi x]
      exact hu₂ _
    · have hhi : 2 - P.lo ≤ standard.reverse.hi :=
        (hg ⟨P.lo, P.lo_mem⟩) ▸ (g.toFun ⟨P.lo, P.lo_mem⟩).2.2
      have hg' : inRightPart g =
          BlackEmb.below (J := P) (I := standard.reverse.rightPart) hP.2 hhi :=
        BlackEmb.ext (funext fun t => Subtype.ext (hg t))
      refine G.actsOnSecond_unique (hact x) ?_
      rw [black_eq ψ g x, hg', ← K.lower_black hP isLower_rightPart hhi x]
      exact hl₂ _
  obtain ⟨L, U, hU₁, hU₂⟩ := exists_sector hA hC hF₁ hF₂ hu hl hul hw hbk
  have hu' : ∀ z, U.symm.conjStarAlgEquiv (L.upper _ isUpper_standard z) = u z := fun z =>
    ContinuousLinearMap.ext fun v => by
      show U.symm (L.upper _ isUpper_standard z (U v)) = u z v
      rw [← hU₁, U.symm_apply_apply]
  have hl' : ∀ z, U.symm.conjStarAlgEquiv (L.lower _ isLower_standard_reverse z) = l z := fun z =>
    ContinuousLinearMap.ext fun v => by
      show U.symm (L.lower _ isLower_standard_reverse z (U v)) = l z v
      rw [← hU₂, U.symm_apply_apply]
  exact ⟨L, G, U, fun x => (hu' _).symm ▸ hu₁ x, fun y => (hu' _).symm ▸ hu₂ y,
    fun x => (hl' _).symm ▸ hl₁ x, fun y => (hl' _).symm ▸ hl₂ y⟩

end FieldTheoryResults.ConformalNets

/-
The second sector of the triangle identity on the evaluation.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusTransport
import Canon.Lemmas.ConformalNet.Dual.CircleCommutant
import Canon.Lemmas.ConformalNet.Dual.GluedCircle
import Canon.Lemmas.ConformalNet.Dual.OuterSector
import Canon.Lemmas.ConformalNet.Dual.TriangleTransport
import Canon.Lemmas.ConformalNet.Dual.UnitFusion
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.VonNeumann.ConnesFusion.FirstFactorRep

/-!
# The second sector of the triangle

The counit sector glued to a vacuum sector of the evaluation is, after straightening the annulus,
two folded vacuum circles glued to one another. The two outer arcs there make one circle that
commutes with the algebra of the inner arcs. Read with length `4 + 4/3` along the straightening,
it is a sector from the fusion to the padded evaluation, the horizontal fusion of the counit with
the vacuum sector.

## Main definitions

* `ConformalNet.Net.CircleRep.transfer`: a representation on the circle carried by a unitary.

## Main results

* `ConformalNet.exists_outerCoordinate`: the coordinate of the outer circle.
* `ConformalNet.Net.IsEvaluation.exists_triangleSecond`: the sector `U₂`.
-/

open Set VonNeumannAlgebra
open scoped NNReal ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

namespace Sector

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {H : Sector D₁ E₁}
  {K : Sector D₂ E₂} (G : Gluing H K)

/-- Commuting operators of the first space act commutingly. -/
theorem Gluing.commute_actsOnFirst {a a' : H.space →L[ℂ] H.space}
    {T T' : G.space →L[ℂ] G.space}
    (ha : ∀ ξ : G.std.boundedVectors H.firstBimodule,
      a ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈ G.std.boundedVectors H.firstBimodule)
    (ha' : ∀ ξ : G.std.boundedVectors H.firstBimodule,
      a' ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈ G.std.boundedVectors H.firstBimodule)
    (h : Commute a a') (hT : G.ActsOnFirst a T) (hT' : G.ActsOnFirst a' T') : Commute T T' :=
  G.product.ext_tmul fun ξ η => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hT' ξ ⟨_, ha' ξ⟩ η rfl,
      hT ⟨_, ha' ξ⟩ ⟨_, ha ⟨_, ha' ξ⟩⟩ η rfl, hT ξ ⟨_, ha ξ⟩ η rfl,
      hT' ⟨_, ha ξ⟩ ⟨_, ha' ⟨_, ha ξ⟩⟩ η rfl]
    exact congrArg (G.product.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun v =>
      DFunLike.congr_fun h.eq (ξ.1 v)))

/-- Commuting operators of the second space act commutingly. -/
theorem Gluing.commute_actsOnSecond {b b' : K.space →L[ℂ] K.space}
    {T T' : G.space →L[ℂ] G.space} (h : Commute b b') (hT : G.ActsOnSecond b T)
    (hT' : G.ActsOnSecond b' T') : Commute T T' :=
  G.product.ext_tmul fun ξ η => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hT' ξ η, hT ξ (b' η), hT ξ η, hT' ξ (b η)]
    exact congrArg (G.product.tmul ξ) (DFunLike.congr_fun h.eq η)

/-- What commutes with the gluing interval on the second space acts on the gluing. -/
theorem Gluing.exists_actsOnSecond {b : K.space →L[ℂ] K.space}
    (hb : ∀ n, b ∘L K.secondBimodule.left n = K.secondBimodule.left n ∘L b) :
    ∃ T : G.space →L[ℂ] G.space, G.ActsOnSecond b T :=
  ⟨G.product.mapSecond G.product b hb, fun ξ η => G.product.mapSecond_tmul G.product b hb ξ η⟩

end Sector

namespace Net.CircleRep

variable {A : Net}

/-- A representation on the circle carried by a unitary. -/
def transfer (D : CircleRep A) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : D.space ≃ₗᵢ[ℂ] H) : CircleRep A where
  space := H
  act J h := e.conjStarAlgEquiv.toStarAlgHom.comp (D.act J h)
  act_normal J h := (isNormalMap_conjRep (allOperators D.space) e).comp
    (NormalStarAlgHom.ofRep (D.act J h) (D.act_normal J h) fun _ => mem_allOperators _)
  act_incl hJ hK f hf x := congrArg e.conjStarAlgEquiv (D.act_incl hJ hK f hf x)
  act_translate hJ hK f hf x := congrArg e.conjStarAlgEquiv (D.act_translate hJ hK f hf x)
  act_comm hJ hK h₁ h₂ x y := (D.act_comm hJ hK h₁ h₂ x y).map e.conjStarAlgEquiv

end Net.CircleRep

/-- **The coordinate of the outer circle.** `D` straightens the annulus; the outer arcs are
`t ↦ 3 D (t / 2) + 6`, which repeats after `16 / 3`. -/
theorem exists_outerCoordinate {D : ℝ → ℝ} (hD : IsCircleDiffeo D)
    (haff : ∀ t, 7 / 6 ≤ t → t ≤ 17 / 6 → D t = 2 * t - 4) :
    ∃ φ : CircleCoordinate, φ.period = 16 / 3 ∧
      ∀ t, -3 ≤ t → t ≤ 3 → φ.toFun t = 3 * D (t / 2) + 6 := by
  have hr : ∀ t, 7 / 3 ≤ t → t ≤ 17 / 3 → 3 * D (t / 2) + 6 = 3 * t - 6 := fun t h₁ h₂ => by
    rw [haff _ (by linarith) (by linarith)]
    ring
  have hl : ∀ t, -(17 / 3) ≤ t → t ≤ -(7 / 3) → 3 * D (t / 2) + 6 = 3 * t + 6 := fun t h₁ h₂ => by
    have h := hD.map_add_four (t / 2)
    rw [haff _ (by linarith) (by linarith)] at h
    linarith
  let f : ℝ → ℝ := fun u => 3 * D (2 * u / 3) + 6
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.mul (hD.contDiff.comp ((contDiff_const.mul contDiff_id).div_const 3))).add
      contDiff_const
  have hd : ∀ u, 0 < deriv f u := fun u => by
    have h := ((((hD.hasDerivAt (2 * u / 3)).comp u
      (((hasDerivAt_id' u).const_mul 2).div_const 3))).const_mul 3).add_const 6
    rw [show deriv f u = _ from h.deriv]
    exact mul_pos three_pos (mul_pos (hD.deriv_pos _) (by norm_num))
  have hm : ∀ u, |u - -2| < 1 / 4 → f (u + 4) = f u + 4 := fun u hu => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
    show 3 * D (2 * (u + 4) / 3) + 6 = 3 * D (2 * u / 3) + 6 + 4
    rw [show 2 * (u + 4) / 3 = (4 * (u + 4) / 3) / 2 by ring,
      show 2 * u / 3 = (4 * u / 3) / 2 by ring, hr _ (by linarith) (by linarith),
      hl _ (by linarith) (by linarith)]
    ring
  obtain ⟨Ψ, hΨ, η, hη, hΨf⟩ := IsCircleDiffeo.exists_periodisation hf hd (m := -2)
    (δ := 1 / 4) (by norm_num) hm
  let φ : CircleCoordinate :=
    { period := 16 / 3
      toFun := fun t => Ψ (3 * t / 4)
      contDiff := hΨ.contDiff.comp ((contDiff_const.mul contDiff_id).div_const 4)
      deriv_pos := fun t => by
        have h := (hΨ.hasDerivAt (3 * t / 4)).comp t
          (((hasDerivAt_id' t).const_mul 3).div_const 4)
        rw [show deriv (fun s => Ψ (3 * s / 4)) t = _ from h.deriv]
        exact mul_pos (hΨ.deriv_pos _) (by norm_num)
      periodic := fun t => by
        rw [show 3 * (t + 16 / 3) / 4 = 3 * t / 4 + 4 by ring]
        exact hΨ.map_add_four _ }
  have key : ∀ t, -(8 / 3) ≤ t → t ≤ 8 / 3 → φ.toFun t = 3 * D (t / 2) + 6 := fun t h₁ h₂ => by
    show Ψ (3 * t / 4) = _
    rw [hΨf _ (by linarith) (by linarith)]
    show 3 * D (2 * (3 * t / 4) / 3) + 6 = _
    ring_nf
  refine ⟨φ, rfl, fun t h₁ h₂ => ?_⟩
  rcases le_or_gt (-(8 / 3)) t with h | h
  · rcases le_or_gt t (8 / 3) with h' | h'
    · exact key t h h'
    · have e : φ.toFun (t - 16 / 3 + 16 / 3) = φ.toFun (t - 16 / 3) + 4 := φ.periodic _
      rw [sub_add_cancel, key (t - 16 / 3) (by linarith) (by linarith),
        hl (t - 16 / 3) (by linarith) (by linarith)] at e
      rw [e, hr t (by linarith) (by linarith)]
      ring
  · have e : φ.toFun (t + 16 / 3) = φ.toFun t + 4 := φ.periodic t
    rw [key (t + 16 / 3) (by linarith) (by linarith),
      hr (t + 16 / 3) (by linarith) (by linarith)] at e
    rw [hl t (by linarith) (by linarith)]
    linarith

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {F₁ : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
  (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard (TensorUnit.unitRight T) (TensorUnit.unitLeft T))

/-- The outer arc of the coevaluation circle commutes with the gluing interval. -/
theorem outerArc_comp_mem_boundedVectors {E₁ E₂ : BicolouredNet T trivial} {K : Sector E₁ E₂}
    (G : Sector.Gluing (hs.vacuumSector hA C) K) (u : (A.alg outerArc).Elements)
    (ξ : G.std.boundedVectors (hs.vacuumSector hA C).firstBimodule) :
    C.act outerArc outerArc_length u ∘L ξ.1 ∈
      G.std.boundedVectors (hs.vacuumSector hA C).firstBimodule :=
  (G.std.boundedVectorsComp (X := (hs.vacuumSector hA C).firstBimodule)
    (X' := (hs.vacuumSector hA C).firstBimodule) (C.act outerArc outerArc_length u)
    (fun y => (C.commute_act_pairRep hA isBlack_gluingBlack.separated _ _ outerArc_length
      (Or.inr ⟨by norm_num [outerArc, gluingBlack, Interval.reverse],
        by norm_num [outerArc, gluingBlack, Interval.reverse]⟩)
      (Or.inr ⟨by norm_num [outerArc, gluingBlack], by norm_num [outerArc, gluingBlack]⟩)
      u _).eq) ξ).2

/-- The outer circle of two glued folded circles commutes with the algebra of the inner arcs. -/
theorem commute_outerArcs
    (G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C))
    {Dc : CircleRep A} (Uc : Dc.space ≃ₗᵢ[ℂ] G₀.space)
    (harc₁ : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4),
      ∀ f : Interval.Emb J K, (∀ u, (f u : ℝ) = u / 3 + 2) → -1 ≤ J.lo → J.hi ≤ 1 → ∀ x,
        G₀.ActsOnFirst (C.act K hK (A.map f x)) (Uc.conjStarAlgEquiv (Dc.act J hJ x)))
    (harc₂ : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4),
      ∀ f : Interval.Emb J K, (∀ u, (f u : ℝ) = (u + 4) / 3) → 1 ≤ J.lo → J.hi ≤ 3 → ∀ x,
        G₀.ActsOnSecond (C.act K hK (A.map f x)) (Uc.conjStarAlgEquiv (Dc.act J hJ x)))
    {M : VonNeumannAlgebra G₀.space} {Gc : BicolouredNet trivial trivial}
    {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
    (hθ' : ∀ I, IsOrientedHom (N := ⟨G₀.space, M⟩) (I.positive = true) (θ' I))
    (hfirst : ∀ x, G₀.ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φG.left standard x)).1)
    (hsecond : ∀ y, G₀.ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φG.right standard y)).1)
    (hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
      Set.range fun y => (θ' _ (φG.right standard y)).1)) :
    ∀ m ∈ M, ∀ (J : Interval) (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements),
      Commute m ((Dc.transfer Uc).act J hJ x) := by
  have hbdd := outerArc_comp_mem_boundedVectors hs hA C G₀
  let e₁ : Interval.Emb upperHalf outerArc :=
    Interval.Emb.ofFun (fun u => u / 3 + 2) ((contDiff_id.div_const 3).add contDiff_const)
      (fun u _ => by simp) fun u hu => by
        obtain ⟨h₁, h₂⟩ : -1 ≤ u ∧ u ≤ 1 := hu
        exact ⟨show 5 / 3 ≤ u / 3 + 2 by linarith, show u / 3 + 2 ≤ 7 / 3 by linarith⟩
  let e₂ : Interval.Emb lowerHalf outerArc :=
    Interval.Emb.ofFun (fun u => (u + 4) / 3) ((contDiff_id.add contDiff_const).div_const 3)
      (fun u _ => by simp) fun u hu => by
        obtain ⟨h₁, h₂⟩ : 1 ≤ u ∧ u ≤ 3 := hu
        exact ⟨show 5 / 3 ≤ (u + 4) / 3 by linarith, show (u + 4) / 3 ≤ 7 / 3 by linarith⟩
  have hinB : ∀ (y : (s.alg standard.leftPart).Elements) u, Commute
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart y)
      (C.act outerArc outerArc_length u) := fun y u => by
    refine C.act_comm _ _ ?_ ?_ _ _
    · rw [BiInterval.mirrorBlack_oriented_hi]
      norm_num [outerArc, BiInterval.standard, BiInterval.leftPart]
    · rw [BiInterval.mirrorBlack_oriented_lo]
      norm_num [outerArc, BiInterval.standard, BiInterval.leftPart]
  have hinW : ∀ (y : (r.alg standard.rightPart).Elements) u, Commute
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (C.act outerArc outerArc_length u) := fun y u => by
    refine C.act_comm _ _ ?_ ?_ _ _
    · rw [BiInterval.mirrorWhite_oriented_hi]
      norm_num [outerArc, BiInterval.standard, BiInterval.rightPart]
    · rw [BiInterval.mirrorWhite_oriented_lo]
      norm_num [outerArc, BiInterval.standard, BiInterval.rightPart]
  have hstar : ∀ w, star (θ' standard w).1 = (θ' standard (star w)).1 := fun w =>
    (congrArg Subtype.val ((hθ' standard).map_star w)).symm
  have hMc : ∀ S : G₀.space →L[ℂ] G₀.space,
      (∀ x, Commute (θ' _ (φG.left standard x)).1 S) →
      (∀ y, Commute (θ' _ (φG.right standard y)).1 S) → ∀ m ∈ M, Commute m S := by
    intro S hl hr' m hm
    refine mem_commutant_iff.1 (mem_commutant_generated_iff.2 ?_) m
      (SetLike.le_def.1 (hgen.2 (subset_generated _)) hm)
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨(hl x).eq, ?_⟩
      rw [hstar, ← StarHomClass.map_star (φG.left standard).toStarAlgHom]
      exact (hl (star x)).eq
    · refine ⟨(hr' y).eq, ?_⟩
      rw [hstar, ← StarHomClass.map_star (φG.right standard).toStarAlgHom]
      exact (hr' (star y)).eq
  exact fun m hm => by
    refine CircleRep.commute_act_of_upper_lower (C := Dc.transfer Uc) hA (fun x => ?_) fun x => ?_
    · have hT' := harc₁ upperHalf_length outerArc_length e₁ (fun _ => rfl) le_rfl le_rfl x
      exact hMc _ (fun y => G₀.commute_actsOnFirst (Sector.upper_comp_mem_boundedVectors G₀ y)
          (hbdd _) (hinB y _) (hfirst y) hT')
        (fun y => (G₀.commute_actsOn (hbdd _) hT' (hsecond y)).symm) m hm
    · have hT' := harc₂ lowerHalf_length outerArc_length e₂ (fun _ => rfl) le_rfl le_rfl x
      exact hMc _ (fun y => G₀.commute_actsOn (Sector.upper_comp_mem_boundedVectors G₀ y)
          (hfirst y) hT')
        (fun y => G₀.commute_actsOnSecond (hinW y _) (hsecond y) hT') m hm

/-- The first half of the outer circle, read in a coordinate. -/
theorem actsOnFirst_readAct
    {G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C)}
    {Dc : CircleRep A} {Uc : Dc.space ≃ₗᵢ[ℂ] G₀.space}
    (harc₁ : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4),
      ∀ f : Interval.Emb J K, (∀ u, (f u : ℝ) = u / 3 + 2) → -1 ≤ J.lo → J.hi ≤ 1 → ∀ x,
        G₀.ActsOnFirst (C.act K hK (A.map f x)) (Uc.conjStarAlgEquiv (Dc.act J hJ x)))
    {P : Interval} (ψ : CircleCoordinate) (hP : P.hi - P.lo < ψ.period) (k : ℤ)
    (g : Interval.Emb P outerArc) (hg : ∀ t, 3 * (g t : ℝ) - 6 = ψ.toFun t + 4 * (k : ℝ))
    (w : (A.alg P).Elements) :
    G₀.ActsOnFirst (C.act outerArc outerArc_length (A.map g w))
      ((Dc.transfer Uc).readAct ψ P hP w) := by
  let J : Interval := (ψ.image P).shifted (4 * (k : ℝ))
  have l : -1 ≤ J.lo := by
    show -1 ≤ ψ.toFun P.lo + 4 * (k : ℝ)
    have h : 5 / 3 ≤ (g ⟨P.lo, P.lo_mem⟩ : ℝ) := (g ⟨P.lo, P.lo_mem⟩).2.1
    linarith [hg ⟨P.lo, P.lo_mem⟩]
  have h : J.hi ≤ 1 := by
    show ψ.toFun P.hi + 4 * (k : ℝ) ≤ 1
    have h : (g ⟨P.hi, P.hi_mem⟩ : ℝ) ≤ 7 / 3 := (g ⟨P.hi, P.hi_mem⟩).2.2
    linarith [hg ⟨P.hi, P.hi_mem⟩]
  have hJ : J.hi - J.lo < 4 := Interval.shifted_length (ψ.length_lt hP)
  have e := harc₁ hJ outerArc_length
    (Interval.Emb.ofFun (fun u => u / 3 + 2) ((contDiff_id.div_const 3).add contDiff_const)
      (fun u _ => by simp) fun u hu => ⟨show 5 / 3 ≤ u / 3 + 2 by linarith [hu.1],
        show u / 3 + 2 ≤ 7 / 3 by linarith [hu.2]⟩) (fun _ => rfl) l h
    (A.map (Interval.toShifted (ψ.image P) (4 * (k : ℝ))) (A.map (ψ.emb P) w))
  rw [Dc.act_translate_int (ψ.length_lt hP) hJ k _ (fun _ => rfl), ← A.map_comp,
    ← A.map_comp, A.map_congr (g := g) (fun t => ?_)] at e
  · exact e
  show (ψ.toFun t + 4 * (k : ℝ)) / 3 + 2 = g t
  linarith [hg t]

/-- The second half of the outer circle, read in a coordinate. -/
theorem actsOnSecond_readAct
    {G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C)}
    {Dc : CircleRep A} {Uc : Dc.space ≃ₗᵢ[ℂ] G₀.space}
    (harc₂ : ∀ {J K : Interval} (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4),
      ∀ f : Interval.Emb J K, (∀ u, (f u : ℝ) = (u + 4) / 3) → 1 ≤ J.lo → J.hi ≤ 3 → ∀ x,
        G₀.ActsOnSecond (C.act K hK (A.map f x)) (Uc.conjStarAlgEquiv (Dc.act J hJ x)))
    {P : Interval} (ψ : CircleCoordinate) (hP : P.hi - P.lo < ψ.period) (k : ℤ)
    (g : Interval.Emb P outerArc) (hg : ∀ t, 3 * (g t : ℝ) - 4 = ψ.toFun t + 4 * (k : ℝ))
    (w : (A.alg P).Elements) :
    G₀.ActsOnSecond (C.act outerArc outerArc_length (A.map g w))
      ((Dc.transfer Uc).readAct ψ P hP w) := by
  let J : Interval := (ψ.image P).shifted (4 * (k : ℝ))
  have l : 1 ≤ J.lo := by
    show 1 ≤ ψ.toFun P.lo + 4 * (k : ℝ)
    have h : 5 / 3 ≤ (g ⟨P.lo, P.lo_mem⟩ : ℝ) := (g ⟨P.lo, P.lo_mem⟩).2.1
    linarith [hg ⟨P.lo, P.lo_mem⟩]
  have h : J.hi ≤ 3 := by
    show ψ.toFun P.hi + 4 * (k : ℝ) ≤ 3
    have h : (g ⟨P.hi, P.hi_mem⟩ : ℝ) ≤ 7 / 3 := (g ⟨P.hi, P.hi_mem⟩).2.2
    linarith [hg ⟨P.hi, P.hi_mem⟩]
  have hJ : J.hi - J.lo < 4 := Interval.shifted_length (ψ.length_lt hP)
  have e := harc₂ hJ outerArc_length
    (Interval.Emb.ofFun (fun u => (u + 4) / 3) ((contDiff_id.add contDiff_const).div_const 3)
      (fun u _ => by simp) fun u hu => ⟨show 5 / 3 ≤ (u + 4) / 3 by linarith [hu.1],
        show (u + 4) / 3 ≤ 7 / 3 by linarith [hu.2]⟩) (fun _ => rfl) l h
    (A.map (Interval.toShifted (ψ.image P) (4 * (k : ℝ))) (A.map (ψ.emb P) w))
  rw [Dc.act_translate_int (ψ.length_lt hP) hJ k _ (fun _ => rfl), ← A.map_comp,
    ← A.map_comp, A.map_congr (g := g) (fun t => ?_)] at e
  · exact e
  show (ψ.toFun t + 4 * (k : ℝ) + 4) / 3 = g t
  linarith [hg t]

/-- The straightened rest of the counit circle as part of the outer arc. -/
theorem exists_straightened {D : ℝ → ℝ} (hDd : IsCircleDiffeo D)
    (haff : ∀ t, 7 / 6 ≤ t → t ≤ 17 / 6 → D t = 2 * t - 4) {P : Interval}
    (l : -(7 / 6) ≤ P.lo) (h : P.hi ≤ 7 / 6) :
    ∃ g : Interval.Emb P outerArc, ∀ t, (g t : ℝ) = D t + 4 :=
  ⟨Interval.Emb.ofFun (fun t => D t + 4) (hDd.contDiff.add contDiff_const)
      (fun t _ => by rw [deriv_add_const]; exact (hDd.deriv_pos t).ne') fun t ht => by
        have hlo := hDd.map_add_four (-(7 / 6))
        rw [haff _ (by norm_num) (by norm_num)] at hlo
        have hhi := haff (7 / 6) le_rfl (by norm_num)
        exact ⟨show 5 / 3 ≤ D t + 4 by
            linarith [hDd.strictMono.monotone (show -(7 / 6) ≤ t by linarith [ht.1])],
          show D t + 4 ≤ 7 / 3 by
            linarith [hDd.strictMono.monotone (show t ≤ 7 / 6 by linarith [ht.2])]⟩, fun _ => rfl⟩

/-- An arc of the counit sector, moved onto the outer arc. -/
theorem actsOnFirst_straightened {D : ℝ → ℝ}
    {G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C)}
    {G' : Sector.Gluing (counitSector hr hs tp hA C hu) (hr.vacuumSector hA C)}
    {W : G'.space ≃ₗᵢ[ℂ] G₀.space}
    (htf : ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
      (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = D t) → ∀ x (S : G'.space →L[ℂ] G'.space),
        G'.ActsOnFirst (C.act J hJ x) S →
          G₀.ActsOnFirst (C.act J' hJ' (A.map f x)) (W.conjStarAlgEquiv S))
    {J : Interval} (hJ : J.hi - J.lo < 4) (g : Interval.Emb J outerArc)
    (hg : ∀ t, (g t : ℝ) = D t + 4) (x : (A.alg J).Elements) (S : G'.space →L[ℂ] G'.space)
    (hS : G'.ActsOnFirst (C.act J hJ x) S) :
    G₀.ActsOnFirst (C.act outerArc outerArc_length (A.map g x)) (W.conjStarAlgEquiv S) := by
  have hlow : (outerArc.shifted (-4)).hi - (outerArc.shifted (-4)).lo < 4 :=
    Interval.shifted_length outerArc_length
  have h := htf hJ hlow ((outerArc.toShifted (-4)).comp g)
    (fun t => show (g t : ℝ) + -4 = D t by rw [hg]; ring) x S hS
  rwa [← C.act_map_eq_add_four hlow outerArc_length ((outerArc.toShifted (-4)).comp g) g
    (fun t => show (g t : ℝ) = (g t : ℝ) + -4 + 4 by ring) x] at h

/-- **The second sector of the triangle.** The outer arcs of two glued folded circles are one
circle, which commutes with the algebra of the inner arcs; read along the straightening it
is the horizontal fusion of the counit sector with the vacuum sector of the evaluation. -/
theorem exists_triangleSecond (hT : T.IsConformal) (hD : r.IsDefect)
    (hV : ∃ K : Sector r r, K.IsVacuum) (hfin : A.IsFinite) (hC : C.IsVacuum)
    (G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C))
    {M : VonNeumannAlgebra G₀.space} {Gc : BicolouredNet trivial trivial}
    {θ : ∀ I, M.toStarSubalgebra →ₗ[ℂ] (Gc.alg I).Elements}
    {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
    (hθ' : ∀ I, IsOrientedHom (N := ⟨G₀.space, M⟩) (I.positive = true) (θ' I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hmap : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, Gc.map f (θ I x) = θ J x)
    (hfirst : ∀ x, G₀.ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φG.left standard x)).1)
    (hsecond : ∀ y, G₀.ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φG.right standard y)).1)
    (hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
      Set.range fun y => (θ' _ (φG.right standard y)).1))
    {Q : BicolouredNet T trivial}
    (tpQ : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r Gc
        Q)
    (b : BicolouredNet.Fusion F₁ r Q)
    (hb₁ : ∀ z x, tp.iso standard.leftPart z = leftFactor _ x →
      tpQ.iso standard (b.left standard z) =
        leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hb₂ : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
      tpQ.iso standard (b.left standard z) = rightFactor _ (φG.left standard y))
    (hb₃ : ∀ y, tpQ.iso standard (b.right standard y) = rightFactor _ (φG.right standard y)) :
    ∃ U₂ : Sector Q (r.padded unitGap 0),
      Sector.HasFusedHalves b (BicolouredNet.leftUnitFusion hT hD hV)
        (counitSector hr hs tp hA C hu) (hr.vacuumSector hA C) U₂ := by
  obtain ⟨Dc, Uc, harc₁, harc₂⟩ := exists_gluedCircle hr hs hA hfin hC G₀
  let G' : Sector.Gluing (counitSector hr hs tp hA C hu) (hr.vacuumSector hA C) :=
    ⟨G₀.std, Classical.choice (G₀.std.nonempty_relativeTensorProduct _ _)⟩
  obtain ⟨D, V, J₀, W, hDd, haff, -, -, htf, hts⟩ :=
    exists_annulusTransport hr hs tp hA C hu G₀ G'
  obtain ⟨φ, hφp, hφ⟩ := exists_outerCoordinate hDd haff
  have hbdd := outerArc_comp_mem_boundedVectors hs hA C G₀
  let Cg : CircleRep A := Dc.transfer Uc
  have hMall := commute_outerArcs hr hs hA C G₀ Uc harc₁ harc₂ φG hθ' hfirst hsecond hgen
  let d : OuterData Cg Gc :=
    { coord := φ
      period_eq := hφp
      algebra := M
      commute_act := hMall
      value := θ'
      value_oriented := hθ'
      value_map := fun {I J} f x =>
        (congrArg (fun w => θ' J (Gc.map f w)) (h₂ I x)).symm.trans
          ((congrArg (θ' J) (hmap f _)).trans (h₁ J _)) }
  let U₂ : Sector Q (r.padded unitGap 0) := d.sector hr hA hC tpQ
  have hback : ∀ (S : G'.space →L[ℂ] G'.space) (op : G₀.space →L[ℂ] G₀.space),
      W.conjStarAlgEquiv S = op →
        (W.symm.toContinuousLinearEquiv : G₀.space →L[ℂ] G'.space) ∘L op ∘L
          (W.toContinuousLinearEquiv : G'.space →L[ℂ] G₀.space) = S := fun S op h => by
    subst h
    refine ContinuousLinearMap.ext fun v => ?_
    show W.symm (W (S (W.symm (W v)))) = S v
    rw [W.symm_apply_apply, W.symm_apply_apply]
  let R := counitSector hr hs tp hA C hu
  -- the upper half left over of the counit sector
  have hup : ∀ z, W.conjStarAlgEquiv (G'.product.toBimodule.left z) =
      U₂.upper standard isUpper_standard (b.left standard z) := by
    have hS : ∀ z, G'.ActsOnFirst (R.upper _ BiInterval.isUpper_leftPart z)
        (G'.product.toBimodule.left z) := fun z ξ ξ' η h =>
      G'.product.left_tmul z ξ ξ' η h
    let σ : NormalStarAlgHom (F₁.alg standard.leftPart).alg (allOperators G'.space) :=
      NormalStarAlgHom.ofRep G'.product.toBimodule.left G'.product.toBimodule.left_normal
        fun _ => mem_allOperators _
    refine rep_ext_of_tensor (R := F₁.alg standard.leftPart) (M := r.alg standard.leftPart)
      (N := s.alg standard.leftPart) (tp.iso standard.leftPart) (tp.bijective _)
      (π := (conjRep (allOperators G'.space) W).comp σ.toStarAlgHom)
      (π' := (U₂.upper standard isUpper_standard).comp (b.left standard).toStarAlgHom)
      ((isNormalMap_conjRep _ _).comp σ) ((U₂.upper_normal _ _).comp (b.left standard))
      (fun z x hz => ?_) (fun z y hz => ?_)
    · show W.conjStarAlgEquiv (G'.product.toBimodule.left z) =
        U₂.upper standard isUpper_standard (b.left standard z)
      have hP : standard.leftPart.mirrorWhite.oriented.hi -
          standard.leftPart.mirrorWhite.oriented.lo < φ.period := by
        rw [BiInterval.mirrorWhite_oriented_hi, BiInterval.mirrorWhite_oriented_lo, hφp]
        norm_num [BiInterval.standard, BiInterval.leftPart]
      have he : U₂.upper standard isUpper_standard (b.left standard z) =
          Cg.readAct φ standard.leftPart.mirrorWhite.oriented hP (hr.fold _ x) := by
        refine (d.sector_upper_first hr hA hC tpQ isUpper_standard (hb₁ z x hz)).trans ?_
        refine (congrArg (Cg.readAct _ _ _) (hr.fold_map _ x)).trans ?_
        refine Cg.readAct_map_eq (φ := φ) (ψ := φ) hP _ _ (fun t => ?_) _
        refine congrArg φ.toFun ?_
        show standard.mirrorWhite.sign * ((BiInterval.Emb.incl _ _).whiteDouble.toFun
          (standard.leftPart.mirrorWhite.ofOriented t) : ℝ) = t
        rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.Emb.incl
          (I := standard.leftPart.mirrorWhite) (J := standard.mirrorWhite) le_rfl le_rfl)
            fun _ _ _ => ⟨id, id⟩]
        show standard.mirrorWhite.sign * (standard.leftPart.mirrorWhite.sign * (t : ℝ)) = t
        rw [BiInterval.sign_of_positive (I := standard.mirrorWhite) rfl,
          BiInterval.sign_of_positive (I := standard.leftPart.mirrorWhite) rfl, one_mul, one_mul]
      let P := standard.leftPart.mirrorWhite.oriented.halved 0
      obtain ⟨g, hg⟩ : ∃ g : Interval.Emb P outerArc, ∀ t, (g t : ℝ) = D t + 4 :=
        exists_straightened hDd haff
        (by
          show -(7 / 6) ≤ standard.leftPart.mirrorWhite.oriented.lo / 2 + 0
          rw [BiInterval.mirrorWhite_oriented_lo]
          norm_num [BiInterval.standard, BiInterval.leftPart])
        (by
          show standard.leftPart.mirrorWhite.oriented.hi / 2 + 0 ≤ 7 / 6
          rw [BiInterval.mirrorWhite_oriented_hi]
          norm_num [BiInterval.standard, BiInterval.leftPart])
      have h := hS z
      rw [counitSector_upper_first hr hs tp hA C hu _ hz] at h
      have h' := actsOnFirst_straightened hr hs tp hA C hu htf _ g hg _ _ h
      rw [← A.map_comp] at h'
      rw [he]
      refine G₀.actsOnFirst_unique (hbdd _) h'
        (actsOnFirst_readAct hr hs hA C harc₁ φ hP 0 (g.comp (Interval.toHalved _ 0))
          (fun t => ?_) _)
      obtain ⟨t₁, t₂⟩ : standard.leftPart.mirrorWhite.oriented.lo ≤ (t : ℝ) ∧
        (t : ℝ) ≤ standard.leftPart.mirrorWhite.oriented.hi := t.2
      rw [BiInterval.mirrorWhite_oriented_lo] at t₁
      rw [BiInterval.mirrorWhite_oriented_hi] at t₂
      norm_num [BiInterval.standard, BiInterval.leftPart] at t₁ t₂
      show 3 * (g (Interval.toHalved _ _ t) : ℝ) - 6 = _
      rw [hg]
      show 3 * (D ((t : ℝ) / 2 + 0) + 4) - 6 = φ.toFun t + 4 * ((0 : ℤ) : ℝ)
      rw [hφ t (by linarith) (by linarith)]
      push_cast
      ring_nf
    · show W.conjStarAlgEquiv (G'.product.toBimodule.left z) =
        U₂.upper standard isUpper_standard (b.left standard z)
      have hlo : standard.leftPart.mirrorBlack.oriented.lo = -(1 / 3) :=
        BiInterval.mirrorBlack_oriented_lo _
      have hhi : standard.leftPart.mirrorBlack.oriented.hi = 1 / 3 :=
        BiInterval.mirrorBlack_oriented_hi _
      have hmB : standard.leftPart.mirrorBlack.oriented.hi -
          standard.leftPart.mirrorBlack.oriented.lo < 4 := by rw [hlo, hhi]; norm_num
      let f : Interval.Emb (standard.leftPart.mirrorBlack.oriented.halved 2)
          standard.leftPart.mirrorBlack.oriented :=
        Interval.Emb.ofFun D hDd.contDiff (fun t _ => (hDd.deriv_pos t).ne') fun t ht => by
          obtain ⟨h₁, h₂⟩ : standard.leftPart.mirrorBlack.oriented.lo / 2 + 2 ≤ t ∧
            t ≤ standard.leftPart.mirrorBlack.oriented.hi / 2 + 2 := ht
          rw [hlo] at h₁
          rw [hhi] at h₂
          rw [haff t (by linarith) (by linarith)]
          exact ⟨hlo.le.trans (by linarith), le_trans (by linarith) hhi.ge⟩
      have h := hS z
      rw [counitSector_upper_second hr hs tp hA C hu _ hz] at h
      have h' := htf _ hmB f (fun _ => rfl) _ _ h
      rw [← A.map_comp, C.act_incl hmB hmB _ (fun t => ?_)] at h'
      · rw [show U₂.upper standard isUpper_standard (b.left standard z) =
          (θ' standard (φG.left standard y)).1 from
            d.sector_upper_second hr hA hC tpQ isUpper_standard (hb₂ z y hz)]
        exact G₀.actsOnFirst_unique (Sector.upper_comp_mem_boundedVectors G₀ y) h' (hfirst y)
      show D ((t : ℝ) / 2 + 2) = t
      rw [haff _ (by linarith [hlo ▸ t.2.1]) (by linarith [hhi ▸ t.2.2])]
      ring
  -- the lower half left over of the counit sector
  obtain ⟨Φ, hΦn, hΦ⟩ := G'.product.exists_rep_first
    (R.lower _ BiInterval.isLower_leftPart) (R.lower_normal _ _) fun x y =>
      (R.black_lower_comm isBlack_gluingBlack BiInterval.isLower_leftPart
        (by norm_num [BiInterval.standard, BiInterval.leftPart, BiInterval.reverse, gluingBlack])
        _ x).symm
  let dl := (BicolouredNet.leftUnitFusion hT hD hV).left standard.reverse
  let P₁ : Interval := standard.reverse.leftPart.oriented
  have hP₁ : P₁.lo = -(1 / 3) ∧ P₁.hi = 1 := by
    constructor <;>
      norm_num [P₁, BiInterval.standard, BiInterval.leftPart, BiInterval.reverse,
        BiInterval.oriented]
  have hlo' : ∀ (I : BiInterval) (hI : I.IsLower) x, U₂.lower I hI x =
      Cg.readAct (φ.translate (-(8 / 3))) _ (d.paddedDouble_length hI)
        (hr.fold (I.pad unitGap 0) x) := fun I hI x => d.sector_lower hr hA hC tpQ hI x
  have hsign : (standard.reverse.pad unitGap 0).mirrorWhite.sign = -1 :=
    BiInterval.sign_of_negative rfl
  have hsign' : standard.reverse.leftPart.sign = -1 := BiInterval.sign_of_negative rfl
  have hdown : ∀ x, W.conjStarAlgEquiv (Φ x) =
      U₂.lower standard.reverse isLower_standard_reverse (dl x) := by
    let σ : NormalStarAlgHom (T.alg P₁).alg (allOperators G'.space) :=
      NormalStarAlgHom.ofRep Φ hΦn fun _ => mem_allOperators _
    refine rep_ext_of_tensor (R := T.alg P₁) (M := A.alg P₁) (N := A.reverse.alg P₁)
      (τ.iso P₁) (τ.bijective _)
      (π := (conjRep (allOperators G'.space) W).comp σ.toStarAlgHom)
      (π' := (U₂.lower standard.reverse isLower_standard_reverse).comp dl.toStarAlgHom)
      ((isNormalMap_conjRep _ _).comp σ) ((U₂.lower_normal _ isLower_standard_reverse).comp dl)
      (fun z x hz => ?_) (fun z y hz => ?_)
    · obtain rfl : z = τ.first P₁ x := (τ.bijective _).1 (hz.trans (τ.iso_first _ x).symm)
      show W.conjStarAlgEquiv (Φ (τ.first P₁ x)) =
        U₂.lower standard.reverse isLower_standard_reverse (dl (τ.first P₁ x))
      have hP : P₁.hi - P₁.lo < (φ.translate (-2)).period := by
        show _ < φ.period
        rw [hφp, hP₁.1, hP₁.2]
        norm_num
      have he : U₂.lower standard.reverse isLower_standard_reverse (dl (τ.first P₁ x)) =
          Cg.readAct (φ.translate (-2)) P₁ hP x := by
        refine (hlo' _ _ _).trans ((congrArg (Cg.readAct _ _ _) (hr.fold_white_first _ x)).trans ?_)
        refine Cg.readAct_map_eq (φ := φ.translate (-2)) (ψ := φ.translate _) hP _ _
          (fun t => ?_) x
        show φ.toFun ((standard.reverse.pad unitGap 0).mirrorWhite.sign *
          (standard.reverse.leftPart.sign * (t : ℝ) + -(unitGap : ℝ)) + -(8 / 3)) =
            φ.toFun (t + -2)
        rw [hsign, hsign', coe_unitGap]
        ring_nf
      obtain ⟨g, hg⟩ : ∃ g : Interval.Emb (P₁.halved (-1)) outerArc, ∀ t, (g t : ℝ) = D t + 4 :=
        exists_straightened hDd haff
        (by rw [Interval.halved_lo, hP₁.1]; norm_num) (by rw [Interval.halved_hi, hP₁.2]; norm_num)
      have h : G'.ActsOnFirst (C.act _ BiInterval.isLower_leftPart.separated_halved.left_length
          (A.map (P₁.toHalved (-1)) x)) (Φ (τ.first P₁ x)) := fun ξ ξ' η h => hΦ _ ξ ξ' η
        (h.trans (congrArg (· ∘L ξ.1)
          (counitSector_lower_first hr hs tp hA C hu BiInterval.isLower_leftPart x).symm))
      have h' := actsOnFirst_straightened hr hs tp hA C hu htf _ g hg _ _ h
      rw [← A.map_comp] at h'
      rw [he]
      refine G₀.actsOnFirst_unique (hbdd _) h'
        (actsOnFirst_readAct hr hs hA C harc₁ (φ.translate (-2)) hP 0
          (g.comp (Interval.toHalved _ (-1))) (fun t => ?_) _)
      obtain ⟨t₁, t₂⟩ : P₁.lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ P₁.hi := t.2
      rw [hP₁.1] at t₁
      rw [hP₁.2] at t₂
      show 3 * (g (Interval.toHalved _ _ t) : ℝ) - 6 = _
      rw [hg]
      show 3 * (D ((t : ℝ) / 2 + -1) + 4) - 6 = φ.toFun (t + -2) + 4 * ((0 : ℤ) : ℝ)
      rw [hφ _ (by linarith) (by linarith), show ((t : ℝ) + -2) / 2 = t / 2 + -1 by ring]
      push_cast
      ring
    · obtain rfl : z = τ.second P₁ y := (τ.bijective _).1 (hz.trans (τ.iso_second _ y).symm)
      show W.conjStarAlgEquiv (Φ (τ.second P₁ y)) =
        U₂.lower standard.reverse isLower_standard_reverse (dl (τ.second P₁ y))
      have hP : P₁.reverse.hi - P₁.reverse.lo < (φ.translate 2).period := by
        show -P₁.lo - -P₁.hi < φ.period
        rw [hφp, hP₁.1, hP₁.2]
        norm_num
      have he : U₂.lower standard.reverse isLower_standard_reverse (dl (τ.second P₁ y)) =
          Cg.readAct (φ.translate 2) P₁.reverse hP y := by
        refine (hlo' _ _ _).trans
          ((congrArg (Cg.readAct _ _ _) (hr.fold_white_second _ y)).trans ?_)
        refine Cg.readAct_map (φ := φ.translate 2) (ψ := φ.translate _) hP _ _ (-1)
          (fun t => ?_) y
        show φ.toFun ((standard.reverse.pad unitGap 0).mirrorWhite.sign *
          -(standard.reverse.leftPart.sign * -(t : ℝ) + -(unitGap : ℝ)) + -(8 / 3)) =
            φ.toFun (t + 2) + 4 * ((-1 : ℤ) : ℝ)
        rw [hsign, hsign', coe_unitGap,
          show -1 * -(-1 * -(t : ℝ) + -(2 / 3)) + -(8 / 3) = (t : ℝ) + 2 - 16 / 3 by ring]
        have e := φ.periodic ((t : ℝ) + 2 - 16 / 3)
        rw [hφp, sub_add_cancel] at e
        push_cast
        linarith
      obtain ⟨g, hg⟩ : ∃ g : Interval.Emb (P₁.reverse.halved 1) outerArc,
          ∀ t, (g t : ℝ) = D t + 4 :=
        exists_straightened hDd haff
        (by show -(7 / 6) ≤ -P₁.hi / 2 + 1; rw [hP₁.2]; norm_num)
        (by show -P₁.lo / 2 + 1 ≤ 7 / 6; rw [hP₁.1]; norm_num)
      have h : G'.ActsOnFirst (C.act _ BiInterval.isLower_leftPart.separated_halved.right_length
          (A.map (P₁.reverse.toHalved 1) y)) (Φ (τ.second P₁ y)) := fun ξ ξ' η h => hΦ _ ξ ξ' η
        (h.trans (congrArg (· ∘L ξ.1)
          (counitSector_lower_second hr hs tp hA C hu BiInterval.isLower_leftPart y).symm))
      have h' : G₀.ActsOnFirst (C.act outerArc outerArc_length
          (A.map (g.comp (Interval.toHalved P₁.reverse 1)) y))
          (W.conjStarAlgEquiv (Φ (τ.second P₁ y))) :=
        (congrArg (fun w => G₀.ActsOnFirst (C.act outerArc outerArc_length w)
          (W.conjStarAlgEquiv (Φ (τ.second P₁ y))))
            (A.map_comp g (Interval.toHalved P₁.reverse 1) y)).mpr
              (actsOnFirst_straightened hr hs tp hA C hu htf _ g hg _ _ h)
      rw [he]
      refine G₀.actsOnFirst_unique (hbdd _) h'
        (actsOnFirst_readAct hr hs hA C harc₁ (φ.translate 2) hP 0
          (g.comp (Interval.toHalved _ 1)) (fun t => ?_) _)
      obtain ⟨t₁, t₂⟩ : -P₁.hi ≤ (t : ℝ) ∧ (t : ℝ) ≤ -P₁.lo := t.2
      rw [hP₁.2] at t₁
      rw [hP₁.1] at t₂
      show 3 * (g (Interval.toHalved _ _ t) : ℝ) - 6 = _
      rw [hg]
      show 3 * (D ((t : ℝ) / 2 + 1) + 4) - 6 = φ.toFun (t + 2) + 4 * ((0 : ℤ) : ℝ)
      rw [hφ _ (by linarith) (by linarith), show ((t : ℝ) + 2) / 2 = t / 2 + 1 by ring]
      push_cast
      ring
  refine ⟨U₂, G', W, fun z => ?_, fun y => ?_, fun x => ?_, fun y => ?_⟩
  · exact (congrArg (G'.ActsOnFirst _) (hback _ _ (hup z))).mpr
      fun ξ ξ' η h => G'.product.left_tmul z ξ ξ' η h
  · obtain ⟨S, hS⟩ := G'.exists_actsOnSecond
      (b := (hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y) fun n =>
        ((hr.vacuumSector hA C).white_upper_comm isWhite_gluingWhite BiInterval.isUpper_rightPart
          (by norm_num [BiInterval.standard, BiInterval.rightPart, gluingWhite]) _ y).symm
    exact (congrArg (G'.ActsOnSecond _) (hback S _ ((G₀.actsOnSecond_unique (hts _ _ hS)
      (hsecond y)).trans
        (d.sector_upper_second hr hA hC tpQ isUpper_standard (hb₃ y)).symm))).mpr hS
  · exact (congrArg (G'.ActsOnFirst _) (hback _ _ (hdown x))).mpr
      fun ξ ξ' η h => hΦ x ξ ξ' η h
  · obtain ⟨S, hS⟩ := G'.exists_actsOnSecond
      (b := (hr.vacuumSector hA C).lower _ BiInterval.isLower_rightPart y) fun n =>
        ((hr.vacuumSector hA C).white_lower_comm isWhite_gluingWhite BiInterval.isLower_rightPart
          (by norm_num [BiInterval.standard, BiInterval.rightPart, BiInterval.reverse,
            gluingWhite]) _ y).symm
    let I := standard.reverse.rightPart
    have hlo : I.mirrorWhite.oriented.lo = -(1 / 3) := BiInterval.mirrorWhite_oriented_lo _
    have hhi : I.mirrorWhite.oriented.hi = -(-(1 / 3)) := BiInterval.mirrorWhite_oriented_hi _
    have hP : I.mirrorWhite.oriented.hi - I.mirrorWhite.oriented.lo <
        (φ.translate (-(8 / 3))).period := by
      show _ < φ.period
      rw [hφp, hlo, hhi]
      norm_num
    let g : Interval.Emb I.mirrorWhite.oriented outerArc :=
      Interval.Emb.shift 2 (show 5 / 3 ≤ I.mirrorWhite.oriented.lo + 2 by rw [hlo]; norm_num)
        (show I.mirrorWhite.oriented.hi + 2 ≤ 7 / 3 by rw [hhi]; norm_num)
    have he : U₂.lower standard.reverse isLower_standard_reverse
        ((BicolouredNet.leftUnitFusion hT hD hV).right standard.reverse y) =
          Cg.readAct (φ.translate (-(8 / 3))) I.mirrorWhite.oriented hP (hr.fold I y) := by
      rw [hlo']
      refine (congrArg (Cg.readAct _ _ _) (hr.fold_map _ y)).trans ?_
      refine Cg.readAct_map_eq (φ := φ.translate _) (ψ := φ.translate _) hP _ _ (fun t => ?_) _
      refine congrArg (φ.translate (-(8 / 3))).toFun ?_
      show (standard.reverse.pad unitGap 0).mirrorWhite.sign *
        (standard.reverse.rightIncl.whiteDouble.toFun (I.mirrorWhite.ofOriented t) : ℝ) = t
      rw [← BiInterval.Emb.eq_whiteDouble (G := BiInterval.Emb.incl (I := I.mirrorWhite)
        (J := (standard.reverse.pad unitGap 0).mirrorWhite)
        (by norm_num [I, BiInterval.standard, BiInterval.reverse, BiInterval.rightPart,
          BiInterval.mirrorWhite, BiInterval.pad, coe_unitGap])
        (by norm_num [I, BiInterval.standard, BiInterval.reverse, BiInterval.rightPart,
          BiInterval.mirrorWhite, BiInterval.pad, coe_unitGap])) fun _ _ _ => ⟨id, id⟩]
      show (standard.reverse.pad unitGap 0).mirrorWhite.sign * (I.mirrorWhite.sign * (t : ℝ)) = t
      rw [hsign, BiInterval.sign_of_negative (I := I.mirrorWhite) rfl]
      ring
    have h := hts _ _ hS
    rw [show (hr.vacuumSector hA C).lower _ BiInterval.isLower_rightPart y =
      C.act outerArc outerArc_length (A.map g (hr.fold I y)) from
        C.act_map_eq outerArc_length _ g (Interval.toShifted _ 2) (fun _ => rfl) _] at h
    refine (congrArg (G'.ActsOnSecond _) (hback S _ ((G₀.actsOnSecond_unique h
      (actsOnSecond_readAct hr hs hA C harc₂ (φ.translate (-(8 / 3))) hP 1 g
        (fun t => ?_) _)).trans he.symm))).mpr hS
    obtain ⟨t₁, t₂⟩ : I.mirrorWhite.oriented.lo ≤ (t : ℝ) ∧
      (t : ℝ) ≤ I.mirrorWhite.oriented.hi := t.2
    rw [hlo] at t₁
    rw [hhi] at t₂
    show 3 * ((t : ℝ) + 2) - 4 = φ.toFun (t + -(8 / 3)) + 4 * ((1 : ℤ) : ℝ)
    have e := hDd.map_add_four (((t : ℝ) + -(8 / 3)) / 2)
    rw [haff _ (by linarith) (by linarith)] at e
    rw [hφ _ (by linarith) (by linarith)]
    push_cast
    linarith

end Net.IsEvaluation

end ConformalNet

/-
The second sector of the triangle identity seen on two folded circles.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusAdjunction
import Canon.Lemmas.ConformalNet.Dual.AnnulusTransport
import Canon.Lemmas.ConformalNet.Dual.ScalarHorizontal
import Canon.Lemmas.ConformalNet.Dual.UnitFusion

/-!
# The second sector of the triangle on two folded circles

The second sector of the triangle identity on the evaluation lives on the glued annulus, which is
carried to the gluing of two folded vacuum circles. There the values of the two middle defects
are the inner arcs, and all the others act through the outer arcs, moved by the straightening
diffeomorphism.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_triangleTransport`: the values on the folded circles.
* `ConformalNet.Net.IsEvaluation.upper_boundary_eq`: the algebra of the inner arcs.
-/

open Set VonNeumannAlgebra
open scoped NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

namespace Net

/-- The outer arc is shorter than the circle. -/
theorem outerArc_length : outerArc.hi - outerArc.lo < 4 := by norm_num [outerArc]

namespace IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {F₁ : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
  (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard (TensorUnit.unitRight T) (TensorUnit.unitLeft T))

/-- **The second sector on the folded circles.** The straightening `D` of the annulus and a
unitary `Ut` under which the middle defects of the second sector are the inner arcs and the
other values are outer arcs moved by `D`. -/
theorem exists_triangleTransport (hT : T.IsConformal) (hD : r.IsDefect)
    (hV : ∃ K : Sector r r, K.IsVacuum)
    (G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C))
    {Q : BicolouredNet T trivial} (b : BicolouredNet.Fusion F₁ r Q)
        {U₂ : Sector Q (r.padded unitGap 0)}
    (hU₂ : Sector.HasFusedHalves b (BicolouredNet.leftUnitFusion hT hD hV)
      (counitSector hr hs tp hA C hu) (hr.vacuumSector hA C) U₂) :
    ∃ (D : ℝ → ℝ) (Ut : G₀.space ≃ₗᵢ[ℂ] U₂.space),
      IsCircleDiffeo D ∧ (∀ t, 7 / 6 ≤ t → t ≤ 17 / 6 → D t = 2 * t - 4) ∧
      (∀ z x, tp.iso standard.leftPart z = leftFactor _ x →
        ∀ g : Interval.Emb (standard.leftPart.mirrorWhite.oriented.halved 0) outerArc,
          (∀ t, (g t : ℝ) = D t + 4) →
            G₀.ActsOnFirst (C.act outerArc outerArc_length
                (A.map g (A.map (Interval.toHalved _ 0) (hr.fold standard.leftPart x))))
              (Ut.symm.conjStarAlgEquiv (U₂.upper _ isUpper_standard (b.left standard z)))) ∧
      (∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
        G₀.ActsOnFirst ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart y)
          (Ut.symm.conjStarAlgEquiv (U₂.upper _ isUpper_standard (b.left standard z)))) ∧
      (∀ y, G₀.ActsOnSecond ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
          (Ut.symm.conjStarAlgEquiv (U₂.upper _ isUpper_standard (b.right standard y)))) ∧
      (∀ u, ∀ g : Interval.Emb (standard.reverse.leftPart.oriented.halved (-1)) outerArc,
          (∀ t, (g t : ℝ) = D t + 4) →
            G₀.ActsOnFirst (C.act outerArc outerArc_length
                (A.map g (A.map (Interval.toHalved _ (-1)) u)))
              (Ut.symm.conjStarAlgEquiv (U₂.lower _ isLower_standard_reverse
                (r.white standard.reverse.leftUnit (τ.first _ u))))) ∧
      (∀ u, ∀ g : Interval.Emb (standard.reverse.leftPart.oriented.reverse.halved 1) outerArc,
          (∀ t, (g t : ℝ) = D t + 4) →
            G₀.ActsOnFirst (C.act outerArc outerArc_length
                (A.map g (A.map (Interval.toHalved _ 1) u)))
              (Ut.symm.conjStarAlgEquiv (U₂.lower _ isLower_standard_reverse
                (r.white standard.reverse.leftUnit (τ.second _ u))))) ∧
      ∀ y, G₀.ActsOnSecond ((hr.vacuumSector hA C).lower _ BiInterval.isLower_rightPart y)
        (Ut.symm.conjStarAlgEquiv (U₂.lower _ isLower_standard_reverse
          (r.map standard.reverse.rightIncl y))) := by
  obtain ⟨G', U, hu₁, hu₂, hl₁, hl₂⟩ := hU₂
  obtain ⟨D, V, J₀, W, hDd, haff, -, -, htf, hts⟩ :=
    exists_annulusTransport hr hs tp hA C hu G₀ G'
  have hlow : (outerArc.shifted (-4)).hi - (outerArc.shifted (-4)).lo < 4 :=
    Interval.shifted_length outerArc_length
  have hfirst : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (g : Interval.Emb J outerArc),
      (∀ t, (g t : ℝ) = D t + 4) → ∀ x (S : G'.space →L[ℂ] G'.space),
        G'.ActsOnFirst (C.act J hJ x) S → G₀.ActsOnFirst
          (C.act outerArc outerArc_length (A.map g x)) (W.conjStarAlgEquiv S) :=
    fun {J} hJ g hg x S hS => by
      have h := htf hJ hlow ((outerArc.toShifted (-4)).comp g)
        (fun t => show (g t : ℝ) + -4 = D t by rw [hg]; ring) x S hS
      rw [← C.act_map_eq_add_four hlow outerArc_length ((outerArc.toShifted (-4)).comp g) g
        (fun t => show (g t : ℝ) = (g t : ℝ) + -4 + 4 by ring) x] at h
      exact h
  refine ⟨D, W.symm.trans U, hDd, haff, fun z x hz g hg => ?_, fun z y hz => ?_,
    fun y => hts _ _ (hu₂ y), fun u g hg => ?_, fun u g hg => ?_, fun y => hts _ _ (hl₂ y)⟩
  · have h := hu₁ z
    rw [counitSector_upper_first hr hs tp hA C hu _ hz] at h
    exact hfirst _ g hg _ _ h
  · have h := hu₁ z
    rw [counitSector_upper_second hr hs tp hA C hu _ hz] at h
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
    have h' := htf _ hmB f (fun _ => rfl) _ _ h
    rw [← A.map_comp, C.act_incl hmB hmB _ (fun t => ?_)] at h'
    · exact h'
    show D ((t : ℝ) / 2 + 2) = t
    rw [haff _ (by linarith [hlo ▸ t.2.1]) (by linarith [hhi ▸ t.2.2])]
    ring
  · have h := hl₁ (τ.first _ u)
    rw [counitSector_lower_first hr hs tp hA C hu] at h
    exact hfirst _ g hg _ _ h
  · have h := hl₁ (τ.second _ u)
    rw [counitSector_lower_second hr hs tp hA C hu] at h
    exact hfirst _ g hg _ _ h

/-- **The algebra of the inner arcs in the second sector.** -/
theorem upper_boundary_eq {G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C)}
    {M : VonNeumannAlgebra G₀.space} {Gc : BicolouredNet trivial trivial}
    {θ : ∀ I, M.toStarSubalgebra →ₗ[ℂ] (Gc.alg I).Elements}
    {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
    (hθ : ∀ I, IsOrientedHom (M := ⟨G₀.space, M⟩) (I.positive = true) (θ I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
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
    (hb₂ : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
      tpQ.iso standard (b.left standard z) = rightFactor _ (φG.left standard y))
    (hb₃ : ∀ y, tpQ.iso standard (b.right standard y) = rightFactor _ (φG.right standard y))
    {E : BicolouredNet T trivial} {U₂ : Sector Q E} (Ut : G₀.space ≃ₗᵢ[ℂ] U₂.space)
    (hUl : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
      G₀.ActsOnFirst ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart y)
        (Ut.symm.conjStarAlgEquiv (U₂.upper _ isUpper_standard (b.left standard z))))
    (hUr : ∀ y, G₀.ActsOnSecond ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
        (Ut.symm.conjStarAlgEquiv (U₂.upper _ isUpper_standard (b.right standard y))))
    (z : (Q.alg standard).Elements) (m : M.toStarSubalgebra)
    (hz : tpQ.iso standard z = rightFactor _ (θ standard m)) (p : G₀.space) :
    U₂.upper standard isUpper_standard z (Ut p) = Ut (m.1 p) := by
  obtain ⟨ι, -, hι⟩ := (tpQ.iso standard).exists_inverse (tpQ.bijective _)
  let θh : NormalStarAlgHom M (Gc.alg standard).alg := (hθ standard).toNormalStarAlgHom rfl
  let j₂ : NormalStarAlgHom M (Q.alg standard).alg :=
    ι.comp ((rightFactorHom (r.alg standard).alg (Gc.alg standard).alg).comp θh)
  have hj₂ : ∀ m, tpQ.iso standard (j₂ m) = rightFactor _ (θ standard m) := fun m =>
    congrArg (fun f => f (rightFactor (r.alg standard).alg (θh m))) hι
  obtain rfl : z = j₂ m := (tpQ.bijective standard).1 (hz.trans (hj₂ m).symm)
  have hconj : ∀ (op : U₂.space →L[ℂ] U₂.space) (p : G₀.space),
      op (Ut p) = Ut (Ut.symm.conjStarAlgEquiv op p) := fun op p =>
    (Ut.apply_symm_apply _).symm
  have hl : ∀ y p, Ut ((θ' _ (φG.left standard y)).1 p) =
      U₂.upper standard isUpper_standard (j₂ (θ' _ (φG.left standard y))) (Ut p) := fun y p => by
    obtain ⟨w, hw⟩ := (tp.bijective standard.leftPart).2 (rightFactor _ y)
    have hj : j₂ (θ' _ (φG.left standard y)) = b.left standard w :=
      (tpQ.bijective standard).1 ((hj₂ _).trans
        ((congrArg (rightFactor _) (h₂ _ _)).trans (hb₂ w y hw).symm))
    rw [hj, hconj]
    exact congrArg Ut (DFunLike.congr_fun (G₀.actsOnFirst_unique
      (Sector.upper_comp_mem_boundedVectors G₀ y) (hfirst y) (hUl w y hw)) p)
  have hr' : ∀ y p, Ut ((θ' _ (φG.right standard y)).1 p) =
      U₂.upper standard isUpper_standard (j₂ (θ' _ (φG.right standard y))) (Ut p) := fun y p => by
    have hj : j₂ (θ' _ (φG.right standard y)) = b.right standard y :=
      (tpQ.bijective standard).1 ((hj₂ _).trans
        ((congrArg (rightFactor _) (h₂ _ _)).trans (hb₃ y).symm))
    rw [hj, hconj]
    exact congrArg Ut (DFunLike.congr_fun (G₀.actsOnSecond_unique (hsecond y) (hUr y)) p)
  have hstar : ∀ w, star (θ' standard w) = θ' standard (star w) := fun w => by
    conv_lhs => rw [← h₁ standard (star (θ' standard w))]
    exact congrArg (θ' standard) (((hθ standard).map_star _).trans (congrArg star (h₂ _ _)))
  refine (DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators (Q := M)
    (hgen.2 (subset_generated _))
    (NormalStarAlgHom.id M).rep ((U₂.upper standard isUpper_standard).comp j₂.toStarAlgHom)
    (NormalStarAlgHom.id M).isNormalMap_rep ((U₂.upper_normal _ _).comp j₂)
    (Ut.toContinuousLinearEquiv : G₀.space →L[ℂ] U₂.space) ?_ m) p).symm
  rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
  · refine ⟨θ' _ (φG.left standard y), rfl, ContinuousLinearMap.ext (hl y), ?_⟩
    rw [hstar, ← StarHomClass.map_star (φG.left standard).toStarAlgHom]
    exact ContinuousLinearMap.ext (hl (star y))
  · refine ⟨θ' _ (φG.right standard y), rfl, ContinuousLinearMap.ext (hr' y), ?_⟩
    rw [hstar, ← StarHomClass.map_star (φG.right standard).toStarAlgHom]
    exact ContinuousLinearMap.ext (hr' (star y))

end IsEvaluation

end Net

end ConformalNet

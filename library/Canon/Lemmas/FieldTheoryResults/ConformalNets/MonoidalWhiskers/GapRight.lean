/-
Right gap units of tensor products of nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapPositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.StandardCone

/-!
# Right gap units of tensor products

Right gap units read the upper half of the vacuum through the left action of the gluing interval on
its white end and through the right action on the rest, in the same way for all nets, and pull the
cone of the vacuum back to the cone that left gap units pull back. So through the splitting by left
gap units the right gap unit of a tensor product is the tensor product of the right gap units.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.rightGapUnit_tensor`: right gap units of tensor products.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open BiInterval (standard isUpper_standard isUpper_rightPart)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The upper half is covered by two intervals on which right gap units turn the two actions of the
middle standard form into the left action of the vacuum, the same intervals for all nets. -/
theorem exists_rightGapReading (O : Operations) {c d : ℝ → ℝ} (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) :
    ∃ (J : Interval) (f : Interval.Emb standard.rightPart.oriented standard.oriented)
      (g : Interval.Emb J standard.oriented) (j : Interval.Emb J gluingInterval)
      (k : Interval.Emb standard.rightPart.oriented gluingInterval),
      f.range ∪ g.range = standard.oriented.carrier ∧
      ∀ (N : FiniteNet) (U : (O.middle N).space ≃ₗᵢ[ℂ]
          (O.vacuum (Defect.identity N)).sector.space),
        IsGapUnitRight c d (O.middle N) U →
          (∀ y v, O.middleRead N U ((O.middle N).rep (N.net.map j y) v) =
            (O.standard (Defect.identity N)).rep (N.net.map g y) (O.middleRead N U v)) ∧
          ∀ x v, O.middleRead N U (((O.middle N).right (N.net.map k x)).unop v) =
            (O.standard (Defect.identity N)).rep (N.net.map f x) (O.middleRead N U v) := by
  let J : Interval := ⟨-1, -(1 / 3), by norm_num⟩
  have hJ : J.IsWhite :=
    ⟨show (-2 : ℝ) < -1 by norm_num, show (-(1 / 3) : ℝ) < 0 by norm_num⟩
  have h : standard.lo ≤ J.lo := le_refl (-1 : ℝ)
  let e : BiInterval.Emb standard.rightPart standard := BiInterval.Emb.incl
    (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) (le_refl (1 : ℝ))
  let g : Interval.Emb J standard.oriented :=
    standard.toOriented.comp (BiInterval.WhiteEmb.incl (I := standard) h hJ.2).toEmb
  let j : Interval.Emb J gluingInterval := Interval.Emb.shift 1
    (by norm_num [J, gluingInterval]) (by norm_num [J, gluingInterval])
  obtain ⟨k, hk⟩ := exists_upperGapEmbRight hc hid
  refine ⟨J, e.oriented, g, j, k, ?_, fun N U hU => ?_⟩
  · refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun t ht => ?_
    · rintro _ ⟨s, rfl⟩
      exact (e.oriented.toFun s).2
    · rintro _ ⟨s, rfl⟩
      exact (g.toFun s).2
    · obtain ⟨h₁, h₂⟩ : -1 ≤ t ∧ t ≤ 1 := ht
      rcases le_total t (-(1 / 3)) with h' | h'
      · exact Or.inr ⟨⟨t, h₁, h'⟩, one_mul t⟩
      · exact Or.inl ⟨⟨t, h', h₂⟩, (one_mul _).trans (one_mul t)⟩
  let D := Defect.identity N
  let V := (O.vacuum D).sector
  obtain ⟨hl, -⟩ := O.isBimoduleUnitary_vacuumIso D
  have key : ∀ z v, (O.vacuumIso D).symm (V.toBimodule.left z v) =
      (O.standard D).rep z ((O.vacuumIso D).symm v) := fun z v =>
    (O.vacuumIso D).injective (((O.vacuumIso D).apply_symm_apply _).trans
      (((hl z _).trans (congrArg (V.toBimodule.left z)
        ((O.vacuumIso D).apply_symm_apply v))).symm))
  refine ⟨fun y v => ?_, fun x v => ?_⟩
  · refine (congrArg (O.vacuumIso D).symm (hU.1 _ v)).trans (Eq.trans ?_ (key _ _))
    refine congrArg (fun T : V.space →L[ℂ] V.space => (O.vacuumIso D).symm (T (U v))) ?_
    show V.white gluingWhite isWhite_gluingWhite (N.net.map toGluingWhite (N.net.map j y)) =
      V.upper standard isUpper_standard (N.net.map g y)
    refine Eq.trans ?_ (V.upper_white hJ isUpper_standard h y).symm
    rw [← N.net.map_comp, N.net.map_congr (g := Interval.Emb.incl (I := J) (J := gluingWhite)
      (by norm_num [J, gluingWhite]) (by norm_num [J, gluingWhite])) fun t => ?_]
    · exact V.white_incl hJ isWhite_gluingWhite _ _ y
    · show (t : ℝ) + 1 + -1 = (t : ℝ)
      ring
  · refine (congrArg (O.vacuumIso D).symm (hU.2.1 k hk x v)).trans (Eq.trans ?_ (key _ _))
    exact congrArg (fun T : V.space →L[ℂ] V.space => (O.vacuumIso D).symm (T (U v)))
      (V.upper_incl isUpper_rightPart isUpper_standard _ _ x).symm

namespace Choices

variable (C : Choices)

set_option maxHeartbeats 800000 in
-- the unitaries between the tensor products of standard forms make unification slow
/-- **The right gap unit of a tensor product is the tensor product of the right gap units** for
every identification of vacuum sectors for which the left one is. -/
theorem rightGapUnit_tensor {A A' : FiniteNet}
    {U : (C.op.vacuum (Defect.identity (A.tensor A'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
      (C.op.vacuum (Defect.identity A)).sector.space
      (C.op.vacuum (Defect.identity A')).sector.space}
    (hU : ∀ z, U (C.leftGapUnit (A.tensor A') z) = map
      ((C.leftGapUnit A).toContinuousLinearEquiv :
        _ →L[ℂ] (C.op.vacuum (Defect.identity A)).sector.space)
      ((C.leftGapUnit A').toContinuousLinearEquiv :
        _ →L[ℂ] (C.op.vacuum (Defect.identity A')).sector.space)
      (C.middleSplitting.iso A A' z))
    (z : (C.op.middle (A.tensor A')).space) :
    U (C.rightGapUnit (A.tensor A') z) = map
      ((C.rightGapUnit A).toContinuousLinearEquiv :
        _ →L[ℂ] (C.op.vacuum (Defect.identity A)).sector.space)
      ((C.rightGapUnit A').toContinuousLinearEquiv :
        _ →L[ℂ] (C.op.vacuum (Defect.identity A')).sector.space)
      (C.middleSplitting.iso A A' z) := by
  let N := A.tensor A'
  let τ := A.tensorProduct A'
  let S := C.op.standard (Defect.identity N)
  let S₁ := C.op.standard (Defect.identity A)
  let S₂ := C.op.standard (Defect.identity A')
  let w := C.middleSplitting.iso A A'
  obtain ⟨w₀, hw₀, hM⟩ := C.op.exists_isTensorStandard_gapSplitting C.leftGapUnit A A'
  let R := C.op.middleRead N (C.rightGapUnit N)
  let R₁ := C.op.middleRead A (C.rightGapUnit A)
  let R₂ := C.op.middleRead A' (C.rightGapUnit A')
  let L := C.op.middleRead N (C.leftGapUnit N)
  obtain ⟨m, hm'⟩ := exists_unitary_eq_map R₁ R₂
  have hm : ∀ a b, m (tensorVector a b) = tensorVector (R₁ a) (R₂ b) := fun a b =>
    (hm' _).trans (map_tensorVector _ _ _ _)
  let R' := (w.trans m).trans w₀.symm
  have hR' : ∀ v, w₀ (R' v) = m (w v) := fun v => w₀.apply_symm_apply _
  let u := R.symm.trans R'
  have hu : ∀ v, u (R v) = R' v := fun v => congrArg R' (R.symm_apply_apply v)
  obtain ⟨J, f, g, j, k, hcov, hread⟩ := exists_rightGapReading C.op
    C.rightConversion.isGapCollapse_collapse C.rightConversion.collapse_id
  obtain ⟨hg, hf⟩ := hread N _ (C.isGapUnitRight N)
  obtain ⟨hg₁, hf₁⟩ := hread A _ (C.isGapUnitRight A)
  obtain ⟨hg₂, hf₂⟩ := hread A' _ (C.isGapUnitRight A')
  obtain ⟨ι, hι, hι'⟩ := (τ.iso standard.oriented).exists_inverse (τ.bijective standard.oriented)
  have hforth : ∀ t, τ.iso standard.oriented (ι t) = t := fun t => congrArg (fun F => F t) hι'
  have hback : ∀ t, ι (τ.iso standard.oriented t) = t := fun t => congrArg (fun F => F t) hι
  obtain ⟨hs₁, hs₂⟩ := C.middleSplitting.isTensorSplit A A'
  have hl₁ : ∀ x v, u (S.rep (ι (leftFactor _ x)) v) = S.rep (ι (leftFactor _ x)) (u v) := by
    intro x v
    let g₁ := ι.comp (leftFactorHom (A.net.alg standard.oriented).alg
      (A'.net.alg standard.oriented).alg)
    refine DFunLike.congr_fun (Sector.comp_eq_of_generated (f₁ := A.net.map f)
      (f₂ := A.net.map g) (S.toBimodule.restrict g₁ g₁).left_normal
      (S.toBimodule.restrict g₁ g₁).left_normal (A.net.map_star f) (A.net.map_star g)
      (A.isConformal.strongAdditivity f g hcov) u.toLinearIsometry.toContinuousLinearMap
      (fun y => ?_) (fun y => ?_) x) v
    · obtain ⟨z, hz⟩ := (τ.bijective _).2 (leftFactor _ y)
      have hgz : g₁ (A.net.map f y) = N.net.map f z :=
        (congrArg ι (τ.map_left f z y hz).symm).trans (hback _)
      refine ContinuousLinearMap.ext fun v => ?_
      show u (S.rep (g₁ (A.net.map f y)) v) = S.rep (g₁ (A.net.map f y)) (u v)
      obtain ⟨v, rfl⟩ := R.surjective v
      rw [hgz, ← hf, hu, hu]
      refine w₀.injective ?_
      rw [hR', (hw₀.1 _ _ (τ.map_left f z y hz)).1, hR',
        (hs₁ _ _ (τ.map_left k z y hz)).2, hm', hm']
      exact DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (hf₁ y))) (w v)
    · obtain ⟨z, hz⟩ := (τ.bijective _).2 (leftFactor _ y)
      have hgz : g₁ (A.net.map g y) = N.net.map g z :=
        (congrArg ι (τ.map_left g z y hz).symm).trans (hback _)
      refine ContinuousLinearMap.ext fun v => ?_
      show u (S.rep (g₁ (A.net.map g y)) v) = S.rep (g₁ (A.net.map g y)) (u v)
      obtain ⟨v, rfl⟩ := R.surjective v
      rw [hgz, ← hg, hu, hu]
      refine w₀.injective ?_
      rw [hR', (hw₀.1 _ _ (τ.map_left g z y hz)).1, hR',
        (hs₁ _ _ (τ.map_left j z y hz)).1, hm', hm']
      exact DFunLike.congr_fun (map_comp_leftAmp (ContinuousLinearMap.ext (hg₁ y))) (w v)
  have hl₂ : ∀ x v, u (S.rep (ι (rightFactor _ x)) v) = S.rep (ι (rightFactor _ x)) (u v) := by
    intro x v
    let g₂ := ι.comp (rightFactorHom (A.net.alg standard.oriented).alg
      (A'.net.alg standard.oriented).alg)
    refine DFunLike.congr_fun (Sector.comp_eq_of_generated (f₁ := A'.net.map f)
      (f₂ := A'.net.map g) (S.toBimodule.restrict g₂ g₂).left_normal
      (S.toBimodule.restrict g₂ g₂).left_normal (A'.net.map_star f) (A'.net.map_star g)
      (A'.isConformal.strongAdditivity f g hcov) u.toLinearIsometry.toContinuousLinearMap
      (fun y => ?_) (fun y => ?_) x) v
    · obtain ⟨z, hz⟩ := (τ.bijective _).2 (rightFactor _ y)
      have hgz : g₂ (A'.net.map f y) = N.net.map f z :=
        (congrArg ι (τ.map_right f z y hz).symm).trans (hback _)
      refine ContinuousLinearMap.ext fun v => ?_
      show u (S.rep (g₂ (A'.net.map f y)) v) = S.rep (g₂ (A'.net.map f y)) (u v)
      obtain ⟨v, rfl⟩ := R.surjective v
      rw [hgz, ← hf, hu, hu]
      refine w₀.injective ?_
      rw [hR', (hw₀.2.1 _ _ (τ.map_right f z y hz)).1, hR',
        (hs₂ _ _ (τ.map_right k z y hz)).2, hm', hm']
      exact DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (hf₂ y))) (w v)
    · obtain ⟨z, hz⟩ := (τ.bijective _).2 (rightFactor _ y)
      have hgz : g₂ (A'.net.map g y) = N.net.map g z :=
        (congrArg ι (τ.map_right g z y hz).symm).trans (hback _)
      refine ContinuousLinearMap.ext fun v => ?_
      show u (S.rep (g₂ (A'.net.map g y)) v) = S.rep (g₂ (A'.net.map g y)) (u v)
      obtain ⟨v, rfl⟩ := R.surjective v
      rw [hgz, ← hg, hu, hu]
      refine w₀.injective ?_
      rw [hR', (hw₀.2.1 _ _ (τ.map_right g z y hz)).1, hR',
        (hs₂ _ _ (τ.map_right j z y hz)).1, hm', hm']
      exact DFunLike.congr_fun (map_comp_rightAmp (ContinuousLinearMap.ext (hg₂ y))) (w v)
  let T := (R.toLinearEquiv.toLinearMap ∘ₗ w.symm.toLinearEquiv.toLinearMap) ∘ₗ
    m.symm.toLinearEquiv.toLinearMap
  let P : Set S.space := T '' Set.image2 tensorVector S₁.cone S₂.cone
  have hd : Dense (Submodule.span ℂ P : Set S.space) := by
    rw [show Submodule.span ℂ P = (Submodule.span ℂ (Set.image2 tensorVector S₁.cone S₂.cone)).map T
      from (Submodule.map_span _ _).symm]
    exact ((R.surjective.comp w.symm.surjective).comp m.symm.surjective).denseRange.dense_image
      ((R.continuous.comp w.symm.continuous).comp m.symm.continuous)
      (dense_span_of_dense S₁.dense_span_cone S₂.dense_span_cone)
  have huT : ∀ t, u (T t) = w₀.symm t := fun t => (hu (w.symm (m.symm t))).trans
    (w₀.injective ((hR' _).trans (((congrArg m (w.apply_symm_apply _)).trans
      (m.apply_symm_apply t)).trans (w₀.apply_symm_apply t).symm)))
  have hP : P ⊆ S.cone ∧ ∀ p ∈ P, u p ∈ S.cone := by
    constructor
    · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      refine (C.gapUnit_cone N _).1 ?_
      show L (w.symm (m.symm (tensorVector a b))) ∈ S.cone
      have e : m.symm (tensorVector a b) = tensorVector (R₁.symm a) (R₂.symm b) :=
        m.injective ((m.apply_symm_apply _).trans ((hm _ _).trans (congrArg₂ tensorVector
          (R₁.apply_symm_apply a) (R₂.apply_symm_apply b))).symm)
      have e' : w₀ (L (w.symm (m.symm (tensorVector a b)))) =
          tensorVector (C.op.middleRead A (C.leftGapUnit A) (R₁.symm a))
            (C.op.middleRead A' (C.leftGapUnit A') (R₂.symm b)) :=
        (hM _).trans ((congrArg (map _ _) ((w.apply_symm_apply _).trans e)).trans
          (map_tensorVector _ _ _ _))
      rw [(w₀.eq_symm_apply).2 e']
      refine hw₀.2.2 _ ((C.gapUnit_cone A _).2 ?_) _ ((C.gapUnit_cone A' _).2 ?_)
      · show R₁ (R₁.symm a) ∈ S₁.cone
        rw [R₁.apply_symm_apply]
        exact ha
      · show R₂ (R₂.symm b) ∈ S₂.cone
        rw [R₂.apply_symm_apply]
        exact hb
    · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      rw [huT]
      exact hw₀.2.2 a ha b hb
  have hJ : ∀ v, u (S.J v) = S.J (u v) := fun v => by
    refine Set.EqOn.closure (f := fun v => u (S.J v)) (g := fun v => S.J (u v)) (fun p hp => ?_)
      (u.continuous.comp S.J.continuous) (S.J.continuous.comp u.continuous) (hd v)
    refine Submodule.span_induction (p := fun q _ => u (S.J q) = S.J (u q)) (fun q hq => ?_) ?_
      (fun q q' _ _ h h' => ?_) (fun r q _ h => ?_) hp
    · exact (congrArg u (S.J_of_mem_cone q (hP.1 hq))).trans (S.J_of_mem_cone _ (hP.2 q hq)).symm
    · simp only [map_zero]
    · simp only [map_add, h, h']
    · simp only [map_smulₛₗ, RingHom.id_apply, h]
  have hr : ∀ z, (∀ v, u (S.rep (star z) v) = S.rep (star z) (u v)) → ∀ v,
      u ((S.right z).unop v) = (S.right z).unop (u v) := fun z h v => by
    rw [S.right_apply, hJ, h, hJ, ← S.right_apply]
  obtain ⟨hul, hur⟩ := (S.toBimodule.restrict ι ι).intertwines_of_factors
    (S.toBimodule.restrict ι ι) u hl₁ hl₂
    (fun x => hr _ fun v => by
      have e : star (ι.toStarAlgHom (leftFactor _ x)) = ι.toStarAlgHom (leftFactor _ (star x)) := by
        rw [← star_leftFactor]
        exact (StarHomClass.map_star ι.toStarAlgHom _).symm
      exact (congrArg (fun t => u (S.rep t v)) e).trans ((hl₁ _ v).trans
        (congrArg (fun t => S.rep t (u v)) e).symm))
    (fun x => hr _ fun v => by
      have e : star (ι.toStarAlgHom (rightFactor _ x)) = ι.toStarAlgHom (rightFactor _ (star x)) := by
        rw [← star_rightFactor]
        exact (StarHomClass.map_star ι.toStarAlgHom _).symm
      exact (congrArg (fun t => u (S.rep t v)) e).trans ((hl₂ _ v).trans
        (congrArg (fun t => S.rep t (u v)) e).symm))
  have hl : ∀ t v, u (S.rep t v) = S.rep t (u v) := fun t v => by
    have h := hul (τ.iso standard.oriented t) v
    exact (congrArg (fun t => u (S.rep t v)) (hback t)).symm.trans
      (h.trans (congrArg (fun t => S.rep t (u v)) (hback t)))
  have hone := standardForm_eq_self_of_mapsTo S u hl (fun t v => hr t (hl (star t)) v) hP.1 hd hP.2
  have hRR : R z = R' z := (hone (R z)).symm.trans (hu z)
  -- the identification is the one by the two tensor products of standard forms
  let i := C.op.vacuumIso (Defect.identity N)
  let i₁ := C.op.vacuumIso (Defect.identity A)
  let i₂ := C.op.vacuumIso (Defect.identity A')
  have hUi : ∀ x, U x = map (i₁.toContinuousLinearEquiv : S₁.space →L[ℂ] _)
      (i₂.toContinuousLinearEquiv : S₂.space →L[ℂ] _) (w₀ (i.symm x)) := fun x => by
    obtain ⟨v, rfl⟩ := (C.leftGapUnit N).surjective x
    refine (hU v).trans (Eq.trans ?_ (congrArg (map _ _) (hM v)).symm)
    refine DFunLike.congr_fun (HilbertTensor.ext (g := map _ _ ∘L map _ _) fun a b => ?_) _
    show _ = map _ _ (map _ _ (tensorVector a b))
    rw [map_tensorVector, map_tensorVector, map_tensorVector]
    exact congrArg₂ tensorVector (i₁.apply_symm_apply _).symm (i₂.apply_symm_apply _).symm
  refine (hUi _).trans ?_
  refine (congrArg (map _ _) (((congrArg w₀ hRR).trans (hR' z)).trans (hm' _))).trans ?_
  refine DFunLike.congr_fun (HilbertTensor.ext (f := map _ _ ∘L map _ _) fun a b => ?_) _
  show map _ _ (map _ _ (tensorVector a b)) = _
  rw [map_tensorVector, map_tensorVector, map_tensorVector]
  exact congrArg₂ tensorVector (i₁.apply_symm_apply _) (i₂.apply_symm_apply _)

end Choices

end FieldTheoryResults.ConformalNets

end

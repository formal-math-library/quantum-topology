import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Wind

/-!
# The Wirthmüller isomorphism for the finite subgroups of the circle

For the subgroup `μ_s` of the `s`-th roots of unity in the circle, the Wirthmüller map from
`π_k^G(G ⋉ Y)`, with `G` the circle, to `π_k^{μ_s}(Y ∧ S^1)` is an isomorphism. The transfer of
representatives gives its inverse.

## Main results

* `ComplementaryLemmas.TransferMaps.stab_homot_transferRep`: the collapse of a representative, followed by
  the transfer, is homotopic to the stabilisation of the representative.
* `ComplementaryLemmas.TransferMaps.isIso_wirthmuller_circleData`: the Wirthmüller isomorphism.
-/

open CategoryTheory OrthogonalGSpectrum Topology unitInterval

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalSpectrum.ShiftBuild UnderlyingPrespectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse Circle U}
  {s : ℕ+} {Y : OrthogonalGSpectrum.{0} (rootsOfUnity s)} {T W : 𝒰.indexingSet}
  (E : PlaneExtension s W) {A : Type} [TopologicalSpace A] {B : Set A}

/-- The collapse of a representative for the circle. -/
def collapseRep (f : (inducedPre 𝒰 Y).StableRep ⊤ T B (fun _ y => y) W) : RootsRep Y T W B :=
  restrictRep (isRestrictionMap_collapse 𝒰 Y) f

theorem toFun_sphereAct (f : (inducedPre 𝒰 Y).StableRep ⊤ T B (fun _ y => y) W) (z : Circle)
    (q : OnePoint ↥(W.1 ⊓ T.1ᗮ)) (y : A) :
    f.toFun (sphereAct W T z q, y) = (inducedPre 𝒰 Y).act W z (f.toFun (q, y)) := by
  induction q using OnePoint.rec with
  | infty =>
    exact (f.map_infty y).trans (((inducedPre 𝒰 Y).act_base W z).symm.trans
      (congrArg _ (f.map_infty y).symm))
  | coe q => exact f.map_act z (Subgroup.mem_top _) q _ y rfl

theorem transferMap_collapseRep (f : (inducedPre 𝒰 Y).StableRep ⊤ T B (fun _ y => y) W)
    (q : OnePoint ↥(W.1 ⊓ T.1ᗮ)) (y : A) (v : OnePoint ℂ) :
    transferMap E (collapseRep f) ((q, y), v) = windMap Y E (f.toFun (q, y), 1, v) := by
  have key (z : Circle) (x : ℝ) : transferMap E (collapseRep f)
      ((q, y), .some ((z ^ (s : ℕ) : Circle) * Complex.exp x)) =
        inductionMk (Y := Y) z (turnLevel Y E.V z (halfMap Y E
          (collapseMap 𝒰 Y W ((inducedPre 𝒰 Y).act W z⁻¹ (f.toFun (q, y))), .some x))) :=
    (polarLift_polar _ _ _ _ _ _).trans (congrArg (fun p => inductionMk (Y := Y) z
      (turnLevel Y E.V z (halfMap Y E (collapseMap 𝒰 Y W p, .some x)))) (toFun_sphereAct f z⁻¹ q y))
  generalize f.toFun (q, y) = p at key ⊢
  induction p using inductionLevel_ind with | h g y₁ => ?_
  induction h : sectorCollapse (1, turnSphere (g ^ (s : ℕ))⁻¹ v) using OnePoint.rec with
  | infty =>
    refine Eq.trans ?_ (windFun_infty Y E _ (x := ((g, y₁), 1, v)) h).symm
    induction v using polar_ind s with
    | infty => exact polarLift_infty _ _ _ _
    | zero => exact polarLift_zero _ _ _ _
    | polar z x =>
      have e : turnSphere (g ^ (s : ℕ))⁻¹ (.some ((z ^ (s : ℕ) : Circle) * Complex.exp x)) =
          .some (((g⁻¹ * z) ^ (s : ℕ) : Circle) * Complex.exp x) := by
        refine congrArg OnePoint.some ?_
        rw [mul_pow, inv_pow, Circle.coe_mul, mul_assoc]
        rfl
      have e' : z⁻¹ * g = (g⁻¹ * z)⁻¹ := by rw [mul_inv_rev, inv_inv]
      have e'' : collapseMap 𝒰 Y W ((inducedPre 𝒰 Y).act W z⁻¹ (inductionMk (Y := Y) g y₁)) =
          SmashProduct.base _ _ :=
        (congrArg (fun z' => collapseLevel (rootsSlice s) Y (nn W) (inductionMk (Y := Y) z'
          (turnLevel Y W z⁻¹ y₁))) e').trans (collapseLevel_inv_eq_base (e ▸ h) _)
      exact (key z x).trans ((congrArg (fun y => inductionMk (Y := Y) z (turnLevel Y E.V z y))
        ((congrArg (fun q => halfMap Y E (q, .some x)) e'').trans (planeMap_base Y E _))).trans
          (inductionMk_turnLevel_base E.V z z))
  | coe w =>
    let γ := rootPhase s (1, .some w)
    have hv : v = .some (((g * γ) ^ (s : ℕ) : Circle) * Complex.exp w.re) := by
      rw [← turnSphere_one v, ← mul_inv_cancel (g ^ (s : ℕ)), turnSphere_mul,
        eq_sectorMap_of_sectorCollapse h, sectorMap_one_eq s w]
      refine congrArg OnePoint.some ?_
      rw [mul_pow, Circle.coe_mul, mul_assoc]
      rfl
    have hγ : (g * γ)⁻¹ * g = rootPhase s (1, .some (starRingEnd ℂ w)) := by
      rw [mul_inv_rev, inv_mul_cancel_right]
      show (Circle.exp ((s : ℝ)⁻¹ * (1 * squeeze 1 w.im)))⁻¹ =
        Circle.exp ((s : ℝ)⁻¹ * (1 * squeeze 1 (starRingEnd ℂ w).im))
      rw [← Circle.exp_neg, squeeze, squeeze, Complex.conj_im, abs_neg, neg_div, mul_neg, mul_neg]
    have e₁ : collapseMap 𝒰 Y W ((inducedPre 𝒰 Y).act W (g * γ)⁻¹ (inductionMk (Y := Y) g y₁)) =
        SmashProduct.mk _ _ (turnLevel Y W (g * γ)⁻¹ y₁) (.some fun _ => (starRingEnd ℂ w).im) :=
      (congrArg (fun z' => collapseLevel (rootsSlice s) Y (nn W) (inductionMk (Y := Y) z'
        (turnLevel Y W (g * γ)⁻¹ y₁))) hγ).trans (collapseLevel_rootPhase _ _)
    have e₂ : slant (.some w.re, .some fun _ => (starRingEnd ℂ w).im) = .some w :=
      (slant_some _ _).trans (congrArg OnePoint.some (Complex.ext rfl (neg_neg w.im)))
    have e₃ : turnLevel Y E.V (g * γ) (planeMap Y E (turnLevel Y W (g * γ)⁻¹ y₁, .some w)) =
        planeMap Y E (y₁, turnSphere ((g * γ) ^ (s : ℕ)) (.some w)) := by
      rw [← planeMap_turn, ← turnLevel_mul, mul_inv_cancel, turnLevel_one]
    have e₄ : windMap Y E (inductionMk (Y := Y) g y₁, 1, v) = inductionMk (Y := Y) (g * γ)
        (planeMap Y E (y₁, turnSphere ((g * γ) ^ (s : ℕ)) (.some w))) :=
      congrArg (fun u => inductionMk (Y := Y) (g * rootPhase s (1, u)) (planeMap Y E (y₁,
        turnSphere ((g * rootPhase s (1, u)) ^ (s : ℕ)) u))) h
    refine Eq.trans ?_ e₄.symm
    rw [hv, key, e₁]
    exact congrArg (inductionMk (Y := Y) (g * γ)) ((congrArg (fun v => turnLevel Y E.V (g * γ)
      (planeMap Y E (turnLevel Y W (g * γ)⁻¹ y₁, v))) e₂).trans e₃)

/-- The transfer of the collapse of a representative is homotopic to its stabilisation. -/
theorem stab_homot_transferRep (f : (inducedPre 𝒰 Y).StableRep ⊤ T B (fun _ y => y) W) :
    (f.stab E.le).Homot (transferRep E (collapseRep f)) := by
  let L : C((OnePoint ↥(W.1 ⊓ T.1ᗮ) × (I × A)) × OnePoint ℂ, InductionLevel Y (nn E.V)) :=
    (windMap Y E).comp ⟨fun x => (f.toFun (x.1.1, x.1.2.2), x.1.2.1, x.2), by fun_prop⟩
  have hL : IsJoinable (X := inducedPre 𝒰 Y) (Prod.snd ⁻¹' B) (coordMap E L) :=
    isJoinable_circle E
      (fun y v => (congrArg (fun x => windMap Y E (x, y.1, v)) (f.map_infty y.2)).trans
        (windMap_base Y E _))
      (fun p => windMap_infty Y E _ _)
      (fun q y hy v => (congrArg (fun x => windMap Y E (x, y.1, v)) (f.map_base q y.2 hy)).trans
        (windMap_base Y E _))
      fun z q y v => (congrArg (fun x => windMap Y E (x, y.1, turnSphere (z ^ (s : ℕ)) v))
        (toFun_sphereAct f z q y.2)).trans (windMap_act Y E z _ _ _)
  exact homot_of_isJoinable f.le E.le hL
    (fun p y => (windMap_zero Y E _ _).trans (congrArg (fun r : ↥(E.V.1 ⊓ W.1ᗮ) =>
      (inducedPre 𝒰 Y).structureMap W E.V E.le (f.toFun (_, y), .some r))
        (E.coord.apply_symm_apply _)))
    fun p y => (transferMap_collapseRep E f _ y _).symm

/-- The map of stable classes given by the collapse is bijective. -/
theorem bijective_restrictClass_collapse (h : 𝒰.IsComplete) : Function.Bijective
    (restrictClass (T := T) (B := B) (a := fun _ y => y) (isRestrictionMap_collapse 𝒰 Y)) :=
  bijective_restrictClass _ fun W _ =>
    let ⟨E⟩ := nonempty_planeExtension s h W
    ⟨E.V, E.le, transferRep E, fun _ _ => transferRep_homot E,
      fun g => homot_symm (stab_homot_restrictRep E g),
      fun f => homot_symm (stab_homot_transferRep E f)⟩

/-- **The Wirthmüller isomorphism** for the finite subgroups of the circle. -/
theorem isIso_wirthmuller_circleData (s : ℕ+) (h : 𝒰.IsComplete) (k : ℤ)
    (Y : OrthogonalGSpectrum.{0} (rootsOfUnity s)) :
    IsIso (((circleData s h).wirthmuller k).app Y) := by
  have e : ⇑(ConcreteCategory.hom (((circleData s h).wirthmuller k).app Y)) = restrictClass
      (T := fixedIndex 𝒰 k) (B := {y : Fin k.toNat → OnePoint ℝ | ∃ i, y i = .infty})
        (a := fun _ y => y) (isRestrictionMap_collapse 𝒰 Y) :=
    funext fun x => Quot.inductionOn x fun _ => rfl
  exact (ConcreteCategory.isIso_iff_bijective _).2 (e ▸ bijective_restrictClass_collapse h)

end ComplementaryLemmas.TransferMaps

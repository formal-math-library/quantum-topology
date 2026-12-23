import Canon.AlgebraicTopology.Spectrum.SModule.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.SModule.Basic

section Path

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The map `((ω, a), t) ↦ i_{V,W}(ω(t), a)`. -/
def pathStructureMapUncurried (X : Prespectrum.{u, v} A) (V W : A) (h : V.1 ≤ W.1) :
    C(({ω : C(unitInterval, X.space V) // ω 0 = X.base V} × OnePoint ↥(W.1 ⊓ V.1ᗮ)) ×
      unitInterval, X.space W) :=
  (X.structureMap V W h).comp
    ⟨fun q => (q.1.1.1 q.2, q.1.2),
      (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd)).prodMk (continuous_snd.comp continuous_fst)⟩

/-- `i_{V,W}(ω, a)(t) = i_{V,W}(ω(t), a)` on based paths. -/
def pathStructureMap (X : Prespectrum.{u, v} A) (V W : A) (h : V.1 ≤ W.1) :
    C({ω : C(unitInterval, X.space V) // ω 0 = X.base V} × OnePoint ↥(W.1 ⊓ V.1ᗮ),
      {ω : C(unitInterval, X.space W) // ω 0 = X.base W}) :=
  ⟨fun p => ⟨(pathStructureMapUncurried X V W h).curry p,
      (congrArg (fun z => X.structureMap V W h (z, p.2)) p.1.2).trans
        (X.structureMap_base V W h p.2)⟩,
    (pathStructureMapUncurried X V W h).curry.continuous.subtype_mk _⟩

/-- The *path prespectrum* `PX`: `(PX)_V = {ω : I → X_V | ω(0) = *}` (compact-open topology,
basepoint the constant path), `i_{V,W}(ω, a)(t) = i_{V,W}(ω(t), a)`
(EKMM Remark II.1.5, p. 33). -/
def pathPre (X : Prespectrum.{u, v} A) : Prespectrum.{u, v} A where
  space V := {ω : C(unitInterval, X.space V) // ω 0 = X.base V}
  base V := ⟨.const _ (X.base V), rfl⟩
  structureMap := pathStructureMap X
  structureMap_base V W h a :=
    Subtype.ext (ContinuousMap.ext fun _ => X.structureMap_base V W h a)
  structureMap_infty V W h ω :=
    Subtype.ext (ContinuousMap.ext fun t => X.structureMap_infty V W h (ω.1 t))
  structureMap_self V ω :=
    Subtype.ext (ContinuousMap.ext fun t => X.structureMap_self V (ω.1 t))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ ω a b :=
    Subtype.ext (ContinuousMap.ext fun t => X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ (ω.1 t) a b)

/-- The evaluation `ev_t : PX → X`, `ω ↦ ω(t)`, a map of prespectra. -/
def pathEval (X : Prespectrum.{u, v} A) (t : unitInterval) : pathPre X ⟶ X :=
  ⟨fun _ => ⟨fun ω => ω.1 t, (continuous_eval_const t).comp continuous_subtype_val⟩,
    fun _ => rfl, fun _ _ _ _ => rfl⟩

end Path

/-- The zero inner-product space `ℝ⁰`. -/
abbrev R0 : Type := EuclideanSpace ℝ (Fin 0)

/-- `univ` in `ℝ⁰`: its one member is `0`. -/
abbrev univR0 : IndexingSet R0 := IndexingSet.univ

instance : Subsingleton R0 := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

instance : Subsingleton univR0 :=
  ⟨fun V W => Subtype.ext (by
    rw [(Submodule.eq_bot_of_subsingleton : V.1 = ⊥),
      (Submodule.eq_bot_of_subsingleton : W.1 = ⊥)])⟩

instance discrete_sphere_R0 (V W : univR0) : DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over `univ` in `ℝ⁰` every prespectrum is a spectrum: `î_{0,0}` is inverted by evaluation at
`0 ∈ S⁰`. -/
theorem isSpectrum_R0 (X : Prespectrum.{0, 0} univR0) : Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

open Classical in
/-- The spectrum on `univ` in `ℝ⁰` with level a based space `(Y, y)`: `i(x, a) = x` for
`a ∈ ℝ⁰`, `i(x, ∞) = y`. -/
def levelPre (Y : Type) [TopologicalSpace Y] (y : Y) : Prespectrum.{0, 0} univR0 where
  space _ := Y
  base _ := y
  structureMap _ _ _ :=
    ⟨fun p => if p.2 = ∞ then y else p.1,
      continuous_prod_of_discrete_right.2 fun a => by
        by_cases ha : a = ∞
        · simp only [ha, if_true]; exact continuous_const
        · simp only [ha, if_false]; exact continuous_id⟩
  structureMap_base _ _ _ a := by
    change (if a = ∞ then y else y) = y
    split <;> rfl
  structureMap_infty _ _ _ _ := if_pos rfl
  structureMap_self _ _ := if_neg (OnePoint.coe_ne_infty _)
  structureMap_trans _ _ _ _ _ x _ _ := by
    change (if ((_ : OnePoint _) = ∞) then y else
      (if ((_ : OnePoint _) = ∞) then y else x)) = if ((_ : OnePoint _) = ∞) then y else x
    rw [if_neg (OnePoint.coe_ne_infty _), if_neg (OnePoint.coe_ne_infty _),
      if_neg (OnePoint.coe_ne_infty _)]

/-- A spectrum on `univ` in `ℝ⁰` as an algebra over the identity monad (EKMM's
`𝕃 = ℒ(1) ⋉ (-)` for `U = ℝ⁰`). -/
def idAlg (X : CoordinateFree.Spectrum.{0, 0} univR0) :
    (Monad.id (CoordinateFree.Spectrum.{0, 0} univR0)).Algebra where
  A := X
  a := 𝟙 X

/-- The path `𝕃`-spectrum `PN` of an `𝕃`-spectrum `N` on `univ` in `ℝ⁰`, `𝕃` the identity
monad: levels the based paths in `N_0`, structure maps pointwise, `ev_t : ω ↦ ω(t)`. -/
def pathLSpectrumR0 (N : CoordinateFree.Spectrum.{0, 0} univR0) : PathLSpectrum (idAlg N) where
  carrier := idAlg ⟨pathPre N.obj, isSpectrum_R0 _⟩
  pathEquiv _ := Homeomorph.refl _
  pathEquiv_base _ _ := rfl
  pathEquiv_structureMap _ _ _ _ _ := rfl
  eval t := ⟨ObjectProperty.homMk (pathEval N.obj t), rfl⟩
  eval_apply _ _ _ := rfl

/-- The circle spectrum on `univ` in `ℝ⁰`: level `S¹ ⊆ ℂ`, based at `1`. -/
def circleSpectrum : CoordinateFree.Spectrum.{0, 0} univR0 :=
  ⟨levelPre Circle 1, isSpectrum_R0 _⟩

/-- The one member `0` of `univ` in `ℝ⁰`. -/
def zeroLevel : univR0 := ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ R0) from inferInstance⟩

/-- The path `𝕃`-spectrum `PS¹` of the circle spectrum on `univ` in `ℝ⁰` (EKMM Remark II.1.5,
p. 33, at `U = ℝ⁰`, `𝕃` the identity monad): level the space of paths in `S¹` starting at `1`,
with `ev_t : ω ↦ ω(t)`. -/
def circlePathLSpectrum : PathLSpectrum (idAlg circleSpectrum) :=
  pathLSpectrumR0 circleSpectrum

/-- The half-turn `t ↦ e^{iπt}` in `S¹`, from `1` to `-1`. -/
def halfTurn : {ω : C(unitInterval, Circle) // ω 0 = 1} :=
  ⟨⟨fun t => Circle.exp (Real.pi * t), Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtype_val)⟩, by
    change Circle.exp (Real.pi * 0) = 1
    rw [mul_zero, Circle.exp_zero]⟩

/-- `circlePathLSpectrum` is not trivial: its endpoint map `ev_1` sends the half-turn to
`-1 ≠ 1`, the basepoint of `S¹`. -/
theorem circlePathLSpectrum_endpoint_ne_base :
    (circlePathLSpectrum.endpoint.f.hom.map zeroLevel
      ((circlePathLSpectrum.pathEquiv zeroLevel).symm halfTurn)) ≠
      circleSpectrum.obj.base zeroLevel := by
  change Circle.exp (Real.pi * 1) ≠ 1
  rw [mul_one, Ne, Circle.exp_eq_one]
  rintro ⟨n, hn⟩
  have h2 : (1 : ℝ) = 2 * n := by
    have := Real.pi_pos.ne'
    field_simp at hn
    linarith
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

end HT.Witnesses.AlgebraicTopology.Spectrum.SModule.Basic

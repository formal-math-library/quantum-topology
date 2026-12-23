/-
Classes on the frames of the three torus from their values on the axes.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Value
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FramePath
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels

/-!
# Classes of the three torus on constant frames

In a manifold parametrised by three circles three independent coordinate vectors give a field of
frames.  A class with the value one on turns that is zero on the field along the three axes
vanishes on the frames with constant coordinates, and one with the values `0`, `0`, `1` is this
class changed by the third circle.  So the two spin values differ by minus the value of the empty
link divided by `r - 1`.

## Main definitions

* `Canon.ThreeTorus.coordinateField`: the vectors with given coordinates.

## Main results

* `Canon.ThreeTorus.exists_frameField`
* `Canon.ThreeTorus.vanishesOnConstantFrames_of_axes`
* `Canon.ThreeTorus.sub_one_mul_spinValue_sub_of_axes`
-/

noncomputable section

open Set Function Real Polynomial Module Canon.Skein.Torus
open scoped Manifold ContDiff

namespace Canon.ThreeTorus

open SectorTrace (Coords productModel cover)
open _root_.Canon.SpinModular
open _root_.SpinModular (HasTurnValue)
open Canon.SpinBall (PosMatrix matrixParity rowPair)
open PositiveFrames (combine combine_ratio componentsMatrix_det_ne ratioMap)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3}
  (e : (Torus × Circle) ≃ₘ⟮productModel, 𝓡 3⟯ M.carrier)

/-- The covering of the three torus by angles is onto. -/
theorem surjective_cover : Surjective cover := by
  rintro ⟨⟨x, y⟩, z⟩
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x
  obtain ⟨b, rfl⟩ := Circle.exp_surjective y
  obtain ⟨c, rfl⟩ := Circle.exp_surjective z
  exact ⟨((a, b), c), by simp [cover, angleMap]⟩

/-- The covering of the three torus by angles is open. -/
theorem isOpenMap_cover : IsOpenMap cover := by
  have h : cover = Prod.map (Prod.map Circle.exp Circle.exp) Circle.exp := funext fun p => by
    simp [cover, angleMap, Prod.map]
  rw [h]
  exact (isLocalHomeomorph_circleExp.isOpenMap.prodMap
    isLocalHomeomorph_circleExp.isOpenMap).prodMap isLocalHomeomorph_circleExp.isOpenMap

/-- The vector with given coordinates at a point. -/
def coordinateField (a : Coords) (x : M.carrier) : TangentBundle (𝓡 3) M.carrier :=
  SectorTrace.framedPoint (𝓡 3) e (surjInv surjective_cover (e.symm x)) a

/-- Any angles of the point give the vector. -/
theorem coordinateField_apply (a : Coords) (q : Coords) :
    coordinateField e a (e (cover q)) = SectorTrace.framedPoint (𝓡 3) e q a := by
  rw [coordinateField, e.symm_apply_apply]
  set p := surjInv surjective_cover (cover q)
  have hp : cover q = cover p := (surjInv_eq surjective_cover _).symm
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, k, hk⟩ := SectorTrace.cover_eq_cover_iff.1 hp
  have hq : q = p + (q - p) := (add_sub_cancel p q).symm
  conv_rhs => rw [hq]
  refine (SectorTrace.framedPoint_add e.contMDiff (w := q - p) (fun v => ?_) p a).symm
  exact SectorTrace.cover_eq_cover_iff.2 ⟨⟨i, by simp; linarith⟩, ⟨j, by simp; linarith⟩,
    k, by simp; linarith⟩

/-- The vector with given coordinates stands at its point. -/
@[simp] theorem proj_coordinateField (a : Coords) (x : M.carrier) :
    (coordinateField e a x).proj = x := by
  show e (cover (surjInv surjective_cover (e.symm x))) = x
  rw [surjInv_eq surjective_cover, e.apply_symm_apply]

/-- The vectors with given coordinates depend continuously on the point. -/
theorem continuous_coordinateField (a : Coords) : Continuous (coordinateField e a) := by
  have hq : Topology.IsQuotientMap fun q => e (cover q) :=
    e.toHomeomorph.isQuotientMap.comp
      (isOpenMap_cover.isQuotientMap SectorTrace.contMDiff_cover.continuous surjective_cover)
  refine hq.continuous_iff.2 ?_
  rw [show coordinateField e a ∘ (fun q => e (cover q)) =
    fun q => SectorTrace.framedPoint (𝓡 3) e q a from funext (coordinateField_apply e a)]
  exact ((e.contMDiff.comp SectorTrace.contMDiff_cover).continuous_tangentMap (by simp)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Coords)).symm.continuous.comp
      (continuous_id.prodMk continuous_const))

/-- The vector depends linearly on its coordinates. -/
theorem vectorComponents_coordinateField_sum (w : Fin 3 → Coords) (c : Fin 3 → ℝ)
    (x : M.carrier) :
    vectorComponents (coordinateField e (∑ j, c j • w j) x) =
      ∑ j, c j • vectorComponents (coordinateField e (w j) x) := by
  show mfderiv 𝓘(ℝ, Coords) (𝓡 3) (e ∘ cover) _ (∑ j, c j • w j) = _
  exact (map_sum (mfderiv 𝓘(ℝ, Coords) (𝓡 3) (e ∘ cover)
      (surjInv surjective_cover (e.symm x))) (fun j => c j • w j) Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => map_smul _ _ _)

/-- Three vectors with independent coordinates are independent. -/
theorem linearIndependent_coordinateField {w : Fin 3 → Coords} (hw : LinearIndependent ℝ w)
    (x : M.carrier) :
    LinearIndependent ℝ fun j => vectorComponents (coordinateField e (w j) x) := by
  set p := surjInv surjective_cover (e.symm x)
  have hd : Injective (mfderiv 𝓘(ℝ, Coords) (𝓡 3) (e ∘ cover) p) := by
    rw [mfderiv_comp _ (e.contMDiff.mdifferentiableAt (by simp))
      (SectorTrace.contMDiff_cover.mdifferentiableAt (by simp))]
    exact (e.mfderivToContinuousLinearEquiv (by simp) (cover p)).injective.comp
      (SectorTrace.injective_differential_cover p)
  exact hw.map' (mfderiv 𝓘(ℝ, Coords) (𝓡 3) (e ∘ cover) p).toLinearMap
    (LinearMap.ker_eq_bot.2 hd)

/-- **Coordinates give a field of frames.** -/
theorem exists_frameField [ConnectedSpace M.carrier] :
    ∃ (w : Fin 3 → Coords) (F : C(M.carrier, PositiveFrames M.orientation 3)),
      LinearIndependent ℝ w ∧ ∀ x i, (F x).1 i = coordinateField e (w i) x := by
  obtain ⟨x₀⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨c, hc⟩ := exists_isPositiveFrame_iff_det M.orientation x₀
  let w₁ : Fin 3 → Coords := ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)]
  have h₁ : LinearIndependent ℝ w₁ := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    simp [Fin.sum_univ_three, w₁, Prod.ext_iff] at hg
    fin_cases i <;> simp [hg]
  have key : ∃ w : Fin 3 → Coords, LinearIndependent ℝ w ∧
      0 < c * (Matrix.det fun i j => vectorComponents (coordinateField e (w i) x₀) j) := by
    obtain ⟨v, hv⟩ := exists_isPositiveFrame (M.orientation.orient x₀)
    have hc0 : c ≠ 0 := fun h0 => by
      have h := (hc (fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i))).1 (by
        simpa using hv)
      simp [h0] at h
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => vectorComponents (coordinateField e (w₁ i) x₀) j
    have hA : A.det ≠ 0 := by
      refine IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det A).1
        (Matrix.linearIndependent_rows_iff_isUnit.1 ?_))
      exact (linearIndependent_coordinateField e h₁ x₀).map'
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
    rcases (mul_ne_zero hc0 hA).lt_or_gt with h | h
    · refine ⟨w₁ ∘ Equiv.swap 0 1, h₁.comp _ (Equiv.injective _), ?_⟩
      show 0 < c * (A.submatrix (Equiv.swap (0 : Fin 3) 1) id).det
      rw [Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
      push_cast
      linarith
    · exact ⟨w₁, h₁, h⟩
  obtain ⟨w, hw, hpos⟩ := key
  have h₀ : IsPositiveTangentFrame M.orientation fun i => (⟨x₀,
      vectorComponents (coordinateField e (w i) x₀)⟩ : TangentBundle (𝓡 3) M.carrier) :=
    ⟨x₀, finrank_euclideanSpace_fin, fun _ => rfl,
      (hc fun i => vectorComponents (coordinateField e (w i) x₀)).2 hpos⟩
  have heq : ∀ x i, (⟨x, vectorComponents (coordinateField e (w i) x)⟩ :
      TangentBundle (𝓡 3) M.carrier) = coordinateField e (w i) x := fun x i =>
    Bundle.TotalSpace.ext (proj_coordinateField e _ _).symm (heq_of_eq rfl)
  have hall := IsPositiveTangentFrame.of_path (o := M.orientation) (b := id)
    (w := fun x i => vectorComponents (coordinateField e (w i) x)) finrank_euclideanSpace_fin
    (fun i => (continuous_coordinateField e (w i)).congr fun x => (heq x i).symm)
    (linearIndependent_coordinateField e hw) h₀
  have hmem : ∀ x, IsPositiveTangentFrame M.orientation fun i => coordinateField e (w i) x :=
    fun x => (_root_.funext (heq x)) ▸ hall x
  exact ⟨w, ⟨fun x => ⟨fun i => coordinateField e (w i) x, hmem x⟩,
    (continuous_pi fun i => continuous_coordinateField e (w i)).subtype_mk _⟩, hw, fun _ _ => rfl⟩

variable {W : Set M.carrier} {w : Fin 3 → Coords} {F : C(M.carrier, PositiveFrames M.orientation 3)}

/-- The foot of the field. -/
theorem foot_frameField (hF : ∀ x i, (F x).1 i = coordinateField e (w i) x) (x : M.carrier) :
    PositiveFrames.foot M.orientation 3 (F x) = x :=
  (congrArg Bundle.TotalSpace.proj (hF x 0)).trans (proj_coordinateField e _ x)

/-- A field of frames along the axes, over a set that is everything. -/
def axisFrames (F : C(M.carrier, PositiveFrames M.orientation 3)) (hW : ∀ x, x ∈ W) (i : Fin 3) :
    C(Circle, ↥(framesOver M.orientation W)) :=
  ⟨fun z => ⟨F (e.toHomeomorph (axis i z)), hW _⟩,
    (F.continuous.comp (e.toHomeomorph.continuous.comp (axis i).continuous)).subtype_mk _⟩

/-- Two classes with the value one on turns that agree along the axes are equal. -/
theorem ext_of_axes (hW : ∀ x, x ∈ W) (hF : ∀ x i, (F x).1 i = coordinateField e (w i) x)
    {u v : singularHomology 1 ↥(framesOver M.orientation W) →+ ZMod 2}
    (hu : HasTurnValue (1 : ZMod 2) u) (hv : HasTurnValue (1 : ZMod 2) v)
    (h : ∀ i, u (closedCurveClass (axisFrames e F hW i)) =
      v (closedCurveClass (axisFrames e F hW i))) : u = v := by
  have hf := foot_frameField e hF
  refine hu.ext_of_field (by decide) hv (F.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (fun x => hf x.1) fun d => ?_
  let ι : C(M.carrier, ↥(framesOver M.orientation W)) :=
    ⟨fun x => ⟨F x, hW _⟩, F.continuous.subtype_mk _⟩
  have key := addMonoidHom_ext_axes (X := M.carrier) e.toHomeomorph
    (h := u.comp (singularHomologyMap 1 ι)) (h' := v.comp (singularHomologyMap 1 ι)) fun i => by
      simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
      exact h i
  have := DFunLike.congr_fun key (closedCurveClass
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, M.carrier)).comp d))
  simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at this
  exact this

/-- **A class that is zero on the field along the axes vanishes on constant frames.** -/
theorem vanishesOnConstantFrames_of_axes {X : Set M.carrier} (hX : ∀ x, x ∈ Xᶜ)
    (hw : LinearIndependent ℝ w) (hF : ∀ x i, (F x).1 i = coordinateField e (w i) x)
    {s : OffClass M.orientation X} (hs : HasTurnValue (1 : ZMod 2) s)
    (h : ∀ i, s (closedCurveClass (axisFrames e F hX i)) = 0) :
    VanishesOnConstantFrames e s := by
  intro γ ξ₀ ξ₁ hγ
  have hf := foot_frameField e hF
  let E : C(↥(Xᶜ), PositiveFrames M.orientation 3) := F.comp ⟨Subtype.val, continuous_subtype_val⟩
  let d : C(Circle, ↥(Xᶜ)) :=
    ⟨fun z => ⟨PositiveFrames.foot M.orientation 3 (γ z).1, (γ z).2⟩,
      ((PositiveFrames.foot M.orientation 3).continuous.comp
        (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  let g := (⟨Subtype.val, continuous_subtype_val⟩ :
    C(↥(framesOver M.orientation Xᶜ), PositiveFrames M.orientation 3)).comp γ
  have hg : ∀ z, PositiveFrames.foot M.orientation 3 (E (d z)) =
      PositiveFrames.foot M.orientation 3 (g z) := fun z => hf _
  let A := ratioMap (E.comp d) g hg
  have hA : ∀ z, (γ z).1 = combine (A z) (E (d z)) := fun z => (combine_ratio _ _ (hg z)).symm
  rw [hs.apply_closedCurveClass (by decide) E (fun x => hf x.1) γ d A hA]
  -- the field along the foot
  let ι : C(M.carrier, ↥(framesOver M.orientation Xᶜ)) :=
    ⟨fun x => ⟨F x, hX _⟩, F.continuous.subtype_mk _⟩
  have h0 : s.comp (singularHomologyMap 1 ι) = 0 :=
    addMonoidHom_ext_axes (X := M.carrier) e.toHomeomorph fun i => by
      simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
        AddMonoidHom.zero_apply]
      exact h i
  have h1 := DFunLike.congr_fun h0 (closedCurveClass
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Xᶜ), M.carrier)).comp d))
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, AddMonoidHom.zero_apply] at h1
  -- the first two rows of the matrices are constant
  have hspan : ∀ ξ : Coords, ∃ c : Fin 3 → ℝ, ∑ j, c j • w j = ξ := fun ξ => by
    have := (hw.span_eq_top_of_card_eq_finrank (by simp)).ge (Submodule.mem_top (x := ξ))
    exact Submodule.mem_span_range_iff_exists_fun ℝ |>.1 this
  have hrow : ∀ (k : Fin 3) (ξ : Coords),
      (∀ z, ∃ q, (γ z).1.1 k = SectorTrace.framedPoint (𝓡 3) e q ξ) →
      ∀ z, (A z).1 k = (A 1).1 k := by
    intro k ξ hk
    obtain ⟨c, hc⟩ := hspan ξ
    suffices ∀ z, (A z).1 k = c from fun z => (this z).trans (this 1).symm
    intro z
    obtain ⟨q, hq⟩ := hk z
    have hx : e (cover q) = PositiveFrames.foot M.orientation 3 (γ z).1 :=
      (congrArg Bundle.TotalSpace.proj hq).symm.trans (PositiveFrames.proj_eq _ k)
    have hrowγ : componentsMatrix (γ z).1.1 k =
        Matrix.vecMul c (componentsMatrix (E (d z)).1) := by
      funext j
      show vectorComponents ((γ z).1.1 k) j =
        ∑ i, c i * vectorComponents ((F (PositiveFrames.foot M.orientation 3 (γ z).1)).1 i) j
      rw [hq, ← coordinateField_apply e ξ q, ← hc, vectorComponents_coordinateField_sum, hx]
      simp [hF]
    show (componentsMatrix (γ z).1.1 * (componentsMatrix (E (d z)).1)⁻¹) k = c
    rw [Matrix.mul_apply_eq_vecMul, hrowγ, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (componentsMatrix_det_ne _).isUnit, Matrix.vecMul_one]
  have hpair : rowPair.comp A = ContinuousMap.const Circle (rowPair (A 1)) := by
    refine ContinuousMap.ext fun z => ?_
    have e0 := hrow 0 ξ₀ (fun z => (hγ z).imp fun q hq => hq.1) z
    have e1 := hrow 1 ξ₁ (fun z => (hγ z).imp fun q hq => hq.2) z
    show rowPair (A z) = rowPair (A 1)
    refine Subtype.ext ?_
    simp only [SpinBall.rowPair, spacePairMap, ContinuousMap.coe_mk, SpinBall.rowVector, e0, e1]
  rw [matrixParity, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hpair,
    closedCurveClass_const, map_zero, map_zero, zero_add]
  exact h1

/-- **The two spin values of the three torus from the values on the axes.** -/
theorem sub_one_mul_spinValue_sub_of_axes {r : ℕ} {a : ℂˣ} (ha : IsSpinRoot r a)
    [ConnectedSpace M.carrier]
    (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v, M.IsPairValue (2 * r) a K v →
      v = Φ (SkeinModule.mk M.orientation ℂ a K))
    (L : FramedLink (𝓡 3) M.carrier) (hL : L.numComponents = 0)
    (P : Fin L.numComponents → ℂ[X]) (d : Fin L.numComponents → ZMod 2)
    (hX : ∀ x, x ∈ (L.imageᶜ : Set M.carrier))
    (hw : LinearIndependent ℝ w) (hF : ∀ x i, (F x).1 i = coordinateField e (w i) x)
    {s s' : OffClass M.orientation L.image} (hs : HasTurnValue (1 : ZMod 2) s)
    (hs' : HasTurnValue (1 : ZMod 2) s')
    (h : ∀ i, s (closedCurveClass (axisFrames e F hX i)) = 0)
    (h' : ∀ i, s' (closedCurveClass (axisFrames e F hX i)) = if i = 2 then 1 else 0)
    {z z' : ℂ} (hz : IsSpinPairValue r a M.orientation L P d s z)
    (hz' : IsSpinPairValue r a M.orientation L P d s' z') :
    ((r - 1 : ℕ) : ℂ) * (z - z') =
      -Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  have hf := foot_frameField e hF
  let ι : C(M.carrier, ↥(framesOver M.orientation L.imageᶜ)) :=
    ⟨fun x => ⟨F x, hX _⟩, F.continuous.subtype_mk _⟩
  let ft : C(↥(framesOver M.orientation L.imageᶜ), M.carrier) :=
    (PositiveFrames.foot M.orientation 3).comp ⟨Subtype.val, continuous_subtype_val⟩
  let α : singularHomology 1 M.carrier →+ ZMod 2 := (s' - s).comp (singularHomologyMap 1 ι)
  have hval : ∀ γ : C(Circle, ↥(framesOver M.orientation L.imageᶜ)),
      (s + α.comp (singularHomologyMap 1 ft)) (closedCurveClass γ) =
        s (closedCurveClass γ) + α (closedCurveClass (ft.comp γ)) := fun γ => by
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  have hα : ∀ i, α (closedCurveClass ((e.toHomeomorph : C(Circles, M.carrier)).comp (axis i))) =
      if i = 2 then 1 else 0 := fun i => by
    simp only [α, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      AddMonoidHom.sub_apply]
    show s' (closedCurveClass (axisFrames e F hX i)) -
      s (closedCurveClass (axisFrames e F hX i)) = _
    rw [h', h, sub_zero]
  have e' : s' = s + α.comp (singularHomologyMap 1 ft) :=
    ext_of_axes e hX hF hs' (hasTurnValue_of_add_foot hs hval) fun i => by
      rw [hval, h', h, zero_add, ← hα i]
      exact congrArg α (congrArg closedCurveClass (ContinuousMap.ext fun z => hf _)).symm
  refine sub_one_mul_spinValue_sub e ha Φ hΦ L hL P d hs
    (vanishesOnConstantFrames_of_axes e hX hw hF hs h) α hα (fun γ => ?_) hz hz'
  rw [e', hval]
  rfl

end Canon.ThreeTorus

end

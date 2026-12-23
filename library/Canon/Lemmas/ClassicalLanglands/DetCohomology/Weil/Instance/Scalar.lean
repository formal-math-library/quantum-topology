import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.BaseChart
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Twist
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Value
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafVolumePullback

/-!
# The scalars of the Weil formula of a curve

For a smooth projective connected curve the scalar of a twist on two charts, read in six
resolutions over an affine open of the base, is a family of scalars with the laws that define a
natural isomorphism `D(E ⊗ L) ⊗ D(O)^r ≅ D(E) ⊗ D(L)^r ⊗ W(det E, L)`.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_isTwistScalar_of_isDomain`: over any field.
* `AlgebraicGeometry.DetCohomology.exists_isTwistScalar`: over an algebraically closed field.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard
open scoped TensorProduct

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}

theorem isIso_tensorMap {Y : Scheme.{u}} {M M' N N' : Y.Modules} (e : M ⟶ M') (e' : N ⟶ N')
    [IsIso e] [IsIso e'] : IsIso (tensorMap e e') := by
  convert (Scheme.Modules.tensorMapIso (asIso e) (asIso e')).isIso_hom using 1
  refine Eq.trans ?_ (tensorMap_comp e (𝟙 M') (𝟙 N) e')
  rw [Category.comp_id, Category.id_comp]

theorem isIso_detMap {Y : Scheme.{u}} {M M' : Y.Modules} (e : M ≅ M') (r : ℕ) :
    IsIso (detMap e.hom r) :=
  (detIso e r).isIso_hom

/-- Pulling back functions to a box as sections of the structure sheaf. -/
theorem unitPullback_app_pullbackSectionHom {φ : S' ⟶ S} {U : X.Opens} {V : S.left.Opens}
    {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V) (b : Γ(Total f S, box f S U V)) :
    (unitPullback (totalMap f φ)).app (box f S' U V')
        (pullbackSectionHom φ (structureModule (Total f S)) h b) = boxFun φ h U b := by
  show (unitPullback (totalMap f φ)).app _
    (resSec _ (box_le_preimage_totalMap φ U h) (pullbackSec (totalMap f φ) _ _ b)) = _
  rw [app_resSec, unitPullback_pullbackSec]
  rfl

/-- The identity carries a frame to itself. -/
theorem Frame.map_id {E : (Total f S).Modules} {V : S.left.Opens} (a : Frame E V) :
    a.map (𝟙 E) = a :=
  rfl

/-- Restriction of sections carries a frame to its restriction. -/
theorem BoxMap.ofHom_id_frame {M : (Total f S).Modules} [M.IsQuasicoherent]
    {V W : S.left.affineOpens} (h : W.1 ≤ V.1) (a : Frame M V.1) :
    (BoxMap.ofHom (𝟙 M) V.2 W.2 h).frame a = a.restrict h :=
  (BoxMap.ofHom_frame (𝟙 M) h a).trans (Frame.map_id _)

/-- Pullback of sections carries a frame to its pullback. -/
theorem BoxMap.ofPullback_id_frame {M : (Total f S).Modules} [M.IsQuasicoherent] {φ : S' ⟶ S}
    {V : S.left.affineOpens} {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
    (a : Frame M V.1) :
    (BoxMap.ofPullback (𝟙 ((Scheme.Modules.pullback (totalMap f φ)).obj M)) V.2 V'.2 h).frame a =
      a.pullback φ h :=
  (BoxMap.ofPullback_frame _ a).trans (Frame.map_id _)

/-- A tensor product of maps on a restricted product of sections. -/
theorem tensorMap_app_resSec_tmul {M M' N N' : (Total f S).Modules} (g : M ⟶ M') (g' : N ⟶ N')
    {A B : (Total f S).Opens} (h : B ≤ A) (m : Γ(M, A)) (n : Γ(N, A)) :
    (tensorMap g g').app B (resSec (tensorObj M N) h (tmul m n)) =
      tmul (g.app B (resSec M h m)) (g'.app B (resSec N h n)) := by
  rw [resSec_tmul]
  exact Scheme.Modules.tensorMap_app_tmul g g' _ _

/-- A map of determinants on a restricted wedge of sections. -/
theorem detMap_app_resSec_wedge {M M' : (Total f S).Modules} (g : M ⟶ M') {r : ℕ}
    {A B : (Total f S).Opens} (h : B ≤ A) (v : Fin r → Γ(M, A)) :
    (detMap g r).app B (resSec (Scheme.Modules.det M r) h (wedge (exteriorPower.ιMulti _ r v))) =
      wedge (exteriorPower.ιMulti _ r fun i => g.app B (resSec M h (v i))) := by
  rw [resSec_wedge]
  exact detMap_wedge g B _

/-- The inverse of a unit changes by the inverse factors. -/
theorem inverse_change {R : Type*} [CommRing R] {va vb dEL dO dE dL dKL dK eEL eL eKL : R}
    {r : ℕ} (ha : IsUnit va) (hb : IsUnit vb) (i₁ : eEL * dEL = 1) (i₄ : eL * dL = 1)
    (i₅ : eKL * dKL = 1)
    (h : va * ((dO * eL) ^ r * (dK * eKL)) = vb * ((dE * eEL) * (dO * eL))) :
    Ring.inverse vb * dEL * dO ^ r * dK * dL = Ring.inverse va * dE * dL ^ r * dKL * dO := by
  have iA := Ring.inverse_mul_cancel _ ha
  have iB := Ring.inverse_mul_cancel _ hb
  calc Ring.inverse vb * dEL * dO ^ r * dK * dL
      = Ring.inverse va * va * (Ring.inverse vb * dEL * dO ^ r * dK * dL) *
          ((eL * dL) ^ r * (eKL * dKL)) := by
        rw [iA, i₄, i₅, one_pow, one_mul, one_mul, mul_one]
    _ = Ring.inverse va * Ring.inverse vb * (va * ((dO * eL) ^ r * (dK * eKL))) *
          (dEL * dL * dL ^ r * dKL) := by ring
    _ = Ring.inverse va * dE * dL ^ r * dKL * dO *
          (Ring.inverse vb * vb * ((eEL * dEL) * (eL * dL))) := by rw [h]; ring
    _ = _ := by rw [iB, i₁, i₄, one_mul, one_mul, mul_one]

variable [IsIntegral X] [IsSeparated f] (C : TwoChartCover f) (m₀ : ℕ)

/-- The scalar of the Weil formula of two charts. -/
def twistScalar : TwistScalar f :=
  fun _ _ _ _ hE hL _ a => Ring.inverse (Weil.twistValue m₀ _ (boxResolutions C hE hL a))

variable {C m₀}
  (hQ : ∀ (S : Over (Spec (.of k))) (V : S.left.affineOpens), (boxCharts C V.2).HasTwistBound m₀)

include hQ in
/-- The scalar is carried by maps of sections on boxes. -/
theorem twistScalar_boxMap {r : ℕ} {E L : (Total f S).Modules} {E' L' : (Total f S').Modules}
    {hE : E.IsLocallyFreeOfRank r} {hL : L.IsInvertible} {hE' : E'.IsLocallyFreeOfRank r}
    {hL' : L'.IsInvertible} {φ : S' ⟶ S} {V : S.left.affineOpens} {V' : S'.left.affineOpens}
    {h : V'.1 ≤ φ.left ⁻¹ᵁ V.1} {jE : BoxMap φ h E E'}
    {jK : BoxMap φ h (Scheme.Modules.det E r) (Scheme.Modules.det E' r)}
    (hwedge : ∀ (U : X.Opens) (v : Fin r → Γ(E, box f S U V.1)),
      jK.toHom U (wedge (exteriorPower.ιMulti _ r v)) =
        wedge (exteriorPower.ιMulti _ r fun i => jE.toHom U (v i)))
    {jL : BoxMap φ h L L'} {jX : BoxMap φ h (tensorObj E L) (tensorObj E' L')}
    {jZ : BoxMap φ h (tensorObj (Scheme.Modules.det E r) L)
      (tensorObj (Scheme.Modules.det E' r) L')}
    (hX : ∀ (U : X.Opens) v y, jX.toHom U (tmul v y) = tmul (jE.toHom U v) (jL.toHom U y))
    (hZ : ∀ (U : X.Opens) z y, jZ.toHom U (tmul z y) = tmul (jK.toHom U z) (jL.toHom U y))
    {jO : BoxMap φ h (structureModule (Total f S)) (structureModule (Total f S'))}
    (hO : ∀ x, jO.toHom (C.U₀ ⊓ C.U₁) x = boxFun φ h (C.U₀ ⊓ C.U₁) x)
    {a : TwistResolutions E L r V} {b : TwistResolutions E' L' r V'}
    (hbX : b.twist.toFrame = jX.frame a.twist.toFrame)
    (hbO : b.unit.toFrame = jO.frame a.unit.toFrame)
    (hbE : b.bundle.toFrame = jE.frame a.bundle.toFrame)
    (hbL : b.line.toFrame = jL.frame a.line.toFrame)
    (hbZ : b.detTwist.toFrame = jZ.frame a.detTwist.toFrame)
    (hbK : b.det.toFrame = jK.frame a.det.toFrame) :
    twistScalar C m₀ S' r E' L' hE' hL' V' b =
      φ.left.appLE V.1 V'.1 h (twistScalar C m₀ S r E L hE hL V a) := by
  let := baseAlgebra φ h
  let := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
  have := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
  have hu := Weil.isUnit_twistValue (hQ S V) (boxResolutions C hE hL a)
  have e := Weil.twistValue_map (hQ S V) (hQ S' V')
    (boxTwistedHom V.2 V'.2 C hE hL hE' hL' jE jK hwedge jL jX jZ hX hZ)
    (boxResolutions C hE hL a)
  rw [Weil.Twisted.Hom.resTrivial, ← boxResolutions_baseChange C hE hL hE' hL' hwedge hX hZ hO hbX
    hbO hbE hbL hbZ hbK] at e
  refine (congrArg Ring.inverse e).trans ?_
  obtain ⟨v, hv⟩ := hu
  show _ = (φ.left.appLE V.1 V'.1 h).hom (Ring.inverse _)
  rw [← hv, Ring.inverse_unit]
  exact Ring.inverse_unit (Units.map (algebraMap Γ(S.left, V.1) Γ(S'.left, V'.1)).toMonoidHom v)

include hQ in
/-- The scalar commutes with restriction of the base. -/
theorem twistScalar_restrict {r : ℕ} {E L : (Total f S).Modules} (hE : E.IsLocallyFreeOfRank r)
    (hL : L.IsInvertible) {V W : S.left.affineOpens} (a : TwistResolutions E L r V)
    (h : W.1 ≤ V.1) :
    twistScalar C m₀ S r E L hE hL W (a.restrict h) =
      resFun h (twistScalar C m₀ S r E L hE hL V a) := by
  have := hE.isVectorBundle.isQuasicoherent
  have := hL.isVectorBundle.isQuasicoherent
  have := (hE.isVectorBundle.det r).isQuasicoherent
  have := (hE.isVectorBundle.tensorObj hL.isVectorBundle).isQuasicoherent
  have := ((hE.isVectorBundle.det r).tensorObj hL.isVectorBundle).isQuasicoherent
  have := (isVectorBundle_structureModule (Total f S)).isQuasicoherent
  refine (twistScalar_boxMap hQ (hE := hE) (hL := hL) (φ := 𝟙 S) (h := h)
    (jE := BoxMap.ofHom (𝟙 E) V.2 W.2 h) (jK := BoxMap.ofHom (𝟙 _) V.2 W.2 h)
    (jL := BoxMap.ofHom (𝟙 L) V.2 W.2 h) (jX := BoxMap.ofHom (𝟙 _) V.2 W.2 h)
    (jZ := BoxMap.ofHom (𝟙 _) V.2 W.2 h) (jO := BoxMap.ofHom (𝟙 _) V.2 W.2 h)
    (fun U v => resSec_wedge _ v) (fun U v y => resSec_tmul _ v y)
    (fun U v y => resSec_tmul _ v y) (fun x => (boxFun_id h _ x).symm)
    (BoxMap.ofHom_id_frame h _).symm (BoxMap.ofHom_id_frame h _).symm
    (BoxMap.ofHom_id_frame h _).symm (BoxMap.ofHom_id_frame h _).symm
    (BoxMap.ofHom_id_frame h _).symm (BoxMap.ofHom_id_frame h _).symm).trans ?_
  simp only [Over.id_left, Scheme.Modules.id_appLE]

include hQ in
/-- The scalar is unchanged by isomorphisms of the bundles. -/
theorem twistScalar_map {r : ℕ} {E E' L L' : (Total f S).Modules} {hE : E.IsLocallyFreeOfRank r}
    {hL : L.IsInvertible} {hE' : E'.IsLocallyFreeOfRank r} {hL' : L'.IsInvertible} (e : E ≅ E')
    (eL : L ≅ L') {V : S.left.affineOpens} {a : TwistResolutions E L r V}
    {b : TwistResolutions E' L' r V}
    (hX : b.twist.toFrame = a.twist.toFrame.map (tensorMap e.hom eL.hom))
    (hO : b.unit.toFrame = a.unit.toFrame) (hE₁ : b.bundle.toFrame = a.bundle.toFrame.map e.hom)
    (hL₁ : b.line.toFrame = a.line.toFrame.map eL.hom)
    (hZ : b.detTwist.toFrame = a.detTwist.toFrame.map (tensorMap (detMap e.hom r) eL.hom))
    (hK : b.det.toFrame = a.det.toFrame.map (detMap e.hom r)) :
    twistScalar C m₀ S r E' L' hE' hL' V b = twistScalar C m₀ S r E L hE hL V a := by
  have := hE.isVectorBundle.isQuasicoherent
  have := hL.isVectorBundle.isQuasicoherent
  have := (hE.isVectorBundle.det r).isQuasicoherent
  have := (hE.isVectorBundle.tensorObj hL.isVectorBundle).isQuasicoherent
  have := ((hE.isVectorBundle.det r).tensorObj hL.isVectorBundle).isQuasicoherent
  have := (isVectorBundle_structureModule (Total f S)).isQuasicoherent
  have := isIso_detMap e r
  have := isIso_tensorMap e.hom eL.hom
  have := isIso_tensorMap (detMap e.hom r) eL.hom
  have hf : ∀ {M M₁ : (Total f S).Modules} [M.IsQuasicoherent] (g : M ⟶ M₁) [IsIso g]
      (c : Frame M V.1), (BoxMap.ofHom g V.2 V.2 le_rfl).frame c = c.map g := fun g _ c => by
    rw [BoxMap.ofHom_frame, Frame.restrict_self]
  refine (twistScalar_boxMap hQ (hE := hE) (hL := hL) (hE' := hE') (hL' := hL') (φ := 𝟙 S)
    (h := le_rfl)
    (jE := BoxMap.ofHom e.hom V.2 V.2 le_rfl) (jK := BoxMap.ofHom (detMap e.hom r) V.2 V.2 le_rfl)
    (jL := BoxMap.ofHom eL.hom V.2 V.2 le_rfl)
    (jX := BoxMap.ofHom (tensorMap e.hom eL.hom) V.2 V.2 le_rfl)
    (jZ := BoxMap.ofHom (tensorMap (detMap e.hom r) eL.hom) V.2 V.2 le_rfl)
    (jO := BoxMap.ofHom (𝟙 _) V.2 V.2 le_rfl)
    (fun U v => detMap_app_resSec_wedge e.hom _ v)
    (fun U v y => tensorMap_app_resSec_tmul e.hom eL.hom _ v y)
    (fun U v y => tensorMap_app_resSec_tmul (detMap e.hom r) eL.hom _ v y)
    (fun x => (boxFun_id le_rfl _ x).symm)
    (hX.trans (hf _ _).symm) (hO.trans ((BoxMap.ofHom_id_frame le_rfl a.unit.toFrame).trans
      (Frame.restrict_self _)).symm) (hE₁.trans (hf _ _).symm)
    (hL₁.trans (hf _ _).symm) (hZ.trans (hf _ _).symm) (hK.trans (hf _ _).symm)).trans ?_
  simp only [Over.id_left, Scheme.Modules.id_appLE]
  exact ConcreteCategory.congr_hom (S.left.presheaf.map_id _) _

include hQ in
/-- The scalar commutes with change of base. -/
theorem twistScalar_pullback {φ : S' ⟶ S} {r : ℕ} {E L : (Total f S).Modules}
    {hE : E.IsLocallyFreeOfRank r} {hL : L.IsInvertible}
    {hE' : ((Scheme.Modules.pullback (totalMap f φ)).obj E).IsLocallyFreeOfRank r}
    {hL' : ((Scheme.Modules.pullback (totalMap f φ)).obj L).IsInvertible}
    {V : S.left.affineOpens} {V' : S'.left.affineOpens} {h : V'.1 ≤ φ.left ⁻¹ᵁ V.1}
    {a : TwistResolutions E L r V}
    {b : TwistResolutions ((Scheme.Modules.pullback (totalMap f φ)).obj E)
      ((Scheme.Modules.pullback (totalMap f φ)).obj L) r V'}
    (hX : b.twist.toFrame = (a.twist.toFrame.pullback φ h).map (tensorPullback (totalMap f φ) E L))
    (hO : b.unit.toFrame = (a.unit.toFrame.pullback φ h).map (unitPullback (totalMap f φ)))
    (hE₁ : b.bundle.toFrame = a.bundle.toFrame.pullback φ h)
    (hL₁ : b.line.toFrame = a.line.toFrame.pullback φ h)
    (hZ : b.detTwist.toFrame = (a.detTwist.toFrame.pullback φ h).map
      (tensorPullback (totalMap f φ) (Scheme.Modules.det E r) L ≫
        tensorMap (detPullback (totalMap f φ) E r) (𝟙 _)))
    (hK : b.det.toFrame = (a.det.toFrame.pullback φ h).map (detPullback (totalMap f φ) E r)) :
    twistScalar C m₀ S' r _ _ hE' hL' V' b =
      φ.left.appLE V.1 V'.1 h (twistScalar C m₀ S r E L hE hL V a) := by
  have := hE.isVectorBundle.isQuasicoherent
  have := hL.isVectorBundle.isQuasicoherent
  have := (hE.isVectorBundle.det r).isQuasicoherent
  have := (hE.isVectorBundle.tensorObj hL.isVectorBundle).isQuasicoherent
  have := ((hE.isVectorBundle.det r).tensorObj hL.isVectorBundle).isQuasicoherent
  have := (isVectorBundle_structureModule (Total f S)).isQuasicoherent
  have := hE.isVectorBundle.isIso_tensorPullback (totalMap f φ) hL.isVectorBundle
  have := (hE.isVectorBundle.det r).isIso_tensorPullback (totalMap f φ) hL.isVectorBundle
  have := hE.isVectorBundle.isIso_detPullback (totalMap f φ) r
  have := isIso_unitPullback (totalMap f φ)
  have := isIso_tensorMap (detPullback (totalMap f φ) E r)
    (𝟙 ((Scheme.Modules.pullback (totalMap f φ)).obj L))
  refine twistScalar_boxMap hQ (hE := hE) (hL := hL) (hE' := hE') (hL' := hL') (h := h)
    (jE := BoxMap.ofPullback (𝟙 ((Scheme.Modules.pullback (totalMap f φ)).obj E)) V.2 V'.2 h)
    (jK := BoxMap.ofPullback (detPullback (totalMap f φ) E r) V.2 V'.2 h)
    (jL := BoxMap.ofPullback (𝟙 ((Scheme.Modules.pullback (totalMap f φ)).obj L)) V.2 V'.2 h)
    (jX := BoxMap.ofPullback (tensorPullback (totalMap f φ) E L) V.2 V'.2 h)
    (jZ := BoxMap.ofPullback (tensorPullback (totalMap f φ) (Scheme.Modules.det E r) L ≫
      tensorMap (detPullback (totalMap f φ) E r) (𝟙 _)) V.2 V'.2 h)
    (jO := BoxMap.ofPullback (unitPullback (totalMap f φ)) V.2 V'.2 h)
    (fun U v => detPullback_app_pullbackSectionHom h v)
    (fun U v y => tensorPullback_app_pullbackSectionHom h v y)
    (fun U z y => (congrArg _ (tensorPullback_app_pullbackSectionHom h z y)).trans
      (Scheme.Modules.tensorMap_app_tmul _ _ _ _))
    (fun x => unitPullback_app_pullbackSectionHom h x)
    (hX.trans (BoxMap.ofPullback_frame _ _).symm) (hO.trans (BoxMap.ofPullback_frame _ _).symm)
    (hE₁.trans (BoxMap.ofPullback_id_frame h _).symm)
    (hL₁.trans (BoxMap.ofPullback_id_frame h _).symm)
    (hZ.trans (BoxMap.ofPullback_frame _ _).symm) (hK.trans (BoxMap.ofPullback_frame _ _).symm)

include hQ in
/-- The scalar changes with the resolutions as the generators of the two sides do. -/
theorem twistScalar_transition {r : ℕ} {E L : (Total f S).Modules} (hE : E.IsLocallyFreeOfRank r)
    (hL : L.IsInvertible) {V : S.left.affineOpens} (a b : TwistResolutions E L r V)
    {δEL δO δE δL δKL δK : Γ(S.left, V.1)}
    (hEL : IsTransition a.twist.toFrame b.twist.toFrame δEL)
    (hO : IsTransition a.unit.toFrame b.unit.toFrame δO)
    (hE' : IsTransition a.bundle.toFrame b.bundle.toFrame δE)
    (hL' : IsTransition a.line.toFrame b.line.toFrame δL)
    (hKL : IsTransition a.detTwist.toFrame b.detTwist.toFrame δKL)
    (hK : IsTransition a.det.toFrame b.det.toFrame δK) :
    twistScalar C m₀ S r E L hE hL V b * δEL * δO ^ r * δK * δL =
      twistScalar C m₀ S r E L hE hL V a * δE * δL ^ r * δKL * δO := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ :
      δEL = transition (boxResolutions C hE hL a).bE (boxResolutions C hE hL b).bE ∧
      δO = transition (boxResolutions C hE hL a).aL (boxResolutions C hE hL b).aL ∧
      δE = transition (boxResolutions C hE hL a).aE (boxResolutions C hE hL b).aE ∧
      δL = transition (boxResolutions C hE hL a).bL (boxResolutions C hE hL b).bL ∧
      δKL = transition (boxResolutions C hE hL a).bK (boxResolutions C hE hL b).bK ∧
      δK = transition (boxResolutions C hE hL a).aK (boxResolutions C hE hL b).aK := by
    unfold boxResolutions
    exact ⟨eq_transition_chartRes C (hE.isVectorBundle.tensorObj hL.isVectorBundle) _ _ hEL,
      eq_transition_chartRes C (isVectorBundle_structureModule _) _ _ hO,
      eq_transition_chartRes C hE.isVectorBundle _ _ hE',
      eq_transition_chartRes C hL.isVectorBundle _ _ hL',
      eq_transition_chartRes C ((hE.isVectorBundle.det r).tensorObj hL.isVectorBundle) _ _ hKL,
      eq_transition_chartRes C (hE.isVectorBundle.det r) _ _ hK⟩
  subst e₁ e₂ e₃ e₄ e₅ e₆
  exact inverse_change (Weil.isUnit_twistValue (hQ S V) (boxResolutions C hE hL a))
    (Weil.isUnit_twistValue (hQ S V) (boxResolutions C hE hL b))
    ((transition_mul _ _ _).trans (transition_self _))
    ((transition_mul _ _ _).trans (transition_self _))
    ((transition_mul _ _ _).trans (transition_self _))
    (Weil.twistValue_change (hQ S V) (boxResolutions C hE hL a) (boxResolutions C hE hL b))

include hQ in
/-- The scalar has the laws of the Weil formula. -/
theorem isTwistScalar_twistScalar : IsTwistScalar (twistScalar C m₀) where
  isUnit S r E L hE hL V a := by
    obtain ⟨v, hv⟩ := Weil.isUnit_twistValue (hQ S V) (boxResolutions C hE hL a)
    show IsUnit (Ring.inverse _)
    rw [← hv, Ring.inverse_unit]
    exact Units.isUnit _
  transition _ _ _ _ hE hL _ a b _ _ _ _ _ _ := twistScalar_transition hQ hE hL a b
  restrict _ _ _ _ hE hL _ _ a h := twistScalar_restrict hQ hE hL a h
  map _ _ _ _ _ _ _ _ _ _ e eL _ _ _ := twistScalar_map hQ e eL
  pullback _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := twistScalar_pullback hQ

/-- **Charts with a geometrically integral overlap give scalars of the Weil formula.** -/
theorem exists_isTwistScalar_of_isDomain (C : TwoChartCover f)
    (hC : ∀ (κ : Type u) [Field κ] [Algebra k κ],
      letI := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
      IsDomain (κ ⊗[k] Γ(X, C.U₀ ⊓ C.U₁))) : ∃ θ : TwistScalar f, IsTwistScalar θ := by
  let := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
  have := isDomain_overlap C
  obtain ⟨m₀, hm⟩ := Weil.Charts.exists_hasTwistBound hC (curveCharts C)
  refine ⟨_, isTwistScalar_twistScalar (C := C) (m₀ := m₀) fun S V => ?_⟩
  let := (constants S.hom V.1).toAlgebra
  let := boxFieldAlgebra (f := f) (C.U₀ ⊓ C.U₁) V.1
  have : IsScalarTower k Γ(S.left, V.1) Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V.1) :=
    .of_algebraMap_eq' rfl
  intro r E
  exact hm _ _ _ (curveChartsHom C V.2)

omit [IsIntegral X] [IsSeparated f]

variable (f) [IsAlgClosed k] [IsSmoothProjectiveCurve f]

/-- A curve has scalars of the Weil formula. -/
theorem exists_isTwistScalar : ∃ θ : TwistScalar f, IsTwistScalar θ := by
  have := isIntegral f
  obtain ⟨C⟩ := nonempty_twoChartCover f
  have := isDomain_overlap C
  refine exists_isTwistScalar_of_isDomain C fun κ _ _ => ?_
  let := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
  let F := FractionRing Γ(X, C.U₀ ⊓ C.U₁)
  have := CurveField.Descent.isDomain_tensorProduct k F κ
  let i := IsScalarTower.toAlgHom k Γ(X, C.U₀ ⊓ C.U₁) F
  exact Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id κ κ) i).toRingHom
    (Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap (IsFractionRing.injective _ F))

end AlgebraicGeometry.DetCohomology

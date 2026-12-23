import Canon.ClassicalLanglands.Curve.CanonicalBundle.Sanity
import Canon.ClassicalLanglands.DetCohomology.Sanity
import Canon.ClassicalLanglands.ProjectiveLine.Sanity
import Canon.ClassicalLanglands.WeilPairing
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.RationalCurve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.ZeroSections
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Scalar
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.Twist
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the Weil pairing

Over a point the pairing of trivial bundles is trivial and scalar automorphisms of either
argument act trivially on it; the pairing of two modules without sections is `D(O)`; the
pairing is functorial in isomorphisms. A scalar acts on the pairing of the trivial bundle with
zero by its inverse, as `D(L)` enters inverted. On a smooth projective curve the pairing is a
line, symmetric and trivial when an argument is trivial. Base change followed by the identity is
base change.
-/

namespace AlgebraicGeometry.WeilPairingSanity

universe u

open CategoryTheory Scheme.Modules _root_.AlgebraicGeometry.DetCohomology DetCohomology.PointCurve

noncomputable section

variable {k : Type u} [Field k]

section Point

variable {T : Over (Spec (.of k))}

/-- The pairing of two trivial bundles over a point is trivial. -/
theorem weilPairing_unit_point :
    Nonempty (weilPairing (pointUnit T) (pointUnit T) ≅ structureModule T.left) :=
  ⟨tensorTriv (tensorTriv (tensorTriv (trivTensor T) (dualTriv (triv T))) (dualTriv (triv T)))
    (triv T)⟩

/-- A scalar automorphism of the first bundle acts trivially. -/
theorem weilPairingMap_scale_left (c c' : Γ(T.left, ⊤)) (h : c * c' = 1)
    (h' : pullFunction c * pullFunction c' = 1) :
    weilPairingMap (scaleIso (pointUnit T) (pullFunction c) (pullFunction c') h')
      (Iso.refl (pointUnit T)) = 𝟙 _ := by
  have h₁ : detCohomologyMap (tensorMapIso (scaleIso (pointUnit T) (pullFunction c)
      (pullFunction c') h') (Iso.refl (pointUnit T))) = scale _ c :=
    detCohomologyMap_tensor_scale c c' h h' _ (by
      show tensorMap (scale _ _) (𝟙 _) ≫ tensorMap (𝟙 _) (𝟙 _) = _
      rw [tensorMap_id, Category.comp_id, ← scale_one (pointUnit T), tensorMap_scale, mul_one])
  have h₂ : detCohomologyMap (scaleIso (pointUnit T) (pullFunction c) (pullFunction c') h').symm =
      scale _ c' :=
    detCohomologyMap_scale c' c ((mul_comm _ _).trans h) ((mul_comm _ _).trans h')
  rw [weilPairingMap, h₁, h₂, dualMap_scale, Iso.refl_symm, detCohomologyMap_refl_eq,
    ← scale_one (detCohomology (𝟙 _) T (pointUnit T)), dualMap_scale, tensorMap_scale,
    tensorMap_scale, tensorMap_scale]
  simp only [mul_one, h, scale_one]
  rfl

/-- A scalar automorphism of the second bundle acts trivially. -/
theorem weilPairingMap_scale_right (c c' : Γ(T.left, ⊤)) (h : c * c' = 1)
    (h' : pullFunction c * pullFunction c' = 1) :
    weilPairingMap (Iso.refl (pointUnit T))
      (scaleIso (pointUnit T) (pullFunction c) (pullFunction c') h') = 𝟙 _ := by
  have h₁ : detCohomologyMap (tensorMapIso (Iso.refl (pointUnit T)) (scaleIso (pointUnit T)
      (pullFunction c) (pullFunction c') h')) = scale _ c :=
    detCohomologyMap_tensor_scale c c' h h' _ (by
      show tensorMap (𝟙 _) (𝟙 _) ≫ tensorMap (𝟙 _) (scale _ _) = _
      rw [tensorMap_id, Category.id_comp, ← scale_one (pointUnit T), tensorMap_scale, one_mul])
  have h₂ : detCohomologyMap (scaleIso (pointUnit T) (pullFunction c) (pullFunction c') h').symm =
      scale _ c' :=
    detCohomologyMap_scale c' c ((mul_comm _ _).trans h) ((mul_comm _ _).trans h')
  rw [weilPairingMap, h₁, h₂, dualMap_scale, Iso.refl_symm, detCohomologyMap_refl_eq,
    ← scale_one (detCohomology (𝟙 _) T (pointUnit T)), dualMap_scale, tensorMap_scale,
    tensorMap_scale, tensorMap_scale]
  simp only [mul_one, h, scale_one]
  rfl

end Point

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}

/-- The pairing of two modules without sections is `D(O)`. -/
theorem weilPairing_zeroSections {L M : (Total f S).Modules} (hL : ∀ U, Subsingleton Γ(L, U))
    (hM : ∀ U, Subsingleton Γ(M, U)) (hLM : ∀ U, Subsingleton Γ(tensorObj L M, U)) :
    Nonempty (weilPairing L M ≅ detCohomology f S (structureModule (Total f S))) :=
  ⟨tensorMapIso (tensorTriv (tensorTriv (zeroTriv hLM) (dualTriv (zeroTriv hL)))
    (dualTriv (zeroTriv hM))) (Iso.refl _) ≪≫ tensorUnitIso _⟩

/-- The identities act as the identity. -/
theorem weilPairingMap_refl (L M : (Total f S).Modules) :
    weilPairingMap (Iso.refl L) (Iso.refl M) = 𝟙 (weilPairing L M) := by
  have h : tensorMapIso (Iso.refl L) (Iso.refl M) = Iso.refl _ := Iso.ext (by
    show tensorMap (𝟙 _) (𝟙 _) ≫ tensorMap (𝟙 _) (𝟙 _) = 𝟙 _
    rw [tensorMap_id, Category.comp_id])
  have hd : ∀ (E : (Total f S).Modules),
      dualMap (𝟙 (detCohomology f S E)) = 𝟙 (dual (detCohomology f S E)) := fun E => by
    rw [← scale_one, dualMap_scale, scale_one]
  rw [weilPairingMap, h, Iso.refl_symm, Iso.refl_symm, detCohomologyMap_refl_eq,
    detCohomologyMap_refl_eq, detCohomologyMap_refl_eq, hd, hd, tensorMap_id, tensorMap_id,
    tensorMap_id]
  rfl

/-- Composites act by composites. -/
theorem weilPairingMap_trans {L L' L'' M M' M'' : (Total f S).Modules} (e : L ≅ L') (e' : L' ≅ L'')
    (a : M ≅ M') (a' : M' ≅ M'') :
    weilPairingMap (e ≪≫ e') (a ≪≫ a') = weilPairingMap e a ≫ weilPairingMap e' a' := by
  have h : tensorMapIso (e ≪≫ e') (a ≪≫ a') = tensorMapIso e a ≪≫ tensorMapIso e' a' := Iso.ext (by
    show tensorMap (e.hom ≫ e'.hom) (𝟙 M) ≫ tensorMap (𝟙 L'') (a.hom ≫ a'.hom) =
      (tensorMap e.hom (𝟙 _) ≫ tensorMap (𝟙 _) a.hom) ≫
        tensorMap e'.hom (𝟙 _) ≫ tensorMap (𝟙 _) a'.hom
    simp only [← tensorMap_comp, Category.id_comp, Category.comp_id])
  have hd : ∀ {P Q R : S.left.Modules} (φ : P ⟶ Q) (ψ : Q ⟶ R),
      dualMap (φ ≫ ψ) = dualMap ψ ≫ dualMap φ := fun φ ψ => Scheme.Modules.hom_ext _ _ fun U => rfl
  rw [weilPairingMap, h, Iso.trans_symm, Iso.trans_symm, ← detCohomologyMap_comp_map,
    ← detCohomologyMap_comp_map, ← detCohomologyMap_comp_map, hd, hd, tensorMap_comp,
    tensorMap_comp]
  refine Eq.trans ?_ (tensorMap_comp _ _ _ _)
  rw [Category.comp_id]


/-! ### The pairing with zero over a point -/

section PointZero

variable {T : Over (Spec (.of k))} {M : (Total (𝟙 (Spec (.of k))) T).Modules}

/-- The product with a module without sections has no sections. -/
theorem subsingleton_tensor (hM : ∀ U, Subsingleton Γ(M, U)) (U) :
    Subsingleton Γ(tensorObj (pointUnit T) M, U) :=
  haveI := hM U
  Function.Injective.subsingleton
    (f := fun x => (tensorUnitIso M).hom.app U x) fun x y h => by
      have e : ∀ z, (tensorUnitIso M).inv.app U ((tensorUnitIso M).hom.app U z) = z := fun z =>
        ConcreteCategory.congr_hom (congrArg (fun θ : tensorObj (pointUnit T) M ⟶ _ => θ.app U)
          (tensorUnitIso M).hom_inv_id) z
      rw [← e x, ← e y]
      exact congrArg _ h

/-- A scalar on the trivial bundle acts on its pairing with a module without sections by the
inverse scalar. -/
theorem weilPairingMap_scale_zero (hM : ∀ U, Subsingleton Γ(M, U)) (c c' : Γ(T.left, ⊤))
    (h : c * c' = 1) (h' : pullFunction c * pullFunction c' = 1) :
    weilPairingMap (scaleIso (pointUnit T) (pullFunction c) (pullFunction c') h')
      (Iso.refl M) = scale _ c' := by
  have h₁ : detCohomologyMap (tensorMapIso (scaleIso (pointUnit T) (pullFunction c)
      (pullFunction c') h') (Iso.refl M)) = 𝟙 _ :=
    (cancel_mono (zeroTriv (subsingleton_tensor hM)).hom).1
      ((detCohomologyMap_zeroTriv (subsingleton_tensor hM) (subsingleton_tensor hM) _).trans
        (Category.id_comp _).symm)
  have h₂ : detCohomologyMap (scaleIso (pointUnit T) (pullFunction c) (pullFunction c') h').symm =
      scale _ c' :=
    detCohomologyMap_scale c' c ((mul_comm _ _).trans h) ((mul_comm _ _).trans h')
  rw [weilPairingMap, h₁, h₂, dualMap_scale, Iso.refl_symm, detCohomologyMap_refl_eq,
    ← scale_one (detCohomology (𝟙 _) T (tensorObj (pointUnit T) M)),
    ← scale_one (detCohomology (𝟙 _) T M), dualMap_scale,
    ← scale_one (detCohomology (𝟙 _) T (structureModule (Total (𝟙 (Spec (.of k))) T))),
    tensorMap_scale, tensorMap_scale, tensorMap_scale]
  simp only [mul_one, one_mul]
  rfl

end PointZero

/-- Two does not act trivially on the pairing of the trivial bundle with zero. -/
theorem exists_weilPairingMap_ne_id :
    ∃ (M : (Total (𝟙 (Spec (.of ℚ))) rationalPoint).Modules)
      (e : pointUnit rationalPoint ≅ pointUnit rationalPoint),
      weilPairingMap e (Iso.refl M) ≠ 𝟙 _ := by
  let M : (Total (𝟙 (Spec (.of ℚ))) rationalPoint).Modules := DetCohomologySanity.pointZero ℚ
  have hM : ∀ U : (Total (𝟙 (Spec (.of ℚ))) rationalPoint).Opens, Subsingleton Γ(M, U) :=
    DetCohomologySanity.subsingleton_pointZero
  have h : rationalFunction 2 * rationalFunction (1 / 2) = 1 := by
    rw [← rationalFunction_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, rationalFunction_one]
  have h' : pullFunction (rationalFunction 2) * pullFunction (rationalFunction (1 / 2)) = 1 :=
    ((map_mul ((Limits.pullback.snd (𝟙 (Spec (.of ℚ))) rationalPoint.hom).app ⊤).hom _ _).symm.trans
      ((congrArg _ h).trans (map_one _)))
  refine ⟨M, scaleIso _ _ _ h', fun e => ?_⟩
  rw [weilPairingMap_scale_zero hM _ _ h h'] at e
  exact absurd (eq_one_of_scale_eq_id (tensorTriv (tensorTriv (tensorTriv
    (zeroTriv (subsingleton_tensor hM)) (dualTriv (triv rationalPoint)))
    (dualTriv (zeroTriv hM))) (triv rationalPoint)) e) (by norm_num)

/-! ### Base change followed by an identification -/

/-- Base change followed by the identity is base change. -/
theorem isDetBaseChangeTo_id {S' : Over (Spec (.of k))} (φ : S' ⟶ S) (E : (Total f S).Modules)
    (β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)) :
    IsDetBaseChangeTo φ E (𝟙 _) β ↔ IsDetBaseChange φ E β := by
  refine ⟨fun ⟨v, β₀, hv, hβ₀, h⟩ => ?_, fun h => ⟨Iso.refl _, β, rfl, h, ?_⟩⟩
  · obtain rfl : v = Iso.refl _ := Iso.ext hv
    rwa [h, detCohomologyMap_refl_eq, Category.comp_id]
  · rw [detCohomologyMap_refl_eq, Category.comp_id]

/-- For a module without sections over the rational point, the zero map is not base change
followed by the identity. -/
theorem not_isDetBaseChangeTo_zero
    {M : (Total (𝟙 (Spec (.of ℚ))) (Over.mk (𝟙 (Spec (.of ℚ))))).Modules}
    (hM : ∀ U, Subsingleton Γ(M, U))
    (hM' : ∀ U, Subsingleton Γ((Scheme.Modules.pullback (totalMap (𝟙 (Spec (.of ℚ)))
      (𝟙 (Over.mk (𝟙 (Spec (.of ℚ))))))).obj M, U)) :
    ¬ IsDetBaseChangeTo (𝟙 _) M (𝟙 _) 0 := fun h => by
  have : Nontrivial Γ((Over.mk (𝟙 (Spec (.of ℚ)))).left,
      (DetCohomologySanity.pointTop ℚ).1) :=
    (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact DetCohomologySanity.not_isDetBaseChange_zero (V := DetCohomologySanity.pointTop ℚ)
    (V' := DetCohomologySanity.pointTop ℚ) _ hM hM'
    (fun _ _ => trivial) ((isDetBaseChangeTo_id _ _ _).1 h)

/-! ### On a smooth projective curve -/

/-- The structure sheaf is invertible. -/
theorem isInvertible_structureModule (Y : Scheme.{u}) : (structureModule Y).IsInvertible :=
  isInvertible_of_frames fun _ => ⟨⊤, trivial, _, isFrame_structureModule ⊤⟩

/-- The last two factors of a product of three invertible modules may be exchanged. -/
def swapRight {Y : Scheme.{u}} {P Q R : Y.Modules} (hP : P.IsInvertible) (hQ : Q.IsInvertible)
    (hR : R.IsInvertible) : tensorObj (tensorObj P Q) R ≅ tensorObj (tensorObj P R) Q :=
  tensorAssocOfFrames hP.hasFrames hQ.hasFrames hR.hasFrames ≪≫
    tensorMapIso (Iso.refl P) (tensorSwap Q R) ≪≫
    (tensorAssocOfFrames hP.hasFrames hR.hasFrames hQ.hasFrames).symm

section Weight

variable {E L M : (Total f S).Modules} {V : S.left.affineOpens}

/-- A function on the base as a function on the product with the curve. -/
abbrev baseFunction (c : Γ(S.left, ⊤)) : Γ(Total f S, ⊤) :=
  (Limits.pullback.snd f S.hom).app ⊤ c

/-- Multiplication by a function `c` on an affine base with a resolution of ranks `n₀`, `n₁` acts
on the determinant of cohomology by `c ^ n₀ / c ^ n₁`. -/
theorem detCohomologyMap_scale_resolution (hV : V.1 = ⊤) (a : Resolution E V)
    (c c' : Γ(S.left, ⊤)) (h : c * c' = 1)
    (h' : baseFunction (f := f) c * baseFunction c' = 1) :
    detCohomologyMap (scaleIso E _ _ h') = scale _ (c ^ a.rank₀ * c' ^ a.rank₁) := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext (ω : sections E U)
  refine Subtype.ext (funext₂ fun p b => ?_)
  show (mapSections (scaleIso E _ _ h') U ω).1 p b =
    resFun p.2 (resFun le_top (c ^ a.rank₀ * c' ^ a.rank₁)) * ω.1 p b
  let q : Resolution E p.1 := a.restrict (le_top.trans hV.ge)
  rw [resFun_resFun, sections_apply (mapSections _ U ω) p.2 q b, sections_apply ω p.2 q b,
    mul_left_comm (resFun _ _), map_mul, map_pow, map_pow]
  refine congrArg (_ * ·) ?_
  refine DetCohomologySanity.value_detCohomologyMap_scalar (scaleIso E _ _ h') ω p.2 q
    (resFun le_top c) (resFun le_top c') (by rw [← map_mul, h, map_one]) fun A m => ?_
  show (scale E _).app _ m = act _ m
  rw [scale_app]
  exact congrArg (· • m) (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE
    (Limits.pullback.snd f S.hom) (box_le_preimage A p.1.1) (homOfLE le_top).op) c').symm

/-- Multiplication of `L` by `c` acts on the pairing by `c` to the difference of the Euler
characteristics of `L ⊗ M` and `L`, on a curve the degree of `M`. -/
theorem weilPairingMap_scale_resolution (hV : V.1 = ⊤) (a : Resolution (tensorObj L M) V)
    (b : Resolution L V) (c c' : Γ(S.left, ⊤)) (h : c * c' = 1)
    (h' : baseFunction (f := f) c * baseFunction c' = 1) :
    weilPairingMap (scaleIso L _ _ h') (Iso.refl M) =
      scale _ (c ^ a.rank₀ * c' ^ a.rank₁ * (c' ^ b.rank₀ * c ^ b.rank₁)) := by
  have h₁ : tensorMapIso (scaleIso L _ _ h') (Iso.refl M) = scaleIso (tensorObj L M) _ _ h' :=
    Iso.ext (by
      show tensorMap (scale L _) (𝟙 _) ≫ tensorMap (𝟙 _) (𝟙 _) = scale _ _
      rw [tensorMap_id, Category.comp_id, ← scale_one M, tensorMap_scale, mul_one])
  have h₂ : (scaleIso L _ _ h').symm = scaleIso L _ _ ((mul_comm _ _).trans h') := Iso.ext rfl
  rw [weilPairingMap, h₁, h₂, Iso.refl_symm,
    detCohomologyMap_scale_resolution hV a c c' h h',
    detCohomologyMap_scale_resolution hV b c' c ((mul_comm _ _).trans h),
    detCohomologyMap_refl_eq, ← scale_one (detCohomology f S M),
    ← scale_one (detCohomology f S (structureModule (Total f S))), dualMap_scale, dualMap_scale,
    tensorMap_scale, tensorMap_scale, tensorMap_scale]
  simp only [mul_one]
  rfl

end Weight

section Curve

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f] {L M : (Total f S).Modules}

/-- The determinant of cohomology of a line bundle is a line bundle. -/
theorem isInvertible_det (hL : L.IsInvertible) : (detCohomology f S L).IsInvertible :=
  isInvertible_detCohomology_curve hL.isVectorBundle

/-- The Weil pairing of two line bundles is a line bundle. -/
theorem isInvertible_weilPairing (hL : L.IsInvertible) (hM : M.IsInvertible) :
    (weilPairing L M).IsInvertible :=
  (((isInvertible_det (hL.tensorObj hM)).tensorObj (isInvertible_det hL).dual).tensorObj
    (isInvertible_det hM).dual).tensorObj (isInvertible_det (isInvertible_structureModule _))

/-- The Weil pairing is symmetric. -/
theorem nonempty_weilPairing_comm (hL : L.IsInvertible) (hM : M.IsInvertible) :
    Nonempty (weilPairing L M ≅ weilPairing M L) :=
  ⟨tensorMapIso
    (swapRight (isInvertible_det (hL.tensorObj hM)) (isInvertible_det hL).dual
        (isInvertible_det hM).dual ≪≫
      tensorMapIso (tensorMapIso (detCohomologyIso (tensorSwap L M)) (Iso.refl _)) (Iso.refl _))
    (Iso.refl _)⟩

/-- The Weil pairing with the trivial bundle is trivial. -/
theorem nonempty_weilPairing_structureModule (hM : M.IsInvertible) :
    Nonempty (weilPairing (structureModule (Total f S)) M ≅ structureModule S.left) := by
  have hB := isInvertible_det (isInvertible_structureModule (Total f S))
  have hC := isInvertible_det hM
  have hCC := isIso_dualEval fun x => hC.exists_frame x
  have hBB := isIso_dualEval fun x => hB.exists_frame x
  let P := detCohomology f S (structureModule (Total f S))
  exact ⟨tensorMapIso
      (tensorMapIso (tensorMapIso (detCohomologyIso (tensorUnitIso M)) (Iso.refl _))
          (Iso.refl _) ≪≫
        swapRight hC hB.dual hC.dual ≪≫
        tensorMapIso (asIso (dualEval (detCohomology f S M))) (Iso.refl _) ≪≫
        tensorUnitIso (Scheme.Modules.dual P))
      (Iso.refl P) ≪≫
    tensorSwap (Scheme.Modules.dual P) P ≪≫ asIso (dualEval P)⟩

/-- The Weil pairing satisfies the twist formula of the determinant of cohomology:
`D(E ⊗ L) ⊗ D(O)^r ≅ D(E) ⊗ D(L)^r ⊗ W(det E, L)` for `E` of rank `r`. -/
theorem nonempty_twist_iso [CharZero k] {r : ℕ} {E : (Total f S).Modules}
    (hE : IsLocallyFreeOfRank r E) (hL : L.IsInvertible) :
    Nonempty (tensorObj (detCohomology f S (tensorObj E L))
        (tensorPower (detCohomology f S (structureModule (Total f S))) r) ≅
      tensorObj (tensorObj (detCohomology f S E) (tensorPower (detCohomology f S L) r))
        (weilPairing (det E r) L)) := by
  obtain ⟨τ, -⟩ := exists_isNaturalTwist_of_scalar (exists_isTwistScalar f).choose_spec
  exact ⟨τ S r E L hE hL⟩

end Curve

/-- The pairing of the trivial bundles on the complex projective line is trivial. -/
theorem nonempty_weilPairing_projectiveLine :
    Nonempty (weilPairing (f := (projectiveLine ℂ).hom) (S := Over.mk (𝟙 (Spec (.of ℂ))))
        (structureModule _) (structureModule _) ≅ structureModule (Spec (.of ℂ))) :=
  haveI := ProjectiveLineSanity.isSmoothProjectiveCurve ℂ
  nonempty_weilPairing_structureModule (isInvertible_structureModule _)

/-! ### A value on line bundles of non-zero degree -/

section Degree

open ClassicalLanglands.CurveBridge

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The pairing of the trivial bundle with the canonical bundle of the projective line, of degree
`-2`: multiplication of the trivial bundle by `c⁻¹` acts on it by `c ^ 2`. -/
theorem weilPairingMap_canonicalBundle (c c' : Γ((specBase ℂ).left, ⊤)) (h : c * c' = 1)
    (h' : baseFunction (f := (projectiveLine ℂ).hom) c' *
      baseFunction (f := (projectiveLine ℂ).hom) c = 1) :
    haveI := projectiveLine.isSmoothProjectiveCurve_hom ℂ
    (fromCurve (projectiveLine ℂ).hom (specBase ℂ)
        (Scheme.canonicalBundle (projectiveLine ℂ).hom)).IsInvertible ∧
      weilPairingMap (scaleIso (totalUnit (projectiveLine ℂ).hom) _ _ h')
        (Iso.refl (fromCurve (projectiveLine ℂ).hom (specBase ℂ)
          (Scheme.canonicalBundle (projectiveLine ℂ).hom))) = scale _ (c * c) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  let f := (projectiveLine ℂ).hom
  let O := totalUnit f
  let W := fromCurve f (specBase ℂ) (Scheme.canonicalBundle f)
  refine ⟨(isInvertible_of_frames fun x => ?_).pullback _, ?_⟩
  · obtain ⟨U, hx, hU, ⟨b⟩⟩ := exists_omegaChart f x
    exact ⟨U, hx, _, (funext fun _ => rfl : (fun _ : Fin 1 => _) = _) ▸
      isFrame_toOmega f hU (b.reindex (Equiv.ofUnique Unit (Fin 1)))⟩
  obtain ⟨a, ha₀, ha₁⟩ := DetCohomologySanity.exists_resolution_projectiveLine ℂ
  have h'' := (mul_comm (baseFunction (f := f) c) (baseFunction c')).trans h'
  have hO : detCohomologyMap (scaleIso O _ _ h'') = scale _ c := by
    rw [detCohomologyMap_scale_resolution rfl a c c' h, ha₀, ha₁, pow_one, pow_zero, mul_one]
  obtain ⟨ν, hν⟩ := exists_isNaturalDuality f
  have hv : O.IsVectorBundle := (isInvertible_structureModule _).isVectorBundle
  obtain ⟨e', he', e⟩ := hν.1 _ O O hv hv (scaleIso O _ _ h'')
  obtain ⟨u⟩ : Nonempty (tensorObj (dual O) W ≅ W) :=
    ⟨tensorMapIso (dualTriv (Iso.refl (structureModule (Total f (specBase ℂ))))) (Iso.refl W) ≪≫
      tensorUnitIso W⟩
  have hW : detCohomologyMap (scaleIso W _ _ h') = scale _ c := by
    have he : e' = u ≪≫ scaleIso W _ _ h' ≪≫ u.symm := Iso.ext (by
      refine he'.trans ?_
      show tensorMap (dualMap (scale O (baseFunction c'))) (𝟙 W) =
        u.hom ≫ scale W (baseFunction c') ≫ u.inv
      rw [scale_naturality, Iso.hom_inv_id_assoc, dualMap_scale, ← scale_one W, tensorMap_scale,
        mul_one])
    rw [hO, scale_naturality, cancel_epi, he, ← detCohomologyMap_comp_map,
      ← detCohomologyMap_comp_map] at e
    have hu : detCohomologyMap u.symm ≫ detCohomologyMap u = 𝟙 (detCohomology f (specBase ℂ) W) := by
      rw [detCohomologyMap_comp_map, Iso.symm_self_id, detCohomologyMap_refl_eq]
    calc detCohomologyMap (scaleIso W _ _ h')
        = (detCohomologyMap u.symm ≫ detCohomologyMap u) ≫ detCohomologyMap (scaleIso W _ _ h') ≫
            detCohomologyMap u.symm ≫ detCohomologyMap u := by
          rw [hu, Category.comp_id, Category.id_comp]
      _ = detCohomologyMap u.symm ≫ scale _ c ≫ detCohomologyMap u := by
          rw [e]
          simp only [Category.assoc]
      _ = scale _ c := by rw [scale_naturality, ← Category.assoc, hu, Category.id_comp]
  have hOW : detCohomologyMap (tensorMapIso (scaleIso O _ _ h') (Iso.refl W)) = scale _ c := by
    have he : tensorMapIso (scaleIso O _ _ h') (Iso.refl W) =
        tensorUnitIso W ≪≫ scaleIso W _ _ h' ≪≫ (tensorUnitIso W).symm := Iso.ext (by
      show tensorMap (scale O _) (𝟙 _) ≫ tensorMap (𝟙 _) (𝟙 _) =
        (tensorUnitIso W).hom ≫ scale W (baseFunction c') ≫ (tensorUnitIso W).inv
      rw [scale_naturality, Iso.hom_inv_id_assoc, tensorMap_id, Category.comp_id, ← scale_one W,
        tensorMap_scale, mul_one])
    rw [he, ← detCohomologyMap_comp_map, ← detCohomologyMap_comp_map, hW, scale_naturality,
      ← Category.assoc, detCohomologyMap_comp_map, Iso.self_symm_id, detCohomologyMap_refl_eq,
      Category.id_comp]
  have hs : (scaleIso O _ _ h').symm = scaleIso O _ _ h'' := Iso.ext rfl
  show weilPairingMap (scaleIso O _ _ h') (Iso.refl W) = _
  rw [weilPairingMap, hOW, hs, hO, Iso.refl_symm, detCohomologyMap_refl_eq,
    ← scale_one (detCohomology f (specBase ℂ) W),
    ← scale_one (detCohomology f (specBase ℂ) (structureModule (Total f (specBase ℂ)))),
    dualMap_scale, dualMap_scale, tensorMap_scale, tensorMap_scale, tensorMap_scale]
  simp only [mul_one]
  rfl

end Degree

end

end AlgebraicGeometry.WeilPairingSanity

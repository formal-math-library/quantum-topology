import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointTranslation
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The action of translations on normalised determinants over a point

For the curve `Spec k` the rational points `g` of `G` act on the trivial family over `Spec k` by
left translation. On the normalised determinant of a representation `V`, twisted by a free module of
rank `r`, the translation acts as multiplication by `det (g | V) ^ (-r)`.

## Main statements

* `ClassicalLanglands.Bun.normalisedDet_map_translate`.
* `ClassicalLanglands.Bun.normalisedDet_map_translate_eq`.
* `ClassicalLanglands.Bun.normalisedDet_map_translate_ne`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace WithConv ClassicalLanglands.CurveBridge
open scoped TensorProduct Kronecker

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k]

variable (k) in
/-- The structure module of the point. -/
abbrev pointModule : (pointCurve k).left.Modules :=
  Scheme.Modules.structureModule (pointCurve k).left

variable (k) in
/-- The structure module of the point has rank one. -/
theorem isLocallyFreeOfRank_pointModule :
    Scheme.Modules.IsLocallyFreeOfRank 1 (pointModule k) :=
  StatementNotions.isLocallyFreeOfRank_one fun _ =>
    ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩

variable {θ : (pointCurve k).left.Modules} {r : ℕ} (hθ : Scheme.Modules.IsLocallyFreeOfRank r θ)

include hθ in
/-- A locally free module on the point has a frame on the product. -/
theorem exists_pullbackFrame :
    ∃ o : Fin r → Γ((Scheme.Modules.pullback
      (pullback.fst (pointCurve k).hom (pointBase k).hom)).obj θ, ⊤), IsFrame _ o := by
  have : Subsingleton (pointCurve k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty (pointCurve k).left := inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨U, hy, e, he⟩ := exists_frame_fin hθ (Classical.arbitrary _)
  obtain rfl := eq_top_of_mem hy
  have := hθ.isVectorBundle.isQuasicoherent
  exact ⟨_, he.pullback (pullback.fst (pointCurve k).hom (pointBase k).hom)⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  (V : FDComod.{u, u} k H)

variable (θ) in
/-- A factorisation of the comparison of a translation passes to the twisted bundles. -/
theorem twistedBundleComparison_translate (g : WithConv (H →ₐ[k] k))
    {ψ : pointBundle V ⟶ pointBundle V}
    (hψ : associatedBundleMap V (translate g) =
      associatedBundleMap V (𝟙 (pointFamily k H)) ≫ ψ) :
    twistedBundleComparison V θ (translate g) =
      twistedBundleComparison V θ (𝟙 (pointFamily k H)) ≫
        Scheme.Modules.tensorMap ψ (𝟙 _) := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (Scheme.Modules.tensorMap · _) hψ).trans ?_
  refine Eq.trans ?_ (Scheme.Modules.tensorMap_comp _ _ _ _)
  exact congrArg (Scheme.Modules.tensorMap _) (Category.comp_id _).symm

include hθ in
/-- A translation acts on a frame of the twisted bundle by the Kronecker product of the matrix of
the bundle and the unit matrix. -/
theorem exists_twistedFrame {n : ℕ} {ψ : pointBundle V ⟶ pointBundle V}
    {e : Fin n → Γ(pointBundle V, ⊤)} (he : IsFrame (pointBundle V) e)
    {M : Matrix (Fin n) (Fin n) Γ((pointBase k).left, ⊤)}
    (hM : ∀ i, ψ.app ⊤ (e i) = ∑ j, DetCohomology.PointCurve.pullFunction (M j i) • e j) :
    ∃ (e' : Fin (n * r) → Γ(twistedBundle V θ (pointFamily k H), ⊤))
      (N : Matrix (Fin (n * r)) (Fin (n * r)) Γ((pointBase k).left, ⊤)),
      N.det = M.det ^ r ∧ IsFrame (twistedBundle V θ (pointFamily k H)) e' ∧
        ∀ i, (Scheme.Modules.tensorMap ψ (𝟙 _)).app ⊤ (e' i) =
          ∑ j, DetCohomology.PointCurve.pullFunction (N j i) • e' j := by
  obtain ⟨o, ho⟩ := exists_pullbackFrame hθ
  refine ⟨_, Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ (1 : Matrix (Fin r) (Fin r) _)),
    ?_, (IsFrame.tmul he ho).reindex finProdFinEquiv.symm, fun i => ?_⟩
  · rw [Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, _root_.mul_one,
      Fintype.card_fin]
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine (CurveBridge.tensorMap_app_tmul ψ (𝟙 _) _ _).trans ?_
  simp only [Equiv.symm_apply_apply, Function.comp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  show Scheme.Modules.tmul (ψ.app ⊤ (e i)) (o l) = _
  rw [hM, Scheme.Modules.tmul, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun j _ => (Scheme.Modules.smul_tmul_left _ _ _).trans ?_
  refine ((Finset.sum_eq_single l (fun m _ hm => ?_)
    fun h => absurd (Finset.mem_univ l) h).trans ?_).symm
  · rw [if_neg hm, mul_zero]
    exact (congrArg (· • Scheme.Modules.tmul (e j) (o m)) (show
      DetCohomology.PointCurve.pullFunction (0 : Γ((pointBase k).left, ⊤)) = 0 from
        map_zero (Scheme.Hom.app _ _).hom)).trans (zero_smul _ _)
  · rw [if_pos rfl, _root_.mul_one]
    rfl

variable (θ) in
/-- An automorphism of a framed twisted bundle after the comparison of the identity scales the
determinant of cohomology by its determinant. -/
theorem detCohomologyHom_comp_eq_scale
    {φ : (Scheme.Modules.pullback (totalMap (pointCurve k).hom (𝟙 (pointBase k)))).obj
      (twistedBundle V θ (pointFamily k H)) ⟶ twistedBundle V θ (pointFamily k H)} (hφ : IsIso φ)
    {n : ℕ} {e : Fin n → Γ(twistedBundle V θ (pointFamily k H), ⊤)}
    (he : IsFrame (twistedBundle V θ (pointFamily k H)) e)
    (Ψ : twistedBundle V θ (pointFamily k H) ⟶ twistedBundle V θ (pointFamily k H))
    (hΨ : IsIso Ψ) {M : Matrix (Fin n) (Fin n) Γ((pointBase k).left, ⊤)}
    (hM : ∀ i, Ψ.app ⊤ (e i) = ∑ j, DetCohomology.PointCurve.pullFunction (M j i) • e j)
    (hunit : IsUnit M.det) :
    detCohomologyHom (φ ≫ Ψ) = detCohomologyHom φ ≫ Scheme.Modules.scale _ M.det := by
  have : IsIso (φ ≫ Ψ) := IsIso.comp_isIso' hφ hΨ
  rw [detCohomologyHom_of_isIso (φ ≫ Ψ), detCohomologyHom_of_isIso φ]
  refine Eq.trans ?_ (congrArg (detCohomologyMap (asIso φ) ≫ ·)
    (DetCohomology.PointCurve.detCohomologyMap_eq_scale e he (asIso Ψ) M hM hunit))
  refine Eq.trans ?_ (DetCohomology.detCohomologyMap_comp (asIso φ) (asIso Ψ))
  have h : asIso (φ ≫ Ψ) = asIso φ ≪≫ asIso Ψ := Iso.ext (Eq.refl (φ ≫ Ψ))
  rw [h]

/-- A function on the point that has an inverse value is a unit. -/
theorem isUnit_of_mul_eq_one {c : k} {d : Γ((pointBase k).left, ⊤)}
    (h : c * (Scheme.ΓSpecIso (CommRingCat.of k)).hom d = 1) : IsUnit d := by
  have h' := (IsUnit.of_mul_eq_one_right c h).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) d) ▸ h'

include hθ in
/-- **Translations on `D(V_P ⊗ θ)`**: up to the comparison of the identity, the translation by `g`
is multiplication by `det (g | V) ^ (-r)`, for `θ` of rank `r`. -/
theorem exists_scale_detCohomologyModule (g : WithConv (H →ₐ[k] k)) :
    ∃ d : Γ((pointBase k).left, ⊤),
      LinearMap.det (pointOp V g) ^ r * (Scheme.ΓSpecIso (CommRingCat.of k)).hom d = 1 ∧
      (detCohomologyModule V θ).map (translate g) =
        (detCohomologyModule V θ).map (𝟙 (pointFamily k H)) ≫ Scheme.Modules.scale _ d := by
  obtain ⟨ψ, e, M, hψiso, hψ, heF, hM, hd⟩ := exists_matrix_translate V g
  obtain ⟨e', N, hN, he', hΨe⟩ := exists_twistedFrame hθ V heF hM
  obtain ⟨_, _, _, eq⟩ := (isPerfectTwist_point hθ.isVectorBundle).exists_detCohomologyModule_eq V
  refine ⟨N.det, ?_, ?_⟩
  · refine (congrArg (LinearMap.det (pointOp V g) ^ r * ·) ((congrArg _ hN).trans
      (map_pow (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom M.det r))).trans ?_
    exact (mul_pow _ _ _).symm.trans ((congrArg (· ^ r) hd).trans (one_pow r))
  rw [eq]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (congrArg detCohomologyHom (twistedBundleComparison_translate θ V g hψ)).trans
    (detCohomologyHom_comp_eq_scale θ V
      (isIso_twistedBundleComparison V θ (𝟙 (pointFamily k H))) he' _
      (Scheme.Modules.tensorMap_isIso ψ _ hψiso inferInstance) hΨe
      (hN ▸ (isUnit_of_mul_eq_one hd).pow r))

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
include hθ in
/-- The fixed line is invertible. -/
theorem isInvertible_trivialDet :
    (trivialDet (pointCurve k) V (perfectTwist θ)).IsInvertible := by
  rw [(isPerfectTwist_point hθ.isVectorBundle).perfectTwist_eq]
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  have := subsingleton_total (k := k) T
  have : Nonempty (DetCohomology.Total (pointCurve k).hom T) :=
    ⟨pullback.lift (𝟙 (Spec (CommRingCat.of k))) (𝟙 _) rfl (Classical.arbitrary (PrimeSpectrum k))⟩
  have hfree : Scheme.Modules.IsVectorBundle (X := DetCohomology.Total (pointCurve k).hom T)
      (SheafOfModules.free (ULift.{u} (Fin (Module.finrank k V)))) :=
    Scheme.Modules.IsLocallyFreeOfRank.isVectorBundle (n := Module.finrank k V)
      ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin _))).localGeneratorsData,
        inferInstance, fun _ => ⟨Equiv.ulift⟩⟩
  exact DetCohomology.isInvertible_detCohomology (DetCohomology.PointCurve.exists_resolution (T := T)
    (hfree.tensorObj (hθ.isVectorBundle.pullback
      (pullback.fst (pointCurve k).hom (𝟙 (Spec (CommRingCat.of k)))))))

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
include hθ in
/-- Over the point the determinant of cohomology is invertible. -/
theorem isInvertible_detCohomologyModule_point
    (P : Bun (pointCurve k) ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    ((detCohomologyModule V θ).obj P).IsInvertible := by
  have h := isPerfectTwist_point hθ.isVectorBundle
  rw [h.detCohomologyModule_obj]
  exact DetCohomology.isInvertible_detCohomology (h.isBundleFamily V P).exists_resolution

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
include hθ in
/-- Over the point the normalised determinant is invertible. -/
theorem isInvertible_normalisedDet_point
    (P : Bun (pointCurve k) ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    ((normalisedDet V θ).obj P).IsInvertible :=
  (isInvertible_detCohomologyModule_point hθ V P).tensorObj
    ((isInvertible_trivialDet hθ V).dual.pullback P.base.hom)

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
/-- A function is determined by its action on a framed line. -/
theorem scale_injective {Y : Scheme.{u}} {N : Y.Modules} {J : Type} [Fintype J] [Unique J]
    {e : J → Γ(N, ⊤)} (he : IsFrame N e) : Function.Injective (Scheme.Modules.scale N) :=
  fun c d h => by
  have h' := congrArg (fun φ : N ⟶ N => φ.app ⊤ (e default)) h
  rw [Scheme.Modules.scale_app, Scheme.Modules.scale_app] at h'
  refine congrFun ((he ⊤ le_rfl).1 (a₁ := fun _ => c) (a₂ := fun _ => d) ?_) (default : J)
  simp only [frameMap, Fintype.sum_unique]
  have hr : ∀ c : Γ(Y, ⊤), Scheme.Modules.resRing (le_refl (⊤ : Y.Opens)) c = c := fun c =>
    ConcreteCategory.congr_hom (Y.presheaf.map_id _) c
  rw [show N.presheaf.map (homOfLE (le_refl (⊤ : Y.Opens))).op (e default) = e default from
    Scheme.Modules.res_self _]
  exact (congrArg (· • e default) (hr c).symm).trans (h'.trans (congrArg (· • e default) (hr d)))

omit [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom] in
/-- A function acting as the identity on a framed line is one. -/
theorem eq_one_of_scale_eq_id {Y : Scheme.{u}} {N : Y.Modules} {J : Type} [Fintype J] [Unique J]
    {e : J → Γ(N, ⊤)} (he : IsFrame N e) {d : Γ(Y, ⊤)}
    (h : Scheme.Modules.scale N d = 𝟙 N) : d = 1 :=
  scale_injective he (h.trans (Scheme.Modules.scale_one N).symm)

include hθ in
/-- **Translations on the normalised determinant**: for a twist of rank `r`, the translation by `g`
is multiplication by `det (g | V) ^ (-r)`. -/
theorem normalisedDet_map_translate (g : WithConv (H →ₐ[k] k)) {c : k}
    (hc : LinearMap.det (pointOp V g) ^ r * c = 1) :
    (normalisedDet V θ).map (translate g) =
      (normalisedDet V θ).map (𝟙 (pointFamily k H)) ≫
        Scheme.Modules.scale _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  obtain ⟨d, hd, e⟩ := exists_scale_detCohomologyModule hθ V g
  obtain rfl : c = (Scheme.ΓSpecIso (CommRingCat.of k)).hom d :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hc) (hc.trans hd.symm)
  refine Eq.trans ?_ (congrArg (fun d => (normalisedDet V θ).map (𝟙 (pointFamily k H)) ≫
    Scheme.Modules.scale _ d) (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) d).symm)
  let A := (detCohomologyModule V θ).obj (pointFamily k H)
  let K := (StackModule.const (Bun.toBase (C := pointCurve k)
    (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (Scheme.Modules.dual (trivialDet (pointCurve k) V (perfectTwist θ)))).obj (pointFamily k H)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (Scheme.Modules.tensorMap · _) e).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Scheme.Modules.tensorMap_scale A K d 1).trans
    (congrArg (Scheme.Modules.scale (Scheme.Modules.tensorObj A K)) (mul_one d))))
  refine Eq.trans ?_ (Scheme.Modules.tensorMap_comp _ _ _ _)
  refine congrArg (Scheme.Modules.tensorMap _) ?_
  rw [Scheme.Modules.scale_one]
  exact (Category.comp_id _).symm

include hθ in
/-- The translation by `g` acts on the normalised determinant by one scalar only. -/
theorem normalisedDet_map_translate_iff (g : WithConv (H →ₐ[k] k)) {c : k} :
    (normalisedDet V θ).map (translate g) =
      (normalisedDet V θ).map (𝟙 (pointFamily k H)) ≫
        Scheme.Modules.scale _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) ↔
      LinearMap.det (pointOp V g) ^ r * c = 1 := by
  refine ⟨fun h => ?_, normalisedDet_map_translate hθ V g⟩
  obtain ⟨d, hd, -⟩ := exists_scale_detCohomologyModule hθ V g
  have h₁ := normalisedDet_map_translate hθ V g hd
  have hN := isInvertible_normalisedDet_point hθ V (pointFamily k H)
  have : Subsingleton (Bun.toBase.obj (pointFamily k H)).left :=
    inferInstanceAs (Subsingleton (pointBase k).left)
  have : Nonempty (Bun.toBase.obj (pointFamily k H)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨U, hy, κ, hκ⟩ := hN.exists_frame (Classical.arbitrary _)
  obtain rfl := eq_top_of_mem hy
  have h₂ := (@cancel_epi _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _
    ((normalisedDet V θ).isIso_map _)) _ _).1 (h.symm.trans h₁)
  have h₃ := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom (scale_injective hκ h₂)
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h₃
  rw [h₃, hd]

/-- A translation of determinant one fixes the normalised determinant, and no other does. -/
theorem normalisedDet_map_translate_eq_iff (g : WithConv (H →ₐ[k] k)) :
    (normalisedDet V (pointModule k)).map (translate g) =
      (normalisedDet V (pointModule k)).map (𝟙 (pointFamily k H)) ↔
      LinearMap.det (pointOp V g) = 1 := by
  have h := normalisedDet_map_translate_iff (isLocallyFreeOfRank_pointModule k) V g (c := 1)
  rw [pow_one, _root_.mul_one] at h
  refine Iff.trans (Eq.congr_right ?_) h
  refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_)
  exact (Scheme.Modules.scale_one _).symm.trans (congrArg (Scheme.Modules.scale _)
    (map_one (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).symm)

/-- A translation of determinant one fixes the normalised determinant. -/
theorem normalisedDet_map_translate_eq (g : WithConv (H →ₐ[k] k))
    (h : LinearMap.det (pointOp V g) = 1) :
    (normalisedDet V (pointModule k)).map (translate g) =
      (normalisedDet V (pointModule k)).map (𝟙 (pointFamily k H)) :=
  (normalisedDet_map_translate_eq_iff V g).2 h

/-- A translation of determinant other than one moves the normalised determinant. -/
theorem normalisedDet_map_translate_ne (g : WithConv (H →ₐ[k] k))
    (h : LinearMap.det (pointOp V g) ≠ 1) :
    (normalisedDet V (pointModule k)).map (translate g) ≠
      (normalisedDet V (pointModule k)).map (𝟙 (pointFamily k H)) :=
  fun e => h ((normalisedDet_map_translate_eq_iff V g).1 e)

end ClassicalLanglands.Bun

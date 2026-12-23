import Canon.Lemmas.ClassicalLanglands.Picard.Functor.FibreDegree
import Canon.Lemmas.ClassicalLanglands.Picard.GroupScheme.Proper
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.ChartGlue
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupClasses
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointClasses

/-!
# The map of a curve to its Jacobian

Let `P` represent `Pic⁰` of a pointed curve `(X, x)` over an algebraically closed field. On each
chart the difference of the tautological point and `x` is a class of degree zero, and these agree
on the overlap, so they give a morphism `f : X ⟶ P` whose value at a rational point `y` is the
class of `y - x`. It is the only morphism with these values, and it sends `x` to the neutral
point.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_pointMap`.
* `ClassicalLanglands.Picard.TwoChartCover.nonempty_tensor_idealModule_iso_iff`.
* `ClassicalLanglands.Picard.TwoChartCover.eq_of_forall_point_comp_eq`,
  `point_comp_eq_one`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCover

open TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {P : Over (Spec (CommRingCat.of k))}
  (r : (picardDegreeFunctor x 0).RepresentableBy P)

/-- The ideal sheaf of a rational point has the inverse class of the point. -/
theorem exists_bundleClass_idealModule (y : specOver k k ⟶ X) :
    ∃ hL : (Scheme.Modules.idealModule (lift y (𝟙 _)).left).IsInvertible,
      C.bundleClass ⟨_, hL⟩ =
        (BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint y))⁻¹ := by
  unfold rationalPoint
  split_ifs with h
  · exact C.exists_bundleClass_idealModule₁ h
  · exact C.exists_bundleClass_idealModule₀ (C.le_preimage₀ y h)

/-- The difference of a family of points and a rational one, restricted along a map of
algebras. -/
theorem baseChange_ofPoint_div {R : Type u} [CommRing R] [Algebra k R] (R' : Type u) [CommRing R']
    [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    (p : (C.toTwoChartCurve.A₁ →ₐ[k] R) ⊕ (C.toTwoChartCurve.A₀ →ₐ[k] R))
    (c : C.toTwoChartCurve.BundleClass k) :
    BundleClass.baseChange R' (BundleClass.ofPoint C.toTwoChartCurve p /
        BundleClass.baseChange R c) =
      BundleClass.ofPoint C.toTwoChartCurve (p.map (IsScalarTower.toAlgHom k R R').comp
        (IsScalarTower.toAlgHom k R R').comp) / BundleClass.baseChange R' c := by
  rw [map_div, BundleClass.baseChange_ofPoint R', BundleClass.baseChange_baseChange]

/-- A morphism given on an affine scheme by a family of differences is given by their restrictions
at points of that scheme. -/
theorem homEquiv_specOverMap_comp {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') {g : specOver k R ⟶ P}
    {p : (C.toTwoChartCurve.A₁ →ₐ[k] R) ⊕ (C.toTwoChartCurve.A₀ →ₐ[k] R)}
    {c : C.toTwoChartCurve.BundleClass k}
    (hg : (r.homEquiv g).1 = C.classAt x (BundleClass.ofPoint C.toTwoChartCurve p /
      BundleClass.baseChange R c)) :
    (r.homEquiv (specOverMap φ ≫ g)).1 = C.classAt x
      (BundleClass.ofPoint C.toTwoChartCurve (p.map φ.comp φ.comp) /
        BundleClass.baseChange R' c) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  rw [r.homEquiv_comp]
  change (rigidifiedPicard x).map (specOverMap φ).op (r.homEquiv g).1 = _
  rw [hg, show φ = IsScalarTower.toAlgHom k R R' from AlgHom.ext fun _ ↦ rfl, C.map_classAt,
    C.baseChange_ofPoint_div]

/-- **The map of the curve to its Jacobian**: its value at a rational point `y` is the class of
`y - x`. -/
theorem exists_pointMap :
    ∃ f : X ⟶ P, ∀ y : specOver k k ⟶ X, C.classAt x
      (BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint y) /
        BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint (toUnit _ ≫ x))) =
      (r.homEquiv (y ≫ f)).1 := by
  let C₂ := C.toTwoChartCurve
  let c := BundleClass.ofPoint C₂ (C.rationalPoint (toUnit _ ≫ x))
  let a₁ := BundleClass.ofPoint C₂ (.inl (AlgHom.id k C₂.A₁)) / BundleClass.baseChange C₂.A₁ c
  let a₀ := BundleClass.ofPoint C₂ (.inr (AlgHom.id k C₂.A₀)) / BundleClass.baseChange C₂.A₀ c
  have := C₂.finiteType₀
  have := C₂.finiteType₁
  have h₁ : ∃ g : specOver k C₂.A₁ ⟶ P, (r.homEquiv g).1 = C.classAt x a₁ :=
    ⟨r.homEquiv.symm ⟨C.classAt x a₁, (C.classAt_mem_iff x a₁ 0).2 fun K _ _ _ _ ↦
      BundleClass.euler_baseChange_ofPoint_div _ _ K⟩,
      congrArg Subtype.val (r.homEquiv.apply_symm_apply _)⟩
  have h₀ : ∃ g : specOver k C₂.A₀ ⟶ P, (r.homEquiv g).1 = C.classAt x a₀ :=
    ⟨r.homEquiv.symm ⟨C.classAt x a₀, (C.classAt_mem_iff x a₀ 0).2 fun K _ _ _ _ ↦
      BundleClass.euler_baseChange_ofPoint_div _ _ K⟩,
      congrArg Subtype.val (r.homEquiv.apply_symm_apply _)⟩
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₀, hg₀⟩ := h₀
  have hglue : specOverMap C₂.i₀ ≫ g₀ = specOverMap C₂.i₁ ≫ g₁ := by
    refine r.homEquiv.injective (Subtype.ext ?_)
    rw [C.homEquiv_specOverMap_comp x r C₂.i₀ hg₀, C.homEquiv_specOverMap_comp x r C₂.i₁ hg₁]
    exact congrArg (fun b ↦ C.classAt x (b / _)) (BundleClass.ofPoint_overlap (AlgHom.id k C₂.A))
  obtain ⟨f, ⟨hf₀, hf₁⟩, -⟩ := C.existsUnique_hom g₀ g₁ hglue
  refine ⟨f, fun y ↦ ?_⟩
  by_cases h : ⊤ ≤ y.left ⁻¹ᵁ C.U₁
  · rw [rationalPoint, dif_pos h]
    refine Eq.trans ?_ (congrArg (fun z ↦ (r.homEquiv z).1)
      ((congrArg (_ ≫ ·) hf₁.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (C.specOverMap_pointHom_incl₁ y h)))))
    refine Eq.trans ?_ (C.homEquiv_specOverMap_comp x r _ hg₁).symm
    exact congrArg (fun b ↦ C.classAt x (_ / b)) (C.baseChange_self c).symm
  · rw [rationalPoint, dif_neg h]
    refine Eq.trans ?_ (congrArg (fun z ↦ (r.homEquiv z).1)
      ((congrArg (_ ≫ ·) hf₀.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (C.specOverMap_pointHom_incl₀ y (C.le_preimage₀ y h))))))
    refine Eq.trans ?_ (C.homEquiv_specOverMap_comp x r _ hg₀).symm
    exact congrArg (fun b ↦ C.classAt x (_ / b)) (C.baseChange_self c).symm

variable {f : X ⟶ P} (hf : ∀ y : specOver k k ⟶ X, C.classAt x
    (BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint y) /
      BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint (toUnit _ ≫ x))) =
    (r.homEquiv (y ≫ f)).1)

include hf

/-- The map sends the base point to the neutral point, on points with values in `k`. -/
theorem toUnit_point_comp_eq_one {T : Over (Spec (CommRingCat.of k))} (hT : T = specOver k k) :
    letI := jacobianGrpObj C x r
    (toUnit T ≫ x) ≫ f = 1 := by
  subst hT
  refine r.homEquiv.injective (Subtype.ext ?_)
  rw [← hf, div_self', classAt_one]
  exact (homEquiv_one C x r _).symm

/-- The map sends the base point to the neutral point. -/
theorem point_comp_eq_one :
    letI := jacobianGrpObj C x r
    x ≫ f = η[P] := by
  let := jacobianGrpObj C x r
  have h := C.toUnit_point_comp_eq_one x r hf
    (T := 𝟙_ (Over (Spec (CommRingCat.of k)))) (congrArg Over.mk (Spec.map_id _).symm)
  rwa [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, Hom.one_def,
    toUnit_unique (toUnit _) (𝟙 _), Category.id_comp] at h

variable {U : RigidifiedLineBundle x P} (hU : (r.homEquiv (𝟙 P)).1 = Quotient.mk'' U)

include hU

/-- A point of the Jacobian is the value at `y` exactly when the bundle there, tensored with the
ideal of `y`, is the ideal of `x`. -/
theorem nonempty_tensor_idealModule_iso_iff {T : Over (Spec (CommRingCat.of k))}
    (hT : T = specOver k k) (y : T ⟶ X) (a : T ⟶ P) :
    Nonempty (Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj U.bundle.1)
        (Scheme.Modules.idealModule (lift y (𝟙 T)).left) ≅
      Scheme.Modules.idealModule (lift (toUnit T ≫ x) (𝟙 T)).left) ↔ a = y ≫ f := by
  subst hT
  obtain ⟨hy, hcy⟩ := C.exists_bundleClass_idealModule y
  obtain ⟨hx, hcx⟩ := C.exists_bundleClass_idealModule (toUnit _ ≫ x)
  have ha : C.classAt x (C.bundleClass (U.pullback a).bundle) = (r.homEquiv a).1 := by
    rw [classAt_bundleClass, classOf_bundle, homEquiv_eq_mk_pullback x r hU]
  have hI : ((U.pullback a).bundle.1.tensorObj
      (Scheme.Modules.idealModule (lift y (𝟙 _)).left)).IsInvertible :=
    (U.pullback a).bundle.2.tensorObj hy
  refine (C.bundleClass_eq_iff ⟨_, hI⟩ ⟨_, hx⟩).symm.trans ?_
  rw [C.bundleClass_tensorObj (U.pullback a).bundle ⟨_, hy⟩, hcy, hcx, ← div_eq_mul_inv,
    div_eq_iff_eq_mul, ← div_eq_inv_mul, ← (C.classAt_injective x).eq_iff, ha, hf]
  exact ⟨fun e ↦ r.homEquiv.injective (Subtype.ext e), fun e ↦ e ▸ rfl⟩

/-- Morphisms with the values of the map at rational points are the map. -/
theorem eq_of_forall_point_comp_eq [LocallyOfFiniteType P.hom] (f' : X ⟶ P)
    (h : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      Nonempty (Scheme.Modules.tensorObj
          ((Scheme.Modules.pullback (X ◁ (y ≫ f')).left).obj U.bundle.1)
          (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
        Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left)) :
    f' = f := by
  let := jacobianGrpObj C x r
  have := isSeparated_of_grpObj P
  have hirr : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : LocallyOfFiniteType (f'.left ≫ P.hom) := by rw [Over.w f']; infer_instance
  refine Over.OverMorphism.ext (ext_of_apply_eq P.hom Set.univ isClosed_univ.isLocallyClosed dense_univ
    (fun p _ hp ↦ ?_) ((Over.w f').trans (Over.w f).symm))
  obtain ⟨q, hq⟩ := (pointEquivClosedPoint X.hom).surjective ⟨p, hp⟩
  let y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X := Over.homMk q.1 q.2
  have hy : y ≫ f' = y ≫ f := by
    refine (C.nonempty_tensor_idealModule_iso_iff x r hf hU (T := 𝟙_ _)
      (congrArg Over.mk (Spec.map_id _).symm) y (y ≫ f')).1 ?_
    rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    exact h y
  obtain rfl : q.1 (IsLocalRing.closedPoint k) = p := congrArg Subtype.val hq
  exact congrArg (fun φ ↦ φ.left (IsLocalRing.closedPoint k)) hy

/-- The value of the map at a rational point `y` is the class of `𝒪(y - x)`. -/
theorem nonempty_tensor_idealModule_iso
    (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    Nonempty (Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback (X ◁ (y ≫ f)).left).obj U.bundle.1)
        (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
      Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left) := by
  have h := (C.nonempty_tensor_idealModule_iso_iff x r hf hU (T := 𝟙_ _)
    (congrArg Over.mk (Spec.map_id _).symm) y (y ≫ f)).2 rfl
  rwa [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp] at h

end ClassicalLanglands.Picard.TwoChartCover

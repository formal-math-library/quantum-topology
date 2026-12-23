import Canon.Lemmas.ComplementaryLemmas.GmWeights.Coordinate
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.BaseChange
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.Weight
import Canon.Lemmas.GroupScheme.MultiplicativeGroupField
import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.CoordinateLift

/-!
# The points of the multiplicative group

The points of the multiplicative group are the invertible functions, also after a base change. Over
a finite field in which `ℓ` is not zero, its rational Tate module is pure of weight `-2` and of no
other weight.

## Main definitions and results

* `ComplementaryLemmas.GroupDevissage.UnitPoints`, `ComplementaryLemmas.GroupDevissage.gmPoints`.
* `ComplementaryLemmas.GroupDevissage.UnitPoints.exists_isPureOfWeight_iff`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry
open ComparisonTheorems.GeometricCanonicalBasis (exists_tateModule_addOrderOf)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open StatementNotions.EtaleCohomology (laurentPolynomial_ringHom_ext)
open scoped LaurentPolynomial Obj

noncomputable section

namespace ComplementaryLemmas.GroupDevissage

/-- An isomorphism of a commutative group scheme with the multiplicative group: its points are the
invertible functions. -/
structure UnitPoints {S : Scheme.{u}} (P : CommGrp (Over S)) where
  /-- The function of a point. -/
  equiv (U : Over S) : (U ⟶ P.X) ≃* Γ(U.left, ⊤)ˣ
  equiv_comp {U V : Over S} (f : V ⟶ U) (x : U ⟶ P.X) :
    (equiv V (f ≫ x) : Γ(V.left, ⊤)) = f.left.appTop (equiv U x : Γ(U.left, ⊤))

section Multiplicative

variable (k : Type u) [Field k]

/-- Inverse image of the coordinate under a composite. -/
theorem appTop_comp_gmCoordinate {U V : Over (Spec (.of k))} (f : V ⟶ U)
    (x : U ⟶ multiplicativeGroup k) : (f ≫ x).left.appTop (gmCoordinate k 1) =
      f.left.appTop (x.left.appTop (gmCoordinate k 1)) :=
  congrArg (fun g => g (gmCoordinate k 1)) (Scheme.Hom.comp_appTop f.left x.left)

/-- The coordinate of a point of the multiplicative group. -/
def gmValue (U : Over (Spec (.of k))) : (U ⟶ multiplicativeGroup k) →* Γ(U.left, ⊤) where
  toFun x := x.left.appTop (gmCoordinate k 1)
  map_one' := by
    rw [Hom.one_def]
    refine (appTop_comp_gmCoordinate k _ _).trans ?_
    rw [appTop_one_gmCoordinate, map_one]
  map_mul' x y := by
    rw [Hom.mul_def]
    refine (appTop_comp_gmCoordinate k _ _).trans ?_
    rw [appTop_mul_gmCoordinate, map_mul, ← appTop_comp_gmCoordinate, ← appTop_comp_gmCoordinate,
      lift_fst, lift_snd]

/-- A point is determined by its coordinate. -/
theorem gmValue_injective (U : Over (Spec (.of k))) : Function.Injective (gmValue k U) := by
  intro x y h
  have : IsAffine (multiplicativeGroup k).left := inferInstanceAs (IsAffine (Spec _))
  have hc (z : U ⟶ multiplicativeGroup k) : CommRingCat.ofHom (algebraMap k k[T;T⁻¹]) ≫
      (Scheme.ΓSpecIso _).inv ≫ z.left.appTop = (Scheme.ΓSpecIso _).inv ≫ U.hom.appTop :=
    (Scheme.ΓSpecIso_inv_naturality_assoc _ z.left.appTop).trans
      (congrArg ((Scheme.ΓSpecIso _).inv ≫ ·)
        ((Scheme.Hom.comp_appTop z.left _).symm.trans (congrArg Scheme.Hom.appTop (Over.w z))))
  exact Over.OverMorphism.ext (ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso _).inv).1
    (CommRingCat.hom_ext (laurentPolynomial_ringHom_ext
      (fun r => congrArg (fun g => g r) ((hc x).trans (hc y).symm)) h))))

/-- Every invertible function is the coordinate of a point. -/
theorem exists_gmValue_eq {U : Over (Spec (.of k))} (u : Γ(U.left, ⊤)ˣ) :
    ∃ x, gmValue k U x = u := by
  let s : k →+* Γ(U.left, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ U.hom.appTop).hom
  let φ : k[T;T⁻¹] →+* Γ(U.left, ⊤) := LaurentPolynomial.eval₂ s u
  refine ⟨Over.homMk (U.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ?_, ?_⟩
  · have hφ : CommRingCat.ofHom (algebraMap k k[T;T⁻¹]) ≫ CommRingCat.ofHom φ =
        (Scheme.ΓSpecIso (.of k)).inv ≫ U.hom.appTop :=
      CommRingCat.hom_ext (RingHom.ext (LaurentPolynomial.eval₂_C s u))
    refine (Category.assoc _ _ _).trans ((congrArg (U.left.toSpecΓ ≫ ·)
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map hφ))).trans ?_)
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  · refine (congrArg (fun g => g (gmCoordinate k 1)) (Scheme.Hom.comp_appTop U.left.toSpecΓ
      (Spec.map (CommRingCat.ofHom φ)))).trans ?_
    refine (congrArg U.left.toSpecΓ.appTop (appTop_specMap (CommRingCat.ofHom φ) (.T 1))).trans ?_
    rw [Scheme.toSpecΓ_appTop]
    refine (Iso.inv_hom_id_apply _ _).trans ((LaurentPolynomial.eval₂_T _ _ 1).trans ?_)
    rw [zpow_one]

/-- The points of the multiplicative group are the invertible functions. -/
def gmPoints : UnitPoints (.mk (multiplicativeGroup k)) where
  equiv U := .ofBijective (gmValue k U).toHomUnits
    ⟨fun _ _ h => gmValue_injective k U (congrArg Units.val h), fun u =>
      (exists_gmValue_eq k u).imp fun _ h => Units.ext h⟩
  equiv_comp := appTop_comp_gmCoordinate k

/-- The multiplication by `N` is the power map. -/
theorem id_pow_eq (N : ℕ) :
    𝟙 (multiplicativeGroup k) ^ N = (GroupScheme.multiplicativeGroupPow k N).hom.hom := by
  have h₁ : gmValue k _ (𝟙 (multiplicativeGroup k)) = gmCoordinate k 1 :=
    congrArg (fun g => g (gmCoordinate k 1)) Scheme.Hom.id_appTop
  have h₂ : GroupScheme.powBialgHom k N (.T 1) = .T 1 ^ N := by
    rw [GroupScheme.powBialgHom_T, LaurentPolynomial.T_pow]
  have h₃ := (appTop_specMap (CommRingCat.ofHom (GroupScheme.powBialgHom k N :
    k[T;T⁻¹] →+* k[T;T⁻¹])) (.T 1)).trans
      ((congrArg (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv h₂).trans (map_pow _ _ _))
  exact gmValue_injective k _ ((map_pow _ _ _).trans ((congrArg (· ^ N) h₁).trans h₃.symm))

/-- The multiplicative group is geometrically connected. -/
theorem geometricallyConnected_multiplicativeGroup :
    GeometricallyConnected (multiplicativeGroup k).hom := by
  change GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  rw [GeometricallyConnected.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let r : L[T;T⁻¹] ≃+* TensorProduct k k[T;T⁻¹] L :=
    (AddMonoidAlgebra.scalarTensorEquiv k L (M := ℤ)).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm k L k[T;T⁻¹]).toRingEquiv
  let e : _ ≅ Spec (.of L[T;T⁻¹]) :=
    pullbackSpecIso k k[T;T⁻¹] L ≪≫ Scheme.Spec.mapIso r.toCommRingCatIso.op
  have : ConnectedSpace (Spec (.of L[T;T⁻¹])) := inferInstance
  exact (Scheme.homeoOfIso e.symm).surjective.connectedSpace (Scheme.homeoOfIso e.symm).continuous

end Multiplicative

namespace UnitPoints

/-- The points of a base change. -/
def pullback {S T : Scheme.{u}} {P : CommGrp (Over S)} (χ : UnitPoints P) (f : T ⟶ S) :
    UnitPoints ((Over.pullback f).mapCommGrp.obj P) where
  equiv U := (pullbackPoints P f U).symm.trans (χ.equiv ((Over.map f).obj U))
  equiv_comp g x := (congrArg (fun y => (χ.equiv _ y).1)
    ((Over.mapPullbackAdj f).homEquiv_naturality_left_symm g x)).trans (χ.equiv_comp _ _)

variable {F : Type u} [Field F] {P : CommGrp (Over (Spec (.of F)))} (χ : UnitPoints P)
  (K : Type u) [Field K] [Algebra F K]

variable (F) in
/-- The value of a function at a point with values in `K`. -/
def value : Γ(((algSpec (.of F)).obj (op (CommAlgCat.of F K))).left, ⊤) ≃+* K :=
  (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv

theorem value_map (σ : K ≃ₐ[F] K)
    (f : Γ(((algSpec (.of F)).obj (op (CommAlgCat.of F K))).left, ⊤)) :
    value F K (((algSpec (.of F)).map (CommAlgCat.ofHom (σ : K →ₐ[F] K)).op).left.appTop f) =
      σ (value F K f) :=
  congrArg (fun g => g f) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (σ : K →+* K)))

/-- The points with values in a field are its units. -/
def units : GroupScheme.Points P.X K ≃+ Additive Kˣ :=
  MulEquiv.toAdditive ((χ.equiv _).trans (Units.mapEquiv (value F K)))

theorem units_smul (σ : K ≃ₐ[F] K) (x : GroupScheme.Points P.X K) :
    ((χ.units K (σ • x)).toMul : K) = σ (χ.units K x).toMul :=
  (congrArg (value F K) (χ.equiv_comp _ _)).trans (value_map K σ _)

include χ in
/-- Over a finite field the rational Tate module is pure of weight `-2`, and of no other weight. -/
theorem exists_isPureOfWeight_iff [Fintype F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) (w : ℤ) :
    (∃ _ : FiniteDimensional ℚ_[ℓ] (GroupScheme.rationalTateModule P.X ℓ),
      (GroupScheme.rationalTateModuleGaloisRep P.X ℓ).IsPureOfWeight w) ↔ w = -2 := by
  have : PerfectField (SeparableClosure F) := Algebra.IsAlgebraic.perfectField F
  have : NeZero (ℓ : SeparableClosure F) :=
    ⟨by rw [← map_natCast (algebraMap F _)]; exact (map_ne_zero _).2 hℓ⟩
  have := finite_tateModule_of_injective ℓ (SeparableClosure F)
    (χ.units (SeparableClosure F)).toAddMonoidHom (χ.units _).injective
  have hf : FiniteDimensional ℚ_[ℓ] (GroupScheme.rationalTateModule P.X ℓ) := inferInstance
  have h₂ := isPureOfWeight_of_frobenius P.X ℓ fun x => (χ.units _).injective (Units.ext
    ((χ.units_smul _ _ x).trans (by
      rw [map_nsmul]
      rfl)))
  obtain ⟨y, hy⟩ := exists_tateModule_addOrderOf (ℓ := ℓ) (SeparableClosure F)
  have := nontrivial_of_addOrderOf ℓ (y := AddCommGroup.tateModuleLinearMap
    (χ.units (SeparableClosure F)).symm.toAddMonoidHom ℓ y) fun n =>
      (addOrderOf_injective _ (χ.units _).symm.injective _).trans (hy n)
  exact ⟨fun ⟨_, h⟩ => eq_of_isPureOfWeight h h₂, fun h => ⟨hf, h ▸ h₂⟩⟩

end UnitPoints

end ComplementaryLemmas.GroupDevissage

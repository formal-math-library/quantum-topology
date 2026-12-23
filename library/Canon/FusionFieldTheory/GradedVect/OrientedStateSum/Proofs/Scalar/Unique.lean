/-
A field theory has exactly one scalar at a closed manifold.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.Components
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence

/-!
# The scalar at a closed manifold

The transformations of the identity functor of finite-dimensional vector spaces are the scalars,
one each, and every loop at the unit is the loop of one of them. So a field theory has exactly one
scalar at a closed bordism, and this is a multiplicative function of closed oriented 3-manifolds.

## Main results

* `FusionFieldTheory.existsUnique_isScalarValue`: the scalar at a cell with unit faces.
* `FusionFieldTheory.hasUnitFaces_of_isClosedOrientedManifold`: closed manifolds have unit faces.
* `FusionFieldTheory.exists_closedValues`: the function of manifolds.
-/

open CategoryTheory Opposite Simplicial Bundle Set HigherBord HigherCat TensorCat
  MonoidalCategory HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

universe w

section Vect

variable {k : Type} [Field k]

/-- Different scalars act differently on finite-dimensional vector spaces. -/
theorem scalar_vect_injective : Function.Injective
    (TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k))) := by
  intro z z' h
  have h1 : z • 𝟙 (𝟙_ (FGModuleCat k)) = z' • 𝟙 (𝟙_ (FGModuleCat k)) :=
    congrArg (fun η => η.1.app (𝟙_ (FGModuleCat k))) h
  exact fgModuleCat_unit_end.1 ((Algebra.algebraMap_eq_smul_one z).trans
    (Eq.trans h1 (Algebra.algebraMap_eq_smul_one z').symm))

/-- Every transformation of the identity functor of finite-dimensional vector spaces is a
scalar. -/
theorem scalar_vect_surjective : Function.Surjective
    (TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k))) := by
  intro η
  obtain ⟨z, hz⟩ : ∃ z : k, η.1.app (𝟙_ (FGModuleCat k)) = z • 𝟙 (𝟙_ (FGModuleCat k)) :=
    (fgModuleCat_unit_end.2 (η.1.app (𝟙_ (FGModuleCat k)))).imp fun r hr =>
      hr.symm.trans (Algebra.algebraMap_eq_smul_one r)
  refine ⟨z, Eq.symm (BimoduleFunctor.hom_ext (NatTrans.ext (funext fun V => ?_)))⟩
  exact FiniteModules.eq_of_natural_of_unit (Φ := 𝟭 (FGModuleCat k)) (Ψ := 𝟭 (FGModuleCat k))
    ⟨inferInstance, inferInstance, inferInstance⟩ (fun V => η.1.app V) (fun V => z • 𝟙 V)
    (fun f => η.1.naturality f) (fun f => by
      change f ≫ (z • 𝟙 _) = (z • 𝟙 _) ≫ f
      rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]) hz V

end Vect

/-- Points of equal pointed spaces are equivalent when their images are. -/
theorem isEquivalentObj_iff_of_sigma_eq {T : NUpleSimplicialSpace.{w} 0} {b : T.Obj}
    {W : NUpleSimplicialSpace.{w} 0} {i : W.Obj}
    (h : (⟨T, b⟩ : Σ V : NUpleSimplicialSpace.{w} 0, V.Obj) = ⟨W, i⟩)
    {ℓ ℓ' : T.Obj} {y y' : W.Obj} (hℓ : HEq ℓ y) (hℓ' : HEq ℓ' y') :
    IsEquivalentObj T ℓ ℓ' ↔ IsEquivalentObj W y y' := by
  cases h
  cases hℓ
  cases hℓ'
  exact Iff.rfl

variable {k : Type} [Field k] [PerfectField k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)

/-- The loops of different scalars lie in different path components. -/
theorem scalarLoop_injective {z z' : k}
    (h : IsEquivalentObj _ (scalarLoop P hP z) (scalarLoop P hP z')) : z = z' :=
  scalar_vect_injective (P.three_injective _ _ ((isEquivalentObj_iff_of_sigma_eq
    (sigma_scalarLoop P hP)
    (heq_scalarLoop P hP z) (heq_scalarLoop P hP z')).1 h))

/-- Every loop at the unit lies in the path component of the loop of a scalar. -/
theorem exists_isEquivalentObj_scalarLoop
    (ℓ : (iteratedLooping 3 (n := 0) (Functor.obj (D := NUpleSimplicialSpace.{0} (0 + 3)) A (1 : ℕ))
      (gammaBase (n := 0 + 3) A e (1 : ℕ))).Obj) :
    ∃ z : k, IsEquivalentObj _ (scalarLoop P hP z) ℓ := by
  have h := sigma_scalarLoop P hP
  have hT := congrArg (fun s : Σ V : NUpleSimplicialSpace.{0} 0, V.Obj => s.1.Obj) h
  obtain ⟨η, hη⟩ := P.three_surjective (cast hT ℓ)
  obtain ⟨z, rfl⟩ := scalar_vect_surjective η
  exact ⟨z, (isEquivalentObj_iff_of_sigma_eq h (heq_scalarLoop P hP z) (cast_heq hT ℓ).symm).2 hη⟩

include hP in
/-- **A theory has exactly one scalar** at a cell with unit faces. -/
theorem existsUnique_isScalarValue (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 3 (n := 0) F (zeroIndex 0)
      (((F.obj (1 : ℕ)).map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p)) :
    ∃! z : k, P.IsScalarValue Z p z := by
  obtain ⟨ℓ, hℓ⟩ := symmMonoidalFun.exists_isLoopValue (k := 3) Z _
    (fun m M => (P.monoidal.1.1 m).1.kanComplex_obj 0 M.unop)
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero e hp
  obtain ⟨z, hz⟩ := exists_isEquivalentObj_scalarLoop P hP ℓ
  have hzv := (symmMonoidalFun.isLoopValue_congr (k := 3) Z _ hz).2 hℓ
  refine ⟨z, (isScalarValue_iff_scalarLoop P hP Z p z).2 hzv, fun z' hz' => ?_⟩
  exact scalarLoop_injective P hP (symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 3)
    (fun m M => (P.monoidal.1.1 m).1.kanComplex_obj 0 M.unop)
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero
    ((isScalarValue_iff_scalarLoop P hP Z p z').1 hz') hzv)

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 3 E).TotalSpace}

/-- A closed oriented 3-manifold has unit faces. -/
theorem hasUnitFaces_of_isClosedOrientedManifold {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌}
    (hp : PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    closedCells.HasUnitFaces 3 (n := 0) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      (zeroIndex 0) ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p) := by
  obtain ⟨-, r, j, hj⟩ := hp
  refine closedCells.hasUnitFaces_of_haveSameFaces 3 _ (zeroIndex 0) _ _
    (PBordStrGamma.haveSameFaces_empty _ E 3 3 (zeroIndex 0) _ fun L ψ i _ hψ => ?_)
  have h := hj.reindex_eq_empty
    (fun a => ((ψ ≫ eqToHom (loopIndex_zeroIndex 3)) a).toOrderHom) i
    fun x y => congrArg ((eqToHom (loopIndex_zeroIndex 3)) i).toOrderHom (hψ x y)
  have e : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p) =
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        (ψ ≫ eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p := by
    rw [op_comp, Functor.map_comp]
    rfl
  exact (congrArg (fun t => t.1.2 0) e).trans h

include hP in
/-- **The function of closed manifolds of a theory.** One function of closed oriented
3-manifolds is the scalar at every bordism that is the manifold, and it is multiplicative under
disjoint union. -/
theorem exists_closedValues [CharZero k]
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj)
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) :
    ∃ value : BordismB.ClosedOrientedManifold 3 → k,
      (∀ (D : BordismB.ClosedOrientedManifold 3) [SecondCountableTopology D.carrier] p,
        PBordStrGamma.IsClosedOrientedManifold pr φ p (Manifold.OverHalfSpace 3 D.carrier)
          (Manifold.OverHalfSpace.orientation 3 D.orientation) →
            P.IsScalarValue Z p (value D)) ∧
        ∀ M N, value (M.sum N) = value M * value N := by
  have hsc : ∀ N : BordismB.ClosedOrientedManifold 3, SecondCountableTopology N.carrier :=
    fun N => ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  choose p hp using fun D : BordismB.ClosedOrientedManifold 3 =>
    exists_isClosedOrientedManifold hφ (Manifold.OverHalfSpace.orientation 3 D.orientation)
  choose value hvalue huniq using fun D =>
    existsUnique_isScalarValue P hP Z (p D) (hasUnitFaces_of_isClosedOrientedManifold (hp D))
  have hall : ∀ D q, PBordStrGamma.IsClosedOrientedManifold pr φ q
      (Manifold.OverHalfSpace 3 D.carrier) (Manifold.OverHalfSpace.orientation 3 D.orientation) →
        P.IsScalarValue Z q (value D) := fun D q hq =>
    (isScalarValue_iff_of_isClosedOrientedManifold P hP Z (hp D) hq _).1 (hvalue D)
  refine ⟨value, fun D _ => hall D, fun M N => ?_⟩
  obtain ⟨q, hq, hz⟩ := exists_isScalarValue_sum P hP Z hφ M N (hall M) (hall N)
  exact (huniq _ _ ((isScalarValue_iff_of_isClosedOrientedManifold P hP Z hq (hp _) _).1 hz)).symm

end FusionFieldTheory

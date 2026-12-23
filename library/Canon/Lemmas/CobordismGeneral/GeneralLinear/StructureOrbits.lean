import Canon.Lemmas.CobordismGeneral.GeneralLinear.Orthonormalisation
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismLow.PairingHomotopy

/-!
# Orbits of structures on a trivial family

The orbits of the singular frames under the orthogonal group map to the orbits of the singular
structures on a contractible trivial family under the general linear group by the constant
structures. The point of the base under the value at `(0, u₀)` is a retraction, and scaling
descends to a homotopy from the composite to the identity.

## Main results

* `CobordismGeneral.mono_semilinearOrbitMap_frameStructureMap`: the map of orbits is a
  monomorphism.
* `CobordismGeneral.isWeakEquivalence_semilinearOrbitMap_frameStructureMap`: over a contractible
  family it is a weak homotopy equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle HigherCat
  HigherBord
open scoped unitInterval

noncomputable section

namespace CobordismGeneral

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] {U : Type} [TopologicalSpace U]
  [LocallyCompactSpace U]

/-- The point of the base under the value of a structure at `(0, u)`, as a continuous map. -/
def valueBase (u : U) : C(FamilyStructure n E U, X) :=
  ⟨fun Φ => Φ.base (0, u),
    (FiberBundle.continuous_proj _ E).comp (continuous_familyStructure_apply (0, u) 0)⟩

omit [LocallyCompactSpace U] in
/-- The general linear group keeps the point of the base under the value at `(0, u)`. -/
theorem valueBase_smul (u : U) (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (Φ : FamilyStructure n E U) : valueBase u (g • Φ) = valueBase u Φ :=
  congrArg (fun v => Φ.base (v, u)) (map_zero (generalLinearEquiv g⁻¹))

/-- The orbits of the simplices of the structures map to the simplices of the base by the value
at `(0, u)`. -/
def orbitValueBase (u : U) :
    orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop (FamilyStructure n E U)) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop X where
  app c := ↾Quot.lift
    (fun p : C(ExtSimplex c.unop.len, FamilyStructure n E U) => (valueBase u).comp p)
    (by
      rintro p _ ⟨g, rfl⟩
      exact ContinuousMap.ext fun s => (valueBase_smul u _ _).symm)
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ p => rfl

variable [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The value at `(0, u)` of the orbit of a constant structure of frames is the orbit of the
frames. -/
theorem semilinearOrbitMap_frameStructureMap_comp_orbitValueBase (u : U) :
    semilinearOrbitMap (extSing.map (frameStructureMap U))
        (isSemilinear_frameStructureMap (n := n) (E := E) U) ≫ orbitValueBase u =
      CobordismLow.singOrbitMap (OrthonormalFrameB.isPrincipalBundle_proj (n := n) (E := E)) := by
  ext c x
  induction x using Quot.ind with
  | _ p => exact ContinuousMap.ext fun s => rfl

/-- The constant structures of frames give a monomorphism of orbits. -/
theorem mono_semilinearOrbitMap_frameStructureMap [Nonempty U] :
    Mono (semilinearOrbitMap (extSing.map (frameStructureMap U))
      (isSemilinear_frameStructureMap (n := n) (E := E) U)) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have := CobordismLow.isIso_singOrbitMap
    (OrthonormalFrameB.isPrincipalBundle_proj (n := n) (E := E))
  exact mono_of_mono_fac (semilinearOrbitMap_frameStructureMap_comp_orbitValueBase u)

/-- A deformation of the structures that commutes with the general linear group moves their
orbits along the simplices of the interval. -/
def orbitDeformation (L : C(I × FamilyStructure n E U, FamilyStructure n E U))
    (hL : ∀ t (g : Matrix.GeneralLinearGroup (Fin n) ℝ) Φ, L (t, g • Φ) = g • L (t, Φ)) :
    orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop (FamilyStructure n E U)) ⊗
          ContinuousMap.yonedaPresheaf extSimplexTop I ⟶
      orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop (FamilyStructure n E U)) where
  app c := ↾fun z => Quot.map
    (fun p : (ContinuousMap.yonedaPresheaf extSimplexTop (FamilyStructure n E U)).obj c =>
      (L.comp (ContinuousMap.prodMk (show C(ExtSimplex c.unop.len, I) from z.2)
        (show C(ExtSimplex c.unop.len, FamilyStructure n E U) from p)) :
          (ContinuousMap.yonedaPresheaf extSimplexTop (FamilyStructure n E U)).obj c))
    (fun p _ ⟨g, hg⟩ => ⟨g, by
      subst hg
      exact ContinuousMap.ext fun s => (hL _ _ _).symm⟩) z.1
  naturality c c' θ := by
    ext ⟨x, t⟩
    induction x using Quot.ind with
    | _ p => rfl

/-- The constant structures of frames give a weak homotopy equivalence of orbits over a family
that contracts to a point. -/
theorem isWeakEquivalence_semilinearOrbitMap_frameStructureMap (u₀ : U) (γ : C(I × U, U))
    (h₀ : ∀ u, γ (0, u) = u₀) (h₁ : ∀ u, γ (1, u) = u) :
    HigherCat.IsWeakEquivalence (semilinearOrbitMap (extSing.map (frameStructureMap U))
      (isSemilinear_frameStructureMap (n := n) (E := E) U)) := by
  have hb := OrthonormalFrameB.isPrincipalBundle_proj (n := n) (E := E)
  have := CobordismLow.isIso_singOrbitMap hb
  let r := orbitValueBase (n := n) (E := E) u₀ ≫ inv (CobordismLow.singOrbitMap hb)
  refine isWeakEquivalence_of_homotopyInverse _ r
    (congrArg HomotopyClass.mk ((Category.assoc _ _ _).symm.trans (by
      rw [semilinearOrbitMap_frameStructureMap_comp_orbitValueBase, IsIso.hom_inv_id]))) ?_
  obtain ⟨ε, hε₀, hε₁⟩ := (extSing.exists_edge_iff_joined (0 : I) 1).2
    ⟨⟨⟨id, continuous_id⟩, rfl, rfl⟩⟩
  have e : SSet.Edge (X := ContinuousMap.yonedaPresheaf extSimplexTop I)
      (ContinuousMap.const _ 0) (ContinuousMap.const _ 1) :=
    SSet.Edge.mk ε ((extSing_δ_one_edge ε).trans (congrArg (ContinuousMap.const _) hε₀))
      ((extSing_δ_zero_edge ε).trans (congrArg (ContinuousMap.const _) hε₁))
  have key := HomotopyClass.mk_comp_congr_left (CobordismLow.mk_lift_const_eq_of_edge e)
    (orbitDeformation (scaleStructure (X := X) (n := n) (E := E) γ) (scaleStructure_smul γ))
  refine (congrArg HomotopyClass.mk ?_).trans (key.trans (congrArg HomotopyClass.mk ?_))
  · ext c x
    induction x using Quot.ind with
    | _ p =>
      let p' : C(ExtSimplex c.unop.len, FamilyStructure n E U) := p
      let b : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj c :=
        (orthonormalValue u₀).comp p'
      have hr : r.app c (Quot.mk _ p) = Quot.mk _ b := by
        change (inv (CobordismLow.singOrbitMap hb)).app c
          ((CobordismLow.singOrbitMap hb).app c (Quot.mk _ b)) = _
        exact congrArg (fun f => f.app c (Quot.mk _ b))
          (IsIso.hom_inv_id (CobordismLow.singOrbitMap hb))
      refine (congrArg ((semilinearOrbitMap (extSing.map (frameStructureMap U))
        (isSemilinear_frameStructureMap (n := n) (E := E) U)).app c) hr).trans ?_
      refine Quot.sound ⟨((⟨valueMatrix u₀, continuous_valueMatrix u₀⟩ :
        C(FamilyStructure n E U, Matrix.GeneralLinearGroup (Fin n) ℝ)).comp p' :
          C(ExtSimplex c.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ)),
            ContinuousMap.ext fun s => ?_⟩
      exact (valueMatrix_smul_frameStructure u₀ (p' s)).trans
        (scaleStructure_zero h₀ (p' s)).symm
  · ext c x
    induction x using Quot.ind with
    | _ p =>
      exact congrArg (Quot.mk _) (ContinuousMap.ext fun s => scaleStructure_one h₁ _)

end CobordismGeneral

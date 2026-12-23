import Canon.Lemmas.DerivedGeometry.DGModule.DegreeBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.KProjective

/-!
# Quasi-isomorphisms of fibre complexes

At a point a quasi-isomorphism of K-projective complexes of modules over the operators gives a
quasi-isomorphism of fibre complexes, and so one of their dg modules.

## Main definitions and results

* `DerivedGeometry.DGModule.ofComplexMap u`, a quasi-isomorphism when `u` is one;
* `DerivedGeometry.SmoothCrystals.fibreComplexMap z u`, a quasi-isomorphism for a quasi-isomorphism
  of K-projective complexes.
-/

noncomputable section

universe u

open CategoryTheory Limits DirectSum TensorProduct
open scoped ChangeOfRings

namespace DerivedGeometry.DGModule

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {L L' : CochainComplex (ModuleCat.{u} A) ℤ}

variable (k) in
/-- The map of dg modules of a map of complexes. -/
def ofComplexMap (u : L ⟶ L') : ofComplex k L ⟶ ofComplex k L' :=
  toOfComplex ((cochainOfComplexIso L).inv ≫ u)

/-- The map of dg modules of a quasi-isomorphism is a quasi-isomorphism. -/
theorem quasiIsomorphisms_ofComplexMap (u : L ⟶ L') [QuasiIso u] :
    quasiIsomorphisms (CommDGAlgCat.ofAlgebra k A).obj (ofComplexMap k u) := by
  rw [← quasiIso_degreeCochainMap_iff, ofComplexMap, degreeCochainMap_toOfComplex]
  infer_instance

/-- It is the map of complexes on each summand. -/
theorem ofComplexMap_apply (u : L ⟶ L') (x : ⨁ n : ℤ, L.X (-n)) :
    (ofComplexMap k u).toLinearMap x = sumMap (AlgHom.id k A) (fun n => (u.f n).hom) x := by
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero (ofComplexMap k u).toLinearMap).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add (ofComplexMap k u).toLinearMap x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | of n y =>
    refine Eq.trans ?_ (sumMap_inclAt (AlgHom.id k A) (fun m => (u.f m).hom) n (-n) rfl y).symm
    have hy : inclAt L n (-n) rfl y ∈ (ofComplex k L).deg (- -n) := by
      rw [neg_neg]
      exact inclAt_mem L n (-n) rfl y
    refine (toOfComplexAddHom_apply ((cochainOfComplexIso L).inv ≫ u) (n := n) rfl hy).trans
      (congrArg (fun z => inclAt L' n (-n) rfl ((u.f (-n)).hom z)) ?_)
    obtain ⟨z, hz⟩ := (bijective_toCochainOfComplex (k := k) L (-n)).2
      (cochainMk (ofComplex k L) (-n) (inclAt L n (-n) rfl y) hy)
    rw [← hz]
    refine (congrArg (fun g => (g.f (-n)) z) (cochainOfComplexIso (k := k) L).hom_inv_id).trans ?_
    have e : ∀ m (hm : -n = m) (n' : ℤ) (hn' : -n' = m) (w : L.X m),
        inclAt L n' m hn' w = inclAt L n m hm w := fun m hm n' hn' w => by
      obtain rfl : n' = n := by omega
      rfl
    exact inclAt_injective L n (-n) rfl ((e (-n) rfl (- -n) (neg_neg _) z).symm.trans
      (congrArg (cochainVal (ofComplex k L)) hz))

end DerivedGeometry.DGModule

namespace ModuleCat

variable {R S A : Type u} [CommRing R] [Ring S] [CommRing A] (j : R →+* S) (f : R →+* A)

/-- Restriction from a projective ring followed by extension preserves quasi-isomorphisms of
K-projective complexes. -/
theorem quasiIso_restrict_extend [Module.Projective R ((restrictScalars j).obj (of S S))]
    {K K' : CochainComplex (ModuleCat.{u} S) ℤ} [K.IsKProjective] [K'.IsKProjective]
    (u : K ⟶ K') [QuasiIso u] :
    QuasiIso (((restrictScalars.{u} j ⋙ extendScalars.{u, u, u} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).map u) := by
  have := isKProjective_restrictScalars j K
  have := isKProjective_restrictScalars j K'
  have : (restrictScalars.{u} j).IsLeftAdjoint :=
    (restrictCoextendScalarsAdj.{u, u, u} j).isLeftAdjoint
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} S), T.Exact →
      (T.map (restrictScalars.{u} j)).Exact) ↔
      (PreservesFiniteLimits (restrictScalars.{u} j) ∧
        PreservesFiniteColimits (restrictScalars.{u} j)) :=
    (Functor.exact_tfae _).out 1 3
  have : PreservesFiniteLimits (restrictScalars.{u} j) := (hexact.1 fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT).1
  have : PreservesFiniteColimits (restrictScalars.{u} j) := inferInstance
  have : QuasiIso (((restrictScalars.{u} j).mapHomologicalComplex (ComplexShape.up ℤ)).map u) :=
    inferInstance
  exact CochainComplex.IsKFlat.quasiIso_extendScalars f
    (CochainComplex.isKFlat_of_isKProjective _) (CochainComplex.isKFlat_of_isKProjective _)
    (((restrictScalars.{u} j).mapHomologicalComplex (ComplexShape.up ℤ)).map u)

end ModuleCat

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

attribute [local instance] functionsModule

variable {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}

/-- The map of fibre complexes at a point. -/
def fibreComplexMap (z : ClassicalPoint k R) (u : L ⟶ L') :
    fibreComplex z L ⟶ fibreComplex z L' where
  f n := ModuleCat.ofHom ((functionsMap (u.f n)).baseChange z.alg)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | tmul a m =>
      exact congrArg (fun g => a ⊗ₜ[R] g.hom m) (u.comm i j))

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- It is the fibre map over the identity of the point. -/
theorem fibreMap_id_eq [Algebra.FiniteType k R] (z : ClassicalPoint k R) (u : L ⟶ L') (n : ℤ)
    (x : (fibreComplex z L).X n) :
    fibreMap (𝟙 z) u n x = ((fibreComplexMap z u).f n).hom x :=
  congrArg (LinearMap.lTensor z.alg (functionsMap (u.f n)))
    (transport_refl (L.X n) (mulOperator_smul _) (A := z.alg) algebraMap_mem_operators x)

omit [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The isomorphisms with the extensions of scalars are natural. -/
theorem fibreComplexIso_naturality (z : ClassicalPoint k R) (u : L ⟶ L') :
    ((ModuleCat.restrictScalars.{u} (R := R) (S := differentialOperators k R) (functionsHom k R) ⋙
      ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map u ≫ (fibreComplexIso z L').hom =
      (fibreComplexIso z L).hom ≫ fibreComplexMap z u := by
  ext n : 1
  exact ModuleCat.ExtendScalars.hom_ext fun m => rfl

/-- A quasi-isomorphism of K-projective complexes gives one of fibres. -/
theorem quasiIso_fibreComplexMap (z : ClassicalPoint k R) [L.IsKProjective] [L'.IsKProjective]
    (u : L ⟶ L') [QuasiIso u] : QuasiIso (fibreComplexMap z u) := by
  have : Module.Projective R ((ModuleCat.restrictScalars (functionsHom k R)).obj
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R))) :=
    Module.Projective.of_equiv (operatorsEquiv k R)
  have h := ModuleCat.quasiIso_restrict_extend (R := R) (S := differentialOperators k R)
    (functionsHom k R) z.pt.toRingHom u
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (fibreComplexIso z L) (fibreComplexIso z L')
    (fibreComplexIso_naturality z u).symm)).1 h

end DerivedGeometry.SmoothCrystals

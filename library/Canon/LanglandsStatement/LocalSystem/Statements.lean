import Canon.ClassicalLanglands.BundleSectionsPullback
import Canon.ClassicalLanglands.Curve
import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.PointEvaluation
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.DerivedGeometry.SingularityPullback
import Canon.DerivedGeometry.SupportCompatibility
import Canon.DerivedGeometry.TangentCohomology
import Canon.InfinityCat.EquivalenceOver
import Canon.LanglandsStatement.LocalSystem.ClassifyingPoints
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The stack of local systems

The geometry of the stack `LS = Maps(X_dR, pt/G)` of local systems on a curve: it is a
quasi-compact quasi-smooth Artin stack with affine diagonal, its points over fields are bundles
with connection, its tangent complexes are de Rham cohomology, and the points of its
singularities and of the global nilpotent cone are horizontal sections of coadjoint bundles.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands

namespace LanglandsStatement

/-- Let `k` be an algebraically closed field of characteristic zero, `X` a smooth projective
connected curve over it and `G = Spec H` a connected reductive group; in the application `G` is
the Langlands dual of a pinned group, which is a torus exactly when that group is one.  A
classifying stack `pt/G` exists, and for any, with `LS = Maps(X_dR, pt/G)` and `Nilp` the global
nilpotent cone:

* `LS` is a quasi-smooth Artin stack with affine diagonal, with an atlas by one affine;
* its points over fields are, by an equivalence natural in the field, the `G`-bundles with
  connection on `X`, each bundle going to the point of `Maps(X_dR, pt/G)` that classifies it;
* at such a point `σ` the tangent complex has as `Hⁱ` the de Rham cohomology in degree `i + 1` of
  the adjoint bundle of `σ`;
* the points of the singularities of `LS` over `σ` are the horizontal sections of its coadjoint
  bundle, linearly and naturally in `σ` and the field, and those of `Nilp` are the nilpotent
  sections; at a point isomorphic to `σ` they are functionals at evaluation along the isomorphism;
* `Nilp` is closed, conical and compatible with smooth maps, and when `G` is a torus it is the
  zero section.

Catalogue: qt-thm-w-gl-local-systems
First proved or stated (we believe): Arinkin, Gaitsgory (2015), Singular support of coherent sheaves and the geometric Langlands conjecture.
See more: arinkin-gaitsgory-singular-support p.96
See more: arinkin-gaitsgory-singular-support p.103
Convention: G is the dual group, any connected reductive one, and the square root of the canonical bundle plays no part; a field is its constant simplicial algebra; a point of the singularities over σ is a compatible family of functionals on the smooth charts through it, and such charts exist. -/
theorem localSystems_geometry (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS := localSystems X BG
      let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
      let fields : ObjectProperty (CommAlgCat.{u} k) := fun K => IsField K
      let bundles : ObjectProperty (LocalSystemPoint X G) := fun A =>
        IsField A.toBunPoint.algebra
      let discrete := nerveMap (fields.ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k
      let N := nilpotentSupport X H η
      let dgPts := (Prestack.dgPoints LS : SSet.{u + 1}) _⦋0⦌
      (Prestack.IsQuasiSmoothStack LS ∧ HasAffineDiagonal LS.proj ∧
        ∃ u : PUnit.{u + 2} → LS.points _⦋0⦌, Prestack.IsSmoothAtlas LS u) ∧
      (∃ e : (nerve bundles.FullSubcategory : SSet.{u + 1}) ⟶ Limits.pullback LS.proj discrete,
        IsEquivalenceOver
            (nerveMap (fields.lift (bundles.ι ⋙ LocalSystemPoint.toAlgebra X G) fun A => A.2))
            (Limits.pullback.snd LS.proj discrete) e ∧
        IsClassifyingPoints η e ∧
        let σ := fun A : bundles.FullSubcategory =>
          (e ≫ Limits.pullback.fst LS.proj discrete).app (op ⦋0⦌) (ComposableArrows.mk₀ A)
        let coadjoint := HopfAlgebra.coadjointComodule k H
        (∀ A : bundles.FullSubcategory,
          Prestack.IsTangentCohomology LS (σ A) A.1.toBunPoint.algebra
              (fun i => A.1.deRhamCohomology (HopfAlgebra.adjointComodule k H) (i + 1)) ∧
          (∃ w : dgPts,
            Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A))) ∧
          ∀ w : dgPts,
            Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A)) →
              Nonempty (Prestack.SmoothChartAt LS w)) ∧
        ∃ (ι : ∀ (A : bundles.FullSubcategory) (w : dgPts),
              (SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A)) →
              (CommDGAlgCat.zeroHomology
                  (algebraOf ((Prestack.dgPoints.algebra LS).app _ w)).1 ≃ₐ[k]
                A.1.toBunPoint.algebra))
          (Φ : ∀ (A : bundles.FullSubcategory) (w : dgPts)
              (a : SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A)),
              A.1.horizontalSections coadjoint ≃ₗ[A.1.toBunPoint.algebra]
                Prestack.singularityFibre LS w (ι A w a : _ →+* A.1.toBunPoint.algebra)),
          (∀ (A : bundles.FullSubcategory) w a,
            Prestack.dgPoints.IsEvaluationAlong a.hom (ι A w a).toAlgHom) ∧
          (∀ (A : bundles.FullSubcategory) w a s,
            haveI : IsDomain A.1.toBunPoint.algebra := IsField.isDomain A.2
            Prestack.LiesInCondition LS w _ N (Φ A w a s) ↔ A.1.IsNilpotentSection s) ∧
          ∀ (A A' : bundles.FullSubcategory) (m : A ⟶ A')
            (w w' : dgPts)
            (a : SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A))
            (a' : SSet.hoObj w'.1.1 ≅ SSet.hoObj (σ A'))
            (g : SSet.Edge w w'),
            SSet.Truncated.HomotopyCategory.homMk (g.map ((Prestack.dgPoints LS).ι ≫
                CartesianMonoidalCategory.fst _ _)).toTruncated ≫ a'.hom =
              a.hom ≫ SSet.Truncated.HomotopyCategory.homMk
                ((nerve.edgeMk m).map (e ≫ Limits.pullback.fst LS.proj discrete)).toTruncated →
            ∀ (s : A.1.horizontalSections coadjoint) (s' : A'.1.horizontalSections coadjoint),
              LocalSystemPoint.pullbackSection m.hom coadjoint s.1 = s'.1 →
                Prestack.IsPullbackFunctional g (m.hom.toBunHom.map.hom : _ →+* _)
                  (Φ A w a s) (Φ A' w' a' s')) ∧
      Prestack.IsConicalSupportCondition LS N ∧
      ∀ (r : ℕ) (_ : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)),
        N = Prestack.zeroSectionCondition LS :=
  sorry

end LanglandsStatement

end

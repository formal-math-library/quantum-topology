import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.ClassicalLanglands.Pinning
import Canon.ClassicalLanglands.ProjectiveLine
import Canon.DerivedGeometry.ClassicalAmong
import Canon.DerivedGeometry.ClassifyingStack
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.FibrewisePaths
import Canon.LanglandsStatement.AdjointQuotient
import Canon.LanglandsStatement.LocalSystem
import Canon.LanglandsStatement.LocalSystemsProjectiveLine
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Local systems on the projective line

For a pinned connected reductive group `G`, the stack of local systems of its dual group `Ǧ`
on the projective line is the self-intersection of the origin in the adjoint quotient `ǧ/Ǧ` of
the Lie algebra of `Ǧ`, and it is not classical unless `Ǧ` is trivial.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

/-- Let `k` be an algebraically closed field of characteristic zero, `θ` a square root of the
canonical bundle of the projective line, `G = Spec H` a pinned connected reductive group and
`Ǧ = Spec Hd` a pinned connected reductive group with the dual based root datum.  There are a
classifying stack `pt/Ǧ` and a stack quotient `ǧ/Ǧ` of its Lie algebra by the adjoint action, both
universal among derived stacks under the quotient prestacks, and a map `z : pt/Ǧ ⟶ ǧ/Ǧ` extending
the origin.  For any such, let `LS = Maps(P¹_dR, pt/Ǧ)`.  It is a derived stack, and a trivial
local system `τ : pt/Ǧ ⟶ LS`, one whose adjunct is the projection, exists.  There is an
equivalence over animated algebras from `LS` to `pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ`, which is the quotient by `Ǧ`
of the derived self-intersection `pt ×_ǧ pt` of the origin, and it carries every trivial local
system to the diagonal up to homotopy over animated algebras.  If `Ǧ` is not trivial, `LS` is not
a classical stack.

Catalogue: qt-thm-w-gl-local-systems-on-the-projective-line
First proved or stated (we believe): Lafforgue (2009), Quelques calculs reliés à la correspondance de Langlands géométrique pour P^1.
See more: arinkin-gaitsgory-singular-support p.96
Convention: D_½(Bun_G) of the common setting is not restated, the claim not mentioning it; the square root θ and the pinnings are bound and do not enter the conclusion; the quotient by Ǧ of pt ×_ǧ pt is taken in its standard form pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ. -/
theorem localSystems_projectiveLine (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (θ : (projectiveLine k).left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty
      (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.Pinning k H X)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X))
    (hPd : P.IsDual Pd) :
    (∃ (BG Q : Prestack k)
        (η : (ClassicalPrestack.classifying (affineGroupFunctor k Hd)).animatedPoints ⟶ BG.obj)
        (η' : (adjointQuotient k Hd).animatedPoints ⟶ Q.obj) (z : BG.obj ⟶ Q.obj),
      IsClassifyingStack k Hd η ∧ SSet.IsUniversalMapTo IsDerivedStack η' ∧
      AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
        (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k Hd) ≫ η').left) ∧
    ∀ (BG Q : Prestack k)
      (η : (ClassicalPrestack.classifying (affineGroupFunctor k Hd)).animatedPoints ⟶ BG.obj)
      (η' : (adjointQuotient k Hd).animatedPoints ⟶ Q.obj) (z : BG.obj ⟶ Q.obj),
      IsClassifyingStack k Hd η → SSet.IsUniversalMapTo IsDerivedStack η' →
      AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
        (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k Hd) ≫ η').left →
      let C := projectiveLine k
      let LS := (localSystems C BG).obj
      let D := (schemeDeRham C).obj.hom
      IsDerivedStack LS ∧
      (∃ τ : BG.obj ⟶ LS,
        AreNaturallyEquivalentOver BG.obj.hom
          (pullback.map BG.obj.hom D LS.hom D τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
            (universalLocalSystem C BG).left)
          (pullback.fst BG.obj.hom D)) ∧
      (∃ e : LS ⟶ pathFibreProduct z z,
        IsEquivalenceOver LS.hom (pathFibreProduct z z).hom e.left ∧
        ∀ τ : BG.obj ⟶ LS,
          AreNaturallyEquivalentOver BG.obj.hom
              (pullback.map BG.obj.hom D LS.hom D τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
                (universalLocalSystem C BG).left)
              (pullback.fst BG.obj.hom D) →
            AreNaturallyEquivalentOver (pathFibreProduct z z).hom (τ ≫ e).left
              (pathFibreProduct.lift (𝟙 BG.obj) (𝟙 BG.obj) rfl).left) ∧
      (¬ Function.Bijective (algebraMap k Hd) → ¬ IsClassicalAmong IsDerivedStack LS) := sorry

end LanglandsStatement

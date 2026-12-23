import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.InfinityCat.LinearLeftAdjoint
import Canon.DerivedGeometry.DeRhamHomotopy
import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.LanglandsStatement.Hecke.BaseChange
import Canon.LanglandsStatement.HeckeActionOperad.Action
import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.LanglandsStatement.HeckeFunctorsAct
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.SatakeTheory.CanonicalSquareRoot
import Canon.SatakeTheory.DisjointLocus
import Canon.SatakeTheory.PullPush

/-!
# Hecke functors compose: statement

The push-forwards that enter the Hecke functors exist, are linear and commute with base change,
and for every Satake functor the Hecke functors form an action that composes as the
representations do.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite Limits ClassicalLanglands DerivedGeometry SSet InfinityCat

namespace LanglandsStatement

open SymmetricMonoidalInfinityCategory HeckeActionOperad SatakeTheory
open scoped TensorProduct

/-- **Hecke functors compose.**  For a curve with a chosen square root `θ` of its canonical bundle,
the determinant line and its ratio along modifications exist.
Pullback of crystals along `h'`, on the gerbes of roots and over any scheme locally of finite
type over the tuples of points, has a left adjoint `h'_!` which satisfies the projection formula,
commutes with base change and carries twisted crystals to half-twisted ones.  For every Satake
functor `S` the automorphic family with the sources of `S` as colours is an action.  The operation
by which a colour `V` acts has for maps into `G` those from `h^*F ⊗ r^*S(V)` to `h'^*G`, so its
functor is `F ↦ h'_!(h^*F ⊗ r^*S(V))`; that of a trivial representation is pullback along the
projection, restriction along a diagonal before or after acting agree, and acting by `V` and then
by `W` agrees with acting by `V ⊠ W`, the colour over their convolution, naturally in all three
inputs.  In each of these squares there are transports to the values along both sides and the
canonical equivalence between them, their comparison: it commutes with the universal maps from the
inputs.

Over the locus where the points of `V` and `W` are disjoint, `S` compares the restriction of
`V ⊠ W` with the exterior product of `V` and `W`.  There the equivalence of acting by `V ⊠ W` with
acting in turn is the pull-push of this one: it is what the action makes of the exterior-product
structure of `S`.

Catalogue: qt-thm-w-gl-hecke-functors-act
First proved or stated (we believe): Beilinson, Drinfeld (1990s), Quantization of Hitchin's integrable system and Hecke eigensheaves; Gaitsgory (2007), On de Jong's conjecture.
See more: gaitsgory-outline-gl2 p.28 ; gaitsgory-outline-gl2 p.34
Convention: functors: the family's (pull h,r; ⊗; push h'); iteration equivalence: the convolution colour's; over the disjoint locus it is the pull-push of S's exterior comparison; h'_! on all gerbe crystals, any line of this ratio, any finite set, T over tuples; θ given. -/
theorem hecke_functors_act (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : CanonicalSquareRoot X.hom)
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd) :
    let G := hopfGroup k H
    (∃ L : StackLine (bunStack X G), IsDetLine L) ∧
    ∀ (L : StackLine (bunStack X G)), IsDetLine L →
      (∃ χ : RatioFamily.{u, u + 1} L, IsDetRatio @χ) ∧
      (∀ n : ℕ, let ι := ULift.{u} (Fin n)
          ∀ (Hl : ClassicalPrestack k) (ρ : StackLine Hl)
          (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ Hl.toBasedCategory)
          (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
            (L.pullback (heckeModified X G ι)))
          (T : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType T.hom)
          (g : (pointsStack T PUnit.{u+1}).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory),
          let T₀ := pointsStack T PUnit.{u+1}
          let target := heckeGerbeTarget L ρ r g φ
          let pull {Y Z : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :=
            Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)
          HasLinearLeftAdjoint (Prestack.qcohProj _) (Prestack.qcohProj _)
              (Prestack.pullback (ClassicalPrestack.deRhamMap target)) ∧
            LeftAdjointRestricts (pull target)
              (heckeTwisted L ρ r g) (halfTwistedProd L T₀) ∧
            ∀ (T' : Over (Spec (CommRingCat.of k))) (_ : LocallyOfFiniteType T'.hom)
              (t : (pointsStack T' PUnit.{u+1}).toBasedCategory ⥤ᵇ T₀.toBasedCategory),
              LeftAdjointsCommute (pull target)
                (pull (heckeGerbeTarget L ρ r (t.comp g) φ))
                (pull (heckeGerbeBaseChange L ρ r g t))
                (pull (rootGerbeBaseChange L t))) ∧
      ∀ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ)
        (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
        ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
          IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
          let colours := globalAutomorphicFamily.keepColours @χ hχ
          let p := pullback.fst colours S ≫ globalAutomorphicFamily.proj @χ hχ
          let canonical {a b b' c : HeckeActionOperad.{u + 1}} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b')
              (g' : b' ⟶ c) :=
            let e {x y : Under a} (h : x ⟶ y) := nerve.edgeMk h
            (w : f' ≫ g' = f ≫ g) ×' (d : Edge _ _) ×
              (σ : Edge.CompStruct (e (Under.homMk f : Under.mk (𝟙 a) ⟶ Under.mk f))
                (e (Under.homMk g : Under.mk f ⟶ Under.mk (f ≫ g))) d) ×
              (σ' : Edge.CompStruct (e (Under.homMk f' : Under.mk (𝟙 a) ⟶ Under.mk f'))
                (e (Under.homMk g' w : Under.mk f' ⟶ Under.mk (f ≫ g))) d) ×
              CanonicalEquivalence (@pullback.snd _ _ _ _ _ p (nerveMap (Under.forget a))
                (functorCategoryHasLimit _)) σ σ'
          IsHeckeAction p (representationFamily.proj X BG) (pullback.snd colours S)
            (fun n v => ∃ V : PowerRepresentation k Hd (n + 1), Module.finrank k V.carrier = 1 ∧
              (∀ i x, V.coact i x = x ⊗ₜ[k] 1) ∧ IsGivenByRepresentation X η n V v) ∧
          (∀ (n m : ℕ) (q : Fin (n + 1) → Fin (m + 1)) (hq : Function.Surjective q),
            Nonempty (canonical (heckeMap n) (moduleDiagonal q) (colourDiagonal q hq)
              (heckeMap m))) ∧
          ∀ n m : ℕ,
            ∃ (E : canonical (convolveMap n m) (heckeMap (n + m + 1)) (actFirstMap n m)
                (actSecondMap n m))
              (D : canonical (convolveMap n m) (disjointMap n m) (exteriorMap n m) (𝟙 _)),
              E.2.2.2.2.IsPullPushOf D.2.2.2.2
                (disjointRestriction @χ hχ (pairObject n m) (pullback.fst colours S)) :=
  sorry

end LanglandsStatement

end

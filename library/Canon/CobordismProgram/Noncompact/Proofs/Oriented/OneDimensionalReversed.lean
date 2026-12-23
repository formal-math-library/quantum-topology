import Canon.CobordismGeneral.Values.Proofs.Reverse.Index
import Canon.CobordismProgram.CalabiYau
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OneDimensional

/-!
# One-dimensional theories of the orbits read with the last time reversed

Reversing the last direction fixes the indices with a last index zero.  So the comparisons of the
theories of surfaces without critical points with those in one direction hold as well for the
diagrams read backwards, along `lowIndex`.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_reindex_lowIndex_reversed`
* `CobordismProgram.Oriented.isWeakEquivalence_precomp_lowIndex_reversed_regularOrbits`
* `CobordismProgram.Oriented.isWeakEquivalence_precomp_lowIndex_reversed_rotMinimumToClasses`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Generation (minimumSub noCriticalSub)
open CobordismGeneral.Values (revIndex revIndexInvolution)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  minimumModObj minimumIsModHom upperModObj upperIsModHom noCriticalModObj noCriticalIsModHom
  rotMinimumModObj rotMinimumIsModHom rotNoCriticalModObj rotNoCriticalIsModHom
  isModHom_noCriticalToMinimum

/-- Reversing the last direction fixes the maps of indices with last index zero. -/
theorem revIndex_map_lowIndex_map {e e' : Local.Index 1} (u : e ⟶ e') :
    (revIndex (1 : Fin 2)).map (lowIndex.map u) = lowIndex.map u := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · exact CobordismGeneral.Values.revMap_of_ne 1 (lowIndex.map u).2.unop Fin.zero_ne_one
  · exact SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))

/-- Reversing the last direction fixes the indices with last index zero. -/
def lowIndexRev : lowIndex ≅ lowIndex ⋙ revIndex (1 : Fin 2) :=
  NatIso.ofComponents (fun e ↦ Iso.refl (lowIndex.obj e)) fun {e e'} u ↦ by
    change lowIndex.map u ≫ 𝟙 (lowIndex.obj e') =
      𝟙 (lowIndex.obj e) ≫ (revIndex (1 : Fin 2)).map (lowIndex.map u)
    exact (Category.comp_id _).trans
      ((revIndex_map_lowIndex_map u).symm.trans (Category.id_comp _).symm)

/-- Restriction along a functor fixed by an involution of the indices is a weak equivalence for
a diagram read along the involution when it is one for the diagram. -/
theorem isWeakEquivalence_reindex_involution_comp {D D' : Type} [SmallCategory D]
    [SmallCategory D'] {L : D' ⥤ D} {R : D ⥤ D} (e : R ⋙ R ≅ 𝟭 D) (θ : L ≅ L ⋙ R)
    {X G : D ⥤ SSet.{0}}
    (h : HigherCat.IsWeakEquivalence (coherentNat.reindex L X (R ⋙ G)))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    HigherCat.IsWeakEquivalence (coherentNat.reindex L (R ⋙ X) G) := by
  let ε : (R ⋙ R) ⋙ G ⟶ G := Functor.whiskerRight e.hom G
  have hε : HigherCat.IsWeakEquivalence (coherentNat.postcomp (R ⋙ X) ε) :=
    Bridge.isWeakEquivalence_postcomp _ (fun _ ↦ isWeakEquivalence_of_isIso _) (fun _ ↦ hG _) hG
  have hR : HigherCat.IsWeakEquivalence (coherentNat.reindex R X (R ⋙ G)) :=
    CobordismProgram.isWeakEquivalence_reindex_involution e _ _ fun _ ↦ hG _
  have hθ : HigherCat.IsWeakEquivalence (coherentNat.reindex (L ⋙ R) X (R ⋙ G)) := by
    refine (Bridge.isWeakEquivalence_precomp (α := Functor.whiskerRight θ.hom X)
      (G := (L ⋙ R) ⋙ R ⋙ G) (fun _ ↦ isWeakEquivalence_of_isIso _)
        fun _ ↦ hG _).of_comp_right ?_
    exact ((h.comp (Bridge.isWeakEquivalence_postcomp _
      (β := Functor.whiskerRight θ.hom (R ⋙ G))
      (fun _ ↦ isWeakEquivalence_of_isIso _) (fun _ ↦ hG _) fun _ ↦ hG _)).of_homotopyClass_eq
        (Bridge.homotopyClass_reindex θ.hom X (R ⋙ G)))
  have hεi : HigherCat.IsWeakEquivalence
      (coherentNat.postcomp ((L ⋙ R) ⋙ X) (Functor.whiskerLeft L ε)) :=
    Bridge.isWeakEquivalence_postcomp _
      (fun _ ↦ isWeakEquivalence_of_isIso _) (fun _ ↦ hG _) fun _ ↦ hG _
  refine (hR.comp hε).of_comp_left ?_
  exact Eq.subst (motive := fun t ↦ HigherCat.IsWeakEquivalence t)
    (show coherentNat.reindex (L ⋙ R) X (R ⋙ G) ≫
        coherentNat.postcomp ((L ⋙ R) ⋙ X) (Functor.whiskerLeft L ε) =
      (coherentNat.reindex R X (R ⋙ G) ≫ coherentNat.postcomp (R ⋙ X) ε) ≫
        coherentNat.reindex L (R ⋙ X) G from rfl) (hθ.comp hεi)

/-- A map which is local at last index zero is so read backwards. -/
theorem isLocal_lowIndex_revIndex {A B : Local.Diagram 2} {u : A ⟶ B}
    (h : Local.IsLocal (Functor.whiskerLeft lowIndex u)) :
    Local.IsLocal (Functor.whiskerLeft lowIndex (Functor.whiskerLeft (revIndex (1 : Fin 2)) u)) :=
  Local.IsLocal.of_square
    (u := Functor.whiskerRight lowIndexRev.hom A) (v := Functor.whiskerRight lowIndexRev.hom B)
    (by ext e : 2; exact (u.naturality (lowIndexRev.hom.app e)).symm)
    (Local.isLocal_of_isIso _) (Local.isLocal_of_isIso _) h

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (hC : IsSymmetricMonoidalComplete C)
  {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]

include hC in
/-- **Theories on the reversed orbits without critical points are theories in one direction.** -/
theorem isWeakEquivalence_reindex_lowIndex_reversed
    [SSet.KanComplex (orbitSSet (extComplex SO₂) P)]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective
      fun g : (extComplex SO₂).obj c ↦ smulApp (extComplex SO₂) P g p) :
    HigherCat.IsWeakEquivalence (coherentNat.reindex lowIndex (revIndex (1 : Fin 2) ⋙
      PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram P) (Functor.uncurry.obj C)) :=
  have hG := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  isWeakEquivalence_reindex_involution_comp (revIndexInvolution (1 : Fin 2)) lowIndexRev
    (isWeakEquivalence_reindex_rotNoCritical hfree fun _ ↦ hG _) hG

include hC in
/-- **At last index zero the reversed orbits of minima have the theories of those without
critical points.** -/
theorem isWeakEquivalence_precomp_lowIndex_reversed_regularOrbits :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft lowIndex (Functor.whiskerLeft (revIndex (1 : Fin 2)) (regularOrbits P)))
      (lowIndex ⋙ Functor.uncurry.obj C)) :=
  isLocal_lowIndex_revIndex (isLocal_appendLast_regularOrbits P)
    (C ⋙ NUpleSimplicialSpace.truncation 1 1) (Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismLow.Slices.isSymmetricMonoidalComplete_truncation hC))

variable {P' X Q : Type} [TopologicalSpace P'] [MulAction O₂ P'] [ContinuousSMul O₂ P']
  [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] [TopologicalSpace Q]
  [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] {pr : Q → X} {π : C(P', X)} (φ : C(Q, P'))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)

include hC in
/-- **At last index zero the reversed classes have the theories of the reversed orbits of
minima.** -/
theorem isWeakEquivalence_precomp_lowIndex_reversed_rotMinimumToClasses
    (h : IsPrincipalBundle O₂ π) (hpr : IsPrincipalBundle SO₂ pr)
    (hproj : ∀ q, π (φ q) = pr q) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft lowIndex
        (Functor.whiskerLeft (revIndex (1 : Fin 2)) (rotMinimumToClasses φ hφ)))
      (lowIndex ⋙ Functor.uncurry.obj C)) :=
  isLocal_lowIndex_revIndex (isLocal_appendLast_rotMinimumToClasses φ hφ h hpr hproj)
    (C ⋙ NUpleSimplicialSpace.truncation 1 1) (Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismLow.Slices.isSymmetricMonoidalComplete_truncation hC))

end CobordismProgram.Oriented

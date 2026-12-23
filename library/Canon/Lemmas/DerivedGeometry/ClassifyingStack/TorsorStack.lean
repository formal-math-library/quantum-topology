import Canon.Lemmas.DerivedGeometry.DiscretePiZero
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# The stack of torsors over components

The étale locally trivial torsors under an affine group over the components of animated algebras
form a derived stack.  The classifying prestack maps to it by the trivial torsors, and so does the
classifying stack.

## Main definitions

* `DerivedGeometry.torsorStack k H`: the stack of torsors over components.
* `DerivedGeometry.classifyingToTorsorStack k H`: the trivial torsors.

## Main results

* `DerivedGeometry.isDerivedStack_torsorStack`: torsors form a derived stack.
* `DerivedGeometry.IsClassifyingStack.exists_torsorReading`: the points of the classifying stack
  give torsors over the components.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat HopfAlgebra
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.DerivedFoundations

noncomputable section

namespace DerivedGeometry

/-- An endomorphism of a point over the identity is the identity once some morphism to the point
absorbs it. -/
theorem ClassicalPrestack.eq_id_of_comp_eq {k : Type u} [CommRing k] (T : ClassicalPrestack k)
    {a b : T.obj} {g : a ⟶ b} {f : b ⟶ b} (hf : T.p.map f = 𝟙 _) (h : g ≫ f = g) : f = 𝟙 b := by
  have := T.isStronglyCocartesian g
  have h₁ : T.p.IsHomLift (𝟙 (T.p.obj b)) f := hf ▸ IsHomLift.map T.p f
  exact Functor.IsStronglyCocartesian.ext T.p (T.p.map g) g (𝟙 (T.p.obj b))
    (h.trans (Category.comp_id g).symm)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The trivial torsors over the components of the discrete animated algebras. -/
def componentTorsors :
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) ⥤
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj a := ⟨(discretePiZero k).obj a.base, PUnit.unit⟩
  map {a b} f := ⟨(discretePiZero k).map f.base,
    (affineGroupFunctor k H).map ((discretePiZeroIso k).inv.app b.base) f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext ((discretePiZero k).map_id _) (map_one _)
  map_comp {a b c} f g := by
    refine ActedFunctor.QuotientPoint.Hom.ext ((discretePiZero k).map_comp _ _) ?_
    refine (map_mul _ _ _).trans (congrArg (_ * ·) ?_)
    refine (Functor.map_comp_apply (affineGroupFunctor k H) _ _ _).symm.trans
      (Eq.trans ?_ (Functor.map_comp_apply (affineGroupFunctor k H) _ _ _))
    exact congrArg (fun φ => (affineGroupFunctor k H).map φ f.elem)
      ((discretePiZeroIso k).inv.naturality g.base)

instance : (componentTorsors k H).Faithful where
  map_injective {a b f g} h := by
    have : (discretePiZero k).Faithful := Functor.Faithful.of_iso (discretePiZeroIso k).symm
    refine ActedFunctor.QuotientPoint.Hom.ext ((discretePiZero k).map_injective
      (congrArg ActedFunctor.QuotientPoint.Hom.base h)) ?_
    have key (x : (affineGroupFunctor k H).obj b.base) :
        (affineGroupFunctor k H).map ((discretePiZeroIso k).hom.app b.base)
          ((affineGroupFunctor k H).map ((discretePiZeroIso k).inv.app b.base) x) = x := by
      refine (Functor.map_comp_apply (affineGroupFunctor k H) _ _ _).symm.trans ?_
      rw [Iso.inv_hom_id_app]
      exact Functor.map_id_apply (affineGroupFunctor k H) _ _
    exact (key _).symm.trans ((congrArg _ (congrArg ActedFunctor.QuotientPoint.Hom.elem h)).trans
      (key _))

variable (k H) in
/-- The prestack of locally trivial torsors over the components of an animated algebra. -/
def torsorStack : Over (animatedAlgebras k) :=
  Over.mk (pullback.snd (ClassicalPrestack.torsors k H).pointsProjection
    (animatedAlgebras.piZero k))

/-- The locally trivial torsors over components form a derived stack. -/
theorem isDerivedStack_torsorStack : IsDerivedStack (torsorStack k H) :=
  isDerivedStack_of_isPullback (E := Over.mk (ClassicalPrestack.torsors k H).pointsProjection)
    (ClassicalPrestack.torsors k H).leftFibrations_pointsProjection
    (hasClassicalProductDescent_torsors k H) (hasClassicalEtaleDescent_torsors k H)
    (areNaturallyEquivalent_refl _) (IsPullback.of_hasPullback _ _)

variable (k H) in
/-- The trivial torsors over components. -/
def classifyingToTorsorStack : classifyingPoints k H ⟶ torsorStack k H :=
  Over.homMk (pullback.lift (nerveMap (componentTorsors k H ⋙ torsorClassifyingFunctor k H))
    (classifyingPoints k H).hom
    (((congrArg ((ClassicalPrestack.classifying (affineGroupFunctor k H)).pointsProjection ≫ ·)
      (ofAlgebraFunctor_piZero_eq k)).symm.trans (Category.assoc _ _ _).symm)))
    (pullback.lift_snd _ _ _)

variable {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **The points of the classifying stack give torsors over the components.** -/
theorem IsClassifyingStack.exists_torsorReading (hη : IsClassifyingStack k H η) :
    ∃ Ψ : BG.points ⟶ (ClassicalPrestack.torsors k H).points,
      Ψ ≫ (ClassicalPrestack.torsors k H).pointsProjection = BG.proj ≫ animatedAlgebras.piZero k ∧
      AreNaturallyEquivalent (η.left ≫ Ψ)
        (nerveMap (componentTorsors k H ⋙ torsorClassifyingFunctor k H)) := by
  have := animatedAlgebras.quasicategory k
  have hV := isDerivedStack_torsorStack (k := k) (H := H)
  obtain ⟨z, hz⟩ := (hη.2.2 _ hV.1 hV).exists_comp_areNaturallyEquivalentOver hV.1
    (classifyingToTorsorStack k H)
  let q : (torsorStack k H).left ⟶ (ClassicalPrestack.torsors k H).points := pullback.fst _ _
  have hq : q ≫ (ClassicalPrestack.torsors k H).pointsProjection =
      (torsorStack k H).hom ≫ animatedAlgebras.piZero k := pullback.condition
  refine ⟨z.left ≫ q, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (z.left ≫ ·) hq).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w z))))
  · have h := hz.areNaturallyEquivalent.comp_right q
    have e : (classifyingToTorsorStack k H).left ≫ q =
        nerveMap (componentTorsors k H ⋙ torsorClassifyingFunctor k H) := pullback.lift_fst _ _ _
    rw [e] at h
    exact h

end DerivedGeometry

import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.LeftDerived
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors

/-!
# Integral functors on derived categories

In a family of derived categories of quasi-coherent sheaves a functor between fibres induces a
functor of derived categories of quasi-coherent modules.  For composites, and for functors of two
variables with one of them held constant, this is the evident functor.  So an integral functor
induces the composite of the functors that its three parts induce.

## Main results

* `MainEquivalence.DerivedTransport.nonempty_iso_onDerived_integral`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.DerivedTransport

variable {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
  {X Y Z : (quasicompactSeparated S).FullSubcategory}
  [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]
  [Y.obj.left.IsSeparated] [CompactSpace Y.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp Y.obj.left).FullSubcategory]
  [Z.obj.left.IsSeparated] [CompactSpace Z.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp Z.obj.left).FullSubcategory]

/-- Naturally equivalent functors induce isomorphic functors of derived categories. -/
theorem nonempty_iso_onDerived_of_areNaturallyEquivalent
    {F G : (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Y 1)}
    (e : InfinityCat.AreNaturallyEquivalent F G) : Nonempty (onDerived h F ≅ onDerived h G) := by
  have := h.quasicategory_derivedQCoh X
  have := h.quasicategory_derivedQCoh Y
  obtain ⟨i⟩ := e.nonempty_iso_hoFunctor
  exact ⟨Functor.isoWhiskerLeft (h.homotopyEquivalence X).inverse
    (Functor.isoWhiskerRight i (h.homotopyEquivalence Y).functor)⟩

/-- A composite induces the composite of the functors of derived categories. -/
def onDerivedComp
    (F : (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Z 1))
    (G : (fibre q (operatorBase.pt Z 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Y 1)) :
    onDerived h (F ≫ G) ≅ onDerived h F ⋙ onDerived h G :=
  let F' := (hoFunctor.map F).toFunctor
  let G' := (hoFunctor.map G).toFunctor
  have a : (hoFunctor.map (F ≫ G)).toFunctor = F' ⋙ G' :=
    congrArg (·.toFunctor) (hoFunctor.map_comp F G)
  eqToIso (congrArg (fun H => (h.homotopyEquivalence X).inverse ⋙ H ⋙
    (h.homotopyEquivalence Y).functor) a) ≪≫
  Functor.isoWhiskerLeft ((h.homotopyEquivalence X).inverse ⋙ F')
    (Functor.isoWhiskerRight (h.homotopyEquivalence Z).unitIso
      (G' ⋙ (h.homotopyEquivalence Y).functor))

/-- A functor of two variables with the second one held constant induces, on the derived category,
the functor of two variables that it induces with the corresponding object held constant. -/
theorem nonempty_iso_onDerived_lift_const
    (T : (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) ⊗
      (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt X 1))
    (c : (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (onDerived h (lift (𝟙 _) (SSet.const c) ≫ T) ≅
      Prod.sectL _ ((h.homotopyEquivalence X).functor.obj (Truncated.HomotopyCategory.mk c)) ⋙
        onDerived₂ h T) := by
  let e := h.homotopyEquivalence X
  let D : SSet.{u + 1} := fibre q (operatorBase.pt X 1)
  let μ := (Functor.LaxMonoidal.μ hoFunctor D D).toFunctor
  have h₁ : (hoFunctor.map (lift (𝟙 D) (SSet.const c) ≫ T)).toFunctor =
      (𝟭 _).prod' (hoFunctor.map (SSet.const c : D ⟶ D)).toFunctor ⋙ μ ⋙
        (hoFunctor.map T).toFunctor := by
    have a := Functor.Monoidal.lift_μ (F := hoFunctor) (𝟙 D) (SSet.const c : D ⟶ D)
    rw [hoFunctor.map_id] at a
    rw [hoFunctor.map_comp, ← a]
    rfl
  let i : e.inverse ⋙ (𝟭 _).prod' (hoFunctor.map (SSet.const c : D ⟶ D)).toFunctor ≅
      Prod.sectL _ (e.functor.obj (Truncated.HomotopyCategory.mk c)) ⋙ e.inverse.prod e.inverse :=
    NatIso.ofComponents (fun x => Iso.prod (Iso.refl _)
      ((hoOfMapConst c).symm.app _ ≪≫ e.unitIso.app _)) fun f => by
        have a := (hoOfMapConst (A := D) c).inv.naturality (e.inverse.map f)
        ext
        · simp
        · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.unitIso.hom.app _)
            (a.trans (Category.comp_id _))).trans ((Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) (e.inverse.map_id _).symm)))
  exact ⟨eqToIso (congrArg (fun F => e.inverse ⋙ F ⋙ e.functor) h₁) ≪≫
    Functor.isoWhiskerRight i (μ ⋙ (hoFunctor.map T).toFunctor ⋙ e.functor)⟩

/-- **An integral functor induces the composite of the functors that its parts induce.** -/
theorem nonempty_iso_onDerived_integral
    {F : (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Z 1)}
    {T : (fibre q (operatorBase.pt Z 1) : SSet.{u + 1}) ⊗
      (fibre q (operatorBase.pt Z 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Z 1)}
    {R : (fibre q (operatorBase.pt Z 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Y 1)}
    {G : (fibre q (operatorBase.pt Z 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Z 1)}
    {Φ : (fibre q (operatorBase.pt X 1) : SSet.{u + 1}) ⟶ fibre q (operatorBase.pt Y 1)}
    {c : (fibre q (operatorBase.pt Z 1) : SSet.{u + 1}) _⦋0⦌}
    (eG : InfinityCat.AreNaturallyEquivalent G (lift (𝟙 _) (SSet.const c) ≫ T))
    (eΦ : InfinityCat.AreNaturallyEquivalent Φ (F ≫ G ≫ R)) :
    Nonempty (onDerived h Φ ≅ onDerived h F ⋙
      Prod.sectL _ ((h.homotopyEquivalence Z).functor.obj (Truncated.HomotopyCategory.mk c)) ⋙
        onDerived₂ h T ⋙ onDerived h R) := by
  obtain ⟨i⟩ := nonempty_iso_onDerived_of_areNaturallyEquivalent h eΦ
  obtain ⟨j⟩ := nonempty_iso_onDerived_of_areNaturallyEquivalent h eG
  obtain ⟨k⟩ := nonempty_iso_onDerived_lift_const h T c
  exact ⟨i ≪≫ onDerivedComp h F (G ≫ R) ≪≫ Functor.isoWhiskerLeft (onDerived h F)
    (onDerivedComp h G R ≪≫ Functor.isoWhiskerRight (j ≪≫ k) (onDerived h R))⟩

end MainEquivalence.DerivedTransport

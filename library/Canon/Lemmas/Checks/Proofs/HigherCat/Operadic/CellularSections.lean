import Canon.Bridge.Proofs.HigherCat.Morita.OuterDiagram

/-!
# Algebras over the cellular morphisms as sections

An algebra over the cellular morphisms into `I`, in the relative nerve of a diagram of
quasicategories, is that of a section of the diagram over these morphisms.

## Main results

* `Checks.OperadicExtension.exists_cellularSection`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat HigherCat.Bridge
open Canon (NerveSection MultiSimplex)

namespace Checks.OperadicExtension

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {I : Fin n → SimplexCategory}

/-- The simplices of the pullback of a section are those of the section. -/
theorem ofSectionApp_pullback {X X' : SSet.{0}} {J : Type} [SmallCategory J] {F : J ⥤ SSet.{u}}
    {q : X ⟶ nerve J} (s : NerveSection q F) (φ : X' ⟶ X) {m : SimplexCategoryᵒᵖ} (x : X'.obj m) :
    Canon.RelativeNerve.ofSectionApp (s.pullback φ) x =
      Canon.RelativeNerve.ofSectionApp s (φ.app m x) := by
  refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  have h := NatTrans.naturality_apply φ (Canon.RelativeNerve.initialSegment j).op x
  exact Canon.RelativeNerve.transport_app s h _ _

variable (I) in
/-- The cellular morphisms into `I`, with their objects lifted to the universe. -/
def cellularUp : MultiSimplex.CellularOver (I : MultiSimplex n) ⥤ DeltaN.CellOver.{u} I :=
  ObjectProperty.lift _ ((MultiSimplex.cellularOver (I : MultiSimplex n)).ι ⋙ overUp I)
    fun X => X.property

variable (I) in
/-- The cellular morphisms into `I`, without the universe of their objects. -/
def cellularDown : DeltaN.CellOver.{u} I ⥤ MultiSimplex.CellularOver (I : MultiSimplex n) :=
  ObjectProperty.lift _ ((DeltaN.cellular.{u} I).ι ⋙ overDown I) fun X => X.property

/-- Every edge of the cellular morphisms into `I` is coCartesian over the base. -/
theorem isCoCartesianEdge_cellular {x y : (DeltaN.CellOver.{u} I)ᵒᵖ} (f : x ⟶ y) :
    IsCoCartesianEdge (NDelta.cellOverProj.{u} I) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff
    ((DeltaN.cellular.{u} I).ι ⋙ Over.forget _).op f).2 fun z g w hw => ?_
  obtain ⟨h, ⟨h₁, h₂⟩, h₃⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (Over.forget _).op _).1
    (isCoCartesianEdge_nerveMap_over_forget_op _ ((DeltaN.cellular.{u} I).ι.op.map f))
    ((DeltaN.cellular.{u} I).ι.op.map g) w hw
  refine ⟨(ObjectProperty.homMk h.unop : z.unop ⟶ y.unop).op, ⟨h₁, ?_⟩, fun k hk => ?_⟩
  · exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop h₂))
  · exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop
      (h₃ ((DeltaN.cellular.{u} I).ι.op.map k)
        ⟨hk.1, congrArg (DeltaN.cellular.{u} I).ι.op.map hk.2⟩)))

/-- The restriction of an algebra to the cellular morphisms is an algebra. -/
theorem isDeltaAlg_cellular {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {M : NDelta.over.{u} I ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    IsDeltaAlg (NDelta.cellOverProj I) p (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M) := by
  refine ⟨by rw [Category.assoc, hM.1]; rfl, fun e _ he => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine hM.2 _ ((congrArg (IsCoCartesianEdge (NDelta.overProj.{u} I))
    (nerveMap_app_mk₁ (DeltaN.cellular.{u} I).ι.op f)).mpr ?_) he
  exact isCoCartesianEdge_nerveMap_over_forget_op _ _

/-- An algebra over the cellular morphisms into `I` is that of a section over them. -/
theorem exists_cellularSection [∀ c, Quasicategory (F.obj c)]
    (A : NDelta.cellOver.{u} I ⟶ Canon.relativeNerve F)
    (hA : IsDeltaAlg (NDelta.cellOverProj I) (diagramBase F) A) :
    ∃ t : NerveSection (nerveMap (MultiSimplex.cellularForget (I : MultiSimplex n))) F,
      t.PreservesCocartesian (MultiSimplex.inert n) ∧
        ∀ s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F,
          s.pullback (nerveMap (MultiSimplex.cellularOver (I : MultiSimplex n)).ι.op) = t →
            nerveMap (DeltaN.cellular.{u} I).ι.op ≫ sectionAlg s = A := by
  let up : SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex.CellularOver (I : MultiSimplex n))ᵒᵖ) ⟶
      NDelta.cellOver.{u} I :=
    { app := fun _ => ↾fun y => y.down ⋙ (cellularUp I).op
      naturality := fun _ _ _ => rfl }
  have hup : ∀ m (x : (SSet.uliftFunctor.{u, 0}.obj
      (nerve (MultiSimplex.CellularOver (I : MultiSimplex n))ᵒᵖ)).obj m),
      ((up ≫ A).app m x).base = NerveSection.chain
        (nerveMap (MultiSimplex.cellularForget (I : MultiSimplex n))) x.down := fun m x => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hA.1 m) (up.app m x)
    exact congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
      y ⋙ (downFunctor n).op) h
  obtain ⟨t, ht⟩ : ∃ t : NerveSection
      (nerveMap (MultiSimplex.cellularForget (I : MultiSimplex n))) F,
      (Canon.RelativeNerve.sectionEquiv t).1 = up ≫ A :=
    ⟨Canon.RelativeNerve.sectionEquiv.symm ⟨up ≫ A, hup⟩, by rw [Equiv.apply_symm_apply]⟩
  refine ⟨t, fun e _ he => ?_, fun s hs => ?_⟩
  · have hc : IsCoCartesianEdge (NDelta.cellOverProj.{u} I) (e ⋙ (cellularUp I).op) := by
      obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (e ⋙ (cellularUp I).op :
        ComposableArrows (DeltaN.CellOver.{u} I)ᵒᵖ 1)
      rw [hf]
      exact isCoCartesianEdge_cellular f
    have h := (isCoCartesianEdge_diagramBase_iff _).1
      (hA.2 (e ⋙ (cellularUp I).op) hc ((DeltaN.isInert_iff_multiSimplex _).2 he))
    have w : Canon.RelativeNerve.ofSectionApp t (m := op ⦋1⦌) e =
        A.app (op ⦋1⦌) (e ⋙ (cellularUp I).op) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋1⦌)) ⟨e⟩
    refine (isCocartesianEdge_ofSectionApp_iff t e).1 ?_
    rw [w]
    exact h
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    have key : ∀ y : ComposableArrows (DeltaN.CellOver.{u} I)ᵒᵖ m.unop.len,
        Canon.RelativeNerve.ofSectionApp s
          (m := m) (y ⋙ ((DeltaN.cellular.{u} I).ι ⋙ overDown I).op) = A.app m y := fun y => by
      have h : Canon.RelativeNerve.ofSectionApp t (m := m) (y ⋙ (cellularDown I).op) = A.app m y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app ht m) ⟨y ⋙ (cellularDown I).op⟩
      rw [← hs] at h
      exact (ofSectionApp_pullback s _ _).symm.trans h
    exact key x

end Checks.OperadicExtension

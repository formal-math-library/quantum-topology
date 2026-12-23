import Canon.CobordismSingularities.Structured.Proofs.Collar.TopCompressed

/-!
# The end of the compression of collar families

Doubling the coordinates of the deepest stratum at the time one is a map of diagrams of collar
families.  On every class of families that the compression keeps it is homotopic to the identity
at each index, so a weak equivalence.

## Main definitions

* `CobordismSingularities.Collar.compressCollarTop X`: the map.
* `CobordismSingularities.Collar.compressPart T hT`: it on a class that compression keeps.

## Main results

* `CobordismSingularities.Collar.isWeakEquivalence_compressPart`: the weak equivalence.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open CobordismSingularities.Structured.Excision (ConfigShape collarType)
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The end of the compression, as a map of diagrams. -/
def compressCollarTop : fieldBord (collarType X) ⟶ fieldBord (collarType X) where
  app d :=
    { app := fun L ↦ ↾fun τ ↦ compressCollar (ContinuousMap.const _ 1)
        (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun τ ↦
        compressCollar_reindex (ContinuousMap.const _ 1) f.unop
          (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _) some fun _ ↦ OrderHom.id }
  naturality d d' f := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_)
    refine Eq.trans ?_ (fieldBord_map_apply f (L := L)
      (compressCollar (ContinuousMap.const _ 1)
        (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _))).symm
    show compressCollar (ContinuousMap.const _ 1) (((fieldBord (collarType X)).map f).app L τ :
      StructuredFamily (fieldStructure (collarType X)) _ _ _) = _
    rw [fieldBord_map_apply]
    exact compressCollar_reindex (ContinuousMap.const _ 1) (𝟙 _) _ _ _

variable {X} {T : Local.Sub (fieldBord (collarType X))}
  (hT : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (τ : ((fieldBord (collarType X)).obj d).obj L)
    (v : C(TopologicalSimplex L.unop.len, I)), T.Mem τ → T.Mem (d := d) (l := L)
      (compressCollar v (τ : StructuredFamily (fieldStructure (collarType X)) _ _ _)))

include hT in
/-- The end of the compression on a class that compression keeps. -/
def compressPart : T.toDiagram ⟶ T.toDiagram :=
  Local.Sub.lift (T.ι ≫ compressCollarTop X) T fun z ↦ hT z.1 _ z.2

/-- **It is a weak equivalence** at every index. -/
theorem isWeakEquivalence_compressPart (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((compressPart hT).app d) := by
  let B := T.set d
  let r : (B : SSet.{0}) ⟶ (B : SSet.{0}) := (compressPart hT).app d
  let G : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    Subfunctor.lift (B.ι ▷ _ ≫ compressCollarMap X d) (by
      rintro L - ⟨z, rfl⟩
      exact hT _ _ z.1.2)
  have hG : G ≫ B.ι = B.ι ▷ _ ≫ compressCollarMap X d := Subfunctor.lift_ι _ _
  have h0 : SSet.ι₀ ≫ compressCollarMap X d = 𝟙 _ :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      compressCollar_zero fun s ↦ Subtype.ext (edgeParam_ι₀ z s)
  have h1 : SSet.ι₁ ≫ compressCollarMap X d = (compressCollarTop X).app d :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      congrArg (fun v ↦ compressCollar v
          (z : StructuredFamily (fieldStructure (collarType X)) _ _ _))
        (ContinuousMap.ext fun s ↦ Subtype.ext (edgeParam_ι₁ z s))
  refine isWeakEquivalence_of_homotopyInverse r (𝟙 _) ?_ ?_
  all_goals simp only [Category.comp_id, Category.id_comp]
  all_goals exact (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := r)
    { h := G
      h₀ := by
        rw [← cancel_mono B.ι, Category.assoc, hG, SSet.ι₀_comp_assoc, h0]
        simp
      h₁ := by
        rw [← cancel_mono B.ι, Category.assoc, hG, SSet.ι₁_comp_assoc, h1]
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }).symm

/-- So it is local. -/
theorem isLocal_compressPart : Local.IsLocal (compressPart hT) :=
  Local.isLocal_of_levelwise (isWeakEquivalence_compressPart hT)

end CobordismSingularities.Collar

/-
The restrictions of a parametrised extension at the parameters.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.FactorizationHomology.KanExtension
import Canon.HomologyTheories.Proofs.KanExtension.SectionColimit
import Canon.HomologyTheories.Proofs.Parametrised.SectionNaturality
import Canon.HomologyTheories.Proofs.Parametrised.SliceProduct

/-!
# Restrictions of parametrised extensions

Let a map out of the product of finitary manifolds with a simplicial set of parameters be
equivalent, over finite pointed sets, to one given by a section with colimit cocones on the
disks at every vertex.  Then at every parameter the restriction is a symmetric monoidal left Kan
extension from disks, so it satisfies excision, as soon as it is symmetric monoidal on disks.

## Main definitions

* `HomologyTheories.atVertex`: the map `x ↦ (x, c)`.

## Main results

* `HomologyTheories.isSymMonFunctor_of_areNaturallyEquivalentOver`
* `HomologyTheories.hasSectionColimit_atVertex_iff`
* `HomologyTheories.isExcisive_atVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

section General

variable {X C V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}}

/-- The map `x ↦ (x, c)` that puts a simplicial set at the parameter `c`. -/
abbrev atVertex (c : C _⦋0⦌) : X ⟶ X ⊗ C :=
  lift (𝟙 X) (SSet.const c)

/-- Putting at a parameter and forgetting the parameter changes nothing over a base. -/
theorem atVertex_fst_comp (c : C _⦋0⦌) : atVertex c ≫ fst X C ≫ π = π := by
  rw [lift_fst_assoc, Category.id_comp]

variable {P : X _⦋0⦌ → Prop}

/-- Putting at a parameter keeps the property of the first coordinate. -/
theorem prodVertices_atVertex (c : C _⦋0⦌) (v : X _⦋0⦌) (hv : P v) :
    prodVertices P C ((atVertex c).app _ v) :=
  hv

/-- The slice over a vertex is right anodyne in the slice over the vertex put at a parameter. -/
theorem rightAnodyne_sliceRestrict_atVertex (c : C _⦋0⦌) (x : X _⦋0⦌) :
    SSet.rightAnodyne (sliceRestrict (atVertex c) (P := prodVertices P C)
      (prodVertices_atVertex (P := P) c) x) := by
  have key : ∀ (y : (X ⊗ C) _⦋0⦌), y = ((x, c) : (X ⊗ C) _⦋0⦌) →
      ∀ f : (Canon.RelativeExtension.slice P x : SSet.{u}) ⟶
        (Canon.RelativeExtension.slice (prodVertices P C) y : SSet.{u}),
      (∀ m σ, (f.app m σ).1.1 = (atVertex c).app _ σ.1.1) → SSet.rightAnodyne f := by
    rintro _ rfl f hf
    have e : f = sliceAt P x c := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ =>
      Subtype.ext (Subtype.ext ((hf m σ).trans (sliceAt_val_eq_app P x c σ).symm))
    rw [e]
    exact rightAnodyne_sliceAt P x c
  exact key _ (lift_id_const_app_vertex x c) _ fun _ _ => rfl

/-- The restriction at a parameter of a map into the simplices with slice sections has a colimit
cocone at a vertex exactly when the map has one at the vertex put at the parameter. -/
theorem hasSectionColimit_atVertex_iff [hq : IsSymmetricMonoidal q]
    (b : X ⊗ C ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = fst X C ≫ π)
    (c : C _⦋0⦌)
    (hbc : ((atVertex c ≫ b) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (x : X _⦋0⦌) :
    HasSectionColimit P (atVertex c ≫ b) hbc x ↔
      HasSectionColimit (prodVertices P C) b hb ((atVertex c).app _ x) := by
  have : Mono (atVertex (X := X) c) := SplitMono.mono ⟨fst X C, lift_fst _ _⟩
  have := mono_sliceRestrict (atVertex c) (P := prodVertices P C)
    (prodVertices_atVertex (P := P) c) x
  exact hasSectionColimit_comp_iff (atVertex c) (prodVertices_atVertex (P := P) c) hq b hb hbc x
    (rightAnodyne_sliceRestrict_atVertex c x)

/-- A map naturally equivalent over finite pointed sets to a symmetric monoidal functor is one. -/
theorem isSymMonFunctor_of_areNaturallyEquivalentOver (hq : InnerFibration q) {F G : X ⟶ V}
    (hF : IsSymMonFunctor π q F) (e : AreNaturallyEquivalentOver q F G) :
    IsSymMonFunctor π q G := by
  refine ⟨?_, fun x hx => e.isCoCartesianEdge hq (hF.2 x hx)⟩
  obtain ⟨-, H, -, h₁, hH, -⟩ := e
  rw [← h₁, Category.assoc, hH, ι₁_fst_assoc, hF.1]

end General

section Manifolds

variable {n : ℕ} {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- Let `G` be equivalent over finite pointed sets to the map of a section with colimit cocones
on the disks at every vertex of the product of the manifolds with the parameters.  If at a
parameter `G` is symmetric monoidal on disks, it is a left Kan extension from disks there, and
satisfies excision. -/
theorem isExcisive_atVertex [hq : IsSymmetricMonoidal q]
    {P : (MfldOp.{u} n) _⦋0⦌ → Prop} (g : MfldOp.{u} n ⊗ C ⟶ elements q)
    (hg : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      fst _ C ≫ MfldOp.proj n)
    (hcol : ∀ z, HasSectionColimit (prodVertices P C) g hg z)
    {G : MfldOp.{u} n ⊗ C ⟶ V} (hG : AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) G)
    (c : C _⦋0⦌)
    (hdisks : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
      ((DiskOp.{u} n).ι ≫ atVertex c ≫ G))
    (hsymmon : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit P b hb x) →
      IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
        ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q) →
      IsSymMonFunctor (MfldOp.proj.{u} n) q (b ≫ elementsToTotal q))
    (hlke : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ M : Mfld.{u} n, HasSectionColimit P b hb (MfldOp.pt M)) →
      LeftKanExtendedFromDisks n q (b ≫ elementsToTotal q))
    (hinv : ∀ {F₁ F₂ : MfldOp.{u} n ⟶ V}, LeftKanExtendedFromDisks n q F₁ →
      AreNaturallyEquivalentOver q F₁ F₂ → LeftKanExtendedFromDisks n q F₂)
    (hexc : ∀ {F : MfldOp.{u} n ⟶ V}, IsSymMonFunctor (MfldOp.proj.{u} n) q F →
      LeftKanExtendedFromDisks n q F → IsExcisive n q F) :
    IsExcisive n q (atVertex c ≫ G) ∧ LeftKanExtendedFromDisks n q (atVertex c ≫ G) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have hb : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      MfldOp.proj n := by
    refine Eq.trans ?_ (atVertex_fst_comp c)
    exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hg))
  have hres : ∀ x, HasSectionColimit P (atVertex c ≫ g) hb x := fun x =>
    (hasSectionColimit_atVertex_iff g hg c hb x).2 (hcol _)
  have e := hG.precomp_of_quasicategory (atVertex c)
  rw [← Category.assoc] at e
  have hsym : IsSymMonFunctor (MfldOp.proj.{u} n) q ((atVertex c ≫ g) ≫ elementsToTotal q) :=
    hsymmon _ hb hres (isSymMonFunctor_of_areNaturallyEquivalentOver hin hdisks
      (e.symm_of_nerve.precomp_of_quasicategory (DiskOp.{u} n).ι))
  have hlkeG := hinv (hlke _ hb fun M => hres _) e
  exact ⟨hexc (isSymMonFunctor_of_areNaturallyEquivalentOver hin hsym e) hlkeG, hlkeG⟩

end Manifolds

end HomologyTheories

end

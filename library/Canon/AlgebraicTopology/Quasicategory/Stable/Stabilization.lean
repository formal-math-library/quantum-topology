import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Sequential colimits and differentiable ∞-categories

The full subcomplex of a simplicial set on a set of vertices, and the functors that it is formed
for: those that preserve terminal objects, that send initial objects to terminal ones, and those of
several variables that are reduced in each. Then colimits of sequences, differentiable ∞-categories
and the category that these form.

The last sections treat t-structures whose coconnective part is closed under colimits of sequences,
homological degrees of complexes, and colimits of commutative monoids that the tensor product
preserves.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Pretriangulated

namespace SSet

/-- The full subcomplex of `X` on the vertices that satisfy `S`: it consists of the simplices all of
whose vertices do. -/
def fullSubcomplex (X : SSet.{u}) (S : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj n := {σ | ∀ f : ⦋0⦌ ⟶ n.unop, S (X.map f.op σ)}
  map {n m} θ σ hσ := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hσ ⊢
    intro f
    have := hσ (f ≫ θ.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this

/-- The map `C ⟶ D` that a vertex of the simplicial set `Fun(C, D)` is. It is inverse to
`SSet.diagramVertex`, which makes a vertex of a map: `SSet.homOfVertex_diagramVertex_eq`,
`SSet.diagramVertex_homOfVertex_eq`. -/
noncomputable def homOfVertex {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) : C ⟶ D :=
  lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ uncurry (yonedaEquiv.symm F)

/-- The map `F` sends terminal objects of `C` to terminal objects of `D`. -/
def PreservesTerminalVertices {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ c : C _⦋0⦌, IsHomTerminal C c → IsHomTerminal D (F.app _ c)

/-- The full subcomplex of `Fun(C, D)` on the functors that preserve terminal objects. -/
noncomputable def funPreservingTerminal (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F => PreservesTerminalVertices (homOfVertex F)

/-- The map `F` sends initial objects of `C` to terminal objects of `D`. -/
def MapsInitialToTerminal {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ c : C _⦋0⦌, IsHomInitial C c → IsHomTerminal D (F.app _ c)

/-- The full subcomplex of `Fun(C, D)` on the functors that send initial objects to terminal
objects. -/
noncomputable def funInitialToTerminal (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F => MapsInitialToTerminal (homOfVertex F)

/-- The map `F` out of the product of the `C i` is reduced in each variable: it sends every vertex
with at least one terminal coordinate to a terminal object of `D`. -/
def IsReducedInEachVariable {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}} (F : ∏ᶜ C ⟶ D) :
    Prop :=
  ∀ x : (∏ᶜ C) _⦋0⦌, (∃ i, IsHomTerminal (C i) ((Pi.π C i).app _ x)) →
    IsHomTerminal D (F.app _ x)

/-- The full subcomplex of the functors from the product of the `C i` to `D` on those that are
reduced in each variable. -/
noncomputable def funReduced {ι : Type u} (C : ι → SSet.{u}) (D : SSet.{u}) :
    ((ihom (∏ᶜ C)).obj D).Subcomplex :=
  fullSubcomplex _ fun F => IsReducedInEachVariable C (homOfVertex F)

/-- The nerve of the ordered set of the natural numbers. A map from it to `X` is a sequence of
arrows `X 0 ⟶ X 1 ⟶ ⋯` in `X` together with their composites. -/
abbrev seqIndex : SSet.{u} := nerve (ULift.{u} ℕ)

/-- Every diagram in `X` that is indexed by the natural numbers has a colimit cocone. -/
def HasSequentialColimits (X : SSet.{u}) : Prop :=
  ∀ p : seqIndex.{u} ⟶ X, ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- The map `F` sends the colimit cocones of diagrams indexed by the natural numbers to colimit
cocones. -/
def PreservesSequentialColimits {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (p : seqIndex.{u} ⟶ X) (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c → MapsToColimit F c

/-- A functor that sends the diagrams in `X` indexed by the natural numbers to their colimits, with
colimit cocones that depend on the diagram as a functor too. -/
structure SequentialColimitFunctor (X : SSet.{u}) where
  /-- The functor that sends a diagram to its colimit. -/
  colim : (ihom seqIndex.{u}).obj X ⟶ X
  /-- The functor that sends a diagram to its colimit cocone, an arrow from the diagram to the
  constant diagram at its colimit. -/
  cocone : (ihom seqIndex.{u}).obj X ⟶ (ihom seqIndex.{u}).obj (sHom Δ[1] X)
  cocone_src : cocone ≫ (ihom seqIndex.{u}).map (X.evVertex 0) =
    (ihom seqIndex.{u}).map X.toEHomStdSimplexZero
  cocone_tgt : cocone ≫ (ihom seqIndex.{u}).map (X.evVertex 1) =
    colim ≫ curry (snd seqIndex.{u} X ≫ X.toEHomStdSimplexZero)
  isColimit (p : seqIndex.{u} ⟶ X) (c : (coconeSpace p) _⦋0⦌) :
    coconeApex c = colim.app _ (diagramVertex p) →
      coconeLegs c = cocone.app _ (diagramVertex p) → IsColimitCocone c

/-- The simplicial set `X` is a differentiable ∞-category: a quasi-category with finite limits and
with colimits of sequences, for which some functor that forms these colimits is left exact. -/
def IsDifferentiable (X : SSet.{u}) : Prop :=
  Quasicategory X ∧ HasFiniteColimits X.op ∧ HasSequentialColimits X ∧
    ∃ L : SequentialColimitFunctor X, IsLeftExact L.colim

/-- The functors between differentiable ∞-categories that preserve terminal objects and colimits of
sequences. -/
def CatDiff.morphisms : MorphismProperty (ObjectProperty.FullSubcategory IsDifferentiable.{u}) :=
  fun _ _ f => PreservesTerminalVertices f.hom ∧ PreservesSequentialColimits f.hom

instance : CatDiff.morphisms.{u}.IsMultiplicative where
  id_mem X := by
    refine ⟨fun x hx => hx, fun p c hc => ?_⟩
    have key : ∀ G : _ ⟶ _, G = 𝟙 _ → MapsToColimit G c := by
      rintro G rfl
      rw [MapsToColimit, Category.comp_id]
      exact ⟨c, by simp, rfl, hc⟩
    exact key _ (by simp)
  comp_mem f g hf hg := by
    refine ⟨fun x hx => hg.1 _ (hf.1 x hx), fun p c hc => ?_⟩
    obtain ⟨c₁, a₁, l₁, h₁⟩ := hf.2 p c hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hg.2 _ c₁ h₁
    rw [ObjectProperty.FullSubcategory.comp_hom, MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- The category of differentiable ∞-categories and of the functors between them that preserve
terminal objects and colimits of sequences. -/
abbrev CatDiff : Type (u + 1) := WideSubcategory CatDiff.morphisms.{u}

end SSet

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects of `t.ge 0` are closed under colimits of sequences: if all `X n` of a sequence with
maps `f n` lie in `t.ge 0` and have a coproduct, then so does every cone `Z` of the endomorphism of
this coproduct that is the identity minus the map that the `f n` induce. -/
def TStructure.IsCompatibleWithSequentialColimits (t : TStructure C) : Prop :=
  ∀ (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) [HasCoproduct X], (∀ n, t.ge 0 (X n)) →
    ∀ (Z : C) (g : ∐ X ⟶ Z) (h : Z ⟶ (∐ X)⟦(1 : ℤ)⟧),
      Triangle.mk (Sigma.desc fun n => Sigma.ι X n - f n ≫ Sigma.ι X (n + 1)) g h ∈ distTriang C →
        t.ge 0 Z

end CategoryTheory.Triangulated

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]
/-- The complexes with homology in homological degrees at least `n` only: they are exact in all
cohomological degrees above `-n`. -/
def homologicalGE (n : ℤ) : ObjectProperty (CochainComplex A ℤ) := fun K => K.IsLE (-n)

/-- The complexes with homology in homological degrees at most `n` only: they are exact in all
cohomological degrees below `-n`. -/
def homologicalLE (n : ℤ) : ObjectProperty (CochainComplex A ℤ) := fun K => K.IsGE (-n)

end CochainComplex

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The objects of the derived category with homology in homological degrees at least `n` only:
those of cohomological degrees at most `-n` for the canonical t-structure. -/
noncomputable def homologicalGE (n : ℤ) : ObjectProperty (DerivedCategory A) :=
  TStructure.t.le (-n)

/-- The objects of the derived category with homology in homological degrees at most `n` only: those
of cohomological degrees at least `-n` for the canonical t-structure. -/
noncomputable def homologicalLE (n : ℤ) : ObjectProperty (DerivedCategory A) :=
  TStructure.t.ge (-n)

end DerivedCategory

namespace CategoryTheory.CommMon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The cocone `c` under the objects that underlie a sequence `A` of commutative monoids becomes a
colimit cocone when any object `Y` is tensored with it on the right. -/
def IsTensorStableColimit (A : ℕ ⥤ CommMon C) (c : Cocone (A ⋙ CommMon.forget C)) : Prop :=
  ∀ Y : C, Nonempty (IsColimit ((tensorRight Y).mapCocone c))

end CategoryTheory.CommMon

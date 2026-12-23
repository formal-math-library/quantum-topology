/-
The morphism spaces of the oriented bordisms as classifying spaces.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.OrientedGroupoid
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Proofs.UnitGroupoid
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.UniversalOrientation
import Canon.Lemmas.HigherCat.ArrowSpaceCorner

/-!
# The morphism spaces of the oriented bordisms

The oriented bordisms between two closed oriented manifolds `x` and `y`, with the diffeomorphisms
that keep the orientation and the ends, form a simplicial groupoid.  Its classifying space is the
space of morphisms from `x` to `y` in the simplicial space of embedded oriented bordisms.

## Main definitions

* `HigherBord.bordismsBetween x y`: the simplicial groupoid of the oriented bordisms from `x` to
  `y`.
* `HigherBord.PBordStr.unitObject hω x`: the closed oriented manifold of an object of the simplicial
  space of bordisms.

## Main results

* `HigherBord.PBordStr.exists_isWeakEquivalence_homSpace`: the spaces of morphisms, for the
  simplicial space of bordisms.
* `HigherBord.PBordStrGamma.exists_isWeakEquivalence_homSpace`: the same for the symmetric monoidal
  category of oriented bordisms.
-/

open Bundle CategoryTheory HigherCat MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open AdditionalLemmas.SegalCompletion (toDiag isWeakEquivalence_toDiag)
open CobordismProgram.Bisimplicial (diag)
open FurtherTheory.AnimatedEquivalence (diagFlip)

attribute [local instance 10] catToReflQuiver

noncomputable section

universe u

/-- The classifying space of a product is the product of the classifying spaces. -/
instance HigherCat.isIso_prodComparison_diagNerve (C D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    IsIso (prodComparison diagNerve C D) := by
  have : ∀ a, IsIso ((prodComparison diagNerve C D).app a) := by
    refine fun a => (isIso_iff_bijective _).2 ⟨fun F G h => ?_, fun p =>
      ⟨Functor.prod' (A := Fin (a.unop.len + 1)) (B := C.obj a) (C := D.obj a) p.1 p.2, rfl⟩⟩
    exact congrArg (fun p : ComposableArrows (C.obj a) a.unop.len ×
      ComposableArrows (D.obj a) a.unop.len => p.1.prod' p.2) h
  exact NatIso.isIso_of_isIso_app _

namespace HigherBord

variable {n d l : ℕ} {k : Fin d → ℕ} {ν Y : Type}

/-- The families of bordisms, in the classifying space of their groupoid. -/
def FamilyKind.toDiagNerve (L : FamilyKind n d k ν Y) :
    L.nerve.obj (op ⦋0⦌) ⟶ diagNerve.obj L.groupoid :=
  toDiag.app L.nerve ≫ (diagFlip L.nerve).inv ≫ diag.map L.nerveIso.hom

theorem FamilyKind.isWeakEquivalence_toDiagNerve (L : FamilyKind n d k ν Y) :
    IsWeakEquivalence L.toDiagNerve :=
  (isWeakEquivalence_toDiag fun N => L.isWeakEquivalence_nerve_map N).comp
    (isWeakEquivalence_of_isIso ((diagFlip L.nerve).inv ≫ diag.map L.nerveIso.hom))

/-- **Scaling to the unit box** is a weak equivalence of classifying spaces. -/
theorem unitKind.isWeakEquivalence_scaleGroupoid :
    IsWeakEquivalence (diagNerve.map (unitKind.scaleGroupoid n d)) := by
  refine (orientedKind n fun _ : Fin d => 0).isWeakEquivalence_toDiagNerve.of_comp_left ?_
  have h : (orientedKind n fun _ : Fin d => 0).toDiagNerve ≫
      diagNerve.map (unitKind.scaleGroupoid n d) =
      (unitKind.scale n d).app (op ⦋0⦌) ≫ (unitKind n d).toDiagNerve := by
    have key : ∀ {l N N'} (p : (orientedKind n fun _ : Fin d => 0).Chain 0 l)
        (α : Fin (N + 1) → Fin 1) (β : Fin (N' + 1) → Fin (N + 1)),
        scaleChain ((p.pull α).pull β) = ((scaleChain p).pull α).pull β := fun p α β => by
      rw [scaleChain_pull, scaleChain_pull]
    exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p =>
      FamilyKind.Families.functor_ext (L := unitKind n d) fun _ => key p _ _
  exact h ▸ unitKind.isWeakEquivalence_scale.comp (unitKind n d).isWeakEquivalence_toDiagNerve

variable (n) in
/-- The pairs of families of oriented bordisms over the unit box. -/
abbrev unitPairs : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} :=
  (unitKind n 1).groupoid ⊗ (unitKind n 1).groupoid

/-- **The oriented bordisms from `x` to `y`**: the simplicial groupoid of the families of oriented
bordisms with isomorphisms from `x` to the first end and from `y` to the last end, and of the
isomorphisms of families that are compatible with these. -/
def bordismsBetween (x y : (unitKind n 1).Families 0) : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} :=
  simplicialUnder (orientedEnds n) ((x, y) : (unitPairs n).obj (op ⦋0⦌))

/-- The bordisms from `x` to `y` form the homotopy fibre of the ends. -/
theorem isHomotopyPullback_unitPairs (z : (unitPairs n).obj (op ⦋0⦌)) :
    IsHomotopyPullback (diagNerve.map (simplicialUnderProj (orientedEnds n) z))
      (diagNerve.map (simplicialUnderArrow (orientedEnds n) z)) (diagNerve.map (orientedEnds n))
      (diagNerve.map (simplicialUnderProj (𝟙 (unitPairs n)) z)) :=
  isHomotopyPullback_simplicialUnder _ _
    (fun l => inferInstanceAs (IsGroupoid
      ((unitKind n 1).Families l.unop.len × (unitKind n 1).Families l.unop.len))) fun l a => by
        obtain ⟨o, ⟨f⟩⟩ := unitKind.exists_hom_const a.1
        obtain ⟨o', ⟨f'⟩⟩ := unitKind.exists_hom_const a.2
        exact ⟨(o, o'), ⟨(f, f')⟩⟩

/-- The identity of an object, as an arrow from this object. -/
def unitPairs.idArrow (z : (unitPairs n).obj (op ⦋0⦌)) :
    (diagNerve.obj (simplicialUnder (𝟙 (unitPairs n)) z)) _⦋0⦌ :=
  (Functor.const (Fin 1)).obj (StructuredArrow.mk (Y := constObj z (op ⦋0⦌)) (𝟙 _))

section Structures

variable {X : Type} [TopologicalSpace X] {E : X → Type}

namespace PBordStr

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {ω : ∀ x, (Fin n → E x) → SignType} (hω : IsUniversalOrientation ω)

/-- The closed oriented manifold of an object of the simplicial space of bordisms, as a bordism over
the unit box. -/
def unitObject (x : NUpleSimplicialSpace.Obj (PBordStr (EuclideanSpace ℝ (Fin n)) E n 1)) :
    (unitKind n 1).Families 0 :=
  unitKind.scaleChain (StableStrSimplex.toOriented hω x)

/-- The objects in the classifying space of the groupoid of bordisms over the unit box. -/
def toUnitGroupoid : (PBordStr (EuclideanSpace ℝ (Fin n)) E n 1).obj (op fun _ => ⦋0⦌) ⟶
    diagNerve.obj (unitKind n 1).groupoid :=
  (toOrientedGroupoid hω 1).app _ ≫ diagNerve.map (unitKind.scaleGroupoid n 1)

theorem isWeakEquivalence_toUnitGroupoid : IsWeakEquivalence (toUnitGroupoid (E := E) hω) :=
  (isWeakEquivalence_toOrientedGroupoid hω _).comp unitKind.isWeakEquivalence_scaleGroupoid

theorem toUnitGroupoid_app_zero
    (x : NUpleSimplicialSpace.Obj (PBordStr (EuclideanSpace ℝ (Fin n)) E n 1)) :
    (toUnitGroupoid hω).app (op ⦋0⦌) x = (Functor.const _).obj (unitObject hω x) := by
  have key : ∀ {N N'} (p : (orientedKind n fun _ : Fin 1 => 0).Chain 0 0)
      (α : Fin (N + 1) → Fin 1) (β : Fin (N' + 1) → Fin (N + 1)) (γ : Fin (N' + 1) → Fin 1),
      unitKind.scaleChain ((p.pull α).pull β) = (unitKind.scaleChain p).pull γ := fun p α β γ => by
    rw [FamilyKind.Chain.pull_pull, unitKind.scaleChain_pull, Subsingleton.elim (α ∘ β) γ]
  exact FamilyKind.Families.functor_ext (L := unitKind n 1) fun _ => key _ _ _ _

open NUpleSimplicialSpace (arrowEnd)

theorem arrowEnd_toUnitGroupoid (i : Fin 2) : arrowEnd _ i ≫ toUnitGroupoid (E := E) hω =
    (toOrientedGroupoid hω 1).app (op fun _ => ⦋1⦌) ≫ diagNerve.map
      ((orientedGroupoid n 1).map (X := op fun _ => ⦋1⦌) (Y := op fun _ => ⦋0⦌)
        (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫
          unitKind.scaleGroupoid n 1) := by
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((toOrientedGroupoid hω 1).naturality _)).trans (Category.assoc _ _ _))

/-- The ends of the bordisms in the classifying spaces. -/
theorem lift_arrowEnd_toUnitGroupoid : lift (arrowEnd _ 0) (arrowEnd _ 1) ≫
    (toUnitGroupoid (E := E) hω ⊗ₘ toUnitGroupoid hω) =
      ((toOrientedGroupoid hω 1).app (op fun _ => ⦋1⦌) ≫ diagNerve.map (orientedEnds n)) ≫
        prodComparison diagNerve (unitKind n 1).groupoid (unitKind n 1).groupoid := by
  rw [prodComparison, lift_map, arrowEnd_toUnitGroupoid, arrowEnd_toUnitGroupoid, Category.assoc,
    comp_lift, comp_lift, ← Functor.map_comp, ← Functor.map_comp, orientedEnds, lift_fst, lift_snd]

/-- The objects in the classifying spaces. -/
theorem lift_const_toUnitGroupoid
    (x y : NUpleSimplicialSpace.Obj (PBordStr (EuclideanSpace ℝ (Fin n)) E n 1))
    {z : (unitPairs n).obj (op ⦋0⦌)} (hz : z = (unitObject hω x, unitObject hω y)) :
    lift (SSet.const x) (SSet.const y) ≫ (toUnitGroupoid hω ⊗ₘ toUnitGroupoid hω) =
      ((SSet.const (unitPairs.idArrow z) : Δ[0] ⟶ _) ≫
        diagNerve.map (simplicialUnderProj (𝟙 (unitPairs n)) z)) ≫
        prodComparison diagNerve (unitKind n 1).groupoid (unitKind n 1).groupoid := by
  have h : constObj z (op ⦋0⦌) = z := by
    rw [constObj, SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    exact congrArg (fun f : (unitPairs n).obj (op ⦋0⦌) ⟶ _ => f.toFunctor.obj z)
      ((unitPairs n).map_id _)
  rw [prodComparison, lift_map, SSet.const_comp, SSet.const_comp, toUnitGroupoid_app_zero,
    toUnitGroupoid_app_zero, SSet.const_comp, comp_lift, SSet.const_comp, SSet.const_comp]
  refine congrArg₂ (fun a b => lift (SSet.const a) (SSet.const b)) ?_ ?_
  · exact congrArg (fun w : (unitPairs n).obj (op ⦋0⦌) => (Functor.const (Fin 1)).obj w.1)
      (hz.symm.trans h.symm)
  · exact congrArg (fun w : (unitPairs n).obj (op ⦋0⦌) => (Functor.const (Fin 1)).obj w.2)
      (hz.symm.trans h.symm)

/-- **The spaces of morphisms are classifying spaces.**  Let `Y` be a simplicial space with Kan
complexes as levels that is weakly equivalent to the simplicial space of bordisms with a structure
for a universal orientation.  Then its space of morphisms between two closed oriented manifolds is
the classifying space of the oriented bordisms between them. -/
theorem exists_isWeakEquivalence_homSpace {Y : NUpleSimplicialSpace.{0} 1}
    {j : PBordStr (EuclideanSpace ℝ (Fin n)) E n 1 ⟶ Y} (hj : ∀ K, IsWeakEquivalence (j.app K))
    [∀ K, SSet.KanComplex (Y.obj K)]
    (x y : NUpleSimplicialSpace.Obj (PBordStr (EuclideanSpace ℝ (Fin n)) E n 1))
    (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ∃ φ : diagNerve.obj (bordismsBetween (unitObject hω x) (unitObject hω y)) ⟶
      (Y.homSpace ((j.app _).app _ x) ((j.app _).app _ y)).obj k, IsWeakEquivalence φ := by
  have hβ := isWeakEquivalence_toUnitGroupoid (E := E) hω
  refine NUpleSimplicialSpace.exists_isWeakEquivalence_homSpace hj x y
    (isHomotopyPullback_unitPairs ((unitObject hω x, unitObject hω y) : (unitPairs n).obj (op ⦋0⦌)))
    (β := (SSet.const (unitPairs.idArrow _) : Δ[0] ⟶ _))
    (γ := (toUnitGroupoid hω ⊗ₘ toUnitGroupoid hω) ≫
      inv (prodComparison diagNerve (unitKind n 1).groupoid (unitKind n 1).groupoid))
    (isWeakEquivalence_toOrientedGroupoid hω _) ?_ (IsWeakEquivalence.comp ?_
      (isWeakEquivalence_of_isIso _)) ?_ ?_ k
  · refine (isWeakEquivalence_toUnit_simplicialUnder _).of_comp_right ?_
    have : IsIso ((SSet.const (unitPairs.idArrow _) : Δ[0] ⟶ _) ≫
        toUnit (diagNerve.obj (simplicialUnder (𝟙 (unitPairs n))
          ((unitObject hω x, unitObject hω y) : (unitPairs n).obj (op ⦋0⦌))))) :=
      Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
    exact isWeakEquivalence_of_isIso _
  · rw [MonoidalCategory.tensorHom_def]
    exact (hβ.tensor_right _).comp (hβ.tensor_left _)
  · rw [← Category.assoc, IsIso.comp_inv_eq]
    exact lift_arrowEnd_toUnitGroupoid hω
  · rw [← Category.assoc, IsIso.comp_inv_eq]
    exact lift_const_toUnitGroupoid hω x y rfl

end PBordStr

namespace PBordStrGamma

variable [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The structured bordisms as tuples with one entry. -/
def ofEntry : PBordStr (EuclideanSpace ℝ (Fin n)) E n d ⟶
    (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj (1 : ℕ) where
  app K :=
    { app L := TypeCat.ofHom fun q => ⟨(q.1.1, fun _ => q.1.2), by
        obtain ⟨r, σ, hI, hG⟩ := q.2
        exact ⟨⟨r, fun _ => ⟨σ, hI, hG⟩⟩, Subsingleton.pairwise⟩⟩
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The only entry of a tuple with one entry. -/
def entry {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj (1 : ℕ)).obj K).obj L) :
    ((PBordStr (EuclideanSpace ℝ (Fin n)) E n d).obj K).obj L :=
  ⟨(p.1.1, p.1.2 0), by
    obtain ⟨⟨r, h⟩, -⟩ := p.2
    obtain ⟨σ, hI, hG⟩ := h 0
    exact ⟨r, σ, hI, hG⟩⟩

theorem ofEntry_entry {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d).obj (1 : ℕ)).obj K).obj L) :
    (ofEntry.app K).app L (entry p) = p :=
  Subtype.ext (Prod.ext rfl (funext fun i => congrArg p.1.2 (Subsingleton.elim 0 i)))

instance (K : (Fin d → SimplexCategory)ᵒᵖ) : IsIso ((ofEntry (n := n) (E := E)).app K) := by
  have : ∀ L, IsIso (((ofEntry (n := n) (E := E)).app K).app L) := fun L =>
    (isIso_iff_bijective _).2 ⟨fun p q h => congrArg entry h, fun p => ⟨entry p, ofEntry_entry p⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- **The morphism spaces of the oriented bordisms are classifying spaces.**  The space of morphisms
between two closed oriented manifolds, in the category of oriented bordisms, is the classifying
space of the oriented bordisms between them. -/
theorem exists_isWeakEquivalence_homSpace
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] (hE : IsOrientationBundle n E) :
    ∃ (ω : ∀ x, (Fin n → E x) → SignType) (hω : IsUniversalOrientation ω),
      ∀ {Y : NUpleSimplicialSpace.{0} 1}
        {j : (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n 1).obj (1 : ℕ) ⟶ Y}
        (_ : ∀ K, IsWeakEquivalence (j.app K)) (_ : ∀ K, SSet.KanComplex (Y.obj K))
        (x y : NUpleSimplicialSpace.Obj
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n 1).obj (1 : ℕ)))
        (k : (Fin 0 → SimplexCategory)ᵒᵖ),
        ∃ φ : diagNerve.obj (bordismsBetween (PBordStr.unitObject hω (entry x))
            (PBordStr.unitObject hω (entry y))) ⟶
          (Y.homSpace ((j.app _).app _ x) ((j.app _).app _ y)).obj k, IsWeakEquivalence φ := by
  obtain ⟨ω, hω⟩ := hE.exists_isUniversalOrientation
  refine ⟨ω, hω, fun {Y j} hj hY x y k => ?_⟩
  have h : ∀ z, ((ofEntry ≫ j).app (op (zeroIndex 1))).app (op ⦋0⦌) (entry z) =
      (j.app (op (zeroIndex 1))).app (op ⦋0⦌) z := fun z =>
    congrArg ((j.app (op (zeroIndex 1))).app (op ⦋0⦌)) (ofEntry_entry z)
  have hφ := PBordStr.exists_isWeakEquivalence_homSpace hω (j := ofEntry ≫ j)
    (fun K => (isWeakEquivalence_of_isIso (ofEntry.app K)).comp (hj K)) (entry x) (entry y) k
  rwa [h, h] at hφ

end PBordStrGamma

end Structures

end HigherBord

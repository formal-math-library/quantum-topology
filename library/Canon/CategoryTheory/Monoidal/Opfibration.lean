import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.CategoryTheory.Monoidal.Symmetric.Lax
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Pi.Basic


universe w w' u v

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] (p : C ⥤ D)

structure CocartesianLifts where
  obj {d₁ d₂ : D} (α : d₁ ⟶ d₂) (c : p.Fiber d₁) : C
  hom {d₁ d₂ : D} (α : d₁ ⟶ d₂) (c : p.Fiber d₁) : Fiber.fiberInclusion.obj c ⟶ obj α c
  isStronglyCocartesian {d₁ d₂ : D} (α : d₁ ⟶ d₂) (c : p.Fiber d₁) :
    p.IsStronglyCocartesian α (hom α c)

attribute [instance] CocartesianLifts.isStronglyCocartesian

class IsOpfibration : Prop where
  exists_isStronglyCocartesian {d : D} (c : C) (α : p.obj c ⟶ d) :
    ∃ (c' : C) (f : c ⟶ c'), p.IsStronglyCocartesian α f

variable {p} in
noncomputable def CocartesianLifts.pushforward (L : p.CocartesianLifts) {d₁ d₂ : D} (α : d₁ ⟶ d₂) :
    p.Fiber d₁ ⥤ p.Fiber d₂ where
  obj c := Fiber.mk (IsHomLift.codomain_eq p α (L.hom α c))
  map {c c'} φ := Fiber.homMk p d₂ (IsStronglyCocartesian.map p α (L.hom α c) (g := 𝟙 d₂)
    (Category.comp_id α).symm (Fiber.fiberInclusion.map φ ≫ L.hom α c'))
  map_id c := by
    apply Fiber.hom_ext
    have : p.IsHomLift (𝟙 d₂) (𝟙 (L.obj α c)) :=
      IsHomLift.id (IsHomLift.codomain_eq p α (L.hom α c))
    change IsStronglyCocartesian.map p α (L.hom α c) (g := 𝟙 d₂)
        (Category.comp_id α).symm (Fiber.fiberInclusion.map (𝟙 c) ≫ L.hom α c) = 𝟙 (L.obj α c)
    exact (IsStronglyCocartesian.map_uniq p α (L.hom α c) _ _ (𝟙 _)
      (by simp only [Functor.map_id, Category.id_comp, Category.comp_id])).symm
  map_comp {c c' c''} φ ψ := by
    apply Fiber.hom_ext
    change IsStronglyCocartesian.map p α (L.hom α c) (g := 𝟙 d₂)
        (Category.comp_id α).symm (Fiber.fiberInclusion.map (φ ≫ ψ) ≫ L.hom α c'') =
      IsStronglyCocartesian.map p α (L.hom α c) (g := 𝟙 d₂)
        (Category.comp_id α).symm (Fiber.fiberInclusion.map φ ≫ L.hom α c') ≫
      IsStronglyCocartesian.map p α (L.hom α c') (g := 𝟙 d₂)
        (Category.comp_id α).symm (Fiber.fiberInclusion.map ψ ≫ L.hom α c'')
    exact (IsStronglyCocartesian.map_uniq p α (L.hom α c) _ _ _
      (by simp only [Functor.map_comp, Category.assoc, IsStronglyCocartesian.fac_assoc,
        IsStronglyCocartesian.fac])).symm

noncomputable def CocartesianLifts.segalMap {E : Type u} [Category.{w} E]
    {q : E ⥤ SimplexCategoryᵒᵖ} (L : q.CocartesianLifts) (n : ℕ) :
    q.Fiber (op ⦋n⦌) ⥤ (Fin n → q.Fiber (op ⦋1⦌)) :=
  Functor.pi' fun i => L.pushforward (SimplexCategory.mkOfSucc i).op

def SatisfiesSegalCondition {E : Type u} [Category.{w} E] (q : E ⥤ SimplexCategoryᵒᵖ) : Prop :=
  q.IsOpfibration ∧ ∀ (L : q.CocartesianLifts) (n : ℕ), (L.segalMap n).IsEquivalence

end CategoryTheory.Functor

namespace SSet

def fiberSubcomplex {C D : SSet.{u}} (p : C ⟶ D) (d : D _⦋0⦌) : C.Subcomplex :=
  (Subcomplex.ofSimplex d).preimage p

structure CocartesianPushforward {C D : SSet.{u}} (p : C ⟶ D) (α : Δ[1] ⟶ D) where
  functor : (fiberSubcomplex p (yonedaEquiv (stdSimplex.δ 1 ≫ α)) : SSet.{u}) ⟶
    fiberSubcomplex p (yonedaEquiv (stdSimplex.δ 0 ≫ α))
  transport : Δ[1] ⊗ (fiberSubcomplex p (yonedaEquiv (stdSimplex.δ 1 ≫ α)) : SSet.{u}) ⟶ C
  transport_zero : lift (const (yonedaEquiv (stdSimplex.δ 1))) (𝟙 _) ≫ transport = Subcomplex.ι _
  transport_one :
    lift (const (yonedaEquiv (stdSimplex.δ 0))) (𝟙 _) ≫ transport = functor ≫ Subcomplex.ι _
  transport_comp : transport ≫ p = fst _ _ ≫ α
  isCocartesianEdge (x : (fiberSubcomplex p (yonedaEquiv (stdSimplex.δ 1 ≫ α)) : SSet.{u}) _⦋0⦌) :
    IsCocartesianEdge p (yonedaEquiv (lift (𝟙 Δ[1]) (const x) ≫ transport))

def trivialMonoidal : deltaOpNerve.{u} ⟶ deltaOpNerve.{u} :=
  𝟙 _

def PreservesCocartesianEdges {S M N : SSet.{u}} (p : M ⟶ S) (q : N ⟶ S) (E : S _⦋1⦌ → Prop)
    (F : M ⟶ N) : Prop :=
  F ≫ q = p ∧ PreservesCocartesianEdgesOver E p q F

abbrev IsLaxMonoidal {M N : SSet.{u}} (p : M ⟶ deltaOpNerve.{u}) (q : N ⟶ deltaOpNerve.{u})
    (F : M ⟶ N) : Prop :=
  PreservesCocartesianEdges p q IsInertDeltaOpEdge F

abbrev IsMonoidal {M N : SSet.{u}} (p : M ⟶ deltaOpNerve.{u}) (q : N ⟶ deltaOpNerve.{u})
    (F : M ⟶ N) : Prop :=
  PreservesCocartesianEdges p q (fun _ => True) F

noncomputable def funOver {S M N : SSet.{u}} (p : M ⟶ S) (q : N ⟶ S) (E : S _⦋1⦌ → Prop) :
    (relativeFunctorSpace p q).Subcomplex :=
  edgePreservingFunctors p q (fun e => IsCocartesianEdge p e ∧ E (p.app _ e)) (IsCocartesianEdge q)

noncomputable abbrev laxSymmetricMonoidalFunctors {M N : SSet.{u}} (p : M ⟶ finPointedNerve.{u})
    (q : N ⟶ finPointedNerve.{u}) : (relativeFunctorSpace p q).Subcomplex :=
  funOver p q fun e => FinPointed.inert e.down.hom

end SSet

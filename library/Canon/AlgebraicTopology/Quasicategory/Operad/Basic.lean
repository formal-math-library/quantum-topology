import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.CategoryTheory.Monoidal.Symmetric.Lax
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

structure FinEmb : Type where
  card : ℕ

instance : Category FinEmb where
  Hom a b := Fin a.card ↪ Fin b.card
  id _ := Function.Embedding.refl _
  comp f g := f.trans g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev FinEmb.emb {a b : FinEmb} (f : a ⟶ b) : Fin a.card ↪ Fin b.card := f

namespace FinPointed

def inertFunctor : FinEmbᵒᵖ ⥤ FinPointed where
  obj I := FinPointed.of I.unop.card
  map f := FinPointed.ofPartial (Function.partialInv (FinEmb.emb f.unop))
  map_id I := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some j => exact Function.partialInv_left (FinEmb.emb (𝟙 I.unop)).injective j))
  map_comp f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some j =>
      refine Option.ext fun k => ?_
      change Function.partialInv ((FinEmb.emb f.unop) ∘ (FinEmb.emb g.unop)) j = some k ↔
        (Function.partialInv (FinEmb.emb f.unop) j).bind
          (Function.partialInv (FinEmb.emb g.unop)) = some k
      have hf := (FinEmb.emb f.unop).injective
      have hg := (FinEmb.emb g.unop).injective
      rw [(hf.comp hg).isPartialInv k j, Option.bind_eq_some_iff]
      exact ⟨fun h => ⟨_, (hf.isPartialInv _ j).2 h, (hg.isPartialInv k _).2 rfl⟩,
        fun ⟨a, ha, hk⟩ => by
          rw [Function.comp_apply, (hg.isPartialInv k a).1 hk]; exact (hf.isPartialInv a j).1 ha⟩))

def surjective : MorphismProperty FinPointed := fun _ Y f =>
  ∀ y : Option (Fin Y), ∃ x, f.hom.toFun x = y

end FinPointed

namespace FinEmb

def jointlySurjective : Precoverage FinEmb where
  coverings J := {R | ∀ j : Fin J.card, ∃ (I : FinEmb) (f : I ⟶ J), R f ∧ j ∈ Set.range (emb f)}

def topology : GrothendieckTopology FinEmb := jointlySurjective.toGrothendieck

end FinEmb

end CategoryTheory

namespace SSet

abbrev finStarVertex (n : ℕ) : finPointedNerve.{u} _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (FinPointed.of n))

abbrev finStarEdge {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    finPointedNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

variable {O : SSet.{u}}

def IsDiscreteRelativeLimit {S : SSet.{u}} (p : O ⟶ S) (x : O _⦋0⦌) {n : ℕ}
    (e : Fin n → O _⦋1⦌) : Prop :=
  ∀ (k : ℕ) (ω₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ O)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ O)) (τ₀ : Δ[k + 1] ⟶ S)
    (τ : Fin n → (Δ[k + 2] ⟶ S)),
    (∀ v : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌,
      v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) → ω₀.app _ v = x) →
    (∀ i, (σ i).app _ (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
      (Fin.last (k + 2)) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) = e i) →
    (∀ i m (s : (∂Δ[k + 1] : SSet.{u}).obj m) (t : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}).obj m),
      t.1 = (stdSimplex.δ (Fin.last (k + 2))).app m s.1 → (σ i).app m t = ω₀.app m s) →
    ∂Δ[k + 1].ι ≫ τ₀ = ω₀ ≫ p → (∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ τ i = σ i ≫ p) →
    (∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ τ i = τ₀) →
    ∃ ω : Δ[k + 1] ⟶ O, ∂Δ[k + 1].ι ≫ ω = ω₀ ∧ ω ≫ p = τ₀ ∧ ∀ i, ∃ σ' : Δ[k + 2] ⟶ O,
      Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' = σ i ∧ σ' ≫ p = τ i ∧
        stdSimplex.δ (Fin.last (k + 2)) ≫ σ' = ω

def IsInfinityOperad (p : O ⟶ finPointedNerve.{u}) : Prop :=
  innerFibrations p ∧
  (∀ (x : O _⦋0⦌) (g : finPointedNerve.{u} _⦋1⦌), FinPointed.inert g.down.hom →
    finPointedNerve.δ 1 g = p.app _ x →
      ∃ e : O _⦋1⦌, O.δ 1 e = x ∧ p.app _ e = g ∧ IsCocartesianEdge p e) ∧
  (∀ (n : ℕ) (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), p.app _ x = finStarVertex n →
    (∀ i, O.δ 1 (e i) = x ∧ p.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
      IsCocartesianEdge p (e i)) → IsDiscreteRelativeLimit p x e) ∧
  ∀ (n : ℕ) (c : Fin n → O _⦋0⦌), (∀ i, p.app _ (c i) = finStarVertex 1) →
    ∃ (x : O _⦋0⦌) (e : Fin n → O _⦋1⦌), p.app _ x = finStarVertex n ∧ ∀ i, O.δ 1 (e i) = x ∧
      O.δ 0 (e i) = c i ∧ p.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
        IsCocartesianEdge p (e i)

variable (p : O ⟶ finPointedNerve.{u})

def IsInertOver (e : O _⦋1⦌) : Prop :=
  FinPointed.inert (p.app _ e).down.hom ∧ IsCocartesianEdge p e

def IsActiveOver (e : O _⦋1⦌) : Prop := FinPointed.IsActive (p.app _ e).down.hom

def Subcomplex.largestWith (X : SSet.{u}) (n : ℕ) (R : X _⦋n⦌ → Prop) : X.Subcomplex :=
  sSup {A | ∀ s ∈ A.obj (op ⦋n⦌), R s}

def activeSubcategory : O.Subcomplex := Subcomplex.largestWith O 1 (IsActiveOver p)

def edgeOfArrowVertex (v : ((ihom Δ[1]).obj O) _⦋0⦌) : O _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (yonedaEquiv.symm v))

def activeArrowCategory : ((ihom Δ[1]).obj O).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsActiveOver p (edgeOfArrowVertex v)

def IsMultimorphism (e : O _⦋1⦌) : Prop :=
  IsActiveOver p e ∧ p.app _ (O.δ 0 e) = finStarVertex 1

abbrev underlyingCategory : SSet.{u} := fiber p (finStarVertex 1)

abbrev Color : Type u := (underlyingCategory p) _⦋0⦌

def IsUnitalOperad : Prop := ∃ v : O _⦋0⦌, p.app _ v = finStarVertex 0 ∧ IsHomInitial O v

def nonunitalSuboperad : O.Subcomplex :=
  Subcomplex.largestWith O 1 fun e => FinPointed.surjective (p.app _ e).down.hom

def IsNonunitalAlgebra {C : SSet.{u}} (q : C ⟶ finPointedNerve.{u})
    (A : (nonunitalSuboperad p : SSet.{u}) ⟶ C) : Prop :=
  A ≫ q = (nonunitalSuboperad p).ι ≫ p ∧
    ∀ e, IsInertOver ((nonunitalSuboperad p).ι ≫ p) e → IsInertOver q (A.app _ e)

def trivialSuboperad : O.Subcomplex := Subcomplex.largestWith O 1 (IsInertOver p)

end SSet

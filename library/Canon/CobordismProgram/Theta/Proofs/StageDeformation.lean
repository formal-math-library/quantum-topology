import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.Submanifolds.Proofs.FamilySpace
import Canon.Lemmas.CobordismProgram.SphereGamma.Interleaving
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Deformations into subclasses at later stages

A sequence of spaces of families, and inside each the families all of whose members satisfy a
condition: the smaller spaces have the same colimit when a family over a simplex with boundary of
members satisfying the condition deforms, at some later stage, to one satisfying it, keeping it on
the boundary.

## Main results

* `CobordismProgram.Theta.isWeakEquivalence_colimMap_of_stage_deformations`
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CobordismProgram.Submanifolds CobordismProgram.SphereGamma
open Canon (TopologicalSimplex)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Theta

/-- Stages of families satisfying a condition induce a weak equivalence of colimits when families
deform into the condition at later stages. -/
theorem isWeakEquivalence_colimMap_of_stage_deformations {A : ℕ ⥤ SSet.{0}} {M : ℕ → Type}
    (G : ∀ n, FamilyClass (M n)) (p : ∀ n, M n → Prop)
    (step : ∀ n, (G n).space ⟶ (G (n + 1)).space) (f : A ⟶ Functor.ofSequence step)
    (hA : ∀ n, ∃ e : A.obj n ⟶ ((G n).sub (p n)).space,
      IsIso e ∧ e ≫ FamilyClass.inclHom (fun _ hv ↦ hv.1) = f.app n)
    (hdef : ∀ (n l : ℕ) (v : (G n).space _⦋l⦌), (∀ s, (∃ j, s.1 j = 0) → p n (v.1 s)) →
      ∃ (m : ℕ) (hm : n ≤ m) (W : TopologicalSimplex l × unitInterval → M m),
        (G m).IsMember W ∧ (∀ s, W (s, 0) =
          (((Functor.ofSequence step).map (homOfLE hm)).app _ v : (G m).space _⦋l⦌).1 s) ∧
        (∀ s, p m (W (s, 1))) ∧ ∀ z, (∃ j, z.1.1 j = 0) → p m (W z)) :
    HigherCat.IsWeakEquivalence (colimMap f) := by
  choose e he hef using hA
  have hcA := colimit.isColimit A
  have hcB := colimit.isColimit (Functor.ofSequence step)
  have hkanA : ∀ n, SSet.KanComplex (A.obj n) := fun n ↦ by
    have := ((G n).sub (p n)).kanComplex_space
    have := he n
    exact isFibrant_of_fibration (e n)
  have hkanB : ∀ n, SSet.KanComplex ((Functor.ofSequence step).obj n) := fun n ↦
    (G n).kanComplex_space
  have : SSet.KanComplex (colimit A) := kanComplex_pt hcA
  have : SSet.KanComplex (colimit (Functor.ofSequence step)) := kanComplex_pt hcB
  let B := Functor.ofSequence step
  have hg : ∀ n, colimit.ι A n ≫ colimMap f = f.app n ≫ colimit.ι B n := fun n ↦ ι_colimMap f n
  rw [← HigherCat.Bridge.isWeakEquivalence_iff]
  refine Canon.isWeakEquivalence_of_deformed_lifts (colimMap f)
    (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.fst _ _)
    (by simp [SSet.ι₀]) (by simp [SSet.ι₀])
    (CartesianMonoidalCategory.whiskerRight_fst _ _) fun l σ τ hστ ↦ ?_
  obtain ⟨a, σ', rfl⟩ := exists_stage hcA σ
  obtain ⟨b, τ', rfl⟩ := exists_stage hcB τ
  let σ₁ := σ' ≫ A.map (homOfLE (le_max_left a b))
  let τ₁ := τ' ≫ B.map (homOfLE (le_max_right a b))
  have hσ₁ : σ₁ ≫ colimit.ι A _ = σ' ≫ colimit.ι A a := by simp [σ₁, colimit.w]
  have hτ₁ : τ₁ ≫ colimit.ι B _ = τ' ≫ colimit.ι B b := by simp [τ₁, colimit.w]
  obtain ⟨n, hn, heq⟩ := exists_stage_eq hcB (σ₁ ≫ f.app _) (∂Δ[l].ι ≫ τ₁) (by
    show (σ₁ ≫ f.app _) ≫ colimit.ι B _ = (∂Δ[l].ι ≫ τ₁) ≫ colimit.ι B _
    rw [Category.assoc, ← hg, reassoc_of% hσ₁, Category.assoc, hτ₁]
    simpa [B] using hστ)
  let σ₂ := σ₁ ≫ A.map (homOfLE hn)
  let τ₂ : Δ[l] ⟶ (G n).space := τ₁ ≫ B.map (homOfLE hn)
  have h₂ : σ₂ ≫ f.app n = ∂Δ[l].ι ≫ τ₂ := by
    simp only [σ₂, Category.assoc]
    rw [f.naturality, ← Category.assoc]
    exact heq.trans (Category.assoc _ _ _)
  -- the family over the simplex satisfies the condition on the boundary
  have hb : ∀ s, (∃ j, s.1 j = 0) → p n ((SSet.yonedaEquiv τ₂).1 s) := fun s hs ↦
    (FamilyClass.isMember_boundary (F := (G n).sub (p n)) (G := G n) (fun _ hv ↦ hv.1)
      (σ₂ ≫ e n) τ₂ (by rw [Category.assoc, hef n]; exact h₂)).2 ⟨s, hs⟩
  obtain ⟨m, hm, W, hW, hW₀, hW₁, hWb⟩ := hdef n l (SSet.yonedaEquiv τ₂) hb
  let τ₃ : Δ[l] ⟶ (G m).space := τ₂ ≫ B.map (homOfLE hm)
  let σ₃ := σ₂ ≫ A.map (homOfLE hm)
  have h₃ : σ₃ ≫ f.app m = ∂Δ[l].ι ≫ τ₃ := by
    simp only [σ₃, τ₃, Category.assoc, f.naturality]
    rw [reassoc_of% h₂]
    rfl
  obtain ⟨L, H, S, hS₀, hS₁, hH₀, hH₁, hHS⟩ :=
    FamilyClass.exists_deformedLift (F := (G m).sub (p m)) (G := G m) (fun _ hv ↦ hv.1)
      (σ₃ ≫ e m) τ₃ (by rw [Category.assoc, hef m]; exact h₃) W hW
      (fun s ↦ (hW₀ s).trans (congrArg (fun x : (G m).space _⦋l⦌ ↦ x.1 s)
        (SSet.yonedaEquiv_comp τ₂ (B.map (homOfLE hm))).symm))
      ⟨(G m).comp hW ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)), hW₁⟩
      ⟨(G m).comp hW (⟨fun z ↦ (z.1.1, z.2), by fun_prop⟩ :
        C({s : TopologicalSimplex l // ∃ j, s.1 j = 0} × unitInterval,
          TopologicalSimplex l × unitInterval)), fun z ↦ hWb _ z.1.2⟩
  have := he m
  let ιB : (G m).space ⟶ colimit B := colimit.ι B m
  have hιA : ∀ {K : SSet.{0}} (q : K ⟶ ((G m).sub (p m)).space),
      q ≫ inv (e m) ≫ colimit.ι A m ≫ colimMap f =
        q ≫ FamilyClass.inclHom (F := (G m).sub (p m)) (G := G m) (fun _ hv ↦ hv.1) ≫ ιB :=
    fun q ↦ by
      rw [hg m]
      refine congrArg (q ≫ ·) ((IsIso.inv_comp_eq _).2 ?_)
      rw [← Category.assoc, hef m]
      rfl
  have hιτ : τ₃ ≫ ιB = τ' ≫ colimit.ι B b := by
    show (((τ' ≫ B.map _) ≫ B.map _) ≫ B.map _) ≫ colimit.ι B m = _
    simp [colimit.w]
  have fst₁ {X Y : SSet.{0}} (q : X ⟶ Y) :
      q ≫ SSet.ι₁ ≫ CartesianMonoidalCategory.fst Y Δ[1] = q := by simp [SSet.ι₁]
  refine ⟨L ≫ inv (e m) ≫ colimit.ι A m, H ≫ ιB,
    S ≫ inv (e m) ≫ colimit.ι A m, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reassoc_of% hS₀, fst₁, IsIso.hom_inv_id_assoc]
    simp [σ₃, σ₂, σ₁, colimit.w]
  · rw [reassoc_of% hS₁]
  · rw [reassoc_of% hH₀, fst₁, hιτ]
    rfl
  · rw [reassoc_of% hH₁, Category.assoc, Category.assoc, hιA]
  · rw [reassoc_of% hHS, Category.assoc, Category.assoc, hιA]

end CobordismProgram.Theta

import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.MorphismClass
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightUnit

/-!
# Identities among exhaustive cells

An identity is the only class that composites leave alone. So where every 2-morphism is that of a
bimodule functor and functors compose, the identity of a bimodule category is that of the identity
functor; and where every 1-morphism is that of a bimodule category and these compose by relative
tensor products, the identity of a finite tensor category is its regular bimodule category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

attribute [local instance] BimoduleCategory.regular

namespace MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object}

/-- The degenerate triangle at the first vertex exhibits a morphism as its composite with an
identity. -/
theorem isComposite_degeneracy_zero (f : (Hom x y).Object) :
    IsComposite (identity x) f f (degeneracy 0 f.1) := by
  have comp : ∀ {θ θ' : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌}, θ = θ' →
      Object.map (X.slice.map θ.op) f.1 = Object.map (X.slice.map θ'.op) f.1 := by
    rintro θ _ rfl
    rfl
  have face_eq : ∀ (i : Fin 3), face i (degeneracy 0 f.1) =
      Object.map (X.slice.map (SimplexCategory.δ i ≫ SimplexCategory.σ 0).op) f.1 := fun i ↦ by
    rw [op_comp, Functor.map_comp]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ((face_eq 2).trans (comp (θ' := SimplexCategory.σ 0 ≫ SimplexCategory.δ 1)
      (by decide))).trans ?_
    have hs : face 1 f.1 = objectSimplex x (MultiSimplex.zero n) := by
      obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 f.2.1
      rw [Subsingleton.elim θ (𝟙 _), op_id, CategoryTheory.Functor.map_id] at hθ
      exact hθ.symm
    rw [op_comp, Functor.map_comp]
    exact (congrArg (degeneracy 0) hs).trans (degeneracy_degenerate x 0)
  · refine ((face_eq 0).trans (comp (θ' := 𝟙 _) (by decide))).trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  · refine ((face_eq 1).trans (comp (θ' := 𝟙 _) (by decide))).trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl

end MultiSimplicialSpace

open MultiSimplicialSpace

/-- Composing with an identity functor changes nothing. -/
theorem BimoduleFunctor.comp_id_eq {k : Type w} [Field k]
    {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    F.comp (BimoduleFunctor.id k C.carrier D.carrier N.carrier) = F := by
  obtain ⟨G, hG, ⟨⟩, ⟨⟩, h⟩ := F
  unfold BimoduleFunctor.comp BimoduleFunctor.id
  congr 1 <;> congr 1 <;> (try congr 1) <;> funext c m <;>
    first
      | exact Category.id_comp _
      | exact Category.comp_id _

namespace TensorMoritaCells

variable {k : Type w} [Field k] {Z : GammaSpace.{w} 3} (A : TensorMoritaCells k Z)

/-- Where every endomorphism of a bimodule category is a functor and functors compose, its identity
is the identity functor. -/
theorem identity_bimodule_eq (hZ : IsInjectivelyFibrant Z) {C D : FiniteTensorCat.{w, w, w + 1} k}
    (hS : (firstLine' (Hom (A.obj C) (A.obj D))).IsSegalSpace)
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (hE : Function.Surjective
      fun F : BimoduleFunctor k C.carrier D.carrier M.carrier M.carrier ↦
        SSet.π₀.mk (A.functor F))
    (hcomp : ∀ F G : BimoduleFunctor k C.carrier D.carrier M.carrier M.carrier,
      ∃ σ, IsComposite (A.functor F) (A.functor G) (A.functor (F.comp G)) σ) :
    SSet.π₀.mk (identity (A.bimodule M)) =
      SSet.π₀.mk (A.functor (M := M) (N := M)
        (BimoduleFunctor.id k C.carrier D.carrier M.carrier)) := by
  obtain ⟨F, hF⟩ := hE (SSet.π₀.mk (identity (A.bimodule M)))
  obtain ⟨σ, hσ⟩ := hcomp F (BimoduleFunctor.id k C.carrier D.carrier M.carrier)
  rw [F.comp_id_eq] at hσ
  exact hF.symm.trans (hσ.π₀_mk_eq' (isInjectivelyFibrant_hom _ _
    (hZ.gammaLevel (SegalGamma.mk 1))) hS (isComposite_degeneracy_zero _) hF rfl)

/-- Where every endomorphism of a finite tensor category is a bimodule category and these compose by
relative tensor products, its identity is its regular bimodule category. -/
theorem identity_obj_eq (hZ : IsInjectivelyFibrant Z) (hS : (firstLine' (Z.level 1)).IsSegalSpace)
    (C : FiniteTensorCat.{w, w, w + 1} k)
    (hE : Function.Surjective fun M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier C.carrier ↦
      SSet.π₀.mk (A.bimodule M))
    (hcomp : ∀ {M N R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier C.carrier}
      (B : BimoduleBalancedFunctor k C.carrier C.carrier C.carrier M.carrier N.carrier R.carrier),
      B.toBalancedFunctor.IsRelativeTensor →
        ∃ σ, IsComposite (A.bimodule M) (A.bimodule N) (A.bimodule R) σ) :
    SSet.π₀.mk (identity (A.obj C)) =
      SSet.π₀.mk (A.bimodule (FiniteTensorCat.regularBimodule k C)) := by
  obtain ⟨M, hM⟩ := hE (SSet.π₀.mk (identity (A.obj C)))
  obtain ⟨σ, hσ⟩ := hcomp (M := M) (N := FiniteTensorCat.regularBimodule k C) (R := M)
    (rightActionBimoduleBalanced k C.carrier C.carrier M.carrier)
    (isRelativeTensor_rightActionBalanced k C.carrier C.carrier M.carrier)
  exact hM.symm.trans (hσ.π₀_mk_eq' (hZ.gammaLevel (SegalGamma.mk 1)) hS
    (isComposite_degeneracy_zero _) hM rfl)

end TensorMoritaCells

end Canon

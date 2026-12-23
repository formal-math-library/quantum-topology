/-
Natural equivalences between functors into homology theories, from equivalences of their values.
-/
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.InfinityCat.TruthValues

/-!
# Natural equivalences of functors into homology theories

An equivalence over pointed finite sets between the maps of two variables of two functors into
homology theories is an invertible natural transformation between the two functors.

## Main results

* `HomologyTheories.eq_of_whiskerLeft_evalHomologyTheory`
* `HomologyTheories.areNaturallyEquivalent_of_evalHomologyTheory`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FactorizationHomology

namespace HomologyTheories

noncomputable section

variable (n : ℕ) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
  {C : SSet.{u + 1}}

/-- A functor into homology theories is determined by its map of two variables. -/
theorem eq_of_whiskerLeft_evalHomologyTheory {φ ψ : C ⟶ (HomologyTheory n q).obj}
    (h : (MfldOp.{u} n ◁ φ) ≫ evalHomologyTheory n q =
      (MfldOp.{u} n ◁ ψ) ≫ evalHomologyTheory n q) : φ = ψ :=
  (cancel_mono ((fullSubcomplex _ _).ι ≫ (FunTensor (MfldOp.proj.{u} n) q).ι)).1
    (MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_natural_left _ _).trans
      (h.trans (MonoidalClosed.uncurry_natural_left _ _).symm)))

/-- The restriction at a vertex of the map of two variables of a functor into homology theories
is the theory that the functor takes there. -/
theorem lift_const_whiskerLeft_evalHomologyTheory (φ : C ⟶ (HomologyTheory n q).obj)
    (c : C _⦋0⦌) :
    lift (𝟙 _) (SSet.const c) ≫ (MfldOp.{u} n ◁ φ) ≫ evalHomologyTheory n q =
      HomologyTheory.toHom n q (φ.app _ c) := by
  rw [lift_whiskerLeft_assoc, const_comp, lift_const_evalHomologyTheory]

/-- Functors into homology theories whose maps of two variables are equivalent over pointed
finite sets are naturally equivalent. -/
theorem areNaturallyEquivalent_of_evalHomologyTheory {φ ψ : C ⟶ (HomologyTheory n q).obj}
    (h : AreNaturallyEquivalentOver q ((MfldOp.{u} n ◁ φ) ≫ evalHomologyTheory n q)
      ((MfldOp.{u} n ◁ ψ) ≫ evalHomologyTheory n q)) :
    AreNaturallyEquivalent φ ψ := by
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have hbase : ∀ χ : C ⟶ (HomologyTheory n q).obj,
      ((MfldOp.{u} n ◁ χ) ≫ evalHomologyTheory n q) ≫ q = fst _ _ ≫ MfldOp.proj n := fun χ => by
    rw [Category.assoc, evalHomologyTheory_comp_proj, whiskerLeft_fst_assoc]
  have hA : ∀ (j : C ⟶ C ⊗ Δ[1]) (χ : C ⟶ (HomologyTheory n q).obj),
      (MfldOp.{u} n ◁ j) ≫ (α_ (MfldOp.{u} n) C Δ[1]).inv ≫ H =
          (MfldOp.{u} n ◁ χ) ≫ evalHomologyTheory n q →
        ∀ c, IsExcisive n q
          (lift (𝟙 _) (SSet.const (j.app _ c)) ≫ (α_ (MfldOp.{u} n) C Δ[1]).inv ≫ H) := by
    intro j χ hj c
    have e : lift (𝟙 _) (SSet.const (j.app _ c)) ≫ (α_ (MfldOp.{u} n) C Δ[1]).inv ≫ H =
        HomologyTheory.toHom n q (χ.app _ c) := by
      rw [← lift_const_whiskerLeft_evalHomologyTheory n q χ c, ← hj, lift_whiskerLeft_assoc,
        const_comp]
    rw [e]
    exact (vertex_mem_fullSubcomplex_iff _).1 (χ.app _ c).2
  have e₀ : (MfldOp.{u} n ◁ ι₀) ≫ (α_ (MfldOp.{u} n) C Δ[1]).inv = ι₀ := by
    ext m x <;> rfl
  have e₁ : (MfldOp.{u} n ◁ ι₁) ≫ (α_ (MfldOp.{u} n) C Δ[1]).inv = ι₁ := by
    ext m x <;> rfl
  have g₀ : (MfldOp.{u} n ◁ ι₀) ≫ (α_ (MfldOp.{u} n) C Δ[1]).inv ≫ H =
      (MfldOp.{u} n ◁ φ) ≫ evalHomologyTheory n q := by rw [reassoc_of% e₀, h₀]
  have g₁ : (MfldOp.{u} n ◁ ι₁) ≫ (α_ (MfldOp.{u} n) C Δ[1]).inv ≫ H =
      (MfldOp.{u} n ◁ ψ) ≫ evalHomologyTheory n q := by rw [reassoc_of% e₁, h₁]
  obtain ⟨T, hT⟩ := exists_toHomologyTheory n q ((α_ (MfldOp.{u} n) C Δ[1]).inv ≫ H)
    (by rw [Category.assoc, hq, hbase]; ext m x; rfl)
    (fun z => by
      obtain hz | hz := cylinder_vertex_cases z
      · exact hz ▸ hA _ φ g₀ z.1
      · exact hz ▸ hA _ ψ g₁ z.1)
  refine ⟨T, eq_of_whiskerLeft_evalHomologyTheory n q ?_,
    eq_of_whiskerLeft_evalHomologyTheory n q ?_, ?_⟩
  · rw [whiskerLeft_comp, Category.assoc, hT, g₀]
  · rw [whiskerLeft_comp, Category.assoc, hT, g₁]
  have : Quasicategory (NFin.{u + 1}) := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isInvertibleTransformation_homologyTheory T ?_
  have e : (α_ (MfldOp.{u} n) C Δ[1]).hom ≫ MonoidalClosed.uncurry (T ≫ (fullSubcomplex _ _).ι ≫
      (FunTensor (MfldOp.proj.{u} n) q).ι) = H := by
    rw [← Iso.eq_inv_comp]
    exact (MonoidalClosed.uncurry_natural_left _ _).trans hT
  exact e.symm ▸ hH

end

end HomologyTheories

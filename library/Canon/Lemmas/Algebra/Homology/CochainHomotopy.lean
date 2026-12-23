import Mathlib.Algebra.Homology.CochainComplexOpposite

/-!
# Homotopies of chain complexes as homotopies of cochain complexes

Chain complexes indexed by the integers are cochain complexes up to the sign of the degrees, and
maps between them are homotopic exactly when those of the cochain complexes are.

## Main definitions

* `MainEquivalence.cochainHomotopy`, `MainEquivalence.cochainHomotopyEquiv`: from chain complexes.
* `MainEquivalence.homotopyOfCochainComplex`, `MainEquivalence.homotopyEquivOfCochainComplex`: to
  chain complexes.
-/

universe v u

open CategoryTheory Limits ChainComplex

noncomputable section

namespace MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] {L L' : ChainComplex C ℤ}

/-- Homotopic maps of chain complexes are homotopic as maps of cochain complexes. -/
def cochainHomotopy {φ ψ : L ⟶ L'} (H : Homotopy φ ψ) : Homotopy
    ((cochainComplexEquivalence C).functor.map φ) ((cochainComplexEquivalence C).functor.map ψ) :=
  let E := cochainComplexEquivalence C
  let h (i j : ℤ) : (E.functor.obj L).X i ⟶ (E.functor.obj L').X j := H.hom (-i) (-j)
  { hom := h
    zero := fun i j hij => H.zero _ _ fun h => hij (by
      simp only [ComplexShape.up_Rel, ComplexShape.down_Rel] at h ⊢; omega)
    comm := fun i => by
      have h₁ : (ComplexShape.down ℤ).Rel (-i) (-(i + 1)) := by
        simp only [ComplexShape.down_Rel]; omega
      have h₂ : (ComplexShape.down ℤ).Rel (-(i - 1)) (-i) := by
        simp only [ComplexShape.down_Rel]; omega
      rw [dNext_eq h (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
        prevD_eq h (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
      exact (H.comm (-i)).trans (by rw [dNext_eq _ h₁, prevD_eq _ h₂]; rfl) }

/-- Homotopy equivalent chain complexes are homotopy equivalent as cochain complexes. -/
def cochainHomotopyEquiv (e : HomotopyEquiv L L') :
    HomotopyEquiv ((cochainComplexEquivalence C).functor.obj L)
      ((cochainComplexEquivalence C).functor.obj L') where
  hom := (cochainComplexEquivalence C).functor.map e.hom
  inv := (cochainComplexEquivalence C).functor.map e.inv
  homotopyHomInvId := (Homotopy.ofEq (Functor.map_comp _ _ _).symm).trans
    ((cochainHomotopy e.homotopyHomInvId).trans (.ofEq (CategoryTheory.Functor.map_id _ _)))
  homotopyInvHomId := (Homotopy.ofEq (Functor.map_comp _ _ _).symm).trans
    ((cochainHomotopy e.homotopyInvHomId).trans (.ofEq (CategoryTheory.Functor.map_id _ _)))

/-- Maps of chain complexes are homotopic when they are as maps of cochain complexes. -/
def homotopyOfCochainComplex {φ ψ : L ⟶ L'} (H : Homotopy
    ((cochainComplexEquivalence C).functor.map φ) ((cochainComplexEquivalence C).functor.map ψ)) :
    Homotopy φ ψ :=
  let E := cochainComplexEquivalence C
  let a (i : ℤ) : L.X i ⟶ (E.functor.obj L).X (-i) := (E.unitIso.hom.app L).f i
  let b (i : ℤ) : (E.functor.obj L').X (-i) ⟶ L'.X i := (E.unitIso.inv.app L').f i
  { hom := fun i j => a i ≫ H.hom (-i) (-j) ≫ b j
    zero := fun i j hij => by
      rw [H.zero (-i) (-j) fun h => hij (by
        simp only [ComplexShape.up_Rel, ComplexShape.down_Rel] at h ⊢; omega), zero_comp, comp_zero]
    comm := fun i => by
      have hc (φ : L ⟶ L') : φ.f i = a i ≫ (E.functor.map φ).f (-i) ≫ b i :=
        HomologicalComplex.congr_hom (((Iso.eq_comp_inv (E.unitIso.app L')).2
          (E.unitIso.hom.naturality φ)).trans (Category.assoc _ _ _)) i
      have ha : a i ≫ (E.functor.obj L).d (-i) (-(i - 1)) = L.d i (i - 1) ≫ a (i - 1) :=
        (E.unitIso.hom.app L).comm i (i - 1)
      have hb : b (i + 1) ≫ L'.d (i + 1) i = (E.functor.obj L').d (-(i + 1)) (-i) ≫ b i :=
        (E.unitIso.inv.app L').comm (i + 1) i
      have h₁ : (ComplexShape.up ℤ).Rel (-i) (-(i - 1)) := by
        simp only [ComplexShape.up_Rel]; omega
      have h₂ : (ComplexShape.up ℤ).Rel (-(i + 1)) (-i) := by
        simp only [ComplexShape.up_Rel]; omega
      rw [hc φ, hc ψ, H.comm (-i), dNext_eq _ h₁, prevD_eq _ h₂,
        dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl)]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hb]
      rw [← reassoc_of% ha] }

/-- Chain complexes are homotopy equivalent when they are as cochain complexes. -/
def homotopyEquivOfCochainComplex (e : HomotopyEquiv ((cochainComplexEquivalence C).functor.obj L)
    ((cochainComplexEquivalence C).functor.obj L')) : HomotopyEquiv L L' where
  hom := (cochainComplexEquivalence C).fullyFaithfulFunctor.preimage e.hom
  inv := (cochainComplexEquivalence C).fullyFaithfulFunctor.preimage e.inv
  homotopyHomInvId := homotopyOfCochainComplex ((Homotopy.ofEq (by simp)).trans
    (e.homotopyHomInvId.trans (.ofEq (by simp))))
  homotopyInvHomId := homotopyOfCochainComplex ((Homotopy.ofEq (by simp)).trans
    (e.homotopyInvHomId.trans (.ofEq (by simp))))

end MainEquivalence
end

/-
The comparison of a bimonad given by conjugation coends with the central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad
import Canon.Lemmas.CategoryTheory.CentralMonad.Comparison
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizerRMatrix

/-!
# Recognition of the central Hopf monad

* `CategoryTheory.Centralizer.Structure.exists_iso_of_conjCoend`: a bimonad with the structure of
  a family of conjugation coends is isomorphic to the central Hopf monad.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Centralizer.Structure

open CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- A monad with an opmonoidal functor whose structure maps are those of a family `K` of
conjugation coends, up to isomorphisms `w`, is isomorphic to the central Hopf monad: by an
opmonoidal isomorphism carrying the R-matrix to that of `K` and with the given components on the
universal families. -/
theorem exists_iso_of_conjCoend {Z : Centralizer C} (s : Z.Structure)
    (M : Monad C) [M.toFunctor.OplaxMonoidal] (K : ∀ V : C, ConjCoend V)
    (w : ∀ V, (K V).T ≅ M.obj V)
    (hmap : ∀ {V W : C} (f : V ⟶ W),
      CentralMonad.map K f ≫ (w W).hom = (w V).hom ≫ M.map f)
    (hη : ∀ V, (K V).ι ≫ (w V).hom = M.η.app V)
    (hμ : ∀ V, mu K V ≫ (w V).hom =
      (CentralMonad.map K (w V).hom ≫ (w (M.obj V)).hom) ≫ M.μ.app V)
    (hδ : ∀ V W, comul K V W ≫ ((w V).hom ⊗ₘ (w W).hom) =
      (w (V ⊗ W)).hom ≫ Functor.OplaxMonoidal.δ M.toFunctor V W)
    (hε : comulUnit K = (w (𝟙_ C)).hom ≫ Functor.OplaxMonoidal.η M.toFunctor) :
    ∃ e : s.toMonad ≅ M, Monad.IsBimonadHom e.hom ∧
      (∀ X Y, s.rMatrix X Y ≫ (e.hom.app Y ⊗ₘ e.hom.app X) =
        CentralMonad.rMatrix K X Y ≫ ((w Y).hom ⊗ₘ (w X).hom)) ∧
      (∀ V, e.hom.app V = cmpHom Z.conjCoend K V ≫ (w V).hom) ∧
      ∀ (V : Center C) (r : M.obj V.1 ⟶ V.1),
        (w V.1).hom ≫ r = actionOfBraiding K V.2 →
          e.hom.app V.1 ≫ r = actionOfBraiding Z.conjCoend V.2 := by
  refine ⟨MonadIso.mk (NatIso.ofComponents (fun V => cmp Z.conjCoend K V ≪≫ w V)
    fun {V W} f => ?_) (fun V => ?_) (fun V => ?_), ⟨fun V W => ?_, ?_⟩, fun X Y => ?_,
    fun V => rfl, fun V r hr => ?_⟩
  · show Z.map f ≫ cmpHom Z.conjCoend K W ≫ (w W).hom =
      (cmpHom Z.conjCoend K V ≫ (w V).hom) ≫ M.map f
    rw [map_eq, cmp_natural_assoc, hmap, Category.assoc]
  · show s.η.app V ≫ cmpHom Z.conjCoend K V ≫ (w V).hom = _
    rw [η_app]
    exact (ι_cmp_assoc Z.conjCoend K V _).trans (hη V)
  · show s.μ.app V ≫ cmpHom Z.conjCoend K V ≫ (w V).hom =
      (Z.map (cmpHom Z.conjCoend K V ≫ (w V).hom) ≫
        cmpHom Z.conjCoend K (M.obj V) ≫ (w (M.obj V)).hom) ≫ M.μ.app V
    rw [μ_app, map_eq, CentralMonad.map_comp, ← Category.assoc (mu _ _), mu_cmp]
    simp only [Category.assoc]
    erw [cmp_natural_assoc Z.conjCoend K (w V).hom]
    simp only [hμ, Category.assoc]
  · show (cmpHom Z.conjCoend K (V ⊗ W) ≫ (w (V ⊗ W)).hom) ≫ _ =
      s.δ V W ≫ ((cmpHom Z.conjCoend K V ≫ (w V).hom) ⊗ₘ (cmpHom Z.conjCoend K W ≫ (w W).hom))
    rw [δ_eq, ← MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc (comul _ V W),
      comul_cmp]
    simp only [Category.assoc, hδ]
  · show (cmpHom Z.conjCoend K (𝟙_ C) ≫ (w (𝟙_ C)).hom) ≫ _ = s.ε
    rw [Category.assoc, ← hε, ε_eq, comulUnit_cmp]
  · show s.rMatrix X Y ≫
      ((cmpHom Z.conjCoend K Y ≫ (w Y).hom) ⊗ₘ (cmpHom Z.conjCoend K X ≫ (w X).hom)) = _
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, rMatrix_eq, ← Category.assoc]
    exact congrArg (· ≫ _) (rMatrix_cmp Z.conjCoend K X Y)
  · show (cmpHom Z.conjCoend K V.1 ≫ (w V.1).hom) ≫ r = _
    rw [Category.assoc, hr, cmp_actionOfBraiding]

end CategoryTheory.Centralizer.Structure

import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CellMaps
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Levels of maps out of the walking cells

In a globular injectively fibrant space the levels at the vertex of the first index do not depend
on the later index, so the maps out of the walking cells have the same levels as the space.

## Main results

* `HigherFusion.SplitColimits.isWeakEquivalence_cellLevel`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

/-- The level at the vertex of the first index of a fold Segal space is essentially constant. -/
theorem isEssentiallyConstant_curry_zero {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (h : IsNFoldSegal X) : IsEssentiallyConstant (X.curry.obj (op ⦋0⦌)) := by
  have e : consAt n ⦋0⦌ ⋙ freezeFunctor 0 (zeroIndex (n + 1)) = consAt n ⦋0⦌ := by
    refine Functor.pi_ext _ _ fun j => ?_
    induction j using Fin.cases with
    | zero => simp [freezeFunctor]; rfl
    | succ j => simp [freezeFunctor]; rfl
  intro y
  have h' : HigherCat.IsWeakEquivalence (((consAt n ⦋0⦌ ⋙ freezeFunctor 0
      (zeroIndex (n + 1))).op ⋙ X).map (toZero y).op) :=
    (h.2 0 (zeroIndex (n + 1))).isWeakEquivalence_map consAt_zeroIndex
      ((consAt n ⦋0⦌).map (toZero y))
  rw [e] at h'
  exact h'

variable {R : MultiSimplicialSpace.{0} 2}

/-- The powers of weak equivalences at the vertices are weak equivalences. -/
theorem isWeakEquivalence_vertexPower_map {D D' : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (g : D ⟶ D') (hg : ∀ l, Canon.IsWeakEquivalence (g.app l)) (p : SplitIndex 1) :
    Canon.IsWeakEquivalence (((vertexPower 1).map g).app p) := by
  let proj : ∀ (E : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (i : Fin (p.1.unop.len + 1)),
      ((vertexPower 1).obj E).obj p ⟶ E.obj p.2 := fun E i =>
    { app := fun q => ↾fun f => f i }
  let hlim : ∀ E, IsLimit (Fan.mk _ (proj E)) := fun E => Fan.IsLimit.mk _
    (fun s => { app := fun q => ↾fun x i => (s.proj i).app q x
                naturality := fun q q' θ => by
                  ext x
                  exact funext fun i => NatTrans.naturality_apply (s.proj i) θ x })
    (fun s i => rfl) fun s m hm => by
      ext q x
      exact funext fun i => ConcreteCategory.congr_hom (NatTrans.congr_app (hm i) q) x
  let e := fun E => (hlim E).conePointUniqueUpToIso (productIsProduct _)
  have h : ((vertexPower 1).map g).app p ≫ (e D').hom =
      (e D).hom ≫ Limits.Pi.map fun _ => g.app p.2 := by
    refine Pi.hom_ext _ _ fun i => ?_
    have he : ∀ E, (e E).hom ≫ Pi.π _ i = proj E i := fun E =>
      (hlim E).conePointUniqueUpToIso_hom_comp (productIsProduct _) ⟨i⟩
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, he, reassoc_of% (he D)]
    rfl
  rw [← Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso (e D').hom), h,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso (e D).hom)]
  exact Canon.isWeakEquivalence_piMap _ fun _ => hg _

/-- **The levels of the maps out of the walking cells.** In a globular injectively fibrant space
they are those of the space. -/
theorem isWeakEquivalence_cellLevel (hR : IsInjectivelyFibrant R) (hg : IsNFoldSegal R)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((cellLevel (R := R)).app k) := by
  have hs : ∀ p : SplitIndex 1,
      HigherCat.IsWeakEquivalence ((cellLevel (R := R)).app
        ((splitEquivalence 1).functor.obj p)) := fun p => by
    have hX : IsInjectivelyFibrant (split R) := hR.comp_equivalence (splitEquivalence 1)
    have hX₀ : IsInjectivelyFibrant ((vertexRestriction 1).obj (split R)) :=
      hX.of_adjunction (constFirstAdjunction 1)
    have sq := (isPullback_cellMaps (R := R)).map ((evaluation _ SSet.{0}).obj p)
    have : Fibration (((vertexPowerAdjunction 1).unit.app (split R)).app p) :=
      (isInjectiveFibration_vertexPower_unit hX).fibration_app _
    have := (hX₀.of_adjunction (vertexPowerAdjunction 1)).kanComplex_obj p
    have hd : ∀ l, Canon.IsWeakEquivalence ((objectsDegeneracy R).app l) := fun l =>
      (Bridge.isWeakEquivalence_iff _).2 (isEssentiallyConstant_curry_zero hg l.unop)
    have kC : SSet.KanComplex (((vertexPower 1).obj (objectsDiagram R)).obj p) :=
      (hX₀.of_adjunction (vertexPowerAdjunction 1)).kanComplex_obj
        (p.1, op (MultiSimplex.zero 1))
    obtain ⟨g, hg₁, hg₂⟩ := ((Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_vertexPower_map _ hd p)).exists_homotopyInverse
    exact isWeakEquivalence_of_isPullback_of_homotopyInverse
      (p := ((vertexPowerAdjunction 1).unit.app (split R)).app p) g hg₁ hg₂ sq
  have hk : (splitEquivalence 1).functor.obj
      (op (k.unop 0), op fun j => k.unop j.succ) = k := by
    refine congrArg op (funext fun j => ?_)
    induction j using Fin.cases <;> rfl
  exact hk ▸ hs _

end HigherFusion.SplitColimits

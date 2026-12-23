import Canon.CobordismProgram.Realisation.Proofs.Comparison
import Canon.Lemmas.HigherCat.NUplePi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Realisations of `Γ`-objects

For a diagram `A` of n-uple simplicial spaces and one `D` of spaces, with Kan levels, the coherent
maps from the realisation of `A` to `D` are weakly equivalent to those from `A` to the constant
diagrams on `D`, by a map natural in both.  The realisation of a levelwise special `Γ`-object is
special.

## Main results

* `CobordismProgram.constantComparison A D`, with `isWeakEquivalence_constantComparison`,
  `constantComparison_precomp`, `constantComparison_postcomp`.
* `CobordismProgram.isWeakEquivalence_pi_lift_realisation`.
-/

open CategoryTheory Simplicial Opposite Limits
open HigherCat (NUpleSimplicialSpace coherentNat)

namespace CobordismProgram

variable {n : ℕ} {E : Type} [SmallCategory E]

/-- The diagonal of an uncurried diagram is the levelwise realisation. -/
def uncurryDiagonalIso (A : E ⥤ NUpleSimplicialSpace.{0} n) :
    (diagonalAlongOver (diagonalIndex n) E).obj (Functor.uncurry.obj A) ≅ A ⋙ realisation n :=
  NatIso.ofComponents
    (fun e => (realisation n).mapIso (NatIso.ofComponents (fun _ => Iso.refl _) fun {k k'} f => by
      change (A.map (𝟙 e)).app k ≫ (A.obj e).map f ≫ 𝟙 _ = 𝟙 _ ≫ (A.obj e).map f
      rw [A.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp, Category.comp_id]))
    fun {e e'} g => by
      refine ((realisation n).map_comp _ _).symm.trans (Eq.trans ?_ ((realisation n).map_comp _ _))
      refine congrArg (realisation n).map (NatTrans.ext (funext fun k => ?_))
      change ((A.map g).app k ≫ (A.obj e').map (𝟙 k)) ≫ 𝟙 _ = 𝟙 _ ≫ (A.map g).app k
      rw [(A.obj e').map_id, Category.comp_id, Category.comp_id, Category.id_comp]

/-- The pullback of a diagram of spaces as the uncurried diagram of constant n-uple spaces. -/
def constantUncurryIso (n : ℕ) (D : E ⥤ SSet.{0}) :
    forgetIndex n E ⋙ D ≅
      Functor.uncurry.obj (D ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
    change D.map f.1 ≫ 𝟙 _ = 𝟙 _ ≫ D.map f.1 ≫ 𝟙 _
    rw [Category.id_comp]

variable (A : E ⥤ NUpleSimplicialSpace.{0} n) (D : E ⥤ SSet.{0})

/-- The comparison of coherent maps out of the realisation of `A` with coherent maps from `A` to
constant n-uple simplicial spaces. -/
noncomputable def constantComparison :
    coherentNat (A ⋙ realisation n) D ⟶
      coherentNat (Functor.uncurry.obj A)
        (Functor.uncurry.obj (D ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ)) :=
  coherentNat.precomp (uncurryDiagonalIso A).hom D ≫ comparison n (Functor.uncurry.obj A) D ≫
    coherentNat.postcomp _ (constantUncurryIso n D).hom

/-- The comparison is a weak equivalence for Kan levels. -/
theorem isWeakEquivalence_constantComparison (hD : ∀ e, SSet.KanComplex (D.obj e)) :
    HigherCat.IsWeakEquivalence (constantComparison A D) := by
  have h₁ : IsIso (coherentNat.precomp (uncurryDiagonalIso A).hom D) :=
    ⟨coherentNat.precomp (uncurryDiagonalIso A).inv D,
      by rw [← coherentNat.precomp_comp, Iso.inv_hom_id, coherentNat.precomp_id],
      by rw [← coherentNat.precomp_comp, Iso.hom_inv_id, coherentNat.precomp_id]⟩
  have h₂ : IsIso (coherentNat.postcomp (Functor.uncurry.obj A) (constantUncurryIso n D).hom) :=
    ⟨coherentNat.postcomp _ (constantUncurryIso n D).inv,
      by rw [← coherentNat.postcomp_comp, Iso.hom_inv_id, coherentNat.postcomp_id],
      by rw [← coherentNat.postcomp_comp, Iso.inv_hom_id, coherentNat.postcomp_id]⟩
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_comparison _ hD).comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- The comparison is natural in the source. -/
theorem constantComparison_precomp {A' : E ⥤ NUpleSimplicialSpace.{0} n} (α : A' ⟶ A) :
    coherentNat.precomp (Functor.whiskerRight α (realisation n)) D ≫ constantComparison A' D =
      constantComparison A D ≫ coherentNat.precomp (Functor.uncurry.map α) _ := by
  have e : (diagonalAlongOver (diagonalIndex n) E).map (Functor.uncurry.map α) ≫
      (uncurryDiagonalIso A).hom =
        (uncurryDiagonalIso A').hom ≫ Functor.whiskerRight α (realisation n) := by
    refine NatTrans.ext (funext fun e => ?_)
    refine ((realisation n).map_comp _ _).symm.trans
      (Eq.trans ?_ ((realisation n).map_comp _ _))
    refine congrArg (realisation n).map (NatTrans.ext (funext fun k => ?_))
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h : coherentNat.precomp (Functor.uncurry.map α) (forgetIndex n E ⋙ D) ≫
      coherentNat.postcomp (Functor.uncurry.obj A') (constantUncurryIso n D).hom =
      coherentNat.postcomp (Functor.uncurry.obj A) (constantUncurryIso n D).hom ≫
        coherentNat.precomp (Functor.uncurry.map α) _ := by
    ext l φ
    exact Subtype.ext (HigherCat.CoherentFamily.precomp_postcomp _ _ φ.1).symm
  simp only [constantComparison, Category.assoc]
  rw [← h, ← reassoc_of% (comparison_precomp (Functor.uncurry.map α) D),
    ← Category.assoc (coherentNat.precomp (Functor.whiskerRight α _) D),
    ← coherentNat.precomp_comp, ← e, coherentNat.precomp_comp, Category.assoc]

/-- The comparison is natural in the target. -/
theorem constantComparison_postcomp {D' : E ⥤ SSet.{0}} (β : D ⟶ D') :
    coherentNat.postcomp (A ⋙ realisation n) β ≫ constantComparison A D' =
      constantComparison A D ≫ coherentNat.postcomp _
        (Functor.uncurry.map (Functor.whiskerRight β (Functor.const _))) := by
  have e : Functor.whiskerLeft (forgetIndex n E) β ≫ (constantUncurryIso n D').hom =
      (constantUncurryIso n D).hom ≫
        Functor.uncurry.map (Functor.whiskerRight β (Functor.const _)) :=
    NatTrans.ext (funext fun x => (Category.comp_id _).trans (Category.id_comp _).symm)
  have h : coherentNat.postcomp (A ⋙ realisation n) β ≫
      coherentNat.precomp (uncurryDiagonalIso A).hom D' =
      coherentNat.precomp (uncurryDiagonalIso A).hom D ≫ coherentNat.postcomp _ β := by
    ext l φ
    exact Subtype.ext (HigherCat.CoherentFamily.precomp_postcomp _ _ φ.1)
  simp only [constantComparison, Category.assoc]
  rw [reassoc_of% h, reassoc_of% (comparison_postcomp (Functor.uncurry.obj A) β),
    ← coherentNat.postcomp_comp, e, coherentNat.postcomp_comp]

variable {D}

/-- The realisation of a map of n-uple simplicial spaces that is a weak equivalence at every
multi-index is a weak equivalence. -/
theorem isWeakEquivalence_realisation {X X' : NUpleSimplicialSpace.{0} n} (α : X ⟶ X')
    (h : ∀ k, HigherCat.IsWeakEquivalence (α.app k)) :
    HigherCat.IsWeakEquivalence ((realisation n).map α) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_realisation_map α fun k =>
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 (h k))

/-- The realisation preserves limits. -/
instance preservesLimitsOfShape_realisation (n : ℕ) (J : Type) [SmallCategory J] :
    PreservesLimitsOfShape J (realisation.{0} n) :=
  preservesLimitsOfShape_of_evaluation _ _ fun q =>
    preservesLimitsOfShape_of_natIso (F := (evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{0}).obj
        ((diagonalIndex n).op.obj q) ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj q)
      (Iso.refl (realisation.{0} n ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj q))

/-- If a family of maps out of an n-uple simplicial space gives weak equivalences into the
products at every multi-index, so do their realisations. -/
theorem isWeakEquivalence_pi_lift_realisation {ι : Type} {X : NUpleSimplicialSpace.{0} n}
    {Y : ι → NUpleSimplicialSpace.{0} n} (g : ∀ i, X ⟶ Y i)
    (h : ∀ k, HigherCat.IsWeakEquivalence (Pi.lift fun i => (g i).app k)) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i => (realisation n).map (g i)) := by
  have h' := isWeakEquivalence_realisation (Pi.lift g) fun k =>
    (HigherCat.isWeakEquivalence_pi_lift_app_iff Y g k).2 (h k)
  rw [← map_lift_piComparison (realisation n) Y X g]
  exact h'.comp (HigherCat.isWeakEquivalence_of_isIso _)

end CobordismProgram

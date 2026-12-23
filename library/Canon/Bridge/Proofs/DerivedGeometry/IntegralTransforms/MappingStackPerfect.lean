import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectInvariance
import Canon.Lemmas.AlgebraicTopology.KanRealization.MinimalProd
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.IntegralTransform.FiniteSimplicialInduction
import Canon.Lemmas.IntegralTransform.Surface.Proofs.SurfaceStacks

/-!
# Mapping stacks out of finite spaces are perfect

Let `f : X ⟶ S` be a map of perfect stacks and suppose fibre products of perfect stacks are
perfect.  The mapping stack over `S` out of the empty space is `S`, that out of a contractible
space is `X`, and gluing spaces along monomorphisms gives fibre products of mapping stacks.  So
the mapping stack out of any space weakly equivalent to a finite simplicial set is perfect, as
Ben-Zvi, Francis and Nadler use for the pieces of a surface (Corollary 6.8).

## Main results

* `SSet.prop_sigmaObj`: properties of finite coproducts.
* `DerivedGeometry.Prestack.isEquivalenceOver_mappingStackPointEval`: maps out of a point.
* `DerivedGeometry.Prestack.isPerfectQC_mappingStackOver_of_finite`: finite simplicial sets.
* `DerivedGeometry.Prestack.isPerfectQC_mappingStackOver`: spaces of finite homotopy type.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite SSet InfinityCat IntegralTransform.Surface

noncomputable section

namespace SSet

/-- A property of simplicial sets closed under isomorphisms that holds of initial objects and
passes to binary coproducts passes to finite coproducts. -/
theorem prop_sigmaObj (P : ObjectProperty SSet.{u}) [P.IsClosedUnderIsomorphisms]
    (h₀ : ∀ A, IsInitial A → P A) (h₂ : ∀ A B, P A → P B → P (A ⨿ B)) {J : Type u} [Finite J]
    (Y : J → SSet.{u}) (hY : ∀ j, P (Y j)) : P (∐ Y) := by
  refine Finite.induction_empty_option
    (P := fun J => ∀ Y : J → SSet.{u}, (∀ j, P (Y j)) → P (∐ Y))
    (fun {α β} e ih Y hY => P.prop_of_iso (Sigma.whiskerEquiv e fun j => Iso.refl (Y (e j)))
      (ih _ fun j => hY _))
    (fun Y _ => h₀ _ (IsInitial.ofUniqueHom (fun W => Sigma.desc fun j => j.elim)
      fun W m => Sigma.hom_ext _ _ fun j => j.elim))
    (fun {α} _ ih Y hY => ?_) J Y hY
  let i : ∀ o : Option α, Y o ⟶ (∐ fun j => Y (some j)) ⨿ Y none := fun o => match o with
    | some j => Sigma.ι (fun j => Y (some j)) j ≫ coprod.inl
    | none => coprod.inr
  refine P.prop_of_iso
    { hom := coprod.desc (Sigma.desc fun j => Sigma.ι Y (some j)) (Sigma.ι Y none)
      inv := Sigma.desc i
      hom_inv_id := ?_
      inv_hom_id := ?_ } (h₂ _ _ (ih _ fun j => hY _) (hY none))
  · refine coprod.hom_ext (Sigma.hom_ext _ _ fun j => ?_) ?_
    · rw [coprod.inl_desc_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
    · rw [coprod.inr_desc_assoc, Sigma.ι_desc, Category.comp_id]
  · refine Sigma.hom_ext _ _ fun o => ?_
    rw [Sigma.ι_desc_assoc, Category.comp_id]
    cases o with
    | none => exact coprod.inr_desc _ _
    | some j => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coprod.inl_desc _ _)).trans
        (Sigma.ι_desc _ _))

end SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- Evaluation at the point of a power by a point. -/
def powerUnitEval (X : Prestack k) :
    InfinityCat.fibrewisePower (𝟙_ SSet.{u + 1}) X.obj ⟶ X.obj :=
  Over.homMk ((λ_ _).inv ≫ fibrewisePower.ev _ X.obj) (by
    rw [Category.assoc, fibrewisePower.ev_hom, ← leftUnitor_hom, Iso.inv_hom_id_assoc])

instance isIso_powerUnitEval (X : Prestack k) : IsIso (powerUnitEval X) := by
  refine ⟨fibrewisePower.lift (λ_ X.obj.left).hom (by rw [leftUnitor_hom]), ?_, ?_⟩
  · refine fibrewisePower.hom_ext ?_
    rw [powerUnitEval, Over.comp_left, MonoidalCategory.whiskerLeft_comp_assoc,
      fibrewisePower.lift_ev, leftUnitor_naturality]
    simp
  · ext1
    change (fibrewisePower.lift _ _).left ≫ (λ_ _).inv ≫ fibrewisePower.ev _ X.obj = 𝟙 X.obj.left
    rw [leftUnitor_inv_naturality_assoc, fibrewisePower.lift_ev]
    simp

/-- The value at the point of a map out of a point. -/
def mappingStackPointEval : mappingStackOver (𝟙_ SSet.{u + 1}) f ⟶ X :=
  ObjectProperty.homMk ((fibreProduct.fst (mappingStack.map (𝟙_ SSet.{u + 1}) f)
    (mappingStack.const (𝟙_ SSet.{u + 1}) S)).hom ≫ powerUnitEval X)

/-- **Maps out of a point.** The mapping stack over `S` out of a point is the source. -/
theorem isEquivalenceOver_mappingStackPointEval :
    IsEquivalenceOver (mappingStackOver (𝟙_ SSet.{u + 1}) f).obj.hom X.obj.hom
      (mappingStackPointEval f).hom.left := by
  have := animatedAlgebras.quasicategory k
  refine isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver _ f).property X.property
    _ fun s => ?_
  change HigherCat.IsWeakEquivalence (fibreOverMap (mappingStackPointEval f).hom s)
  have hc : IsIso (fibreOverMap (powerUnitEval X) s) := by
    refine ⟨fibreOverMap (inv (powerUnitEval X)) s, ?_, ?_⟩ <;>
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) <;>
      simp only [Category.assoc, Category.id_comp, SSet.pullbackFibreMap_fst,
        SSet.pullbackFibreMap_fst_assoc, ← Over.comp_left, IsIso.hom_inv_id, IsIso.inv_hom_id,
        Over.id_left, Category.comp_id]
  have : IsIso (curry (snd (𝟙_ SSet.{u + 1}) (fibreOver S.obj s))) := by
    refine ⟨(λ_ _).inv ≫ (ihom.ev (𝟙_ SSet.{u + 1})).app _, ?_, ?_⟩
    · rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← uncurry_eq, uncurry_curry,
        ← leftUnitor_hom, Iso.inv_hom_id]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, ← leftUnitor_hom,
        Iso.hom_inv_id_assoc, uncurry_id_eq_ev]
  refine HigherCat.IsWeakEquivalence.of_comp_left (isWeakEquivalence_modelToFibre f s _) ?_
  have hT := pathFibreProduct.isIso_toFibreHoPullback (mappingStack.map (𝟙_ SSet.{u + 1}) f).hom
    (mappingStack.const (𝟙_ SSet.{u + 1}) S).hom s
  have h₁ : fibreOverMap (mappingStackPointEval f).hom s =
      fibreOverMap (fibreProduct.fst (mappingStack.map (𝟙_ SSet.{u + 1}) f)
        (mappingStack.const (𝟙_ SSet.{u + 1}) S)).hom s ≫ fibreOverMap (powerUnitEval X) s :=
    pathFibreProduct.fibreMap_comp _ _ s
  have h₂ : pathFibreProduct.toFibreHoPullback (mappingStack.map (𝟙_ SSet.{u + 1}) f).hom
      (mappingStack.const (𝟙_ SSet.{u + 1}) S).hom s ≫ HigherCat.hoPullback.fst _ _ =
        fibreOverMap (fibreProduct.fst (mappingStack.map (𝟙_ SSet.{u + 1}) f)
          (mappingStack.const (𝟙_ SSet.{u + 1}) S)).hom s := HigherCat.hoPullback.mk_fst ..
  rw [h₁, ← h₂, modelToFibre]
  erw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
    HigherCat.hoPullback.map_fst_assoc]
  exact (HigherCat.isWeakEquivalence_hoPullback_fst_of_isIso _ _).comp
    ((HigherCat.isWeakEquivalence_of_isIso _).comp (HigherCat.isWeakEquivalence_of_isIso _))

variable (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  (hfp : ∀ {U V W : Prestack k} (a : U ⟶ W) (b : V ⟶ W), IsPerfectQC U → IsPerfectQC V →
    IsPerfectQC W → IsPerfectQC (fibreProduct a b))

include hmod in
/-- A weak homotopy equivalence of spaces keeps the perfection of the mapping stacks. -/
theorem isPerfectQC_mappingStackOver_iff {K K' : SSet.{u + 1}} {g : K ⟶ K'}
    (hg : HigherCat.IsWeakEquivalence g) :
    IsPerfectQC (mappingStackOver K' f) ↔ IsPerfectQC (mappingStackOver K f) :=
  IsPerfectQC.iff_of_isEquivalenceOver hmod _ (isEquivalenceOver_mappingMap f hg)

include hmod hfp in
/-- **Mapping stacks out of finite simplicial sets into a perfect stack are perfect.** -/
theorem isPerfectQC_mappingStackOver_of_finite (hX : IsPerfectQC X) (hS : IsPerfectQC S)
    (K : SSet.{u + 1}) [K.Finite] : IsPerfectQC (mappingStackOver K f) := by
  let P : ObjectProperty SSet.{u + 1} := fun K => IsPerfectQC (mappingStackOver K f)
  have hiso : P.IsClosedUnderIsomorphisms := ⟨fun {A B} e hA =>
    (isPerfectQC_mappingStackOver_iff f hmod (HigherCat.isWeakEquivalence_of_isIso e.hom)).2 hA⟩
  have glue : ∀ {A B C D : SSet.{u + 1}} {g : A ⟶ B} {g' : A ⟶ C} {a : B ⟶ D} {b : C ⟶ D}
      [Mono g], IsPushout g g' a b → P A → P B → P C → P D := by
    intro A B C D g g' a b _ sq hA hB hC
    have hw : mappingMap f a ≫ mappingMap f g = mappingMap f b ≫ mappingMap f g' := by
      rw [← mappingMap_comp, ← mappingMap_comp, sq.w]
    exact IsPerfectQC.of_isEquivalenceOver hmod _ (isEquivalenceOver_lift_mappingMap f sq (𝟙 D)
      (HigherCat.isWeakEquivalence_id _) (Category.comp_id a) (Category.comp_id b) hw)
      (hfp _ _ hB hC hA)
  have empty : ∀ A : SSet.{u + 1}, (∀ c, IsEmpty (A.obj c)) → P A := fun A hA => by
    refine IsPerfectQC.of_isEquivalenceOver hmod (mappingStackOver.proj A f) ?_ hS
    have := animatedAlgebras.quasicategory k
    exact isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver A f).property S.property
      _ fun s => isWeakEquivalence_proj_fibre_of_isEmpty f s hA
  refine SSet.finite_induction (P := P) (fun n => ?_) (fun J hJ Y _ hY => ?_)
    (fun sq hg _ _ _ hA hB hC => @glue _ _ _ _ _ _ _ _ hg sq.flip hA hC hB) K
  · have hn : HigherCat.IsWeakEquivalence
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u + 1})) := by
      refine HigherCat.isWeakEquivalence_of_homotopyInverse _
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
        (HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds
          (SSet.simplexContraction n) (SSet.ι₀_simplexContraction.trans
            (SSet.comp_const _ _).symm) SSet.ι₁_simplexContraction))
        (congrArg HigherCat.HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    refine (isPerfectQC_mappingStackOver_iff f hmod hn).1 ?_
    refine (isPerfectQC_mappingStackOver_iff f hmod
      (g := (toUnit (Δ[0] : SSet.{u + 1}))) ?_).1 ?_
    · have : IsIso (toUnit (Δ[0] : SSet.{u + 1})) :=
        ⟨SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0),
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, toUnit_unique _ _⟩
      exact HigherCat.isWeakEquivalence_of_isIso _
    · exact IsPerfectQC.of_isEquivalenceOver hmod _ (isEquivalenceOver_mappingStackPointEval f) hX
  · exact SSet.prop_sigmaObj P
      (fun A hA => empty A fun c => ⟨fun x =>
        ((hA.to ((CategoryTheory.Functor.const _).obj PEmpty.{u + 2})).app c x).elim⟩)
      (fun A B hA hB => glue (IsPushout.of_hasBinaryCoproduct' A B)
        (empty _ fun c => ⟨fun x => ((initialIsInitial.to
          ((CategoryTheory.Functor.const _).obj PEmpty.{u + 2})).app c x).elim⟩) hA hB) Y hY

include hmod hfp in
/-- **Mapping stacks out of spaces of finite homotopy type into a perfect stack are perfect.** -/
theorem isPerfectQC_mappingStackOver (hX : IsPerfectQC X) (hS : IsPerfectQC S)
    {K L : SSet.{u + 1}} [L.Finite] {g : L ⟶ K} (hg : HigherCat.IsWeakEquivalence g) :
    IsPerfectQC (mappingStackOver K f) :=
  (isPerfectQC_mappingStackOver_iff f hmod hg).2
    (isPerfectQC_mappingStackOver_of_finite f hmod hfp hX hS L)

end DerivedGeometry.Prestack

end

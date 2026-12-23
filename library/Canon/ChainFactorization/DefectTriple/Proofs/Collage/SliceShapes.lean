/-
Slices of operadic nerves of small topological categories over single objects.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Initial
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Shapes
import Canon.Bridge.Proofs.InfinityCat.Rectification.SliceValues
import Canon.Bridge.Proofs.InfinityCat.SliceProducts
import Canon.Bridge.Proofs.InfinityCat.SliceStronglyInitial
import Canon.ChainFactorization.DefectTriple.Proofs.SliceCofinal
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentNerveInitial
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# Slices of operadic nerves over single objects

Over a family of one object, the simplices over the identity in a slice of an operadic nerve form
the slice of the coherent nerve of the category.  When the category is small and an object
without maps to others but one satisfies the property, this is a small weakly contractible shape.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.underlyingSliceIso`: the comparison with the coherent nerve.
* `FieldTheoryResults.DefectTriple.isSmallContractibleShape_fullSlice`: the criterion.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat
open InfinityCat.OperadicNerve (Objects)
open InfinityCat.Rectification (idPart IsSmallContractibleShape)
open SSet.overVertex (fullSlice forget)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An isomorphism identifies the parts of slices of matching properties. -/
theorem isIso_partSliceMap {X Z : SSet.{u}} (f : X ⟶ Z) [IsIso f] (Q : Z _⦋0⦌ → Prop)
    (x : X _⦋0⦌) :
    IsIso (partSliceMap f (P := fun a => Q (f.app _ a)) (fun _ h => h) x) := by
  have : ∀ m, IsIso ((partSliceMap f (P := fun a => Q (f.app _ a)) (fun _ h => h) x).app m) :=
    fun m => (isIso_iff_bijective _).2
      ⟨fun σ τ h => Subtype.ext (Subtype.ext (((isIso_iff_bijective (f.app _)).1 inferInstance).1
        (congrArg (fun w => w.1.1) h :))), fun ⟨⟨τ, hτ⟩, hQ⟩ => by
        obtain ⟨σ, rfl⟩ := ((isIso_iff_bijective (f.app (op ⦋m.unop.len + 1⦌))).1 inferInstance).2 τ
        have hσ : X.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op σ = x :=
          ((isIso_iff_bijective (f.app _)).1 inferInstance).1
            ((NatTrans.naturality_apply f _ σ).trans hτ)
        refine ⟨⟨⟨σ, hσ⟩, fun i => ?_⟩, rfl⟩
        refine Eq.mp (congrArg Q ?_) (hQ i)
        exact (congrArg ((forget (f.app _ x)).app _) (NatTrans.naturality_apply
          (SSet.overVertex.mapTo f x) (SimplexCategory.const ⦋0⦌ m.unop i).op ⟨σ, hσ⟩)).symm.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (SSet.overVertex.mapTo_forget f x) _) _)⟩
  exact NatIso.isIso_of_isIso_app _

/-- In a subcomplex, the part of a slice on a property of the whole. -/
theorem fullSlice_subcomplex {X : SSet.{u}} (A : X.Subcomplex) (P : X _⦋0⦌ → Prop)
    (y : (A : SSet.{u}) _⦋0⦌) :
    fullSlice y (fun a => P a.1) = ((X.fullSubcomplex_o P).preimage A.ι).preimage (forget y) :=
  Subfunctor.ext <| funext fun _ => Set.ext fun σ => forall_congr' fun _ =>
    iff_of_eq (congrArg (fun a : (A : SSet.{u}) _⦋0⦌ => P a.1)
      (NatTrans.naturality_apply (forget y) _ σ))

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- The coherent nerve of a small topological category is small. -/
theorem small_simplicialNerve_obj [Small.{0} C] (m : SimplexCategoryᵒᵖ) :
    Small.{0} ((SimplicialNerve (Objects hC)).obj m) := by
  have : Small.{0} (Objects hC) := inferInstanceAs (Small.{0} C)
  let D := Σ M : Fin (m.unop.len + 1) → Objects hC, ∀ a b L,
    SimplicialNerve.HornFilling.Chain.{0} a b L → (sHom (M a) (M b)).obj L
  refine small_of_injective (β := D) (f := fun σ => ⟨fun a => σ.obj
    (CategoryTheory.SimplicialNerve.HornFilling.pt a), fun a b L p =>
      SSet.coneSlice.value σ p⟩) fun σ τ h => ?_
  have ho := congrArg Sigma.fst h
  refine SSet.coneSlice.simplex_ext (fun a => congrFun ho a) fun a b L p => ?_
  exact congr_arg_heq (fun z : D => z.2 a b L p) h

/-- The slices of a small simplicial set are small. -/
theorem small_fullSlice_obj {X : SSet.{1}} (hX : ∀ m, Small.{0} (X.obj m)) (x : X _⦋0⦌)
    (P : X _⦋0⦌ → Prop) (m : SimplexCategoryᵒᵖ) :
    Small.{0} ((fullSlice x P : SSet.{1}).obj m) :=
  have := hX (op ⦋m.unop.len + 1⦌)
  small_of_injective (β := X _⦋m.unop.len + 1⦌) (f := fun σ => σ.1.1)
    fun _ _ h => Subtype.ext (Subtype.ext h)

variable {hC} {P : (SimplicialNerve (Objects hC)) _⦋0⦌ → Prop} {i : C}

/-- **A slice on a property of an initial object of a small category is a small weakly
contractible shape.** -/
theorem isSmallContractibleShape_fullSlice [Small.{0} C] (hi : ∀ Y : C, Nonempty (Unique (i ⟶ Y)))
    (hP : ∀ v, Canon.coherentNerve.point (C := Objects hC) v = i → P v)
    (x : (SimplicialNerve (Objects hC)) _⦋0⦌) :
    IsSmallContractibleShape.{0} (fullSlice x P : SSet.{1}) := by
  refine ⟨⟨_, 𝟙 _, fun m => small_fullSlice_obj (small_simplicialNerve_obj hC) x P m,
    rightAnodyne.of_isIso _⟩, isCofinal_toPt_of_isWeakEquivalence ?_⟩
  have hu : ∀ (Y : Objects hC) (L : SimplexCategoryᵒᵖ),
      Nonempty (Unique ((sHom (show Objects hC from i) Y).obj L)) := fun Y L => by
    let i' : Objects hC := i
    have : Unique (i' ⟶ Y) := (hi Y).some
    exact ⟨{ default := (TopCat.toSSetObjEquiv (TopCat.of (i' ⟶ Y)) L).symm
              ⟨fun _ => default, continuous_const⟩
             uniq := fun g => (TopCat.toSSetObjEquiv (TopCat.of (i' ⟶ Y)) L).injective
              (ContinuousMap.ext fun _ => Subsingleton.elim (α := i' ⟶ Y) _ _) }⟩
  let f : (show Objects hC from i) ⟶ Canon.coherentNerve.point (C := Objects hC) x :=
    (hi _).some.default
  let E := CoherentNerve.nerveEdge f
  have hx : CoherentNerve.objVertex (Canon.coherentNerve.point (C := Objects hC) x) = x :=
    (CoherentNerve.eq_vertexOf_obj x).symm
  have hlast : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) := by
    ext k : 3
    fin_cases k
    rfl
  let e : (SSet.overVertex x) _⦋0⦌ :=
    ⟨E.edge, ((congrArg (fun φ => (SimplicialNerve (Objects hC)).map (Quiver.Hom.op φ) E.edge)
      hlast).symm.trans E.tgt_eq).trans hx⟩
  have he : (forget x).app _ e = CoherentNerve.objVertex (show Objects hC from i) :=
    (SSet.overVertex.forget_app_eq_δ e).trans E.src_eq
  have hv : IsStronglyInitial (CoherentNerve.objVertex (show Objects hC from i)) :=
    CoherentNerve.isStronglyInitial_of_initial (show Objects hC from i)
      (fun Y L => (hu Y L).some) _ rfl
  obtain ⟨c, hc₀, hc₁, -⟩ := IsStronglyInitial.exists_contraction_ofSimplex
    (IsStronglyInitial.fullSubcomplex_of_prop
      (IsStronglyInitial.overVertex_of_forget e (he ▸ hv))
      (P := fun v => P ((forget x).app _ v)) (he ▸ hP _ rfl))
  have hPe : P ((forget x).app _ e) := he ▸ hP _ rfl
  let v : (fullSlice x P : SSet.{1}) _⦋0⦌ :=
    ⟨e, mem_fullSubcomplex_of_prop (P := fun v => P ((forget x).app _ v)) hPe⟩
  refine Canon.IsWeakEquivalence.of_homotopy_inverse _ (SSet.const v)
    (SSet.Homotopy.ofCylinder c ?_ hc₁) ?_
  · rw [hc₀, SSet.comp_const]
  · rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const v ≫ SSet.toPt_o _) (𝟙 _)]
    exact SSet.Homotopy.constant _

section Underlying

open OperadicNerve (proj toUnderlying)

variable (U : C ⥤ Type) (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))
  (P : (OperadicNerve U hC) _⦋0⦌ → Prop)

/-- A property of families, on the single objects. -/
abbrev singleProp (v : (SimplicialNerve (Objects hC)) _⦋0⦌) : Prop :=
  P ((toUnderlying (hC := hC) U hinj).app _ v).1

/-- The slice over an object is the part over the identity of the slice over its family. -/
def underlyingSliceIso (v : (SimplicialNerve (Objects hC)) _⦋0⦌) :
    (fullSlice v (singleProp U hinj P) : SSet.{1}) ≅
      (idPart (proj U hC) P ((toUnderlying (hC := hC) U hinj).app _ v).1 : SSet.{1}) :=
  have := isIso_partSliceMap (toUnderlying (hC := hC) U hinj)
    (fun a : (underlying (proj U hC) : SSet.{1}) _⦋0⦌ => P a.1) v
  (asIso (partSliceMap (toUnderlying (hC := hC) U hinj) (P := singleProp U hinj P)
      (Q := fun a : (underlying (proj U hC) : SSet.{1}) _⦋0⦌ => P a.1) (fun _ h => h) v)).trans
    ((eqToIso (congrArg (fun A : (SSet.overVertex _).Subcomplex => (A : SSet.{1}))
      (fullSlice_subcomplex (underlying (proj U hC)) P _))).trans
      (fibreSlicePartIso (proj U hC) P ((toUnderlying (hC := hC) U hinj).app _ v)
        ((vertex_mem_fibre_iff _ _ _).1 ((toUnderlying (hC := hC) U hinj).app _ v).2)))

include hinj in
/-- **Slices over single objects of a small category with an initial object in the part are small
weakly contractible shapes.** -/
theorem isSmallContractibleShape_idPart_single [Small.{0} C]
    (hi : ∀ Y : C, Nonempty (Unique (i ⟶ Y)))
    (hP : ∀ v, Canon.coherentNerve.point (C := Objects hC) v = i → singleProp U hinj P v)
    (y : (OperadicNerve U hC) _⦋0⦌) (hy : (proj U hC).app _ y = NFin.pt 1) :
    IsSmallContractibleShape.{0} (idPart (proj U hC) P y : SSet.{1}) := by
  obtain ⟨v, hv⟩ := ((isIso_iff_bijective ((toUnderlying (hC := hC) U hinj).app _)).1
    inferInstance).2 ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  obtain rfl := congrArg Subtype.val hv
  let e := underlyingSliceIso U hinj P v
  obtain ⟨⟨K, g, hs, hg⟩, hc⟩ := isSmallContractibleShape_fullSlice
    (P := singleProp U hinj P) hi hP v
  refine ⟨⟨K, g ≫ e.hom, hs, MorphismProperty.comp_mem _ _ _ hg (rightAnodyne.of_isIso _)⟩, ?_⟩
  rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o _) (e.inv ≫ toPt_o _)]
  exact (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso e.inv)).comp hc

end Underlying

end FieldTheoryResults.DefectTriple

end

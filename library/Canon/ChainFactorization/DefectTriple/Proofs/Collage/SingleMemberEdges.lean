/-
Extended maps invert morphisms of single objects that are equivalences out of the chosen objects.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.ExtendedEdges
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.ExtendedPullback
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PostcompositionSlices
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SliceShapes
import Canon.Lemmas.ChainFactorization.NerveEdges

/-!
# Inverted morphisms of single objects

Let a map out of the families of objects of a topological category be extended by colimits from
the families with a property kept by coCartesian lifts.  It inverts a morphism of single objects
when composition with it is a weak equivalence on the spaces of maps out of the single objects
with the property: the slices at both ends are then cofinal in the slices of families.

See more: Lurie, *Higher algebra*, proof of Proposition 3.1.3.3.

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalenceEdge_app_single_of_hasSectionColimit`: colimit cocones at
  the two objects suffice.
* `FieldTheoryResults.DefectTriple.hasSectionColimit_single_iff_of_fullSlice_eq`: changing the property.
* `FieldTheoryResults.DefectTriple.singleEdge_eq_edge`: the edge of a morphism of single objects.
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isEquivalenceEdge_app_single`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification InfinityCat.DiskKanExtension HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit)
open Canon.RelativeExtension (overSimplex toSlice slice)
open SSet.overVertex (fullSlice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A map carries the slices over an edge to those over its image. -/
def overSimplexMap {X X' : SSet.{1}} (j : X' ⟶ X) {P : X _⦋0⦌ → Prop} {P' : X' _⦋0⦌ → Prop}
    (hP : ∀ a, P' a → P (j.app _ a)) {k : ℕ} (ρ : X' _⦋k⦌) :
    (overSimplex P' ρ : SSet.{1}) ⟶ overSimplex P (j.app _ ρ) where
  app m := ↾fun σ => ⟨j.app _ σ.1, (NatTrans.naturality_apply j _ σ.1).symm.trans
    (congrArg (j.app _) σ.2.1), fun i =>
      (congrArg P (NatTrans.naturality_apply j _ σ.1)).mp (hP _ (σ.2.2 i))⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
    (NatTrans.naturality_apply j _ σ.1)

/-- A diagram cofinal in a slice at an end of an edge stays cofinal in the slice at the image, if
the map is cofinal on the slices there. -/
theorem isCofinal_comp_overSimplexMap_toSlice {X X' : SSet.{1}} (j : X' ⟶ X) {P : X _⦋0⦌ → Prop}
    {P' : X' _⦋0⦌ → Prop} (hP : ∀ a, P' a → P (j.app _ a)) {ρ : X' _⦋1⦌} {K : SSet.{1}}
    (T : K ⟶ overSimplex P' ρ) (i : Fin 2) (h : SSet.IsCofinal (T ≫ toSlice P' ρ i))
    (hj : SSet.IsCofinal (partSliceMap j (P := P') (Q := P) hP
      (X'.map (Canon.RelativeExtension.vertexMap i).op ρ))) :
    SSet.IsCofinal ((T ≫ overSimplexMap j hP ρ) ≫ toSlice P (j.app _ ρ) i) := by
  have key : ∀ {L : SSet.{1}} {y y' : X _⦋0⦌} (_ : y = y')
      (g : L ⟶ (slice P y : SSet.{1})) (g' : L ⟶ (slice P y' : SSet.{1})),
      (∀ m (σ : L.obj m), (g.app m σ).1.1 = (g'.app m σ).1.1) →
        SSet.IsCofinal g' → SSet.IsCofinal g := by
    rintro L y _ rfl g g' h hg'
    exact (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ =>
      Subtype.ext (Subtype.ext (h m σ))) ▸ hg'
  exact key (NatTrans.naturality_apply j _ ρ).symm _ _
    (fun m σ => (NatTrans.naturality_apply j _ (T.app m σ).1).symm) (h.comp hj)

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (U : C ⥤ Type) (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))
  (P : (OperadicNerve U hC) _⦋0⦌ → Prop)

/-- Single objects as families of one member. -/
abbrev singleFamily : SimplicialNerve (Objects hC) ⟶ OperadicNerve U hC :=
  toUnderlying (hC := hC) U hinj ≫ (underlying (proj U hC)).ι

/-- The edge of a morphism of single objects, as an edge of families. -/
abbrev singleEdge {x₀ x₁ : C} (u : x₀ ⟶ x₁) : (OperadicNerve U hC) _⦋1⦌ :=
  (singleFamily U hinj).app _ ((CoherentNerve.ofNerve (Objects hC)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (C := Objects hC) (X₀ := x₀) (X₁ := x₁) u))

/-- The edge of a morphism of single objects is that of the morphism of one-member families. -/
theorem singleEdge_eq_edge {x y : C} (u : x ⟶ y) :
    singleEdge (hC := hC) U hinj u =
      edge (singleHom U hinj (X := (x : Objects hC)) (Y := (y : Objects hC)) u) := by
  let X : Objects hC := x
  let Y : Objects hC := y
  let u' : X ⟶ Y := u
  refine (ChainFactorization.mapOfEnriched_app_edge (single (hC := hC) U hinj) u').trans
    (congrArg edge ?_)
  refine (CoherentNerve.underlying_map _ u').trans ((Equiv.symm_apply_eq _).2 ?_)
  refine (congrArg (((single U hinj).map X Y).app (op ⦋0⦌))
    (CoherentNerve.constSimplex_zero u').symm).trans ?_
  exact (single_map_constSimplex U hinj u' _).trans (CoherentNerve.constSimplex_zero _)

variable {P}

/-- The slices over single objects are cofinal in those of their families. -/
theorem isCofinal_partSliceMap_singleFamily (hπ : IsCoCartesianFibration (proj U hC))
    (hlift : ∀ (v : (OperadicNerve U hC) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (proj U hC).app _ v → P v →
        ∃ e : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 e = v ∧
          (proj U hC).app _ e = f ∧ IsCoCartesianEdge (proj U hC) e ∧
          P ((OperadicNerve U hC).δ 0 e))
    (v : (SimplicialNerve (Objects hC)) _⦋0⦌) :
    SSet.IsCofinal (partSliceMap (singleFamily (hC := hC) U hinj) (P := singleProp U hinj P)
      (Q := P) (fun _ h => h) v) := by
  let x := (toUnderlying (hC := hC) U hinj).app _ v
  let e := underlyingSliceIso U hinj P v
  have hι : SSet.IsCofinal (idPart (proj U hC) P x.1).ι :=
    isCofinal_of_rightAnodyne
      (rightAnodyne_fibre_slicePart hπ (fun w => isCoCartesianEdge_σ_zero hπ.1 w) hlift)
  have key : ∀ {A B : (SSet.overVertex x).Subcomplex} (h : A = B) {m : SimplexCategoryᵒᵖ}
      (σ : (A : SSet.{1}).obj m),
      ((eqToHom (congrArg (fun A : (SSet.overVertex x).Subcomplex => (A : SSet.{1})) h)).app m
        σ).1 = σ.1 := by
    rintro A _ rfl m σ
    rfl
  have he : partSliceMap (singleFamily (hC := hC) U hinj) (P := singleProp U hinj P)
      (Q := P) (fun _ h => h) v = e.hom ≫ (idPart (proj U hC) P x.1).ι :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => by
      refine Subtype.ext (Subtype.ext ?_)
      exact (congrArg Subtype.val (congrArg Subtype.val
        (key (fullSlice_subcomplex (underlying (proj U hC)) P x)
          ((partSliceMap (toUnderlying (hC := hC) U hinj) (P := singleProp U hinj P)
            (Q := fun a : (underlying (proj U hC) : SSet.{1}) _⦋0⦌ => P a.1) (fun _ h => h)
              v).app m σ)))).symm
  rw [he]
  exact (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso e.hom)).comp hι

/-- The part of a slice depends on the property alone. -/
theorem isCofinal_partSliceMap_congr {X X' : SSet.{1}} (j : X' ⟶ X) {P : X _⦋0⦌ → Prop}
    {P₁ P₂ : X' _⦋0⦌ → Prop} (h₁ : ∀ a, P₁ a → P (j.app _ a)) (e : P₁ = P₂) (x : X' _⦋0⦌)
    {h₂ : ∀ a, P₂ a → P (j.app _ a)} (h : SSet.IsCofinal (partSliceMap j (Q := P) h₂ x)) :
    SSet.IsCofinal (partSliceMap j (Q := P) h₁ x) := by
  subst e
  exact h

/-- The vertex of a single object. -/
abbrev singleVertex (x : C) : (OperadicNerve U hC) _⦋0⦌ :=
  (singleFamily U hinj).app _ (CoherentNerve.vertexOf (show Objects hC from x))

/-- **A map with colimit cocones at two single objects inverts a morphism between them that is an
equivalence out of the chosen objects.** -/
theorem isEquivalenceEdge_app_single_of_hasSectionColimit {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hq : InfinityCat.IsSymmetricMonoidal q) (hπ : IsCoCartesianFibration (proj U hC))
    (hlift : ∀ (v : (OperadicNerve U hC) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (proj U hC).app _ v → P v →
        ∃ e : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 e = v ∧
          (proj U hC).app _ e = f ∧ IsCoCartesianEdge (proj U hC) e ∧
          P ((OperadicNerve U hC).δ 0 e))
    {F : OperadicNerve U hC ⟶ V} {b : OperadicNerve U hC ⟶ elements q}
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = proj U hC)
    (hbF : AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F) (Q : C → Prop)
    (hQ : ∀ v, singleProp U hinj P v → Q (Canon.coherentNerve.point (C := Objects hC) v))
    (hQ' : ∀ v, Q (Canon.coherentNerve.point (C := Objects hC) v) → singleProp U hinj P v)
    {x₀ x₁ : C} (u : x₀ ⟶ x₁)
    (hcol₀ : ¬ P (singleVertex (hC := hC) U hinj x₀) →
      HasSectionColimit P b hb (singleVertex U hinj x₀))
    (hcol₁ : ¬ P (singleVertex (hC := hC) U hinj x₁) →
      HasSectionColimit P b hb (singleVertex U hinj x₁))
    (hu : ∀ a, Q a → Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun f => f ≫ u, (hC a x₀ x₁).comp (continuous_id.prodMk continuous_const)⟩ :
        C(a ⟶ x₀, a ⟶ x₁))))) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _ (singleEdge (hC := hC) U hinj u))) := by
  obtain ⟨K, T, h₀, h₁⟩ := exists_isCofinal_toSlice_postcomp hC (P := Q) u hu
  let j := singleFamily (hC := hC) U hinj
  let ρ := (CoherentNerve.ofNerve (Objects hC)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (C := Objects hC) (X₀ := x₀) (X₁ := x₁) u)
  have hQj : ∀ a, Below.HasProp hC Q a → P (j.app _ a) := fun a ha => hQ' a ha
  let T' := T ≫ overSimplexMap j hQj ρ
  have hQQ : Below.HasProp hC Q = singleProp U hinj P := funext fun a =>
    propext ⟨fun ha => hQ' a ha, fun ha => hQ a ha⟩
  have hv : ∀ i, SSet.IsCofinal (partSliceMap j (P := Below.HasProp hC Q) (Q := P) hQj
      ((SimplicialNerve (Objects hC)).map (Canon.RelativeExtension.vertexMap i).op ρ)) := fun i =>
    isCofinal_partSliceMap_congr j _ hQQ _
      (isCofinal_partSliceMap_singleFamily U hinj hπ hlift _)
  have he : (proj U hC).app _ (j.app _ ρ) = NFin.σ 0 (NFin.pt 1) := by
    have h := ((toUnderlying (hC := hC) U hinj).app _ ρ).2
    obtain ⟨ψ, hψ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
    obtain rfl : ψ = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact hψ.symm
  refine isEquivalenceEdge_app_of_hasSectionColimit hq hb hbF (fun i => ?_) he T'
    (isCofinal_comp_overSimplexMap_toSlice j hQj T 0 h₀ (hv 0))
    (isCofinal_comp_overSimplexMap_toSlice j hQj T 1 h₁ (hv 1))
  rw [← NatTrans.naturality_apply j]
  fin_cases i
  · exact (congrArg (fun w => ¬ P w → HasSectionColimit P b hb w)
      (congrArg (j.app _) (vertex_eq_of_point rfl))).mp hcol₀
  · exact (congrArg (fun w => ¬ P w → HasSectionColimit P b hb w)
      (congrArg (j.app _) (vertex_eq_of_point rfl))).mp hcol₁

/-- **Extended maps invert morphisms of single objects that are equivalences out of the chosen
objects.** -/
theorem IsExtendedFrom.isEquivalenceEdge_app_single {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hq : InfinityCat.IsSymmetricMonoidal q) (hπ : IsCoCartesianFibration (proj U hC))
    (hlift : ∀ (v : (OperadicNerve U hC) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (proj U hC).app _ v → P v →
        ∃ e : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 e = v ∧
          (proj U hC).app _ e = f ∧ IsCoCartesianEdge (proj U hC) e ∧
          P ((OperadicNerve U hC).δ 0 e))
    {F : OperadicNerve U hC ⟶ V} (hF : IsExtendedFrom (proj U hC) P q F) (Q : C → Prop)
    (hQ : ∀ v, singleProp U hinj P v → Q (Canon.coherentNerve.point (C := Objects hC) v))
    (hQ' : ∀ v, Q (Canon.coherentNerve.point (C := Objects hC) v) → singleProp U hinj P v)
    {x₀ x₁ : C} (u : x₀ ⟶ x₁)
    (hu : ∀ a, Q a → Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun f => f ≫ u, (hC a x₀ x₁).comp (continuous_id.prodMk continuous_const)⟩ :
        C(a ⟶ x₀, a ⟶ x₁))))) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _ (singleEdge (hC := hC) U hinj u))) :=
  let ⟨_, hb, hbF, hcol⟩ := hF
  isEquivalenceEdge_app_single_of_hasSectionColimit U hinj hq hπ hlift hb hbF Q hQ hQ' u
    (hcol _) (hcol _) hu

/-- **Properties that agree on the slices over a single object have the same colimit cocones of
sections there.** -/
theorem hasSectionColimit_single_iff_of_fullSlice_eq {P' : (OperadicNerve U hC) _⦋0⦌ → Prop}
    {V : SSet.{1}} {q : V ⟶ NFin.{1}} (hq : InfinityCat.IsSymmetricMonoidal q)
    (hπ : IsCoCartesianFibration (proj U hC))
    (hlift : ∀ (v : (OperadicNerve U hC) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (proj U hC).app _ v → P v →
        ∃ e : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 e = v ∧
          (proj U hC).app _ e = f ∧ IsCoCartesianEdge (proj U hC) e ∧
          P ((OperadicNerve U hC).δ 0 e))
    (hlift' : ∀ (v : (OperadicNerve U hC) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (proj U hC).app _ v → P' v →
        ∃ e : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 e = v ∧
          (proj U hC).app _ e = f ∧ IsCoCartesianEdge (proj U hC) e ∧
          P' ((OperadicNerve U hC).δ 0 e))
    (hPP : ∀ a, P' a → P a) (b : OperadicNerve U hC ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = proj U hC)
    (v : (SimplicialNerve (Objects hC)) _⦋0⦌)
    (hv : fullSlice v (singleProp U hinj P) = fullSlice v (singleProp U hinj P')) :
    HasSectionColimit P' b hb ((singleFamily U hinj).app _ v) ↔
      HasSectionColimit P b hb ((singleFamily U hinj).app _ v) := by
  let j := singleFamily (hC := hC) U hinj
  have key : ∀ {A B : (SSet.overVertex v).Subcomplex} (h : A = B)
      {m : SimplexCategoryᵒᵖ} (σ : (A : SSet.{1}).obj m),
      ((eqToHom (congrArg (fun A : (SSet.overVertex v).Subcomplex => (A : SSet.{1})) h)).app m
        σ).1 = σ.1 := by
    rintro A _ rfl m σ
    rfl
  let i := eqToHom (congrArg (fun A : (SSet.overVertex v).Subcomplex => (A : SSet.{1})) hv.symm)
  have he : partSliceMap j (P := singleProp U hinj P') (Q := P') (fun _ h => h) v ≫
      sliceRestrict (𝟙 (OperadicNerve U hC)) hPP (j.app _ v) =
        i ≫ partSliceMap j (P := singleProp U hinj P) (Q := P) (fun _ h => h) v :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (Subtype.ext
      (congrArg (fun w => j.app _ w.1) (key hv.symm σ).symm))
  have hr : SSet.IsCofinal (sliceRestrict (𝟙 (OperadicNerve U hC)) hPP (j.app _ v)) :=
    (isCofinal_partSliceMap_singleFamily U hinj hπ hlift' v).of_comp (he ▸
      (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso i)).comp
        (isCofinal_partSliceMap_singleFamily U hinj hπ hlift v))
  exact hasSectionColimit_comp_of_isCofinal (𝟙 _) hPP hq b hb
    (π' := proj U hC) hb (j.app _ v) hr

end FieldTheoryResults.DefectTriple

end

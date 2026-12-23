import Canon.Bridge.Proofs.InfinityCat.CatLimits.SpacesInCat
import Canon.Bridge.Proofs.InfinityCat.PrLDuality.Quasicategories
import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.CoherentOpposite
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.PrLLimits.ProductMappingSpaces

/-!
# The inclusions of `PrL` and `PrR` preserve small products

The product of a small family of presentable infinity-categories is presentable, and the parts of
the cores of maps into it that make the mapping objects of `PrL` and of `PrR` are products of
those for the factors.  So it is the product for both enrichments and for that of all
infinity-categories, whence a coproduct in the opposites of the three coherent nerves that the
inclusions keep (Lurie, *Higher topos theory*, Proposition 5.5.3.5 and Theorem 5.5.3.18).

## Main results

* `InfinityCat.hasPreservedColimit_op_mapOfEnriched`
* `InfinityCat.hasPreservedColimit_prR_inclusion_op_coproduct`
* `InfinityCat.hasPreservedColimit_prL_inclusion_op_coproduct`
-/

universe w v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet Limits

namespace InfinityCat

/-- A preserved colimit is carried along isomorphisms of the source and of the target. -/
theorem HasPreservedColimit.of_isIso {K C C' D D' : SSet.{u}} {F : C ⟶ D} {F' : C' ⟶ D'}
    (φ : C ⟶ C') (ψ : D ⟶ D') [IsIso φ] [IsIso ψ] (w : F ≫ ψ = φ ≫ F') {q : K ⟶ C} {p : K ⟶ C'}
    (hp : q ≫ φ = p) (h : HasPreservedColimit F q) : HasPreservedColimit F' p := by
  subst hp
  obtain ⟨c, hc, hc'⟩ := h
  have hψ : (q ≫ F) ≫ ψ = (q ≫ φ) ≫ F' := by simp only [Category.assoc, w]
  have := altSlice.isIso_postcomp φ (rfl : q ≫ φ = _)
  have := altSlice.isIso_postcomp ψ hψ
  refine ⟨_, (isStronglyInitial_app_iff_of_isIso (altSlice.postcomp φ rfl) c).2 hc, ?_⟩
  have e : (altSlice.postcomp F' rfl).app _ ((altSlice.postcomp φ (rfl : q ≫ φ = _)).app _ c) =
      (altSlice.postcomp ψ hψ).app _ ((altSlice.postcomp F (rfl : q ≫ F = _)).app _ c) :=
    altSlice.obj_ext (by simp only [altSlice.postcomp_app_fst, Category.assoc, w])
      (by simp only [altSlice.postcomp_app_snd, Category.assoc, w])
  rw [e]
  exact (isStronglyInitial_app_iff_of_isIso _ _).2 hc'

/-- A colimit of the nerves of opposite simplicial categories that an opposite simplicial functor
preserves gives one of the opposite nerves. -/
theorem hasPreservedColimit_op_mapOfEnriched {C D : Type u} [Category.{v} C] [SimplicialCategory C]
    [Category.{v} D] [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)
    {K : SSet.{max u v}} {p : K ⟶ (SimplicialNerve C).op}
    (h : HasPreservedColimit (CoherentNerve.mapOfEnriched (CoherentNerve.oppositeFunctor G))
      (p ≫ (CoherentNerve.opNerveIso C).inv)) :
    HasPreservedColimit (opFunctor.map (CoherentNerve.mapOfEnriched G)) p :=
  h.of_isIso (CoherentNerve.opNerveIso C).hom (CoherentNerve.opNerveIso D).hom
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      congrArg opObjEquiv.symm (CoherentNerve.enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl))
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- A diagram on a discrete shape in a coherent nerve is a family of objects. -/
theorem exists_family_of_coproduct_hom {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {J : Type (max u v)} (q : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C) :
    ∃ m : J → C, ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ q =
      SSet.const (CoherentNerve.vertexOf (m j)) :=
  ⟨fun j => (SSet.yonedaEquiv (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ q)).obj ⟨⟨0⟩⟩,
    fun j => SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_const]
      exact CoherentNerve.eq_vertexOf_obj _)⟩

/-- The coherent nerve of the opposite of a simplicial category is a quasicategory when that of
the category is. -/
theorem quasicategory_simplicialNerve_op (C : Type u) [Category.{v} C] [SimplicialCategory C]
    [Quasicategory (SimplicialNerve C)] : Quasicategory (SimplicialNerve Cᵒᵖ) :=
  have := SSet.JoyalHorn.quasicategory_op (S := SimplicialNerve C)
  quasicategory_of_iso (CoherentNerve.opNerveIso C).symm

section

variable {J : Type (w + 2)} [Small.{w} J] {Z : J → SSet.{w + 1}} [HasProduct Z]

/-- Composition with the projections identifies the simplices of the core of maps into a product
with the families of simplices of the cores. -/
theorem bijective_core_components (A : SSet.{w + 1}) (d : SimplexCategoryᵒᵖ)
    (φ : ∀ j, (core (sHom A (∏ᶜ Z))).obj d → (core (sHom A (Z j))).obj d)
    (hφ : ∀ j x, (φ j x).1 = ((ihom A).map (Pi.π Z j)).app d x.1) :
    Function.Bijective fun x j => φ j x :=
  have : Small.{w + 1} J := small_lift.{w + 2, w + 1, w} J
  bijective_components_of_isLimit_fan (productIsProduct Z)
    (fun x => mem_core_iff_of_isLimit_fan (productIsProduct Z) x) φ hφ

/-- Composition with the projections identifies the simplices of the parts of the cores on
componentwise tested maps with the families of simplices of these parts. -/
theorem bijective_core_part_components (A : SSet.{w + 1}) (P : Set (A ⟶ ∏ᶜ Z))
    (Q : ∀ j, Set (A ⟶ Z j)) (hPQ : ∀ g, g ∈ P ↔ ∀ j, g ≫ Pi.π Z j ∈ Q j) (d : SimplexCategoryᵒᵖ)
    (φ : ∀ j, (core (sHom A (∏ᶜ Z)) ⊓ fullSubcomplex (sHom A (∏ᶜ Z))
          {v | (homEquiv' A (∏ᶜ Z)).symm v ∈ P} : (sHom A (∏ᶜ Z)).Subcomplex).obj d →
        (core (sHom A (Z j)) ⊓ fullSubcomplex (sHom A (Z j))
          {v | (homEquiv' A (Z j)).symm v ∈ Q j} : (sHom A (Z j)).Subcomplex).obj d)
    (hφ : ∀ j x, (φ j x).1 = ((ihom A).map (Pi.π Z j)).app d x.1) :
    Function.Bijective fun x j => φ j x :=
  have : Small.{w + 1} J := small_lift.{w + 2, w + 1, w} J
  bijective_components_of_isLimit_fan (productIsProduct Z)
    (S := core (sHom A (∏ᶜ Z)) ⊓ fullSubcomplex (sHom A (∏ᶜ Z))
      {v | (homEquiv' A (∏ᶜ Z)).symm v ∈ P})
    (T := fun j => core (sHom A (Z j)) ⊓ fullSubcomplex (sHom A (Z j))
      {v | (homEquiv' A (Z j)).symm v ∈ Q j})
    (fun x => (and_congr (mem_core_iff_of_isLimit_fan (productIsProduct Z) x)
      (mem_fullSubcomplex_iff_of_forall (c := Fan.mk _ (Pi.π Z)) hPQ x)).trans forall_and.symm)
    φ hφ

end

/-- **The inclusion of `PrR` in infinity-categories preserves small products.** -/
theorem hasPreservedColimit_prR_inclusion_op_coproduct (J : Type (w + 2)) [Small.{w} J]
    (p : (∐ fun _ : J => (Δ[0] : SSet.{w + 2})) ⟶ PrR.{w, w + 1}.op) :
    HasPreservedColimit (opFunctor.map PrR.inclusion) p := by
  have : Quasicategory (SimplicialNerve PresentableObjR.{w, w + 1}) := quasicategory_prR
  have : Quasicategory (SimplicialNerve CatObj.{w + 1}) := quasicategory_catInfty
  have := quasicategory_simplicialNerve_op PresentableObjR.{w, w + 1}
  have := quasicategory_simplicialNerve_op CatObj.{w + 1}
  have : Small.{w + 1} J := small_lift.{w + 2, w + 1, w} J
  obtain ⟨m, hm⟩ := exists_family_of_coproduct_hom
    (p ≫ (CoherentNerve.opNerveIso PresentableObjR.{w, w + 1}).inv)
  let Z : J → SSet.{w + 1} := fun j => (m j).unop.carrier
  have hZ : ∀ j, IsPresentable.{w} (Z j) := fun j => (m j).unop.2.2
  have : Quasicategory (Fan.mk (∏ᶜ Z) (Pi.π Z)).pt := inferInstanceAs (Quasicategory (∏ᶜ Z))
  let P : PresentableObjR.{w, w + 1} :=
    ⟨∏ᶜ Z, inferInstance, isPresentable_of_isLimit_fan.{w} (c := Fan.mk _ (Pi.π Z)) (productIsProduct Z) hZ⟩
  let π : ∀ j, P ⟶ (m j).unop := fun j =>
    ⟨Pi.π Z j, isRightMap_proj_of_isLimit_fan.{w} (c := Fan.mk _ (Pi.π Z)) (productIsProduct Z) hZ j⟩
  refine hasPreservedColimit_op_mapOfEnriched PresentableObjR.forget
    (CoherentNerve.hasPreservedColimit_coproduct
      (CoherentNerve.oppositeFunctor PresentableObjR.forget) (fun j => (π j).op)
      (fun y d => ?_) (fun y d => ?_) _ hm)
  · refine bijective_core_part_components y.unop.carrier {g | IsRightMap.{w} g}
      (fun _ => {g | IsRightMap.{w} g})
      (fun g => isRightMap_iff_of_isLimit_fan.{w} (c := Fan.mk _ (Pi.π Z)) (productIsProduct Z) hZ) d
      (fun j x => CoherentNerve.sComp (C := PresentableObjR.{w, w + 1}) x
        (CoherentNerve.constSimplex (π j) d)) fun j x => ?_
    exact Functor.functorHom_ext fun _ _ => rfl
  · refine bijective_core_components (Z := Z) y.unop.carrier d
      (fun j x => CoherentNerve.sComp (C := CatObj.{w + 1}) x
        (CoherentNerve.constSimplex ((CoherentNerve.underlying PresentableObjR.forget).map (π j))
          d)) fun j x => ?_
    exact Functor.functorHom_ext fun _ _ => rfl

/-- **The inclusion of `PrL` in infinity-categories preserves small products.** -/
theorem hasPreservedColimit_prL_inclusion_op_coproduct (J : Type (w + 2)) [Small.{w} J]
    (p : (∐ fun _ : J => (Δ[0] : SSet.{w + 2})) ⟶ PrL.{w, w + 1}.op) :
    HasPreservedColimit (opFunctor.map PrL.inclusion) p := by
  have : Quasicategory (SimplicialNerve PresentableObj.{w, w + 1}) := quasicategory_prL
  have : Quasicategory (SimplicialNerve CatObj.{w + 1}) := quasicategory_catInfty
  have := quasicategory_simplicialNerve_op PresentableObj.{w, w + 1}
  have := quasicategory_simplicialNerve_op CatObj.{w + 1}
  have : Small.{w + 1} J := small_lift.{w + 2, w + 1, w} J
  obtain ⟨m, hm⟩ := exists_family_of_coproduct_hom
    (p ≫ (CoherentNerve.opNerveIso PresentableObj.{w, w + 1}).inv)
  let Z : J → SSet.{w + 1} := fun j => (m j).unop.carrier
  have hZ : ∀ j, IsPresentable.{w} (Z j) := fun j => (m j).unop.2.2
  have : Quasicategory (Fan.mk (∏ᶜ Z) (Pi.π Z)).pt := inferInstanceAs (Quasicategory (∏ᶜ Z))
  let P : PresentableObj.{w, w + 1} :=
    ⟨∏ᶜ Z, inferInstance, isPresentable_of_isLimit_fan.{w} (c := Fan.mk _ (Pi.π Z)) (productIsProduct Z) hZ⟩
  let π : ∀ j, P ⟶ (m j).unop := fun j =>
    ⟨Pi.π Z j, (cocontinuous_of_isLimit_fan.{w} (c := Fan.mk _ (Pi.π Z)) (productIsProduct Z) hZ).2 j⟩
  refine hasPreservedColimit_op_mapOfEnriched PresentableObj.forget
    (CoherentNerve.hasPreservedColimit_coproduct
      (CoherentNerve.oppositeFunctor PresentableObj.forget) (fun j => (π j).op)
      (fun y d => ?_) (fun y d => ?_) _ hm)
  · refine bijective_core_part_components y.unop.carrier {g | SSet.PreservesSmallColimits.{w} g}
      (fun _ => {g | SSet.PreservesSmallColimits.{w} g})
      (fun g => preservesSmallColimits_iff_of_isLimit_fan.{w} (c := Fan.mk _ (Pi.π Z)) (productIsProduct Z) hZ) d
      (fun j x => CoherentNerve.sComp (C := PresentableObj.{w, w + 1}) x
        (CoherentNerve.constSimplex (π j) d)) fun j x => ?_
    exact Functor.functorHom_ext fun _ _ => rfl
  · refine bijective_core_components (Z := Z) y.unop.carrier d
      (fun j x => CoherentNerve.sComp (C := CatObj.{w + 1}) x
        (CoherentNerve.constSimplex ((CoherentNerve.underlying PresentableObj.forget).map (π j))
          d)) fun j x => ?_
    exact Functor.functorHom_ext fun _ _ => rfl

end InfinityCat

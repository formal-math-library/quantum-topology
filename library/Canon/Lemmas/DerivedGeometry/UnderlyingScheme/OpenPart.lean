import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.ClassicalPointFunction
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.FibreProduct
import Canon.Lemmas.InfinityCat.UnderObjectsSlice

/-!
# The scheme underlying a part of a prestack

If the points over discrete algebras that lie in a part of a prestack are those that land in an
open of the underlying scheme, then this open underlies the part.

## Main results

* `InfinityCat.mono_nerveMap_elements`, `InfinityCat.mem_range_nerveMap_elements`: elements of a
  subfunctor.
* `DerivedGeometry.Prestack.exists_isUnderlyingMap_subprestack`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry Limits

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u} {α : F ⟶ G}

/-- A chain of elements of a subfunctor is determined by its chain of elements of the functor. -/
theorem mono_nerveMap_elements (hα : ∀ c, Function.Injective (α.app c)) :
    Mono (nerveMap (CategoryOfElements.map α) :
      (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun s t h => ?_
  change ComposableArrows F.Elements d.unop.len at s t
  change s ⋙ CategoryOfElements.map α = t ⋙ CategoryOfElements.map α at h
  refine elementsChain_ext s t (congrArg (· ⋙ CategoryOfElements.π G) h) ?_
  have e : (CategoryOfElements.map α).obj (s.obj 0) = (CategoryOfElements.map α).obj (t.obj 0) :=
    congrArg (fun c : ComposableArrows G.Elements d.unop.len => c.obj 0) h
  generalize s.obj 0 = x at *
  generalize t.obj 0 = y at *
  obtain ⟨c, x⟩ := x
  obtain ⟨d, y⟩ := y
  obtain rfl : c = d := congrArg Sigma.fst e
  exact congrArg (Sigma.mk c) (hα c (eq_of_heq (Sigma.mk.inj e).2))

/-- A chain of elements comes along a map of functors if its first element does. -/
theorem mem_range_nerveMap_elements {d : SimplexCategoryᵒᵖ}
    (x : (nerve G.Elements : SSet.{u + 1}).obj d)
    (h : (nerve G.Elements : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x ∈
      Set.range ((nerveMap (CategoryOfElements.map α) :
        (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements).app (op ⦋0⦌))) :
    x ∈ Set.range ((nerveMap (CategoryOfElements.map α) :
      (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements).app d) := by
  obtain ⟨y, hy⟩ := h
  change ComposableArrows G.Elements d.unop.len at x
  change ComposableArrows F.Elements 0 at y
  have h₀ : (CategoryOfElements.map α).obj (y.obj 0) = x.obj 0 :=
    congrArg (fun c : ComposableArrows G.Elements 0 => c.obj 0) hy
  have h₁ : (y.obj 0).1 = (x.obj 0).1 := congrArg Sigma.fst h₀
  obtain ⟨a, ha⟩ : ∃ a, y.obj 0 = F.elementsMk (x.obj 0).1 a :=
    ⟨h₁ ▸ (y.obj 0).2, Sigma.ext h₁ (eqRec_heq h₁ (y.obj 0).2).symm⟩
  obtain ⟨z, hz, hz₀⟩ := exists_elementsChain (G := F) (x ⋙ CategoryOfElements.π G) a
  refine ⟨z, elementsChain_ext (G := G) _ _ hz ?_⟩
  exact (congrArg (CategoryOfElements.map α).obj (hz₀.trans ha.symm)).trans h₀

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}

/-- The point of the scheme that a point over a discrete algebra gives. -/
abbrev elementMap (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀)
    (v : (classicalPoints Z.obj).left _⦋0⦌) :
    (algSpec (CommRingCat.of k)).obj (op (pointElement e v).1) ⟶ X₀ :=
  (pointElement e v).2

/-- It has the image of the point function. -/
theorem range_classicalPointFunction (he : IsUnderlyingScheme Z.obj X₀ e)
    (v : (classicalPoints Z.obj).left _⦋0⦌) :
    Set.range (classicalPointFunction he v).left = Set.range (elementMap e v).left := by
  have : IsIso ((algSpec (CommRingCat.of k)).map (classicalPointRingMap he v).op).left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      ((algSpec (CommRingCat.of k)).map (classicalPointRingMap he v).op)))
  exact ((algSpec (CommRingCat.of k)).map
    (classicalPointRingMap he v).op).left.surjective.range_comp (elementMap e v).left

/-- An open of a scheme over `k`, with its inclusion. -/
abbrev openInclusion (U : X₀.left.Opens) : Over.mk (U.ι ≫ X₀.hom) ⟶ X₀ :=
  Over.homMk U.ι

/-- The points of a scheme that land in an open are those of the open. -/
theorem range_elementMap_subset_iff {U : X₀.left.Opens}
    {v : (classicalPoints Z.obj).left _⦋0⦌} :
    Set.range (elementMap e v).left ⊆ U ↔ e.app _ v ∈ Set.range ((nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map (openInclusion U))) :
        schemePointsNerve _ ⟶ schemePointsNerve X₀).app (op ⦋0⦌)) := by
  refine ⟨fun h => ?_, ?_⟩
  · let τ : (algSpec (CommRingCat.of k)).obj (op (pointElement e v).1) ⟶
        Over.mk (U.ι ≫ X₀.hom) :=
      Over.homMk (IsOpenImmersion.lift U.ι (elementMap e v).left (by simpa using h))
        ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w (elementMap e v)))
    have hτ : τ ≫ openInclusion U = elementMap e v :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    exact ⟨nerveEquiv.symm (Functor.elementsMk _ (pointElement e v).1 τ),
      nerveEquiv.injective (congrArg (Sigma.mk (pointElement e v).1) hτ)⟩
  · rintro ⟨y, hy⟩
    have hz : (⟨(nerveEquiv y).1, (nerveEquiv y).2 ≫ openInclusion U⟩ :
        ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements) = pointElement e v :=
      congrArg nerveEquiv hy
    change Set.range ((pointElement e v).2 : (algSpec (CommRingCat.of k)).obj
      (op (pointElement e v).1) ⟶ X₀).left ⊆ U
    rw [← hz]
    rintro _ ⟨q, rfl⟩
    exact Subtype.prop (p := (· ∈ U)) _

/-- **An open of the underlying scheme underlies the part of the prestack over it.** -/
theorem exists_isUnderlyingMap_subprestack (he : IsUnderlyingScheme Z.obj X₀ e)
    {P : Set (Z.points _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) {U : X₀.left.Opens}
    (hU : ∀ v, Z.classicalPointVertex v ∈ P ↔ Set.range (elementMap e v).left ⊆ U) :
    ∃ e' : (classicalPoints (Z.subprestack hP).obj).left ⟶
        schemePointsNerve (Over.mk (U.ι ≫ X₀.hom)),
      IsUnderlyingScheme (Z.subprestack hP).obj _ e' ∧
        IsUnderlyingMap (Z.subprestackMap hP).hom e' e (openInclusion U) := by
  let i := (Z.subprestackMap hP).hom
  let m : schemePointsNerve (Over.mk (U.ι ≫ X₀.hom)) ⟶ schemePointsNerve X₀ :=
    nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map (openInclusion U)))
  have : Mono (openInclusion U) := Over.mono_of_mono_left _
  have hm : Mono m := mono_nerveMap_elements fun R a b h => (cancel_mono (openInclusion U)).1 h
  have hv : ∀ v, Z.classicalPointVertex ((classicalPointsMap i).app _ v) ∈ P := fun v => by
    have h : Z.classicalPointVertex ((classicalPointsMap i).app _ v) =
        i.left.app _ ((Z.subprestack hP).classicalPointVertex v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (classicalPointsMap_inclusion_left (Z.subprestackMap hP)) (op ⦋0⦌)) v
    rw [h]
    exact (vertex_mem_fullSubcomplex_iff _).1 ((Z.subprestack hP).classicalPointVertex v).2
  obtain ⟨e', he'⟩ := underObjects.exists_comp_eq_of_full m
    (fun x h => mem_range_nerveMap_elements x (h 0)) (classicalPointsMap i ≫ e)
    fun v => range_elementMap_subset_iff.1 ((hU _).1 (hv v))
  have sq : IsPullback (classicalPointsMap i) e' e m := by
    refine IsPullback.of_forall_isPullback_app fun d => ?_
    rw [Types.isPullback_iff]
    refine ⟨?_, fun x y h => ?_, fun x y h => ?_⟩
    · rw [← NatTrans.comp_app, ← NatTrans.comp_app, he']
    · exact Subtype.ext (Prod.ext
        (Subtype.ext (congrArg (fun z : (classicalPoints Z.obj).left.obj d => z.1.1) h.1))
        (congrArg (fun z : (classicalPoints Z.obj).left.obj d => z.1.2) h.1))
    · have hx : x.1.1 ∈ (InfinityCat.fullSubcomplex Z.points P).obj d := fun w => by
        refine (hU ((classicalPoints Z.obj).left.map w.op x)).2 (range_elementMap_subset_iff.2 ?_)
        refine ⟨(schemePointsNerve _).map w.op y, ?_⟩
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
      exact ⟨⟨(⟨x.1.1, hx⟩, x.1.2), x.2⟩, rfl,
        (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app m).1 hm d)
          ((ConcreteCategory.congr_hom (NatTrans.congr_app he' d) _).trans h)⟩
  refine ⟨e', ⟨?_, ?_⟩, he'.symm⟩
  · have h : e' ≫ m ≫ schemePointsProjection X₀ =
        classicalPointsAlgebra (Z.subprestack hP).obj := by
      rw [← Category.assoc, he', Category.assoc, he.1, classicalPointsMap_algebra]
    exact h
  · have := quasicategory_classicalPoints (Z.subprestack hP)
    exact isEquivalence_of_trivialFibration _ fun n =>
      MorphismProperty.of_isPullback sq he.rlp_monomorphisms _ (inferInstanceAs (Mono _))

end DerivedGeometry.Prestack

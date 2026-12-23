import Canon.AlgebraicTopology.TQFT.Extended.NCategoryCohomology
import Canon.Lemmas.ComplementaryLemmas.CircleCoefficients.Group
import Canon.Lemmas.ComplementaryLemmas.DiscreteFibrations
import Canon.Lemmas.ComplementaryLemmas.FibrationsOver.BaseChange
import Canon.Lemmas.ComplementaryLemmas.SuspensionComplete
import Canon.Lemmas.ComplementaryLemmas.SuspensionGroup

/-!
# Checks of the cohomology of `(∞, n)`-categories

The category `0 → 1` has a local system with a commutative group `A` on its arrow and zero on both
objects. The suspension of `A` is its `K(A, 1)`, and the first cohomology is `A`.

The circle has a model with four points. The product with the circle is a `K(ℤ, 1)` over it, and
its first cohomology has classes that no section of this product stands for.
-/

noncomputable section

namespace ComplementaryLemmas.NCategoryCohomology

open CategoryTheory Opposite Simplicial MonoidalCategory MonObj DeltaGenerated NFoldSimplicialObject
open scoped DeltaGenerated.modelCategoryQuillen

/-- A discrete space has no homotopy groups in positive degrees. -/
theorem subsingleton_homotopyGroup_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    {i : ℕ} (hi : 0 < i) (x : X) : Subsingleton (HomotopyGroup.Pi i X x) := by
  have (p : GenLoop (Fin i) X x) (t) : p.1 t = x :=
    (PreconnectedSpace.constant inferInstance p.1.continuous).trans
      (p.2 (fun _ => 0) ⟨⟨0, hi⟩, .inl rfl⟩)
  have : Subsingleton (GenLoop (Fin i) X x) :=
    ⟨fun p q => Subtype.ext (ContinuousMap.ext fun t => (this p t).trans (this q t).symm)⟩
  exact inferInstanceAs (Subsingleton (_root_.Quotient _))

theorem isEilenbergMacLaneFibration_of_discrete {K C : DeltaGenerated.{0}} [DiscreteTopology K]
    [DiscreteTopology C] (q : K ⟶ C) {m : ℕ} (h : 1 ≤ m → Function.Bijective q.hom.hom) :
    IsEilenbergMacLaneFibration m q := by
  refine ⟨serreFibrations_of_discrete q,
    fun x i hi _ => subsingleton_homotopyGroup_of_discrete hi, fun hm x => ?_,
    fun _ x y a b => (subsingleton_homotopyGroup_of_discrete one_pos y).elim _ _⟩
  obtain ⟨y, hy⟩ := (h hm).2 x
  exact ⟨⟨⟨y, hy⟩⟩, fun a b =>
    Subtype.ext ((h hm).1 (a.2.trans b.2.symm)) ▸ Joined.refl a⟩

section Arrow

variable (A : Type) [TopologicalSpace A] [DiscreteTopology A]

/-- The suspension of `A` is a `K(A, 1)` over the category `0 → 1`. -/
theorem isEilenbergMacLane_suspensionProj : IsEilenbergMacLane 1 (suspensionProj A) := by
  refine ⟨isEilenbergMacLaneFibration_of_discrete _ fun _ => ⟨fun x y h => ?_, fun x => ?_⟩,
    fun x y => isEilenbergMacLaneFibration_of_discrete _ fun h => by simp at h⟩
  · exact suspensionLevel_ext (congrArg (fun z : SuspensionLevel PUnit.{1} 0 => z.1.down 0) h)
  · exact ⟨(⟨(show SuspensionLevel PUnit.{1} 0 from x).1, fun h => (lt_irrefl _ h.down).elim⟩ :
      SuspensionLevel A 0), suspensionLevel_ext rfl⟩

/-- The suspension of `A` is not a `K(A, 2)`, unless `A` is trivial. -/
theorem not_isEilenbergMacLane_suspensionProj [Nontrivial A] :
    ¬IsEilenbergMacLane 2 (suspensionProj A) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact hab (eq_of_joined_suspensionEdge A ((((h.2 _ _).2.2.1 le_rfl
    (((homObjectMap (suspensionProj A) _ _).app _).hom.hom (suspensionEdge A a))).joined
      ⟨suspensionEdge A a, rfl⟩ ⟨suspensionEdge A b, rfl⟩).map continuous_subtype_val))

end Arrow

section Cohomology

attribute [local instance] Over.cartesianMonoidalCategory

local instance {n : ℕ} (C : NFoldSimplicialObject n DeltaGenerated.{0}) :
    BraidedCategory (FibrationsOver C) :=
  .ofCartesianMonoidalCategory

section

variable {n m : ℕ} {C : InftyNCategory.{0} n} (E : C.EilenbergMacLane m)

open scoped Obj in
/-- The cohomology class of a section. -/
def classHom : Additive (𝟙_ (FibrationsOver C.obj) ⟶ E.group.X) →+ E.Cohomology :=
  letI : CartesianMonoidalCategory (FibrationsOver.weakEquivalences C.obj).Localization :=
    .ofHasFiniteProducts
  letI : BraidedCategory (FibrationsOver.weakEquivalences C.obj).Localization :=
    .ofCartesianMonoidalCategory
  letI : (FibrationsOver.weakEquivalences C.obj).Q.Braided := .ofChosenFiniteProducts _
  ((FibrationsOver.weakEquivalences C.obj).Q.homMonoidHom).toAdditive

/-- Over an `(∞, n)-category` with discrete levels, every class with discrete coefficients is that
of a unique section. -/
theorem bijective_classHom [∀ k, DiscreteTopology (C.obj.obj k)]
    [∀ k, DiscreteTopology (E.group.X.obj.left.obj k)] : Function.Bijective (classHom E) :=
  bijective_map_of_isLocal _ (isLocal_of_discrete _) _

variable {D : InftyNCategory.{0} n} (w : D.obj ⟶ C.obj)

/-- Base change preserves fibre products. -/
local instance : (FibrationsOver.baseChange w).functor.Braided :=
  .ofChosenFiniteProducts _

variable {E}

open scoped Obj in
/-- The cohomology of an `(∞, n)`-category is that of an equivalent one with the coefficients pulled
back. -/
def cohomologyEquiv (hw : levelwiseWeakEquivalences n w) {F : D.EilenbergMacLane m}
    (e : (FibrationsOver.baseChange w).functor.mapCommGrp.obj E.group ≅ F.group) :
    E.Cohomology ≃+ F.Cohomology :=
  letI (C : InftyNCategory.{0} n) :
      CartesianMonoidalCategory (FibrationsOver.weakEquivalences C.obj).Localization :=
    .ofHasFiniteProducts
  letI (C : InftyNCategory.{0} n) :
      BraidedCategory (FibrationsOver.weakEquivalences C.obj).Localization :=
    .ofCartesianMonoidalCategory
  letI (C : InftyNCategory.{0} n) : (FibrationsOver.weakEquivalences C.obj).Q.Braided :=
    .ofChosenFiniteProducts _
  have := FibrationsOver.isLocalizedEquivalence_baseChange w hw
  letI i : (FibrationsOver.baseChange w).functor.obj E.group.X ≅ F.group.X :=
    (CommGrp.forget _).mapIso e
  have : IsMonHom i.hom := e.hom.hom.hom.isMonHom_hom
  have : IsMonHom ((FibrationsOver.weakEquivalences D.obj).Q.mapIso i).hom :=
    inferInstanceAs (IsMonHom ((FibrationsOver.weakEquivalences D.obj).Q.map i.hom))
  ((FibrationsOver.sectionsMulEquiv w E.group.X).trans
    (Hom.mulEquivCongrRight ((FibrationsOver.weakEquivalences D.obj).Q.mapIso i) _)).toAdditive

end

/-- The category `0 → 1`. -/
def arrow : InftyNCategory.{0} 1 :=
  ⟨oneFold (suspension PUnit.{1}), isCompleteSegalSpace_one_suspension⟩

instance (k) : DiscreteTopology (arrow.obj.obj k) :=
  inferInstanceAs (DiscreteTopology ((oneFold (suspension PUnit.{1})).obj k))

variable (A : Type) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]

/-- The local system on `0 → 1` with `A` on the arrow and zero on both objects. -/
def arrowCoefficients : arrow.EilenbergMacLane 1 where
  group := suspensionGroup A
  isCompleteSegalSpace := isCompleteSegalSpace_one_suspension (W := A)
  le_degree := le_rfl
  isEilenbergMacLane := isEilenbergMacLane_suspensionProj A

instance (k) : DiscreteTopology ((arrowCoefficients A).group.X.obj.left.obj k) :=
  inferInstanceAs (DiscreteTopology ((oneFold (suspension A)).obj k))

/-- The first cohomology of `0 → 1` with these coefficients is `A`. -/
def cohomologyArrow : (arrowCoefficients A).Cohomology ≃+ Additive A :=
  (AddEquiv.ofBijective _ (bijective_classHom (arrowCoefficients A))).symm.trans
    ((suspensionGroupEquiv A _).trans (suspensionSections A)).toAdditive

/-- The four-point model of the circle. -/
abbrev pseudoCircle : InftyNCategory.{0} 0 :=
  .ofSpace (.of KTheory.PseudoCircle)

/-- The product of the four-point model with the circle is a `K(ℤ, 1)`. -/
def circleCoefficients : pseudoCircle.EilenbergMacLane 1 where
  group := PseudoCircle.circleGroup _
  isCompleteSegalSpace := (InftyNCategory.ofSpace (.of (KTheory.PseudoCircle × Circle))).property
  le_degree := zero_le_one
  isEilenbergMacLane := ⟨(PseudoCircle.circleBundle _).property _, fun x _ hi h =>
    PseudoCircle.subsingleton_homotopyGroup_fibre x (lt_of_le_of_ne hi h.symm),
    fun _ => PseudoCircle.pathConnectedSpace_fibre, fun _ => PseudoCircle.mul_comm_fibre⟩

/-- Some classes of the circle are not those of sections over the four-point model. -/
theorem not_surjective_classHom : ¬Function.Surjective (classHom circleCoefficients) := by
  intro h
  obtain ⟨c, hc⟩ := PseudoCircle.exists_ne_map_constSection (Fin 0 → SimplexCategoryᵒᵖ)
  obtain ⟨s, hs⟩ := h c
  obtain ⟨u, rfl⟩ := PseudoCircle.exists_eq_constSection _ s
  exact hc u hs.symm

/-- The first cohomology of the circle is not trivial. -/
theorem nontrivial_cohomology_circle : Nontrivial circleCoefficients.Cohomology := by
  obtain ⟨c, hc⟩ := PseudoCircle.exists_ne_map_constSection (Fin 0 → SimplexCategoryᵒᵖ)
  exact ⟨c, _, hc 1⟩

end Cohomology

end ComplementaryLemmas.NCategoryCohomology

end

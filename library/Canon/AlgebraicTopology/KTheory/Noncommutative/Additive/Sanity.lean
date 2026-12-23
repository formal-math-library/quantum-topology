import Canon.AlgebraicTopology.KTheory.Noncommutative.Additive
import Canon.AlgebraicTopology.Quasicategory.Presentable.Localization
import Canon.Lemmas.ComplementaryLemmas.AdjunctionOntoImage
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.Presentable.ReflectiveImage
import Canon.Models.FurtherNotions.DerivedReflection.Reflector

/-!
# Tests for localization functors

A localization functor onto a subcategory is a functor with a fully faithful right adjoint, and up
to an equivalence every functor with a fully faithful right adjoint is one.  The functor from the
differential graded nerve of the chain complexes of a Grothendieck abelian category to the derived
infinity-category is an example.  There is no localization functor from `{0 < 1}` onto its least
element, and none onto a subcategory that is not full.
-/

namespace ComplementaryLemmas.LocalizationFunctorSanity

open CategoryTheory SSet Simplicial Opposite InfinityCat

universe w v u

attribute [local instance] TwoCells.homCategoryQCat

/-- A localization functor has a fully faithful right adjoint. -/
theorem isReflectiveLocalization {X : SSet.{u}} {L : X.Subcomplex} (γ : LocalizationFunctor X L) :
    SSet.QCat.IsReflectiveLocalization (ObjectProperty.homMk γ.γ :
      (⟨X, γ.quasicategory⟩ : SSet.QCat.{u}) ⟶ ⟨_, γ.quasicategoryLocal⟩) :=
  ⟨_, γ.adj, γ.counit_isIso⟩

/-- A left adjoint of the inclusion of a full subcategory is a localization functor. -/
theorem exists_eq_of_isLeftAdjoint {X : SSet.{u}} [X.Quasicategory] {P : Set (X _⦋0⦌)}
    {l : X ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u})}
    (hl : IsLeftAdjoint l (InfinityCat.fullSubcomplex X P).ι) :
    ∃ γ : LocalizationFunctor X (InfinityCat.fullSubcomplex X P), γ.γ = l := by
  let C : SSet.QCat.{u} := ⟨X, inferInstance⟩
  let D : SSet.QCat.{u} := ⟨(InfinityCat.fullSubcomplex X P : SSet.{u}), inferInstance⟩
  let F : C ⟶ D := ObjectProperty.homMk l
  let G : D ⟶ C := ObjectProperty.homMk (InfinityCat.fullSubcomplex X P).ι
  obtain ⟨a⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := G) hl
  have hG : ∀ x y : D.obj _⦋0⦌, Function.Bijective
      ((HoCat.functor G).map : (hoObj x ⟶ hoObj y) → _) := fun x y =>
    MappingClass.bijective_map_of_isHomotopyEquivalence G.hom
      (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι P) x y)
  have : (HoCat.functor G).Full := ⟨fun {x y} => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    exact (hG x y).2⟩
  have : (HoCat.functor G).Faithful := ⟨fun {x y} => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    exact (hG x y).1⟩
  have hc : IsInvertibleTransformation a.counit :=
    a.isInvertibleTransformation_counit_iff_fullyFaithful.2 ⟨.ofFullyFaithful _⟩
  exact ⟨{
    quasicategory := inferInstance
    quasicategoryLocal := inferInstance
    γ := l
    adj :=
      { unit := TwoCells.twoCell a.unit a.ι₀_unit a.ι₁_unit
        counit := TwoCells.twoCell a.counit a.ι₀_counit a.ι₁_counit
        left_triangle := (TwoCells.leftZigzag_twoCell_iff _ _ _ _ _ _).2 a.left_triangle
        right_triangle := (TwoCells.rightZigzag_twoCell_iff _ _ _ _ _ _).2 a.right_triangle }
    counit_isIso := TwoCells.isIso_twoCell _ _ _ hc }, rfl⟩

/-- **The derived infinity-category.**  For a Grothendieck abelian category there is a localization
functor from the differential graded nerve of all chain complexes onto the derived
infinity-category. -/
theorem nonempty_derivedInfinityCategory (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] :
    Nonempty (LocalizationFunctor (dgNerve ℤ (ChainComplex A ℤ)) (InfinityCat.fullSubcomplex _
      (FurtherNotions.DerivedReflection.fibrantObjects A))) := by
  obtain ⟨L, hL⟩ := FurtherNotions.DerivedReflection.exists_isLeftAdjoint_ι.{w} A
  exact (exists_eq_of_isLeftAdjoint hL).nonempty

/-- Every functor with a fully faithful right adjoint is, up to an equivalence of its target, a
localization functor onto a full subcategory. -/
theorem exists_isEquivalence {C D : SSet.QCat.{u}} {F : C ⟶ D}
    (hF : SSet.QCat.IsReflectiveLocalization F) :
    ∃ P : Set (C.obj _⦋0⦌), Nonempty (LocalizationFunctor C.obj (InfinityCat.fullSubcomplex _ P)) ∧
      IsEquivalence ((InfinityCat.fullSubcomplex C.obj P).ι ≫ F.hom) := by
  have hC : Quasicategory C.obj := C.property
  obtain ⟨G, adj, hε⟩ := hF
  obtain ⟨u, u₀, u₁, hu⟩ := TwoCells.exists_twoCell_eq adj.unit
  obtain ⟨c, c₀, c₁, hc⟩ := TwoCells.exists_twoCell_eq adj.counit
  let a : InfinityCat.Adjunction F G :=
    { unit := u
      counit := c
      ι₀_unit := u₀
      ι₁_unit := u₁
      ι₀_counit := c₀
      ι₁_counit := c₁
      left_triangle := (TwoCells.leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
        (by rw [hu, hc]; exact adj.left_triangle)
      right_triangle := (TwoCells.rightZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
        (by rw [hu, hc]; exact adj.right_triangle) }
  have hinv : IsInvertibleTransformation a.counit := by
    have : IsIso (TwoCells.twoCell c c₀ c₁) := hc ▸ hε
    exact TwoCells.isInvertibleTransformation_of_isIso_twoCell c c₀ c₁
  obtain ⟨l, hl⟩ := a.exists_isLeftAdjoint_unitInvertibleObjects hinv
  obtain ⟨E, hE, hE'⟩ := a.exists_isEquivalence_unitInvertibleObjects hinv
  exact ⟨a.unitInvertibleObjects, (exists_eq_of_isLeftAdjoint hl).nonempty, hE ▸ hE'⟩

/-- A localization functor comes with a map from every object to its localization. -/
theorem nonempty_edge {X : SSet.{u}} {L : X.Subcomplex} (γ : LocalizationFunctor X L)
    (x : X _⦋0⦌) : Nonempty (Edge x (γ.γ.app _ x).1) := by
  obtain ⟨u, u₀, u₁, -⟩ := TwoCells.exists_twoCell_eq γ.adj.unit
  exact ⟨TwoCells.componentEdge u u₀ u₁ x⟩

/-- There is no localization functor from `{0 < 1}` onto its least element. -/
theorem isEmpty_least : IsEmpty (LocalizationFunctor (nerve (Fin 2))
    (InfinityCat.fullSubcomplex _ {nerveEquiv.symm 0})) := by
  refine ⟨fun γ => ?_⟩
  let x : (nerve (Fin 2)) _⦋0⦌ := nerveEquiv.symm 1
  obtain ⟨e⟩ := nonempty_edge γ x
  have h : (γ.γ.app _ x).1 = nerveEquiv.symm 0 :=
    (vertex_mem_fullSubcomplex_iff _).1 (γ.γ.app _ x).2
  exact absurd (leOfHom (nerve.homEquiv (h ▸ e))) (by decide)

/-- The subcategory `{0 < 1}` of the category with the objects `0` and `1` and one morphism between
any two objects.  It contains all objects and is not full. -/
abbrev arrow : (nerve (Codiscrete (Fin 2))).Subcomplex :=
  Subcomplex.range (nerveMap (Codiscrete.functor id : Fin 2 ⥤ Codiscrete (Fin 2)))

/-- An edge of the subcategory `{0 < 1}` does not decrease. -/
theorem le_of_edge_arrow {a b : (arrow : SSet.{0}) _⦋0⦌} (e : Edge a b) :
    (nerveEquiv a.1).as ≤ (nerveEquiv b.1).as := by
  obtain ⟨e', he'⟩ := e.edge.2
  have ha : (nerveEquiv a.1).as = ComposableArrows.left (n := 1) e' :=
    (congrArg Codiscrete.as (nerve.left_edge (e.map arrow.ι))).symm.trans
      (congrArg (fun z => (ComposableArrows.left (n := 1) z).as) he'.symm)
  have hb : (nerveEquiv b.1).as = ComposableArrows.right (n := 1) e' :=
    (congrArg Codiscrete.as (nerve.right_edge (e.map arrow.ι))).symm.trans
      (congrArg (fun z => (ComposableArrows.right (n := 1) z).as) he'.symm)
  exact ha.trans_le ((leOfHom (ComposableArrows.hom (n := 1) e')).trans_eq hb.symm)

/-- **A subcategory that is not full.**  Its inclusion can have a left adjoint, as that of `{0 < 1}`
does here, but there is no localization functor onto it. -/
theorem isEmpty_arrow : IsEmpty (LocalizationFunctor (nerve (Codiscrete (Fin 2))) arrow) := by
  refine ⟨fun γ => ?_⟩
  obtain ⟨c, c₀, c₁, hc⟩ := TwoCells.exists_twoCell_eq γ.adj.counit
  have : IsIso (TwoCells.twoCell c c₀ c₁) := hc ▸ γ.counit_isIso
  have hinv := TwoCells.isInvertibleTransformation_of_isIso_twoCell c c₀ c₁
  let x (i : Fin 2) : (nerve (Codiscrete (Fin 2))) _⦋0⦌ := nerveEquiv.symm ⟨i⟩
  let l (i : Fin 2) : (arrow : SSet.{0}) _⦋0⦌ := ⟨x i, nerveEquiv.symm i, rfl⟩
  obtain ⟨e, -, -, -⟩ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
    (f' := TwoCells.componentEdge c c₀ c₁ (l 1)) rfl (hinv (l 1))
  have h₁ := le_of_edge_arrow e
  have h₂ := le_of_edge_arrow ((nerve.edgeMk (Codiscrete.iso ⟨1⟩ ⟨0⟩).hom).map γ.γ)
  have h₃ := le_of_edge_arrow (TwoCells.componentEdge c c₀ c₁ (l 0))
  have h : (1 : Fin 2) ≤ 0 := h₁.trans (h₂.trans h₃)
  exact absurd h (by decide)

end ComplementaryLemmas.LocalizationFunctorSanity

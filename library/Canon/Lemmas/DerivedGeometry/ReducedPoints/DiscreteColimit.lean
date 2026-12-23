import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.OrdinaryAlgebras
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# The colimit of the subalgebras of finite type in animated algebras without homotopy groups

The ordinary algebras are equivalent to the `0`-truncated animated algebras, so the cocone of the
subalgebras of finite type of an algebra is a colimit cocone among these.

## Main results

* `ReducedPoints.exists_isColimitCocone_subCatCocone`: the colimit cocone, for any algebra.
* `ReducedPoints.exists_isColimitCocone_truncated`: its form on the index of reduced algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry

namespace ReducedPoints

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The subalgebras of finite type with the homs of algebras. -/
abbrev SubCat : Type (u + 1) :=
  InducedCategory (FGSubalgebra A) fun S : SubIndex A => AsSmall.down.obj S

/-- An index as an object of the subalgebras with the homs of algebras. -/
def toSubCat (S : SubIndex A) : SubCat A := S

/-- A subalgebra as an object with the homs of algebras. -/
def subCatObj (S : FGSubalgebra A) : SubCat A := toSubCat A (AsSmall.up.obj S)

/-- The change of homs. -/
def subCatFunctor : SubIndex A ⥤ SubCat A where
  obj := toSubCat A
  map {S T} h := InducedCategory.homMk (X := toSubCat A S) (Y := toSubCat A T) (AsSmall.down.map h)

/-- The subalgebras, in the universe of algebras. -/
def subCatForget : SubCat A ⥤ FGSubalgebra A :=
  inducedFunctor _

/-- The two indices of subalgebras have one nerve. -/
def subIndexIso : (nerve (SubIndex A) : SSet.{u + 1}) ≅ nerve (SubCat A) where
  hom :=
    { app := fun _ => ↾fun σ => σ ⋙ subCatFunctor A
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun σ => σ ⋙ subCatForget A ⋙ AsSmall.up
      naturality := fun _ _ _ => rfl }

/-- The cocone of the subalgebras of finite type in commutative algebras. -/
def subCatCocone : Cocone (subCatForget A ⋙ diagram A) :=
  (cocone A).whisker (subCatForget A)

/-- It is a colimit cocone. -/
theorem nonempty_isColimit_subCatCocone : Nonempty (IsColimit (subCatCocone A)) :=
  ⟨{  desc := fun s => (isColimitCocone A).desc
        { pt := s.pt
          ι :=
            { app := fun S => s.ι.app (subCatObj A S)
              naturality := fun S T h => s.ι.naturality
                (InducedCategory.homMk (X := subCatObj A S) (Y := subCatObj A T) h) } }
      fac := fun s S => (isColimitCocone A).fac _ ((subCatForget A).obj S)
      uniq := fun s m hm => (isColimitCocone A).uniq
        { pt := s.pt
          ι :=
            { app := fun S => s.ι.app (subCatObj A S)
              naturality := fun S T h => s.ι.naturality
                (InducedCategory.homMk (X := subCatObj A S) (Y := subCatObj A T) h) } } m
        fun S => hm (subCatObj A S) }⟩

/-- The cocone on the subalgebras is the restriction of the cocone on the index. -/
theorem subMap_indexForgetCocone [IsReduced A] :
    subMap A ▷ Δ[1] ≫ InfinityCat.nerveCocone (indexForgetCocone A) =
      (subIndexIso A).hom ▷ Δ[1] ≫ InfinityCat.nerveCocone (subCatCocone A) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨σ, t⟩ => ?_
  have key : ∀ (i : Fin 2) (S : SubIndex A),
      (InfinityCat.transformationFunctor (indexForgetCocone A).ι).obj (i, (subFunctor A).obj S) =
        (InfinityCat.transformationFunctor (subCatCocone A).ι).obj
          (i, (subCatFunctor A).obj S) := by
    intro i S
    fin_cases i <;> rfl
  have keyMap : ∀ (i j : Fin 2) (f : i ⟶ j) (S T : SubIndex A) (g : S ⟶ T),
      (InfinityCat.transformationFunctor (indexForgetCocone A).ι).map
          (((f, (subFunctor A).map g) :
            (i, (subFunctor A).obj S) ⟶ (j, (subFunctor A).obj T))) ≍
        (InfinityCat.transformationFunctor (subCatCocone A).ι).map
          (((f, (subCatFunctor A).map g) :
            (i, (subCatFunctor A).obj S) ⟶ (j, (subCatFunctor A).obj T))) := by
    intro i j f S T g
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (leOfHom f) (by decide)
  exact Functor.hext (fun _ => key _ _) fun _ _ _ => keyMap _ _ _ _ _ _

/-- A `0`-truncated algebra is one with homotopy discrete values. -/
theorem isTruncated_iff_mem_discreteVertices (w : (animatedAlgebras k) _⦋0⦌) :
    animatedAlgebras.IsTruncated 0 w ↔
      (animatedAlgebras.ι k).app _ w ∈ discreteVertices k :=
  animatedAlgebras.forall_subsingleton_iff_mem_discreteVertices k w

/-- The discrete vertices are animated algebras. -/
theorem discreteVertices_subset : discreteVertices k ⊆ animatedVertices k := fun _ h => h.1

/-- The vertices of a simplex of animated algebras are animated algebras. -/
theorem vertex_mem {d : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj d)
    (i : ⦋0⦌ ⟶ d.unop) :
    (animatedAlgebras.ι k).app _ ((animatedAlgebras k).map i.op σ) =
      (presheafQCat k).obj.map i.op ((animatedAlgebras.ι k).app d σ) :=
  NatTrans.naturality_apply (animatedAlgebras.ι k) i.op σ

/-- The subalgebras of finite type, with the homs of algebras, have `A` as their colimit among
`0`-truncated animated algebras, for any algebra `A`. -/
theorem exists_isColimitCocone_subCatCocone :
    ∃ (h : (nerve (SubIndex A) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (animatedAlgebras.truncated (k := k) 0 : SSet.{u + 1}))
      (x : (animatedAlgebras.truncated (k := k) 0 : SSet.{u + 1}) _⦋0⦌),
      InfinityCat.IsColimitCocone h x ∧
        h ≫ (animatedAlgebras.truncated 0).ι = (subIndexIso A).hom ▷ Δ[1] ≫
          InfinityCat.nerveCocone (subCatCocone A) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  obtain ⟨J, hJ, hJe⟩ := exists_isEquivalence_toDiscrete k
  let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  let T := animatedAlgebras.truncated (k := k) 0
  -- discrete values and truncation are one condition
  let a : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subfunctor.lift D.ι (by rintro d _ ⟨σ, rfl⟩ i; exact (σ.2 i).1)
  have ha : a ≫ animatedAlgebras.ι k = D.ι := Subfunctor.lift_ι _ _
  let θ : (D : SSet.{u + 1}) ⟶ T :=
    Subfunctor.lift a (by
      rintro d _ ⟨σ, rfl⟩ i
      refine (isTruncated_iff_mem_discreteVertices _).2 ?_
      rw [vertex_mem, ← NatTrans.comp_app_apply, ha]
      exact σ.2 i)
  let η : (T : SSet.{u + 1}) ⟶ D :=
    Subfunctor.lift (T.ι ≫ animatedAlgebras.ι k) (by
      rintro d _ ⟨σ, rfl⟩ i
      rw [NatTrans.comp_app_apply, ← vertex_mem]
      exact (isTruncated_iff_mem_discreteVertices _).1 (σ.2 i))
  have : IsIso θ := ⟨η, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => rfl,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => rfl⟩
  obtain ⟨hC, hD, -⟩ := id hJe
  let J' : (⟨_, hC⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hD⟩ := ObjectProperty.homMk J
  obtain ⟨G, ⟨ad⟩, -, -⟩ := InfinityCat.exists_adjoints_of_isEquivalence (Φ := J') hJe
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory J' G).2 ⟨ad⟩
  have hc := (InfinityCat.isColimitCocone_nerveCocone_iff (subCatCocone A)).2
    (nonempty_isColimit_subCatCocone A)
  have hc' := (InfinityCat.isColimitCocone_comp_iso_iff θ _ _).2
    (adj.isColimitCocone_comp (hc.iso_comp (subIndexIso A)))
  refine ⟨_, _, hc', ?_⟩
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subfunctor.ι _))
  have hθ : θ ≫ T.ι = a := Subfunctor.lift_ι _ _
  rw [Category.assoc, hθ, ← cancel_mono (animatedAlgebras.ι k)]
  simp only [Category.assoc, ha]
  exact congrArg (fun φ => (subIndexIso A).hom ▷ Δ[1] ≫ InfinityCat.nerveCocone (subCatCocone A) ≫ φ) hJ

/-- **The subalgebras of finite type have `A` as their colimit among `0`-truncated animated
algebras.** -/
theorem exists_isColimitCocone_truncated [IsReduced A] :
    ∃ (h : (nerve (SubIndex A) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (animatedAlgebras.truncated (k := k) 0 : SSet.{u + 1}))
      (x : (animatedAlgebras.truncated (k := k) 0 : SSet.{u + 1}) _⦋0⦌),
      InfinityCat.IsColimitCocone h x ∧
        h ≫ (animatedAlgebras.truncated 0).ι = subMap A ▷ Δ[1] ≫ indexCocone A := by
  obtain ⟨h, x, hh, he⟩ := exists_isColimitCocone_subCatCocone A
  exact ⟨h, x, hh, he.trans (by
    rw [indexCocone, ← Category.assoc (subMap A ▷ Δ[1]), subMap_indexForgetCocone,
      Category.assoc])⟩

end ReducedPoints

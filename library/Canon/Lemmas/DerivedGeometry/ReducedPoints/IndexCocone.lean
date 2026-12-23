import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FiniteTypeSubalgebras
import Canon.Lemmas.InfinityCat.Filtered.ConePoints
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.FiniteType

/-!
# Points over the reduced algebras of finite type that map to a reduced algebra

The subalgebras of finite type of a reduced algebra `A` are a directed order, and they map to the
reduced algebras of finite type over `A`.  These map to animated algebras with a cocone to `A`.

For a left fibration over animated algebras whose values on the subalgebras have the value at `A`
as their colimit, a finite diagram of points over the reduced algebras of finite type over `A`
that end at one point over `A` is joined by homotopies to a constant one.

## Main definitions

* `ReducedPoints.Index A`: the reduced algebras of finite type over `A`.
* `ReducedPoints.SubIndex A`: the subalgebras of finite type, and `ReducedPoints.subMap A`.
* `ReducedPoints.indexCocone A`: the cocone in animated algebras.

## Main results

* `ReducedPoints.exists_homotopy_const_sub`: subalgebras of finite type are filtered.
* `ReducedPoints.exists_eqvGen_homotopy_const_index`: finite diagrams of points are null.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

/-- Functors to a full subcategory are determined by their composites with the inclusion. -/
theorem eq_of_comp_ι {J C : Type*} [Category J] [Category C] {P : ObjectProperty C}
    {F G : J ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G :=
  CategoryTheory.Functor.ext (fun i => ObjectProperty.FullSubcategory.ext (Functor.congr_obj h i))
    fun i j f => P.ι.map_injective <| by
      simpa [eqToHom_map] using Functor.congr_hom h f

/-- A diagram in the nerve of a category all of whose values have exactly one map to `t` has a
homotopy to the constant diagram at `t`. -/
theorem exists_homotopy_const_nerve {C : Type u} [Category.{v} C] {S : SSet.{max u v}}
    (s : S ⟶ nerve C) (t : C)
    (hs : ∀ x : S _⦋0⦌, Nonempty (Unique (nerveEquiv (s.app _ x) ⟶ t))) :
    ∃ H : S ⊗ Δ[1] ⟶ nerve C, ι₀ ≫ H = s ∧ ι₁ ≫ H = const (nerveEquiv.symm t) := by
  let P : ObjectProperty C := fun c => Nonempty (Unique (c ⟶ t))
  have hmem : ∀ {n : SimplexCategoryᵒᵖ} (x : S.obj n) (i : Fin (n.unop.len + 1)),
      P ((s.app n x).obj i) := by
    intro n x i
    have h := hs (S.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
    rw [NatTrans.naturality_apply] at h
    exact h
  let s' : S ⟶ nerve P.FullSubcategory :=
    { app := fun n => ↾fun x => P.lift (s.app n x) (hmem x)
      naturality := fun n m φ => ConcreteCategory.hom_ext _ _ fun x => by
        refine eq_of_comp_ι ?_
        exact NatTrans.naturality_apply s φ x }
  have hs' : s' ≫ nerveMap P.ι = s := rfl
  let α : P.ι ⟶ (Functor.const P.FullSubcategory).obj t :=
    { app := fun c => c.property.some.default
      naturality := fun c d f => c.property.some.uniq _ |>.trans (c.property.some.uniq _).symm }
  refine ⟨s' ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α, ?_, ?_⟩
  · rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, hs']
  · rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, InfinityCat.nerveMap_const]
    exact comp_const _ _

end SSet

namespace ReducedPoints

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Being a reduced algebra of finite type. -/
def isIndex : ObjectProperty (Over A) := fun B =>
  Algebra.FiniteType k B.left ∧ IsReduced B.left

/-- The subalgebras of finite type of `A`, as an index in the universe of animated algebras. -/
abbrev SubIndex : Type (u + 1) := AsSmall.{u + 1} (FGSubalgebra A)

/-- The reduced algebras of finite type over `A`. -/
abbrev Index : Type (u + 1) := (isIndex A).FullSubcategory

/-- A subalgebra of finite type of a reduced algebra, as a reduced algebra over it. -/
def subObj [IsReduced A] (S : FGSubalgebra A) : Index A :=
  ⟨Over.mk (CommAlgCat.ofHom S.1.val : CommAlgCat.of k S.1 ⟶ A),
    finiteType_diagram A S, isReduced_diagram A S⟩

/-- The subalgebras of finite type among the reduced algebras over `A`. -/
def subFunctor [IsReduced A] : SubIndex A ⥤ Index A where
  obj S := subObj A (AsSmall.down.obj S)
  map h := ObjectProperty.homMk (Over.homMk ((diagram A).map (AsSmall.down.map h))
    (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)))

/-- The map of nerves of the subalgebras of finite type to the reduced algebras over `A`. -/
def subMap [IsReduced A] :
    (nerve (SubIndex A) : SSet.{u + 1}) ⟶ nerve (Index A) where
  app _ := ↾fun σ => σ ⋙ subFunctor A
  naturality _ _ _ := rfl

/-- The cocone of the reduced algebras over `A`, with apex `A`. -/
@[simps pt]
def indexForgetCocone : Cocone ((isIndex A).ι ⋙ Over.forget A) where
  pt := A
  ι :=
    { app := fun B => B.obj.hom
      naturality := fun _ _ f => (Over.w f.hom).trans (Category.comp_id _).symm }

/-- An algebra as a vertex of animated algebras. -/
noncomputable abbrev discreteAlgebra (B : CommAlgCat.{u} k) :
    (DerivedGeometry.animatedAlgebras k) _⦋0⦌ :=
  (DerivedGeometry.animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (show (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ from nerveEquiv.symm B)

/-- The cocone of the reduced algebras over `A` in animated algebras. -/
noncomputable def indexCocone :
    (nerve (Index A) : SSet.{u + 1}) ⊗ Δ[1] ⟶ DerivedGeometry.animatedAlgebras k :=
  InfinityCat.nerveCocone (indexForgetCocone A) ≫
    DerivedGeometry.animatedAlgebras.ofAlgebraFunctor k

/-- The apex of the cocone is the discrete algebra `A`. -/
@[reassoc]
theorem ι₁_indexCocone : SSet.ι₁ ≫ indexCocone A = SSet.const (discreteAlgebra A) := by
  rw [indexCocone, InfinityCat.ι₁_nerveCocone_assoc]
  exact SSet.const_comp _ _

variable {A}

/-- An algebra over `A` whose image lies in a subalgebra has exactly one map to it. -/
theorem nonempty_unique_hom [IsReduced A] (B : Over A) (S : FGSubalgebra A)
    (h : B.hom.hom.range ≤ S.1) : Nonempty (Unique (B ⟶ (subObj A S).obj)) := by
  let f : B ⟶ (subObj A S).obj :=
    Over.homMk (CommAlgCat.ofHom (B.hom.hom.codRestrict S.1 fun b => h ⟨b, rfl⟩))
      (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  refine ⟨{ default := f, uniq := fun g => ?_ }⟩
  refine Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun b => Subtype.ext ?_))
  exact congr(($(Over.w g)).hom b)

/-- The values of a finite family of algebras of finite type over `A` lie in one subalgebra of
finite type. -/
theorem exists_range_le {ι : Type*} [Finite ι] (B : ι → Over A)
    (hB : ∀ i, Algebra.FiniteType k (B i).left) :
    ∃ S : FGSubalgebra A, ∀ i, (B i).hom.hom.range ≤ S.1 := by
  let R : ι → FGSubalgebra A := fun i => ⟨(B i).hom.hom.range, by
    have := hB i
    exact (Subalgebra.fg_iff_finiteType _).mpr
      (this.of_surjective (B i).hom.hom.rangeRestrict (AlgHom.rangeRestrict_surjective _))⟩
  obtain ⟨S, hS⟩ := Finite.exists_le R
  exact ⟨S, fun i => hS i⟩

variable (A)

/-- The subalgebras of finite type are filtered: a finite diagram has a cone. -/
theorem exists_homotopy_const_sub (T : SSet.{u + 1}) [T.Finite] (s : T ⟶ nerve (SubIndex A)) :
    ∃ (v : (nerve (SubIndex A) : SSet.{u + 1}) _⦋0⦌) (H : T ⊗ Δ[1] ⟶ nerve (SubIndex A)),
      SSet.ι₀ ≫ H = s ∧ SSet.ι₁ ≫ H = SSet.const v := by
  obtain ⟨S, hS⟩ := Finite.exists_le fun x : T _⦋0⦌ =>
    AsSmall.down.obj (nerveEquiv (s.app _ x))
  refine ⟨_, SSet.exists_homotopy_const_nerve s (AsSmall.up.obj S) fun x => ⟨?_⟩⟩
  exact
    { default := ⟨homOfLE (hS x)⟩
      uniq := fun g => ULift.ext _ _ (Subsingleton.elim _ _) }

/-- A finite diagram of reduced algebras of finite type over `A` moves to one subalgebra. -/
theorem exists_homotopy_const_index [IsReduced A] (T : SSet.{u + 1}) [T.Finite]
    (s : T ⟶ nerve (Index A)) :
    ∃ (v : (nerve (SubIndex A) : SSet.{u + 1}) _⦋0⦌) (H : T ⊗ Δ[1] ⟶ nerve (Index A)),
      SSet.ι₀ ≫ H = s ∧ SSet.ι₁ ≫ H = SSet.const ((subMap A).app _ v) := by
  obtain ⟨S, hS⟩ := exists_range_le (fun x : T _⦋0⦌ => (nerveEquiv (s.app _ x)).obj)
    fun x => (nerveEquiv (s.app _ x)).property.1
  obtain ⟨H, h₀, h₁⟩ := SSet.exists_homotopy_const_nerve s (subObj A S) fun x =>
    (nonempty_unique_hom _ S (hS x)).map fun u =>
      @Equiv.unique _ _ u (isIndex A).fullyFaithfulι.homEquiv
  refine ⟨nerveEquiv.symm (AsSmall.up.obj S), H, h₀, h₁.trans (congrArg SSet.const ?_)⟩
  exact ComposableArrows.ext₀ rfl

/-- **Finite diagrams of points over a reduced algebra are null.**  If the values of a left
fibration on the subalgebras of finite type of a reduced algebra `A` are weakly equivalent to
those on their cocone to `A`, a finite diagram of points over reduced algebras of finite type that
end at `y` is joined by homotopies to a constant one, over a subalgebra of finite type. -/
theorem exists_eqvGen_homotopy_const_index [IsReduced A] {Y : SSet.{u + 1}}
    {p : Y ⟶ DerivedGeometry.animatedAlgebras k} (hp : SSet.leftFibrations p)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A))
        SSet.ι₀))
    {y : Y _⦋0⦌}
    (hy : p.app _ y = discreteAlgebra A)
    {T : SSet.{u + 1}} [T.Finite] (s : T ⟶ SSet.Eventual.conePoints p (indexCocone A) y) :
    ∃ (S : (nerve (SubIndex A) : SSet.{u + 1}) _⦋0⦌)
      (m : (SSet.Eventual.conePoints p (indexCocone A) y) _⦋0⦌),
      (SSet.Eventual.conePointsBase p (indexCocone A) y).app _ m =
          (subMap A).app _ S ∧
        Relation.EqvGen (fun a c : T ⟶ SSet.Eventual.conePoints p (indexCocone A) y =>
          Nonempty (SSet.Homotopy a c)) s (SSet.const m) := by
  obtain ⟨v, H, h₀, h₁⟩ := exists_homotopy_const_index A T
    (s ≫ SSet.Eventual.conePointsBase p (indexCocone A) y)
  exact SSet.Eventual.exists_eqvGen_homotopy_const_of_isWeakEquivalence hp
    (exists_homotopy_const_sub A) hw (by rw [ι₁_indexCocone, hy]) s H h₀ h₁

end ReducedPoints

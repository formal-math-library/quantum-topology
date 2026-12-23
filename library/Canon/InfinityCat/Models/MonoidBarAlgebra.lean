import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.MonoidBar

/-!
# Algebras in the bar construction of a monoid

In the nerve of the category of elements of a functor to sets every edge is coCartesian, so the
algebras in it over a map `π` to the base are all the maps compatible with `π`; over the
identity of the base they are the families of elements, one in each value of the functor, that
the maps of the functor carry to one another.  For the bar construction of a monoid `M`, the
monoidal infinity-category of `M` with only identity morphisms, there is exactly one such
family, that of the units: the only algebra is the unit.

## Main results

* `InfinityCat.isDeltaAlg_nerveMap_π_iff`: the algebras in a nerve of elements are the
  compatible maps.
* `InfinityCat.exists_section_eq_liftElements`, `InfinityCat.section_natural`,
  `InfinityCat.section_ext`: a section of a nerve of elements is given by a natural family of
  elements and determined by it.
* `InfinityCat.MonoidBar.unitSection M`: the section of the bar construction at the units;
  `InfinityCat.MonoidBar.isDeltaAlg_unitSection`: it is an algebra;
  `InfinityCat.MonoidBar.eq_unitSection_of_isDeltaAlg`: it is the only one.
-/

namespace InfinityCat

universe v u

open CategoryTheory SSet Simplicial Opposite

/-- In the nerve of the category of elements of a functor from the opposite of `Δⁿ` to sets,
the algebras over a map `π` to the base are the maps compatible with `π`: every edge of this
nerve is coCartesian. -/
theorem isDeltaAlg_nerveMap_π_iff {n : ℕ} {O : SSet.{u}} (F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u)
    (π : O ⟶ NDelta.{u} n) (A : O ⟶ nerve F.Elements) :
    IsDeltaAlg π (nerveMap (CategoryOfElements.π F)) A ↔
      A ≫ nerveMap (CategoryOfElements.π F) = π :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => isCoCartesianEdge_nerveMap_π F _⟩⟩

section Sections

variable {B : Type u} [Category.{v} B] (F : B ⥤ Type u)

/-- A section of the map from the nerve of the category of elements to the nerve of the base
sends a chain of the base to its lift starting at some element over the first object. -/
theorem exists_section_eq_liftElements {A : nerve B ⟶ nerve F.Elements}
    (hA : A ≫ nerveMap (CategoryOfElements.π F) = 𝟙 _) {d : ℕ} (σ : ComposableArrows B d) :
    ∃ t : F.obj (σ.obj 0), A.app (op ⦋d⦌) σ = liftElements F σ t := by
  have h : A.app (op ⦋d⦌) σ ⋙ CategoryOfElements.π F = σ :=
    congrFun (congrArg (fun φ => φ.app (op ⦋d⦌)) hA) σ
  have key : ∀ (τ : ComposableArrows B d) (_ : τ = σ) (a : F.obj (τ.obj 0)),
      ∃ t : F.obj (σ.obj 0), liftElements F τ a = liftElements F σ t := by
    rintro τ rfl a
    exact ⟨a, rfl⟩
  obtain ⟨t, ht⟩ := key _ h ((A.app (op ⦋d⦌) σ).obj 0).2
  exact ⟨t, (eq_liftElements F _).trans ht⟩

/-- A section of the map from the nerve of the category of elements to the nerve of the base
is given on vertices by a family of elements, one in each value of the functor, that the maps
of the functor carry to one another. -/
theorem section_natural {A : nerve B ⟶ nerve F.Elements}
    (hA : A ≫ nerveMap (CategoryOfElements.π F) = 𝟙 _) :
    ∃ t : ∀ X : B, F.obj X,
      (∀ X : B, (A.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).obj 0 = ⟨X, t X⟩) ∧
        ∀ {X Y : B} (g : X ⟶ Y), F.map g (t X) = t Y := by
  have hv : ∀ X : B, ∃ t : F.obj X,
      (A.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).obj 0 = ⟨X, t⟩ := by
    intro X
    obtain ⟨t, ht⟩ := exists_section_eq_liftElements F hA (ComposableArrows.mk₀ X)
    refine ⟨t, (congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) ht).trans ?_⟩
    exact congrArg (Sigma.mk X) (F.map_id_apply X t)
  choose t ht using hv
  refine ⟨t, ht, fun {X Y} g => ?_⟩
  obtain ⟨s, hs⟩ := exists_section_eq_liftElements F hA (ComposableArrows.mk₁ g)
  have hface : ∀ i : Fin 2, A.app (op ⦋0⦌)
        ((nerve B).map (SimplexCategory.δ i).op (ComposableArrows.mk₁ g)) =
      (nerve F.Elements).map (SimplexCategory.δ i).op
        (liftElements F (ComposableArrows.mk₁ g) s) := fun i =>
    (NatTrans.naturality_apply A (SimplexCategory.δ i).op (ComposableArrows.mk₁ g)).trans
      (congrArg ((nerve F.Elements).map (SimplexCategory.δ i).op) hs)
  have h1 : (A.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).obj 0 = ⟨X, s⟩ := by
    have e1 : ComposableArrows.mk₀ X =
        (nerve B).map (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ g) :=
      ComposableArrows.ext₀ rfl
    refine (congrArg (fun σ => (A.app (op ⦋0⦌) σ).obj 0) e1).trans
      ((congrArg (fun τ : ComposableArrows F.Elements 0 => τ.obj 0) (hface 1)).trans ?_)
    exact congrArg (Sigma.mk X) (F.map_id_apply X s)
  have h0 : (A.app (op ⦋0⦌) (ComposableArrows.mk₀ Y)).obj 0 = ⟨Y, F.map g s⟩ := by
    have e0 : ComposableArrows.mk₀ Y =
        (nerve B).map (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ g) :=
      ComposableArrows.ext₀ rfl
    exact (congrArg (fun σ => (A.app (op ⦋0⦌) σ).obj 0) e0).trans
      (congrArg (fun τ : ComposableArrows F.Elements 0 => τ.obj 0) (hface 0))
  obtain rfl : t X = s := eq_of_heq (Sigma.mk.inj ((ht X).symm.trans h1)).2
  exact (eq_of_heq (Sigma.mk.inj ((ht Y).symm.trans h0)).2).symm

/-- Two sections of the map from the nerve of the category of elements to the nerve of the base
that agree on the vertices are equal. -/
theorem section_ext {A A' : nerve B ⟶ nerve F.Elements}
    (hA : A ≫ nerveMap (CategoryOfElements.π F) = 𝟙 _)
    (hA' : A' ≫ nerveMap (CategoryOfElements.π F) = 𝟙 _)
    (h : ∀ X : B, (A.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).obj 0 =
      (A'.app (op ⦋0⦌) (ComposableArrows.mk₀ X)).obj 0) : A = A' := by
  ext Δ σ
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ d => ?_
  have hπ : ∀ {A : nerve B ⟶ nerve F.Elements}
      (_ : A ≫ nerveMap (CategoryOfElements.π F) = 𝟙 _),
      A.app (op ⦋d⦌) σ ⋙ CategoryOfElements.π F = σ := fun hA =>
    congrFun (congrArg (fun φ => φ.app (op ⦋d⦌)) hA) σ
  have hv : ∀ (A : nerve B ⟶ nerve F.Elements),
      (A.app (op ⦋d⦌) σ).obj 0 =
        (A.app (op ⦋0⦌) (ComposableArrows.mk₀ (σ.obj 0))).obj 0 := by
    intro A
    have e : ComposableArrows.mk₀ (σ.obj 0) =
        (nerve B).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op σ := ComposableArrows.ext₀ rfl
    exact (congrArg (fun τ : ComposableArrows F.Elements 0 => τ.obj 0)
      ((congrArg (A.app (op ⦋0⦌)) e).trans
        (NatTrans.naturality_apply A (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op σ))).symm
  exact elements_simplex_ext F _ _ ((hπ hA).trans (hπ hA').symm)
    ((hv A).trans ((h _).trans (hv A').symm))

end Sections

namespace MonoidBar

variable (M : Type u) [Monoid M]

/-- The functor from the opposite of `Δ¹` to the category of elements of the bar construction
of `M` that sends `[k]` to the family of `k` units. -/
def unitFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ (barFunctor M).Elements where
  obj X := ⟨X, fun _ => 1⟩
  map f := ⟨f, barMap_one _⟩

/-- The section of the nerve of the category of elements of the bar construction of `M` that
sends `[k]` to the family of `k` units: the unit of `M` as an algebra. -/
def unitSection : NDelta.{u} 1 ⟶ nerve (barFunctor M).Elements :=
  nerveMap (unitFunctor M)

/-- The unit section is a section. -/
theorem unitSection_comp_π :
    unitSection M ≫ nerveMap (CategoryOfElements.π (barFunctor M)) = 𝟙 (NDelta.{u} 1) :=
  rfl

/-- The vertex of the unit section over `[1]` is the unit of `M`. -/
theorem unitSection_app_corolla :
    ((unitSection M).app (op ⦋0⦌) (NDelta.corolla.{u} 1)).obj 0 =
      ⟨op (DeltaN.corolla 1), fun _ => 1⟩ :=
  rfl

/-- The unit section is an algebra over the identity of the base in the bar construction of
`M`. -/
theorem isDeltaAlg_unitSection :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (nerveMap (CategoryOfElements.π (barFunctor M)))
      (unitSection M) :=
  (isDeltaAlg_nerveMap_π_iff _ _ _).2 (unitSection_comp_π M)

variable {M} in
/-- A family of elements of the powers of `M` that the maps of the bar construction carry to
one another consists of units: its member in `M^0` goes to the unit under the degeneracy of
`[1]`, and every entry of a member is the image of that member under the map of a cell. -/
theorem eq_one_of_natural (t : ∀ X : (DeltaN.{u} 1)ᵒᵖ, (barFunctor M).obj X)
    (ht : ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (g : X ⟶ Y), (barFunctor M).map g (t X) = t Y)
    (X : (DeltaN.{u} 1)ᵒᵖ) : t X = fun _ => 1 := by
  have h1 : t (op (DeltaN.corolla 1)) = fun _ => 1 := by
    have h := ht (X := op (DeltaN.of fun _ => ⦋0⦌)) (Y := op (DeltaN.corolla 1))
      (Quiver.Hom.op (show DeltaN.corolla.{u} 1 ⟶ DeltaN.of (fun _ => ⦋0⦌) from
        fun _ => SimplexCategory.σ (0 : Fin 1)))
    rw [← h]
    funext j
    have e : (SimplexCategory.σ (0 : Fin 1)).toOrderHom j.castSucc =
        (SimplexCategory.σ (0 : Fin 1)).toOrderHom j.succ := Subsingleton.elim (α := Fin 1) _ _
    change segProd _ ((SimplexCategory.σ (0 : Fin 1)).toOrderHom j.castSucc)
      ((SimplexCategory.σ (0 : Fin 1)).toOrderHom j.succ) = 1
    rw [e]
    exact segProd_self _ _
  funext i
  let c : DeltaN.Cell X.unop.shape := (Equiv.piUnique fun k => Fin (X.unop.shape k).len).symm i
  have hc : c 0 = i := uniqueElim_default (α := fun k => Fin (X.unop.shape k).len) i
  have h := congrFun (ht (X := X) (Y := op (DeltaN.corolla 1))
    (DeltaN.cellHom.{u} X.unop.shape c).op) (0 : Fin 1)
  rw [h1] at h
  exact (congrArg (t X) hc).symm.trans
    ((barFunctor_map_cellHom X.unop.shape c (t X) 0).symm.trans h)

variable {M} in
/-- The unit section is the only algebra over the identity of the base in the bar construction
of `M`: in the monoidal infinity-category of a monoid with only identity morphisms the unit is
the only algebra. -/
theorem eq_unitSection_of_isDeltaAlg {A : NDelta.{u} 1 ⟶ nerve (barFunctor M).Elements}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (nerveMap (CategoryOfElements.π (barFunctor M))) A) :
    A = unitSection M := by
  obtain ⟨t, ht, hnat⟩ := section_natural (barFunctor M) hA.1
  refine section_ext (barFunctor M) hA.1 (unitSection_comp_π M) fun X => (ht X).trans ?_
  rw [eq_one_of_natural t hnat X]
  rfl

end MonoidBar

end InfinityCat

import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.HigherCat.SpecialGamma.Witnesses.AddedBasePoint
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Kan complexes with contractible components

A Kan complex each of whose path components, in the form `Canon.componentsSubcomplex K {c}`, is
weakly contractible is homotopy equivalent to the discrete simplicial set on its path components.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_toComponents_of_components`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

variable {K : SSet.{u}}

/-- The path component of a simplex. -/
def simplexComponent {l : SimplexCategoryᵒᵖ} (x : K.obj l) : SSet.π₀ K :=
  SSet.π₀.mk (vertex (n := l.unop) x 0)

/-- A simplex lies in the subcomplex of its path component. -/
theorem mem_componentsSubcomplex_simplexComponent {l : SimplexCategoryᵒᵖ} (x : K.obj l) :
    x ∈ (Canon.componentsSubcomplex K {simplexComponent x}).obj l :=
  fun i => π₀_mk_vertex_eq (n := l.unop) x i 0

/-- The faces and degeneracies of a simplex have the same path component. -/
theorem simplexComponent_map {l m : SimplexCategoryᵒᵖ} (a : l ⟶ m) (x : K.obj l) :
    simplexComponent (K.map a x) = simplexComponent x :=
  (congrArg SSet.π₀.mk (vertex_map (n := l.unop) a.unop x 0)).trans
    (π₀_mk_vertex_eq (n := l.unop) x _ 0)

/-- Maps of the cylinders of the components glue to a map of the cylinder. -/
theorem exists_glue {W : SSet.{u}}
    (H : ∀ c : SSet.π₀ K, (Canon.componentsSubcomplex K {c} : SSet) ⊗ Δ[1] ⟶ W) :
    ∃ G : K ⊗ Δ[1] ⟶ W, ∀ (l : SimplexCategoryᵒᵖ) (x : K.obj l) (t : (Δ[1] : SSet.{u}).obj l),
      G.app l (x, t) = (H (simplexComponent x)).app l
        (⟨x, mem_componentsSubcomplex_simplexComponent x⟩, t) := by
  have key : ∀ (l : SimplexCategoryᵒᵖ) (c c' : SSet.π₀ K) (x : K.obj l)
      (h : x ∈ (Canon.componentsSubcomplex K {c}).obj l)
      (h' : x ∈ (Canon.componentsSubcomplex K {c'}).obj l) (t : (Δ[1] : SSet.{u}).obj l),
      c = c' → (H c).app l (⟨x, h⟩, t) = (H c').app l (⟨x, h'⟩, t) := by
    rintro l c _ x h h' t rfl
    rfl
  refine ⟨{
    app := fun l => ↾fun (p : K.obj l × (Δ[1] : SSet.{u}).obj l) =>
      (H (simplexComponent p.1)).app l
        ((⟨p.1, mem_componentsSubcomplex_simplexComponent p.1⟩, p.2) :
          ((Canon.componentsSubcomplex K {simplexComponent p.1} : SSet) ⊗ Δ[1]).obj l)
    naturality := fun l m a => ?_ }, fun _ _ _ => rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  refine (key m _ (simplexComponent p.1) _ _
    ((Canon.componentsSubcomplex K {simplexComponent p.1}).map a
      (mem_componentsSubcomplex_simplexComponent p.1)) _ (simplexComponent_map a p.1)).trans ?_
  exact NatTrans.naturality_apply (H (simplexComponent p.1)) a
    ((⟨p.1, mem_componentsSubcomplex_simplexComponent p.1⟩, p.2) :
      ((Canon.componentsSubcomplex K {simplexComponent p.1} : SSet) ⊗ Δ[1]).obj l)

/-- A Kan complex with weakly contractible path components maps to the discrete simplicial set
on its path components by a weak homotopy equivalence. -/
theorem isWeakEquivalence_toComponents_of_components [SSet.KanComplex K]
    (h : ∀ c : SSet.π₀ K, Canon.IsWeakEquivalence
      (terminal.from (Canon.componentsSubcomplex K {c} : SSet))) :
    IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)) := by
  have hg : ∀ c, ∃ g : (⊤_ SSet.{u}) ⟶ K, Nonempty (SSet.Homotopy
      (Canon.componentsSubcomplex K {c}).ι (terminal.from _ ≫ g)) := fun c => by
    obtain ⟨d, hd⟩ := (((isWeakEquivalence_iff _).1 (h c)) K).2
      (HomotopyClass.mk (Canon.componentsSubcomplex K {c}).ι)
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective d
    rw [HomotopyClass.precomp_mk] at hd
    exact ⟨g, SpecialGammaSanity.nonempty_homotopy_of_mk_eq hd.symm⟩
  choose g hH using hg
  let H := fun c => (hH c).some
  let p : Δ[0] ⟶ ⊤_ SSet.{u} := terminal.from _
  let r : discrete.obj (SSet.π₀ K) ⟶ K :=
    { app := fun l => ↾fun c => (p ≫ g c).app l
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0))
      naturality := fun l m a => by
        refine ConcreteCategory.hom_ext _ _ fun c => ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (p ≫ g c) a _)
        exact congrArg ((p ≫ g c).app m)
          (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) }
  obtain ⟨G, hG⟩ := exists_glue fun c => (H c).h
  have h₀ : SSet.ι₀ ≫ G = 𝟙 K := by
    apply SSet.hom_ext
    intro l
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (hG l x _).trans (congrArg (fun φ => φ.app l
      ⟨x, mem_componentsSubcomplex_simplexComponent x⟩) (H (simplexComponent x)).h₀)
  have h₁ : SSet.ι₁ ≫ G = discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫ r := by
    apply SSet.hom_ext
    intro l
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (hG l x _).trans ((congrArg (fun φ => φ.app l
      ⟨x, mem_componentsSubcomplex_simplexComponent x⟩) (H (simplexComponent x)).h₁).trans ?_)
    refine congrArg ((g (simplexComponent x)).app l) ?_
    have hsub : Subsingleton ((⊤_ SSet.{u}).obj l) := by
      refine ⟨fun a b => SSet.yonedaEquiv.symm.injective (Subsingleton.elim
        (α := SSet.stdSimplex.obj l.unop ⟶ ⊤_ SSet.{u}) _ _)⟩
    exact hsub.elim _ _
  let Hr : SSet.Homotopy (𝟙 K)
      (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫ r) :=
    { h := G, h₀ := h₀, h₁ := h₁
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  refine isWeakEquivalence_of_homotopyInverse _ r (HomotopyClass.mk_eq_of_homotopy Hr).symm
    (congrArg HomotopyClass.mk (discrete_hom_ext fun c => ?_))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have e := congrArg (fun φ => φ.app (op ⦋0⦌) x)
    (eq_of_homotopy_discrete (homotopyPostcomp Hr (discreteHomEquiv.symm id)))
  have hq : (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)).app (op ⦋0⦌) x =
      SSet.π₀.mk x := discreteHomEquiv_symm_app id x
  exact ((congrArg (fun y => (discreteHomEquiv.symm id).app (op ⦋0⦌) (r.app (op ⦋0⦌) y))
    hq).symm.trans e.symm).trans hq

end HigherCat.Bridge

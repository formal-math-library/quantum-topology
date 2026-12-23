/-
Weak homotopy equivalences onto unions of components.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.LiftLoops
import Canon.Lemmas.CobordismLow.ObjectPart
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Weak homotopy equivalences onto unions of components

A map which is a weak homotopy equivalence followed by the inclusion of a union of components is
a *component equivalence*. Component equivalences are invariant under homotopy and under weak
homotopy equivalences of the target and induce component equivalences of homotopy fibres.

## Main definitions

* `FusionFieldTheory.IsComponentEquivalence`

## Main results

* `FusionFieldTheory.IsComponentEquivalence.comp_isWeakEquivalence`, `of_isHomotopic`,
  `of_comp_right`, `hoFiberMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink

namespace FusionFieldTheory

variable {X Y Z : SSet.{u}}

/-- A weak homotopy equivalence onto a union of components. -/
def IsComponentEquivalence (f : X ⟶ Y) : Prop :=
  ∃ (K : SSet.{u}) (φ : X ⟶ K) (i : K ⟶ Y),
    IsWeakEquivalence φ ∧ IsComponentInclusion i ∧ φ ≫ i = f

/-- A component equivalence followed by a weak homotopy equivalence is one. -/
theorem IsComponentEquivalence.comp_isWeakEquivalence [SSet.KanComplex Y] [SSet.KanComplex Z]
    {f : X ⟶ Y} (hf : IsComponentEquivalence f) {g : Y ⟶ Z} (hg : IsWeakEquivalence g) :
    IsComponentEquivalence (f ≫ g) := by
  obtain ⟨K, φ, i, hφ, hi, rfl⟩ := hf
  let P : Set (Z _⦋0⦌) :=
    {z | ∃ k : K _⦋0⦌, SSet.π₀.mk z = SSet.π₀.mk ((i ≫ g).app (op ⦋0⦌) k)}
  have hP := isComponentInclusion_fullSubcomplex P
    fun _ _ h ⟨k, hk⟩ => ⟨k, h.symm.trans hk⟩
  obtain ⟨g', hg'⟩ := hP.exists_lift (i ≫ g) fun k =>
    ⟨⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ⟨k, rfl⟩⟩, rfl⟩
  refine ⟨_, φ ≫ g', _, hφ.comp (hi.isWeakEquivalence hP hg' ?_ hg), hP, ?_⟩
  · rintro y ⟨⟨z, hz⟩, rfl : z = _⟩
    obtain ⟨k, hk⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hz
    refine (hi.mem_range_of_π₀_eq (hg.bijective_mapπ₀.1 ?_)).2 ⟨k, rfl⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact hk
  · rw [Category.assoc, hg', Category.assoc]

/-- Component equivalences are invariant under homotopy. -/
theorem IsComponentEquivalence.of_isHomotopic [SSet.KanComplex Y] {f g : X ⟶ Y}
    (hf : IsComponentEquivalence f) (h : Canon.IsHomotopic f g) : IsComponentEquivalence g := by
  obtain ⟨K, φ, i, hφ, hi, rfl⟩ := hf
  obtain ⟨g', rfl⟩ := hi.exists_lift g fun x =>
    (hi.mem_range_of_π₀_eq (h.π₀_mk_eq x)).1 ⟨φ.app (op ⦋0⦌) x, rfl⟩
  obtain ⟨H, h₀, h₁⟩ := h.exists_homotopy
  have e : HomotopyClass.mk (φ ≫ i) = HomotopyClass.mk (g' ≫ i) :=
    HomotopyClass.mk_eq_of_homotopy
      { h := H
        h₀ := h₀
        h₁ := h₁
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  exact ⟨K, g', i, hφ.of_homotopyClass_eq (hi.homotopyClass_eq e), hi, rfl⟩

/-- A map which a weak homotopy equivalence carries to a component equivalence is one. -/
theorem IsComponentEquivalence.of_comp_right [SSet.KanComplex Y] [SSet.KanComplex Z] {f : X ⟶ Y}
    {g : Y ⟶ Z} (hg : IsWeakEquivalence g) (h : IsComponentEquivalence (f ≫ g)) :
    IsComponentEquivalence f := by
  obtain ⟨g', h₁, h₂⟩ := hg.exists_homotopyInverse
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h₁
  have hg' : IsWeakEquivalence g' := isWeakEquivalence_of_homotopyInverse g' g h₂ h₁
  refine (h.comp_isWeakEquivalence hg').of_isHomotopic ?_
  rw [Category.assoc]
  exact ((Canon.IsHomotopic.of_homotopy H.h H.h₀ H.h₁).precomp f).trans
    (Canon.IsHomotopic.of_eq (Category.comp_id f))

/-- **Maps of homotopy fibres.** Component equivalences of a source and of a target induce one
of homotopy fibres. -/
theorem IsComponentEquivalence.hoFiberMap {X Y X' Y' : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex X'] [SSet.KanComplex Y'] {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {α : X ⟶ X'} {γ : Y ⟶ Y'} (hα : IsComponentEquivalence α) (hγ : IsComponentEquivalence γ)
    (e : f ≫ γ = α ≫ f') (y : Y _⦋0⦌) : IsComponentEquivalence (hoFiber.map α γ e y) := by
  obtain ⟨A, φ, i, hφ, hi, h₁⟩ := hα
  obtain ⟨B, ψ, j, hψ, hj, h₂⟩ := hγ
  exact exists_hoFiber_componentInclusion hφ hi hψ hj h₁ h₂ e y

end FusionFieldTheory

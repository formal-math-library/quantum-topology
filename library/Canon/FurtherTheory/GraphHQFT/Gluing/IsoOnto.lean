/-
Identities and composites of isomorphisms of coloured surfaces onto unions of components.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Surface
import Canon.Lemmas.HQFT.OrientationPreserving

/-!
# Identities and composites of isomorphisms of coloured `G`-surfaces

The inclusions of a disjoint union can be composed, so that disjoint unions of three coloured
surfaces can be compared.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.IsoOnto.refl`: the identity.
* `FurtherTheory.GraphHQFT.ColouredSurface.IsoOnto.trans`: the composite of two isomorphisms.
* `FurtherTheory.GraphHQFT.ColouredSurface.DisjointUnion.symm`: the union in the other order.
-/

open Set CategoryTheory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface.IsoOnto

variable {L M N : MarkedSurface X x} {U : Set M.M} {V W : Set N.M}

/-- The identity of a marked surface. -/
def refl (M : MarkedSurface X x) {U : Set M.M} (h : U = univ) : M.IsoOnto M U where
  toFun := id
  isLocalDiffeomorph := (Diffeomorph.refl (𝓡 2) M.M ∞).isLocalDiffeomorph
  injective := Function.injective_id
  range_eq := range_id.trans h.symm
  isPreserving := M.orientation.isPreserving_id
  mem_basepoints _ := .rfl
  mem_marks _ := .rfl
  direction_eq a := by
    rw [mfderiv_id]
    exact .refl _
  sign_eq _ := rfl
  mapClass_comp := Quotient.inductionOn M.mapClass fun _ => rfl

theorem mfderiv_ne_zero (f : M.IsoOnto N V) (a : M.marks) :
    mfderiv (𝓡 2) (𝓡 2) f.toFun (a : M.M) (M.direction a).someVector ≠ 0 := by
  rw [← f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (a : M.M)]
  exact (map_ne_zero_iff _ (f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv
    (by simp) (a : M.M)).injective).2 (M.direction a).someVector_ne_zero

/-- The image of a class of loops has the same element of `G`. -/
theorem elem_loop {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    (f : M.IsoOnto N V) {p : M.Point} (β : M.Loop p) : elem φ (f.loop β) = elem φ β := by
  obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = N.mapClass := Quotient.exists_rep _
  have h := f.mapClass_comp
  rw [← hg] at h
  unfold elem
  rw [← hg, ← h]
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  rfl

/-- The composite of two isomorphisms of marked surfaces onto unions of components. -/
def trans (f : L.IsoOnto M U) (g : M.IsoOnto N V) (h : g.toFun '' U = W) : L.IsoOnto N W where
  toFun := g.toFun ∘ f.toFun
  isLocalDiffeomorph m := (f.isLocalDiffeomorph m).comp _ _ (g.isLocalDiffeomorph _)
  injective := g.injective.comp f.injective
  range_eq := by rw [range_comp, f.range_eq, h]
  isPreserving := g.isPreserving.comp f.isPreserving
    (g.isLocalDiffeomorph.mdifferentiable (by simp))
    (f.isLocalDiffeomorph.mdifferentiable (by simp))
  mem_basepoints m := (g.mem_basepoints _).trans (f.mem_basepoints m)
  mem_marks m := (g.mem_marks _).trans (f.mem_marks m)
  direction_eq a := by
    rw [mfderiv_comp (a : L.M) (g.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (f.isLocalDiffeomorph.mdifferentiable (by simp) _)]
    have h := (f.direction_eq a).map
      (g.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (f.toFun a)).toLinearMap
    refine SameRay.trans (y := mfderiv (𝓡 2) (𝓡 2) g.toFun (f.toFun a)
      (M.direction (f.mark a)).someVector) ?_ (g.direction_eq (f.mark a)) fun h₀ => ?_
    · exact h
    · exact absurd h₀ (g.mfderiv_ne_zero (f.mark a))
  sign_eq a := (g.sign_eq (f.mark a)).trans (f.sign_eq a)
  mapClass_comp := by
    rw [← f.mapClass_comp, ← g.mapClass_comp]
    exact Quotient.inductionOn N.mapClass fun _ => rfl

theorem track_refl (h : U = univ) {p : M.Point} {a : M.marks} (γ : M.Track p a) :
    (refl M h).track γ = γ := by
  induction γ using Quot.ind
  rfl

theorem loop_refl (h : U = univ) {p : M.Point} (β : M.Loop p) : (refl M h).loop β = β := by
  induction β using Path.Homotopic.Quotient.ind
  rfl

theorem loop_trans (f : L.IsoOnto M U) (g : M.IsoOnto N V) (h : g.toFun '' U = W) {p : L.Point}
    (β : L.Loop p) : (f.trans g h).loop β = (g.loop (f.loop β) :) := by
  induction β using Path.Homotopic.Quotient.ind
  rfl

theorem track_trans (f : L.IsoOnto M U) (g : M.IsoOnto N V) (h : g.toFun '' U = W) {p : L.Point}
    {a : L.marks} (γ : L.Track p a) : (f.trans g h).track γ = (g.track (f.track γ) :) := by
  induction γ using Quot.ind
  rfl

end MarkedSurface.IsoOnto

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface

variable {L M N : ColouredSurface S φ} {U : Set M.M} {V W : Set N.M}

namespace IsoOnto

/-- The identity of a coloured surface. -/
def refl (M : ColouredSurface S φ) {U : Set M.M} (hU : U = univ) : M.IsoOnto M U where
  toMarkedIso := .refl _ hU
  colourIso γ γ' h :=
    eqToIso (congrArg M.colour ((MarkedSurface.IsoOnto.track_refl hU γ).symm.trans h))
  colourIso_comp β β' hβ γ ρ γ' ρ' h h' hρ hρ' b hb hb' := by
    obtain rfl := (MarkedSurface.IsoOnto.track_refl hU γ).symm.trans h
    obtain rfl := (MarkedSurface.IsoOnto.track_refl hU ρ).symm.trans h'
    obtain rfl := (MarkedSurface.IsoOnto.loop_refl hU β).symm.trans hβ
    exact Iso.ext ((Category.id_comp (M.iso β γ ρ hρ b hb).hom).trans
      ((Category.comp_id _).symm.trans
        (congrArg ((M.iso β γ ρ hρ b hb).hom ≫ ·) ((S.action.F b).map_id _).symm)))

/-- The composite `(g f, G F)` of the isomorphisms `(f, F)` and `(g, G)`. -/
def trans (f : L.IsoOnto M U) (g : M.IsoOnto N V) (hW : g.toFun '' U = W) : L.IsoOnto N W where
  toMarkedIso := f.toMarkedIso.trans g.toMarkedIso hW
  colourIso {p a} γ γ' h := f.colourIso γ _ rfl ≪≫ g.colourIso (p := f.point p) (a := f.mark a) _ γ'
    ((MarkedSurface.IsoOnto.track_trans _ _ hW _).symm.trans h)
  colourIso_comp {p a} β β' hβ γ ρ γ' ρ' h h' hρ hρ' b hb hb' := by
    have hb₁ : MarkedSurface.elem φ (f.loop β) = b := (f.elem_loop φ β).trans hb
    have hρ₁ : (f.track γ).comp (f.loop β) = f.track ρ := by rw [← hρ, f.track_comp]
    have h₁ := f.colourIso_comp β _ rfl γ ρ _ _ rfl rfl hρ hρ₁ b hb hb₁
    have h₂ := g.colourIso_comp (p := f.point p) (a := f.mark a) (f.loop β) β'
      ((MarkedSurface.IsoOnto.loop_trans _ _ hW _).symm.trans hβ) (f.track γ) (f.track ρ) γ' ρ'
      ((MarkedSurface.IsoOnto.track_trans _ _ hW _).symm.trans h)
      ((MarkedSurface.IsoOnto.track_trans _ _ hW _).symm.trans h') hρ₁ hρ' b hb₁ hb'
    calc _ = f.colourIso ρ _ rfl ≪≫ _ := Iso.trans_assoc _ _ _
      _ = _ := congrArg (f.colourIso ρ _ rfl ≪≫ ·) h₂
      _ = _ := (Iso.trans_assoc _ _ _).symm
      _ = _ := congrArg (· ≪≫ (S.action.F b).mapIso _) h₁
      _ = _ := Iso.trans_assoc _ _ _
      _ = _ := congrArg (L.iso β γ ρ hρ b hb ≪≫ ·) (Functor.mapIso_trans _ _ _).symm

end IsoOnto

/-- The disjoint union in the other order. -/
def DisjointUnion.symm (D : M.DisjointUnion N L) : N.DisjointUnion M L :=
  ⟨D.isCompl.symm, D.j, D.i⟩

end ColouredSurface

end FurtherTheory.GraphHQFT

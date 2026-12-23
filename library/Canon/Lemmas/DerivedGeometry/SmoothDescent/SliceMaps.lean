import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.InfinityCat.CoCartesianSlice

/-!
# Maps of slices

A map of simplicial sets acts on the slices under a vertex and its image, and on the arrows of their
objects.  In a quasicategory the identity is initial in the slice.

## Main results

* `InfinityCat.altSlice.exists_map_slice`: maps act on slices;
* `InfinityCat.altSlice.isStronglyInitial_edgeVertex_id`: the identity.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.altSlice

open DerivedGeometry

variable {C D : SSet.{u}} (T : C ⟶ D) (c : C _⦋0⦌)

/-- The arrow of an object of the slice is that of the cylinder. -/
theorem slicePointEdge_eq_pointCylinder (x : (altSlice (SSet.const c : Δ[0] ⟶ C)) _⦋0⦌) :
    (slicePointEdge x).edge = (pointCylinder c).app _
      ((altSlice (SSet.const c : Δ[0] ⟶ C)).σ 0 x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  refine congrArg (x.1.1.app (op ⦋1⦌)) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **Maps act on slices.** -/
theorem exists_map_slice : ∃ F : altSlice (SSet.const c : Δ[0] ⟶ C) ⟶
      altSlice (SSet.const (T.app _ c) : Δ[0] ⟶ D),
    (F ▷ Δ[1]) ≫ pointCylinder (T.app _ c) = pointCylinder c ≫ T ∧
      F ≫ forget _ = forget _ ≫ T ∧
      ∀ {y : C _⦋0⦌} (e : SSet.Edge c y), F.app _ (edgeVertex c e) = edgeVertex _ (e.map T) := by
  have hf : ∀ {C : SSet.{u}} (c : C _⦋0⦌), ι₁ ≫ pointCylinder c =
      forget (SSet.const c : Δ[0] ⟶ C) := fun {C} c => by
    ext n s
    exact congrArg (fun f : _ ⟶ C => f.app n
      (stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop))) s.2.2
  obtain ⟨F, hF⟩ := exists_map_of_cylinder (T.app _ c) (pointCylinder c ≫ T)
    (by rw [← Category.assoc, ι₀_pointCylinder, const_comp])
  refine ⟨F, hF, ?_, fun {y} e => eq_of_slicePointEdge_eq ?_⟩
  · rw [← hf, ← hf, ← ι₁_comp_assoc, hF, Category.assoc]
  · rw [slicePointEdge_edgeVertex, slicePointEdge_eq_pointCylinder, ← σ_naturality_apply]
    let z : (altSlice (SSet.const c : Δ[0] ⟶ C) ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
      ((altSlice (SSet.const c : Δ[0] ⟶ C)).σ 0 (edgeVertex c e), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋1⦌)) z).trans ?_
    exact congrArg (T.app _) ((slicePointEdge_eq_pointCylinder c (edgeVertex c e)).symm.trans
      (slicePointEdge_edgeVertex e))

/-- **The identity is initial in the slice** of a quasicategory. -/
theorem isStronglyInitial_edgeVertex_id [Quasicategory C] :
    IsStronglyInitial (edgeVertex c (SSet.Edge.id c)) := by
  have key {K X : SSet.{u}} {p : K ⟶ X} {h h' : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (e : h = h')
      (hp hx hp' hx') :
      coconeVertexOf (p := p) h x hp hx = coconeVertexOf (p := p) h' x hp' hx' := by
    subst e
    rfl
  have h : snd (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm (SSet.Edge.id c).edge =
      SSet.const c := by
    rw [(SSet.yonedaEquiv.symm_apply_eq.2 (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
      C.map θ.op c) (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1))
        ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0))) :
      SSet.yonedaEquiv.symm (SSet.Edge.id c).edge = SSet.const c), SSet.comp_const]
  exact (congrArg IsStronglyInitial (key h _ _ _ _)).mpr (HomInitial.isStronglyInitial_identity c)

end InfinityCat.altSlice

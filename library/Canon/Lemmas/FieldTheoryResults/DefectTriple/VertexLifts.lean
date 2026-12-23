/-
Maps with unique lifts of simplices with given vertices.
-/
import Canon.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Maps with unique lifts of simplices with given vertices

A map of simplicial sets that is surjective on vertices and along which every simplex has exactly
one lift with given lifts of its vertices is a trivial fibration: the boundary of a simplex of
positive dimension contains the vertices, so it determines the lift.

## Main result

* `FieldTheoryResults.DefectTriple.trivialFibrations_of_vertices`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace FieldTheoryResults.DefectTriple

variable {K L : SSet.{u}} (F : K ⟶ L)

/-- A map that is surjective on vertices and along which simplices have unique lifts with given
vertices is a trivial fibration. -/
theorem trivialFibrations_of_vertices (h₀ : Function.Surjective (F.app (op ⦋0⦌)))
    (h : ∀ (m : ℕ) (y : L.obj (op ⦋m⦌)) (v : Fin (m + 1) → K _⦋0⦌),
      (∀ k, F.app _ (v k) = L.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op y) →
      ∃! x, F.app _ x = y ∧ ∀ k, K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op x = v k) :
    trivialFibrations F := by
  unfold SSet.trivialFibrations
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {f g} sq => ?_⟩
  suffices ∃ x, F.app _ x = yonedaEquiv g ∧ ∂Δ[m].ι ≫ yonedaEquiv.symm x = f by
    obtain ⟨x, hx, hf⟩ := this
    exact ⟨⟨⟨yonedaEquiv.symm x, hf, yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx])⟩⟩⟩
  obtain _ | m := m
  · obtain ⟨x, hx⟩ := h₀ (yonedaEquiv g)
    exact ⟨x, hx, boundary.hom_ext₀⟩
  have mem : ∀ k : Fin (m + 2), stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k) ∈
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun k hk => by
    obtain ⟨i, hi⟩ := hk 0
    obtain ⟨j, hj⟩ := hk 1
    exact absurd (hi.symm.trans hj) Fin.zero_ne_one
  let v : Fin (m + 2) → K _⦋0⦌ := fun k => f.app _ ⟨_, mem k⟩
  have hfg : ∀ {d} (z : (∂Δ[m + 1] : SSet.{u}).obj d),
      F.app d (f.app d z) = L.map (stdSimplex.objEquiv z.1).op (yonedaEquiv g) := fun {d} z => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) z).trans ?_
    show g.app d z.1 = _
    rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hv : ∀ k, F.app _ (v k) =
      L.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k).op (yonedaEquiv g) := fun k =>
    (hfg ⟨_, mem k⟩).trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋m + 1⦌ => L.map θ.op (yonedaEquiv g))
      (Equiv.apply_symm_apply _ _))
  obtain ⟨x, ⟨hx, hxv⟩, -⟩ := h _ _ v hv
  refine ⟨x, hx, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  let θ := stdSimplex.objEquiv z.1
  show (yonedaEquiv.symm x).app d z.1 = f.app d z
  rw [← stdSimplex.objEquiv.symm_apply_apply z.1, yonedaEquiv_symm_app_objEquiv_symm]
  obtain ⟨d⟩ := d
  obtain ⟨r⟩ := d
  refine (h r (L.map θ.op (yonedaEquiv g)) (fun k => v (θ.toOrderHom k)) fun k => ?_).unique
    ⟨?_, fun k => ?_⟩ ⟨hfg z, fun k => ?_⟩
  · rw [hv, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  · rw [NatTrans.naturality_apply, hx]
  · rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp, hxv]
  · rw [← NatTrans.naturality_apply f]
    exact congrArg (f.app _) (Subtype.ext (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))

end FieldTheoryResults.DefectTriple

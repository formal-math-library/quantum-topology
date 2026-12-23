/-
Maps into nerves are determined on edges and cylinders into nerves on their ends and components.
-/
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.NervePrism
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Maps into nerves

A simplex of the nerve of a category is its spine, so a map into a nerve is determined by its
values on edges, and a homotopy into a nerve by its two ends and its components.

See more: Lurie, *Higher topos theory*, Proposition 1.1.2.2.

## Main results

* `FieldTheoryResults.DefectTriple.nerve_hom_ext_of_edges`
* `FieldTheoryResults.DefectTriple.nerve_cylinder_hom_ext`
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A map into a nerve is determined by its values on edges. -/
theorem nerve_hom_ext_of_edges {D : Type v} [Category.{w} D] {K : SSet.{max v w}}
    {f g : K ⟶ nerve D} (h : ∀ e : K _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  have h₀ : ∀ x : K _⦋0⦌, f.app _ x = g.app _ x := fun x => by
    have hx : K.δ 1 (K.σ 0 x) = x := SSet.δ_comp_σ_succ_apply (i := 0) x
    rw [← hx, SSet.δ_naturality_apply, SSet.δ_naturality_apply, h]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  induction d using Opposite.rec with
  | op d =>
    induction d using SimplexCategory.rec with
    | _ n =>
      refine (Nerve.strictSegal D).spineInjective ?_
      change (nerve D).spine n _ = (nerve D).spine n _
      ext i
      · rw [SSet.spine_vertex, SSet.spine_vertex, ← NatTrans.naturality_apply,
          ← NatTrans.naturality_apply, h₀]
      · rw [SSet.spine_arrow, SSet.spine_arrow, ← NatTrans.naturality_apply,
          ← NatTrans.naturality_apply, h]

/-- A homotopy into a nerve is determined by its ends and its components. -/
theorem nerve_cylinder_hom_ext {D : Type v} [Category.{w} D] {K : SSet.{max v w}}
    {f g : K ⊗ Δ[1] ⟶ nerve D} (h₀ : ι₀ ≫ f = ι₀ ≫ g) (h₁ : ι₁ ≫ f = ι₁ ≫ g)
    (hc : ∀ k : K _⦋0⦌, f.app _ (K.σ 0 k, stdSimplex.objMk₁ 1) =
      g.app _ (K.σ 0 k, stdSimplex.objMk₁ 1)) : f = g := by
  refine nerve_hom_ext_of_edges fun e => ?_
  obtain ⟨x, t⟩ := e
  obtain ⟨i, rfl⟩ := (stdSimplex.objMk₁_bijective (n := 1)).2 t
  fin_cases i
  · have e₁ : ∀ φ : K ⊗ Δ[1] ⟶ nerve D, φ.app _ (x, stdSimplex.objMk₁ 0) =
        (ι₁ ≫ φ).app _ x := fun φ => by
      rw [NatTrans.comp_app_apply]
      refine congrArg (φ.app _) (Prod.ext rfl ?_)
      exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))
    exact (e₁ f).trans ((congrArg (fun φ : K ⟶ nerve D => φ.app _ x) h₁).trans (e₁ g).symm)
  · let T : (K ⊗ Δ[1] : SSet) _⦋2⦌ := (K.σ 1 x, stdSimplex.objMk₁ 2)
    have d₂ : (K ⊗ Δ[1]).δ 2 T = (ι₀ : K ⟶ K ⊗ Δ[1]).app _ x := by
      refine Prod.ext (SSet.δ_comp_σ_succ_apply (i := 1) x) ?_
      exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))
    have d₀ : (K ⊗ Δ[1]).δ 0 T = (K.σ 0 (K.δ 0 x), stdSimplex.objMk₁ 1) := by
      refine Prod.ext (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl x) ?_
      exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))
    have d₁ : (K ⊗ Δ[1]).δ 1 T = (x, stdSimplex.objMk₁ 1) := by
      refine Prod.ext (SSet.δ_comp_σ_self_apply (i := 1) x) ?_
      exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))
    have hT : f.app _ T = g.app _ T := by
      refine (Nerve.strictSegal D).spineInjective ?_
      change (nerve D).spine 2 _ = (nerve D).spine 2 _
      refine SSet.Path.ext' fun i => ?_
      rw [SSet.spine_arrow, SSet.spine_arrow]
      fin_cases i
      · have e : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 := by decide
        change (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op _ =
          (nerve D).map (SimplexCategory.mkOfSucc (0 : Fin 2)).op _
        rw [e]
        change (nerve D).δ 2 _ = (nerve D).δ 2 _
        rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, d₂,
          ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, h₀]
      · have e : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by decide
        change (nerve D).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op _ =
          (nerve D).map (SimplexCategory.mkOfSucc (1 : Fin 2)).op _
        rw [e]
        change (nerve D).δ 0 _ = (nerve D).δ 0 _
        rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, d₀]
        exact hc _
    exact ((congrArg (f.app _) d₁.symm).trans ((SSet.δ_naturality_apply f 1 T).trans
      ((congrArg ((nerve D).δ 1) hT).trans ((SSet.δ_naturality_apply g 1 T).symm.trans
        (congrArg (g.app _) d₁)))))
  · have e₀ : ∀ φ : K ⊗ Δ[1] ⟶ nerve D, φ.app _ (x, stdSimplex.objMk₁ 2) =
        (ι₀ ≫ φ).app _ x := fun φ => by
      rw [NatTrans.comp_app_apply]
      refine congrArg (φ.app _) (Prod.ext rfl ?_)
      exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl))
    exact (e₀ f).trans ((congrArg (fun φ : K ⟶ nerve D => φ.app _ x) h₀).trans (e₀ g).symm)

end FieldTheoryResults.DefectTriple

/-
The class in first cohomology of a map to the circle.
-/
import Canon.Lemmas.Checks.DualSurface.Crossings
import Canon.Lemmas.Checks.Manifold3.TurnCocycle
import Canon.Lemmas.SingularCohomology.One

/-!
# The class of a map to the circle

The cocycle of turns of a map to the circle has a class in first cohomology.  On a loop it is the
winding number of the image, and a product of maps has the sum of the classes.

## Main results

* `Checks.SurfaceDuality.singularCohomologyOneEquivHom_turnClass`: the value on a loop.
* `Checks.SurfaceDuality.turnClass_prod`: the class of a product of maps.
-/

open AlgebraicTopology SingularSimplex SpinorCocycle Checks.DualSurface
open scoped Real

noncomputable section

namespace Checks.SurfaceDuality

variable {X : Type} [TopologicalSpace X]

/-- The class in first cohomology of a map to the circle. -/
def turnClass (f : C(X, Circle)) : singularCohomologyB ℤ X ℤ 1 :=
  Submodule.Quotient.mk ⟨factorCochain fun y => (f y : ℂ),
    mem_singularCocycles.2 (singularCoboundary_factorCochain f)⟩

/-- On a loop along which the angle grows by `n` full turns there are `n` turns. -/
theorem factorCochain_ofPath {f : C(X, Circle)} {x : X} {p : Path x x} {n : ℤ}
    (h : IsTurn f p (n * (2 * π))) : factorCochain (fun y => (f y : ℂ)) (ofPath p) = n := by
  obtain ⟨Γ, hΓ, hn⟩ := h
  have h0 : (⟨(stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) 1, coord_one_mem _⟩ : unitInterval) =
      0 := Subtype.ext (by simp [stdSimplex.vertex])
  have h1 : (⟨(stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2)) 1, coord_one_mem _⟩ : unitInterval) =
      1 := Subtype.ext (by simp [stdSimplex.vertex])
  refine factorCochain_eq f (F := fun s => Γ ⟨s 1, coord_one_mem s⟩) (Γ.continuous.comp
    (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)) (fun s => ?_) ?_
  · rw [toMap_ofPath, hΓ]
  · rw [toMap_ofPath, toMap_ofPath, h0, h1, p.source, p.target, hn]
    ring

/-- Along a loop the angle of a map to the circle grows by a number of full turns. -/
theorem exists_isTurn_loop (f : C(X, Circle)) {x : X} (p : Path x x) :
    ∃ n : ℤ, IsTurn f p (n * (2 * π)) := by
  obtain ⟨d, Γ, hΓ, hd⟩ := exists_isTurn f p
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (Γ 1) = Circle.exp (Γ 0) by
    rw [hΓ, hΓ, p.source, p.target])
  exact ⟨n, Γ, hΓ, by linarith⟩

/-- The class of a map to the circle takes on a loop the winding number of the image. -/
theorem singularCohomologyOneEquivHom_turnClass [PathConnectedSpace X] (f : C(X, Circle)) (x : X)
    (γ : FundamentalGroup X x) :
    singularCohomologyOneEquivHom ℤ X ℤ x (turnClass f) (Additive.ofMul γ) =
      (Circle.windingNumber (f x) (FundamentalGroup.map f x γ)).toAdd := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ :=
    Quotient.exists_rep (FundamentalGroup.toPath γ)
  obtain ⟨n, hn⟩ := exists_isTurn_loop f p
  rw [turnClass, singularCohomologyOneEquivHom_mk, hn.windingNumber_eq, toAdd_ofAdd]
  exact factorCochain_ofPath hn

/-- The class of a product of two maps to the circle is the sum of their classes. -/
theorem turnClass_mul [PathConnectedSpace X] (f g : C(X, Circle)) :
    turnClass (f * g) = turnClass f + turnClass g := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine (singularCohomologyOneEquivHom ℤ X ℤ x).injective (AddMonoidHom.ext fun γ => ?_)
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, Additive.ofMul (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk p)) = γ := Quotient.exists_rep (FundamentalGroup.toPath γ.toMul)
  obtain ⟨m, hm⟩ := exists_isTurn_loop f p
  obtain ⟨n, hn⟩ := exists_isTurn_loop g p
  have hmn : IsTurn (f * g) p ((m + n : ℤ) * (2 * π)) := by
    obtain ⟨Γ, hΓ, hm⟩ := hm
    obtain ⟨Δ, hΔ, hn⟩ := hn
    refine ⟨Γ + Δ, fun t => ?_, ?_⟩
    · rw [ContinuousMap.add_apply, Circle.exp_add, hΓ, hΔ, ContinuousMap.mul_apply]
    · show Γ 1 + Δ 1 - (Γ 0 + Δ 0) = _
      push_cast
      linarith
  rw [map_add, AddMonoidHom.add_apply, turnClass, turnClass, turnClass,
    singularCohomologyOneEquivHom_mk, singularCohomologyOneEquivHom_mk,
    singularCohomologyOneEquivHom_mk]
  exact (factorCochain_ofPath hmn).trans
    (congrArg₂ (· + ·) (factorCochain_ofPath hm) (factorCochain_ofPath hn)).symm

/-- The classes of the maps to the circle, as a homomorphism. -/
def turnHom (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Additive C(X, Circle) →+ singularCohomologyB ℤ X ℤ 1 :=
  AddMonoidHom.mk' (fun f => turnClass f.toMul) fun _ _ => turnClass_mul _ _

/-- The class of a product of maps to the circle is the sum of their classes. -/
theorem turnClass_prod [PathConnectedSpace X] {ι : Type*} (s : Finset ι) (f : ι → C(X, Circle)) :
    turnClass (∏ i ∈ s, f i) = ∑ i ∈ s, turnClass (f i) :=
  map_sum (turnHom X) (fun i => Additive.ofMul (f i)) s

/-- The class of a power of a map to the circle is the multiple of its class. -/
theorem turnClass_zpow [PathConnectedSpace X] (f : C(X, Circle)) (n : ℤ) :
    turnClass (f ^ n) = n • turnClass f :=
  map_zsmul (turnHom X) n (Additive.ofMul f)

end Checks.SurfaceDuality

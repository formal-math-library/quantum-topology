import Canon.AlgebraicGeometry.HodgeStructure.DeligneTorus
import Mathlib.RingTheory.Grassmannian
import Mathlib.Topology.Algebra.Module.ModuleTopology

noncomputable section

universe u v w

open CategoryTheory TensorProduct Topology

attribute [local ext high] ConcreteCategory.hom_ext

namespace Module

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]

open Grassmannian

/-- The Grassmann variety `G_d(V)` of `d`-dimensional subspaces of `V`, as its functor of points:
an `A`-point is a submodule `N ⊆ A ⊗ V^∨` with `A ⊗ V^∨ / N` locally free of rank `d`. For
finite-dimensional `V`, `N = W^⊥` for the rank-`d` summand `W ⊆ A ⊗ V`, and over `k` the points
are the `d`-dimensional `W ⊆ V`; for infinite-dimensional `V` this is the functor of rank-`d`
quotients of `V^∨`, not of subspaces of `V`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Flag varieties), eq. (14)–(16), p. 23.
Original citation: Poonen, Rational Points on Varieties, Example 9.2.3.
See more: Stacks Project, Tag 089R.
See more: Clay Math. Proc. 4 (Milne), §2 (Flag varieties), unnumbered, eq. (13), p. 280.
Catalogue: nt-con-grassmannian. -/
def grassmannVariety (d : ℕ) : CommAlgCat.{w} k ⥤ Type (max u v w) :=
  Grassmannian.functor (R := k) (M := Dual k V) d

/-- The flag variety `G_d(V)`, `d = (d_1, …, d_r)`, as the closed subfunctor of `∏ᵢ G_{d_i}(V)` of
points `(N_i)` with `N_i ⊆ N_j` for `i ≤ j`. For finite-dimensional `V` these are the flags
`V ⊇ V^1 ⊇ ⋯ ⊇ V^r ⊇ 0` with `dim V^i = d_i` (`N_i = (V^i)^⊥`, so the inclusions reverse); for
infinite-dimensional `V` they are chains of rank-`d_i` quotients of `V^∨`, not flags in `V`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Flag varieties), eq. (17)–(18), p. 23.
See more: Clay Math. Proc. 4 (Milne), §2 (Flag varieties), eq. (16), p. 281.
Catalogue: nt-con-flag-variety. -/
def flagVariety {r : ℕ} (d : Fin r → ℕ) : CommAlgCat.{w} k ⥤ Type (max u v w) where
  obj A := {N : ∀ i, G(d i, A ⊗[k] Dual k V; A) // Monotone fun i => (N i).toSubmodule}
  map {A B} f := ↾fun (N : {N : ∀ i, G(d i, A ⊗[k] Dual k V; A) //
      Monotone fun i => (N i).toSubmodule}) =>
    (⟨fun i => Grassmannian.map f.hom (N.1 i), fun i j hij x hx => by
      let _ : Algebra A B := f.hom.toAlgebra
      simp only [Grassmannian.map, Grassmannian.baseChangeMkQ, LinearMap.mem_ker,
        LinearMap.comp_apply] at hx ⊢
      rw [← Submodule.factor_comp_mk (N.2 hij), LinearMap.baseChange_comp, LinearMap.comp_apply,
        hx, map_zero]⟩ :
      {N : ∀ i, G(d i, B ⊗[k] Dual k V; B) // Monotone fun i => (N i).toSubmodule})
  map_id A := by
    ext N : 1
    exact Subtype.ext (funext fun i => Grassmannian.map_id _ A (N.1 i))
  map_comp f g := by
    ext N : 1
    exact Subtype.ext (funext fun i => Grassmannian.map_comp _ f.hom g.hom (N.1 i))

end Module

namespace HodgeStructure

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

/-- A family `(h_s)_{s ∈ S}` of Hodge structures on a real vector space `V` is a continuous family
of weight `n`: each `h_s` has weight `n`, and for each `(p, q)` the dimension `d(p,q)` of
`V_s^{p,q}` is constant and `s ↦ V_s^{p,q} ∈ G_{d(p,q)}(V(ℂ))` is continuous, i.e. locally
`V_s^{p,q}` has a basis `e_1(s), …, e_d(s)` depending continuously on `s`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Variations of Hodge structures), p. 28.
See more: Clay Math. Proc. 4 (Milne), §2 (Variations of Hodge structures), unnumbered, p. 284.
Catalogue: nt-def-continuous-family-of-hodge-structures. -/
structure IsContinuousFamily {S : Type*} [TopologicalSpace S] (h : S → HodgeStructure ℝ V)
    (n : ℤ) : Prop where
  /-- Every `h_s` is of weight `n`. -/
  isOfWeight : ∀ s, (h s).IsOfWeight n
  /-- `V_s^{p,q}` has constant dimension `d` and local continuous bases of size `d`. -/
  exists_local_frame : ∀ pq : ℤ × ℤ, ∃ d : ℕ, ∀ s₀ : S, ∃ U ∈ 𝓝 s₀,
    ∃ e : Fin d → S → ℂ ⊗[ℝ] V,
      (∀ i, @ContinuousOn S (ℂ ⊗[ℝ] V) _ (moduleTopology ℂ (ℂ ⊗[ℝ] V)) (e i) U) ∧
      ∀ s ∈ U, LinearIndependent ℂ (fun i => e i s) ∧
        Submodule.span ℂ (Set.range fun i => e i s) = (h s).component pq

end HodgeStructure

/-
Sums of series in the extension to holomorphic functions are unique.
-/
import Canon.Lemmas.AlgebraicGeometry.ExponentialFlow

/-!
# Uniqueness of sums of series

For a free `A`-algebra `U` a series in `Ô(A) ⊗[A] U` has at most one sum in the sense of
`Algebra.HolomorphicExtension.SeriesSumsTo`: the coordinates of a sum in a basis of `U` are the
pointwise sums of the coordinates of the terms.
-/

noncomputable section

open Filter Finset Topology TensorProduct
open Algebra (holomorphicFunctions HolomorphicExtension)
open Algebra.HolomorphicExtension (SeriesSumsTo)

namespace ExponentialFlow

variable {A : Type*} [CommRing A] [Algebra ℂ A] {U : Type*} [Ring U] [Algebra A U] {J : Type*}
  (b : Module.Basis J A U)

/-- The coordinates of a sum are the pointwise sums of the coordinates. -/
theorem tendsto_repr_of_seriesSumsTo {x : ℕ → HolomorphicExtension A U}
    {y : HolomorphicExtension A U} (h : SeriesSumsTo x y) (p : J) (χ : A →ₐ[ℂ] ℂ) :
    Tendsto (fun N => ∑ n ∈ range N, ((holomorphicBasis b).repr (x n) p).1 χ) atTop
      (𝓝 (((holomorphicBasis b).repr y p).1 χ)) := by
  obtain ⟨m, u, f, g, hx, hy, hlim⟩ := h
  let ev : holomorphicFunctions A →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (Subalgebra.val _)
  have hval : ∀ c : Fin m → holomorphicFunctions A,
      ((holomorphicBasis b).repr (∑ j, c j ⊗ₜ[A] u j) p).1 χ =
        ∑ j, (c j).1 χ * χ (b.repr (u j) p) := by
    intro c
    show ev _ = _
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [holomorphicBasis_repr_tmul, map_mul]
    rfl
  rw [hy, hval]
  simp only [hx, hval]
  rw [show (fun N => ∑ n ∈ range N, ∑ j, (f n j).1 χ * χ (b.repr (u j) p)) =
      fun N => ∑ j, (∑ n ∈ range N, (f n j).1 χ) * χ (b.repr (u j) p) from funext fun N => by
    rw [sum_comm]; simp only [Finset.sum_mul]]
  refine tendsto_finsetSum _ fun j _ => ?_
  let : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ a => χ a) inferInstance
  exact ((tendstoLocallyUniformlyOn_univ.2 (hlim j)).tendsto_at (Set.mem_univ χ)).mul_const _

include b in
/-- **A series has at most one sum.** -/
theorem seriesSumsTo_unique {x : ℕ → HolomorphicExtension A U} {y y' : HolomorphicExtension A U}
    (h : SeriesSumsTo x y) (h' : SeriesSumsTo x y') : y = y' :=
  (holomorphicBasis b).ext_elem fun p => Subtype.ext <| funext fun χ =>
    tendsto_nhds_unique (tendsto_repr_of_seriesSumsTo b h p χ)
      (tendsto_repr_of_seriesSumsTo b h' p χ)

end ExponentialFlow

end

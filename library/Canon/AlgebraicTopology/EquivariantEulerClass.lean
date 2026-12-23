/-
The equivariant Euler class of a complex vector bundle.
-/
import Canon.AlgebraicTopology.ComplexGenerator
import Canon.Lemmas.BorelConstruction.Chart
import Canon.Topology.VectorBundle.GVectorBundle
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The equivariant Euler class

A vector bundle `E → X` with an action of a topological group `G` gives the vector bundle
`EG ×_G E → EG ×_G X` of Borel constructions.  Its Thom class is the class relative to the
complement of the zero section that restricts on every fibre to the class of the complex
orientation, and the equivariant Euler class of `E`, which is its top Chern class, is the class of
`EG ×_G X` whose pull-back is the absolute class of the Thom class.

## Main definitions

* `Topology.GVectorBundle.IsThomClass`: the Thom classes of the Borel construction of a bundle.
* `Topology.GVectorBundle.IsEulerClass`: a class is the equivariant Euler class.
-/

open Bundle MulAction AlgebraicTopology

namespace Topology.GVectorBundle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (E : GVectorBundle.{0, 0, 0} G X)

/-- The projection of the total space to the base, as a continuous map. -/
def projMap : C(TotalSpace ℂ E.Fiber, X) :=
  ⟨π ℂ E.Fiber, continuous_iff_continuousAt.2 fun z => by
    obtain ⟨n, e, hx, -⟩ := E.exists_trivialization z.proj
    exact e.continuousAt_proj (e.mem_source.2 hx)⟩

/-- The projection is equivariant. -/
theorem projMap_smul (g : G) (z : TotalSpace ℂ E.Fiber) : E.projMap (g • z) = g • E.projMap z := by
  obtain ⟨x, v⟩ := z
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  rw [hL]
  rfl

/-- The part of the Borel construction of the total space off the zero section. -/
def borelNonzero : Set (borelSpace G (TotalSpace ℂ E.Fiber)) :=
  BorelChart.subset {z | z.snd ≠ 0}

/-- A linear map from `ℂ^n` into a fibre is continuous into the total space. -/
theorem continuous_mk_linearMap {n : ℕ} (x : X) (φ : (Fin n → ℂ) →ₗ[ℂ] E.Fiber x) :
    Continuous fun v : Fin n → ℂ => (⟨x, φ v⟩ : TotalSpace ℂ E.Fiber) := by
  obtain ⟨k, e, hx, hlin⟩ := E.exists_trivialization x
  have hL : Continuous ((hlin x hx).mk'.comp φ) :=
    LinearMap.continuous_of_finiteDimensional _
  refine ((e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (continuous_const.prodMk hL) fun v => e.mem_target.2 hx).congr fun v => ?_)
  exact e.symm_apply_mk_proj (e.mem_source.2 hx : (⟨x, φ v⟩ : TotalSpace ℂ E.Fiber) ∈ e.source)

/-- The map `v ↦ [p, φ v]` of `ℂ^n` into the Borel construction of the total space given by a
point `p` of `EG` and a linear identification `φ` of `ℂ^n` with a fibre. -/
noncomputable def fibreFrame {n : ℕ} (p : MilnorJoin.Point G) (x : X)
    (φ : (Fin n → ℂ) ≃ₗ[ℂ] E.Fiber x) :
    C(Fin n → ℂ, borelSpace G (TotalSpace ℂ E.Fiber)) :=
  ⟨fun v => BorelConstruction.mk p ⟨x, φ v⟩,
    BorelChart.continuous_mk.comp
      (continuous_const.prodMk (E.continuous_mk_linearMap x φ.toLinearMap))⟩

/-- A linear identification carries the vectors other than zero off the zero section. -/
theorem mapsTo_fibreFrame {n : ℕ} (p : MilnorJoin.Point G) (x : X)
    (φ : (Fin n → ℂ) ≃ₗ[ℂ] E.Fiber x) :
    Set.MapsTo (E.fibreFrame p x φ) ({0}ᶜ : Set (Fin n → ℂ)) E.borelNonzero := fun v hv =>
  ⟨(p, ⟨x, φ v⟩), ⟨trivial, fun h => hv (φ.map_eq_zero_iff.1 h)⟩, rfl⟩

/-- A class `u` of `H^{2n}` of the Borel construction of the total space relative to the part off
the zero section is a Thom class when its restriction along every linear identification of `ℂ^n`
with a fibre is the class of the complex orientation. -/
def IsThomClass (n : ℕ)
    (u : relativeCohomology ℤ (borelSpace G (TotalSpace ℂ E.Fiber)) ℤ E.borelNonzero
      (2 * n)) : Prop :=
  ∀ (p : MilnorJoin.Point G) (x : X) (φ : (Fin n → ℂ) ≃ₗ[ℂ] E.Fiber x),
    relativeCohomology.map ℤ ℤ (2 * n) (E.fibreFrame p x φ) (E.mapsTo_fibreFrame p x φ) u =
      relativeCohomology.complexGenerator n

/-- A class `c` of `H^{2n}(EG ×_G X; ℤ)` is the equivariant Euler class, or top Chern class, of
the `G`-vector bundle `E` of rank `n`: every fibre has dimension `n`; the Borel construction
`EG ×_G E` has exactly one class relative to the complement of its zero section, its Thom class,
that restricts on every fibre to the class of the complex orientation; and the projection pulls
`c` back to the absolute class of the Thom class.  For `n = 1` it is the equivariant first Chern
class of the line bundle `E`.

See more: standard textbooks
Convention: Borel cohomology is singular cohomology of `EG ×_G X` with Milnor's join as `EG`; fibres carry their complex orientation; a relation, as the existence and uniqueness of the Thom class are theorems. -/
def IsEulerClass (n : ℕ) (c : singularCohomologyB ℤ (borelSpace G X) ℤ (2 * n)) : Prop :=
  (∀ x, Module.finrank ℂ (E.Fiber x) = n) ∧
    ∃ u, E.IsThomClass n u ∧ (∀ v, E.IsThomClass n v → v = u) ∧
      singularCohomologyB.map ℤ ℤ (2 * n) (BorelChart.mapSpace E.projMap E.projMap_smul) c =
        relativeCohomology.forget ℤ (borelSpace G (TotalSpace ℂ E.Fiber)) ℤ
          E.borelNonzero (2 * n) u

end Topology.GVectorBundle

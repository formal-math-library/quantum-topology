/-
The symmetric product of a Riemann surface as a complex manifold.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Canon.Lemmas.SymmetricProduct.Atlas

/-!
# The complex structure of the symmetric product of a Riemann surface

Let `S` be a Riemann surface.  Its `d`-fold symmetric product, the space of the unordered
`d`-tuples of points of `S`, is a complex manifold of dimension `d`, with the complex structure
for which the quotient map from the `d`-fold product of `S` is holomorphic.  Its charts come
from the charts of `S`: a chart `φ` of `S` sends an unordered tuple of points of its domain to
the coefficients of the monic polynomial whose roots are the images of these points under `φ`.

## Main definitions

* `SymmetricProductSpace.chart φ`: the chart of the symmetric product given by the chart `φ`
  of the surface.
* the instances that make `SymmetricProductSpace S d` a complex manifold of dimension `d`, and
  a smooth real manifold; a Riemann surface itself is a smooth real manifold.
-/

open Polynomial

open scoped Manifold ContDiff

/-- A Riemann surface is a smooth real surface, for the same charts. -/
instance RiemannSurface.isManifold_real {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] : IsManifold 𝓘(ℝ, ℂ) ∞ S :=
  IsManifold.real_of_complex S

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The chart of the symmetric product of `S` given by the chart `φ` of `S`.  Its domain is the
set of the unordered `d`-tuples of points of the domain of `φ`.  It sends such a tuple to the
lower coefficients of the monic polynomial of degree `d` whose roots are the images under `φ` of
the points of the tuple, and its inverse sends the lower coefficients of a monic polynomial all
of whose roots lie in the image of `φ` to the unordered tuple of the points with these roots as
images. -/
noncomputable def chart (φ : OpenPartialHomeomorph S ℂ) :
    OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ) where
  toFun := coefficients φ
  invFun := ofCoefficients φ.symm
  source := {s | ∀ x ∈ points s, x ∈ φ.source}
  target := {e | ∀ z ∈ (monicPolynomial e).roots, z ∈ φ.target}
  map_source' s hs z hz := by
    rw [roots_monicPolynomial_coefficients] at hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    exact φ.map_source (hs x hx)
  map_target' e he x hx := by
    rw [points_ofCoefficients] at hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact φ.map_target (he z hz)
  left_inv' s hs := by
    rw [ofCoefficients_coefficients]
    conv_rhs => rw [← map_id' s]
    exact map_congr fun x hx => φ.left_inv (hs x hx)
  right_inv' e he := coefficients_ofCoefficients _ _ _ fun z hz => φ.right_inv (he z hz)
  open_source := isOpen_setOf_forall_mem φ.open_source
  open_target := isOpen_setOf_roots_subset φ.open_target
  continuousOn_toFun := continuousOn_coefficients φ.open_source φ.continuousOn
  continuousOn_invFun := continuousOn_ofCoefficients φ.open_target φ.continuousOn_symm

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The charts of the symmetric product of a nonempty Riemann surface `S`: the atlas consists of the
charts given by the charts of the maximal atlas of `S`, and the chart at an unordered tuple is
given by a chart of `S` whose domain contains all the points of the tuple. -/
noncomputable instance : ChartedSpace (Fin d → ℂ) (SymmetricProductSpace S d) where
  atlas := {e | ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, e = chart φ}
  chartAt s := chart (Classical.choose (exists_mem_maximalAtlas_forall_mem_source s))
  mem_chart_source s := (Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source s)).2
  chart_mem_atlas s :=
    ⟨_, (Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source s)).1, rfl⟩

/-- The symmetric product of a Riemann surface is a complex manifold: the changes of its charts
are holomorphic. -/
instance : IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  have h := contDiffOn_coefficients_ofCoefficients (d := d) hφ hψ
  refine h.congr_mono (fun e _ => rfl) ?_
  rintro e ⟨he, -⟩ z hz
  exact ⟨he.1 z hz, he.2 (φ.symm z) (Multiset.mem_map_of_mem _ hz)⟩

/-- The symmetric product of a Riemann surface is a smooth real manifold. -/
instance : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) :=
  IsManifold.real_of_complex _

end SymmetricProductSpace

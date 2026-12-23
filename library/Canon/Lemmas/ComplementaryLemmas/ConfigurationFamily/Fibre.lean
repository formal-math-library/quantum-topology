/-
The surfaces of a holomorphic family of pointed Riemann surfaces.
-/
import Canon.Algebra.Vertex.Rational
import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Slice

/-!
# The surfaces of a family of configurations

A family of configurations of points on Riemann surfaces (`CFT.ConfigurationFamily`) is given by the
union of the surfaces with its map to the parameters. The fibre of this map over a parameter is a
Riemann surface with marked points.

* `param`: the parameters of a point, as a vector.
* `exists_isFibredChart`: the family has fibred charts.
* `fibre`: the pointed Riemann surface over a parameter.
* `incl`: its inclusion into the union of the surfaces.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.ConfigurationFamily

open CFT SubmersionFibre

variable {g n k : ℕ} (f : ConfigurationFamily g n k)

/-- The parameters of a point of a family, as a vector. -/
def param (x : f.total) : Fin k → ℂ :=
  (f.proj x : Fin k → ℂ)

/-- The parameters of a point depend on it holomorphically. -/
theorem mdifferentiable_param :
    MDifferentiable 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, Fin k → ℂ) (param f) :=
  ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp)).comp f.mdifferentiable_proj

/-- The parameters of a point have surjective derivatives. -/
theorem surjective_mfderiv_param (x : f.total) :
    Function.Surjective (mfderiv 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, Fin k → ℂ) (param f) x) := by
  have h1 := (mdifferentiable_chart (I := 𝓘(ℂ, Fin k → ℂ)) (f.proj x)).mfderiv_surjective
    (mem_chart_source _ (f.proj x))
  have h2 : (chartAt (Fin k → ℂ) (f.proj x) : f.base → Fin k → ℂ) = Subtype.val := rfl
  rw [h2] at h1
  have h3 : mfderiv 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, Fin k → ℂ) (param f) x = _ :=
    mfderiv_comp x ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp) _)
      (f.mdifferentiable_proj x)
  rw [h3]
  exact h1.comp (f.surjective_mfderiv_proj x)

/-- A family of configurations has fibred charts round all points. -/
theorem exists_isFibredChart (x : f.total) :
    ∃ Φ, IsFibredChart (ℂ × (Fin k → ℂ)) (param f) Φ ∧ x ∈ Φ.source := by
  obtain ⟨Φ, hx, -, -, h1, h2, h3⟩ := StableMappingClass.Moduli.exists_fibredChart isOpen_univ
    (mdifferentiable_param f).mdifferentiableOn (mem_univ x) (surjective_mfderiv_param f x)
    (by rw [Module.finrank_prod, Module.finrank_self, add_comm])
  exact ⟨Φ, ⟨h1, h2, h3⟩, hx⟩

/-- A point lies over a parameter if it has these parameters. -/
theorem proj_eq_iff (b : f.base) (x : f.total) : f.proj x = b ↔ param f x = b :=
  Subtype.ext_iff

/-- The **pointed Riemann surface of a family over a parameter**. -/
def fibre (b : f.base) : PointedRiemannSurface g n where
  surface :=
    let _ := chartedSpace (proj_eq_iff f b) (exists_isFibredChart f)
    { carrier := {x : f.total // f.proj x = b}
      riemannSurface :=
        { toIsManifold := isManifold (proj_eq_iff f b) (exists_isFibredChart f)
          toT2Space := inferInstance }
      hasGenus := f.hasGenus_fibre b }
  mark := ⟨fun i => ⟨f.point i b, f.proj_point i b⟩, fun _ _ h =>
    f.point_injective b (congrArg Subtype.val h)⟩

/-- The inclusion of the surface over a parameter into the family. -/
def incl (b : f.base) : (fibre f b).surface.carrier → f.total :=
  Subtype.val

/-- The inclusion of the surface over a parameter is holomorphic. -/
theorem mdifferentiable_incl (b : f.base) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin k → ℂ)) (incl f b) :=
  mdifferentiable_val (proj_eq_iff f b) (exists_isFibredChart f)

/-- The surface over a parameter is embedded in the family. -/
theorem isEmbedding_incl (b : f.base) : IsEmbedding (incl f b) :=
  IsEmbedding.subtypeVal

/-- The image of the surface over a parameter. -/
theorem range_incl (b : f.base) : range (incl f b) = f.proj ⁻¹' {b} :=
  Subtype.range_val

/-- The marked points of the surface over a parameter are the insertion points. -/
theorem incl_mark (b : f.base) (i : Fin n) : incl f b ((fibre f b).mark i) = f.point i b :=
  rfl

end ComplementaryLemmas.ConfigurationFamily

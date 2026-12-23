/-
Automorphisms that are pointwise limits of conjugations.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Limits of conjugations

Conjugations by unitaries that converge on a generating set of a C*-algebra converge everywhere to
a star homomorphism, and to an automorphism when every generator is a limit of generators.

## Main results

* `CStarAlgebra.exists_starAlgEquiv_of_tendsto_conj`.
-/

open Filter Topology

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A] {τ : Type*} {l : Filter τ} [l.NeBot]

/-- Conjugations by unitaries that converge on a set generating the algebra, with every element of
the set among the limits, converge everywhere to an automorphism. -/
theorem exists_starAlgEquiv_of_tendsto_conj (w : τ → unitary A) (S : Set A)
    (hgen : ∀ C : StarSubalgebra ℂ A, IsClosed (C : Set A) → S ⊆ C → C = ⊤)
    (hS : ∀ x ∈ S, ∃ y, Tendsto (fun t => (w t : A) * x * star (w t : A)) l (𝓝 y))
    (hsurj : ∀ y ∈ S, ∃ x, Tendsto (fun t => (w t : A) * x * star (w t : A)) l (𝓝 y)) :
    ∃ Ξ : A ≃⋆ₐ[ℂ] A, ∀ x, Tendsto (fun t => (w t : A) * x * star (w t : A)) l (𝓝 (Ξ x)) := by
  let AdW : τ → A ≃⋆ₐ[ℂ] A := fun t => Unitary.conjStarAlgAut ℂ A (w t)
  have hAd : ∀ t x, AdW t x = (w t : A) * x * star (w t : A) := fun t x =>
    Unitary.conjStarAlgAut_apply _ _
  have hnorm : ∀ t x, ‖AdW t x‖ = ‖x‖ := fun t x => StarAlgEquiv.norm_map (AdW t) x
  simp only [← hAd] at hS hsurj ⊢
  let C : StarSubalgebra ℂ A :=
    { carrier := {x | Cauchy (map (fun t => AdW t x) l)}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.1 hx
        obtain ⟨b, hb⟩ := cauchy_map_iff_exists_tendsto.1 hy
        exact cauchy_map_iff_exists_tendsto.2 ⟨a * b, by simpa using ha.mul hb⟩
      add_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.1 hx
        obtain ⟨b, hb⟩ := cauchy_map_iff_exists_tendsto.1 hy
        exact cauchy_map_iff_exists_tendsto.2 ⟨a + b, by simpa using ha.add hb⟩
      algebraMap_mem' := fun r => cauchy_map_iff_exists_tendsto.2
        ⟨algebraMap ℂ A r, by simp [AlgHomClass.commutes]⟩
      star_mem' := fun {x} hx => by
        obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.1 hx
        exact cauchy_map_iff_exists_tendsto.2 ⟨star a, by simpa [map_star] using ha.star⟩ }
  have hC : IsClosed (C : Set A) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 hx (ε / 3) (by positivity)
    obtain ⟨s, hs, hdist⟩ := (Metric.cauchy_iff.1 hz).2 (ε / 3) (by positivity)
    refine ⟨(fun t => AdW t x) '' ((fun t => AdW t z) ⁻¹' s), image_mem_map hs, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    have hd : ∀ t, dist (AdW t x) (AdW t z) = dist x z := fun t => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]
    calc dist (AdW t x) (AdW t' x) ≤ dist (AdW t x) (AdW t z) + dist (AdW t z) (AdW t' z) +
          dist (AdW t' z) (AdW t' x) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · rwa [hd]
        · exact hdist _ ht _ ht'
        · rwa [dist_comm, hd]
      _ = ε := by ring
  have htop := hgen C hC fun x hx => cauchy_map_iff_exists_tendsto.2 (hS x hx)
  choose α hα using fun x =>
    cauchy_map_iff_exists_tendsto.1 (show x ∈ C from htop ▸ StarSubalgebra.mem_top)
  let f : A →⋆ₐ[ℂ] A :=
    { toFun := α
      map_one' := tendsto_nhds_unique (hα 1) (by simp)
      map_mul' := fun x y => tendsto_nhds_unique (hα (x * y)) (by
        simpa [map_mul] using (hα x).mul (hα y))
      map_zero' := tendsto_nhds_unique (hα 0) (by simp)
      map_add' := fun x y => tendsto_nhds_unique (hα (x + y)) (by
        simpa [map_add] using (hα x).add (hα y))
      commutes' := fun r => tendsto_nhds_unique (hα _) (by simp [AlgHomClass.commutes])
      map_star' := fun x => tendsto_nhds_unique (hα (star x)) (by
        simpa [map_star] using (hα x).star) }
  have hiso : Isometry f := AddMonoidHomClass.isometry_of_norm f fun x =>
    tendsto_nhds_unique (hα x).norm (by simp [hnorm])
  have hrange := hgen f.range hiso.isClosedEmbedding.isClosed_range fun y hy => by
    obtain ⟨x, hx⟩ := hsurj y hy
    exact ⟨x, tendsto_nhds_unique (hα x) hx⟩
  exact ⟨StarAlgEquiv.ofBijective f ⟨hiso.injective, fun y =>
    show y ∈ f.range from hrange ▸ StarSubalgebra.mem_top⟩, hα⟩

end CStarAlgebra

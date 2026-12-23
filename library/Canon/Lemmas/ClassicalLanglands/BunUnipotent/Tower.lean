/-
Double coset groupoids in a tower of extensions by vector functors.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Atlas
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Automorphism
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Isoms

/-!
# Towers of extensions

`Cospan.Presented δ` collects representable arrows, an atlas whose dimension minus that of its
fibres is `δ`, and unipotent automorphism groups. Along an extension by a layer with kernel of
dimension `h⁰` and cokernel of dimension `h¹` the number `δ` grows by `h¹ - h⁰`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k] {d : Cospan k}

/-- Representable arrows, an atlas of relative dimension `r - δ` and unipotent automorphism
groups. -/
def Presented (d : Cospan k) (δ : ℤ) : Prop :=
  d.HasIsoms ∧ (∃ r N : ℕ, (r : ℤ) - N = δ ∧ d.HasAtlas r N) ∧ ∃ m, d.HasUnipotentAut m

/-- A cospan of trivial groups is presented in dimension zero. -/
theorem presented_of_subsingleton [∀ A, Subsingleton (d.L.obj A)] [∀ A, Subsingleton (d.R.obj A)]
    [∀ A, Subsingleton (d.M.obj A)] : d.Presented 0 :=
  ⟨hasIsoms_of_subsingleton, ⟨0, 0, by simp, hasAtlas_of_subsingleton⟩,
    0, d.hasUnipotentAut_of_subsingleton⟩

/-- Presentations pass to extensions by layers with finite-dimensional kernel and cokernel. -/
theorem Extension.presented {d' : Cospan k} {VL VR V : Type u} [AddCommGroup VL] [Module k VL]
    [AddCommGroup VR] [Module k VR] [AddCommGroup V] [Module k V]
    (E : d.Extension d' VL VR V) [FiniteDimensional k (LinearMap.ker E.difference)]
    [FiniteDimensional k (V ⧸ LinearMap.range E.difference)] {δ : ℤ} (H : d'.Presented δ) :
    d.Presented (δ + (Module.finrank k (V ⧸ LinearMap.range E.difference) -
      Module.finrank k (LinearMap.ker E.difference))) := by
  obtain ⟨hI, ⟨r, N, hrN, hA⟩, m, hU⟩ := H
  obtain ⟨S⟩ := exists_linearSolver E.difference
  exact ⟨E.hasIsoms S hI, ⟨_, _, by push_cast; omega, E.hasAtlas S hA⟩, _, E.hasUnipotentAut S hU⟩

end BunUnipotent.Cospan

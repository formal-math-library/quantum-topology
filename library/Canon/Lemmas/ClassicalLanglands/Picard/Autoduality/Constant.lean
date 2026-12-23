import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiFunctions

/-!
# Families of points in an affine open

Let `X` be proper and integral over an algebraically closed field and `P` its product with `T`.
A morphism from `P` all of whose points land in one affine open is constant along `X`: it factors
through the affine open, and the functions on `P` come from `T`. This replaces rigidity for a
family of morphisms of abelian varieties that are trivial on points.

## Main results

* `AlgebraicGeometry.eq_snd_comp_of_forall_apply_mem`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X T P Y : Scheme.{u}} {s : X ⟶ Spec (.of k)}
  {t : T ⟶ Spec (.of k)} {fst : P ⟶ X} {snd : P ⟶ T}

/-- A morphism from the product of a proper variety with `T` landing in an affine open is
constant along the variety. -/
theorem eq_snd_comp_of_forall_apply_mem [IsAlgClosed k] [IsProper s] [IsIntegral X]
    (H : IsPullback fst snd s t) (σ : T ⟶ P) (hσ : σ ≫ snd = 𝟙 T) (h : P ⟶ Y) {V : Y.Opens}
    (hV : IsAffineOpen V) (hh : ∀ p, h p ∈ V) : h = snd ≫ σ ≫ h := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated s
  have : IsAffine V := hV
  have hrange : Set.range h ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hh p
  have hfac : IsOpenImmersion.lift V.ι h hrange ≫ V.ι = h := IsOpenImmersion.lift_fac _ _ _
  generalize IsOpenImmersion.lift V.ι h hrange = g at hfac
  suffices hg : g = snd ≫ σ ≫ g by
    rw [← hfac]
    simpa only [Category.assoc] using congrArg (· ≫ V.ι) hg
  refine ext_of_isAffine ?_
  ext a
  obtain ⟨b, hb⟩ := surjective_app_snd H (bijective_appTop_of_universallyClosed s) σ hσ ⊤
    (g.appTop a)
  have hb' : σ.appTop (g.appTop a) = b := by
    refine (congrArg σ.appTop hb.symm).trans ?_
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop σ snd).symm b).trans (by simp [hσ])
  simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hb']
  exact hb.symm

end AlgebraicGeometry

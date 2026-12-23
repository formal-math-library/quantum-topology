import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Affine
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion

/-!
# Extensions of quasi-coherent modules

An extension of quasi-coherent modules, in the category of all modules, is quasi-coherent: the
kernel has no first cohomology on affine opens, so sections of the quotient lift there.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_X₂_of_shortExact`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- An extension of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_X₂_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] : S.X₂.IsQuasicoherent := by
  have := hS.mono_f
  refine (isQuasicoherent_iff_forall_isLocalizingOn _).mpr fun U hU ↦
    ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  · obtain ⟨n, t₃, ht₃⟩ :=
      (isLocalizingOn_of_isAffineOpen (M := S.X₃) hU).exists_lift f (S.g.app _ s)
    obtain ⟨t₂, ht₂⟩ := app_surjective_of_openCohomology_eq_zero hS
      (fun a => isAcyclicOn_of_isAffineOpen hU 0 a) t₃
    obtain ⟨y, hy⟩ := exists_app_eq_of_exact hS.exact (X.basicOpen f)
      (S.X₂.res (X.basicOpen_le f) t₂ -
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • s)
      (by rw [map_sub, Hom.app_smul, ← res_app, ht₂, ht₃, sub_self])
    obtain ⟨m, y', hy'⟩ := (isLocalizingOn_of_isAffineOpen (M := S.X₁) hU).exists_lift f y
    refine ⟨m + n, f ^ m • t₂ - S.f.app U y', ?_⟩
    rw [show ∀ a b : Γ(S.X₂, U), S.X₂.res (X.basicOpen_le f) (a - b) =
      S.X₂.res (X.basicOpen_le f) a - S.X₂.res (X.basicOpen_le f) b from fun a b ↦ map_sub _ a b,
      res_smul, res_app, hy', Hom.app_smul, hy, smul_sub, ← map_pow, sub_sub_cancel, ← mul_smul,
      ← map_pow, ← map_mul, pow_add, map_mul, map_pow, map_pow]
  · obtain ⟨n, hn⟩ := (isLocalizingOn_of_isAffineOpen (M := S.X₃) hU).exists_torsion f
      (S.g.app U t) (by rw [res_app, ht, map_zero])
    obtain ⟨y, hy⟩ := exists_app_eq_of_exact hS.exact U (f ^ n • t) (by rw [Hom.app_smul, hn])
    obtain ⟨m, hm⟩ := (isLocalizingOn_of_isAffineOpen (M := S.X₁) hU).exists_torsion f y
      (app_injective_of_mono S.f _ (by rw [← res_app, hy, res_smul, ht, smul_zero, map_zero]))
    exact ⟨m + n, by rw [pow_add, mul_smul, ← hy, ← Hom.app_smul, hm, map_zero]⟩

end AlgebraicGeometry.Scheme.Modules

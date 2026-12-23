import Canon.Lemmas.Checks.Soergel.HomotopyEquivalences
import Canon.Soergel.HomotopyData

/-!
# Data of homotopy equivalences of complexes of graded bimodules

Data of a homotopy equivalence between two complexes of graded bimodules exist if and only if the
cochain complexes are homotopy equivalent (`Checks.SoergelComplexes.nonempty_htpyData_iff`).
-/

open CategoryTheory Soergel BimoduleComplex

namespace Checks.SoergelComplexes

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}

/-- The homogeneous maps of internal degree zero are the homomorphisms of bimodules. -/
theorem isBimodHom_zero_iff {q : ℤ} {f : M.carrier →ₗ[k] N.carrier} :
    IsBimodHom M N 0 q f ↔ M.IsHom N q f :=
  ⟨fun h => ⟨fun i => LinearMap.ext (h.xl i), fun i => LinearMap.ext (h.xr i),
      fun a b m hm => by simpa using h.mem a b m hm⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨fun i => LinearMap.congr_fun (h₁ i), fun i => LinearMap.congr_fun (h₂ i),
      fun a b m hm => by simpa using h₃ a b m hm⟩⟩

/-- **Data of a homotopy equivalence exist if and only if the cochain complexes are homotopy
equivalent** in the category of graded bimodules. -/
theorem nonempty_htpyData_iff :
    Nonempty (HtpyData M N) ↔ Nonempty (HomotopyEquiv (terms M) (terms N)) := by
  rw [← homotopyEquivalent_iff]
  refine ⟨fun ⟨e⟩ => ⟨e.f, e.g, e.h, e.h', isBimodHom_zero_iff.1 e.hf, LinearMap.ext e.f_d,
    isBimodHom_zero_iff.1 e.hg, LinearMap.ext e.g_d, isBimodHom_zero_iff.1 e.hh,
    isBimodHom_zero_iff.1 e.hh', LinearMap.ext e.gf, LinearMap.ext e.fg⟩, ?_⟩
  rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', hgf, hfg⟩
  exact ⟨⟨f, g, h, h', isBimodHom_zero_iff.2 hf, isBimodHom_zero_iff.2 hg,
    isBimodHom_zero_iff.2 hh, isBimodHom_zero_iff.2 hh', LinearMap.congr_fun hfd,
    LinearMap.congr_fun hgd, LinearMap.congr_fun hgf, LinearMap.congr_fun hfg⟩⟩

end Checks.SoergelComplexes

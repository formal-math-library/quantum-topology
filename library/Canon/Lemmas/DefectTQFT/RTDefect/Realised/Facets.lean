/-
The simplices of codimension one of a decorated bordism.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Plain
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Canon.Lemmas.DefectTQFT.Bord.TopIso

/-!
# Simplices of codimension one of a bordism

In the underlying manifold of a decorated bordism a simplex of codimension one lies on the ends or
has two cofaces, which orient it oppositely.

## Main results

* `DefectTQFT.DefectBordism.hasTwoCofaces_or_mem_ends`.
-/

open DefectTQFT.StratifiedComplex

universe u

namespace DefectTQFT.DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- A simplex of codimension one has two cofaces with opposite signs or lies on the ends. -/
theorem hasTwoCofaces_or_mem_ends (W : DefectBordism M N) (hn : 1 < n) {f : Finset ℕ}
    (hf : f ∈ W.complex.faces) (hfn : f.card = n) : W.complex.underlying.HasTwoCofaces f ∨
      ∀ x : W.complex.Space, W.complex.support x.1 ⊆ f → x ∈ W.ends := by
  have h := (Prebordism.isDecorated_toPrebordism (W.plain hn)).hasFacets
  by_cases hE : f ∈ (·.image W.inMap) '' (M.plain hn).complex.faces ∪
    (·.image W.outMap) '' (N.plain hn).complex.faces
  · refine .inr fun x hx => ?_
    rcases h.mono f hE _ hx (nonempty_of_mem_faces x.2.2.2.1) with ⟨s, hs, hsx⟩ | ⟨s, hs, hsx⟩
    · exact .inl ⟨s, (faces_underlying _).le hs, hsx.symm⟩
    · exact .inr ⟨s, (faces_underlying _).le hs, hsx.symm⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((faces_underlying _).ge hf))
    exact .inl (h.exists_two f hE x hx (hfn.trans (by rw [x.2.2]; simp)))

end DefectTQFT.DefectBordism

/-
The de Rham value of a crystalline cocycle is unique.
-/
import Canon.Lemmas.ComplementaryLemmas.Crystalline.DeRhamValue

/-!
# The comparison of the first crystalline and de Rham cohomology is unique

A crystalline cocycle has at most one de Rham value: so there is at most one comparison map, and the
de Rham value of a cocycle without class is a coboundary.

## Main results

All names are in `ComplementaryLemmas.Crystalline`.

* `IsDeRhamValue.eq`, `IsComparison.eq`, `IsDeRhamValue.exists_of_mk_eq_zero`.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham Thickening

attribute [local instance] sectionsAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {X : Over (Spec (.of k))}

/-- The one-form `b da` in the square of the diagonal. -/
theorem cotangentToQuotientSquare_smul_D {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (a b : S) : (KaehlerDifferential.ideal R S).cotangentToQuotientSquare (b • D R S a) =
      Ideal.Quotient.mk (KaehlerDifferential.ideal R S ^ 2)
        ((b ⊗ₜ[R] 1) * (1 ⊗ₜ[R] a - a ⊗ₜ[R] 1)) := by
  have h : b • D R S a = algebraMap S (S ⊗[R] S) b • D R S a := (algebraMap_smul _ _ _).symm
  rw [h]
  exact (KaehlerDifferential.ideal R S).cotangentToQuotientSquare.map_smul _ _

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
/-- Functions that agree on the smaller affine opens are equal. -/
theorem eq_of_restrictSections_eq {V : X.left.Opens} {s t : Γ(X.left, V)}
    (h : ∀ (W : X.left.affineOpens) (hW : W.1 ≤ V),
      restrictSections X hW s = restrictSections X hW t) : s = t := by
  refine TopCat.Presheaf.section_ext X.left.sheaf V s t fun x hx => ?_
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := V) hx
  exact (X.left.presheaf.germ_res_apply (homOfLE hWV) x hxW s).symm.trans
    ((congrArg _ (h ⟨W, hW⟩ hWV)).trans (X.left.presheaf.germ_res_apply (homOfLE hWV) x hxW t))

variable {c c' : ((U : X.left.affineOpens) → Ω[Γ(X.left, U.1)⁄k]) ×
    ((U V : X.left.affineOpens) → Γ(X.left, U.1 ⊓ V.1))} {f : cocycles p X}

/-- **The de Rham value of a crystalline cocycle is unique**. -/
theorem IsDeRhamValue.eq (h : IsDeRhamValue p f c) (h' : IsDeRhamValue p f c') : c = c' :=
  Prod.ext (funext fun U => Ideal.cotangentToQuotientSquare_injective _
    ((h.form U).trans (h'.form U).symm)) <| funext fun U => funext fun V =>
      eq_of_restrictSections_eq fun W hW => (h.function U V W (hW.trans inf_le_left)
        (hW.trans inf_le_right)).trans (h'.function U V W _ _).symm

/-- **The comparison map is unique**. -/
theorem IsComparison.eq {r r' : CohomologyOne p X →
    DeRham.CohomologyOne X fun U : X.left.affineOpens => U.1} (h : IsComparison p r)
    (h' : IsComparison p r') : r = r' := by
  funext x
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨c, hc, hr⟩ := h f
  obtain ⟨c', hc', hr'⟩ := h' f
  refine hr.trans (Eq.trans ?_ hr'.symm)
  rw [Subtype.ext (hc.eq hc')]

/-- The de Rham value of a cocycle without class is a coboundary. -/
theorem IsDeRhamValue.exists_of_mk_eq_zero (h : IsDeRhamValue p f c)
    (h0 : CohomologyOne.mk p X f = 0) :
    ∃ g : (U : X.left.affineOpens) → Γ(X.left, U.1), differentialZero X _ g = c := by
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨f, hf⟩ := f
  obtain rfl : coboundary p X g = f := hg
  exact ⟨_, (isDeRhamValue_coboundary p g hf).eq h⟩

end ComplementaryLemmas.Crystalline

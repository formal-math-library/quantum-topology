import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal

universe u

namespace SSet.MonoidalFurtherChecks

open CategoryTheory Limits Simplicial

variable {C : SSet.{u}}

/-- For any `q : C^⊗ ⟶ N(Assoc^⊗)`, the inclusion of the fibre `C` lies over the vertex `⟨1⟩`:
`monoidalι q ≫ q` is constant at `⟨1⟩`.
See more: Lurie, Higher Algebra, Remark 4.1.1.11.
Catalogue: ht-def-monoidal-category. -/
theorem monoidalι_comp (q : C ⟶ assNerve.{u}) :
    monoidalι q ≫ q = const (assVertex 1) := by
  rw [monoidalι, pullback.condition, comp_const]

/-- For any `q : C^⊗ ⟶ N(Assoc^⊗)`, `monoidalι q` is the canonical projection onto `C^⊗` of the
fibre product `C = C^⊗ ×_{N(Assoc^⊗)} {⟨1⟩}`: the square with `q` and the vertex `⟨1⟩` is a
pullback.
See more: Lurie, Higher Algebra, Remark 4.1.1.11.
Catalogue: ht-def-monoidal-category. -/
theorem isPullback_monoidalι (q : C ⟶ assNerve.{u}) :
    IsPullback (monoidalι q) (pullback.snd q (const (X := Δ[0]) (assVertex 1))) q
      (const (X := Δ[0]) (assVertex 1)) :=
  IsPullback.of_hasPullback _ _

/-- For any `q : C^⊗ ⟶ N(Assoc^⊗)`, the inclusion `monoidalι q` of the fibre over `⟨1⟩` is a
monomorphism.
See more: Lurie, Higher Algebra, Remark 4.1.1.11.
Catalogue: ht-def-monoidal-category. -/
theorem mono_monoidalι (q : C ⟶ assNerve.{u}) : Mono (monoidalι q) :=
  have : Mono (const (X := Δ[0]) (assVertex.{u} 1)) := stdSimplex.isTerminalObj₀.mono_from _
  pullback.fst_of_mono

/-- For any `q : C^⊗ ⟶ N(Assoc^⊗)`, a map `f : X ⟶ C^⊗` factors through the fibre inclusion
`monoidalι q` if and only if `f ≫ q` is constant at `⟨1⟩` (uniqueness: `monoidalι_cancel`).
See more: Lurie, Higher Algebra, Remark 4.1.1.11.
Catalogue: ht-def-monoidal-category. -/
theorem exists_factor_monoidalι_iff (q : C ⟶ assNerve.{u}) {X : SSet.{u}} (f : X ⟶ C) :
    (∃ g : X ⟶ monoidalUnderlying q, g ≫ monoidalι q = f) ↔ f ≫ q = const (assVertex 1) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [Category.assoc, monoidalι_comp, comp_const]
  · intro h
    exact ⟨pullback.lift f (stdSimplex.isTerminalObj₀.from X) (by rw [h, comp_const]),
      pullback.lift_fst _ _ _⟩

/-- For any `q : C^⊗ ⟶ N(Assoc^⊗)`, maps into the fibre over `⟨1⟩` are determined by their
composite with `monoidalι q`.
See more: Lurie, Higher Algebra, Remark 4.1.1.11.
Catalogue: ht-def-monoidal-category. -/
theorem monoidalι_cancel (q : C ⟶ assNerve.{u}) {X : SSet.{u}}
    {g g' : X ⟶ monoidalUnderlying q} (h : g ≫ monoidalι q = g' ≫ monoidalι q) : g = g' :=
  have := mono_monoidalι q
  (cancel_mono (monoidalι q)).1 h

end SSet.MonoidalFurtherChecks

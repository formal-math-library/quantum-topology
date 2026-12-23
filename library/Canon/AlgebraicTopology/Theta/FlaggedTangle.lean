import Canon.AlgebraicTopology.Theta.TangleFunctor

universe u v w w'

open CategoryTheory Opposite

namespace CategoryTheory.FramedTangleCategory

variable {M : Type u} [Category.{v} M] (W₁ W₂ : MorphismProperty M) (R : M)
  {n k : ℕ} {N : Type w} [Category.{w'} N]

/-- The flagged tangle category `Tangᶠʳ_{n⊂n+k} : Θ_{n+k,∅}ᵒᵖ → Spaces` of Corollary 3.12: the
composite of the cell functor `j = ⟨−⟩ : Θ_{n+k,∅}ᵒᵖ → Mfdᵛᶠʳ_{n+k}`, the forgetful functor
`U : Mfdᵛᶠʳ_{n+k} → Mfdˢᶠʳ_{n+k}` and the tangle-classifying functor
`Tangᶠʳ_{n⊂n+k} : Mfdˢᶠʳ_{n+k} → Spaces` of `ℝᵏ = R` (closed creations `W₁`, embeddings `W₂`).
A cell `T` goes to the classifying space of the comma category of tangles over `U ⟨T⟩`; when
`forget` is a left fibration, as in the source, this is the moduli space of framed
codimension-`k` tangles in `U ⟨T⟩`. This is the 1-categorical shadow of the source's pointed
flagged (∞,n+k)-category; Corollary 3.12 prints ⸤(∞, n)⸥, read here as (∞,n+k) after its domain
and §3. The cell functor and the forgetful functor are parameters (not in the library). Whether
it is a Segal sheaf with a point on the zero object is Corollary 3.12, not claimed here.
See more: Ayala–Francis, The cobordism hypothesis, Corollary 3.12, p. 22.
See more: Ayala–Francis, The cobordism hypothesis, §3, steps (1)-(3), p. 17.
Catalogue: qt-con-n-k-category-of-framed-tangles. -/
noncomputable def flagged (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N) (U : N ⥤ M) :
    (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ TopCat.{max u v} :=
  j ⋙ U ⋙ classifyingFunctor W₁ W₂ R

/-- The underlying presheaf on `Θ_{n+k}` of the flagged tangle category: its restriction along
the inclusion `Θ_{n+k} ↪ Θ_{n+k,∅}`. This is the form in which the library takes a flagged
(∞,n+k)-category (a presheaf of spaces on `Θ_{n+k}`, via `Shv(Θ_{n+k}) ≃ fCat_{n+k}`); its value
on the `i`-cell is the space of `i`-morphisms of `Tangᶠʳ_{n⊂n+k}`.

See more: Ayala–Francis, The cobordism hypothesis, Corollary 3.12, p. 22.
Catalogue: qt-con-n-k-category-of-framed-tangles. -/
noncomputable def underlying (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N) (U : N ⥤ M) :
    (Theta (n + k))ᵒᵖ ⥤ TopCat.{max u v} :=
  WithZeroObject.incl.op ⋙ flagged W₁ W₂ R j U

/-- The pointing of the flagged tangle category: a point `e` of its value on the zero object
`∅ ∈ Θ_{n+k,∅}` goes to the object
`Tangᶠʳ_{n⊂n+k}(c₀ → ∅)(e)` of the underlying presheaf, along the unique map `c₀ → ∅`. This is the
pointing by which `fCat^{∗/} ≃ Shv(Θ_∅)` (Theorem 2.21) reads a presheaf on `Θ_{n+k,∅}` as a
pointed flagged category; the point `e` is an argument since, for free parameters, the value on
the zero object may be empty or large.

See more: Ayala–Francis, The cobordism hypothesis, Corollary 3.12, p. 22.
Catalogue: qt-con-n-k-category-of-framed-tangles. -/
noncomputable def basepoint (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N) (U : N ⥤ M)
    (e : (flagged W₁ W₂ R j U).obj (op WithZeroObject.zero)) :
    Theta.objects (underlying W₁ W₂ R j U) :=
  (flagged W₁ W₂ R j U).map
    (show WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _)) ⟶ WithZeroObject.zero
      from PUnit.unit).op e

end CategoryTheory.FramedTangleCategory

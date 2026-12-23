import Canon.CategoryTheory.Monoidal.Symmetric.Lax
import Canon.Lemmas.ComplementaryLemmas.CommaObject.Functoriality
import Mathlib.AlgebraicTopology.CechNerve

universe u

open CategoryTheory Limits Opposite Simplicial Published2

namespace ComplementaryLemmas

/-- The map `Seq_n(S) → Seq₀(S) × ⋯ × Seq₀(S)` that sends a string of `n` composable 1-morphisms to
its `n + 1` objects: restriction along `[0] ⊔ ⋯ ⊔ [0] → [n]`, natural in `[n]`. -/
noncomputable def seqObjects (E : SimplicialObject SSet.{u}) :
    E ⟶ cechNerveTerminalFrom (E _⦋0⦌) where
  app n := Pi.lift fun i => E.map (SimplexCategory.const ⦋0⦌ n.unop i).op
  naturality n m θ := Pi.hom_ext _ _ fun i => by
    simp only [cechNerveTerminalFrom, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
    rw [← E.map_comp]
    rfl

/-- The point `s × ⋯ × s` of `X × ⋯ × X`, with `n + 1` factors, natural in `[n]`. -/
noncomputable def constObjects {X : SSet.{u}} (s : X _⦋0⦌) :
    (Functor.const _).obj Δ[0] ⟶ cechNerveTerminalFrom X where
  app _ := Pi.lift fun _ => SSet.yonedaEquiv.symm s
  naturality _ _ _ := Pi.hom_ext _ _ fun _ => by simp [cechNerveTerminalFrom]

end ComplementaryLemmas

namespace CategoryTheory.SimplicialObject

open ComplementaryLemmas

variable {E : SimplicialObject SSet.{u}}

/-- A *commutative algebra object* of a symmetric monoidal (∞,2)-category
`p : S^{⊗,Fin∗} → Fin∗`: a non-unital right-lax symmetric monoidal functor `A : ∗ → S`, i.e. a
functor `Fin∗ = ∗^{⊗,Fin∗} → S^{⊗,Fin∗}` over `Fin∗` (a section of `p`) sending arrows over inert
maps to coCartesian 1-morphisms (Joyal–Reedy fibrant presentations, as in
`IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 9, §1.4.4,
unnumbered.
Catalogue: ht-def-commutative-algebra-object-2. -/
def IsCommAlgebraObject (p : E ⟶ SSet.toInfinityTwo SSet.finPointedNerve)
    (A : SSet.toInfinityTwo SSet.finPointedNerve ⟶ E) : Prop :=
  IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor (𝟙 _) p A

variable (E) (s : (E _⦋0⦌) _⦋0⦌)

/-- The monoidal structure on the (∞,1)-category `Maps_S(s, s)` of endomorphisms of an object `s`
of an (∞,2)-category `S`, as the functor `Δᵒᵖ → 1-Cat`,
`[n] ↦ Seq_n(S) ×_{Seq₀(S) × ⋯ × Seq₀(S)} {s × ⋯ × s}`, where `Seq_n(S) → Seq₀(S) × ⋯ × Seq₀(S)` is
restriction along `[0] ⊔ ⋯ ⊔ [0] → [n]`; the simplicial operators of `S` act on it.

The fibre product is that of (∞,1)-categories, not of simplicial sets: an object of the value at
`[n]` is a string of `n` composable 1-morphisms of `S` with a path in `Seq₀(S)` from each of its
`n + 1` objects to `s`. It is the comma object, as for the (∞,1)-category `homCategory` of
1-morphisms between two objects; the space `Seq₀(S)` of objects of an (∞,2)-category is a Kan
complex, so the arrows in the comma object are paths. The formula is stated for every simplicial
object `E` in simplicial sets.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 9, §4.1.1.
Catalogue: ht-con-monoidal-structure-on-maps-s-s-s-for-an-object-s-of-an-2-cat. -/
noncomputable def endMonoid : SimplicialObject SSet.{u} where
  obj n := SSet.comma ((seqObjects E).app n) ((constObjects s).app n)
  map θ := CommaObject.map (E.map θ) (𝟙 _) ((cechNerveTerminalFrom (E _⦋0⦌)).map θ)
    ((seqObjects E).naturality θ) ((constObjects s).naturality θ)
  map_id n := CommaObject.map_id (E.map_id n) rfl (Functor.map_id _ n) _ _
  map_comp θ θ' := CommaObject.map_comp _ _ _ _ _ _ _ _ _ _ (E.map_comp θ θ')
    (Category.comp_id _).symm (Functor.map_comp _ θ θ') _ _

/-- The projection of `[n] ↦ Seq_n(S) ×_{Seq₀(S) × ⋯ × Seq₀(S)} {s × ⋯ × s}` to `Seq•(S)`. It
forgets the paths to `s`, so it is not an inclusion in general.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 9, §4.1.1.
Catalogue: ht-con-monoidal-structure-on-maps-s-s-s-for-an-object-s-of-an-2-cat. -/
noncomputable def endMonoidι : E.endMonoid s ⟶ E where
  app _ := CommaObject.source _ _
  naturality _ _ θ := CommaObject.map_source _ _ _ ((seqObjects E).naturality θ)
    ((constObjects s).naturality θ)

end CategoryTheory.SimplicialObject

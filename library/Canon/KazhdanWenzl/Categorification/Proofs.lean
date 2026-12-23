import Canon.KazhdanWenzl.Categorification.Statements
import Canon.Lemmas.KazhdanWenzl.Reconstruction
import Canon.Lemmas.KazhdanWenzl.WordGrothendieck
import Canon.Lemmas.TensorCat.TwistRigid
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Kazhdan–Wenzl theorem: proof

`KazhdanWenzl.categorifications_of_representation_ring_proved`: the twists by 3-cocycles of the
categories of finite-dimensional comodules over `O_q(SL_n)`, `q` not a root of unity, are
categorifications of the representation ring of `SL_n`, and every categorification over `ℂ` of
this ring is tensor equivalent to such a twist, with `q` not a root of unity or `q ^ 2 = 1`.
-/

universe v u

namespace KazhdanWenzl

open CategoryTheory TensorCat QuantumGroup groupCohomology AlgebraicGroup HeckeAlgebraB

/-- **The Kazhdan–Wenzl theorem.** Let `n ≥ 2`. For `q` not a root of unity, the category of
finite-dimensional comodules over `O_q(SL_n)` and its twists by the normalized 3-cocycles on
`ℤ/n` are categorifications over `ℂ` of the representation ring of `SL_n`; and every tensor
category over `ℂ` that categorifies this ring is tensor equivalent to such a twist, for a `q`
that is not a root of unity or has square `1`.

Route: the source quotes the theorem from Kazhdan and Wenzl without proof and calls its first part
obvious; the proof follows Kazhdan and Wenzl's plan (Hecke algebras acting on the tensor powers of
the object of the vector representation, the embedding of the unit object into the `n`-th power, a
twist by a 3-cocycle), with the departures listed at the end. The results on which that plan rests
are proved in the library: the Hecke algebra at a generic parameter is the product of the
endomorphism algebras of its Specht modules (`HeckeAlgebraB.Seminormal.Specht.action_bijective`);
the Hecke algebra with parameter `q ^ 2` maps onto the endomorphisms of the tensor powers of the
vector comodule of `O_q(SL_n)`, with kernel the elements whose seminormal matrices vanish on the
tableaux with at most `n` rows (`QuantumGroup.OqSL.heckeEnd_surjective`,
`QuantumGroup.OqSL.heckeEnd_eq_zero_iff`); the comodules
are completely reducible (`QuantumGroup.OqSL.isSemisimple_fdComod`) with the multiplication rule of
the representations of `SL_n` (`QuantumGroup.OqSL.exists_ringEquiv_grothendieckRing`). First part:
the comodules over `O_q(SL_n)` form a tensor category by `QuantumGroup.OqSL.isTensor`, semisimple by
`QuantumGroup.OqSL.isSemisimple_fdComod` (for `q` not a root of unity the parameter `q ^ 2` is
admissible, `HeckeAlgebraB.ContentRep.admissible_sq_of_not_isOfFinOrder`), and their Grothendieck
ring is that of the case `q = 1`, with the same classes of simple objects, by
`QuantumGroup.OqSL.exists_ringEquiv_grothendieckRing`: for every admissible parameter the simple
comodules are the objects of the Pieri system `QuantumGroup.OqSL.wordPieri` labelled by the Young
diagrams with at most `n` rows (`QuantumGroup.OqSL.isSLnType_wordPieri`), a column of `n` cells can
be removed from a label (`QuantumGroup.OqSL.nonempty_iso_wordPieri_addColumn`) and products
decompose with the Littlewood–Richardson numbers of the Hecke algebras
(`QuantumGroup.OqSL.mk_wordPieri_tensor`), so that
`KazhdanWenzl.PieriSystem.exists_ringEquiv_of_addColumn` applies. A twist has the same objects,
morphisms and tensor product, so it is again a tensor category with the same Grothendieck ring and
simple classes: `TensorCat.Grading.Twist.isTensor` and
`TensorCat.Grading.Twist.exists_isSemisimpleCategorification`. Second part:
`KazhdanWenzl.exists_isTensorEquivalent_carryTwist_of_isSemisimpleCategorification`. The isomorphism
of based rings carries the Pieri system of the representations of `SL_n` to the given category, with
an object `X` for the vector representation (`KazhdanWenzl.IsSLnType.exists_of_ringEquiv`). The
projection of `X ⊗ X` onto the summand of the column with two cells satisfies the relation of the
Hecke algebra on three strands with a scalar `τ ≠ 0`, and every `t` with `τ (1 + t) ^ 2 = t` is
generic (`KazhdanWenzl.IsSLnType.exists_braidRel`). For such `t` the Hecke algebras with parameter
`t` map onto the endomorphism algebras of the tensor powers of `X`, with kernel the elements that
act by zero on the Specht modules of the diagrams with at most `n` rows
(`KazhdanWenzl.PieriSystem.heckeHom_surjective`, `KazhdanWenzl.PieriSystem.heckeHom_eq_zero_iff`),
the unit object is a retract of the `n`-th power through a morphism `ν`, and the braid element
carries `X ⊗ ν` to `θ (ν ⊗ X)` with a scalar `θ ≠ 0`: these Hecke data are
`KazhdanWenzl.IsSLnType.exists_heckeDatum_of_braidRel`. The vector comodule of `O_q(SL_n)` with
`q ^ 2 = t` has the same data with a scalar `θ'` (`QuantumGroup.OqSL.exists_heckeDatum`), and
`θ ^ n = θ' ^ n` (`KazhdanWenzl.HeckeDatum.pow_eq`). Equal Hecke data give a tensor equivalence
(`KazhdanWenzl.HeckeDatum.isTensorEquivalent`), and the twist by the carry cocycle of an `n`-th root
of unity `ζ` divides the scalar of an object of the degree of the generator by `ζ`
(`KazhdanWenzl.HeckeDatum.twist` with `groupCohomology.prod_carryCocycle₃_pow`; the vector comodule
has this degree by `QuantumGroup.OqSL.centerGrading_component_vectorComodule`); together:
`KazhdanWenzl.HeckeDatum.exists_isTensorEquivalent_carryTwist`. The carry cocycle is a normalized
cocycle by `groupCohomology.isNormalizedMulCocycle₃_carryCocycle₃`, and `q` is not a root of unity
or `q ^ 2 = 1` because `q ^ 2` is generic
(`HeckeAlgebraB.ContentRep.not_isOfFinOrder_or_sq_eq_one_of_admissible_sq`). Departures: everything
is done with comodules over `O_q(SL_n)`, whose semisimplicity, Pieri rule and Hecke data are proved
here from the seminormal representations of the Hecke algebras and the quantum determinant, where
Kazhdan and Wenzl quote the representation theory of the quantum group; on the side of the given
category only the Pieri rule for the vector representation is used, and the scalar `τ` with the
genericity of `t` comes from a recursion with partial traces for the projections onto the objects of
the columns and of the rows (`KazhdanWenzl.PieriSystem.exists_tower`); the Hecke parameter is
`t = q ^ 2`; and of the cohomology of `ℤ/n` only the carry cocycles `groupCohomology.carryCocycle₃`
of the `n`-th roots of unity are used, as representatives, with no computation of `H³`. -/
theorem categorifications_of_representation_ring_proved (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (∀ q : ℂˣ, ¬ IsOfFinOrder q →
      (IsTensor ℂ (FDComod ℂ (OqSL ℂ q n).1) ∧
        ∃ i : SLn.RepresentationRing n ≃+*
            GrothendieckRing (FDComod ℂ (OqSL ℂ q n).1),
          IsSemisimpleCategorification ℂ (FDComod ℂ (OqSL ℂ q n).1)
            (SLn.irreducibleClasses n) i) ∧
      ∀ (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : IsNormalizedMulCocycle₃ ω),
        IsTensor ℂ ((OqSL.centerGrading q n).Twist ω hω.1).1 ∧
          ∃ i : SLn.RepresentationRing n ≃+*
              GrothendieckRing ((OqSL.centerGrading q n).Twist ω hω.1).1,
            IsSemisimpleCategorification ℂ ((OqSL.centerGrading q n).Twist ω hω.1).1
              (SLn.irreducibleClasses n) i) ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C],
      IsTensor ℂ C →
      (∃ i : SLn.RepresentationRing n ≃+* GrothendieckRing C,
        IsSemisimpleCategorification ℂ C (SLn.irreducibleClasses n) i) →
      ∃ (q : ℂˣ)
        (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : IsNormalizedMulCocycle₃ ω),
        (¬ IsOfFinOrder q ∨ q ^ 2 = 1) ∧
          IsTensorEquivalent ℂ C ((OqSL.centerGrading q n).Twist ω hω.1).1 := by
  refine ⟨fun q hq => ?_, fun C _ _ _ _ hC hi => ?_⟩
  · have hadm := ContentRep.admissible_sq_of_not_isOfFinOrder q hq
    have h1 : IsTensor ℂ (FDComod ℂ (OqSL ℂ q n).1) := OqSL.isTensor q n
    obtain ⟨i, hi⟩ := OqSL.exists_ringEquiv_grothendieckRing n q hadm
    have h2 : ∃ i : SLn.RepresentationRing n ≃+*
        GrothendieckRing (FDComod ℂ (OqSL ℂ q n).1),
        IsSemisimpleCategorification ℂ (FDComod ℂ (OqSL ℂ q n).1)
          (SLn.irreducibleClasses n) i :=
      ⟨i, h1, OqSL.isSemisimple_fdComod q n hadm, hi⟩
    exact ⟨⟨h1, h2⟩, fun ω hω =>
      ⟨Grading.Twist.isTensor _ ω hω.1,
        Grading.Twist.exists_isSemisimpleCategorification _ ω hω.1 h2⟩⟩
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨q, ζ, hζ, hq, he⟩ :=
      exists_isTensorEquivalent_carryTwist_of_isSemisimpleCategorification n hn C i hi
    exact ⟨q, carryCocycle₃ n ζ, isNormalizedMulCocycle₃_carryCocycle₃ hζ, hq, he⟩

end KazhdanWenzl

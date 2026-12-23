import Canon.AlgebraicTopology.Quasicategory.TwoCategory.LaxFunctor
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence
import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope
import Canon.CategoryTheory.Monoidal.Symmetric.Lax
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Topology.Category.TopCat.Monoidal

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.BisimplicialSpace

/-- `X^reflect`: the bisimplicial space `(m, n) ↦ X_{n,m}`, the two simplicial directions exchanged.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.5.1–4.5.2, p. 454.
Catalogue: rt-con-map-reflected-squares-gray-product. -/
abbrev reflect (X : BisimplicialSpace.{u}) : BisimplicialSpace.{u} := Functor.flip X

end CategoryTheory.BisimplicialSpace

namespace CategoryTheory.FinPointed

/-- `Act(Fin∗)`: the arrows of `Fin∗` that are active (only `∗` goes to `∗`); its nerve is
`Act(N(Fin∗)) ⊆ Fun(Δ¹, N(Fin∗)) = N(Arrow Fin∗)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §B.2.2-B.2.3,
unnumbered, p. 276.
Catalogue: rt-con-universal-right-lax-left-lax-symmetric-monoidal-envelopes-rl. -/
abbrev ActiveArrow : Type :=
  ObjectProperty.FullSubcategory fun f : Arrow FinPointed => IsActive f.hom

end CategoryTheory.FinPointed

namespace SSet

variable {O : SSet.{u}}

/-- `RLax(O)^⊗ = O^⊗ ×_{Fun({0}, N(Fin∗))} Act(N(Fin∗))`: Lurie's envelope
`Env_{N(Fin∗)}(O)^⊗ = SSet.operadicEnvelope q (𝟙 N(Fin∗))`, the pairs `(x, α)` of an object of
`O^⊗` and an active arrow `α` of `N(Fin∗)` out of `q x`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §B.2.2-B.2.3,
unnumbered, p. 276.
See more: Lurie, Higher Algebra, Construction 2.2.4.1.
Catalogue: rt-con-universal-right-lax-left-lax-symmetric-monoidal-envelopes-rl. -/
noncomputable abbrev rightLaxEnvelope (q : O ⟶ finPointedNerve.{u}) : SSet.{u} :=
  operadicEnvelope q (𝟙 finPointedNerve.{u})

/-- The structure map `RLax(O)^⊗ → N(Fin∗)`: the target of the active arrow
(`SSet.operadicEnvelope.proj`).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §B.2.2-B.2.3,
unnumbered, p. 276.
See more: Lurie, Higher Algebra, Construction 2.2.4.1.
Catalogue: rt-con-universal-right-lax-left-lax-symmetric-monoidal-envelopes-rl. -/
noncomputable def rightLaxEnvelope.proj (q : O ⟶ finPointedNerve.{u}) :
    rightLaxEnvelope q ⟶ finPointedNerve.{u} :=
  operadicEnvelope.proj q (𝟙 finPointedNerve.{u})

/-- The universal functor `O^⊗ → RLax(O)^⊗`, `x ↦ (x, id_{q x})`: the arrow component is `q`
followed by the diagonal `N(Fin∗) → Act(N(Fin∗))`, `c ↦ id_c`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §B.2.2-B.2.3,
unnumbered, p. 276.
See more: Lurie, Higher Algebra, Construction 2.2.4.1.
Catalogue: rt-con-universal-right-lax-left-lax-symmetric-monoidal-envelopes-rl. -/
noncomputable def rightLaxEnvelope.unit (q : O ⟶ finPointedNerve.{u}) :
    O ⟶ rightLaxEnvelope q :=
  pullback.lift (𝟙 O) (q ≫ selfEnvelope.diagonal (𝟙 finPointedNerve.{u}) ≫ pullback.snd _ _) (by
    have h : selfEnvelope.diagonal (𝟙 finPointedNerve.{u}) ≫ pullback.snd _ _ ≫
        (activeArrowCategory (𝟙 finPointedNerve.{u})).ι ≫
          evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 0) = 𝟙 _ := by
      rw [← pullback.condition, selfEnvelope.diagonal, pullback.lift_fst_assoc, Category.comp_id]
    simp only [Category.id_comp, Category.assoc, h, Category.comp_id])

variable {O' : SSet.{u}}

/-- `LLax(O)^⊗ = RLax(O^op)^{op,⊗}` in the encoding (1.7): the simplices `(x, α)` of
`O^⊗ ⊗ N(Act(Fin∗)ᵒᵖ)` such that `q x` equals the source of the active arrow `α`, regarded as an
object of `Fin∗ᵒᵖ`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §B.2.2-B.2.3,
unnumbered, p. 276.
Catalogue: rt-con-universal-right-lax-left-lax-symmetric-monoidal-envelopes-rl. -/
def leftLaxEnvelope (q : O' ⟶ finPointedOpNerve.{u}) :
    (O' ⊗ uliftFunctor.obj (nerve FinPointed.ActiveArrowᵒᵖ)).Subcomplex where
  obj n := {p | (fst _ _ ≫ q).app n p = (snd _ _ ≫
    uliftFunctor.map (nerveMap (ObjectProperty.ι _ ⋙ Arrow.leftFunc).op)).app n p}
  map θ p hp := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hp]

/-- The structure map `LLax(O)^⊗ → N(Fin∗ᵒᵖ)`: the target in `Fin∗` (the source in `Fin∗ᵒᵖ`)
of the active arrow `α`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §B.2.2-B.2.3,
unnumbered, p. 276.
Catalogue: rt-con-universal-right-lax-left-lax-symmetric-monoidal-envelopes-rl. -/
def leftLaxEnvelope.proj (q : O' ⟶ finPointedOpNerve.{u}) :
    (leftLaxEnvelope q : SSet.{u}) ⟶ finPointedOpNerve.{u} :=
  (leftLaxEnvelope q).ι ≫ snd _ _ ≫
    uliftFunctor.map (nerveMap (ObjectProperty.ι _ ⋙ Arrow.rightFunc).op)

/-- The universal functor `O^⊗ → LLax(O)^⊗`, `x ↦ (x, id_{q x})`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §B.2.2-B.2.3,
unnumbered, p. 276.
Catalogue: rt-con-universal-right-lax-left-lax-symmetric-monoidal-envelopes-rl. -/
def leftLaxEnvelope.unit (q : O' ⟶ finPointedOpNerve.{u}) : O' ⟶ (leftLaxEnvelope q : SSet.{u}) :=
  let i : finPointedOpNerve.{u} ⟶ uliftFunctor.obj (nerve FinPointed.ActiveArrowᵒᵖ) :=
    uliftFunctor.map (nerveMap (ObjectProperty.lift _
      { obj c := Arrow.mk (𝟙 c), map f := Arrow.homMk f f } fun _ _ h => h).op)
  Subcomplex.lift (lift (𝟙 O') (q ≫ i)) (by
    rintro n _ ⟨x, rfl⟩
    have h : lift (𝟙 O') (q ≫ i) ≫ fst _ _ ≫ q = lift (𝟙 O') (q ≫ i) ≫ snd _ _ ≫
        uliftFunctor.map (nerveMap (ObjectProperty.ι _ ⋙ Arrow.leftFunc).op) := by
      simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp]
      rfl
    exact congrArg (fun φ => φ.app n x) h)

end SSet

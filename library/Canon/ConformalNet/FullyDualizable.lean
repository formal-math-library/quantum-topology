/-
Fully dualisable objects of the 3-category of conformal nets.
-/
import Canon.ConformalNet.Dual

/-!
# Fully dualisable objects of the 3-category of conformal nets

The objects of the 3-category of conformal nets are the finite conformal nets, its 1-morphisms the
semisimple defects, its 2-morphisms the sectors and its 3-morphisms the intertwiners; the spatial
tensor product makes it symmetric monoidal. An object is fully dualisable when it has a dual whose
evaluation and coevaluation stand in infinite chains of adjunctions with dualisable units and
counits.

## Main definitions

* `ConformalNet.BicolouredNet.IsSemisimple`: finite direct sums of irreducible defects.
* `ConformalNet.BicolouredNet.IsFullyDualizable`: fully dualisable defects.
* `ConformalNet.Net.IsFullyDualizableObject`: fully dualisable objects.
-/

open VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BicolouredNet

variable {A B : Net}

/-- A defect is semisimple when it is a direct sum of finitely many irreducible defects between the
same nets: on every genuinely bicoloured interval its algebra is the product of those of the
summands, which are factors, and the projections commute with the maps of all embeddings.

See more: bdh-conformal-nets-v p.6
See more: bdh-conformal-nets-iv p.8
Convention: a defect is called irreducible when its algebras on genuinely bicoloured intervals are factors, as for nets, so that it has no non-trivial direct sum decomposition; the empty sum is allowed. -/
def IsSemisimple (D : BicolouredNet A B) : Prop :=
  D.IsDefect ∧ ∃ (n : ℕ) (E : Fin n → BicolouredNet A B)
    (π : ∀ i I, (D.alg I).Elements →⋆ₐ[ℂ] ((E i).alg I).Elements),
    (∀ i, (E i).IsDefect ∧ ∀ I, ((E i).alg I).alg.IsFactor) ∧
    (∀ I, Function.Bijective fun (x : (D.alg I).Elements) i => π i I x) ∧ ∀ i I,
      (∀ {J : BiInterval} (f : BiInterval.Emb J I) x, π i I (D.map f x) = (E i).map f (π i J x)) ∧
      (∀ {K : Interval} (g : BiInterval.WhiteEmb K I) x, π i I (D.white g x) = (E i).white g x) ∧
      ∀ {K : Interval} (g : BiInterval.BlackEmb K I) x, π i I (D.black g x) = (E i).black g x

/-- A defect is fully dualisable when it stands in a chain of semisimple defects, infinite on both
sides, each of which is left adjoint to the next one, and all units and counits of these adjunctions
are dualisable sectors.

See more: bdh-conformal-nets-v p.5
See more: bdh-conformal-nets-v p.6
Convention: the two nets may be any; between finite conformal nets these are the fully dualisable 1-morphisms of the 3-category. -/
def IsFullyDualizable (D : BicolouredNet A B) : Prop :=
  ∃ (F : ℤ → BicolouredNet A B) (G : ℤ → BicolouredNet B A) (a : ∀ n, Adjunction (F n) (G n))
    (b : ∀ n, Adjunction (G n) (F (1 + n))),
    F 0 = D ∧ ∀ n, ((F n).IsSemisimple ∧ (G n).IsSemisimple) ∧
      ((a n).unit.IsDualizable ∧ (a n).counit.IsDualizable) ∧
        (b n).unit.IsDualizable ∧ (b n).counit.IsDualizable

end BicolouredNet

/-- A net is a fully dualisable object of the symmetric monoidal 3-category of finite conformal
nets, semisimple defects, sectors and intertwiners: it is a finite conformal net, and another one is
dual to it by an evaluation and a coevaluation that are fully dualisable defects.

See more: bdh-conformal-nets-v p.5
See more: bdh-conformal-nets-v p.32 -/
def Net.IsFullyDualizableObject (A : Net) : Prop :=
  (A.IsConformal ∧ A.IsFinite) ∧ ∃ (B T T' : FiniteNet) (τ : TensorProduct A B.net T.net)
    (τ' : TensorProduct B.net A T'.net) (r : BicolouredNet T.net trivial)
    (s : BicolouredNet trivial T'.net),
    IsDuality τ τ' r s ∧ r.IsFullyDualizable ∧ s.IsFullyDualizable

end ConformalNet

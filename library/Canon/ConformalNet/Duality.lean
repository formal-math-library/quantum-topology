/-
Evaluation and coevaluation defects and fully dualisable nets.
-/
import Canon.ConformalNet.Adjunction
import Canon.ConformalNet.Trivial

/-!
# Fully dualisable conformal nets

A conformal net `A` is dual to the opposite net. The evaluation defect from `A ⊗ Aᵒᵖ` to the
trivial net gives a bicoloured interval the value of `A` on two copies of its white part joined at
the colour change, the second with reversed orientation; the coevaluation does the same with the
black part. The net is fully dualisable when both have adjoints on either side with dualisable
units and counits.

## Main definitions

* `ConformalNet.Net.TensorProduct`: the spatial tensor product of two nets.
* `ConformalNet.Net.IsEvaluation`, `ConformalNet.Net.IsCoevaluation`: the two defects.
* `ConformalNet.Net.IsFullyDualizable`: full dualisability.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BiInterval

/-- Two copies of the white part joined at the colour change, the first in its place. -/
def mirrorWhite (I : BiInterval) : BiInterval :=
  ⟨⟨I.lo, -I.lo, by linarith [I.lo_neg]⟩, I.lo_neg, neg_pos.2 I.lo_neg, I.positive⟩

/-- Two copies of the black part joined at the colour change, the second in its place. -/
def mirrorBlack (I : BiInterval) : BiInterval :=
  ⟨⟨-I.hi, I.hi, by linarith [I.hi_pos]⟩, neg_lt_zero.2 I.hi_pos, I.hi_pos, I.positive⟩

/-- `G` is `f` on the first copy of the white part and its mirror image on the second. -/
def IsWhiteDouble {I J : BiInterval} (f : Emb I J) (G : Emb I.mirrorWhite J.mirrorWhite) : Prop :=
  ∀ (x : I.toInterval.carrier) (x' : I.mirrorWhite.toInterval.carrier), (x : ℝ) ≤ 0 →
    ((x' : ℝ) = x → (G.toFun x' : ℝ) = f.toFun x) ∧
      ((x' : ℝ) = -x → (G.toFun x' : ℝ) = -f.toFun x)

/-- `G` is `f` on the second copy of the black part and its mirror image on the first. -/
def IsBlackDouble {I J : BiInterval} (f : Emb I J) (G : Emb I.mirrorBlack J.mirrorBlack) : Prop :=
  ∀ (x : I.toInterval.carrier) (x' : I.mirrorBlack.toInterval.carrier), 0 ≤ (x : ℝ) →
    ((x' : ℝ) = x → (G.toFun x' : ℝ) = f.toFun x) ∧
      ((x' : ℝ) = -x → (G.toFun x' : ℝ) = -f.toFun x)

end BiInterval

namespace Net

/-- `T` is the spatial tensor product of the nets `A` and `B`: identifications of `T(I)` with
`A(I) ⊗̄ B(I)` under which the map of every embedding is that of `A` on the first factor and that
of `B` on the second.

See more: bdh-conformal-nets-iv p.7 -/
structure TensorProduct (A B T : Net) where
  /-- The identification. -/
  iso : ∀ I, NormalStarAlgHom (T.alg I).alg (spatialTensor (A.alg I).alg (B.alg I).alg)
  /-- It is bijective. -/
  bijective : ∀ I, Function.Bijective (iso I).toStarAlgHom
  /-- Naturality on the first factor. -/
  map_left : ∀ {I J : Interval} (f : Interval.Emb I J) z x, iso I z = leftFactor _ x →
    iso J (T.map f z) = leftFactor _ (A.map f x)
  /-- Naturality on the second factor. -/
  map_right : ∀ {I J : Interval} (f : Interval.Emb I J) z y, iso I z = rightFactor _ y →
    iso J (T.map f z) = rightFactor _ (B.map f y)

variable {A T : Net}

/-- `r` is the evaluation defect of `A` from `A ⊗ Aᵒᵖ` to the trivial net: its value on an
interval is that of `A` on the white part doubled at the colour change, `A` acting on the first
copy and the opposite net on the second, reflected, copy.

See more: bdh-conformal-nets-v p.32
See more: bdh-conformal-nets-v p.36
Convention: the value of the defect is given up to an isomorphism, so the conditions fix the functor up to unique isomorphism; that it satisfies the axioms of a defect is asked separately. -/
def IsEvaluation (τ : TensorProduct A A.reverse T) (r : BicolouredNet T trivial) : Prop :=
  ∃ e : ∀ I : BiInterval,
      NormalStarAlgHom (r.alg I).alg ((BicolouredNet.identity A).alg I.mirrorWhite).alg,
    (∀ I, Function.Bijective (e I).toStarAlgHom) ∧
    (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (G : BiInterval.Emb I.mirrorWhite J.mirrorWhite), BiInterval.IsWhiteDouble f G →
        ∀ x, e J (r.map f x) = (BicolouredNet.identity A).map G (e I x)) ∧
    (∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
      (g' : BiInterval.WhiteEmb K I.mirrorWhite), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ z x, τ.iso K z = leftFactor _ x →
          e I (r.white g z) = (BicolouredNet.identity A).white g' x) ∧
    ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
      (g' : BiInterval.BlackEmb K.reverse I.mirrorWhite),
      (∀ u : K.reverse.carrier,
        (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
        ∀ z y, τ.iso K z = rightFactor _ y →
          e I (r.white g z) = (BicolouredNet.identity A).black g' y

/-- `s` is the coevaluation defect of `A` from the trivial net to `Aᵒᵖ ⊗ A`: its value on an
interval is that of `A` on the black part doubled at the colour change, the opposite net acting on
the first, reflected, copy and `A` on the second.

See more: bdh-conformal-nets-v p.32
See more: bdh-conformal-nets-v p.36
Convention: the value of the defect is given up to an isomorphism, so the conditions fix the functor up to unique isomorphism; that it satisfies the axioms of a defect is asked separately. -/
def IsCoevaluation (τ : TensorProduct A.reverse A T) (s : BicolouredNet trivial T) : Prop :=
  ∃ e : ∀ I : BiInterval,
      NormalStarAlgHom (s.alg I).alg ((BicolouredNet.identity A).alg I.mirrorBlack).alg,
    (∀ I, Function.Bijective (e I).toStarAlgHom) ∧
    (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (G : BiInterval.Emb I.mirrorBlack J.mirrorBlack), BiInterval.IsBlackDouble f G →
        ∀ x, e J (s.map f x) = (BicolouredNet.identity A).map G (e I x)) ∧
    (∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
      (g' : BiInterval.WhiteEmb K.reverse I.mirrorBlack),
      (∀ u : K.reverse.carrier,
        (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
        ∀ z x, τ.iso K z = leftFactor _ x →
          e I (s.black g z) = (BicolouredNet.identity A).white g' x) ∧
    ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
      (g' : BiInterval.BlackEmb K I.mirrorBlack), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ z y, τ.iso K z = rightFactor _ y →
          e I (s.black g z) = (BicolouredNet.identity A).black g' y

/-- A net is fully dualisable when the evaluation and coevaluation defects of its duality with
the opposite net each have an ambidextrous adjoint, all units and counits being dualisable
sectors.

See more: bdh-conformal-nets-v p.36
Convention: the tensor product of nets and the two defects are any with the defining properties, which determine them up to unique isomorphism; every conformal net has such tensor products and defects, so asking for these is no restriction there; the adjoints are asked to be defects. -/
def IsFullyDualizable (A : Net) : Prop :=
  ∃ (T T' : Net) (τ : TensorProduct A A.reverse T) (τ' : TensorProduct A.reverse A T')
    (r : BicolouredNet T trivial) (s : BicolouredNet trivial T') (r' : BicolouredNet trivial T)
    (s' : BicolouredNet T' trivial)
    (a₁ : BicolouredNet.Adjunction r r') (a₂ : BicolouredNet.Adjunction r' r)
    (b₁ : BicolouredNet.Adjunction s s') (b₂ : BicolouredNet.Adjunction s' s),
    IsEvaluation τ r ∧ IsCoevaluation τ' s ∧
      r.IsDefect ∧ s.IsDefect ∧ r'.IsDefect ∧ s'.IsDefect ∧
      (a₁.unit.IsDualizable ∧ a₁.counit.IsDualizable) ∧
      (a₂.unit.IsDualizable ∧ a₂.counit.IsDualizable) ∧
      (b₁.unit.IsDualizable ∧ b₁.counit.IsDualizable) ∧
      (b₂.unit.IsDualizable ∧ b₂.counit.IsDualizable)

end Net

end ConformalNet

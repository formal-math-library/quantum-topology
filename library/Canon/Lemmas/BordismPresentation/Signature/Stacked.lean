/-
Vertical gluings of representatives along the fixed stacking of the segment.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Stack

/-!
# Stacked gluings

A vertical gluing of representatives of 2-morphisms is stacked when its sides and the cylinders
over the bounding surfaces are placed by the fixed pair of maps of the segment.  Two stacked
gluings of bordisms are diffeomorphic by a map which matches the pieces exactly and respects the
collars.

## Main definitions

* `BordismPresentation.Signature.IsStackedGluing`.

## Main results

* `BordismPresentation.Signature.IsStackedGluing.isVerticalGluing`.
* `BordismPresentation.Signature.exists_diffeomorph_of_isVGluing_stack`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B : Obj} {f g h : Hom A B}

/-- The representative `z` is a vertical gluing of `x` and `y` by the given maps of bordisms and
of bounding 4-manifolds, the sides and the cylinders over the bounding surfaces being stacked by
the fixed maps of the segment. -/
def IsStackedGluing (x : TwoHom f g) (y : TwoHom g h) (z : TwoHom f h)
    (j₁ : x.bordism.carrier → z.bordism.carrier) (j₂ : y.bordism.carrier → z.bordism.carrier)
    (i₁ : x.bounding.carrier → z.bounding.carrier)
    (i₂ : y.bounding.carrier → z.bounding.carrier) : Prop :=
  TwoBordism.IsVerticalGluing x.bordism y.bordism z.bordism j₁ j₂ ∧
  Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight x.bordism.forget y.bordism.forget
    z.bordism.forget j₁ j₂ ∧
  IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
    z.bounding.orientation i₁ i₂ ∧
  (∀ p, z.boundaryIncl (z.inclSource p) = i₁ (x.boundaryIncl (x.inclSource p))) ∧
  (∀ p, z.boundaryIncl (z.inclTarget p) = i₂ (y.boundaryIncl (y.inclTarget p))) ∧
  (∀ p, z.boundaryIncl (z.inclBordism (j₁ p)) = i₁ (x.boundaryIncl (x.inclBordism p))) ∧
  (∀ p, z.boundaryIncl (z.inclBordism (j₂ p)) = i₂ (y.boundaryIncl (y.inclBordism p))) ∧
  (∀ (u : Icc (0 : ℝ) 1) (p : A.bounding.carrier),
    z.boundaryIncl (z.inclIn (stackLeft u, p)) = i₁ (x.boundaryIncl (x.inclIn (u, p))) ∧
      z.boundaryIncl (z.inclIn (stackRight u, p)) = i₂ (y.boundaryIncl (y.inclIn (u, p)))) ∧
  ∀ (u : Icc (0 : ℝ) 1) (p : B.bounding.carrier),
    z.boundaryIncl (z.inclOut (stackLeft u, p)) = i₁ (x.boundaryIncl (x.inclOut (u, p))) ∧
      z.boundaryIncl (z.inclOut (stackRight u, p)) = i₂ (y.boundaryIncl (y.inclOut (u, p)))

/-- A stacked gluing is a vertical gluing. -/
theorem IsStackedGluing.isVerticalGluing {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂) : x.IsVerticalGluing y z :=
  ⟨j₁, j₂, i₁, i₂, stackLeft, stackRight, hz.1, hz.2.2⟩

/-- Two vertical gluings along the fixed stacking of diffeomorphic pieces are diffeomorphic by a
map which matches the pieces and respects the four collars. -/
theorem exists_diffeomorph_of_isVGluing_stack {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ W₁' : TwoBordism S T} {W₂ W₂' : TwoBordism T U}
    {X X' : TwoBordism S U} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (hk : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight W₁.forget W₂.forget
      X.forget j₁ j₂)
    (h' : TwoBordism.IsVerticalGluing W₁' W₂' X' j₁' j₂')
    (hk' : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight W₁'.forget W₂'.forget
      X'.forget j₁' j₂')
    (ψ₁ : W₁.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W₁'.carrier)
    (ψ₂ : W₂.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W₂'.carrier)
    (hψ₁ : W₁.orientation.Preserves W₁'.orientation ψ₁)
    (hψ₂ : W₂.orientation.Preserves W₂'.orientation ψ₂) {ε : ℝ} (hε : 0 < ε)
    (hs₁ : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ₁ (W₁.sourceCollar p) = W₁'.sourceCollar p)
    (ht₁ : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ₁ (W₁.targetCollar p) = W₁'.targetCollar p)
    (hs₂ : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ₂ (W₂.sourceCollar p) = W₂'.sourceCollar p)
    (ht₂ : ∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
      ψ₂ (W₂.targetCollar p) = W₂'.targetCollar p)
    (hin₁ : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      ψ₁ (W₁.inCollar p) = W₁'.inCollar p)
    (hin₂ : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      ψ₂ (W₂.inCollar p) = W₂'.inCollar p)
    (hout₁ : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      ψ₁ (W₁.outCollar p) = W₁'.outCollar p)
    (hout₂ : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      ψ₂ (W₂.outCollar p) = W₂'.outCollar p) :
    ∃ ψ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X'.carrier,
      X.orientation.Preserves X'.orientation ψ ∧ (∀ p, ψ (j₁ p) = j₁' (ψ₁ p)) ∧
        (∀ p, ψ (j₂ p) = j₂' (ψ₂ p)) ∧
        ∃ δ : ℝ, 0 < δ ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < δ →
            ψ (X.sourceCollar p) = X'.sourceCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < δ →
            ψ (X.targetCollar p) = X'.targetCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < δ →
            ψ (X.inCollar p) = X'.inCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < δ →
            ψ (X.outCollar p) = X'.outCollar p := by
  obtain ⟨ψ, hψ, h₁, h₂⟩ := IsSeamGluing.exists_diffeomorph h.1
    (IsSeamGluing.comp_of_collar_eq h'.1 ψ₁ ψ₂ hψ₁ hψ₂ hε ht₁ hs₂) W₁.injective_targetCollar
  obtain ⟨-, -, -, -, -, -, ⟨e₁, he₁, hS⟩, ⟨e₂, he₂, hU⟩, gM, gN, e₃, he₃, hM₁, hM₂, hN₁,
    hN₂⟩ := hk
  obtain ⟨-, -, -, -, -, -, ⟨e₁', he₁', hS'⟩, ⟨e₂', he₂', hU'⟩, -, -, e₃', he₃', hM₁', hM₂', hN₁',
    hN₂'⟩ := hk'
  obtain ⟨δ, hδ, d₀, d₁, d₂, d₃, d₁', d₂', d₃'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ e₁ ∧ δ ≤ e₂ ∧
      δ ≤ e₃ ∧ δ ≤ e₁' ∧ δ ≤ e₂' ∧ δ ≤ e₃' := by
    refine ⟨min (min (min ε e₁) (min e₂ e₃)) (min (min e₁' e₂') e₃'), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨hε, he₁⟩, he₂, he₃⟩, ⟨he₁', he₂'⟩, he₃'⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨ψ, hψ, h₁, h₂, δ, hδ, fun p hp => ?_, fun p hp => ?_, ?_, ?_⟩
  · exact (congrArg ψ (hS p (hp.trans_le d₁)).symm).trans ((h₁ _).trans
      ((congrArg j₁' (hs₁ p (hp.trans_le d₀))).trans (hS' p (hp.trans_le d₁'))))
  · exact (congrArg ψ (hU p (hp.trans_le d₂)).symm).trans ((h₂ _).trans
      ((congrArg j₂' (ht₂ p (hp.trans_le d₀))).trans (hU' p (hp.trans_le d₂'))))
  · rintro ⟨t, q⟩ hp
    rcases gM.range_union.ge (mem_univ q) with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (congrArg ψ (hM₁ (t, c) (hp.trans_le d₃)).symm).trans ((h₁ _).trans
        ((congrArg j₁' (hin₁ (t, c) (hp.trans_le d₀))).trans (hM₁' (t, c) (hp.trans_le d₃'))))
    · exact (congrArg ψ (hM₂ (t, c) (hp.trans_le d₃)).symm).trans ((h₂ _).trans
        ((congrArg j₂' (hin₂ (t, c) (hp.trans_le d₀))).trans (hM₂' (t, c) (hp.trans_le d₃'))))
  · rintro ⟨t, q⟩ hp
    rcases gN.range_union.ge (mem_univ q) with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (congrArg ψ (hN₁ (t, c) (hp.trans_le d₃)).symm).trans ((h₁ _).trans
        ((congrArg j₁' (hout₁ (t, c) (hp.trans_le d₀))).trans (hN₁' (t, c) (hp.trans_le d₃'))))
    · exact (congrArg ψ (hN₂ (t, c) (hp.trans_le d₃)).symm).trans ((h₂ _).trans
        ((congrArg j₂' (hout₂ (t, c) (hp.trans_le d₀))).trans (hN₂' (t, c) (hp.trans_le d₃'))))

end BordismPresentation.Signature

end

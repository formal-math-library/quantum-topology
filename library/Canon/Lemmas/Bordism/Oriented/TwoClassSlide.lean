/-
Slides of oriented bordisms: squeezes along a collar and moves of a cylinder across a seam have
mapping cylinders in the class of the cylinder.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.Unoriented.CollarLineSlide
import Canon.Lemmas.Bordism.Unoriented.SeamSlide

/-!
# Slides of oriented bordisms

An isomorphism of oriented bordisms which moves the lines of a collar within themselves has a
mapping cylinder equivalent to the cylinder.  The equivalence is made for the bordisms under the
oriented ones (`Canon.Lemmas.Bordism.Unoriented.CollarLineSlide`,
`Canon.Lemmas.Bordism.Unoriented.SeamSlide`), and it preserves orientation by
`BordismB.TwoBordism.Class.ofDiffeo_eq_of_forget`.

## Main results

* `BordismB.TwoBordism.Class.ofDiffeo_eq_of_squeezeOut`,
  `BordismB.TwoBordism.Class.ofDiffeo_eq_of_squeezeIn`: two squeezes along a collar have the
  same class of mapping cylinders.
* `BordismB.TwoBordism.Class.ofDiffeo_seamSlide`: moving a cylinder across the seam of a gluing
  has the class of the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

namespace Class

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- **Two squeezes along the outgoing collar have the same class.**  Let `Z` be covered by a
copy of `W` and a copy of `K`, and let `p` and `p'` be isomorphisms of oriented bordisms from
`Z` onto `W` which both carry the copy of `W` into `W` moving every line of the outgoing collar
within itself and fixing the points beyond a bounded width of the collar, and carry the copy of
`K` into the lines of the collar, the fibre of `e` over a point of the segment going to a
level.  Then the mapping cylinders of `p` and `p'` have the same class. -/
theorem ofDiffeo_eq_of_squeezeOut {W Z : BordismB M N} {K : BordismB N N}
    {j₁ : W.carrier → Z.carrier} {j₂ : K.carrier → Z.carrier}
    (hcover : range j₁ ∪ range j₂ = univ) {e : K.carrier → Icc (0 : ℝ) 1 × N.carrier}
    (he : Surjective e) (p p' : CollarDiffeo Z W)
    {σ σ' : EuclideanHalfSpace 1 → EuclideanHalfSpace 1}
    {β β' : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1} {T T' : ℝ}
    (h₁ : ∀ c, p (j₂ c) = W.outCollar (β (e c).1, (e c).2))
    (h₂ : ∀ t y, p (j₁ (W.outCollar (t, y))) = W.outCollar (σ t, y))
    (h₃ : ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < T} → p (j₁ w) = w)
    (h₁' : ∀ c, p' (j₂ c) = W.outCollar (β' (e c).1, (e c).2))
    (h₂' : ∀ t y, p' (j₁ (W.outCollar (t, y))) = W.outCollar (σ' t, y))
    (h₃' : ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < T'} → p' (j₁ w) = w) :
    ofDiffeo p' = ofDiffeo p :=
  ofDiffeo_eq_of_forget (Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_squeezeOut
    (W := W.forget) (Z := Z.forget) (K := K.forget) hcover he p.forget p'.forget h₁ h₂ h₃ h₁'
    h₂' h₃')

/-- **Two squeezes along the incoming collar have the same class.**  Let `Z` be covered by a
copy of `K` and a copy of `W`, and let `p` and `p'` be isomorphisms of oriented bordisms from
`Z` onto `W` which both carry the copy of `W` into `W` moving every line of the incoming collar
within itself and fixing the points beyond a bounded width of the collar, and carry the copy of
`K` into the lines of the collar, the fibre of `e` over a point of the segment going to a
level.  Then the mapping cylinders of `p` and `p'` have the same class. -/
theorem ofDiffeo_eq_of_squeezeIn {W Z : BordismB M N} {K : BordismB M M}
    {j₁ : K.carrier → Z.carrier} {j₂ : W.carrier → Z.carrier}
    (hcover : range j₁ ∪ range j₂ = univ) {e : K.carrier → Icc (0 : ℝ) 1 × M.carrier}
    (he : Surjective e) (p p' : CollarDiffeo Z W)
    {σ σ' : EuclideanHalfSpace 1 → EuclideanHalfSpace 1}
    {β β' : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1} {T T' : ℝ}
    (h₁ : ∀ c, p (j₁ c) = W.inCollar (β (e c).1, (e c).2))
    (h₂ : ∀ t x, p (j₂ (W.inCollar (t, x))) = W.inCollar (σ t, x))
    (h₃ : ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < T} → p (j₂ w) = w)
    (h₁' : ∀ c, p' (j₁ c) = W.inCollar (β' (e c).1, (e c).2))
    (h₂' : ∀ t x, p' (j₂ (W.inCollar (t, x))) = W.inCollar (σ' t, x))
    (h₃' : ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < T'} → p' (j₂ w) = w) :
    ofDiffeo p' = ofDiffeo p :=
  ofDiffeo_eq_of_forget (Unoriented.BordismB.TwoBordism.Class.ofDiffeo_eq_of_squeezeIn
    (W := W.forget) (Z := Z.forget) (K := K.forget) hcover he p.forget p'.forget h₁ h₂ h₃ h₁'
    h₂' h₃')

/-- **Moving a cylinder across a seam is a slide.**  Let `X` be a gluing of the oriented
bordisms `S` and `S'` by `j₁` and `j₂`, and let `φ` be an isomorphism of `X` onto itself which
squeezes the copy of `S` along its outgoing collar, moves the cylinder which fills the room of
the squeeze of `S'` along its incoming collar into the room of the squeeze of `S`, and undoes
the squeeze of `S'`.  Then the class of the mapping cylinder of `φ` is the class of the cylinder
over `X`. -/
theorem ofDiffeo_seamSlide {S : BordismB M N} {S' : BordismB N P} {X : BordismB M P}
    {j₁ : S.carrier → X.carrier} {j₂ : S'.carrier → X.carrier} (hX : IsGluing S S' X j₁ j₂)
    {δ : ℝ} (hδ : 0 < δ) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ)
    (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (φ : CollarDiffeo X X)
    (h₁ : ∀ w, φ (j₁ w) = j₁ (collarTwist (shrunkCollar S.outCollar δ) Φ w))
    (h₂ : ∀ c : Icc (0 : ℝ) 1 × N.carrier,
      φ (j₂ (shrunkCollar S'.inCollar δ (cylinderChartUp β N.carrier c))) =
        j₁ (shrunkCollar S.outCollar δ (cylinderChartDown β N.carrier c)))
    (h₃ : ∀ w, φ (j₂ (collarTwist (shrunkCollar S'.inCollar δ) Φ w)) = j₂ w) :
    ofDiffeo φ = Class.id X := by
  rw [← ofDiffeo_refl]
  refine ofDiffeo_eq_of_forget (Eq.trans ?_
    (Unoriented.BordismB.TwoBordism.Class.ofDiffeo_refl X.forget).symm)
  exact Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_seamSlide hX.forget hδ Φ hmono
    hΦ0 hβ φ.toDiffeomorph h₁ h₂ h₃ φ.inCollar φ.outCollar

end Class

end TwoBordism

end BordismB

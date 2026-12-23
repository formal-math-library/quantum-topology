/-
Dressed steps commute with the twists.
-/
import Canon.Bridge.Proofs.BarNatan.StepValue
import Canon.Bridge.Proofs.BarNatan.TwistNatural

/-!
# Every dressed step is natural for the twists

The maps of a relabelling, a step and a relabelling each commute with the twists by where two
pairs of colourings differ that agree away from the change, so their composite does.

## Main results

* `Canon.LinkHomology.DressedStep.isTwistNatural`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon

open _root_.Canon.BarNatan

namespace LinkDiagram.IsPieceLabelling

variable {D D' : LinkDiagram} {δ : LinkHomology.MarkedPoint D.toUnorientedDiagram → Bool}
  {δ' : LinkHomology.MarkedPoint D'.toUnorientedDiagram → Bool}

/-- A labelling read after a relabelling is a piece labelling. -/
theorem of_point (M : D.Relabelling D') (hδ : D.IsPieceLabelling δ)
    (h : ∀ p, δ' (M.point p) = δ p) : D'.IsPieceLabelling δ' := by
  constructor
  · intro y
    obtain ⟨x, rfl⟩ : ∃ x, Prod.map M.crossing id x = y :=
      ⟨(M.crossing.symm y.1, y.2), Prod.ext (M.crossing.apply_symm_apply _) rfl⟩
    rw [← M.edge_eq]
    exact (h (.inl (D.edge x))).trans ((hδ.edge x).trans (h (.inl x)).symm)
  · intro y
    obtain ⟨x, rfl⟩ : ∃ x, Prod.map M.crossing id x = y :=
      ⟨(M.crossing.symm y.1, y.2), Prod.ext (M.crossing.apply_symm_apply _) rfl⟩
    exact (h (.inl (D.turn x))).trans ((hδ.turn x).trans (h (.inl x)).symm)

/-- A labelling read before a relabelling is a piece labelling. -/
theorem point (M : D.Relabelling D') (hδ : D'.IsPieceLabelling δ')
    (h : ∀ p, δ' (M.point p) = δ p) : D.IsPieceLabelling δ := by
  constructor
  · intro x
    have e : M.point (.inl (D.edge x)) = .inl (D'.edge (Prod.map M.crossing id x)) :=
      congrArg Sum.inl (M.edge_eq x)
    rw [← h, e, hδ.edge]
    exact h (.inl x)
  · intro x
    exact ((h (.inl (D.turn x))).symm.trans (hδ.turn (Prod.map M.crossing id x))).trans (h (.inl x))

end LinkDiagram.IsPieceLabelling

namespace LinkHomology

/-- **Dressed steps are natural for the twists.** -/
theorem DressedStep.isTwistNatural {D D' : LinkDiagram} (μ : DressedStep D D') :
    μ.IsTwistNatural := by
  rintro hD hD' g c e c' e' hc he hc' he' ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, rfl⟩
    ⟨c₁, c₂, hp, hs, hq⟩ ⟨e₁, e₂, hp', hs', hq'⟩
  have a : ∀ p, (c₁ (μ.pre.point p) ^^ e₁ (μ.pre.point p)) = (c p ^^ e p) := fun p =>
    congrArg₂ _ (hp p) (hp' p)
  have b : ∀ p, (c' (μ.post.point p) ^^ e' (μ.post.point p)) = (c₂ p ^^ e₂ p) := fun p =>
    congrArg₂ _ (hq p) (hq' p)
  have hδ := hc.isPieceLabelling he
  have hδ' := hc'.isPieceLabelling he'
  have hδ₁ : μ.source.IsPieceLabelling fun p => c₁ p ^^ e₁ p :=
    LinkDiagram.IsPieceLabelling.of_point μ.pre hδ a
  have hδ₂ : μ.target.IsPieceLabelling fun p => c₂ p ^^ e₂ p :=
    LinkDiagram.IsPieceLabelling.point μ.post hδ' b
  have k₁ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom hδ hδ₁ hφ
    (show (MovieStep.relabel μ.pre).Compat _ _ from a)
  have k₂ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom hδ₁ hδ₂ hχ
    (MovieStep.Compat.xor hs hs')
  have k₃ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom hδ₂ hδ' hψ
    (show (MovieStep.relabel μ.post).Compat _ _ from b)
  simp only [colourTwist, Functor.map_comp, Category.assoc] at k₁ k₂ k₃ ⊢
  rw [k₃, ← Category.assoc, ← k₁, Category.assoc, ← Category.assoc
    ((toKobUpToSign ℤ).map (twistHom h₁ _ hδ₁)), ← k₂, Category.assoc]

end LinkHomology

end Canon

end

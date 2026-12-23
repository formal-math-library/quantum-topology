/-
Dressed second moves at adjacent bigons.
-/
import Canon.Bridge.Proofs.BarNatan.DressedPartner
import Canon.Bridge.Proofs.BarNatan.OtherBigon
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition

/-!
# Dressed second moves at adjacent bigons

A second move dressed by relabellings and the move at an adjacent bigon, dressed with the
renumbering of its two corners, have maps that differ by the twists by where their colours differ.

## Main definitions

* `Canon.LinkHomology.DressedStep.DiffersByTwists`.

## Main results

* `Canon.LinkHomology.DressedStep.differsByTwists_of_isAdjacent`,
  `differsByTwists_of_isAdjacent_undone`;
* `Canon.LinkHomology.DressedStep.DiffersByTwists.trans`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan

variable {X Y A A' A'' : LinkDiagram}

/-- A left colouring stays one when the colour of a free circle changes. -/
theorem isLeftColouring_xor_circleLabel {c : MarkedPoint A.toUnorientedDiagram → Bool}
    (hc : A.IsLeftColouring c) (k : Fin A.numFreeCircles) :
    A.IsLeftColouring fun p => c p ^^ circleLabel k p :=
  ⟨fun x => by simp [circleLabel_inl, hc.edge x], fun x => by simp [circleLabel_inl, hc.turn x]⟩

/-- Twists compose. -/
theorem colourTwist_trans {hD : (VirtualTangleDiagram.ofLinkDiagram A).IsPlanar}
    {c e f : MarkedPoint A.toUnorientedDiagram → Bool} (hc : A.IsLeftColouring c)
    (he : A.IsLeftColouring e) (hf : A.IsLeftColouring f) :
    colourTwist hD hc he ≫ colourTwist hD he hf = colourTwist hD hc hf := by
  have h' : A.IsPieceLabelling fun p => (c p ^^ e p) ^^ (e p ^^ f p) :=
    ⟨fun x => congrArg₂ _ ((hc.isPieceLabelling he).edge x) ((he.isPieceLabelling hf).edge x),
      fun x => congrArg₂ _ ((hc.isPieceLabelling he).turn x) ((he.isPieceLabelling hf).turn x)⟩
  rw [colourTwist, colourTwist, colourTwist, ← Functor.map_comp,
    twistHom_comp hD (hc.isPieceLabelling he) (he.isPieceLabelling hf) h']
  congr 2
  funext p
  cases c p <;> cases e p <;> cases f p <;> rfl

namespace DressedStep

/-- The maps of two dressed steps differ by the twists by where their colours differ. -/
def DiffersByTwists (μ ν : DressedStep X Y) : Prop :=
  ∀ (hX : (VirtualTangleDiagram.ofLinkDiagram X).IsPlanar)
    (hY : (VirtualTangleDiagram.ofLinkDiagram Y).IsPlanar) (g g' : _) (c e : _) (c' e' : _)
    (hc : X.IsLeftColouring c) (he : X.IsLeftColouring e) (hc' : Y.IsLeftColouring c')
    (he' : Y.IsLeftColouring e'), μ.IsKobMap hX hY g → ν.IsKobMap hX hY g' →
      μ.Compat c c' → ν.Compat e e' →
        g = colourTwist hX hc he ≫ g' ≫ colourTwist hY hc' he'

/-- Differences by twists compose through a step that has a map and compatible colourings. -/
theorem DiffersByTwists.trans {μ ν ξ : DressedStep X Y} (h₁ : μ.DiffersByTwists ν)
    (h₂ : ν.DiffersByTwists ξ)
    (hν : ∀ hX hY c c' g, μ.IsKobMap hX hY g → X.IsLeftColouring c → Y.IsLeftColouring c' →
      μ.Compat c c' → ∃ g' e e', ν.IsKobMap hX hY g' ∧ X.IsLeftColouring e ∧ Y.IsLeftColouring e' ∧
        ν.Compat e e') :
    μ.DiffersByTwists ξ := by
  intro hX hY g g'' c e c' e' hc he hc' he' hg hg'' hcc hee
  obtain ⟨g', m, m', hg', hm, hm', hmm⟩ := hν hX hY c c' g hg hc hc' hcc
  rw [h₁ hX hY g g' c m c' m' hc hm hc' hm' hg hg' hcc hmm,
    h₂ hX hY g' g'' m e m' e' hm he hm' he' hg' hg'' hmm hee]
  simp only [Category.assoc]
  have ht : colourTwist hY hm' he' ≫ colourTwist hY hc' hm' = colourTwist hY hc' he' := by
    simp only [colourTwist, ← Functor.map_comp]
    have h' : Y.IsPieceLabelling fun p => (m' p ^^ e' p) ^^ (c' p ^^ m' p) :=
      ⟨fun x => congrArg₂ _ ((hm'.isPieceLabelling he').edge x) ((hc'.isPieceLabelling hm').edge x),
        fun x => congrArg₂ _ ((hm'.isPieceLabelling he').turn x)
          ((hc'.isPieceLabelling hm').turn x)⟩
    rw [twistHom_comp hY (hm'.isPieceLabelling he') (hc'.isPieceLabelling hm') h']
    congr 2
    funext p
    cases c' p <;> cases e' p <;> cases m' p <;> rfl
  rw [ht, ← Category.assoc, colourTwist_trans hc hm he]

variable {N : ReidemeisterTwoData A A'} {N₂ : ReidemeisterTwoData A A''}
  {R : A''.Relabelling A'} {k : Fin A.numFreeCircles} (H : N.IsAdjacent N₂ R k)

theorem point_inverse (M : A''.Relabelling A') (p : MarkedPoint A''.toUnorientedDiagram) :
    M.inverse.point (M.point p) = p := by
  rcases p with ⟨c, u⟩ | l
  · exact congrArg Sum.inl (Prod.ext (M.crossing.symm_apply_apply c) rfl)
  · exact congrArg Sum.inr (M.circle.symm_apply_apply l)

include H

/-- **A move and the move at an adjacent bigon.** -/
theorem differsByTwists_of_isAdjacent (pre : X.Relabelling A) (post : A'.Relabelling Y)
    (post₂ : A''.Relabelling Y) (hq : ∀ c, post₂.crossing c = post.crossing (R.crossing c))
    (hl : ∀ l, post₂.circle l = post.circle (R.circle l)) :
    DiffersByTwists ⟨A, A', pre, .move (.two N), post⟩ ⟨A, A'', pre, .move (.two N₂), post₂⟩ := by
  intro hX hY g g' c e c' e' hc he hc' he' hg hg' hcc hee
  obtain ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, rfl⟩ := hg
  obtain ⟨_, h₂', φ₂, χ₂, ψ₂, hφ₂, hχ₂, hψ₂, rfl⟩ := hg'
  obtain ⟨c₁, c₂, hp, hs, hr⟩ := hcc
  obtain ⟨e₁, e₂, hp', hs', hr'⟩ := hee
  obtain ⟨ρ, hρ⟩ := exists_isFormalStepMap_relabel ℤ h₂' h₂ R
  have hc₁ := isLeftColouring_of_point pre hc hp
  have he₁ := isLeftColouring_of_point pre he hp'
  have hc₂ : A'.IsLeftColouring c₂ := by
    have := hc'.comp_point post
    rwa [funext hr] at this
  let e₂' : MarkedPoint A'.toUnorientedDiagram → Bool := fun p => e' (post.point p)
  have he₂ : A'.IsLeftColouring e₂' := he'.comp_point post
  have hcomp : ∀ p, post₂.point p = post.point (R.point p) := point_of_comp hq hl
  have hee₂ : (ReidemeisterMove.two N₂).Compat e₁ fun p => e₂' (R.point p) := by
    have : (fun p => e₂' (R.point p)) = e₂ := funext fun p =>
      (congrArg e' (hcomp p).symm).trans (hr' p)
    rw [this]
    exact hs'
  have k₁ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom
    (hc.isPieceLabelling he) (hc₁.isPieceLabelling he₁) hφ
    (show (MovieStep.relabel pre).Compat _ _ from fun p => congrArg₂ _ (hp p) (hp' p))
  have k₃ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom
    (hc₂.isPieceLabelling he₂) (hc'.isPieceLabelling he') hψ
    (show (MovieStep.relabel post).Compat _ _ from fun p => congrArg₂ _ (hr p) rfl)
  have key := H.toKobUpToSign_map h₁ h₂ h₂' hc₁ he₁ hc₂ he₂ hs hee₂ hχ hχ₂ hρ
  have eφ := toKobUpToSign_map_eq (.inl (hφ.nonempty_homotopy hφ₂))
  have eψ := toKobUpToSign_map_eq (.inl ((isFormalStepMap_relabel_comp ℤ h₂' h₂ hY hq hl hρ
    hψ).nonempty_homotopy hψ₂))
  have k₂ : (toKobUpToSign ℤ).map χ = colourTwist h₁ hc₁ he₁ ≫
      ((toKobUpToSign ℤ).map χ₂ ≫ (toKobUpToSign ℤ).map ρ) ≫ colourTwist h₂ hc₂ he₂ := by
    rw [← key, ← Category.assoc, colourTwist_mul_self, Category.id_comp]
  simp only [colourTwist, Functor.map_comp, Category.assoc] at k₁ k₂ k₃ eψ ⊢
  rw [← eψ, ← eφ]
  simp only [Category.assoc]
  rw [k₂]
  simp only [Category.assoc]
  rw [← Category.assoc ((toKobUpToSign ℤ).map φ), k₁, Category.assoc, ← k₃]

/-- **The same moves undone.** -/
theorem differsByTwists_of_isAdjacent_undone (pre : X.Relabelling A') (pre₂ : X.Relabelling A'')
    (post : A.Relabelling Y) (hq : ∀ c, pre.crossing c = R.crossing (pre₂.crossing c))
    (hl : ∀ l, pre.circle l = R.circle (pre₂.circle l)) :
    DiffersByTwists ⟨A', A, pre, .unmove (.two N), post⟩
      ⟨A'', A, pre₂, .unmove (.two N₂), post⟩ := by
  intro hX hY g g' c e c' e' hc he hc' he' hg hg' hcc hee
  obtain ⟨h₂, h₁, φ, χ, ψ, hφ, hχ, hψ, rfl⟩ := hg
  obtain ⟨h₂', _, φ₂, χ₂, ψ₂, hφ₂, hχ₂, hψ₂, rfl⟩ := hg'
  obtain ⟨c₂, c₁, hp, hs, hr⟩ := hcc
  obtain ⟨e₂, e₁, hp', hs', hr'⟩ := hee
  obtain ⟨ρ, hρ⟩ := exists_isFormalStepMap_relabel ℤ h₂' h₂ R
  have hc₂ := isLeftColouring_of_point pre hc hp
  have he₂'' := isLeftColouring_of_point pre₂ he hp'
  have hc₁ : A.IsLeftColouring c₁ := by
    have := hc'.comp_point post
    rwa [funext hr] at this
  have he₁ : A.IsLeftColouring e₁ := by
    have := he'.comp_point post
    rwa [funext hr'] at this
  let e₂' : MarkedPoint A'.toUnorientedDiagram → Bool := fun p => e₂ (R.inverse.point p)
  have he₂ : A'.IsLeftColouring e₂' := he₂''.comp_point R.inverse
  have he₂eq : (fun p => e₂' (R.point p)) = e₂ := funext fun p =>
    congrArg e₂ (point_inverse R p)
  have key := H.toKobUpToSign_map_inverse h₁ h₂ h₂' hc₁ he₁ hc₂ he₂ hs (he₂eq.symm ▸ hs') hχ hχ₂ hρ
  have hcomp : ∀ p, pre.point p = R.point (pre₂.point p) := point_of_comp hq hl
  have k₁ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom
    (hc.isPieceLabelling he) (hc₂.isPieceLabelling he₂) hφ
    (show (MovieStep.relabel pre).Compat _ _ from fun p => congrArg₂ _ (hp p)
      (by rw [hcomp]; exact (congrFun he₂eq _).trans (hp' p)))
  have k₃ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom
    (hc₁.isPieceLabelling he₁) (hc'.isPieceLabelling he') hψ
    (show (MovieStep.relabel post).Compat _ _ from fun p => congrArg₂ _ (hr p) (hr' p))
  have eφ := toKobUpToSign_map_eq (.inl ((isFormalStepMap_relabel_comp ℤ hX h₂' h₂ hq hl hφ₂
    hρ).nonempty_homotopy hφ))
  have eψ := toKobUpToSign_map_eq (.inl (hψ.nonempty_homotopy hψ₂))
  have k₂ : (toKobUpToSign ℤ).map ρ ≫ colourTwist h₂ hc₂ he₂ ≫ (toKobUpToSign ℤ).map χ =
      (toKobUpToSign ℤ).map χ₂ ≫ colourTwist h₁ hc₁ he₁ := key
  have hsq := colourTwist_mul_self (hD := hX) hc he
  simp only [colourTwist, Functor.map_comp, Category.assoc] at k₁ k₂ k₃ eφ hsq ⊢
  rw [← eψ]
  conv_lhs => rw [← Category.id_comp ((toKobUpToSign ℤ).map φ), ← hsq]
  simp only [Category.assoc]
  rw [← Category.assoc _ ((toKobUpToSign ℤ).map φ), ← k₁, Category.assoc, ← eφ, Category.assoc,
    ← Category.assoc _ ((toKobUpToSign ℤ).map χ) _]
  have k₂' := congrArg (· ≫ (toKobUpToSign ℤ).map ψ) k₂
  simp only [Category.assoc] at k₂' ⊢
  rw [k₂', k₃]

end DressedStep

end Canon.LinkHomology

end

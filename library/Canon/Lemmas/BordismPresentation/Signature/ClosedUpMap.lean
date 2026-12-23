/-
A diffeomorphism of bordisms extends to their closed-up 3-manifolds.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.Bordism.TwoSumHGluing

/-!
# Diffeomorphisms of closed-up 3-manifolds

An orientation-preserving diffeomorphism of two bordisms with corners between the surfaces of two
1-morphisms which agrees with the four collars near the boundary extends to the closed-up
3-manifolds by the identity on the four other pieces.  If it turns the two sides by
diffeomorphisms which extend to the cylinders over the bounding surfaces, it extends by these.

## Main results

* `BordismB.CSig.IsClosedUpBordism.exists_diffeomorph`.
* `BordismB.CSig.IsClosedUpBordism.exists_diffeomorph_of_sides`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)

variable {A B : Obj} {f g : Hom A B}

/-- An orientation-preserving diffeomorphism of bordisms which agrees with the collars of the
source and the target, and turns the two sides by diffeomorphisms of their parameters which
extend to the cylinders over the bounding surfaces, extends to closed-up 3-manifolds by these
maps of the cylinders and by the identity on the two bounding 3-manifolds. -/
theorem IsClosedUpBordism.exists_diffeomorph_of_sides {X X' : TwoBordism f.bordism g.bordism}
    {C C' : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier}
    {iS' : f.bounding.carrier → C'.carrier}
    {iIn' : (TwoBordism.cylinder A.bounding).carrier → C'.carrier} {iX' : X'.carrier → C'.carrier}
    {iOut' : (TwoBordism.cylinder B.bounding.reverse).carrier → C'.carrier}
    {iT' : g.bounding.carrier → C'.carrier}
    (h : IsClosedUpBordism X C iS iIn iX iOut iT)
    (h' : IsClosedUpBordism X' C' iS' iIn' iX' iOut' iT')
    (ψ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ X'.carrier)
    (hψ : X.orientation.Preserves X'.orientation ψ)
    (ΦA : (TwoBordism.cylinder A.bounding).carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ (TwoBordism.cylinder A.bounding).carrier)
    (hΦA : (TwoBordism.cylinder A.bounding).orientation.Preserves
      (TwoBordism.cylinder A.bounding).orientation ΦA)
    (ΦB : (TwoBordism.cylinder B.bounding.reverse).carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ (TwoBordism.cylinder B.bounding.reverse).carrier)
    (hΦB : (TwoBordism.cylinder B.bounding.reverse).orientation.Preserves
      (TwoBordism.cylinder B.bounding.reverse).orientation ΦB)
    (eA : (BordismB.cylinder A.manifold).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
      (BordismB.cylinder A.manifold).carrier)
    (eB : (BordismB.cylinder B.manifold).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
      (BordismB.cylinder B.manifold).carrier)
    {ε : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
      ψ (X.sourceCollar p) = X'.sourceCollar p)
    (htgt : ∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
      ψ (X.targetCollar p) = X'.targetCollar p)
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
      ψ (X.inCollar p) = X'.inCollar (p.1, eA p.2))
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
      ψ (X.outCollar p) = X'.outCollar (p.1, eB p.2))
    (hAin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
      ΦA ((TwoBordism.cylinder A.bounding).outCollar p) =
        (TwoBordism.cylinder A.bounding).outCollar (p.1, eA p.2))
    (hBin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
      ΦB ((TwoBordism.cylinder B.bounding.reverse).inCollar p) =
        (TwoBordism.cylinder B.bounding.reverse).inCollar (p.1, eB p.2))
    (hAend : ∀ p : EuclideanHalfSpace 1 × A.bounding.carrier, p.1.1 0 < ε →
      ΦA ((TwoBordism.cylinder A.bounding).sourceCollar p) =
          (TwoBordism.cylinder A.bounding).sourceCollar p ∧
        ΦA ((TwoBordism.cylinder A.bounding).targetCollar p) =
          (TwoBordism.cylinder A.bounding).targetCollar p)
    (hBend : ∀ p : EuclideanHalfSpace 1 × B.bounding.reverse.carrier, p.1.1 0 < ε →
      ΦB ((TwoBordism.cylinder B.bounding.reverse).sourceCollar p) =
          (TwoBordism.cylinder B.bounding.reverse).sourceCollar p ∧
        ΦB ((TwoBordism.cylinder B.bounding.reverse).targetCollar p) =
          (TwoBordism.cylinder B.bounding.reverse).targetCollar p) :
    ∃ φ : C.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ C'.carrier,
      C.orientation.Preserves C'.orientation φ ∧ (∀ p, φ (iX p) = iX' (ψ p)) ∧
        (∀ p, φ (iS p) = iS' p) ∧ (∀ p, φ (iIn p) = iIn' (ΦA p)) ∧
        (∀ p, φ (iOut p) = iOut' (ΦB p)) ∧ ∀ p, φ (iT p) = iT' p := by
  obtain ⟨G, G₂, P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨hPA, hPB, hP, -, ⟨o₁, ho₁, hPo⟩, ⟨s₁, hs₁, hPs⟩, ⟨t₁, ht₁, hPt⟩⟩,
    ⟨hQA, hQB, hQ, -, -, ⟨s₂, hs₂, hQs⟩, ⟨t₂, ht₂, hQt⟩⟩,
    ⟨hcI, hcS, hdI, hdS⟩, ⟨hR, -, ⟨t₃, ht₃, hRt⟩, -⟩, hC, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨G', G₂', P', Q', R', a₁', a₂', b₁', b₂', c', d', j₁', j₂', k₁', k₂', l₁', l₂', n',
    ⟨-, -, hP', -, ⟨o₁', ho₁', hPo'⟩, ⟨s₁', hs₁', hPs'⟩, ⟨t₁', ht₁', hPt'⟩⟩,
    ⟨-, -, hQ', -, -, ⟨s₂', hs₂', hQs'⟩, ⟨t₂', ht₂', hQt'⟩⟩,
    ⟨hcI', hcS', hdI', hdS'⟩, ⟨hR', -, ⟨t₃', ht₃', hRt'⟩, -⟩, hC', rfl, rfl, rfl, rfl⟩ := h'
  -- a common width of the collars
  obtain ⟨δ, hδ, d₀, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, d₁₁, d₁₂⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ o₁ ∧ δ ≤ s₁ ∧ δ ≤ t₁ ∧ δ ≤ s₂ ∧ δ ≤ t₂ ∧ δ ≤ t₃ ∧
        δ ≤ o₁' ∧ δ ≤ s₁' ∧ δ ≤ t₁' ∧ δ ≤ s₂' ∧ δ ≤ t₂' ∧ δ ≤ t₃' := by
    have h₁ : 0 < min (min (min ε o₁) (min s₁ t₁)) (min (min s₂ t₂) t₃) := by
      simp only [lt_min_iff]
      exact ⟨⟨⟨hε, ho₁⟩, hs₁, ht₁⟩, ⟨hs₂, ht₂⟩, ht₃⟩
    have h₂ : 0 < min (min o₁' (min s₁' t₁')) (min (min s₂' t₂') t₃') := by
      simp only [lt_min_iff]
      exact ⟨⟨ho₁', hs₁', ht₁'⟩, ⟨hs₂', ht₂'⟩, ht₃'⟩
    refine ⟨_, lt_min h₁ h₂, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  -- the cylinder over the bounding surface of the first object glued to the bordisms
  obtain ⟨ΦP, hΦP, hP₁, hP₂⟩ := IsSeamGluing.exists_diffeomorph hP
    (IsSeamGluing.comp_of_collar_eq (hP'.comp_diffeomorph eA) ΦA ψ hΦA hψ hε hAin hin)
    (TwoBordism.cylinder A.bounding).injective_outCollar
  have hPoΦ : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < δ →
      ΦP (P.outCollar p) = P'.outCollar (p.1, eB p.2) := fun p hp => by
    rw [← hPo p (hp.trans_le d₁), hP₂, comp_apply, hout p (hp.trans_le d₀),
      hPo' (p.1, eB p.2) (hp.trans_le d₇)]
  -- the bordisms between the closed-up surfaces
  obtain ⟨ΦQ, hΦQ, hQ₁, hQ₂⟩ := IsSeamGluing.exists_diffeomorph hQ
    (IsSeamGluing.comp_of_collar_eq (hQ'.comp_diffeomorph eB) ΦP ΦB hΦP hΦB hδ hPoΦ
      fun p hp => hBin p (hp.trans_le d₀))
    P.injective_outCollar
  have hQsΦ : ∀ p : EuclideanHalfSpace 1 × f.closed.carrier, p.1.1 0 < δ →
      ΦQ (Q.sourceCollar p) = Q'.sourceCollar p := by
    rintro ⟨t, q⟩ ht
    rcases hQA.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases hPA.exists_eq w with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← (hQs t (ht.trans_le d₄)).1, hQ₁, comp_apply,
          ← (hPs t (ht.trans_le d₂)).1, hP₁, comp_apply, (hAend (t, u) (ht.trans_le d₀)).1,
          (hPs' t (ht.trans_le d₈)).1, (hQs' t (ht.trans_le d₁₀)).1]
        exact congrArg (fun r => Q'.sourceCollar (t, r))
          ((congrFun hcI' u).trans (congrFun hcI u).symm)
      · rw [← (hQs t (ht.trans_le d₄)).1, hQ₁, comp_apply,
          ← (hPs t (ht.trans_le d₂)).2, hP₂, comp_apply, hsrc (t, u) (ht.trans_le d₀),
          (hPs' t (ht.trans_le d₈)).2, (hQs' t (ht.trans_le d₁₀)).1]
        exact congrArg (fun r => Q'.sourceCollar (t, r))
          ((congrFun hcS' u).trans (congrFun hcS u).symm)
    · rw [← (hQs t (ht.trans_le d₄)).2, hQ₂, comp_apply, (hBend (t, w) (ht.trans_le d₀)).1,
        (hQs' t (ht.trans_le d₁₀)).2]
  have hQtΦ : ∀ p : EuclideanHalfSpace 1 × g.closed.carrier, p.1.1 0 < δ →
      ΦQ (Q.targetCollar p) = Q'.targetCollar p := by
    rintro ⟨t, q⟩ ht
    rcases hQB.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases hPB.exists_eq w with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← (hQt t (ht.trans_le d₅)).1, hQ₁, comp_apply,
          ← (hPt t (ht.trans_le d₃)).1, hP₁, comp_apply, (hAend (t, u) (ht.trans_le d₀)).2,
          (hPt' t (ht.trans_le d₉)).1, (hQt' t (ht.trans_le d₁₁)).1]
        exact congrArg (fun r => Q'.targetCollar (t, r))
          ((congrFun hdI' u).trans (congrFun hdI u).symm)
      · rw [← (hQt t (ht.trans_le d₅)).1, hQ₁, comp_apply,
          ← (hPt t (ht.trans_le d₃)).2, hP₂, comp_apply, htgt (t, u) (ht.trans_le d₀),
          (hPt' t (ht.trans_le d₉)).2, (hQt' t (ht.trans_le d₁₁)).1]
        exact congrArg (fun r => Q'.targetCollar (t, r))
          ((congrFun hdS' u).trans (congrFun hdS u).symm)
    · rw [← (hQt t (ht.trans_le d₅)).2, hQ₂, comp_apply, (hBend (t, w) (ht.trans_le d₀)).2,
        (hQt' t (ht.trans_le d₁₁)).2]
  -- with the bounding manifold of the source
  obtain ⟨ΦR, hΦR, hR₁, hR₂⟩ := IsSeamGluing.exists_diffeomorph hR
    (IsSeamGluing.comp_of_collar_eq hR'
      (Diffeomorph.refl ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) f.bounding.carrier ∞) ΦQ
      (Manifold.Orientation.preserves_diffeomorph_refl _) hΦQ hδ (fun _ _ => rfl) hQsΦ)
    f.bounding.injective_targetCollar
  have hRtΦ : ∀ p : EuclideanHalfSpace 1 × g.closed.carrier, p.1.1 0 < δ →
      ΦR (R.targetCollar p) = R'.targetCollar p := fun p hp => by
    rw [← hRt p (hp.trans_le d₆), hR₂, comp_apply, hQtΦ p hp, hRt' p (hp.trans_le d₁₂)]
  -- with the bounding manifold of the target
  obtain ⟨φ, hφ, hC₁, hC₂⟩ := IsSeamGluing.exists_diffeomorph hC
    (IsSeamGluing.comp_of_collar_eq hC' ΦR
      (Diffeomorph.refl ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) g.bounding.carrier ∞) hΦR
      (Manifold.Orientation.preserves_diffeomorph_refl _) hδ hRtΦ fun _ _ => rfl)
    R.injective_targetCollar
  refine ⟨φ, hφ, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · simp only [comp_apply, hC₁, hR₂, hQ₁, hP₂]
  · simp only [comp_apply, hC₁, hR₁, Diffeomorph.coe_refl, id]
  · simp only [comp_apply, hC₁, hR₂, hQ₁, hP₁]
  · simp only [comp_apply, hC₁, hR₂, hQ₂]
  · simp only [comp_apply, hC₂, Diffeomorph.coe_refl, id]

/-- An orientation-preserving diffeomorphism of bordisms which respects the four collars extends
to closed-up 3-manifolds, as the identity on the pieces added in closing up. -/
theorem IsClosedUpBordism.exists_diffeomorph {X X' : TwoBordism f.bordism g.bordism}
    {C C' : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier}
    {iS' : f.bounding.carrier → C'.carrier}
    {iIn' : (TwoBordism.cylinder A.bounding).carrier → C'.carrier} {iX' : X'.carrier → C'.carrier}
    {iOut' : (TwoBordism.cylinder B.bounding.reverse).carrier → C'.carrier}
    {iT' : g.bounding.carrier → C'.carrier}
    (h : IsClosedUpBordism X C iS iIn iX iOut iT)
    (h' : IsClosedUpBordism X' C' iS' iIn' iX' iOut' iT')
    (ψ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ X'.carrier)
    (hψ : X.orientation.Preserves X'.orientation ψ) {ε : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
      ψ (X.sourceCollar p) = X'.sourceCollar p)
    (htgt : ∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
      ψ (X.targetCollar p) = X'.targetCollar p)
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
      ψ (X.inCollar p) = X'.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
      ψ (X.outCollar p) = X'.outCollar p) :
    ∃ φ : C.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ C'.carrier,
      C.orientation.Preserves C'.orientation φ ∧ (∀ p, φ (iX p) = iX' (ψ p)) ∧
        (∀ p, φ (iS p) = iS' p) ∧ (∀ p, φ (iIn p) = iIn' p) ∧ (∀ p, φ (iOut p) = iOut' p) ∧
        ∀ p, φ (iT p) = iT' p := by
  exact h.exists_diffeomorph_of_sides h' ψ hψ (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (Diffeomorph.refl _ _ _)
    (Diffeomorph.refl _ _ _) hε hsrc htgt hin hout (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => ⟨rfl, rfl⟩

end BordismB.CSig

end

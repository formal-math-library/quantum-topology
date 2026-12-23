/-
The map of a third move from rows and columns of entries.
-/
import Canon.Bridge.Proofs.BarNatan.ActEquation
import Canon.Bridge.Proofs.BarNatan.DressedEquations
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepUniqueness
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorLinks

/-!
# The equations of a third move between records

A chain map between records has, on the codes, the map of a dressed third move as soon as its
entries carry, up to one sign, rows that read as the links of the inclusion of the move to rows
that read as those of its other inclusion; in the second configuration, columns for the two
projections.

## Main definitions and results

* `Canon.LinkHomology.pulledLink`, `pulledSign`, `mirrorSign`: links between renamed states and
  the signs of their entries;
* `BarNatan.OrientedTangleDiagram.isKobMap_three_of_rows`;
* `BarNatan.OrientedTangleDiagram.isKobMap_mirrorThree_of_columns`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan

variable {D D₁ D₂ D' : LinkDiagram}

/-- Links between renamed states, the state after them given by an equation. -/
theorem relabelEntry_comp_linkEntry_comp_relabelEntry_of_eq
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar)
    (h₂ : (VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (M : D.Relabelling D₁) (N : D₂.Relabelling D') (B : Finset (Fin D.numCrossings))
    (A : Finset (Fin D₂.numCrossings)) {A' : Finset (Fin D'.numCrossings)}
    (hA : A' = A.image N.crossing)
    (l : Option (MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop)) :
    MovieStep.relabelEntry ℤ hD h₁ M B (B.image M.crossing) ≫
        linkEntry ℤ h₁ h₂ (B.image M.crossing) A l ≫
        MovieStep.relabelEntry ℤ h₂ hD' N A A' =
      ((-1) ^ (inversionsOn M.crossing B + inversionsOn N.crossing A) : ℤ) •
        linkEntry ℤ hD hD' B A'
          (l.map fun R p q => ∃ q₀, R (M.point p) q₀ ∧ q = N.point q₀) := by
  subst hA
  exact relabelEntry_comp_linkEntry_comp_relabelEntry hD h₁ h₂ hD' M N B A l

/-- A state renamed back is the state. -/
theorem image_inverse_image (M : D.Relabelling D₁) (B : Finset (Fin D.numCrossings)) :
    (B.image M.crossing).image M.inverse.crossing = B := by
  simp [Finset.image_image, Function.comp_def]

/-- A state renamed forth again is the state. -/
theorem image_image_inverse (M : D.Relabelling D₁) (B : Finset (Fin D₁.numCrossings)) :
    (B.image M.inverse.crossing).image M.crossing = B := by
  simp [Finset.image_image, Function.comp_def]

/-- The sign of an entry between mirror images turned upside down. -/
def mirrorSign {E E' : LinkDiagram} (B : Finset (Fin E.numCrossings))
    (J : Finset (Fin E'.numCrossings)) : ℤ :=
  (-1) ^ ((∑ c ∈ Bᶜ, (c : ℕ)) + ∑ c ∈ Jᶜ, (c : ℕ))

/-- An entry of links between mirror images between renamed states. -/
theorem relabelEntry_comp_mirrorEntry_comp_relabelEntry
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar)
    (h₂ : (VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (M : D.Relabelling D₁) (N : D₂.Relabelling D') (B : Finset (Fin D.numCrossings))
    (A : Finset (Fin D₂.numCrossings)) {A' : Finset (Fin D'.numCrossings)}
    (hA : A' = A.image N.crossing)
    (l : Option (MarkedPoint D₂.mirror.toUnorientedDiagram →
      MarkedPoint D₁.mirror.toUnorientedDiagram → Prop)) :
    MovieStep.relabelEntry ℤ hD h₁ M B (B.image M.crossing) ≫
        mirrorEntry ℤ h₁ h₂ (B.image M.crossing) A l ≫
        MovieStep.relabelEntry ℤ h₂ hD' N A A' =
      (mirrorSign (B.image M.crossing) A *
          (-1) ^ (inversionsOn M.crossing B + inversionsOn N.crossing A) : ℤ) •
        linkEntry ℤ hD hD' B A'
          (((mirrorLinks l).map flip).map fun R p q => ∃ q₀, R (M.point p) q₀ ∧ q =
              N.point q₀) := by
  rw [mirrorEntry_eq_smul, Linear.smul_comp, Linear.comp_smul,
    relabelEntry_comp_linkEntry_comp_relabelEntry_of_eq hD h₁ h₂ hD' M N B A hA, smul_smul]
  rfl

/-- Links pulled back along two relabellings. -/
def pulledLink (M : D.Relabelling D₁) (N : D₂.Relabelling D')
    (l : Option (MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop)) :
    Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop) :=
  l.map fun R p q => ∃ q₀, R (M.point p) q₀ ∧ q = N.point q₀

/-- The sign of renaming a state forth and another back. -/
def pulledSign (M : D.Relabelling D₁) (N : D₂.Relabelling D') (B : Finset (Fin D.numCrossings))
    (A : Finset (Fin D₂.numCrossings)) : ℤ :=
  (-1) ^ (inversionsOn M.crossing B + inversionsOn N.crossing A)

end Canon.LinkHomology

namespace BarNatan.OrientedTangleDiagram

open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology

variable {X Y : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar)
  (hY : Y.linkTangle.IsPlanar) {so : LinearOrder X.State} {so' : LinearOrder Y.State}
  (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
  (hm : IsChainMap X Y m) {S S' : Canon.LinkDiagram} (pre : X.linkCode.Relabelling S)
  (post : S'.Relabelling Y.linkCode)
  (h₁ : (Canon.VirtualTangleDiagram.ofLinkDiagram S).IsPlanar)
  (h₂ : (Canon.VirtualTangleDiagram.ofLinkDiagram S').IsPlanar) (σ : ℤˣ)

include h₁ h₂ in
/-- **The map of a third move from rows.** -/
theorem isKobMap_three_of_rows (M : ReidemeisterThreeData S S')
    (hrow : ∀ a : X.State, M.InSummand ((X.stateSet a).image pre.crossing) →
      ∃ (e : ℤ) (R : ∀ u : X.State, Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X.smoothing u)),
        (∀ u, pulledSign pre pre.inverse (X.stateSet a) ((X.stateSet u).image pre.crossing) •
            linkEntry ℤ hX hX (X.stateSet a) (X.stateSet u) (pulledLink pre pre.inverse
              (M.leftLink ((X.stateSet a).image pre.crossing)
                ((X.stateSet u).image pre.crossing))) = e • codeEntry hX hX (R u)) ∧
        ∀ b, ((Y.stateSet b).card : ℤ) - Y.linkTangle.numNegative =
            (X.stateSet a).card - X.linkTangle.numNegative →
          e • codeEntry hX hY (∑ u, R u ≫ m u b) =
            ((σ : ℤ) * pulledSign pre post (X.stateSet a)
                ((Y.stateSet b).image post.inverse.crossing)) •
              linkEntry ℤ hX hY (X.stateSet a) (Y.stateSet b) (pulledLink pre post
                (M.rightLink ((X.stateSet a).image pre.crossing)
                  ((Y.stateSet b).image post.inverse.crossing)))) :
    (⟨S, S', pre, .move (.three M), post⟩ : DressedStep X.linkCode Y.linkCode).IsKobMap hX hY
      ((toKobUpToSign ℤ).map (codeMap hX hY so so' (bracketMap X Y so so' m hm))) := by
  classical
  refine DressedStep.isKobMap_three pre post h₁ h₂ σ _ M fun r B B' hB => ?_
  obtain ⟨A, hA⟩ := B
  obtain ⟨A', hA'⟩ := B'
  obtain ⟨a, rfl⟩ : ∃ a, X.stateSet a = A := X.stateEquiv.surjective A
  obtain ⟨b, rfl⟩ : ∃ b, Y.stateSet b = A' := Y.stateEquiv.surjective A'
  obtain ⟨e, R, hR, hb⟩ := hrow a hB
  let F := fun U : Finset (Fin X.numCrossings) =>
    pulledSign pre pre.inverse (X.stateSet a) (U.image pre.crossing) •
      linkEntry ℤ hX hX (X.stateSet a) U (pulledLink pre pre.inverse
        (M.leftLink ((X.stateSet a).image pre.crossing) (U.image pre.crossing)))
  have hF : ∀ U : X.linkTangle.Layer r,
      MovieStep.relabelEntry ℤ hX h₁ pre (X.stateSet a) ((X.stateSet a).image pre.crossing) ≫
        linkEntry ℤ h₁ h₁ ((X.stateSet a).image pre.crossing) (U.1.image pre.crossing)
          (M.leftLink ((X.stateSet a).image pre.crossing) (U.1.image pre.crossing)) ≫
        MovieStep.relabelEntry ℤ h₁ hX pre.inverse (U.1.image pre.crossing) U.1 = F U.1 := fun U =>
    relabelEntry_comp_linkEntry_comp_relabelEntry_of_eq hX h₁ h₁ hX pre pre.inverse _ _
      (image_inverse_image pre U.1).symm _
  have hF0 : ∀ t, (¬ ∃ U : X.linkTangle.Layer r, U.1 = X.stateSet t) →
      F (X.stateSet t) = 0 := fun t ht => by
    cases hl : M.leftLink ((X.stateSet a).image pre.crossing) ((X.stateSet t).image pre.crossing)
    · show _ • linkEntry ℤ hX hX _ _ (pulledLink _ _ _) = 0
      rw [hl]
      exact smul_zero _
    · refine absurd ⟨⟨X.stateSet t, ?_⟩, rfl⟩ ht
      have h := (M.card_eq_of_link hB).1 _ (hl.trans_ne (Option.some_ne_none _))
      rw [Finset.card_image_of_injective _ pre.crossing.injective,
        Finset.card_image_of_injective _ pre.crossing.injective] at h
      rw [h]
      exact hA
  have hright := relabelEntry_comp_linkEntry_comp_relabelEntry_of_eq hX h₁ h₂ hY pre post
    (X.stateSet a) ((Y.stateSet b).image post.inverse.crossing)
    (image_image_inverse post (Y.stateSet b)).symm
    (M.rightLink ((X.stateSet a).image pre.crossing) ((Y.stateSet b).image post.inverse.crossing))
  refine Eq.trans ?_ (((hb b (hA'.trans hA.symm)).trans (mul_smul _ _ _)).trans
    (congrArg ((σ : ℤ) • ·) hright.symm))
  refine Eq.trans ?_ (sum_comp_chainEntry_codeMap hX hX hY m so so' hm r a e R F hR hF0 b hA')
  refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun U _ => ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) (hF U))
  simp only [Category.assoc]
  rfl

include h₁ h₂ in
/-- **The map of a third move of the second configuration from columns.** -/
theorem isKobMap_mirrorThree_of_columns (M : ReidemeisterThreeData S.mirror S'.mirror)
    (hcol : ∀ c : X.State,
      M.InSummand (((X.stateSet c).image pre.crossing)ᶜ : Finset (Fin S.numCrossings)) →
      ∃ (e : ℤ) (C : ∀ u : Y.State, Cob3l.of (Y.smoothing u) ⟶ Cob3l.of (X.smoothing c)),
        (∀ u, (mirrorSign ((Y.stateSet u).image post.inverse.crossing)
              ((X.stateSet c).image pre.crossing) *
              pulledSign post.inverse pre.inverse (Y.stateSet u)
                ((X.stateSet c).image pre.crossing)) •
            linkEntry ℤ hY hX (Y.stateSet u) (X.stateSet c) (pulledLink post.inverse pre.inverse
              ((mirrorLinks (M.rightLink
                (((X.stateSet c).image pre.crossing)ᶜ : Finset (Fin S.numCrossings))
                (((Y.stateSet u).image post.inverse.crossing)ᶜ :
                  Finset (Fin S'.numCrossings)))).map flip)) = e • codeEntry hY hX (C u)) ∧
        ∀ b, ((X.stateSet b).card : ℤ) - X.linkTangle.numNegative =
            (X.stateSet c).card - X.linkTangle.numNegative →
          e • codeEntry hX hX (∑ u, m b u ≫ C u) =
            ((σ : ℤ) * (mirrorSign ((X.stateSet b).image pre.crossing)
                ((X.stateSet c).image pre.crossing) *
              pulledSign pre pre.inverse (X.stateSet b) ((X.stateSet c).image pre.crossing))) •
              linkEntry ℤ hX hX (X.stateSet b) (X.stateSet c) (pulledLink pre pre.inverse
                ((mirrorLinks (M.leftLink
                  (((X.stateSet c).image pre.crossing)ᶜ : Finset (Fin S.numCrossings))
                  (((X.stateSet b).image pre.crossing)ᶜ :
                    Finset (Fin S.numCrossings)))).map flip))) :
    (⟨S, S', pre, .move (.mirrorThree M), post⟩ : DressedStep X.linkCode Y.linkCode).IsKobMap hX hY
      ((toKobUpToSign ℤ).map (codeMap hX hY so so' (bracketMap X Y so so' m hm))) := by
  classical
  refine DressedStep.isKobMap_mirrorThree pre post h₁ h₂ σ _ M fun r B C' hC => ?_
  obtain ⟨A, hA⟩ := B
  obtain ⟨A', hA'⟩ := C'
  obtain ⟨b, rfl⟩ : ∃ b, X.stateSet b = A := X.stateEquiv.surjective A
  obtain ⟨c, rfl⟩ : ∃ c, X.stateSet c = A' := X.stateEquiv.surjective A'
  obtain ⟨e, C, hR, hb⟩ := hcol c hC
  let F := fun U : Finset (Fin Y.numCrossings) =>
    (mirrorSign (U.image post.inverse.crossing) ((X.stateSet c).image pre.crossing) *
        pulledSign post.inverse pre.inverse U ((X.stateSet c).image pre.crossing)) •
      linkEntry ℤ hY hX U (X.stateSet c) (pulledLink post.inverse pre.inverse
        ((mirrorLinks (M.rightLink
          (((X.stateSet c).image pre.crossing)ᶜ : Finset (Fin S.numCrossings))
          ((U.image post.inverse.crossing)ᶜ : Finset (Fin S'.numCrossings)))).map flip))
  have hF : ∀ U : Y.linkTangle.Layer r,
      MovieStep.relabelEntry ℤ hY h₂ post.inverse U.1 (U.1.image post.inverse.crossing) ≫
        mirrorEntry ℤ h₂ h₁ (U.1.image post.inverse.crossing) ((X.stateSet c).image pre.crossing)
          (M.rightLink (((X.stateSet c).image pre.crossing)ᶜ : Finset (Fin S.numCrossings))
            ((U.1.image post.inverse.crossing)ᶜ : Finset (Fin S'.numCrossings))) ≫
        MovieStep.relabelEntry ℤ h₁ hX pre.inverse ((X.stateSet c).image pre.crossing)
          (X.stateSet c) = F U.1 := fun U =>
    relabelEntry_comp_mirrorEntry_comp_relabelEntry hY h₂ h₁ hX post.inverse pre.inverse _ _
      (image_inverse_image pre (X.stateSet c)).symm _
  have hF0 : ∀ t, (¬ ∃ U : Y.linkTangle.Layer r, U.1 = Y.stateSet t) →
      F (Y.stateSet t) = 0 := fun t ht => by
    cases hl : M.rightLink (((X.stateSet c).image pre.crossing)ᶜ : Finset (Fin S.numCrossings))
      (((Y.stateSet t).image post.inverse.crossing)ᶜ : Finset (Fin S'.numCrossings))
    · show _ • linkEntry ℤ hY hX _ _ (pulledLink _ _ _) = 0
      erw [hl]
      exact smul_zero _
    · refine absurd ⟨⟨Y.stateSet t, ?_⟩, rfl⟩ ht
      have h := (M.card_eq_of_link hC).2 _ (hl.trans_ne (Option.some_ne_none _))
      have card_eq : ∀ {i j : ℕ}, Fin i ≃ Fin j → i = j := fun e =>
        (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))
      have e₁ : S'.numCrossings = Y.numCrossings := card_eq post.crossing
      have e₂ : S.numCrossings = X.numCrossings := card_eq pre.crossing.symm
      have hn : Y.numCrossings = X.numCrossings :=
        e₁.symm.trans (M.numCrossings_eq.symm.trans e₂)
      have hneg : Y.linkTangle.numNegative = X.linkTangle.numNegative :=
        (numNegative_eq_of_relabelling post.inverse).symm.trans
          ((M.numNegative_eq_mirror).trans (numNegative_eq_of_relabelling pre))
      erw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin,
        Finset.card_image_of_injective _ post.inverse.crossing.injective,
        Finset.card_image_of_injective _ pre.crossing.injective] at h
      have hc := Finset.card_le_univ (X.stateSet c)
      have hu := Finset.card_le_univ (Y.stateSet t)
      rw [Fintype.card_fin] at hc hu
      show ((Y.stateSet t).card : ℤ) - Y.linkTangle.numNegative = r
      have hA'' : ((X.stateSet c).card : ℤ) - X.linkTangle.numNegative = r := hA'
      have hm₁ : S.mirror.numCrossings = S.numCrossings := rfl
      have hm₂ : S'.mirror.numCrossings = S'.numCrossings := rfl
      change _ = _ at h
      simp only [layerState] at h
      omega
  have hleft := relabelEntry_comp_mirrorEntry_comp_relabelEntry hX h₁ h₁ hX pre pre.inverse
    (X.stateSet b) ((X.stateSet c).image pre.crossing)
    (image_inverse_image pre (X.stateSet c)).symm
    (M.leftLink (((X.stateSet c).image pre.crossing)ᶜ : Finset (Fin S.numCrossings))
      (((X.stateSet b).image pre.crossing)ᶜ : Finset (Fin S.numCrossings)))
  refine Eq.trans ?_ (((hb b (hA.trans hA'.symm)).trans (mul_smul _ _ _)).trans
    (congrArg ((σ : ℤ) • ·) hleft.symm))
  refine Eq.trans ?_ (sum_chainEntry_codeMap_comp hX hX hY m so so' hm r c e C F hR hF0 b hA)
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun U _ => ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hF U))
  simp only [Category.assoc]
  rfl

end BarNatan.OrientedTangleDiagram

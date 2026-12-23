/-
The map of a dressed step from a condition on its conjugate.
-/
import Canon.Bridge.Proofs.BarNatan.DressedEntries
import Canon.Bridge.Proofs.BarNatan.MoveReading
import Canon.Bridge.Proofs.BarNatan.TwistNatural
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack

/-!
# Dressed steps with conditions on their maps

The formal map of a third move is known only by an equation.  A chain map between the codes is
that of a dressed step as soon as its conjugate by the two relabellings, with a sign of one's
choice, satisfies the condition of the step.

## Main results

* `Canon.LinkHomology.DressedStep.isKobMap_of_conjugate`: the criterion;
* `Canon.LinkHomology.DressedStep.isKobMap_three`, `isKobMap_mirrorThree`: the equations of a
  third move, read between the codes;
* `Canon.LinkHomology.relabelEntry_comp_linkEntry_comp_relabelEntry`: links between renamed
  states.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology

open _root_.Canon.BarNatan CategoryTheory

variable {D D₁ D₂ D' : LinkDiagram}

/-- Links between two states, seen from the states that are renamed to them. -/
theorem relabelEntry_comp_linkEntry_comp_relabelEntry
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar)
    (h₂ : (VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (M : D.Relabelling D₁) (N : D₂.Relabelling D') (B : Finset (Fin D.numCrossings))
    (A : Finset (Fin D₂.numCrossings))
    (l : Option (MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop)) :
    MovieStep.relabelEntry ℤ hD h₁ M B (B.image M.crossing) ≫
        linkEntry ℤ h₁ h₂ (B.image M.crossing) A l ≫
        MovieStep.relabelEntry ℤ h₂ hD' N A (A.image N.crossing) =
      ((-1) ^ (inversionsOn M.crossing B + inversionsOn N.crossing A) : ℤ) •
        linkEntry ℤ hD hD' B (A.image N.crossing)
          (l.map fun R p q => ∃ q₀, R (M.point p) q₀ ∧ q = N.point q₀) := by
  classical
  rw [MovieStep.relabelEntry_image, MovieStep.relabelEntry_image]
  cases l with
  | none =>
    simp only [linkEntry, Option.elim_none, Option.map_none]
    exact (congrArg (_ ≫ ·) Limits.zero_comp).trans (Limits.comp_zero.trans (smul_zero _).symm)
  | some R =>
    simp only [linkEntry, Option.elim_some, Option.map_some]
    rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, ← pow_add,
      pointSurface_comp_relabel, relabel_comp_pointSurface, Finset.image_empty]

namespace DressedStep

/-- A chain map between the codes is the map of a dressed step when its conjugate by the
relabellings, with a sign, satisfies the condition of the step. -/
theorem isKobMap_of_conjugate (μ : DressedStep D D')
    {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
    (h₁ : (VirtualTangleDiagram.ofLinkDiagram μ.source).IsPlanar)
    (h₂ : (VirtualTangleDiagram.ofLinkDiagram μ.target).IsPlanar) (σ : ℤˣ)
    (g : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')
    (hstep : ∀ χ,
      (∀ r (B₁ : (VirtualTangleDiagram.ofLinkDiagram μ.source).Layer r)
          (B₂ : (VirtualTangleDiagram.ofLinkDiagram μ.target).Layer r)
          (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
          (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r),
        layerState B = (layerState B₁).image μ.pre.inverse.crossing →
        layerState B' = (layerState B₂).image μ.post.crossing →
        chainEntry ℤ h₁ h₂ χ r B₁ B₂ =
          (σ : ℤ) • (MovieStep.relabelEntry ℤ h₁ hD μ.pre.inverse (layerState B₁) (layerState B) ≫
            chainEntry ℤ hD hD' g r B B' ≫
            MovieStep.relabelEntry ℤ hD' h₂ μ.post.inverse (layerState B') (layerState B₂))) →
      μ.step.IsFormalStepMap ℤ h₁ h₂ χ) :
    μ.IsKobMap hD hD' ((toKobUpToSign ℤ).map g) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ hD h₁ μ.pre
  obtain ⟨φ', hφ'⟩ := exists_isFormalStepMap_relabel ℤ h₁ hD μ.pre.inverse
  obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ h₂ hD' μ.post
  obtain ⟨ψ', hψ'⟩ := exists_isFormalStepMap_relabel ℤ hD' h₂ μ.post.inverse
  have hid : φ ≫ φ' = 𝟙 _ := eq_id_of_isFormalStepMap_relabel (k := ℤ)
      (identityRelabelling D) rfl rfl
    (isFormalStepMap_relabel_comp ℤ hD h₁ hD (M := μ.pre) (N := μ.pre.inverse)
      (P := identityRelabelling D)
      (fun c => (μ.pre.crossing.symm_apply_apply c).symm)
      (fun c => (μ.pre.circle.symm_apply_apply c).symm) hφ hφ')
  have hid' : ψ' ≫ ψ = 𝟙 _ := eq_id_of_isFormalStepMap_relabel (k := ℤ) (identityRelabelling D') rfl
    rfl (isFormalStepMap_relabel_comp ℤ hD' h₂ hD' (M := μ.post.inverse)
      (N := μ.post) (P := identityRelabelling D')
      (fun c => (μ.post.crossing.apply_symm_apply c).symm)
      (fun c => (μ.post.circle.apply_symm_apply c).symm) hψ' hψ)
  refine ⟨h₁, h₂, φ, (σ : ℤ) • (φ' ≫ g ≫ ψ'), ψ, hφ, hstep _ fun r B₁ B₂ B B' hB hB' => ?_, hψ, ?_⟩
  · show (σ : ℤ) • ((φ'.f r ≫ (g ≫ ψ').f r) B₁ B₂) = _
    refine congrArg ((σ : ℤ) • ·) ?_
    refine (Mat_.comp_apply (φ'.f r) ((g ≫ ψ').f r) B₁ B₂).trans ((Finset.sum_eq_single B
      (fun A _ hne => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · exact (congrArg (· ≫ (g ≫ ψ').f r A B₂) ((hφ' r B₁ A).trans
        (if_neg fun e => hne (Subtype.ext (e.trans hB.symm))))).trans Limits.zero_comp
    refine congrArg₂ (· ≫ ·) (hφ' r B₁ B) ?_
    refine (Mat_.comp_apply (g.f r) (ψ'.f r) B B₂).trans ((Finset.sum_eq_single B'
      (fun A _ hne => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · refine (congrArg (g.f r B A ≫ ·) ((hψ' r A B₂).trans (if_neg fun e => hne ?_))).trans
        Limits.comp_zero
      refine Subtype.ext ?_
      show layerState A = layerState B'
      rw [hB', show layerState B₂ = (layerState A).image μ.post.inverse.crossing from e,
        Finset.image_image]
      simp [Function.comp_def]
    exact congrArg _ (hψ' r B' B₂)
  · rw [show φ ≫ ((σ : ℤ) • (φ' ≫ g ≫ ψ')) ≫ ψ = (σ : ℤ) • ((φ ≫ φ') ≫ g ≫ ψ' ≫ ψ) by
      simp [Category.assoc], toKobUpToSign_map_units_smul, hid, hid',
      Category.id_comp, Category.comp_id]

/-- A state renamed forth and back is itself. -/
theorem relabelEntry_comp_inverse (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar) (M : D.Relabelling D₁) {r : ℤ}
    (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r) {B₁ : Finset (Fin D₁.numCrossings)}
    (hB₁ : B₁ = (layerState B).image M.crossing) :
    MovieStep.relabelEntry ℤ hD h₁ M (layerState B) B₁ ≫
      MovieStep.relabelEntry ℤ h₁ hD M.inverse B₁ (layerState B) = 𝟙 _ := by
  classical
  subst hB₁
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ hD hD (identityRelabelling D)
  refine (relabelEntry_comp_relabelEntry ℤ hD h₁ hD (P := identityRelabelling D) (M := M)
    (N := M.inverse) (fun c => (M.crossing.symm_apply_apply c).symm)
    (fun c => (M.circle.symm_apply_apply c).symm) (layerState B) (layerState B)).trans ?_
  rw [← hφ r B B, eq_id_of_isFormalStepMap_relabel (k := ℤ) (identityRelabelling D) rfl rfl hφ]
  exact Mat_.id_apply_self (((VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD).X r) B

/-- A state renamed back and forth is itself. -/
theorem inverse_comp_relabelEntry (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar) (M : D.Relabelling D₁) {r : ℤ}
    (B₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).Layer r) {B : Finset (Fin D.numCrossings)}
    (hB : B = (layerState B₁).image M.inverse.crossing) :
    MovieStep.relabelEntry ℤ h₁ hD M.inverse (layerState B₁) B ≫
      MovieStep.relabelEntry ℤ hD h₁ M B (layerState B₁) = 𝟙 _ := by
  classical
  subst hB
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ h₁ h₁ (identityRelabelling D₁)
  refine (relabelEntry_comp_relabelEntry ℤ h₁ hD h₁ (P := identityRelabelling D₁)
    (M := M.inverse) (N := M) (fun c => (M.crossing.apply_symm_apply c).symm)
    (fun c => (M.circle.apply_symm_apply c).symm) (layerState B₁) (layerState B₁)).trans ?_
  rw [← hφ r B₁ B₁, eq_id_of_isFormalStepMap_relabel (k := ℤ) (identityRelabelling D₁) rfl rfl hφ]
  exact Mat_.id_apply_self (((VirtualTangleDiagram.ofLinkDiagram D₁).bracket ℤ h₁).X r) B₁

/-- The states of a degree correspond under a relabelling. -/
def layerEquiv (M : D.Relabelling D₁) (r : ℤ) :
    (VirtualTangleDiagram.ofLinkDiagram D).Layer r ≃
      (VirtualTangleDiagram.ofLinkDiagram D₁).Layer r where
  toFun B := ⟨(layerState B).image M.crossing, by
    rw [Finset.card_image_of_injective _ M.crossing.injective,
      show (VirtualTangleDiagram.ofLinkDiagram D₁).numNegative =
        (VirtualTangleDiagram.ofLinkDiagram D).numNegative from numNegative_eq_of_relabelling M]
    exact B.2⟩
  invFun B₁ := ⟨(layerState B₁).image M.inverse.crossing, by
    rw [Finset.card_image_of_injective _ M.inverse.crossing.injective,
      show (VirtualTangleDiagram.ofLinkDiagram D).numNegative =
        (VirtualTangleDiagram.ofLinkDiagram D₁).numNegative from
        numNegative_eq_of_relabelling M.inverse]
    exact B₁.2⟩
  left_inv B := Subtype.ext (by simp [layerState, Finset.image_image, Function.comp_def])
  right_inv B := Subtype.ext (by simp [layerState, Finset.image_image, Function.comp_def])

variable {S S' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  (pre : D.Relabelling S) (post : S'.Relabelling D')
  (h₁ : (VirtualTangleDiagram.ofLinkDiagram S).IsPlanar)
  (h₂ : (VirtualTangleDiagram.ofLinkDiagram S').IsPlanar) (σ : ℤˣ)
  (g : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')

/-- A chain map satisfying, between the renamed states and up to one sign, the equation of a
third move is the map of that move dressed. -/
theorem isKobMap_three (M : ReidemeisterThreeData S S')
    (h : ∀ r (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
        (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r),
      M.InSummand ((layerState B).image pre.crossing) →
      (MovieStep.relabelEntry ℤ hD h₁ pre (layerState B) (layerState (layerEquiv pre r B)) ≫
        ∑ A, linkEntry ℤ h₁ h₁ (layerState (layerEquiv pre r B)) (layerState (layerEquiv pre r A))
              (M.leftLink (layerState (layerEquiv pre r B)) (layerState (layerEquiv pre r A))) ≫
            MovieStep.relabelEntry ℤ h₁ hD pre.inverse (layerState (layerEquiv pre r A))
              (layerState A) ≫ chainEntry ℤ hD hD' g r A B') =
        (σ : ℤ) • (MovieStep.relabelEntry ℤ hD h₁ pre (layerState B)
            (layerState (layerEquiv pre r B)) ≫
          linkEntry ℤ h₁ h₂ (layerState (layerEquiv pre r B))
            (layerState ((layerEquiv post r).symm B'))
            (M.rightLink (layerState (layerEquiv pre r B))
              (layerState ((layerEquiv post r).symm B'))) ≫
          MovieStep.relabelEntry ℤ h₂ hD' post (layerState ((layerEquiv post r).symm B'))
            (layerState B'))) :
    (⟨S, S', pre, .move (.three M), post⟩ : DressedStep D D').IsKobMap hD hD'
      ((toKobUpToSign ℤ).map g) := by
  classical
  refine isKobMap_of_conjugate ⟨S, S', pre, .move (.three M), post⟩ h₁ h₂ σ g fun χ hχ => ?_
  show ReidemeisterMove.IsFormalMoveMap ℤ h₁ h₂ (.three M) χ
  intro r B₁ B₂ hB₁
  obtain ⟨B, rfl⟩ := (layerEquiv pre r).surjective B₁
  obtain ⟨B', rfl⟩ := (layerEquiv post r).symm.surjective B₂
  have hB := h r B B' hB₁
  refine ((Equiv.sum_comp (layerEquiv pre r) fun A₁ =>
    linkEntry ℤ h₁ h₁ (layerState (layerEquiv pre r B)) (layerState A₁)
      (M.leftLink (layerState (layerEquiv pre r B)) (layerState A₁)) ≫
      chainEntry ℤ h₁ h₂ χ r A₁ ((layerEquiv post r).symm B')).symm).trans ?_
  have hA : ∀ A, chainEntry ℤ h₁ h₂ χ r (layerEquiv pre r A) ((layerEquiv post r).symm B') =
      (σ : ℤ) • (MovieStep.relabelEntry ℤ h₁ hD pre.inverse (layerState (layerEquiv pre r A))
          (layerState A) ≫ chainEntry ℤ hD hD' g r A B' ≫
        MovieStep.relabelEntry ℤ hD' h₂ post.inverse (layerState B')
          (layerState ((layerEquiv post r).symm B'))) := fun A =>
    hχ r _ _ A B' (congrArg Subtype.val ((layerEquiv pre r).symm_apply_apply A).symm)
      (congrArg Subtype.val ((layerEquiv post r).apply_symm_apply B').symm)
  simp only [hA, Linear.comp_smul, ← Finset.smul_sum, ← Category.assoc, ← Preadditive.sum_comp]
  simp only [Category.assoc] at hB ⊢
  refine (Category.id_comp _).symm.trans ?_
  rw [← inverse_comp_relabelEntry hD h₁ pre (layerEquiv pre r B)
    (B := layerState B) (congrArg Subtype.val ((layerEquiv pre r).symm_apply_apply B).symm)]
  simp only [Category.assoc, Linear.comp_smul]
  rw [← Category.assoc (MovieStep.relabelEntry ℤ hD h₁ pre _ _), hB]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
  rw [Int.units_coe_mul_self, one_smul, ← Category.assoc, inverse_comp_relabelEntry hD h₁ pre _
    (congrArg Subtype.val ((layerEquiv pre r).symm_apply_apply B).symm), Category.id_comp,
    relabelEntry_comp_inverse h₂ hD' post ((layerEquiv post r).symm B')
      (congrArg Subtype.val ((layerEquiv post r).apply_symm_apply B').symm)]
  exact Category.comp_id _

/-- A chain map satisfying, between the renamed states and up to one sign, the equation of a
third move of the second configuration is the map of that move dressed. -/
theorem isKobMap_mirrorThree (M : ReidemeisterThreeData S.mirror S'.mirror)
    (h : ∀ r (B C : (VirtualTangleDiagram.ofLinkDiagram D).Layer r),
      M.InSummand (oppositeState (layerEquiv pre r C)) →
      ((∑ A, chainEntry ℤ hD hD' g r B A ≫
            MovieStep.relabelEntry ℤ hD' h₂ post.inverse (layerState A)
              (layerState ((layerEquiv post r).symm A)) ≫
            mirrorEntry ℤ h₂ h₁ (layerState ((layerEquiv post r).symm A))
              (layerState (layerEquiv pre r C))
              (M.rightLink (oppositeState (layerEquiv pre r C))
                (oppositeState ((layerEquiv post r).symm A)))) ≫
          MovieStep.relabelEntry ℤ h₁ hD pre.inverse (layerState (layerEquiv pre r C))
            (layerState C)) =
        (σ : ℤ) • (MovieStep.relabelEntry ℤ hD h₁ pre (layerState B)
            (layerState (layerEquiv pre r B)) ≫
          mirrorEntry ℤ h₁ h₁ (layerState (layerEquiv pre r B)) (layerState (layerEquiv pre r C))
            (M.leftLink (oppositeState (layerEquiv pre r C))
              (oppositeState (layerEquiv pre r B))) ≫
          MovieStep.relabelEntry ℤ h₁ hD pre.inverse (layerState (layerEquiv pre r C))
            (layerState C))) :
    (⟨S, S', pre, .move (.mirrorThree M), post⟩ : DressedStep D D').IsKobMap hD hD'
      ((toKobUpToSign ℤ).map g) := by
  classical
  refine isKobMap_of_conjugate ⟨S, S', pre, .move (.mirrorThree M), post⟩ h₁ h₂ σ g fun χ hχ => ?_
  show ReidemeisterMove.IsFormalMoveMap ℤ h₁ h₂ (.mirrorThree M) χ
  intro r B₁ J hJ
  obtain ⟨B, rfl⟩ := (layerEquiv pre r).surjective B₁
  obtain ⟨C, rfl⟩ := (layerEquiv pre r).surjective J
  have hB := h r B C hJ
  refine ((Equiv.sum_comp (layerEquiv post r).symm fun A₂ =>
    chainEntry ℤ h₁ h₂ χ r (layerEquiv pre r B) A₂ ≫
      mirrorEntry ℤ h₂ h₁ (layerState A₂) (layerState (layerEquiv pre r C))
        (M.rightLink (oppositeState (layerEquiv pre r C)) (oppositeState A₂))).symm).trans ?_
  have hA : ∀ A, chainEntry ℤ h₁ h₂ χ r (layerEquiv pre r B) ((layerEquiv post r).symm A) =
      (σ : ℤ) • (MovieStep.relabelEntry ℤ h₁ hD pre.inverse (layerState (layerEquiv pre r B))
          (layerState B) ≫ chainEntry ℤ hD hD' g r B A ≫
        MovieStep.relabelEntry ℤ hD' h₂ post.inverse (layerState A)
          (layerState ((layerEquiv post r).symm A))) := fun A =>
    hχ r _ _ B A (congrArg Subtype.val ((layerEquiv pre r).symm_apply_apply B).symm)
      (congrArg Subtype.val ((layerEquiv post r).apply_symm_apply A).symm)
  have hC : MovieStep.relabelEntry ℤ h₁ hD pre.inverse (layerState (layerEquiv pre r C))
      (layerState C) ≫ MovieStep.relabelEntry ℤ hD h₁ pre (layerState C)
        (layerState (layerEquiv pre r C)) = 𝟙 _ :=
    inverse_comp_relabelEntry hD h₁ pre _
      (congrArg Subtype.val ((layerEquiv pre r).symm_apply_apply C).symm)
  simp only [hA, Linear.smul_comp, ← Finset.smul_sum, Category.assoc, ← Preadditive.comp_sum]
  refine (Category.comp_id _).symm.trans ?_
  rw [← hC]
  simp only [Linear.smul_comp, Category.assoc]
  rw [← Category.assoc (∑ A, _ ≫ _), hB]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
  rw [Int.units_coe_mul_self, one_smul, ← Category.assoc, inverse_comp_relabelEntry hD h₁ pre _
    (congrArg Subtype.val ((layerEquiv pre r).symm_apply_apply B).symm), Category.id_comp, hC]
  exact Category.comp_id _

end DressedStep

end Canon.LinkHomology

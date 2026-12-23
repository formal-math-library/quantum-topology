/-
The maps of moves read backwards.
-/
import Canon.Bridge.Proofs.BarNatan.StepEntry
import Canon.Bridge.Proofs.BarNatan.StepValue
import Canon.Bridge.Proofs.BarNatan.TriangleUnderlies
import Canon.Lemmas.BarNatan.MovieLocalInverse
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseComposite

/-!
# The maps of moves read backwards

The map of a move read backwards is inverse to that of the move up to homotopy, and so are the
chain maps of a third move between records and of its inverse.  A reading of the third move that
has the chain map of the step, read backwards, therefore has that of the inverse step.

## Main results

* `Canon.LinkHomology.DressedStep.isKobMap_reversed`: the map of a move read backwards;
* `BarNatan.OrientedTangleDiagram.toKobUpToSign_codeMap_comp_eq_id`: inverse maps on the codes;
* `BarNatan.MovieStep.toKobUpToSign_thirdStepInv_comp`: the two maps of a third move.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

/-- A left inverse of a composite of three maps with right inverses is the composite of these. -/
theorem CategoryTheory.eq_comp_comp_of_comp_eq_id {C : Type*} [Category C] {A B B' A' : C}
    (a : A ⟶ B) (b : B ⟶ B') (c : B' ⟶ A') (a' : B ⟶ A) (b' : B' ⟶ B) (c' : A' ⟶ B')
    (g : A' ⟶ A) (ha : a ≫ a' = 𝟙 A) (hb : b ≫ b' = 𝟙 B) (hc : c ≫ c' = 𝟙 B')
    (hg : g ≫ a ≫ b ≫ c = 𝟙 A') : g = c' ≫ b' ≫ a' :=
  calc g = g ≫ (a ≫ (b ≫ (c ≫ c') ≫ b') ≫ a') := by
        rw [hc, Category.id_comp, hb, Category.id_comp, ha, Category.comp_id]
    _ = (g ≫ a ≫ b ≫ c) ≫ c' ≫ b' ≫ a' := by simp only [Category.assoc]
    _ = c' ≫ b' ≫ a' := by rw [hg, Category.id_comp]

namespace Canon.LinkHomology.DressedStep

open _root_.Canon.BarNatan

variable {D D' S S' : LinkDiagram}

/-- A move read backwards between the inverse relabellings has the inverse map. -/
theorem isKobMap_reversed {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar} {m : ReidemeisterMove S S'}
    {pre : D.Relabelling S} {post : S'.Relabelling D'} {g g' : _}
    (hg : (⟨S, S', pre, .move m, post⟩ : DressedStep D D').IsKobMap hD hD' g)
    (hinv : g' ≫ g = 𝟙 _) : (reversed m pre post).IsKobMap hD' hD g' := by
  obtain ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, rfl⟩ := hg
  obtain ⟨φ', hφ'⟩ := exists_isFormalStepMap_relabel ℤ h₁ hD pre.inverse
  obtain ⟨ψ', hψ'⟩ := exists_isFormalStepMap_relabel ℤ hD' h₂ post.inverse
  obtain ⟨χ', hχ'⟩ := MovieStep.exists_isFormalStepMap ℤ h₂ h₁ (.unmove m)
  refine ⟨h₂, h₁, ψ', χ', φ', hψ', hχ', hφ', ?_⟩
  have hid : φ ≫ φ' = 𝟙 _ := eq_id_of_isFormalStepMap_relabel (k := ℤ) (identityRelabelling D)
    rfl rfl (isFormalStepMap_relabel_comp ℤ hD h₁ hD (M := pre) (N := pre.inverse)
      (P := identityRelabelling D) (fun c => (pre.crossing.symm_apply_apply c).symm)
      (fun c => (pre.circle.symm_apply_apply c).symm) hφ hφ')
  have hid' : ψ ≫ ψ' = 𝟙 _ := eq_id_of_isFormalStepMap_relabel (k := ℤ) (identityRelabelling S')
    rfl rfl (isFormalStepMap_relabel_comp ℤ h₂ hD' h₂ (M := post) (N := post.inverse)
      (P := identityRelabelling S') (fun c => (post.crossing.symm_apply_apply c).symm)
      (fun c => (post.circle.symm_apply_apply c).symm) hψ hψ')
  have hχχ : (toKobUpToSign ℤ).map (χ ≫ χ') = (toKobUpToSign ℤ).map (𝟙 _) :=
    toKobUpToSign_map_eq (.inl (ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hχ hχ'))
  have e : (toKobUpToSign ℤ).map φ ≫ (toKobUpToSign ℤ).map φ' = 𝟙 _ :=
    ((toKobUpToSign ℤ).map_comp φ φ').symm.trans
      ((congrArg _ hid).trans ((toKobUpToSign ℤ).map_id _))
  have e' : (toKobUpToSign ℤ).map ψ ≫ (toKobUpToSign ℤ).map ψ' = 𝟙 _ :=
    ((toKobUpToSign ℤ).map_comp ψ ψ').symm.trans
      ((congrArg _ hid').trans ((toKobUpToSign ℤ).map_id _))
  have e'' : (toKobUpToSign ℤ).map χ ≫ (toKobUpToSign ℤ).map χ' = 𝟙 _ :=
    ((toKobUpToSign ℤ).map_comp χ χ').symm.trans (hχχ.trans ((toKobUpToSign ℤ).map_id _))
  rw [(toKobUpToSign ℤ).map_comp φ (χ ≫ ψ), (toKobUpToSign ℤ).map_comp χ ψ] at hinv
  rw [(toKobUpToSign ℤ).map_comp ψ' (χ' ≫ φ'), (toKobUpToSign ℤ).map_comp χ' φ']
  exact eq_comp_comp_of_comp_eq_id _ _ _ _ _ _ _ e e'' e' hinv

end Canon.LinkHomology.DressedStep

namespace BarNatan

open Canon.BarNatan (toKobUpToSign)

namespace OrientedTangleDiagram

variable {X Y : OrientedTangleDiagram []} (hX : X.linkTangle.IsPlanar)
  (hY : Y.linkTangle.IsPlanar) {so : LinearOrder X.State} {so' : LinearOrder Y.State}

/-- Maps of brackets that are inverse up to homotopy are so on the codes. -/
theorem toKobUpToSign_codeMap_comp_eq_id
    {φ : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')}
    {ψ : (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so') ⟶
      (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)}
    (h : (KomH.quotient (Mat_ (Cob3l 0))).map φ ≫ (KomH.quotient (Mat_ (Cob3l 0))).map ψ = 𝟙 _) :
    (toKobUpToSign ℤ).map (codeMap hX hY so so' φ) ≫
      (toKobUpToSign ℤ).map (codeMap hY hX so' so ψ) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, ← (KomH.quotient _).map_id] at h
  have e : (toKobUpToSign ℤ).map (komToUndotted.map (φ ≫ ψ)) =
      (toKobUpToSign ℤ).map (komToUndotted.map (𝟙 _)) :=
    (toKobUpToSign_map_eq_iff _ _).2 (.inl ((nonempty_homotopy_komToUndotted_iff _ _).2
      ((KomH.quotient_map_eq_iff _ _).1 h)))
  simp only [codeMap, CategoryTheory.Functor.map_comp, Category.assoc] at e ⊢
  rw [← Category.assoc ((toKobUpToSign ℤ).map (Y.bracketIso hY so').hom),
    ← CategoryTheory.Functor.map_comp (toKobUpToSign ℤ) (Y.bracketIso hY so').hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc ((toKobUpToSign ℤ).map (komToUndotted.map φ)), e,
    CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]

end OrientedTangleDiagram

namespace MovieStep

open OrientedPlanarArcCode OrientedTangleDiagram

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')

/-- The map of the inverse of a third move is inverse, on the codes, to that of the move. -/
theorem toKobUpToSign_thirdStepInv_comp
    (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
    (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
    (so : LinearOrder (firstRecord D T J ν hJ).State)
    (so' : LinearOrder (secondRecord D T J' ν' hJ').State) :
    (toKobUpToSign ℤ).map (codeMap hY hX so' so
        ((thirdStepInv D T J ν hJ J' ν' hJ').map so' so)) ≫
      (toKobUpToSign ℤ).map (codeMap hX hY so so'
        ((thirdStep D T J ν hJ J' ν' hJ').map so so')) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r3 h a b c
  refine toKobUpToSign_codeMap_comp_eq_id hY hX ?_
  exact D.quotient_map_bracketMap_actEntry_comp_of_eq T J' ν' hJ' J ν hJ E.symm
    (LocalStep.r3Inv h a b c).entry (LocalStep.r3 h a b c).entry
    (LocalStep.r3Inv h a b c).isChainMap_entry (LocalStep.r3 h a b c).isChainMap_entry hE' hE
    so' so

end MovieStep

end BarNatan

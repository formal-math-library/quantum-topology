/-
The foams of a motion followed by a subdivision inside a disc.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.CarriedFoams
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Images
import Canon.Lemmas.FloerLinks.InnerMoves.CutMaps
import Canon.Lemmas.FloerLinks.Moved.MovedMap
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Sandwich

/-!
# Foams of moved subdivisions

When an isotopy moves the segments of a web as fans inside a disc and the moved web is subdivided,
the moved straight foam under the straight foam of the subdivision is a trace with pieces that
depend only on the segments inside, and so is the straight foam back under the moved foam run
backwards.  Their maps are the isomorphism of the renaming followed by that of the subdivision,
and its inverse.

## Main definitions

* `FloerLinks.InnerMoves.legTerm`, `FloerLinks.InnerMoves.unlegTerm`: the two pieces.

## Main results

* `FloerLinks.InnerMoves.exists_motionFoams`: the foams.
* `FloerLinks.InnerMoves.legTerm_congr`: the pieces depend only on the segments inside.
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.FoamBetween FoamCat

namespace FloerLinks.InnerMoves

open SmallMove TraceMatching TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {U : Set (ℝ × ℝ)}

/-- The piece of the moved straight foam under that of a subdivision. -/
def legTerm (N : ℕ) (U : Set (ℝ × ℝ)) (ψ : PlaneIsotopy) (Γ : PlaneWeb) {Δ Γ' : PlaneWeb}
    {p : Fin Γ'.numEdges → Fin Δ.numEdges} (h : IsSubdivision Δ Γ' p) : LocalTerm N :=
  stackTerm
    (1, (fun q => (trackMap (Equiv.refl _) ψ ∘ q.1, q.2)) ''
      localPieces U (IsSubdivision.refl Γ).downFoam, [])
    (1, localPieces U h.downFoam, [])

/-- The piece of the straight foam back under the moved one run backwards. -/
def unlegTerm (N : ℕ) (U : Set (ℝ × ℝ)) (ψ : PlaneIsotopy) (Γ : PlaneWeb) {Δ Γ' : PlaneWeb}
    {p : Fin Γ'.numEdges → Fin Δ.numEdges} (h : IsSubdivision Δ Γ' p) : LocalTerm N :=
  stackTerm (1, localPieces U h.upFoam, [])
    (1, (fun q => (trackMap (ψ.toFun 1).toEquiv (reverseIsotopy ψ) ∘ q.1, q.2)) ''
      localPieces U (IsSubdivision.refl Γ).downFoam, [])

/-- The coefficients are one. -/
theorem legTerm_coeff {N : ℕ} {ψ : PlaneIsotopy} {Γ Δ Γ' : PlaneWeb}
    {p : Fin Γ'.numEdges → Fin Δ.numEdges} (h : IsSubdivision Δ Γ' p) :
    (legTerm N U ψ Γ h).coeff = 1 ∧ (unlegTerm N U ψ Γ h).coeff = 1 :=
  ⟨one_mul _, one_mul _⟩

/-- **The pieces depend only on the segments inside.** -/
theorem legTerm_congr (hU : StrictConvex ℝ U) (N : ℕ) (ψ : PlaneIsotopy)
    {Γ₁ Γ₂ Δ₁ Δ₂ Γ₁' Γ₂' : PlaneWeb} {p₁ : Fin Γ₁'.numEdges → Fin Δ₁.numEdges}
    {p₂ : Fin Γ₂'.numEdges → Fin Δ₂.numEdges} (h₁ : IsSubdivision Δ₁ Γ₁' p₁)
    (h₂ : IsSubdivision Δ₂ Γ₂' p₂) (hΓ₁ : IsClearOutside U Γ₁) (hΓ₂ : IsClearOutside U Γ₂)
    (hΔ₁ : IsClearOutside U Δ₁) (hΔ₂ : IsClearOutside U Δ₂) (hΓ₁' : IsClearOutside U Γ₁')
    (hΓ₂' : IsClearOutside U Γ₂') (e : innerSegments U Γ₁ = innerSegments U Γ₂)
    (eΔ : innerSegments U Δ₁ = innerSegments U Δ₂)
    (e' : innerSegments U Γ₁' = innerSegments U Γ₂') :
    legTerm N U ψ Γ₁ h₁ = legTerm N U ψ Γ₂ h₂ ∧
      unlegTerm N U ψ Γ₁ h₁ = unlegTerm N U ψ Γ₂ h₂ := by
  obtain ⟨hdown, hup⟩ := localPieces_straight_congr h₁ h₂ hU hΔ₂ hΓ₂' hΔ₁ hΓ₁' eΔ.symm e'.symm
  unfold legTerm unlegTerm
  rw [image_localPieces_downFoam_congr hΓ₁ hΓ₂ e, image_localPieces_downFoam_congr hΓ₁ hΓ₂ e,
    hdown, hup]
  exact ⟨rfl, rfl⟩

/-- The renaming by a bijection that is the identity is the identity. -/
theorem renameEquiv_eq_id {N : ℕ} {Γ : PlaneWeb} (hΓ : IsDualWeb N Γ) {π : ℝ × ℝ ≃ ℝ × ℝ}
    (h : PlaneWeb.IsRenaming π Γ Γ) (hπ : π = Equiv.refl _) :
    (renameEquiv hΓ hΓ h).toLinearMap = LinearMap.id := by
  subst hπ
  exact SmallMove.renameEquiv_refl hΓ h

set_option maxHeartbeats 500000 in
-- the state spaces of three webs and their isomorphisms make unification slow
/-- **One bound for the foams of moved subdivisions.** -/
theorem exists_motionFoams (hU : StrictConvex ℝ U) {S : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℕ)}
    (hS : S.Finite) :
    ∃ η > 0, ∀ (Γ Γ' : PlaneWeb) (ψ : PlaneIsotopy)
      (hφ : ∀ e, ψ.toFun 1 '' segment ℝ (Γ.tail e) (Γ.head e) =
        segment ℝ (ψ.toFun 1 (Γ.tail e)) (ψ.toFun 1 (Γ.head e)))
      (p : Fin Γ'.numEdges → Fin (imageWeb Γ (ψ.toFun 1) hφ).numEdges),
      IsClearOutside U Γ → IsClearOutside U Γ' →
      outerSegments U Γ' = outerSegments U Γ → innerSegments U Γ ⊆ S →
      (∀ x ∈ U, x ∉ interior U → ∀ e : Fin 3 → Fin Γ.numEdges, Function.Injective e →
        ¬∀ a, x = Γ.tail (e a) ∨ x = Γ.head (e a)) →
      (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) →
      (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) →
      (∀ e, MovesAsFan ψ (Γ.tail e) (Γ.head e) (ψ.toFun 1 (Γ.tail e))
        (ψ.toFun 1 (Γ.head e))) →
      (∀ x ∉ interior U, ∀ z, ψ.toFun z x = x) →
      (∀ e v, Γ.tail e ∈ U → Γ.head e ∈ U → v = Γ.tail e ∨ v = Γ.head e →
        ‖ψ.toFun 1 v - v‖ < η) →
      ∀ (hren : PlaneWeb.IsRenaming (ψ.toFun 1).toEquiv Γ (imageWeb Γ (ψ.toFun 1) hφ))
        (hp : IsSubdivision (imageWeb Γ (ψ.toFun 1) hφ) Γ' p),
      ∃ (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ),
        IsTraceFoam (concat ψ PlaneIsotopy.refl) W ∧
        IsTraceFoam (concat PlaneIsotopy.refl (reverseIsotopy ψ)) W' ∧
        ∀ (N : ℕ) (hΓ : IsDualWeb N Γ) (hΔ : IsDualWeb N (imageWeb Γ (ψ.toFun 1) hφ)),
          (legTerm N U ψ Γ hp).IsRealizedBy U W ∧ (unlegTerm N U ψ Γ hp).IsRealizedBy U W' ∧
          StateSpace.foamMap N ℤ W =
            (renameEquiv hΓ hΔ hren ≪≫ₗ hp.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap ∧
          StateSpace.foamMap N ℤ W' =
            (renameEquiv hΓ hΔ hren ≪≫ₗ
              hp.stateSpaceEquiv (N := N) (k := ℤ)).symm.toLinearMap := by
  obtain ⟨η, hη, hcarried⟩ := exists_carriedFoam hU.convex hS
  refine ⟨η, hη, fun Γ Γ' ψ hφ p hclear hclear' hsame hsub hrim hlow hhigh hfan hfix hsmall
    hren hp => ?_⟩
  set Δ := imageWeb Γ (ψ.toFun 1) hφ with hΔdef
  have hfix₁ : ∀ x ∉ interior U, ψ.toFun 1 x = x := fun x hx => hfix x hx 1
  have hclearΔ : IsClearOutside U Δ := isClearOutside_imageWeb hfix₁ hclear
  have houterΔ : outerSegments U Δ = outerSegments U Γ := outerSegments_imageWeb hfix₁ hclear
  -- forwards
  obtain ⟨W₁, hW₁, hwall₁, hpieces₁, hmap₁⟩ := hcarried Γ Γ Δ (Equiv.refl _) ψ hclear hsub hrim
    hlow hhigh (fun e s _ => rfl) hfan (fun x hx => ⟨rfl, hfix x hx⟩)
    (fun e v ht hh hv => ⟨by simp [hη], hsmall e v ht hh hv⟩)
    (SmallMove.isRenaming_refl Γ) hren
  -- backwards
  set χ := reverseIsotopy ψ with hχ
  have hχ₁ : ∀ x, χ.toFun 1 (ψ.toFun 1 x) = x := fun x => by
    rw [hχ, reverseIsotopy_one, Homeomorph.symm_apply_apply]
  have hid : (ψ.toFun 1).toEquiv.trans (χ.toFun 1).toEquiv = Equiv.refl _ := Equiv.ext hχ₁
  have hback : PlaneWeb.IsRenaming ((ψ.toFun 1).toEquiv.trans (χ.toFun 1).toEquiv) Γ Γ :=
    hid.symm ▸ SmallMove.isRenaming_refl Γ
  obtain ⟨W₂, hW₂, hwall₂, hpieces₂, hmap₂⟩ := hcarried Γ Δ Γ (ψ.toFun 1).toEquiv χ hclear hsub
    hrim
    (fun z hz x => by
      rw [hχ, reverseIsotopy_apply, hhigh (1 - z) (by linarith), Homeomorph.apply_symm_apply])
    (fun z hz x => by
      rw [hχ, reverseIsotopy_one, reverseIsotopy_apply, hlow (1 - z) (by linarith)])
    (fun e s hs => (hfan e).apply_one hs)
    (fun e => by
      show MovesAsFan χ (ψ.toFun 1 (Γ.tail e)) (ψ.toFun 1 (Γ.head e))
        (χ.toFun 1 (ψ.toFun 1 (Γ.tail e))) (χ.toFun 1 (ψ.toFun 1 (Γ.head e)))
      rw [hχ₁, hχ₁]
      exact movesAsFan_reverseIsotopy (hfan e))
    (fun x hx => ⟨hfix x hx 1, reverseIsotopy_fix (hfix x hx)⟩)
    (fun e v ht hh hv => ⟨hsmall e v ht hh hv, by
      show ‖χ.toFun 1 (ψ.toFun 1 v) - v‖ < η
      rw [hχ₁, sub_self, norm_zero]
      exact hη⟩) hren hback
  obtain ⟨hdown, hup⟩ := isTraceFoam_straight hp
  obtain ⟨hwd, hwu⟩ := isWallsOutside_straight hp hU hclearΔ
  refine ⟨W₁.stack hp.downFoam, hp.upFoam.stack W₂, isTraceFoam_stack hW₁ hdown,
    isTraceFoam_stack hup hW₂, fun N hΓ hΔ => ?_⟩
  have hdots : ∀ P, HasInnerDots ((1, P, []) : LocalTerm N) := fun P d hd => by
    simp [LocalTerm.dots] at hd
  have e₁ : StateSpace.foamMap N ℤ W₁ = (renameEquiv hΓ hΔ hren).toLinearMap := by
    have h := hmap₁ N hΓ hΓ hΔ
    rw [SmallMove.renameEquiv_refl, LinearMap.comp_id, OrientedAffine.stateSpaceEquiv_refl,
      LinearMap.comp_id] at h
    exact h
  have e₂ : StateSpace.foamMap N ℤ W₂ = (renameEquiv hΓ hΔ hren).symm.toLinearMap := by
    have h := hmap₂ N hΓ hΔ hΓ
    rw [renameEquiv_eq_id hΓ hback hid, OrientedAffine.stateSpaceEquiv_refl,
      LinearMap.comp_id] at h
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (renameEquiv hΓ hΔ hren).surjective y
    exact (LinearMap.congr_fun h x).trans (LinearEquiv.symm_apply_apply _ x).symm
  have e₃ : StateSpace.foamMap N ℤ hp.upFoam =
      (hp.stateSpaceEquiv (N := N) (k := ℤ)).symm.toLinearMap := by
    obtain ⟨V, hV, hVmap⟩ := exists_traceFoam_back hp
    exact (Trace.foamMap_eq_of_isTraceFoam PlaneIsotopy.refl hup hV).trans (hVmap N)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isRealizedBy_stack_walls hU.convex
      (isRealizedBy_of_localPieces _ rfl hpieces₁.symm hwall₁ hW₁.1) (hdots _) hwd hdown.1
      houterΔ.symm
  · have hpieces : (fun q => (trackMap (ψ.toFun 1).toEquiv χ ∘ q.1, q.2)) ''
        localPieces U (IsSubdivision.refl Γ).downFoam = localPieces U W₂ := hpieces₂.symm
    unfold unlegTerm
    rw [← hχ, hpieces]
    exact isRealizedBy_stack_walls hU.convex
      (isRealizedBy_of_localPieces _ rfl rfl hwu hup.1) (hdots _) hwall₂ hW₂.1
      (hsame.trans houterΔ.symm)
  · rw [FoamCat.foamMap_stack, e₁, ← hp.stateSpaceEquiv_toLinearMap]
    rfl
  · rw [FoamCat.foamMap_stack, e₂, e₃]
    rfl

end FloerLinks.InnerMoves

end

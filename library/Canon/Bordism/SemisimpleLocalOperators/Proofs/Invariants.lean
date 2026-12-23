/-
The Euler characteristic and the weights of sums with projective planes.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.RealForm
import Canon.Lemmas.Bordism.PlaneSumEulerCharacteristic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Assembly

/-!
# Invariants of sums with projective planes

A simply connected closed four-manifold has a real normal form of its intersection form.  Its two
numbers of weights grow in sums with projective planes as those of the planes.

## Main results

* `HandleCalculus.Wall.exists_hasRealForm_of_simplyConnected`: existence.
* `HandleCalculus.Wall.IsPlanesSum.hasRealForm`, `HandleCalculus.Wall.IsPlanesSum.eulerChar_eq`:
  their behaviour and that of the Euler characteristic in sums with planes.
-/

open Set Function Manifold AlgebraicTopology SingularHomology Module
open Kirby (ProjectivePlane)
open BordismB (IsProjectivePlaneSums projectivePlaneModel)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The complex orientation of the projective plane. -/
private abbrev oP : Manifold.Orientation (𝓡 4) ProjectivePlane := ProjectivePlane.orientation

variable {W W' V : ClosedFour} {a b a' b' p q r s : ℕ}

/-- Isometric forms have the same real forms. -/
theorem HasRealForm.congr (h : HasRealForm W a b) (e : FormsIsometric W W') :
    HasRealForm W' a b := by
  obtain ⟨n, w, Q, ι, hQ, hw, hspan, ⟨c⟩, hι, ha, hb⟩ := h
  obtain ⟨R, R', φ, hR, hR', -, he⟩ := e
  obtain rfl : R = Q := (existsUnique_form W.orientation).unique hR hQ
  refine ⟨n, w, R', ι.comp φ.symm.toAddEquiv.toAddMonoidHom, hR', hw, ?_, ⟨φ.symm.trans c⟩,
    fun x y => ?_, ha, hb⟩
  · rw [AddMonoidHom.coe_comp, range_comp, show range φ.symm.toAddEquiv.toAddMonoidHom = univ from
      φ.symm.surjective.range_eq, image_univ]
    exact hspan
  · conv_lhs => rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, he, hι]
    rfl

/-- The form of the four-sphere has no weights. -/
theorem hasRealForm_sphereFour : HasRealForm (BordismB.sphere 3) 0 0 := by
  have := subsingleton_homology_sphereFour
  obtain ⟨Q, hQ, -⟩ := existsUnique_form (BordismB.sphere 3).orientation
  obtain ⟨a, b, h⟩ := exists_hasRealForm
    (LinearEquiv.ofSubsingleton _ (Fin 0 → ℤ)) hQ (injective_of_subsingleton _)
  obtain ⟨e⟩ := h.rank_eq
  have h0 := e.finrank_eq
  simp [finrank_zero_of_subsingleton] at h0
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  exact h

/-- **A simply connected closed four-manifold has a real form.** -/
theorem exists_hasRealForm_of_simplyConnected (W : ClosedFour) [SimplyConnectedSpace W.carrier] :
    ∃ a b, HasRealForm W a b := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_form W.orientation
  have hi := form_injective hQ
  obtain ⟨N, hN⟩ := W.exists_isHomologyFinite
  have : Module.Finite ℤ (H₂ W.carrier) := hN.1 2
  have : Module.IsTorsionFree ℤ (H₂ W.carrier) := Function.Injective.moduleIsTorsionFree Q hi
    (fun n x => LinearMap.map_smul Q n x)
  exact exists_hasRealForm (Module.finBasis ℤ (H₂ W.carrier)).equivFun hQ hi

/-- Sums with a plane add the weights of the plane. -/
theorem HasRealForm.projectivePlaneSums {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (hP : HasDiagForm (projectivePlaneModel o) r s) : ∀ {n : ℕ} {W V : ClosedFour},
    HasRealForm W a b → IsProjectivePlaneSums o n W V →
      [SimplyConnectedSpace W.carrier] → HasRealForm V (a + n * r) (b + n * s)
  | 0, _, _, h, hV, _ => by simpa using h.congr (FormsIsometric.of_equiv hV)
  | _ + 1, _, _, h, ⟨_, hU, _, ψ, hψ, hs⟩, _ => by
    have := simplyConnectedSpace_projectivePlaneSums hU
    have := (HasRealForm.projectivePlaneSums hP h hU).sum hs (fun _ hQ => form_injective hQ)
      (hP.congr (formsIsometric_of_projectivePlane ψ hψ))
    simpa [add_mul, add_assoc] using this

/-- One of the planes has a positive square and the other a negative one. -/
theorem exists_planeSigns : ∃ r s : ℕ, r + s = 1 ∧ HasDiagForm (projectivePlaneModel oP) r s ∧
    HasDiagForm (projectivePlaneModel (-oP)) s r := by
  obtain ⟨o, ho, h₁, h₂⟩ := hasDiagForm_projectivePlane
  rcases ho with rfl | rfl
  · exact ⟨1, 0, rfl, h₁, h₂⟩
  · rw [Manifold.Orientation.neg_neg] at h₂
    exact ⟨0, 1, rfl, h₂, h₁⟩

/-- **Sums with planes add the weights of the planes.** -/
theorem IsPlanesSum.hasRealForm [SimplyConnectedSpace W.carrier] (h : IsPlanesSum p q W V)
    (hP : HasDiagForm (projectivePlaneModel oP) r s)
    (hP' : HasDiagForm (projectivePlaneModel (-oP)) s r) (hW : HasRealForm W a b) :
    HasRealForm V (a + p * r + q * s) (b + p * s + q * r) := by
  obtain ⟨U, hU, hV⟩ := h
  have := simplyConnectedSpace_projectivePlaneSums hU
  exact (hW.projectivePlaneSums hP hU).projectivePlaneSums hP' hV

/-- Sums with planes add their number to the Euler characteristic. -/
theorem IsPlanesSum.eulerChar_eq (h : IsPlanesSum p q W V) :
    eulerCharacteristic V.carrier = eulerCharacteristic W.carrier + p + q := by
  obtain ⟨U, hU, hV⟩ := h
  rw [hV.eulerCharacteristic_eq, hU.eulerCharacteristic_eq]

/-- **Sums of planes with the sphere are counted by the Euler characteristic and the
signature.** -/
theorem IsPlanesSum.eq_and_eq_of_eulerChar_eq {p' q' : ℕ} {V' : ClosedFour}
    (h : IsPlanesSum p q (BordismB.sphere 3) V) (h' : IsPlanesSum p' q' (BordismB.sphere 3) V')
    (hχ : eulerCharacteristic V.carrier = eulerCharacteristic V'.carrier)
    (hσ : ∀ t, IsSignature 1 V.orientation t → IsSignature 1 V'.orientation t) :
    p = p' ∧ q = q' := by
  have := simplyConnectedSpace_sphereFour
  obtain ⟨r, s, hrs, hP, hP'⟩ := exists_planeSigns
  have h1 := (h'.hasRealForm hP hP' hasRealForm_sphereFour).isSignature
  have h2 := h1.eq_of_compactSpace
    (hσ _ (h.hasRealForm hP hP' hasRealForm_sphereFour).isSignature)
  rw [h.eulerChar_eq, h'.eulerChar_eq] at hχ
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) := by omega
  all_goals push_cast at h2; omega

end HandleCalculus.Wall

end

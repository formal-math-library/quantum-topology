/-
Changing the slices of a product piece by an isotopy.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold.SlideAlongArc

/-!
# Isotopies of the slices of a product piece

An isotopy of the three-manifold which is at rest for small times moves the slices of the product
cobordism.  If the track of the base point is a null-homotopic loop, a function on the product is
carried to the transformed one by an isomorphism of pieces over the identity below and the end of
the isotopy above.

## Main results

* `FloerAnalysis.Cancel.exists_levelIso`: the isomorphism.
* `FloerAnalysis.Cancel.exists_basedDiffeomorphism_of_isotopy`: the end of an isotopy as a based
  diffeomorphism.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Manifold

noncomputable section

namespace FloerAnalysis.Cancel

variable {X : BasedThreeManifold}

/-- The end of an isotopy of the identity which returns the base point is based. -/
theorem exists_basedDiffeomorphism_of_isotopy {Λ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΛ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => Λ p.1 p.2)
    (h0 : ∀ x, Λ 0 x = x) (hb : Λ 1 X.basepoint = X.basepoint) :
    ∃ d : BasedDiffeomorphism X X, ∀ x, d x = Λ 1 x :=
  ⟨⟨Λ 1, X.orientation.preserves_of_diffeomorph_family Λ hΛ (Diffeomorph.ext h0) 1, hb⟩,
    fun _ => rfl⟩

/-- **An isotopy of the slices** which is at rest for the times below `δ` and along which the base
point runs through a null-homotopic loop gives an isomorphism of product pieces. -/
theorem exists_levelIso {Λ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΛ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => Λ p.1 p.2)
    (hΛ' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => (Λ p.1).symm p.2)
    {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ t x, t < δ → Λ t x = x)
    {ℓ : Path X.basepoint X.basepoint} (hℓ : ∀ t : I, ℓ t = Λ t X.basepoint)
    (hnull : ℓ.Homotopic (Path.refl X.basepoint)) {d : BasedDiffeomorphism X X}
    (hd : ∀ x, d x = Λ 1 x)
    (h h' : (BasedCobordism.product X).bordism.carrier → ℝ)
    (hh : ∀ (t : Icc (0 : ℝ) 1) (x : X.carrier), h' (t, Λ t x) = h (t, x)) :
    Piece.IsIso (⟨BasedCobordism.product X, h⟩ : Piece X X) ⟨BasedCobordism.product X, h'⟩
      (BasedDiffeomorphism.id X) d := by
  set C := BordismB.cylinderDiffeomorph X.toClosedOrientedManifold
  have hval : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × X.carrier => (p.1 : ℝ) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  let G : (Icc (0 : ℝ) 1 × X.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), (𝓡∂ 1).prod (𝓡 3)⟯
      (Icc (0 : ℝ) 1 × X.carrier) :=
    { toFun := fun p => (p.1, Λ p.1 p.2)
      invFun := fun p => (p.1, (Λ p.1).symm p.2)
      left_inv := fun p => Prod.ext rfl ((Λ p.1).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((Λ p.1).apply_symm_apply p.2)
      contMDiff_toFun := contMDiff_fst.prodMk (hΛ.comp (hval.prodMk contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk (hΛ'.comp (hval.prodMk contMDiff_snd)) }
  let ψ := (C.trans G).trans C.symm
  have hψ : ∀ (t : Icc (0 : ℝ) 1) (x : X.carrier), ψ (t, x) = (t, Λ t x) := fun _ _ => rfl
  have : ConnectedSpace (BordismB.cylinder X.toClosedOrientedManifold).carrier :=
    (BasedCobordism.product X).connectedSpace
  have hpres : (BasedCobordism.product X).bordism.orientation.Preserves
      (BasedCobordism.product X).bordism.orientation ψ := by
    refine Orientation.preserves_diffeomorph_of_eq_off (C := {p | δ ≤ (C p).1.1}) (by simp) _ ψ
      isPreconnected_univ (isClosed_le continuous_const (continuous_subtype_val.comp
        (continuous_fst.comp C.continuous))) (subset_univ _) (fun p hp => ?_)
      (x₀ := C.symm (⟨0, left_mem_Icc.2 zero_le_one⟩, X.basepoint)) (mem_univ _) ?_
    · show C.symm (G (C p)) = p
      conv_rhs => rw [← C.symm_apply_apply p]
      exact congrArg C.symm (Prod.ext rfl (hlow _ _ (not_le.1 hp)))
    · show ¬δ ≤ ((C (C.symm (⟨0, _⟩, X.basepoint))).1 : ℝ)
      rw [C.apply_symm_apply]
      exact not_le.2 hδ
  refine ⟨ψ, hpres, fun x => ?_, fun y => ?_, fun p => hh p.1 p.2, ?_⟩
  · show ψ ((BordismB.cylinder X.toClosedOrientedManifold).inEnd x) =
      (BordismB.cylinder X.toClosedOrientedManifold).inEnd x
    rw [BordismB.inEnd_cylinder_apply, hψ]
    exact Prod.ext rfl (hlow _ _ hδ)
  · show ψ ((BordismB.cylinder X.toClosedOrientedManifold).outEnd y) =
      (BordismB.cylinder X.toClosedOrientedManifold).outEnd (d y)
    rw [BordismB.outEnd_cylinder_apply, BordismB.outEnd_cylinder_apply, hψ]
    exact Prod.ext rfl (hd y).symm
  · obtain ⟨F⟩ := hnull
    have hc : Continuous fun p : I × I => ((p.2, F p) : Icc (0 : ℝ) 1 × X.carrier) :=
      continuous_snd.prodMk F.continuous
    refine ⟨{ toFun := fun p => C.symm (p.2, F p)
              continuous_toFun := C.symm.continuous.comp hc
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_
              prop' := fun s t ht => ?_ }⟩
    · show C.symm (t, F (0, t)) = ψ ((BasedCobordism.product X).arc t)
      rw [F.apply_zero t]
      exact congrArg C.symm (Prod.ext rfl (hℓ t))
    · show C.symm (t, F (1, t)) = (BasedCobordism.product X).arc t
      rw [F.apply_one t]
      rfl
    · show C.symm (t, F (s, t)) = ψ ((BasedCobordism.product X).arc t)
      have e : F (s, t) = ℓ t := F.eq_fst s ht
      rw [e]
      exact congrArg C.symm (Prod.ext rfl (hℓ t))

end FloerAnalysis.Cancel

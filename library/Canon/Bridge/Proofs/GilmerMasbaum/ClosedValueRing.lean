/-
The values of one connected closed extended manifold over a subring.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyBasis

/-!
# The values of a connected closed manifold over a subring

All framed links of a connected closed manifold are read beside one surgery presentation of it.
So their values are, up to one product of powers of `η` and `κ`, in every subring of the complex
numbers that holds the parameter and its inverse.

## Main results

* `Canon.ClosedOrientedManifold.exists_functional_apply_mem`: the functional of the manifold.
* `WRT.exists_value_mem_of_connected`: the values of a connected closed extended manifold.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {a : ℂˣ} {R : Subring ℂ}

/-- The bracket of a threaded link in space lies in every subring with the parameter, its inverse
and the coefficients of the colours. -/
theorem Skein.SpaceBracket.spaceBracket_threadEach_mem (hA : (a : ℂ) ∈ R)
    (hA' : ((a⁻¹ : ℂˣ) : ℂ) ∈ R) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (P : Fin L.numComponents → ℂ[X]) (hP : ∀ c i, (P c).coeff i ∈ R) :
    spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a L P) ∈ R := by
  rw [SkeinModule.threadEach, map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_mem (Subring.prod_mem _ fun c _ => hP c (i c)) (spaceBracket_mk_mem hA hA' _)

/-- The functional of a connected closed manifold takes on all links values in one multiple
`η ^ N κ ^ s` of every subring with the parameter and its inverse. -/
theorem ClosedOrientedManifold.exists_functional_apply_mem (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {p : ℕ} (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hA : (a : ℂ) ∈ R) (hA' : ((a⁻¹ : ℂˣ) : ℂ) ∈ R) :
    ∃ (N : ℕ) (s : ℤ) (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ),
      (∀ (K : FramedLink (𝓡 3) M.carrier) v,
        M.IsPairValue p a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K)) ∧
      ∀ K : FramedLink (𝓡 3) M.carrier, ∃ r ∈ R, Φ (SkeinModule.mk M.orientation ℂ a K) =
        LinkDiagram.so3Eta p a ^ N * LinkDiagram.bhmvKappa p a ^ s * r := by
  obtain ⟨D₀, S₀, h₀⟩ := M.exists_isLinkPresentedBy (FramedLink.emptyLink (𝓡 3) M.carrier)
  obtain ⟨G, τ, ψ, σ, ht, g, -⟩ := h₀.exists_presentation (a := a) hp
  obtain ⟨Φ, hΦ⟩ := g.exists_presentationFunctional hp ha ht
  refine ⟨1 + G.numComponents, -(IntegralForm.signature G.linkingMatrix), Φ,
    fun K v hv => hv.eq_apply hp ha ht g hΦ, fun L => ?_⟩
  obtain ⟨D, -, g', -, hoff⟩ := g.exists_general_position g.isSurgeryExchange.target_tubes L
  obtain ⟨Ψ, hΨ⟩ := g'.exists_presentationFunctional hp ha ht
  obtain ⟨K, ι, hd, hK⟩ := g'.exists_reading L hoff
  obtain rfl := hΦ.eq hp ha ht g ht g' hΨ
  have hd' : Disjoint K.image G.toFramedLink.image := G.image_toFramedLink.symm ▸ hd
  refine ⟨Skein.SpaceBracket.spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a
    (K.union G.toFramedLink hd') (Fin.append (fun _ => X) fun _ => Skein.levelKirbyColour a p)),
    ?_, ?_⟩
  swap
  · rw [← SkeinModule.threadEach_X]
    exact hΨ.apply_threadEach_of_band_eq g' K hd' L ι hK fun _ => X
  refine Skein.SpaceBracket.spaceBracket_threadEach_mem hA hA' _ _ (Fin.addCases (fun j i => ?_)
    fun j i => ?_)
  · simp only [Fin.append_left, coeff_X]
    split_ifs <;> simp [one_mem, zero_mem]
  · rw [Fin.append_right]
    exact Skein.coeff_levelKirbyColour_mem hA hA' p i

end Canon

namespace WRT

open BordismB

variable {p : ℕ} {A : ℂˣ} {R : Subring ℂ} {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

/-- The values of the links of a connected closed extended manifold lie in one multiple
`η ^ N κ ^ s` of every subring with `A` and its inverse. -/
theorem exists_value_mem_of_connected (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hR : (A : ℂ) ∈ R) (hR' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R) (X : ExtendedBordismB E E')
    [ConnectedSpace X.toBordismB.carrier] :
    ∃ (N : ℕ) (s : ℤ), ∀ (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      IsExtendedValue p A X L z → ∃ r ∈ R, z = eta p A ^ N * kappa p A ^ s * r := by
  choose θ hθ using fun W => ((Canon.exists_bhmv_tqft_proved _ hp A hA).1 W).exists
  have : IsEmpty E.surface.toOther.carrier := inferInstanceAs (IsEmpty E.surface.carrier)
  have : IsEmpty E'.surface.toOther.carrier := inferInstanceAs (IsEmpty E'.surface.carrier)
  set B := X.toOtherWeighted.bordism.withEmptySource.withEmptyTarget with hB
  obtain ⟨C, κ, hκ⟩ := Canon.Bordism.exists_closedOrientedManifold_diffeomorph B
  have : ConnectedSpace B.carrier := X.toBordismB.toOtherDiffeomorph.surjective.connectedSpace
    X.toBordismB.toOtherDiffeomorph.continuous
  have : ConnectedSpace C.carrier := κ.symm.surjective.connectedSpace κ.symm.continuous
  obtain ⟨N, s, Φ, hΦ, hmem⟩ := C.exists_functional_apply_mem hp hA hR hR'
  refine ⟨N, X.weight + s, fun L z hz => ?_⟩
  have hz' := hz.isThetaValue_closedLinked hp hA
  set W := closedLinked X L
  let Ψ : W.bordism.carrier ≃ₘ^∞⟮Canon.collarModel 2, 𝓡 3⟯ C.carrier := κ.symm
  let M := W.link.mapAt (f := Ψ) Ψ.injective fun _ _ => Ψ.isLocalDiffeomorph _
  obtain ⟨r, hr, e⟩ := hmem M
  refine ⟨r, hr, ?_⟩
  have hv := Canon.LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ hΦ W Ψ
    (Canon.IsOrientationPreserving.symm_diffeomorph (φ := κ) hκ) M
    (Canon.FramedLink.support_mapAt ..).symm
  rw [← ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).unique hz' (hθ W)] at hv
  rw [hv, e, kappa_eq_bhmvKappa, eta_eq_so3Eta,
    zpow_add₀ (Canon.LinkDiagram.bhmvKappa_ne_zero hA hp)]
  rw [show W.weight = X.weight from rfl]
  ring

end WRT

end

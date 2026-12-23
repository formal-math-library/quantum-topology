/-
Skein modules and characters of fillings of the torus knots `T(2, 2n+1)`, through the other
part of the library.
-/
import Canon.Bridge.Proofs.Knot.TorusKnotSurgery
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.CharacterVariety.Character
import Canon.Lemmas.CharacterVariety.ComponentTransport
import Canon.Other.Proofs.Skein.TorusKnotSurgery.Proofs
import Canon.Skein.TorusKnotFilling

/-!
# Fillings of `T(2, 2n+1)` through the other part of the library

A surgery on the torus knot `T(2, 2n+1)` in any universe is carried to one on a manifold in
`Type`, on the standard torus knot of the other part of the library, whose count of characters and dimension
of the skein module then hold for it.

## Main results

* `Skein.OtherBridge.finrank_skeinModule_torusKnot_surgery_of_equiv`: the theorem of Detcherry,
  Kalfagianni and Sikora, given the identification of the two skein modules on models in `Type`.
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Canon

/-- Smooth surgery is carried along an orientation preserving diffeomorphism of the result. -/
theorem IsSmoothRationalSurgery.comp_diffeomorph {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {o : ManifoldOrientation (𝓡 3) N} {o' : ManifoldOrientation (𝓡 3) N'} {K : Set SphereThree}
    {p q : ℤ} (h : IsSmoothRationalSurgery o K p q) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N')
    (hΦ : IsOrientationPreserving o o' Φ) : IsSmoothRationalSurgery o' K p q := by
  obtain ⟨τ, σ, ψ, h⟩ := h
  obtain ⟨e, f, hef, hglue⟩ := h.gluing
  refine ⟨τ, Φ ∘ σ, Φ ∘ ψ, h.tube, Φ.toHomeomorph.isOpenEmbedding.comp h.newTube_isOpenEmbedding,
    fun x => (h.newTube_isLocalDiffeomorph x).comp _ _ (Φ.isLocalDiffeomorph _),
    Φ.contMDiff.comp_contMDiffOn h.contMDiffOn,
    fun x hx y hy e => h.injOn hx hy (Φ.injective e), ?_, fun x hx => ?_,
    e, f, hef, fun z u r hr => congrArg Φ (hglue z u r hr)⟩
  · rw [Set.image_comp, h.image_compl, Set.image_compl_eq (f := ⇑Φ) Φ.bijective, ← Set.range_comp]
    rfl
  · exact PreservesOrientationAt.comp (g := Φ) (f := ψ) (hΦ _) (h.orientation x hx)
      (Φ.contMDiff.mdifferentiableAt (by simp))
      ((h.contMDiffOn.contMDiffAt (h.isClosed_knot.isOpen_compl.mem_nhds hx)).mdifferentiableAt
        (by simp))

end Canon

namespace Manifold3

/-- Oriented surgery on a link in a compact 3-manifold gives a compact manifold. -/
theorem IsOrientedDehnSurgery.compactSpace {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery oY T p q oM) : CompactSpace M := by
  obtain ⟨hT2, -, e, h', r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := h
  exact SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

end Manifold3

namespace CharacterVariety

/-- The characters of isomorphic groups correspond. -/
def characterSetCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    characterSet G ≃ characterSet H where
  toFun χ := ⟨χ.1 ∘ e.symm, comp_mem_characterSet e.symm.toMonoidHom χ.2⟩
  invFun χ := ⟨χ.1 ∘ e, comp_mem_characterSet e.toMonoidHom χ.2⟩
  left_inv χ := Subtype.ext (funext fun g => by simp)
  right_inv χ := Subtype.ext (funext fun g => by simp)

/-- The character variety of the other part of the library is the set of characters. -/
theorem characterVariety_eq_characterSet (G : Type*) [Group G] :
    Canon.CharacterVariety.characterVariety G = characterSet G := rfl

end CharacterVariety

namespace Skein.OtherBridge

/-- **Skein modules of Dehn fillings of `T(2,2n+1)`**, given for each closed oriented 3-manifold
over `ℝ³` in `Type` an isomorphism of the skein modules of the two parts of the library. -/
theorem finrank_skeinModule_torusKnot_surgery_of_equiv
    (hequiv : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (o : Manifold.Orientation (𝓡 3) N), Nonempty
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ≃ₗ[RatFunc ℚ]
          Canon.SkeinModule o.toOther (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)))
    (n : ℕ) (hn : 1 ≤ n) (p q : ℤ)
    (hpq : IsCoprime p q) (h4 : (4 : ℤ) ∣ p → Int.gcd p (2 * n + 1) = 1)
    (hp : p ≠ 0) (hslope : p ≠ (4 * n + 2) * q)
    (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h))
    (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    (x : M) :
    (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
      ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
        torusKnotFillingTau n p q * n + 1 + ⌊(|p| : ℚ) / 2⌋ := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  obtain ⟨N, _, _, _, _, _, o', Φ, hΦ⟩ := exists_euclidean_model (finrank_euclideanSpace_fin) oM
  have hs := (hM.isSmoothRationalSurgery_torusKnot hT).comp_diffeomorph Φ
    ((oM.preserves_toOther_iff o' Φ).2 hΦ)
  obtain ⟨hfin, hmod, hrank, hval⟩ := Canon.torusKnot_surgery_skeinModule_finrank_proved n p q hn
    hpq (fun h => Int.isCoprime_iff_gcd_eq_one.2 (h4 h)) hp hslope N o'.toOther (Φ x) hs
  let e : FundamentalGroup M x ≃* FundamentalGroup N (Φ x) := MulEquiv.ofBijective _
    (Canon.bijective_fundamentalGroup_map_homeomorph Φ.toHomeomorph x)
  have hc : (CharacterVariety.characterSet (FundamentalGroup M x)).ncard =
      Nat.card (Canon.CharacterVariety.characterVariety (FundamentalGroup N (Φ x))) := by
    rw [← Nat.card_coe_set_eq, CharacterVariety.characterVariety_eq_characterSet]
    exact Nat.card_congr (CharacterVariety.characterSetCongr e)
  obtain ⟨ε⟩ := hequiv N o'
  let η := (SkeinModule.mapEquiv (R := RatFunc ℚ)
    (A := Units.mk0 RatFunc.X RatFunc.X_ne_zero) Φ hΦ).trans ε
  refine ⟨?_, Module.Finite.equiv η.symm, ?_, ?_⟩
  · exact Set.finite_coe_iff.1 ((CharacterVariety.characterSetCongr e).finite_iff.2 hfin)
  · rw [hc, η.finrank_eq, hrank]
  · have hfloor : ⌊(|p| : ℚ) / 2⌋ = |p| / 2 := by
      rw [← Int.cast_abs, ← Nat.cast_two (R := ℚ), Rat.floor_intCast_div_natCast, Nat.cast_two]
    rw [hc, hval, torusKnotFillingTau, hfloor]
    simp only [← Int.not_even_iff_odd, even_iff_two_dvd, ite_not]
    split_ifs <;> push_cast <;> ring

end Skein.OtherBridge

/-
The fillings of the covers of the glued space of a slice pretzel knot.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceFilling
import Canon.Bridge.Proofs.CassonGordon.SmoothCovering
import Canon.Bridge.Proofs.Knot.PretzelCoverModel
import Canon.Bridge.Proofs.Knot.PretzelNormalForm
import Canon.Lemmas.CassonGordon.SliceBound.SmoothSlice
import Canon.Lemmas.Knot.PretzelCover.Homology

/-!
# Fillings of the covers of the glued space

Let `K = P(p, q, -r)` be slice, all three parameters odd and `r (p + q) ≠ p q`.  The mirror image
of `K` is `P(-p, -q, r)`, whose double branched cover is the glued space of parameters `q, p, -r`.
Pushed along that diffeomorphism, the fillings of a slice disc give a subgroup `L` of the first
homology of the glued space of square order dividing the order and, for every character of prime
power order killing `L`, bounded fillings of every smooth manifold which covers the glued space
with its holonomy: a covering map is made smooth without changing the holonomy.

## Main results

* `Knot.IsPretzel.exists_coverFillings`.
-/

open Metric Function Topology CategoryTheory AlgebraicTopology TopManifold CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open PretzelCover

/-- **Fillings over the glued space.**  See the module docstring. -/
theorem IsPretzel.exists_coverFillings {p q r : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsPretzel [p, q, -r] K)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) (hD : r * (p + q) ≠ p * q) (hK : IsSlice K) :
    ∃ (σ : ℝ) (_ : 0 < σ) (_ : σ < 1) (L : AddSubgroup (firstHomology σ ![q, p, -r])),
      Nat.card L ^ 2 ∣ Nat.card (firstHomology σ ![q, p, -r]) ∧
      ∀ (P a : ℕ), P.Prime → ∀ ψ : firstHomology σ ![q, p, -r] →+ ZMod (P ^ (a + 1)),
        Surjective ψ → (∀ x ∈ L, ψ x = 0) →
        ∃ (b : ℕ) (_ : NeZero (P ^ (b + 1))) (ι : ZMod (P ^ (a + 1)) →+ ZMod (P ^ (b + 1))),
          a ≤ b ∧ Injective ι ∧
          ∀ (E : Type) [TopologicalSpace E] [T2Space E]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [IsManifold (𝓡 3) ∞ E]
            [MulAction (Multiplicative (ZMod (P ^ (b + 1)))) E],
            (∀ g : Multiplicative (ZMod (P ^ (b + 1))),
              ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : E → E)) →
            ∀ (π : C(E, space σ ![q, p, -r]))
              (hπ : IsQuotientCoveringMap π (Multiplicative (ZMod (P ^ (b + 1)))))
              (x₀ : space σ ![q, p, -r]) (e₀ : π ⁻¹' {x₀}),
              (∀ γ : FundamentalGroup (space σ ![q, p, -r]) x₀,
                hπ.fundamentalGroupToMulOpposite e₀ γ = MulOpposite.op (Multiplicative.ofAdd
                  (ι (ψ (intLoopClass x₀ (Additive.ofMul γ)))))) →
              ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z)
                (_ : MulAction (Multiplicative (ZMod (P ^ (b + 1)))) Z)
                (_ : ContinuousConstSMul (Multiplicative (ZMod (P ^ (b + 1)))) Z)
                (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
                (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N) (_ : IsManifold (𝓡 4) ∞ N)
                (_ : MulAction (Multiplicative (ZMod (P ^ (b + 1)))) N)
                (F : CoverFilling (Multiplicative (ZMod (P ^ (b + 1)))) E Z N),
                F.IsBounded P (P ^ (b + 1)) := by
  -- the mirror image, with its parameters rotated
  have hmir : IsPretzel [-q, r, -p] K.sphereMirror := by
    have hm : IsPretzel [-p, -q, r] K.sphereMirror := by simpa using h.sphereMirror
    exact hm.of_isRotated ⟨1, rfl⟩
  have hKm : IsSlice K.sphereMirror := isSlice_sphereMirror_iff.2 hK
  obtain ⟨C⟩ := CutOut.nonempty K.sphereMirror
  obtain ⟨σ, hσ, hσ1, hΦ⟩ := hmir.exists_diffeomorph_rootCover hq.neg hr hp.neg C
  have hpar : mirrored ![-q, r, -p] = ![q, p, -r] := by
    ext i; fin_cases i <;> simp [mirrored]
  rw [hpar] at hΦ
  refine ⟨σ, hσ, hσ1, ?_⟩
  let _ := chartedSpace (p := ![q, p, -r]) hσ hσ1
  obtain ⟨Φ⟩ := hΦ
  have := pathConnectedSpace_space hσ hσ1 (p := ![q, p, -r])
  have : PathConnectedSpace ↥(C.rootCover 2) :=
    Φ.toHomeomorph.surjective.pathConnectedSpace Φ.continuous
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (space σ ![q, p, -r]))
  have hne : (![q, p, -r] 0 * ![q, p, -r] 1 + ![q, p, -r] 1 * ![q, p, -r] 2 +
      ![q, p, -r] 2 * ![q, p, -r] 0) ≠ 0 := by
    show q * p + p * -r + -r * q ≠ 0
    exact fun h0 => hD (by linear_combination -h0)
  obtain ⟨hfin, -, -⟩ := exists_homology_generators hσ hσ1 y₀ hne
  let H₁ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  let e : firstHomology σ ![q, p, -r] ≃+ H₁.obj (TopCat.of ↥(C.rootCover 2)) :=
    (H₁.mapIso (TopCat.isoOfHomeo Φ.toHomeomorph)).toLinearEquiv.toAddEquiv
  have : Finite (H₁.obj (TopCat.of ↥(C.rootCover 2))) := Finite.of_equiv _ e.toEquiv
  obtain ⟨L, hL, hfill⟩ := exists_sliceCharacterFilling C hKm.isTopologicallySliceKnot
  refine ⟨L.comap e.toAddMonoidHom, ?_, fun P a hP ψ hψ hkill => ?_⟩
  · rw [Nat.card_congr e.toEquiv, show Nat.card (L.comap e.toAddMonoidHom) = Nat.card L from
      Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)]
    exact hL
  obtain ⟨b, hb, ι, hab, hι, hF⟩ := hfill P a hP (ψ.comp e.symm.toAddMonoidHom)
    (hψ.comp e.symm.surjective) fun x hx => hkill _ (by simpa using hx)
  refine ⟨b, hb, ι, hab, hι, fun E _ _ _ _ _ hsmul π hπ x₀ e₀ hmon => ?_⟩
  have := hπ.toContinuousConstSMul
  have : CompactSpace (space σ ![q, p, -r]) :=
    isCompact_iff_compactSpace.1 (isCompact_space hσ hσ1)
  -- a smooth covering of the root cover with the same holonomy
  obtain ⟨π', hπ', y, e', hd, -, hy⟩ := exists_smooth_covering hsmul hπ Φ.toHomeomorph e₀
    (fun z => Multiplicative.ofAdd (ι z)) (fun c => ψ (e.symm c)) fun γ => by
      show _ = MulOpposite.op (Multiplicative.ofAdd (ι (ψ (e.symm (e _)))))
      rw [e.symm_apply_apply]
      exact hmon γ
  exact hF E π' hπ' hd y e' hy

end Knot

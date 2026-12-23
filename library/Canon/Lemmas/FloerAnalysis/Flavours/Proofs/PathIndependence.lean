/-
Independence of the path without the degeneration parities.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularContinuation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation

/-!
# Continuation is a bijection of chains

The solutions of index zero of a generic family between two regular paths give coefficients that
are triangular for the order by non-negative domains of index zero, so a bijective chain map.  It
carries one homology to the other whether or not the differentials square to zero: on hat and `+`
for a set of generators with a domain antichain, in every flavour when the antichain is strong
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 4.1 and p.52).

## Main results

* `FloerAnalysis.AnalyticData.nonempty_levelHomology_equiv_of_antichain`: hat and `+`.
* `FloerAnalysis.AnalyticData.nonempty_levelHomology_equiv_of_strongAntichain`: every flavour.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k) {S : Set D.Generator}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁)

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ in
/-- The counts of a set with a domain antichain commute with the numbers of solutions. -/
private theorem convolve_pointCount (hanti : FlavourLevels.HasDomainAntichain D S)
    (hS : FlavourLevels.IsClassClosed D S)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hjoin : Continuation.IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
        Continuation.IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u) :
    FlavourLevels.convolve (fun a b : S => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1)
        (FlavourLevels.setCount D m J₁ S) =
      FlavourLevels.convolve (FlavourLevels.setCount D m J₀ S)
        (fun a b : S => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1) := by
  have := D.finite_generator
  have : Finite S := Subtype.finite
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti
  have hnn : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (x y : Gen D.lower D.upper) (φ : Cls D.lower D.upper x y),
        (Orbits D.lower D.upper J φ).Nonempty → ∀ n,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → 0 ≤ n := by
    rintro J hJ x y φ ⟨-, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  exact funext fun x => funext fun y => funext fun n =>
    (hN.convolve_comm D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (D.w_notMem m)
      (fun a b ha hc => (hS a b hc).1 ha)
      (fun a ha b hb r => A.finite_levelDisc hp hp' hJ₀ hr₀ hk m hw hanti ha hb r)
      (fun a ha b hb r => A.finite_levelDisc hp hp' hJ₁ hr₁ hk m hw hanti ha hb r)
      (hnn hJ₀) (hnn hJ₁) x y n).symm

include A hp hp' hk hJ₀ hr₀ hJ₁ hr₁ in
/-- **Two regular paths have isomorphic hat and plus homology** on a closed set with a domain
antichain. -/
theorem nonempty_levelHomology_equiv_of_antichain (hanti : FlavourLevels.HasDomainAntichain D S)
    (hS : FlavourLevels.IsClassClosed D S) {f : Flavour} (hf : BddBelow f.levels) :
    Nonempty (levelHomology (FlavourLevels.setCount D m J₀ S) f.levels ≃ₗ[(ZMod 2)[X]]
      levelHomology (FlavourLevels.setCount D m J₁ S) f.levels) := by
  have := D.finite_generator
  have : Finite S := Subtype.finite
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨wt, hwt⟩ := A.exists_weight_lt hk m hjoin hK ⊥ hanti.eq_zero
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti
  exact FlavourLevels.nonempty_linearEquiv_of_triangular_zero (e := Equiv.refl S) (E := wt)
    (FlavourLevels.setCount_of_neg m J₀ S) (FlavourLevels.setCount_of_neg m J₁ S)
    (fun _ _ _ hn => hN.pointCount_of_neg _ _ hn)
    (A.convolve_pointCount hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hanti hS hjoin hK hreg)
    (fun x => by rw [Equiv.refl_apply,
      A.pointCount_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti x.2]; exact isUnit_one)
    (fun x y h => (hwt x y 0 (zero_mem _) h).imp_left And.left) hf

include A hp hp' hk hJ₀ hr₀ hJ₁ hr₁ in
/-- **Two regular paths have isomorphic homology of every flavour** on a closed set with a strong
domain antichain. -/
theorem nonempty_levelHomology_equiv_of_strongAntichain
    (hanti : FlavourLevels.HasStrongDomainAntichain D S) (hS : FlavourLevels.IsClassClosed D S)
    (f : Flavour) :
    Nonempty (levelHomology (FlavourLevels.setCount D m J₀ S) f.levels ≃ₗ[(ZMod 2)[X]]
      levelHomology (FlavourLevels.setCount D m J₁ S) f.levels) := by
  have := D.finite_generator
  have : Finite S := Subtype.finite
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨wt, hwt⟩ := A.exists_weight_lt hk m hjoin hK (S := S) ⊤ hanti.eq_zero
  exact FlavourLevels.nonempty_linearEquiv_of_triangular
    (A.hasFiniteSupport_setCount hp hp' hk m hanti hJ₀ hr₀)
    (A.hasFiniteSupport_setCount hp hp' hk m hanti hJ₁ hr₁)
    (A.hasFiniteSupport_pointCount hp hp' hk m hanti hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg)
    (A.convolve_pointCount hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hanti.hasDomainAntichain hS hjoin hK hreg)
    (e := Equiv.refl S) (E := wt)
    ⟨fun x => by
      rw [Equiv.refl_apply,
        A.pointCount_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti.hasDomainAntichain x.2]
      exact isUnit_one,
    fun x y n h => hwt x y n (AddSubmonoid.mem_top n) h⟩ f

end FloerAnalysis.AnalyticData

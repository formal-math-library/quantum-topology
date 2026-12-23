/-
Sequences of holomorphic curves for almost complex structures that tend to that of a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.Basic
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Convergence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Pieces

/-!
# Curves of nearby structures

Contact forms with tamed almost complex structures tend to a contact form with a compatible
structure, and the short closed orbits stay the same.  We consider sequences of holomorphic curves
for these structures, and coordinates near a closed orbit for all structures of the sequence.

## Main definitions

* `EmbeddedContact.cylinderCurrent q`: the cylinders over the orbits of an orbit set.
* `EmbeddedContact.HasTamedIndex α J α' X' p m 𝒞 I`: the index of a current of a tamed structure.
* `EmbeddedContact.IsNearSequence o α J L α' X'`: these structures.
* `EmbeddedContact.TendstoCurrent α J α' X' v P N 𝒟`: the curves `v n` tend to the current `𝒟`, and
  beyond all heights to cylinders.
* `EmbeddedContact.Ends.TendstoChart α J σ C θ U K Φ α' X' K' Φ'`: fibred charts for all structures.
* `EmbeddedContact.HasCharts α J α' X' C`: such charts exist near the orbit `C`.
-/

open Filter Set Topology FarFloer.Taubes
open scoped Manifold ContDiff

noncomputable section

namespace EmbeddedContact

/-- The cylinders over the orbits of the orbit set `q`, with their multiplicities. -/
def cylinderCurrent {M : Type*} (q : Set M →₀ ℕ) : Set (ℝ × M) →₀ ℕ :=
  q.mapDomain fun C => univ ×ˢ C

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The contact forms `α' n` with the tamed structures `X' n` tend to the pair `(α, J)`, and they
have the same closed orbits of periods below `L`. -/
structure IsNearSequence (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (L : ℝ)
    (α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space) : Prop extends
    TendstoStructure α (complexStructure α J) α' X' where
  isContactForm (n : ℕ) : Manifold3.IsContactForm o (α' n)
  isTamedStructure (n : ℕ) : IsTamedStructure (α' n) (X' n)
  isReebOrbit_iff (n : ℕ) (γ : ℝ → M) (T : ℝ) : T < L →
    (Manifold3.IsReebOrbit (α' n) γ T ↔ Manifold3.IsReebOrbit α γ T)

variable (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The components of the current `𝒞` are holomorphic curves for the structure `X'`, they go from
the orbit set `p` to the orbit set `m`, and their index is `I`, if the indices of the closed orbits
are those for `α` and `J`. -/
def HasTamedIndex (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X' : M → ℝ × Space →L[ℝ] ℝ × Space) (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (I : ℤ) :
    Prop :=
  ∃ (ψ : (x : M) → TangentSpace (𝓡 3) x) (v : ↥𝒞.support → Parametrisation M),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
    (∀ x, α x (fun _ => ψ x) = 0) ∧
    (∀ k, (v k).IsTamedCurve α' X' ∧ (v k).image = (k : Set (ℝ × M))) ∧
    HasFamilyEnds α' v (fun k => 𝒞 (k : Set (ℝ × M))) p m ∧
    HasFamilyIndex α J ψ v (fun k => 𝒞 (k : Set (ℝ × M))) p m I

/-- The curves `v n` for the structures `X' n` have the ends `P` at plus infinity and `N` at minus
infinity.  On compact sets they tend to the current `𝒟`, and at heights that tend to plus or minus
infinity to the cylinders over `P` and `N`. -/
structure TendstoCurrent (α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space) (v : ℕ → Parametrisation M) (P N : Set M →₀ ℕ)
    (𝒟 : Set (ℝ × M) →₀ ℕ) : Prop where
  isTamedCurve (n : ℕ) : (v n).IsTamedCurve (α' n) (X' n)
  hasEnds (n : ℕ) : (v n).HasEnds (α' n) P N
  exists_isBrokenLimit : ∃ c : ℕ → (ℂ → ℝ × M) → ℤ,
    (∀ n, IsIntersectionCount (α' n) (v n) (c n) ∧ IsDiscCount (v n).image (c n)) ∧
      IsBrokenLimit α (complexStructure α J) (fun n => (v n).image) c (k := 1) (fun _ _ => 0)
        (fun _ => 𝒟) ![N, P]

/-- The fibred charts `Φ' n` near the closed orbit `C` for the structures `X' n` tend to the chart
`Φ` for the pair `(α, J)`, and cover a common neighbourhood of the orbit.  They lie in `U`, the
orbit is nondegenerate with the rotation number `θ` for all structures, and the derivatives are
uniformly bounded. -/
structure Ends.TendstoChart (σ : ℤˣ) (C : Set M) (θ : ℝ) (U : Set M)
    (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (Φ : ℝ × ℝ × ℂ → ℝ × M)
    (α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space) (K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ)
    (Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M) : Prop extends
    IsFibredChart α (complexStructure α J) σ C K Φ where
  hasRotation : HasRotation K θ
  isNondegenerateTube (N : ℕ) : IsNondegenerateTube N K
  forall_isFibredChart (n : ℕ) : IsFibredChart (α' n) (X' n) σ C (K' n) (Φ' n)
  forall_hasRotation (n : ℕ) : HasRotation (K' n) θ
  forall_isNondegenerateTube (n N : ℕ) : IsNondegenerateTube N (K' n)
  tendsto (p : ℝ × ℝ × ℂ) : ‖p.2.2‖ < 1 →
    Tendsto (fun q : ℕ × ℝ × ℝ × ℂ => Φ' q.1 q.2) (atTop ×ˢ 𝓝 p) (𝓝 (Φ p))
  mem (p : ℝ × ℝ × ℂ) : ‖p.2.2‖ < 1 → (Φ p).2 ∈ U ∧ ∀ n, (Φ' n p).2 ∈ U
  eventually_exists (r : ℝ) : 0 < r → ∃ W ∈ 𝓝ˢ C, ∀ᶠ n in atTop, ∀ (s : ℝ), ∀ x ∈ W,
    ∃ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < r ∧ Φ' n p = (s, x)
  exists_norm_le : ∃ B : ℝ, ∀ (n : ℕ) (p : ℝ × ℝ × ℂ), ‖p.2.2‖ < 1 →
    ‖fderiv ℝ (K' n) p.2‖ ≤ B ∧
      ∀ w, metricLength α J (Φ' n p).2 (chartDeriv (Φ' n) p w) ≤ B * ‖w‖

/-- In each neighbourhood of the closed orbit `C` there are fibred charts for all structures of the
sequence that tend to one for the pair `(α, J)`. -/
def HasCharts (α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space) (C : Set M) : Prop :=
  ∀ U ∈ 𝓝ˢ C, ∃ θ K Φ K' Φ', Ends.TendstoChart α J 1 C θ U K Φ α' X' K' Φ'

end EmbeddedContact

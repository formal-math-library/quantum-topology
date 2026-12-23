/-
Seifert blocks under the hypotheses of the semiclassical limit.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertBase
import Canon.Bridge.Proofs.Manifold3.SeifertBlocksGroup
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Main
import Canon.Bridge.Proofs.Manifold3.SeifertProjectiveMany.Main
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.Rigidity
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Blocks
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Euler

/-!
# Seifert blocks under the hypotheses of the semiclassical limit

A closed oriented Seifert fibred 3-manifold with finitely many gauge classes of flat
`SU(2)`-connections, one of them irreducible, has Seifert blocks with three multiplicities at
least `2` and non-zero Euler number.

## Main results

* `Manifold3.SeifertBlocks.IsPresentation.two_le`: irreducibility forces multiplicities `≥ 2`.
* `Manifold3.exists_seifertBlocks_of_finite_gauge_classes`.
-/

open Set Topology
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- An element of square one of `SU(2)` is central. -/
theorem commute_of_mul_self_eq_one (g : specialUnitaryGroup (Fin 2) ℂ) (hg : g * g = 1)
    (g' : specialUnitaryGroup (Fin 2) ℂ) : Commute g g' := by
  apply injective_specialUnitaryToQuaternion
  rw [map_mul, map_mul]
  have h : specialUnitaryToQuaternion g * specialUnitaryToQuaternion g = 1 := by
    rw [← map_mul, hg, map_one]
  rcases mul_self_eq_one_iff.1 h with h' | h' <;> simp [h']

end Gauge

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- If some flat connection is irreducible, none of the three multiplicities of Seifert blocks
is one: a multiplicity one makes a generator a power of the central fibre. -/
theorem SeifertBlocks.IsPresentation.two_le {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b}
    {x₀ : M} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}
    (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    {φ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∃ u w, ¬ Commute (φ u) (φ w)) (i : Fin 3) : 2 ≤ β i := by
  by_contra hlt
  have h1 : β i = 1 := by have := hβ i; omega
  obtain ⟨u, w, hne⟩ := hφ
  refine hne (P.commute_map φ ?_ u w)
  have hx : ∀ j, Commute (x i) (x j) := fun j => by
    have hi := (P.relation i).2
    rw [h1, zpow_one] at hi
    rw [eq_inv_of_mul_eq_one_left hi]
    exact ((P.relation j).1.zpow_left _).inv_left
  refine Commute.map ?_ φ
  fin_cases i
  · exact hx 1
  · exact (hx 0).symm
  · have h1' : x 1 = (x 0)⁻¹ * (x 2)⁻¹ := by
      rw [← mul_inv_rev, eq_inv_iff_mul_eq_one, ← mul_assoc]
      have := P.prod_eq_one
      calc x 1 * x 2 * x 0 = (x 0)⁻¹ * (x 0 * x 1 * x 2) * x 0 := by group
        _ = 1 := by rw [this, mul_one, inv_mul_cancel]
    rw [h1']
    exact (Commute.refl _).inv_right.mul_right (hx 0).symm.inv_right

/-- **Seifert blocks of the rigid case.**  Finitely many gauge classes of flat connections, one of
them irreducible, give a Seifert fibred manifold Seifert blocks with three multiplicities at least
`2` and non-zero Euler number. -/
theorem exists_seifertBlocks_of_finite_gauge_classes
    (hM : Nonempty (SeifertFibration M))
    (hfin : ∃ T : Finset (Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)),
      ∀ A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
        ∃ B ∈ T, Gauge.GaugeEquivalent A B)
    (hirr : ∃ A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible) :
    ∃ α β a b : Fin 3 → ℤ, Nonempty (SeifertBlocks o α β a b) ∧ (∀ i, 2 ≤ β i) ∧
      Gauge.SeifertLeadingTerm.eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0 := by
  obtain ⟨S⟩ := hM
  have hfin' := Gauge.exists_finset_monoidHom_of_finite_gauge_classes (by simp) hfin
  have hirr' := Gauge.exists_not_commute_of_exists_isIrreducible hirr
  have hblocks : ∃ α β a b : Fin 3 → ℤ, Nonempty (SeifertBlocks o α β a b) ∧ ∀ i, 0 < β i := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    rcases S.sphere_or_projectivePlane_of_finite_representations x (hfin' x) with h | h
    · obtain ⟨α, β, a, b, hb, hpos, -⟩ := S.exists_seifertBlocks o h
        (S.encard_compl_regularPart_eq_three o h (hfin' x) (hirr' x)).1.le
      exact ⟨α, β, a, b, hb, hpos⟩
    · have hle : S.regularPartᶜ.encard ≤ 1 :=
        S.encard_compl_regularPart_le_one_of_projectivePlane o h (hfin' x)
      rcases S.exists_isSeifertManifold_or_commute_of_projectivePlane o h hle
        Gauge.commute_of_mul_self_eq_one with ⟨r, hlen, hr⟩ | hc
      · obtain ⟨r₀, r₁, r₂, rfl⟩ := List.length_eq_three.1 hlen
        obtain ⟨α, a, b, hb, -⟩ := exists_seifertBlocks_of_isSeifertManifold o ![r₀, r₁, r₂] hr
        exact ⟨α, _, a, b, hb, fun i => by exact_mod_cast Rat.pos _⟩
      · obtain ⟨φ, u, w, hne⟩ := hirr' x
        exact absurd (hc x φ u w) hne
  obtain ⟨α, β, a, b, ⟨B⟩, hpos⟩ := hblocks
  refine ⟨α, β, a, b, ⟨B⟩, ?_, ?_⟩
  · obtain ⟨-, x₀, h, x, P⟩ := B.exists_isPresentation hpos
    obtain ⟨φ, hφ⟩ := hirr' x₀
    exact P.two_le hpos hφ
  · exact B.eulerSum_ne_zero_of_finite_gauge_classes hpos hfin

end Manifold3

end

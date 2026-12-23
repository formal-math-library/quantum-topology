/-
Each 3-manifold has one value of the invariant of a group at a level.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelValue
import Canon.Bridge.Proofs.WRT.PerturbativePSU.HandleSlide
import Canon.Bridge.Proofs.WRT.PerturbativePSU.LevelValue

/-!
# The invariant of a group at a level is one number

`WRT.Lie.IsLevelValue` and `WRT.IsPSUValue` are relations between a 3-manifold and a number: the
number is the value of the surgery formula on some presentation, computed in some module.  For the
simply connected group at every level, and for `PSU(n)` at every `r > n` prime to `n`, each closed
connected oriented 3-manifold has exactly one such number.  For the simply connected group the
values by which the formula divides, those of the unknots with framing `1` and `-1`, are not zero.

## Main results

* `Checks.LevelInvariant.existsUnique_isLevelValue`
* `Checks.LevelInvariant.linkValue_curl_ne_zero`
* `Checks.LevelInvariant.existsUnique_isPSUValue`
-/

noncomputable section

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant WRT WRT.Lie

namespace Checks.LevelInvariant

section SimplyConnected

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- **The denominators of the surgery formula.**  In every module with the weights of the level
the values of the colour of the level on the unknots with framing `1` and `-1` are not zero. -/
theorem linkValue_curl_ne_zero {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hC : C.IsSimple)
    (h : IsLevelValue.IsModule C k ρ col w₀) (b : Bool) :
    IsLevelValue.linkValue C k ⊤ ρ col (braiding C ratParam ρ ρ w₀)
      ([(0, b)] : List (Fin (2 - 1) × Bool)) ≠ 0 := by
  have hs := (Export.isStrongKirbyColor_levelColour hC h.1 h.2.2).2.2.2 N ρ col w₀ h.1 h.2.1
    (fun μ hμ => h.2.2 (by_contra fun hn => hμ (if_neg fun h' => hn h'.1)))
  cases b
  exacts [hs.2.1, hs.1]

/-- **The invariant of a simply connected group at a level**: every closed connected oriented
3-manifold has exactly one value, whatever the surgery presentation and the module. -/
theorem existsUnique_isLevelValue (hC : C.IsSimple) (hk : 0 < k) {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃! z, IsLevelValue C k ⊤ M o z := by
  obtain ⟨N, ρ, col, w₀, n, w, hmod, hw⟩ := Export.exists_isModule_isClosureSurgery hC k o
  refine ⟨_, ⟨hC, hk, fun _ => AddSubgroup.mem_top _, N, ρ, col, w₀, n, w, hmod, .inl rfl, hw,
    rfl⟩, ?_⟩
  rintro z ⟨-, -, -, N', ρ', col', w₀', n', w', hmod', -, hw', rfl⟩
  exact Export.formula_eq_of_isClosureSurgery hC hmod' hmod hw' hw

end SimplyConnected

/-- **The quantum `PSU(n)` invariant**: for `r > n` prime to `n` every closed connected oriented
3-manifold has exactly one value, whatever the surgery presentation and the module. -/
theorem existsUnique_isPSUValue {n r : ℕ} (hn : 2 ≤ n) (hr : n < r) (h : r.Coprime n) {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) : ∃! z, IsPSUValue n r M o z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + (m + 1) := ⟨r - (m + 1), by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hm : 1 ≤ m := NeZero.one_le
  have hΩ := isKirbyColour_psuColour hr h
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  obtain ⟨N, ρ, col, w₀, l, w, hmod, hw⟩ := Export.exists_isModule_isClosureSurgery
    (C := CartanDatum.typeA m) ⟨CartanDatum.isFiniteType_typeA m,
      CartanDatum.isIndecomposable_typeA hm, ⟨⟨0, hm⟩, rfl⟩⟩ k o
  obtain ⟨F, hF, hv⟩ := exists_isKirbyColourValue_formula (by omega) hΩ hmod hw ⟨Φ, hΦ⟩
  have key := isPSUValue_iff_isKirbyColourValue hr h hΩ o ⟨Φ, hΦ⟩ hF
  exact ⟨_, (key _).2 hv, fun z hz => ((key z).1 hz).unique hv⟩

end Checks.LevelInvariant

end

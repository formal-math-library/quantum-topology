/-
Classifying maps of principal bundles over compact spaces.
-/
import Canon.Lemmas.FiniteGauge.EquivariantHomotopy

/-!
# Classifying maps

Let `E` be a principal bundle with discrete group `Γ` and contractible total space.  A principal
`Γ`-bundle over a compact Hausdorff space has a classifying map to the base of `E`
(`FiniteGauge.PrincipalBundleB.exists_classifyingMap`), and any two are homotopic
(`FiniteGauge.PrincipalBundleB.homotopic_of_classifyingMap`).
-/

universe u v w

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ]

/-- A principal bundle over a compact Hausdorff base has a classifying map into every principal
bundle with contractible total space: a map `F̄` of the bases covered by a continuous map `F` of
the total spaces that commutes with the group. -/
theorem exists_classifyingMap {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {B : Type w} [TopologicalSpace B] (P : PrincipalBundleB Γ Y) (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] :
    ∃ (Fbar : C(Y, B)) (F : C(P.TotalSpace, E.TotalSpace)),
      (∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q) ∧ ∀ q, E.proj (F q) = Fbar (P.proj q) := by
  obtain ⟨F, hF⟩ := P.exists_continuousMap_smul E
  obtain ⟨h, hh⟩ := P.exists_continuousMap_proj_eq E (T := PUnit.{1})
    (F.comp ⟨Prod.snd, continuous_snd⟩) fun g _ q => hF g q
  exact ⟨h.comp ⟨fun y => (PUnit.unit, y), by fun_prop⟩, F, hF, fun q => hh PUnit.unit q⟩

/-- Two classifying maps of one bundle are homotopic. -/
theorem homotopic_of_classifyingMap {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {B : Type w} [TopologicalSpace B] (P : PrincipalBundleB Γ Y) (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] {f f' : C(Y, B)}
    {F F' : C(P.TotalSpace, E.TotalSpace)} (hF : ∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q)
    (hf : ∀ q, E.proj (F q) = f (P.proj q)) (hF' : ∀ (g : Γᵐᵒᵖ) q, F' (g • q) = g • F' q)
    (hf' : ∀ q, E.proj (F' q) = f' (P.proj q)) : f.Homotopic f' := by
  obtain ⟨h, h0, h1, hg⟩ := P.exists_homotopy_smul E F F' hF hF'
  obtain ⟨k, hk⟩ := P.exists_continuousMap_proj_eq E h hg
  refine ⟨⟨k, fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := P.isQuotientCoveringMap.surjective x
    exact (hk 0 q).symm.trans ((congrArg E.proj (h0 q)).trans (hf q))
  · obtain ⟨q, rfl⟩ := P.isQuotientCoveringMap.surjective x
    exact (hk 1 q).symm.trans ((congrArg E.proj (h1 q)).trans (hf' q))

end PrincipalBundleB

end FiniteGauge

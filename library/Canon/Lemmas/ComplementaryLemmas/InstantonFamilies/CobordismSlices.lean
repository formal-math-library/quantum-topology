/-
The slices of solutions over a cobordism of links with an arc are singular connections of the links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularCobordism.Instantons
import Canon.Lemmas.FurtherProofs.SingularCobordism.Slices
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseSigns

/-!
# Slices of solutions over a cobordism

A solution over a cobordism of links with an arc is a smooth connection of the orbifold bundle.  So
on the two ends its slices lie in the configuration spaces of the two links.

## Main result

* `ComplementaryLemmas.slice_mem_configurationSpace`: the slices on the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton Filter FurtherProofs.Orbifold
open Metric (sphere)

noncomputable section

namespace ComplementaryLemmas

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {β₁ β₀ : Form} {A : PairPath}

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **The slices of a solution over a cobordism** on the incoming and on the outgoing end are
singular connections of the two links. -/
theorem slice_mem_configurationSpace (c : CobordismData S a₁ a₀)
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) (hA : c.IsInstanton β₁ β₀ A) :
    (∀ t < 0, (A t).2 ∈ configurationSpace Γ₁.complement a₁.metric M₁) ∧
      ∀ t > 1, (A t).2 ∈ configurationSpace Γ₀.complement a₀.metric M₀ := by
  obtain ⟨-, -, hG₁, -, -, hM₁, -⟩ := a₁.isAdmissible
  obtain ⟨-, -, hG₀, -, -, hM₀, -⟩ := a₀.isAdmissible
  obtain ⟨ζ₁, hζ₁, g₁, e₁⟩ := hG₁.exists_coneMetric
  obtain ⟨ζ₀, hζ₀, g₀, e₀⟩ := hG₀.exists_coneMetric
  obtain ⟨T₁, F₁, h₁⟩ := DoubleCover.exists_isSphere g₁ (e₁.symm ▸ hG₁) hM₁
  obtain ⟨T₀, F₀, h₀⟩ := DoubleCover.exists_isSphere g₀ (e₀.symm ▸ hG₀) hM₀
  have h₁' : IsSphere Γ₁.complement a₁.metric M₁ g₁.frameMatrix F₁ fun x => x.1 := e₁ ▸ h₁
  have h₀' : IsSphere Γ₀.complement a₀.metric M₀ g₀.frameMatrix F₀ fun x => x.1 := e₀ ▸ h₀
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ := (c.isCobordismBetween e₁ e₀).exists_cobordism hζ₁ hζ₀
    hM₁ hM₀ h₁ h₀ 0 0
  borelize (ConeManifold D)
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h₁' h₀' hZ₁ hZ₀
  have hB (t : ℝ) : reference c.model M₁ M₀ β₁ β₀ t = c.model t +
      (0, Real.smoothTransition (0 - t) • (β₁ - M₁) +
        Real.smoothTransition (t - 1) • (β₀ - M₀)) := by
    rw [reference, zero_sub]
  obtain ⟨a, ha, hA'⟩ := hD.exists_isConnection hF (fun t x hx => hx.2.1) hA.1
    (hk₁.isSmoothOver_sub hF.isReading.isOpen hβ₁ hβ₀ hB hk₀ hA.2.1.1)
  have i₁ : CompactSpace (OrbifoldSpace.Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => sliceDatum (0 : SliceTerm F₁))
        (fun _ : Fin 1 => sliceDatum (0 : SliceTerm F₀)) (.inl 0)).Slice) :=
    inferInstanceAs (CompactSpace (OrbifoldSpace.Cover (𝓡 3) (sliceDatum (0 : SliceTerm F₁)).Slice))
  have i₀ : CompactSpace (OrbifoldSpace.Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => sliceDatum (0 : SliceTerm F₁))
        (fun _ : Fin 1 => sliceDatum (0 : SliceTerm F₀)) (.inr 0)).Slice) :=
    inferInstanceAs (CompactSpace (OrbifoldSpace.Cover (𝓡 3) (sliceDatum (0 : SliceTerm F₀)).Slice))
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := (hk₁.slice_eq_toForm h₁' (fun s hs x hx i => (c.model_ends.1 (s + 0) (by
      simpa using le_of_lt hs) x hx).2 i) ha hA' (t := t) (by simpa using ht)).1
    rwa [add_zero] at h1
  · have h1 := (hk₀.slice_eq_toForm h₀' (fun s hs x hx i => (c.model_ends.2 (s + 1) (by
      simpa using le_of_lt hs) x hx).2 i) ha hA' (t := t - 1) (by simpa using ht)).1
    rwa [sub_add_cancel] at h1

end ComplementaryLemmas

/-
The genus of the surface of a splitting.
-/
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# The genus of the surface of a splitting

The compact connected zero set of a regular function in an oriented three-manifold is a closed
surface of exactly one genus; it has Euler characteristic `2 - 2g`, and for genus zero it is
simply connected off each of its points.

## Main results

* `WaldhausenSphere.exists_hasGenus`: the genus exists.
* `WaldhausenSphere.HasGenus.hasEulerChar`.
* `WaldhausenSphere.HasGenus.nullhomotopic_compl`: for genus zero every loop off a point is null
  there.
-/

open Set Metric Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {g g' : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The surface of genus `g` in the sense of the first homology. -/
theorem HasGenus.isSurfaceOfType (hg : HasGenus h g) : IsSurfaceOfType g 0 {x // h x = 0} :=
  Surface.IsOfType.isSurfaceOfType hg

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A surface of genus `g` has Euler characteristic `2 - 2g`. -/
theorem HasGenus.hasEulerChar (hg : HasGenus h g) :
    HasEulerChar {x // h x = 0} (2 - 2 * (g : ℤ)) := by
  have h1 := hg.isSurfaceOfType.hasEulerChar_compl ∅
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at h1
  exact h1.of_homeomorph ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The connected edge of a compact side in an oriented manifold has a genus. -/
theorem exists_hasGenus (o : ManifoldOrientation (𝓡 3) N) (hh : IsCompactSide h)
    (hc : IsConnected {x | h x = 0}) : ∃ g, HasGenus h g := by
  obtain ⟨f, -, hf, ⟨m⟩⟩ := hh.exists_levelModel o
  let φ : m.surface.carrier ≃ₜ {x | h x = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hf))
  have : ConnectedSpace {x | h x = 0} := Subtype.connectedSpace hc
  have : ConnectedSpace m.surface.carrier :=
    φ.symm.surjective.connectedSpace φ.symm.continuous
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface m.surface
  obtain ⟨k⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  exact ⟨g, Surface.isOfType_of_homeomorph_standard (φ.symm.trans (e.toHomeomorph.trans k))⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- Off a point of a surface of genus zero every loop is null-homotopic. -/
theorem HasGenus.nullhomotopic_compl (hg : HasGenus h 0) (p : {x // h x = 0})
    (γ : C(Circle, ({p}ᶜ : Set {x // h x = 0}))) : γ.Nullhomotopic := by
  obtain ⟨x⟩ := hg.isSurfaceOfType.connectedSpace.toNonempty
  obtain ⟨a⟩ := hg.isSurfaceOfType.firstHomology x
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := id hg
  obtain rfl := Finset.card_eq_zero.1 hP
  let φ : {x // h x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ContractibleSpace ↥({φ p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    contractibleSpace_sphere_compl (mem_sphere_zero_iff_norm.1 (φ p).2)
  have : ContractibleSpace ↥({p}ᶜ : Set {x // h x = 0}) :=
    (φ.subtype (p := fun q => q ∈ ({p}ᶜ : Set {x // h x = 0}))
      (q := fun q => q ∈ ({φ p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
      fun q => by simp).contractibleSpace
  exact Circle.nullhomotopic_of_contractibleSpace γ

end WaldhausenSphere

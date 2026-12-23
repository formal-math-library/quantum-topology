/-
Surgery manifolds of framed links and integral Dehn surgery.
-/
import Canon.Kirby.SurgeryManifold
import Canon.Lemmas.FloerTheory.PoincareTopology.Proofs.Tube
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryDiffeomorph

/-!
# Surgery manifolds and integral Dehn surgery

The surgery manifold of a framed link in the 3-sphere is defined as the boundary of the 4-ball with
handles, oriented Dehn surgery by a gluing of solid tori to the complement of the link.  Surgery
manifolds are the results of the Dehn surgeries with integral coefficients: along any tube `T` of
the link that preserves orientation, the coefficient of a component is its framing minus its linking
number with the parallel of `T`.

## Main results

* `Checks.IntegralDehnSurgery.isSurgeryManifold_iff`
* `Checks.IntegralDehnSurgery.isSurgeryManifold_iff_exists`
-/

open Metric
open scoped Manifold ContDiff

namespace Checks.IntegralDehnSurgery

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The result of an integral Dehn surgery along a tube is the surgery manifold of the link whose
framings are the linking numbers of the parallels plus the coefficients. -/
theorem isSurgeryManifold_of_isOrientedDehnSurgery {T : Knot.Tube L.toLink} {k : Fin n → ℤ}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T k (fun _ => 1) o)
    (hk : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 + k i = L.framing i) :
    Kirby.IsSurgeryManifold L M o := by
  obtain ⟨h, g, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
  exact ⟨inferInstance, T.twist k, fun i =>
    (Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 k i).trans (hk i),
    h, g, h1, h2, h3⟩

/-- **Surgery on a framed link is integral Dehn surgery.**  Let `T` be a tube of the link that
preserves orientation.  A 3-manifold is the surgery manifold of the framed link exactly when it is
obtained from the 3-sphere by the oriented Dehn surgery along `T` whose coefficients are the
framings minus the linking numbers of the components with the parallels of `T`. -/
theorem isSurgeryManifold_iff {T : Knot.Tube L.toLink}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Kirby.IsSurgeryManifold L M o ↔
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun i => L.framing i - (T.corePair i).sphereLinkingNumber 0 1) (fun _ => 1) o := by
  refine ⟨fun h => ?_, fun h =>
    isSurgeryManifold_of_isOrientedDehnSurgery h fun i => add_sub_cancel _ _⟩
  have h : Kirby.IsSurgery L M o := h
  have : T2Space M := by
    obtain ⟨-, T', -, e, -⟩ := h
    have := Kirby.Trace.t2Space (Kirby.attachingMap T') (Kirby.continuous_attachingMap T')
    exact e.symm.t2Space
  have := h.compactSpace
  obtain ⟨M₀, _, _, _, o₀, Φ, hΦ⟩ := Manifold.exists_type_zero_diffeomorph o
  have : T2Space M₀ := Φ.toHomeomorph.symm.t2Space
  have h₀ : Kirby.IsSurgery L M₀ o₀ :=
    h.of_diffeomorphic ⟨Φ.symm, Manifold.Orientation.Preserves.diffeomorph_symm hΦ⟩
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hT
    (p := fun i => L.framing i - (T.corePair i).sphereLinkingNumber 0 1) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  obtain ⟨F, hF⟩ := Kirby.IsSurgery.exists_diffeomorph
    (isSurgeryManifold_of_isOrientedDehnSurgery hN fun i => add_sub_cancel _ _) h₀
  exact FloerTheory.PoincareTopology.isOrientedDehnSurgery_of_diffeomorph hN (F.trans Φ)
    (hF.diffeomorph_trans hΦ)

/-- A 3-manifold is the surgery manifold of a framed link exactly when it is obtained from the
3-sphere by the oriented Dehn surgery with all coefficients `0 / 1` along a tube of the link whose
parallels have the framings as their linking numbers with the components. -/
theorem isSurgeryManifold_iff_exists :
    Kirby.IsSurgeryManifold L M o ↔ ∃ T : Knot.Tube L.toLink,
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
          o := by
  refine ⟨fun h => ?_, fun ⟨T, hlk, h⟩ =>
    isSurgeryManifold_of_isOrientedDehnSurgery h fun i => by rw [hlk, add_zero]⟩
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  refine ⟨T, hlk, ?_⟩
  have h1 := (isSurgeryManifold_iff hT).1 h
  simpa only [hlk, sub_self] using h1

end Checks.IntegralDehnSurgery

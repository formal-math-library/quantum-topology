/-
Involutions of closed surfaces that invert all maps to the circle have fixed points.
-/
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.Surface.ClosedClassification
import Canon.Lemmas.Surface.ClosedSmoothStructure
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Topology.InvolutionCover
import Canon.Lemmas.Checks.SurfaceInvolution.CircleMaps

/-!
# Free involutions and maps to the circle

A closed connected surface all of whose maps to the circle have logarithms is a sphere or a
projective plane. The orbit surface of a free involution of a surface of positive genus is neither,
since the surface has an infinite fundamental group, so an involution that inverts the winding
numbers of all maps to the circle has a fixed point.

## Main results

* `Checks.SurfaceInvolution.card_fundamentalGroup_of_isNull`
* `Checks.SurfaceInvolution.nonempty_fixedPoints`
-/

open Set Function Topology Metric Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SurfaceInvolution

/-- **Closed surfaces without essential maps to the circle.** If every map of a closed connected
surface to the circle has a logarithm, the fundamental group has at most two elements. -/
theorem card_fundamentalGroup_of_isNull {Q : Type*} [TopologicalSpace Q] [ConnectedSpace Q]
    (hQ : TopManifold.IsClosedManifold 2 Q) (h : ∀ w : C(Q, Circle), IsNull w) (x : Q) :
    Nat.card (FundamentalGroup Q x) = 1 ∨ Nat.card (FundamentalGroup Q x) = 2 := by
  have := hQ.compactSpace
  have := hQ.t2Space
  obtain ⟨cs, hcs⟩ := Surface.exists_chartedSpace_isManifold_of_isClosedManifold hQ
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Q
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  rcases Surface.sphere_or_projectivePlane_or_exists_hom (S := Q) with ⟨⟨e⟩⟩ | ⟨q, hq, hfib⟩ | h'
  · have : SimplyConnectedSpace Q := e.toHomotopyEquiv.simplyConnectedSpace
    exact .inl Nat.card_unique
  · exact .inr (AlgebraicTopology.card_fundamentalGroup_of_antipodal hq hfib x)
  · obtain ⟨φ, hφ⟩ := h' x
    obtain ⟨u, hu⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) Q) φ
    obtain ⟨L, hL⟩ := h u
    exact absurd (MonoidHom.ext fun δ => by
      rw [← hu δ, Circle.map_eq_one_of_lift u L (fun a => (hL a).symm) x δ, map_one,
        MonoidHom.one_apply]) hφ

/-- **Fixed points.** An involution of a closed surface of positive genus that inverts the winding
numbers of all maps to the circle has a fixed point. -/
theorem nonempty_fixedPoints {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {σ : C(S, S)} (hinv : Involutive σ)
    (hσ : ∀ w : C(S, Circle), IsNull (w * w.comp σ)) : (fixedPoints σ).Nonempty := by
  by_contra hne
  have hfree : ∀ a, σ a ≠ a := fun a ha => hne ⟨a, ha⟩
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  let R : Setoid S := ⟨fun a b => b = a ∨ b = σ a, ⟨fun _ => .inl rfl,
    fun {a b} h => by rcases h with rfl | rfl; exacts [.inl rfl, .inr (hinv a).symm],
    fun {a b c} h h' => by
      rcases h with rfl | rfl
      · exact h'
      · rcases h' with rfl | rfl; exacts [.inr rfl, .inl (hinv a)]⟩⟩
  let π : C(S, Quotient R) := ⟨Quotient.mk R, continuous_quotient_mk'⟩
  have hfib : ∀ a b, π a = π b ↔ b = a ∨ b = σ a := fun a b => Quotient.eq
  have hπ : IsOpenQuotientMap π := ⟨Quotient.mk_surjective, π.continuous, fun U hU => by
    have h : π ⁻¹' (π '' U) = U ∪ σ ⁻¹' U := by
      ext b
      constructor
      · rintro ⟨a, ha, h⟩
        rcases (hfib a b).1 h with rfl | rfl
        exacts [.inl ha, .inr (by rwa [mem_preimage, hinv a])]
      · rintro (h | h)
        exacts [⟨b, h, rfl⟩, ⟨σ b, h, (hfib _ _).2 (.inr (hinv b).symm)⟩]
    show IsOpen (π ⁻¹' (π '' U))
    rw [h]
    exact hU.union (hU.preimage σ.continuous)⟩
  have : T2Space (Quotient R) := (t2Space_iff_of_isOpenQuotientMap hπ).2 (by
    simp_rw [hfib, ofPred_or]
    exact (isClosed_eq continuous_snd continuous_fst).union
      (isClosed_eq continuous_snd (σ.continuous.comp continuous_fst)))
  have hcov : IsCoveringMap π :=
    isCoveringMap_of_involution π.continuous hπ.surjective σ.continuous hinv hfree hfib
  have hQ : TopManifold.IsClosedManifold 2 (Quotient R) := by
    refine TopManifold.isClosedManifold_of_compactSpace fun q => ?_
    obtain ⟨a, rfl⟩ := hπ.surjective q
    obtain ⟨e, hae, he⟩ := hcov.isLocalHomeomorph a
    obtain ⟨c, hc⟩ := (TopManifold.isClosedManifold_iff_isTopologicalManifold.2
      ⟨hS.isTopologicalManifold, inferInstance,
        hS.topManifold_boundary_eq_empty_iff.2 rfl⟩).exists_chart a
    refine ⟨e.symm.trans c, ?_⟩
    rw [he]
    exact ⟨e.map_source hae, by simpa [e.left_inv hae] using hc⟩
  obtain ⟨x⟩ : Nonempty S := inferInstance
  have hfin : Finite (FundamentalGroup (Quotient R) (π x)) := Nat.finite_of_card_ne_zero (by
    have := card_fundamentalGroup_of_isNull hQ
      (isNull_of_orbit_map hinv hσ hπ.isQuotientMap hfib) (π x)
    omega)
  have : Finite (FundamentalGroup S x) := .of_injective (FundamentalGroup.map π x)
    fun _ _ h => hcov.injective_path_homotopic_map _ _ h
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization_of_closed x
  have : Finite (Abelianization (FundamentalGroup S x)) := inferInstance
  have : Finite (Fin (2 * g) → ℤ) := .of_equiv _ (Additive.toMul.symm.trans e.toEquiv)
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
  exact not_finite (Fin (2 * g) → ℤ)

end Checks.SurfaceInvolution

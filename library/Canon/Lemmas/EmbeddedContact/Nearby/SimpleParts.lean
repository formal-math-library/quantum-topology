/-
Near its simple points a rigid current is an embedded holomorphic disc.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ComplexSurface
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderOrbit
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCurve

/-!
# Simple points of rigid currents

The components of a rigid current are embedded holomorphic curves: one surface and the cylinders
over some closed orbits. So near each point of multiplicity one the current is an embedded
holomorphic disc.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_eventually_mem_image_iff`: discs in an
  embedded curve.
* `EmbeddedContact.RigidCurrent.exists_image_eq`: the components of a rigid current are embedded.
* `EmbeddedContact.RigidCurrent.exists_eventually_currentWeight_eq_one_iff`: discs in a rigid
  current.
-/

open FarFloer.Taubes Filter Function Metric SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- **Near a point of multiplicity one** a current is one of its components. -/
theorem exists_eventually_currentWeight_eq_one_iff {M : Type*} [TopologicalSpace M]
    {𝒞 : Set (ℝ × M) →₀ ℕ} (hc : ∀ S ∈ 𝒞.support, IsClosed S) {x : ℝ × M}
    (hx : currentWeight 𝒞 x = 1) :
    ∃ S ∈ 𝒞.support, x ∈ S ∧ ∀ᶠ q in 𝓝 x, currentWeight 𝒞 q = 1 ↔ q ∈ S := by
  classical
  obtain ⟨S, hS, hxS⟩ := currentWeight_ne_zero_iff.1 (hx.trans_ne one_ne_zero)
  have h0 {S'} (h : S' ∈ 𝒞.support) : 1 ≤ 𝒞 S' :=
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)
  have h1 : 𝒞 S + ∑ S' ∈ {S' ∈ 𝒞.support | x ∈ S'}.erase S, 𝒞 S' = 1 :=
    (Finset.add_sum_erase _ 𝒞 (Finset.mem_filter.2 ⟨hS, hxS⟩)).trans hx
  have h2 := h0 hS
  have h3 : ∀ S' ∈ 𝒞.support, S' ≠ S → x ∉ S' := fun S' hS' hne hxS' => by
    have h3 : 𝒞 S' ≤ ∑ S' ∈ {S' ∈ 𝒞.support | x ∈ S'}.erase S, 𝒞 S' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hS', hxS'⟩⟩)
    have := h0 hS'
    omega
  refine ⟨S, hS, hxS, ?_⟩
  have h4 : ∀ᶠ q in 𝓝 x, ∀ S' ∈ 𝒞.support, S' ≠ S → q ∉ S' :=
    (eventually_all_finset _).2 fun S' hS' => by
      by_cases h : S' = S
      · exact .of_forall fun q h' => absurd h h'
      · exact ((hc S' hS').isOpen_compl.eventually_mem (h3 S' hS' h)).mono fun q hq _ => hq
  filter_upwards [h4] with q hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S', hS', hqS'⟩ := currentWeight_ne_zero_iff.1 (h.trans_ne one_ne_zero)
    exact (by_contra fun h => hq S' hS' h hqS' : S' = S) ▸ hqS'
  · refine (Finset.sum_eq_single_of_mem S (Finset.mem_filter.2 ⟨hS, h⟩) fun S' hS' hne =>
      absurd (Finset.mem_filter.1 hS').2 (hq S' (Finset.mem_filter.1 hS').1 hne)).trans ?_
    omega

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {ι : Type*}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {d : OrientationData α J}
  {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ}
  {l : List ℝ} {p m : Set M →₀ ℕ}

omit [CompactSpace M] in
/-- **An embedded holomorphic curve** is near each of its points a holomorphic disc. -/
theorem Parametrisation.IsTamedCurve.exists_eventually_mem_image_iff (hX : IsInvariantStructure X)
    {u : Parametrisation M} (hu : u.IsTamedCurve α X) (hi : InjOn u.map u.interior)
    (hd : ∀ z ∈ u.interior, Injective (curveDeriv u z)) {x : ℝ × M} (hx : x ∈ u.image) :
    ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = x ∧
      curveDeriv (planeMap ∅ φ) (0 : ℂ) 1 ≠ 0 ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ q in 𝓝 x, q ∈ u.image ↔ ∃ z ∈ ball (0 : ℂ) s, φ z = q := by
  have := hu.1
  have := hu.2.1
  have := hu.2.2.2.1
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨b, hb0, hbm, -, hbO, -, hbX, hbd⟩ := HasComplexPlanes.exists_disc hX hu.2.2.2.2.1 hd
    (fun z hz h => ⟨_, (hu.2.2.2.2.2.1 z hz h).symm⟩) hz (hu.isOpen_interior.mem_nhds hz)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨u.map ∘ b, hbX, congrArg u.map hb0, fun h => hbd 0 h0 ?_, fun s hs => ?_⟩
  · have h1 := hbX.2 0 h0 1
    rw [h, map_zero, mul_one] at h1
    ext1 w
    have h2 : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
    rw [h2, map_add, map_smul, map_smul, h, h1]
    simp
  · filter_upwards [Parametrisation.eventually_forall_mem hu.2.2.2.2.1.continuousOn
      (fun p hp => (hu.2.2.2.2.2.2.1 p hp).elim fun σ ⟨C, k, h⟩ => h.tendsto_abs_height)
      (O := b '' ball 0 s) fun y hy h => by
        rw [hi hy hz h, ← hbm]
        exact image_mem_map (ball_mem_nhds 0 hs.1)] with q hq
    refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨w, hw, h⟩ => ⟨b w, hbO (ball_subset_ball hs.2.le hw), h⟩⟩
    obtain ⟨w, hw, rfl⟩ := hq y hy h
    exact ⟨w, hw, h⟩

namespace RigidCurrent

variable (hα : Manifold3.IsContactForm o α') (hX : IsTamedStructure α' X)
  (C : RigidCurrent d α' X E T B η l p m)
include hα hX

/-- **The components of a rigid current** are embedded holomorphic curves. -/
theorem exists_image_eq {S : Set (ℝ × M)} (hS : S ∈ C.toCurrent.support) :
    ∃ u : Parametrisation M, u.IsTamedCurve α' X ∧ InjOn u.map u.interior ∧
      (∀ z ∈ u.interior, Injective (curveDeriv u z)) ∧ u.image = S := by
  classical
  obtain ⟨-, v, -, -, hv, -⟩ := C.hasTamedIndex
  rcases Finset.mem_union.1 (Finsupp.support_add hS) with h | h
  · exact ⟨C.graphCurve, C.isTamedCurve, C.injOn, C.injective_curveDeriv,
      (Finset.mem_singleton.1 (Finsupp.support_single_subset h)).symm⟩
  · obtain ⟨O, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
    obtain ⟨γ, τ, hγ, rfl⟩ := (hv ⟨_, hS⟩).1.mem_reebOrbits hα (hv ⟨_, hS⟩).2
    refine ⟨orbitCylinder γ τ, (isTamedCurve_orbitCylinder hα hX hγ).1, injOn_orbitCylinder hγ,
      fun z hz => ?_, image_orbitCylinder hγ⟩
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact (injective_iff_map_eq_zero _).2 fun h h1 =>
      eq_zero_of_deriv_orbitCylinder hγ hw (congrArg Prod.fst h1) (congrArg Prod.snd h1)

/-- **A rigid current** is near each point of multiplicity one an embedded holomorphic disc. -/
theorem exists_eventually_currentWeight_eq_one_iff {x : ℝ × M}
    (hx : currentWeight C.toCurrent x = 1) :
    ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = x ∧
      curveDeriv (planeMap ∅ φ) (0 : ℂ) 1 ≠ 0 ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
        ∀ᶠ q in 𝓝 x, currentWeight C.toCurrent q = 1 ↔ ∃ z ∈ ball (0 : ℂ) s, φ z = q := by
  obtain ⟨S, hS, hxS, h1⟩ :=
    EmbeddedContact.exists_eventually_currentWeight_eq_one_iff (fun S hS => by
      obtain ⟨u, hu, -, -, rfl⟩ := C.exists_image_eq hα hX hS
      exact hu.isClosed_image hα) hx
  obtain ⟨u, hu, hi, hd, rfl⟩ := C.exists_image_eq hα hX hS
  obtain ⟨φ, hφ, hφ0, h0, h2⟩ :=
    hu.exists_eventually_mem_image_iff hX.toIsInvariantStructure hi hd hxS
  exact ⟨φ, hφ, hφ0, h0, fun s hs => (h1.and (h2 s hs)).mono fun q hq => hq.1.trans hq.2⟩

end RigidCurrent

end EmbeddedContact

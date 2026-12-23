/-
Functions for the linear equations at the closed orbits that become complex linear.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FramedLoop
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.FloerApplications.Taubes.Systems.TurningSystems

/-!
# The equations at the closed orbits become complex linear

The linear equations on the cylinders over the closed orbits, and those at the ends of the rigid
currents, stay nondegenerate if small multiples of the identity are subtracted. So the equations on
the cylinders that become complex linear are uniquely solvable with further unknowns and equations,
which are given by test functions.

## Main result

* `EmbeddedContact.RigidCurrents.exists_turningFunctions`
-/

universe u

open FarFloer.Taubes Filter SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

namespace EmbeddedContact

/-- **The equations at the closed orbits may become complex linear**, also at the ends of the
currents, and the further functions exist. -/
theorem RigidCurrents.exists_turningFunctions {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {X : M → ℝ × Space →L[ℝ] ℝ × Space} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*}
    [Finite ι] {d : OrientationData α J} {L : ℝ} {T : ι → LinearTube e}
    {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (R : RigidCurrents d Γ L α' X T) :
    ∃ δ₁ > 0, ∀ δ, 0 < δ → δ < δ₁ →
      (∀ i, IsTurnable δ (T i).period (framedLoop (T i).period 0 1 fun t => R.flow i (1, t))) ∧
      (∀ k, ∀ p ∈ (R.current k).curve.punctures, let C := R.current k
        let c := C.cover p * (T (C.orbit p)).period
        IsTurnable δ c (framedLoop c (C.phase p) (C.twist p) fun t => R.flow (C.orbit p) (1, t))) ∧
      ∃ f f' : ι → ValueBorder (ℝ × ℝ), ∀ i,
        let A := framedLoop (T i).period 0 1 fun t => R.flow i (1, t)
        (f i).IsTest ∧ (f' i).IsTest ∧ (turningSystem (T i).period δ 1 A (f i)).IsRegular ∧
          (turningSystem (T i).period δ (-1) A (f' i)).IsRegular ∧
            (f i).n + (f' i).n = (f i).m + (f' i).m := by
  have h1 (i : ι) := isNondegeneratePotential_framedLoop (T i).period_pos
    (R.isNondegenerateLoop i 1) one_pos 0 (u := 1) contDiff_const (fun _ => rfl) fun _ => norm_one
  simp only [Nat.cast_one, one_mul] at h1
  have h2 := eventually_all.2 fun i => eventually_isTurnable (T i).period_pos (h1 i).1 (h1 i).2
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, ∀ p ∈ (R.current k).curve.punctures, let C := R.current k
      let c := C.cover p * (T (C.orbit p)).period
      IsTurnable δ c (framedLoop c (C.phase p) (C.twist p) fun t =>
        R.flow (C.orbit p) (1, t)) := by
    refine eventually_all.2 fun k => (eventually_all_finset _).2 fun p hp => ?_
    have h3 := ((R.current k).isEnd p hp).1
    obtain ⟨h4, h5, h6⟩ := (R.current k).twist_spec p hp
    obtain ⟨h7, h8⟩ := isNondegeneratePotential_framedLoop (T _).period_pos
      (R.isNondegenerateLoop _ 1) h3 ((R.current k).phase p) h4 h5 h6
    exact eventually_isTurnable (mul_pos (Nat.cast_pos.2 h3) (T _).period_pos) h7 h8
  obtain ⟨δ₁, h0, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2.and h3)
  refine ⟨δ₁, h0, fun δ hδ hδ' => ?_⟩
  obtain ⟨h5, h6⟩ := h4 ⟨hδ, hδ'⟩
  choose f f' hf using fun i => (h5 i).exists_isRegular hδ.le (T i).period_pos (h1 i).1
  exact ⟨h5, h6, f, f', hf⟩

end EmbeddedContact

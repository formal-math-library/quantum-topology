/-
Points of holomorphic curves near their limit lie on the normal discs of the limit.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight

/-!
# Curves near their limit and normal discs

Holomorphic curves for almost complex structures that tend to that of a symplectisation may tend to
a single curve `u`.  At bounded heights their points lie on small normal discs of `u`.

## Main results

* `EmbeddedContact.TendstoCurrent.eventually_exists_map_eq`
-/

open FarFloer.Taubes Filter Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ}
  {v : ℕ → Parametrisation M} {u : Parametrisation M} {E : TangentBundle (𝓡 3) M → M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **At bounded heights** the points of the curves lie on small normal discs of the limit. -/
theorem TendstoCurrent.eventually_exists_map_eq (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hu : IsFramedCurve α J u τ l f Y T A)
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1)) (S : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ ζ ∈ (v n).interior, |((v n).map ζ).1| ≤ S → ∃ z ∈ u.interior,
      |(u.map z).1| ≤ S + 1 ∧ ∃ w, ‖w‖ < r ∧ (v n).map ζ = (constantMove α J E u f w).map z := by
  obtain ⟨r₀, hr₀, h1⟩ := exists_forall_isLocalDiffeomorphAt hα hn hJ hE hu
  have := hu.isCurve.2.1
  set G := fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1
  set O : Set (u.Domain × ℂ) := {z ∈ u.interior | |(u.map z).1| < S + 1} ×ˢ ball 0 r
  set K : Set (ℝ × M) := {p | |p.1| ≤ S} \ interior (G '' O)
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (s := Icc (-S) S ×ˢ univ)
      (IsClosed.sdiff (isClosed_le (by fun_prop) (by fun_prop)) isOpen_interior) fun p hp => ?_
    exact ⟨abs_le.1 hp.1, mem_univ _⟩
  have hKu (p : ℝ × M) (hp : p ∈ K) : currentWeight (.single u.image 1) p = 0 := by
    by_contra h2
    obtain ⟨s, hs, h3⟩ := currentWeight_ne_zero_iff.1 h2
    obtain ⟨z, hz, rfl⟩ : p ∈ u.image := Finset.mem_singleton.1
      (Finsupp.support_single_subset hs) ▸ h3
    refine hp.2 (mem_interior_iff_mem_nhds.2 ?_)
    have h4 : G (z, 0) = u.map z := congrFun (map_constantMove_zero hE) z
    rw [← h4, ← (h1 z hz 0 (by simpa)).map_nhds_eq']
    have hz' := hu.isCurve.isOpen_interior.mem_nhds hz
    have h5 : ContinuousAt (fun z => |(u.map z).1|) z :=
      (hu.isCurve.2.2.2.2.1.continuousOn.continuousAt hz').fst.abs
    exact image_mem_map (prod_mem_nhds (inter_mem hz' (h5.eventually_lt_const
      (hp.1.trans_lt (lt_add_one S)))) (ball_mem_nhds 0 hr))
  obtain ⟨c, -, hc⟩ := h.exists_isBrokenLimit
  filter_upwards [(hc.tendstoCurve 0).eventually_notMem K hK (subset_univ _) hKu] with n hn ζ hζ hζS
  have h2 : (v n).map ζ ∈ interior (G '' O) := by
    by_contra h2
    refine hn _ ⟨hζS, h2⟩ ?_
    rw [show raise 0 ((v n).map ζ) = (v n).map ζ from Prod.ext (add_zero _) rfl]
    exact mem_image_of_mem _ hζ
  obtain ⟨⟨z, w⟩, ⟨⟨hz, hzS⟩, hw⟩, h3⟩ := interior_subset h2
  exact ⟨z, hz, hzS.le, w, mem_ball_zero_iff.1 hw, h3.symm⟩

end EmbeddedContact

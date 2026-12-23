import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Cube
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Collapse onto a finite family of disjoint balls

Over each point of a space let there be finitely many disjoint balls in Euclidean space, which vary
continuously, as for the fibres of a finite covering that is embedded in a Euclidean space.  The
collapse of Pontryagin and Thom stretches each ball to the whole Euclidean space and sends the
complement of the balls to infinity.

## Main results

* `ComplementaryLemmas.exists_ball_collapse`: the collapse is a pointed map of iterated suspensions.
-/

universe u

open Set Filter Topology
open scoped unitInterval
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (cubeSuspend cubeSuspend_eq_pt exists_cubeSuspend_eq)

namespace ComplementaryLemmas

variable {N : ℕ}

namespace ThomCollapse

/-- The ball of radius `r` around `c` is the image of the unit ball. -/
theorem univBall_apply (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin N)) :
    OpenPartialHomeomorph.univBall c r y = c + r • OpenPartialHomeomorph.univUnitBall y := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  exact add_comm _ _

theorem isOpenEmbedding_univUnitBall : IsOpenEmbedding
    (OpenPartialHomeomorph.univUnitBall : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :=
  OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl

theorem injective_univBall (c : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    Function.Injective (OpenPartialHomeomorph.univBall c r) := by
  have h := (OpenPartialHomeomorph.univBall c r).injOn
  rwa [OpenPartialHomeomorph.univBall_source, injOn_univ] at h

theorem univBall_mem_ball (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin N)) : OpenPartialHomeomorph.univBall c r y ∈ Metric.ball c r := by
  rw [← OpenPartialHomeomorph.univBall_target c hr]
  exact (OpenPartialHomeomorph.univBall c r).map_source
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

variable {Q : Type*} [TopologicalSpace Q] {c : Q → EuclideanSpace ℝ (Fin N)} {r : ℝ}

/-- The homeomorphism which scales by `r` and moves the origin to `c`, in a family. -/
noncomputable def shear (hc : Continuous c) (hr : 0 < r) :
    EuclideanSpace ℝ (Fin N) × Q ≃ₜ EuclideanSpace ℝ (Fin N) × Q where
  toFun p := (c p.2 + r • p.1, p.2)
  invFun p := (r⁻¹ • (p.1 - c p.2), p.2)
  left_inv p := Prod.ext (by
    change r⁻¹ • (c p.2 + r • p.1 - c p.2) = p.1
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']) rfl
  right_inv p := Prod.ext (by
    change c p.2 + r • r⁻¹ • (p.1 - c p.2) = p.1
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The balls of a continuous family are stretched by an open map. -/
theorem isOpenMap_univBall (hc : Continuous c) (hr : 0 < r) :
    IsOpenMap fun p : EuclideanSpace ℝ (Fin N) × Q =>
      (OpenPartialHomeomorph.univBall (c p.2) r p.1, p.2) := by
  have h : IsOpenMap fun p : EuclideanSpace ℝ (Fin N) × Q =>
      shear hc hr (OpenPartialHomeomorph.univUnitBall p.1, p.2) :=
    (shear hc hr).isOpenMap.comp (isOpenEmbedding_univUnitBall.isOpenMap.prodMap IsOpenMap.id)
  have he : (fun p : EuclideanSpace ℝ (Fin N) × Q =>
      (OpenPartialHomeomorph.univBall (c p.2) r p.1, p.2)) =
      fun p => shear hc hr (OpenPartialHomeomorph.univUnitBall p.1, p.2) :=
    funext fun p => Prod.ext (univBall_apply (c p.2) hr p.1) rfl
  rwa [he]

theorem continuous_univBall (hc : Continuous c) (hr : 0 < r) :
    Continuous fun p : EuclideanSpace ℝ (Fin N) × Q =>
      OpenPartialHomeomorph.univBall (c p.2) r p.1 := by
  have h : Continuous fun p : EuclideanSpace ℝ (Fin N) × Q =>
      c p.2 + r • OpenPartialHomeomorph.univUnitBall p.1 :=
    (hc.comp continuous_snd).add
      ((isOpenEmbedding_univUnitBall.continuous.comp continuous_fst).const_smul r)
  exact h.congr fun p => (univBall_apply (c p.2) hr p.1).symm

end ThomCollapse

open ThomCollapse

/-- **The collapse onto disjoint balls.**  The points `q` of a compact space `Q`, which is mapped to
`X` by an open map, carry balls of radius `r` in Euclidean space; the balls over different points of
a fibre are disjoint.  Then there is a pointed map between the iterated suspensions which stretches
each ball to the whole Euclidean space and takes the base point as its value outside the balls. -/
theorem exists_ball_collapse {N : ℕ} {X Y : PointedTopCat.{u}} {Q : Type*} [TopologicalSpace Q]
    [CompactSpace Q] [T2Space X.right] {π : Q → X.right} {ρ : Q → Y.right} (hπ : Continuous π)
    (hπo : IsOpenMap π) (hpt : ∀ q, π q ≠ X.pt) (hρ : Continuous ρ)
    {c : Q → EuclideanSpace ℝ (Fin N)} (hc : Continuous c) {r : ℝ} (hr : 0 < r)
    (hdisj : ∀ q q', π q = π q' → (ρ q = ρ q' ∧ c q = c q') ∨
      Disjoint (Metric.ball (c q) r) (Metric.ball (c q') r)) :
    ∃ m : (iteratedSuspension N).obj X ⟶ (iteratedSuspension N).obj Y,
      (∀ q y, m.right.hom (cubeSuspend X N
          (fun i => unitInterval.sigmoid (OpenPartialHomeomorph.univBall (c q) r y i), π q)) =
        cubeSuspend Y N (fun i => unitInterval.sigmoid (y i), ρ q)) ∧
      ∀ q z, (∀ q', π q' = π q → z ∉ Metric.ball (c q') r) →
        m.right.hom (cubeSuspend X N (fun i => unitInterval.sigmoid (z i), π q)) =
          PointedTopCat.pt _ := by
  let Ψ : EuclideanSpace ℝ (Fin N) × Q → (Fin N → I) × X.right := fun p =>
    (toCube (OpenPartialHomeomorph.univBall (c p.2) r p.1), π p.2)
  let F : EuclideanSpace ℝ (Fin N) × Q → ((iteratedSuspension N).obj Y).right := fun p =>
    cubeSuspend Y N (toCube p.1, ρ p.2)
  have hF : Continuous F := (cubeSuspend Y N).continuous.comp
    ((continuous_toCube.comp continuous_fst).prodMk (hρ.comp continuous_snd))
  have hΨ : Continuous Ψ := (continuous_toCube.comp (continuous_univBall hc hr)).prodMk
    (hπ.comp continuous_snd)
  have hΨo : IsOpenMap Ψ :=
    (isOpenEmbedding_toCube.isOpenMap.prodMap hπo).comp (isOpenMap_univBall hc hr)
  have hfac : F.FactorsThrough Ψ := by
    rintro ⟨y, q⟩ ⟨y', q'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' : OpenPartialHomeomorph.univBall (c q) r y =
        OpenPartialHomeomorph.univBall (c q') r y' := injective_toCube h1
    rcases hdisj q q' h2 with ⟨hρq, hcq⟩ | hd
    · rw [← hcq] at h1'
      have hy : y = y' := injective_univBall _ _ h1'
      change cubeSuspend Y N (toCube y, ρ q) = cubeSuspend Y N (toCube y', ρ q')
      rw [hy, hρq]
    · exact absurd (univBall_mem_ball (c q') hr y')
        (h1' ▸ disjoint_left.1 hd (univBall_mem_ball (c q) hr y))
  let M : (Fin N → I) × X.right → ((iteratedSuspension N).obj Y).right :=
    Function.extend Ψ F fun _ => PointedTopCat.pt _
  have hMΨ : ∀ p, M (Ψ p) = F p := hfac.extend_apply _
  have hM0 : ∀ p ∉ range Ψ, M p = PointedTopCat.pt _ := fun p hp =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hp ⟨a, ha⟩
  have hM : Continuous M := by
    refine continuous_of_infinity hρ (U := range Ψ) ?_ hM0 fun R => ?_
    · rintro _ ⟨p, rfl⟩
      have h : Tendsto (M ∘ Ψ) (𝓝 p) (𝓝 (M (Ψ p))) := by
        rw [hMΨ p, show M ∘ Ψ = F from funext hMΨ]
        exact hF.continuousAt
      exact (tendsto_map'_iff.2 h).mono_left (hΨo.nhds_le p)
    · refine ⟨Ψ '' (Metric.closedBall 0 R ×ˢ univ), image_subset_range _ _,
        (((isCompact_closedBall 0 R).prod isCompact_univ).image hΨ).isClosed, ?_⟩
      rintro _ ⟨⟨y, q⟩, rfl⟩ hp
      refine ⟨y, q, ?_, hMΨ _⟩
      by_contra hy
      exact hp ⟨(y, q), ⟨mem_closedBall_zero_iff.2 (not_lt.1 hy), mem_univ q⟩, rfl⟩
  obtain ⟨m, hm⟩ := exists_cubeSuspend_eq N ⟨M, hM⟩ fun s x h => hM0 _ <| by
    rintro ⟨⟨y, q⟩, hyq⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyq
    rcases h with h | h
    · exact toCube_notMem_boundary _ ((show toCube _ = s from h1) ▸ h)
    · exact hpt q ((show π q = x from h2).trans h)
  refine ⟨m, fun q y => (hm _ _).trans (hMΨ (y, q)), fun q z hz => (hm _ _).trans (hM0 _ ?_)⟩
  rintro ⟨⟨y, q'⟩, hyq⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyq
  exact hz q' h2 (injective_toCube (show toCube _ = toCube z from h1) ▸ univBall_mem_ball _ hr y)

end ComplementaryLemmas

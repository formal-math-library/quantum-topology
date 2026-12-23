import Canon.ChernSimons.ThreeSphere
import Canon.Lemmas.ChernSimons.GaugeEquivariant

/-!
# Two remarks on classical Chern–Simons theory

Over a connected surface the locally constant central gauge transformations of a bundle are the
centre of the structure group: each central element acts by one of them, and there are no others.
The partition function of the three-sphere, as a function of a complex coupling, is `1` in rank
zero.

## Main results

* `Checks.CentralGauge.exists_equiv`: the central transformations over a connected surface.
* `Checks.CentralGauge.unitaryThreeSphereContinuation_zero`: the value in rank zero.
-/

open Bundle MulOpposite ChernSimons
open scoped Manifold ContDiff

namespace Checks.CentralGauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G}

/-- Every element of the centre acts by a central gauge transformation. -/
theorem exists_gauge (c : Subgroup.center G) :
    ∃ φ : P.Gauge, P.IsLocallyConstantCentral φ ∧ ∀ q, φ.toDiffeomorph q = op (c : G) • q := by
  obtain ⟨φ, hφ⟩ := SurfaceBundle.exists_gauge_of_equivariantMap (P := P) (g := fun _ => (c : G))
    contMDiff_const fun h _ => by
      rw [(Subgroup.mem_center_iff.1 c.2 h⁻¹), inv_mul_cancel_right]
  exact ⟨φ, ⟨LocallyConstant.const _ (c : G), fun _ => c.2, hφ⟩, hφ⟩

omit [LieGroup I ∞ G] in
/-- A gauge transformation is determined by its map. -/
theorem gauge_ext {φ ψ : P.Gauge} (h : ∀ q, φ.toDiffeomorph q = ψ.toDiffeomorph q) : φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  obtain rfl : φ = ψ := Diffeomorph.ext h
  rfl

/-- **The centre of the gauge group over a connected surface**: the locally constant central
gauge transformations are the actions of the elements of the centre of the structure group, each
of exactly one. -/
theorem exists_equiv [ConnectedSpace P.surface.carrier] :
    ∃ e : Subgroup.center G ≃ {φ : P.Gauge // P.IsLocallyConstantCentral φ},
      ∀ c q, (e c).1.toDiffeomorph q = op (c : G) • q := by
  choose φ hφ hq using exists_gauge (P := P)
  obtain ⟨q₀, -⟩ := P.bundle.surjective_proj (Classical.arbitrary P.surface.carrier)
  refine ⟨Equiv.ofBijective (fun c => ⟨φ c, hφ c⟩) ⟨fun c c' h => Subtype.ext ?_, fun ψ => ?_⟩,
    hq⟩
  · have h1 : φ c = φ c' := congrArg Subtype.val h
    exact P.bundle.smul_left_injective q₀ ((hq c q₀).symm.trans (h1 ▸ hq c' q₀))
  · obtain ⟨ψ, c, hc, hψ⟩ := ψ
    refine ⟨⟨c (P.bundle.proj q₀), hc _⟩, Subtype.ext (gauge_ext fun q => ?_)⟩
    refine (hq _ q).trans (Eq.trans ?_ (hψ q).symm)
    exact congrArg (fun g : G => op g • q)
      (c.isLocallyConstant.apply_eq_of_preconnectedSpace (P.bundle.proj q₀) (P.bundle.proj q))

/-- In rank zero the partition function of the three-sphere is `1` at every coupling. -/
theorem unitaryThreeSphereContinuation_zero (gs : ℂ) :
    unitaryThreeSphereContinuation 0 gs = 1 := by
  simp [unitaryThreeSphereContinuation]

end Checks.CentralGauge

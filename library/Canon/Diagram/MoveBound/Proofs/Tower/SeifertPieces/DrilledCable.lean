/-
The cabling torus of a drilled level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CablingTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledGroup
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledSeparation

/-!
# The cabling torus of a drilled level

A toral level with one torus, drilled along a fibre, has an inner torus whose group is not
peripheral and on which the windings of the strip map and of a map that winds along the fibre are
independent: the group has a power of the fibre, along which only the second map winds, and an
element along which the strip map winds.

## Main results

* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_cablingTorus`
-/

noncomputable section

open Set Topology Diagram Complex
open scoped unitInterval Real
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)

namespace LowDimensionalTopology.Tower.IsCollarDrilled

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x} {t N u : ℕ}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
  {χ : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ} {τ : SolidTori 1}
  {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y}

/-- **The windings of the strip map**: none along the fibre, and not all zero. -/
theorem circleHom_strip (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hinj : IsToralPiece X) (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    {F : C(↥(X \ τ.openSet), Circle)}
    (hF : ∀ (y : ↥(X \ τ.openSet)) (z : ℂ), (y : EuclideanSpace ℝ (Fin 3)) = χ z →
      F y = Circle.exp (2 * π * stripRamp z))
    (y₀ : ↥(X \ τ.openSet)) :
    circleHom F y₀ (hY y₀) = 1 ∧ circleHom F y₀ ≠ 1 := by
  have hXc := hX.polyhedron.isCompact
  let w : C(ℂ, ↥(X \ τ.openSet)) :=
    ⟨fun z => ⟨χ z, hd.chart_mem hXc.isClosed z⟩, hd.chart.continuous.subtype_mk _⟩
  have := isConnected_iff_connectedSpace.1 hYl.isConnected
  have := hYl.isManifold.pathConnectedSpace
  let p := PathConnectedSpace.somePath (w 0) y₀
  rw [← hYl.isFibreClass.natural _ _ p, circleHom_mulEquivOfPath]
  have hdeg : ∀ (q : Path (w 0) (w 0)) (Γ : C(I, ℝ)) (k : ℤ),
      (∀ s, Circle.exp (Γ s) = F (q s)) → Γ 1 = Γ 0 + k * (2 * π) →
      circleHom F (w 0) (fromPath (qmk q)) = Multiplicative.ofAdd k :=
    fun q Γ k hΓ hk => (Circle.fundamentalGroupEquiv_apply_eq_iff (q.map F.continuous) Γ hΓ k).2 hk
  constructor
  · -- the class at the corner is that of the coordinate circle
    let B := Canon.manifoldBoundary 3 X
    let jB : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hBf : ∀ z : B, ((z : X) : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := fun z =>
      hX.manifoldBoundary_eq.subset z.2
    have hfr := frontier_drilled hXc.isClosed hd.closure_subset
    let g : C(B, ↥(X \ τ.openSet)) := ⟨fun z => ⟨(z : X), hYl.polyhedron.isCompact.isClosed
      |>.frontier_subset (hfr.ge (Or.inl (hBf z)))⟩, by fun_prop⟩
    have hmem : ∀ y : ↥(X \ τ.openSet), (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
        (⟨y, y.2.1⟩ : X) ∈ B := fun y hy => hX.manifoldBoundary_eq.superset hy
    obtain ⟨l, hl, -, hlh⟩ := hYl.isFibreClass.exists_loop (w 0)
      (hfr.ge (Or.inl (hd.chart_mem_frontier 0)))
    have hlX : ∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := fun s => by
      by_contra hne
      obtain ⟨_, -, hy, hy'⟩ := isPreconnected_closed_iff.1
        ((isPreconnected_range l.continuous).image _ continuous_subtype_val.continuousOn)
        (frontier X) (frontier τ.openSet) isClosed_frontier isClosed_frontier
        (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact hfr ▸ hl r)
        ⟨χ 0, ⟨w 0, ⟨0, l.source⟩, rfl⟩, hd.chart_mem_frontier 0⟩
        ⟨l s, mem_image_of_mem _ (mem_range_self s),
          (hfr ▸ hl s : _ ∈ frontier X ∪ frontier τ.openSet).resolve_left hne⟩
      exact disjoint_left.1 (disjoint_frontier_closure_openSet hd.closure_subset) hy
        (frontier_subset_closure hy')
    let b₀ : B := ⟨_, hmem (w 0) (hd.chart_mem_frontier 0)⟩
    let lB : Path b₀ b₀ := ⟨⟨fun s => ⟨_, hmem (l s) (hlX s)⟩, by fun_prop⟩,
      Subtype.ext (Subtype.ext (congrArg Subtype.val l.source :)),
      Subtype.ext (Subtype.ext (congrArg Subtype.val l.target :))⟩
    obtain ⟨q, hq, hqh⟩ := hd.fibre (jB b₀) rfl
    have hqX : ∀ s, q s ∈ B := fun s =>
      hX.manifoldBoundary_eq.superset (by
        show (q s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X
        rw [hq s]
        exact hd.chart_mem_frontier _)
    let qB : Path b₀ b₀ := ⟨⟨fun s => ⟨q s, hqX s⟩, by fun_prop⟩, Subtype.ext q.source,
      Subtype.ext q.target⟩
    have heq : fromPath (qmk lB) = fromPath (qmk qB) := hinj.isPi1Injective b₀ <| by
      calc FundamentalGroup.map jB b₀ (fromPath (qmk lB))
          = FundamentalGroup.map (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ :
              C(↥(X \ τ.openSet), X)) (w 0) (fromPath (qmk l)) := rfl
        _ = h (jB b₀) := by rw [hlh]; exact hincl _
        _ = FundamentalGroup.map jB b₀ (fromPath (qmk qB)) := hqh.symm
    rw [← hlh, show fromPath (qmk l) = FundamentalGroup.map g b₀ (fromPath (qmk lB)) from rfl, heq]
    refine (hdeg ((qB.map g.continuous).cast rfl rfl) ⟨fun _ => 0, continuous_const⟩ 0
      (fun s => ?_) (by simp)).trans ofAdd_zero
    show Circle.exp 0 = F (g (qB s))
    rw [hF (g (qB s)) _ (hq s), stripRamp_of_le (by simp; norm_num), mul_zero]
  · intro h1
    let m : Path (w 0) (w 0) :=
      { toFun := fun s => w ((s : ℝ) * Complex.I)
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [w])
        target' := Subtype.ext ((hd.chart.eq_iff _ _).2 ⟨0, 1, by simp⟩) }
    let g : ℝ → ℝ := fun r => max 0 (min 1 (4 * (r - 1 / 2) + 1 / 2))
    have hm := hdeg m ⟨fun s => 2 * π * g s, by fun_prop⟩ 1 (fun s => ?_) (by norm_num [g])
    · rw [← circleHom_mulEquivOfPath F p, h1, MonoidHom.one_apply] at hm
      exact one_ne_zero (ofAdd_eq_one.1 hm.symm)
    · show Circle.exp (2 * π * g s) = F (w ((s : ℝ) * Complex.I))
      rw [hF _ _ rfl]
      rcases s.2.2.lt_or_eq with h2 | h2
      · simp only [g, stripRamp, show ((s : ℝ) * Complex.I).im = (s : ℝ) by simp,
          Int.fract_eq_self.2 ⟨s.2.1, h2⟩]
      · rw [show g s = 1 by rw [h2]; norm_num [g], stripRamp_of_le (by simp [h2]; norm_num),
          mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero]

/-- **The cabling torus of a drilled level.** -/
theorem exists_cablingTorus (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hinj : IsToralPiece X)
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (Φ : C(X, Circle)) (hΦ : ∀ x : X, circleHom Φ x (h x) ≠ 1)
    {F : C(↥(X \ τ.openSet), Circle)}
    (hF : ∀ (y : ↥(X \ τ.openSet)) (z : ℂ), (y : EuclideanSpace ℝ (Fin 3)) = χ z →
      F y = Circle.exp (2 * π * stripRamp z))
    (y₀ : ↥(X \ τ.openSet)) :
    ∃ (S : Set ↥(X \ τ.openSet)) (x : S) (p : Path (x : ↥(X \ τ.openSet)) y₀),
      IsInnerTorus S ∧
      ¬ IsPeripheral y₀ ((FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S, ↥(X \ τ.openSet))) x).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom) ∧
      let φ := Φ.comp ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
      ∃ a ∈ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(S, ↥(X \ τ.openSet))) x).range.map
            (fundamentalGroupMulEquivOfPath p).toMonoidHom,
        ∃ b ∈ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(S, ↥(X \ τ.openSet))) x).range.map
            (fundamentalGroupMulEquivOfPath p).toMonoidHom,
          (circleHom F y₀ a).toAdd * (circleHom φ y₀ b).toAdd ≠
            (circleHom F y₀ b).toAdd * (circleHom φ y₀ a).toAdd := by
  obtain ⟨α, β, φ₂, e, hα, hφ, hdis, hcov, hper, i, j, hi, hj, hij⟩ :=
    hd.exists_borderedGroup hX hconn hinj hYl y₀
  obtain ⟨hFh, hF1⟩ := hd.circleHom_strip hX hinj hYl hincl hF y₀
  set T := e.symm SeifertBordered.fibre
  have hT : hY y₀ ^ i = T ^ j := e.injective (by
    rw [map_zpow, map_zpow, hij, e.apply_symm_apply])
  have hν : circleHom F y₀ T = 1 := by
    have h1 := congrArg (fun g => (circleHom F y₀ g).toAdd) hT
    simp only [map_zpow, toAdd_zpow, hFh, toAdd_one, smul_eq_mul, mul_zero] at h1
    exact Multiplicative.toAdd.injective
      (((mul_eq_zero.1 h1.symm).resolve_left hj).trans toAdd_one.symm)
  obtain ⟨S, x, p, hS, hnp, ⟨k, hk, hkmem⟩, g, hg, hνg⟩ :=
    LowDimensionalTopology.Tower.exists_cablingTorus (hd.isToralPiece hX) hα e φ₂ hφ hdis hcov hper hν hF1
  refine ⟨S, x, p, hS, hnp, g, hg, _, hkmem, ?_⟩
  simp only [map_zpow (circleHom F y₀), map_zpow (circleHom (Φ.comp _) y₀), hν, one_zpow,
    toAdd_one, zero_mul, toAdd_zpow, smul_eq_mul, T]
  refine mul_ne_zero (fun h0 => hνg (Multiplicative.toAdd.injective h0)) (mul_ne_zero hk ?_)
  intro h0
  have h1 := congrArg (fun g => (circleHom (Φ.comp
    (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X))) y₀ g).toAdd) hT
  simp only [map_zpow, toAdd_zpow, T, h0, smul_eq_mul, mul_zero] at h1
  refine hΦ (Set.inclusion sdiff_subset y₀) (Multiplicative.toAdd.injective ?_)
  rw [toAdd_one, ← (mul_eq_zero.1 h1).resolve_left hi, circleHom_comp, hincl]
  rfl

end LowDimensionalTopology.Tower.IsCollarDrilled

end

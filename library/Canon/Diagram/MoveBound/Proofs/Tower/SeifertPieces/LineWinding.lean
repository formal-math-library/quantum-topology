/-
Windings along the lines of a torus with periodic coordinates.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.OneTorus
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Generator

/-!
# Windings along lines

The winding of a map to the circle along the straight line of a lattice vector is given by its
periods.  So in a solid torus of a level whose first coordinate circle is the fibre, with the
generator of the periods over it winding `p` times there, the fibre has a `p`-th root.

## Main results

* `LowDimensionalTopology.Tower.circleHom_line`: the winding along a line.
* `LowDimensionalTopology.Tower.exists_root_of_solidTorus`: the root of the fibre.

This file contains auxiliary lemmas only.
-/

open Set Topology Complex Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The winding of a map to the circle along a line of periodic coordinates. -/
theorem circleHom_line {Y : Type*} [TopologicalSpace Y] (f : C(Y, Circle)) {c : ℂ → Y}
    {G : C(ℂ, ℝ)} (hG : ∀ z, Circle.exp (2 * Real.pi * G z) = f (c z)) {k : ℤ × ℤ}
    (hper : ∀ z (a b : ℤ), G (z + (a + b * I)) = G z + a * k.1 + b * k.2) (a b : ℤ) {y : Y}
    (l : Path y y) (hl : ∀ s : unitInterval, l s = c ((s : ℝ) * (a + b * I))) :
    circleHom f y (fromPath (qmk l)) = Multiplicative.ofAdd (a * k.1 + b * k.2) := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map f.continuous)
    ⟨fun s => 2 * Real.pi * G ((s : ℝ) * (a + b * I)), by fun_prop⟩ (fun s => ?_) _).2 ?_
  · show Circle.exp (2 * Real.pi * G _) = f (l s)
    rw [hG, hl]
  · have h := hper 0 a b
    rw [zero_add] at h
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
      Complex.ofReal_zero, one_mul, zero_mul, h]
    push_cast
    ring

/-- The line of a lattice vector in a torus with a chart, as a loop in a set around it. -/
theorem IsTorusChart.exists_lineLoop {N : ℕ} {T Y : Set E3} {c : ℂ → E3} {d : E3 → ℂ}
    (hc : IsTorusChart N T c d) (hTY : T ⊆ Y) (a b : ℤ) {y : Y} (hy : (y : E3) = c 0) :
    ∃ l : Path y y, ∀ s : unitInterval, (l s : E3) = c ((s : ℝ) * (a + b * I)) := by
  have hcont : Continuous fun s : unitInterval =>
      (⟨c ((s : ℝ) * (a + b * I)), hTY (hc.apply_mem _)⟩ : Y) :=
    (hc.continuous.comp (by fun_prop)).subtype_mk _
  refine ⟨⟨⟨_, hcont⟩, ?_, ?_⟩, fun s => rfl⟩
  · refine Subtype.ext ?_
    simp [hy]
  · refine Subtype.ext ?_
    simpa [hy] using hc.apply_add 0 a b

/-- A three-manifold in space has interior. -/
theorem interior_nonempty_of_isTopologicalManifold {V : Set E3}
    (hV : TopManifold.IsTopologicalManifold 3 V) (hne : V.Nonempty) :
    (interior V).Nonempty := by
  have : Nonempty V := hne.to_subtype
  obtain ⟨z, hz⟩ := hV.toOther.dense_manifoldInterior.nonempty
  refine ⟨z, by_contra fun h => ?_⟩
  have hb : z ∈ TopManifold.boundary 3 V :=
    (boundary_eq_preimage_frontier hV).superset ⟨subset_closure z.2, h⟩
  rw [hV.boundary_eq_other] at hb
  exact hb hz

variable {N : ℕ} {X : Set E3} {h : ∀ x : X, FundamentalGroup X x}

/-- A root of the fibre in a solid torus of the level. -/
theorem exists_root_of_solidTorus {V : Set E3} (hVX : V ⊆ X) (hV : IsClosed V)
    (eV : V ≃ₜ Canon.SolidTorus) {cV : ℂ → E3} {dV : E3 → ℂ}
    (hcV : IsTorusChart N (frontier V) cV dV) {bV : C(ℂ, frontier V)}
    (hbc : ∀ z, (bV z : E3) = cV z) {p v : ℤ} (hco : IsCoprime p v)
    (hS : sidePeriods bV V = range fun j : ℤ => j • (p, v)) {x : X} (hx : (x : E3) = cV 0)
    (l : Path x x) (hl : ∀ s : unitInterval, (l s : E3) = cV (s : ℝ))
    (hclass : fromPath (qmk l) = h x) :
    ∃ g : FundamentalGroup X x, g ^ p = h x := by
  classical
  obtain ⟨f, gf, hf, hgf, hk⟩ : ((p, v) : ℤ × ℤ) ∈ sidePeriods bV V :=
    hS ▸ ⟨1, one_smul _ _⟩
  have hbV : IsLatticeCover bV := ⟨fun y => ⟨dV y, Subtype.ext ((hbc _).trans
    (hcV.section_spec y y.2).1)⟩, fun z w => by rw [Subtype.ext_iff, hbc, hbc, hcV.eq_iff]⟩
  obtain ⟨G, hG, hGper⟩ := hbV.exists_lift_periods gf
  rw [hk] at hGper
  let fV : C(V, Circle) := ⟨V.domRestrict f, hf.domRestrict⟩
  let cV' : ℂ → V := fun z => ⟨cV z, hV.frontier_subset (hcV.apply_mem z)⟩
  have hG' : ∀ z, Circle.exp (2 * Real.pi * G z) = fV (cV' z) := fun z => by
    rw [hG, hgf, hbc]
    rfl
  obtain ⟨a, b, hab⟩ := hco
  obtain ⟨z, hz⟩ : ∃ z : V, (z : E3) = cV 0 := ⟨cV' 0, rfl⟩
  obtain ⟨l₁, hl₁⟩ := hcV.exists_lineLoop hV.frontier_subset a b hz
  obtain ⟨l₂, hl₂⟩ := hcV.exists_lineLoop hV.frontier_subset 1 0 hz
  set g₁ : FundamentalGroup V z := fromPath (qmk l₁)
  have h1 : circleHom fV z g₁ = Multiplicative.ofAdd (1 : ℤ) :=
    (circleHom_line fV hG' hGper a b l₁ fun s => Subtype.ext (hl₁ s)).trans
      (congrArg _ hab)
  have h2 : circleHom fV z (fromPath (qmk l₂)) = Multiplicative.ofAdd p :=
    (circleHom_line fV hG' hGper 1 0 l₂ fun s => Subtype.ext (hl₂ s)).trans
      (congrArg _ (by simp))
  -- the group of the solid torus is that of the winding
  have : SimplyConnectedSpace Canon.ClosedDisc :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let E : FundamentalGroup V z ≃* Multiplicative ℤ :=
    (MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph eV z)).trans
      (FundamentalGroup.circleProdEquiv (eV z).1 (eV z).2)
  have hinj : Function.Injective (circleHom fV z) := by
    refine (injective_iff_map_eq_one _).2 fun u hu => E.injective ?_
    rw [map_one]
    have key : ∀ w, (circleHom fV z w).toAdd =
        (E w).toAdd * (circleHom fV z (E.symm (.ofAdd 1))).toAdd := fun w => by
      conv_lhs => rw [← E.symm_apply_apply w, show E w = Multiplicative.ofAdd (1 : ℤ) ^ (E w).toAdd
        by rw [← ofAdd_zsmul]; simp]
      rw [map_zpow, map_zpow, toAdd_zpow, smul_eq_mul]
    have hu' := key u
    have h1' := key g₁
    rw [hu, toAdd_one] at hu'
    rw [h1, toAdd_ofAdd] at h1'
    refine Multiplicative.toAdd.injective ((mul_eq_zero.1 hu'.symm).resolve_right fun h0 => ?_)
    rw [h0, mul_zero] at h1'
    exact one_ne_zero h1'
  have hpow : g₁ ^ p = fromPath (qmk l₂) := hinj (by
    rw [map_zpow, h1, h2, ← ofAdd_zsmul, smul_eq_mul, mul_one])
  obtain rfl : x = Set.inclusion hVX z := Subtype.ext (hx.trans hz.symm)
  let i : C(V, X) := ⟨Set.inclusion hVX, continuous_inclusion hVX⟩
  refine ⟨FundamentalGroup.map i z g₁, ?_⟩
  rw [← map_zpow, hpow, ← hclass]
  refine congrArg (fun r => fromPath (qmk r)) (Path.ext (funext fun s => Subtype.ext ?_))
  show (l₂ s : E3) = l s
  rw [hl₂, hl]
  simp

end LowDimensionalTopology.Tower

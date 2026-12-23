import Canon.Braid.Homological.PuncturedDisc
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.Monoid

/-!
# Unordered pairs of points in a punctured disc

For a finite set `P` of marked interior points of the closed unit disc `D`, this file defines
the configuration space of unordered pairs of distinct points of `D` that are not marked, its
base point on the boundary circle, and the action on it of the homeomorphisms of the disc that
preserve `P`.

## Main definitions

* `Braid.PairConfig P`: the configuration space, a quotient of a subspace of `D × D`.
* `Braid.PairConfig.mk`: the unordered pair of two distinct unmarked points.
* `Braid.PairConfig.base P`: the base point, a pair of points of the boundary circle.
* `Braid.PairConfig.map P h`: the homeomorphism of the configuration space induced by a member
  `h` of `Braid.discHomeoGroup P`.
-/

namespace Braid

/-- The ordered pairs of distinct points of the closed unit disc neither of which is marked. -/
def orderedConfig (P : Finset (Metric.ball (0 : ℂ) 1)) :
    Set (Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : ℂ) 1) :=
  {w | (w.1 : ℂ) ∉ punctures P ∧ (w.2 : ℂ) ∉ punctures P ∧ w.1 ≠ w.2}

/-- Two ordered pairs are related when they are equal or differ by exchanging their entries. -/
def swapRel (P : Finset (Metric.ball (0 : ℂ) 1)) (a b : orderedConfig P) : Prop :=
  (a : Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : ℂ) 1) = b ∨
    (a : Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : ℂ) 1) = Prod.swap b.1

theorem swapRel_equivalence (P : Finset (Metric.ball (0 : ℂ) 1)) : Equivalence (swapRel P) where
  refl := fun _ => Or.inl rfl
  symm := fun h => h.elim (fun h => Or.inl h.symm)
    (fun h => Or.inr (by rw [h, Prod.swap_swap]))
  trans := fun h h' => by
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')
    · exact Or.inr (by rw [h, h'])
    · exact Or.inl (by rw [h, h', Prod.swap_swap])

/-- The equivalence relation on the ordered pairs that forgets the order of a pair. -/
def swapSetoid (P : Finset (Metric.ball (0 : ℂ) 1)) : Setoid (orderedConfig P) :=
  ⟨swapRel P, swapRel_equivalence P⟩

noncomputable section

/-- The configuration space of unordered pairs of distinct points of the closed unit disc `D`
away from the finite set `P` of marked points: the set of ordered pairs `(x, y)` of points of `D`
with `x ≠ y` and neither of them marked, as a subspace of `D × D`, divided by the relation that
identifies `(x, y)` with `(y, x)`, with the quotient topology.

See more: bigelow-braid-groups-linear p.1
Convention: the disc is the closed unit disc centred at the origin, as for `discHomeoGroup`; its boundary points may belong to a pair. -/
def PairConfig (P : Finset (Metric.ball (0 : ℂ) 1)) : Type :=
  Quotient (swapSetoid P)
deriving TopologicalSpace

end

namespace PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The ordered pair of two distinct unmarked points of the disc belongs to `orderedConfig P`. -/
theorem mem_orderedConfig {x y : Metric.closedBall (0 : ℂ) 1} (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) : (x, y) ∈ orderedConfig P :=
  ⟨hx, hy, hxy⟩

/-- The unordered pair `{x, y}` of two distinct unmarked points of the disc, as a point of the
configuration space. -/
def mk (x y : Metric.closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) : PairConfig P :=
  Quotient.mk (swapSetoid P) ⟨(x, y), mem_orderedConfig P hx hy hxy⟩

end PairConfig

/-- The western base point `(-3 - 4 i) / 5` on the boundary circle, to the left of the imaginary
axis. -/
noncomputable def baseWest : ℂ := ⟨-3 / 5, -4 / 5⟩

/-- The eastern base point `(3 - 4 i) / 5` on the boundary circle, to the right of the imaginary
axis. -/
noncomputable def baseEast : ℂ := ⟨3 / 5, -4 / 5⟩

theorem norm_baseWest : ‖baseWest‖ = 1 := by
  have h : ((-3 / 5 : ℝ) * (-3 / 5) + (-4 / 5) * (-4 / 5)) = 1 := by norm_num
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [baseWest, h]

theorem norm_baseEast : ‖baseEast‖ = 1 := by
  have h : ((3 / 5 : ℝ) * (3 / 5) + (-4 / 5) * (-4 / 5)) = 1 := by norm_num
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [baseEast, h]

theorem baseWest_ne_baseEast : baseWest ≠ baseEast := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [baseWest, baseEast] at h'

/-- A point of the unit circle is not marked. -/
theorem not_mem_punctures_of_norm_eq_one (P : Finset (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : ‖z‖ = 1) : z ∉ punctures P := by
  rintro ⟨p, -, rfl⟩
  have hp : ‖(p : ℂ)‖ < 1 := mem_ball_zero_iff.1 p.2
  exact absurd hz hp.ne

namespace PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The base point of the configuration space: the unordered pair of the two points
`(-3 - 4 i) / 5` and `(3 - 4 i) / 5` of the boundary circle.

See more: bigelow-braid-groups-linear p.1
Convention: the two boundary points are taken in the lower half plane, the first to the left of the second. -/
noncomputable def base : PairConfig P :=
  mk P ⟨baseWest, by simp [norm_baseWest]⟩ ⟨baseEast, by simp [norm_baseEast]⟩
    (not_mem_punctures_of_norm_eq_one P norm_baseWest)
    (not_mem_punctures_of_norm_eq_one P norm_baseEast)
    (fun h => baseWest_ne_baseEast (congrArg Subtype.val h))

end PairConfig

/-- A member of `discHomeoGroup P` carries two distinct unmarked points of the disc to two
distinct unmarked points. -/
theorem orderedConfigMap_mem (P : Finset (Metric.ball (0 : ℂ) 1)) (h : discHomeoGroup P)
    (w : orderedConfig P) : (h.1 w.1.1, h.1 w.1.2) ∈ orderedConfig P :=
  ⟨(h.2.2 w.1.1).not.2 w.2.1, (h.2.2 w.1.2).not.2 w.2.2.1, fun e => w.2.2.2 (h.1.injective e)⟩

/-- A member `h` of `discHomeoGroup P` applied to both entries of an ordered pair. -/
noncomputable def orderedConfigMap (P : Finset (Metric.ball (0 : ℂ) 1)) (h : discHomeoGroup P) :
    orderedConfig P → orderedConfig P :=
  fun w => ⟨(h.1 w.1.1, h.1 w.1.2), orderedConfigMap_mem P h w⟩

theorem continuous_orderedConfigMap (P : Finset (Metric.ball (0 : ℂ) 1))
    (h : discHomeoGroup P) : Continuous (orderedConfigMap P h) := by
  unfold orderedConfigMap
  refine Continuous.subtype_mk ?_ _
  exact ((h.1.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (h.1.continuous.comp (continuous_snd.comp continuous_subtype_val)))

namespace PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- Applying a member of `discHomeoGroup P` to both entries respects the exchange of entries. -/
theorem orderedConfigMap_rel (h : discHomeoGroup P) {a b : orderedConfig P}
    (hab : swapRel P a b) : swapRel P (orderedConfigMap P h a) (orderedConfigMap P h b) := by
  rcases hab with hab | hab
  · exact Or.inl (by simp [orderedConfigMap, hab])
  · exact Or.inr (by simp [orderedConfigMap, hab])

/-- The self-map of the configuration space induced by a member `h` of `discHomeoGroup P`:
the unordered pair `{x, y}` goes to `{h x, h y}`. -/
noncomputable def mapFun (h : discHomeoGroup P) : PairConfig P → PairConfig P :=
  Quotient.map (orderedConfigMap P h) (fun _ _ hab => orderedConfigMap_rel P h hab)

theorem continuous_mapFun (h : discHomeoGroup P) : Continuous (mapFun P h) :=
  Continuous.quotient_map' (continuous_orderedConfigMap P h) _

theorem mapFun_mul (h g : discHomeoGroup P) (c : PairConfig P) :
    mapFun P (h * g) c = mapFun P h (mapFun P g c) := by
  induction c using Quotient.inductionOn with
  | _ w => rfl

theorem mapFun_one (c : PairConfig P) : mapFun P 1 c = c := by
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- The homeomorphism of the configuration space induced by a member `h` of `discHomeoGroup P`,
the action of `h` on unordered pairs: `{x, y}` goes to `{h x, h y}`.

See more: bigelow-braid-groups-linear p.2
Convention: a braid of the source is a class of members of `discHomeoGroup P` and acts through a member `h` of its class; the map is that of the member. -/
noncomputable def map (h : discHomeoGroup P) : PairConfig P ≃ₜ PairConfig P where
  toFun := mapFun P h
  invFun := mapFun P h⁻¹
  left_inv c := by rw [← mapFun_mul, inv_mul_cancel, mapFun_one]
  right_inv c := by rw [← mapFun_mul, mul_inv_cancel, mapFun_one]
  continuous_toFun := continuous_mapFun P h
  continuous_invFun := continuous_mapFun P h⁻¹

end PairConfig

end Braid

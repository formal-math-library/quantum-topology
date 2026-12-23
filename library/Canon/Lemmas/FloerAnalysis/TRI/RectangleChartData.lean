/-
Chart families along the strip of a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart

/-!
# Charts along a rectangle

A rectangle of height `h` is the strip without `0` and `(0, h)`, with four ends: low, at the two
punctures in their coordinates `cornerMap`, and high.  A chart family along it is a family of
inverse charts that deep in every end depends only on the abscissa of the end coordinate, has the
zero section at the vertex there, and in which the four subsets are the real vectors on the right
edge and on the three parts of the left one.  A rectangle near the reference is a section with
small values.

## Main definitions

* `FloerAnalysis.rectangleStrip`: the closed strip without the two punctures.
* `FloerAnalysis.IsRectangleChart`: the hypotheses on a chart family.
* `FloerAnalysis.IsRectangleSection`: the rectangle `u` is the section `ξ` of the family.

## Main results

* `FloerAnalysis.rectangleStrip_eq`: it is the punctured strip of the heights `0` and `h`.
* `FloerAnalysis.holoMap_cornerMap_eq`: the coordinate at a puncture is that at the origin moved.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The closed strip without the origin and `(0, h)`. -/
def rectangleStrip (h : ℝ) : Set (ℝ × ℝ) :=
  strip \ {0, (0, h)}

/-- The coordinate at the puncture of height `c` is that at the origin, moved. -/
theorem holoMap_cornerMap_eq (c : ℝ) (p : ℝ × ℝ) :
    holoMap (cornerMap c) p = cornerCoord (p + (0, -c)) := by
  simp only [cornerCoord, holoMap, cornerMap, cornerExp,
    Complex.equivRealProdCLM_symm_apply, Prod.fst_add, Prod.snd_add, add_zero]
  push_cast
  ring_nf

/-- A point of the closed strip avoids a puncture when its size there is not zero. -/
theorem cornerSize_ne_zero_iff {p : ℝ × ℝ} (hp : p ∈ strip) (c : ℝ) :
    cornerSize c (Complex.equivRealProdCLM.symm p) ≠ 0 ↔ p ≠ (0, c) := by
  have hre : (Complex.equivRealProdCLM.symm p).re ∈ Icc (0 : ℝ) 1 := by
    simpa [Complex.equivRealProdCLM_symm_apply, strip] using hp.1
  rw [ne_eq, cornerSize_eq_zero_iff hre]
  constructor <;> intro h e <;> apply h
  · subst e
    simp [Complex.equivRealProdCLM_symm_apply]
  · rw [← Complex.equivRealProdCLM.apply_symm_apply p, e]
    simp [Complex.equivRealProdCLM_apply]

/-- It is the punctured strip of the heights `0` and `h`. -/
theorem rectangleStrip_eq (h : ℝ) :
    rectangleStrip h = Punctured.puncturedStrip ({0, h} : Finset ℝ) := by
  ext p
  simp only [rectangleStrip, Punctured.puncturedStrip, Set.mem_sdiff, mem_insert_iff,
    mem_singleton_iff, not_or, Finset.mem_insert, Finset.mem_singleton, mem_ofPred_eq,
    forall_eq_or_imp, forall_eq]
  exact and_congr_right fun hp => by rw [cornerSize_ne_zero_iff hp, cornerSize_ne_zero_iff hp]; rfl

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The hypotheses on a chart family `Φ` with inverse `Ψ` along a rectangle of height `h` with
vertices `x`, `y`, `z`, `v`: on the open sets `V` and `W` it is smooth with invertible fibre
derivative and smooth inverse; `V` contains the ball of radius `ρ` over the strip without the
punctures; beyond `R` in each of the four end coordinates only their abscissa matters and the
zero section is the vertex; on the edges `Ta` at `s = 1` and `Tb`, `Tc`, `Td` at `s = 0` below,
between and above the punctures are exactly the real vectors. -/
structure IsRectangleChart (Ta Tb Tc Td : Set X) (h : ℝ) (x y z v : X)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) : Prop where
  height_pos : 0 < h
  radius_pos : 0 < ρ
  time_nonneg : 0 ≤ R
  isOpen_source : IsOpen V
  isOpen_target : IsOpen W
  subset_source : rectangleStrip h ×ˢ ball 0 ρ ⊆ V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V
  isInvertible : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible
  contMDiffOn_inverse :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W
  left_inv : ∀ q ∈ V, (q.1, Φ q) ∈ W ∧ Ψ (q.1, Φ q) = q.2
  right_inv : ∀ q ∈ W, (q.1, Ψ q) ∈ V ∧ Φ (q.1, Ψ q) = q.2
  static_pos : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < q.1.2 → R < t →
    ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)
  static_neg : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → q.1.2 < -R → t < -R →
    ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)
  static_puncture : ∀ c ∈ ({0, h} : Finset ℝ), ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (p : ℝ × ℝ),
    q ∈ V → q.1 ∈ rectangleStrip h → p ∈ rectangleStrip h →
    (holoMap (cornerMap c) q.1).2 < -R → (holoMap (cornerMap c) p).2 < -R →
    (holoMap (cornerMap c) q.1).1 = (holoMap (cornerMap c) p).1 →
    (p, q.2) ∈ V ∧ Φ q = Φ (p, q.2)
  zero_pos : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < p.2 → Φ (p, 0) = v
  zero_neg : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → p.2 < -R → Φ (p, 0) = x
  zero_origin : ∀ p ∈ rectangleStrip h, (holoMap (cornerMap 0) p).2 < -R → Φ (p, 0) = y
  zero_height : ∀ p ∈ rectangleStrip h, (holoMap (cornerMap h) p).2 < -R → Φ (p, 0) = z
  edge_one : ∀ t : ℝ, ∀ ξ ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((1, t), ξ) ∈ Ta ↔ ξ ∈ realVectors d
  edge_lower : ∀ t < (0 : ℝ), ∀ ξ ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((0, t), ξ) ∈ Tb ↔ ξ ∈ realVectors d
  edge_middle : ∀ t : ℝ, 0 < t → t < h → ∀ ξ ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((0, t), ξ) ∈ Tc ↔ ξ ∈ realVectors d
  edge_upper : ∀ t : ℝ, h < t → ∀ ξ ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((0, t), ξ) ∈ Td ↔ ξ ∈ realVectors d

/-- The rectangle `u` is the section `ξ` of the chart family: the values of `ξ` stay in a ball of
radius less than `ρ`, and on the strip without the punctures `u` is their image. -/
def IsRectangleSection (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ : ℝ)
    (ξ : ℝ × ℝ → Fin d → ℂ) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  (∃ r < ρ, ∀ p ∈ rectangleStrip h, ‖ξ p‖ ≤ r) ∧
    ∀ p ∈ rectangleStrip h, stripForm u p = Φ (p, ξ p)

namespace IsRectangleChart

variable {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

/-- The zero section lies in the domain. -/
theorem zero_mem (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) {p : ℝ × ℝ}
    (hp : p ∈ rectangleStrip h) : (p, (0 : Fin d → ℂ)) ∈ V :=
  H.subset_source ⟨hp, mem_ball_self H.radius_pos⟩

/-- A section is read off from its rectangle by the inverse chart. -/
theorem inverse_stripForm (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    {ξ : ℝ × ℝ → Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hξ : IsRectangleSection h Φ ρ ξ u) {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    (p, stripForm u p) ∈ W ∧ Ψ (p, stripForm u p) = ξ p := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  rw [hξ.2 p hp]
  exact H.left_inv (p, ξ p)
    (H.subset_source ⟨hp, mem_ball_zero_iff.2 ((hle p hp).trans_lt hr)⟩)

end IsRectangleChart

end FloerAnalysis

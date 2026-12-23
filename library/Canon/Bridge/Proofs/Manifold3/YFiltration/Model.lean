import Canon.Bridge.Proofs.Manifold3.YFiltration.Axes
import Canon.Bridge.Proofs.Manifold3.YFiltration.Tubes

/-!
# The two filtrations from an isotopy of six loops

The straightening of the three lines, followed by any diffeomorphism `R` of space less the three
vertical lines, embeds the flat Y-clasper in the standard handlebody, and the squeeze gives the
embedding back.  So the two filtrations by Y-graphs agree as soon as the images of the six cores
move inside the handlebody to the six standard curves.

## Main results

* `Clasper.map_yFiltration_eq_of_loops`: the two filtrations agree, given the moving loops.
* `Clasper.map_yFiltration_eq_of_turns`: the case in which the diffeomorphism turns the three
  axes over, between two affine changes of the height.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- **The two filtrations agree once six loops are isotopic.**  `R` is an orientation-preserving
diffeomorphism of `ℝ × ℂ` which carries space less the three vertical lines to itself, with
inverse `R'`; `H` moves, inside the handlebody, the images of the six cores under `R`,
straightened, to the standard curves. -/
theorem map_yFiltration_eq_of_loops {R R' : ℝ × ℂ → ℝ × ℂ} (hl : LeftInverse R' R)
    (hr : RightInverse R' R)
    (hR : ∀ x, SmoothPosAt R x) (hR' : ∀ x, SmoothPosAt R' x)
    (hRD : MapsTo R flatYPunctured flatYPunctured)
    (hR'D : MapsTo R' flatYPunctured flatYPunctured)
    {σ : Bool × Fin 3 ≃ Bool × Fin 3} {H : Bool × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c))) (hHp : ∀ c u, Periodic (H c u) 1)
    (hHD : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ Canon.yGraphDomain)
    (hHd : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (H c u) t ≠ 0)
    (hHi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c d s t, H c u s = H d u t → c = d ∧ ∃ k : ℤ, t = s + k)
    (hH0 : ∀ c t, H c 0 t =
      yGraphUnstraighten (R (flatYTube (σ c) (2 * Real.pi * t, 0))))
    (hH1 : ∀ c, range (H c 1) = Canon.yGraphComponent c) (A : Type) [CommRing A] (d : ℕ) :
    (Manifold3.yFiltration A d).map
        (Finsupp.lmapDomain A A Manifold3.HomologySphereClass.otherEquiv) =
      Canon.yGraphFiltration A d := by
  obtain ⟨S, hSi, hS, hSo, hSD, hSid⟩ := exists_flatYSqueeze
  have hRc : ContDiff ℝ ∞ R := contDiff_iff_contDiffAt.2 fun x => (hR x).1
  have hR'c : ContDiff ℝ ∞ R' := contDiff_iff_contDiffAt.2 fun x => (hR' x).1
  have hG := contMDiff_iff_contDiff.1 contMDiff_yGraphStraighten
  have hG' := contMDiff_iff_contDiff.1 contMDiff_yGraphUnstraighten
  have hdom : MapsTo (R' ∘ yGraphStraighten) Canon.yGraphDomain flatYPunctured :=
    hR'D.comp mapsTo_yGraphStraighten
  have hSc : ContDiffOn ℝ ∞ S flatYPunctured := contMDiffOn_iff_contDiffOn.1 hS
  refine map_yFiltration_eq_of_isotopy (K := yGraphUnstraighten ∘ R)
    ((LeftInverse.injective yGraphStraighten_unstraighten).comp hl.injective) (hG'.comp hRc)
    (fun y => Manifold.Orientation.PreservesAt.comp (preservesAt_yGraphUnstraighten _)
      (hR y).preservesAt (contMDiff_yGraphUnstraighten.mdifferentiableAt (by simp))
      ((hR y).contMDiffAt.mdifferentiableAt (by simp)))
    (fun y hy => mapsTo_yGraphUnstraighten (hRD (flatYDomain_subset_flatYPunctured hy)))
    (J₀ := S ∘ R' ∘ yGraphStraighten) ?_ (hSc.comp (hR'c.comp hG).contDiffOn hdom) ?_
    (hSD.comp hdom) ?_ hH hHp hHD hHd hHi hH0 hH1 A d
  · intro p hp q hq h
    have h1 : R' (yGraphStraighten p) = R' (yGraphStraighten q) := hSi (hdom hp) (hdom hq) h
    have h2 : Injective R' := hr.injective
    exact (LeftInverse.injective yGraphUnstraighten_straighten) (h2 h1)
  · intro p hp
    exact Manifold.Orientation.PreservesAt.comp (hSo _ (hdom hp))
      (Manifold.Orientation.PreservesAt.comp (hR' _).preservesAt (preservesAt_yGraphStraighten p)
        ((hR' _).contMDiffAt.mdifferentiableAt (by simp))
        (contMDiff_yGraphStraighten.mdifferentiableAt (by simp)))
      ((hS.contMDiffAt (isOpen_flatYPunctured.mem_nhds (hdom hp))).mdifferentiableAt (by simp))
      ((hR'c.comp hG).contMDiff.mdifferentiableAt (by simp))
  · intro c q
    show S (R' (yGraphStraighten (yGraphUnstraighten (R (flatYTube c q))))) = flatYTube c q
    rw [yGraphStraighten_unstraighten, hl]
    exact hSid (flatYTube_mem_flatYTubeRegion c q)

/-! ### The diffeomorphism which turns the axes over -/

/-- The turns of the three axes by the angles `α k`, one after another. -/
def axisTurns (α : Fin 3 → ℝ → ℝ) : ℝ × ℂ → ℝ × ℂ :=
  axisTurn 2 (α 2) ∘ axisTurn 1 (α 1) ∘ axisTurn 0 (α 0)

/-- The turns of the three axes by the opposite angles, in the opposite order. -/
def axisTurnsInv (α : Fin 3 → ℝ → ℝ) : ℝ × ℂ → ℝ × ℂ :=
  axisTurn 0 (fun x => -α 0 x) ∘ axisTurn 1 (fun x => -α 1 x) ∘ axisTurn 2 fun x => -α 2 x

theorem leftInverse_axisTurnsInv (α : Fin 3 → ℝ → ℝ) :
    LeftInverse (axisTurnsInv α) (axisTurns α) := fun p => by
  simp [axisTurns, axisTurnsInv, axisTurn_neg_apply]

theorem rightInverse_axisTurnsInv (α : Fin 3 → ℝ → ℝ) :
    RightInverse (axisTurnsInv α) (axisTurns α) := fun p => by
  have h : ∀ k q, axisTurn k (α k) (axisTurn k (fun x => -α k x) q) = q := fun k q => by
    simpa using axisTurn_neg_apply k (fun x => -α k x) q
  simp [axisTurns, axisTurnsInv, h]

/-- A change of the heights carries space less the three lines to itself. -/
theorem mapsTo_heightMap_flatYPunctured (s : ℝ → ℝ) :
    MapsTo (heightMap s) flatYPunctured flatYPunctured := fun _ hp => hp

/-- An affine increasing change of the height is smooth with positive Jacobian. -/
theorem smoothPosAt_heightMap_affine {a : ℝ} (ha : 0 < a) (b : ℝ) (p : ℝ × ℂ) :
    SmoothPosAt (heightMap fun h => a * h + b) p :=
  smoothPosAt_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const)
    (fun h => ⟨a, ha, by simpa using ((hasDerivAt_id h).const_mul a).add_const b⟩) p

/-- **The two filtrations agree once the turned loops are isotopic to the standard ones.**  The
angles `α k` are `π`, up to `2π`, at the line of slot `k` and `0` at the other two lines. -/
theorem map_yFiltration_eq_of_turns {α : Fin 3 → ℝ → ℝ} (hα : ∀ k, ContDiff ℝ ∞ (α k))
    (hk : ∀ k, Real.sin (α k (26 / 5)) = 0) (h0 : ∀ k, α k (-(13 / 5)) = 0)
    {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    {σ : Bool × Fin 3 ≃ Bool × Fin 3} {H : Bool × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c))) (hHp : ∀ c u, Periodic (H c u) 1)
    (hHD : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ Canon.yGraphDomain)
    (hHd : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (H c u) t ≠ 0)
    (hHi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c d s t, H c u s = H d u t → c = d ∧ ∃ k : ℤ, t = s + k)
    (hH0 : ∀ c t, H c 0 t = yGraphUnstraighten (heightMap (fun h => a * h + b)
      (axisTurns α (heightMap (fun h => a' * h + b')
        (flatYTube (σ c) (2 * Real.pi * t, 0))))))
    (hH1 : ∀ c, range (H c 1) = Canon.yGraphComponent c) (A : Type) [CommRing A] (d : ℕ) :
    (Manifold3.yFiltration A d).map
        (Finsupp.lmapDomain A A Manifold3.HomologySphereClass.otherEquiv) =
      Canon.yGraphFiltration A d := by
  have hneg : ∀ k, ContDiff ℝ ∞ fun x => -α k x := fun k => (hα k).neg
  have hc : ∀ {a : ℝ}, 0 < a → ∀ (b h : ℝ), a * (a⁻¹ * h + -(a⁻¹ * b)) + b = h := fun {a} ha b h => by
    field_simp
    ring
  have hc' : ∀ {a : ℝ}, 0 < a → ∀ (b h : ℝ), a⁻¹ * (a * h + b) + -(a⁻¹ * b) = h := fun {a} ha b h =>
    by field_simp; ring
  have hm := mapsTo_heightMap_flatYPunctured
  refine map_yFiltration_eq_of_loops
    (R := heightMap (fun h => a * h + b) ∘ axisTurns α ∘ heightMap fun h => a' * h + b')
    (R' := heightMap (fun h => a'⁻¹ * h + -(a'⁻¹ * b')) ∘ axisTurnsInv α ∘
      heightMap fun h => a⁻¹ * h + -(a⁻¹ * b))
    (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_) ?_ ?_ hH hHp hHD hHd hHi hH0 hH1 A d
  · simp [heightMap, hc' ha, hc' ha', leftInverse_axisTurnsInv α _]
  · simp [heightMap, hc ha, hc ha', rightInverse_axisTurnsInv α _]
  · exact (smoothPosAt_heightMap_affine ha b _).comp ((((smoothPosAt_axisTurn 2 (hα 2) _).comp
      ((smoothPosAt_axisTurn 1 (hα 1) _).comp (smoothPosAt_axisTurn 0 (hα 0) _)))).comp
      (smoothPosAt_heightMap_affine ha' b' p))
  · exact (smoothPosAt_heightMap_affine (inv_pos.2 ha') _ _).comp
      (((smoothPosAt_axisTurn 0 (hneg 0) _).comp ((smoothPosAt_axisTurn 1 (hneg 1) _).comp
        (smoothPosAt_axisTurn 2 (hneg 2) _))).comp
        (smoothPosAt_heightMap_affine (inv_pos.2 ha) _ p))
  · intro p hp
    exact hm _ (axisTurn_mem_flatYPunctured (hk 2) (h0 2) (axisTurn_mem_flatYPunctured (hk 1)
      (h0 1) (axisTurn_mem_flatYPunctured (hk 0) (h0 0) (hm _ hp))))
  · intro p hp
    exact hm _ (axisTurn_mem_flatYPunctured (by simp [hk]) (by simp [h0])
      (axisTurn_mem_flatYPunctured (by simp [hk]) (by simp [h0])
        (axisTurn_mem_flatYPunctured (by simp [hk]) (by simp [h0]) (hm _ hp))))

end Clasper

end

/-
Y-claspers in parallel planes of Euclidean space.
-/
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.FiniteType

/-!
# Y-claspers in parallel planes

`Clasper.separatedY v` is the flat Y-clasper, put into `ℝ³` in the plane `x = v`.  These claspers
are pairwise disjoint Y-graphs, and each has an atlas without twists; no leaf of one of them goes
around a leaf of another one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The coordinates `(h, ζ) ↦ (h + a, Re ζ, Im ζ)` of the model space of the star charts. -/
def planePut (a : ℝ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  modelToEuclidean p + WithLp.toLp 2 ![a, 0, 0]

theorem contMDiff_planePut (a : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (planePut a) :=
  (modelToEuclidean.contDiff.add contDiff_const).contMDiff

theorem injective_planePut (a : ℝ) : Function.Injective (planePut a) := fun _ _ h =>
  modelToEuclidean.injective (add_left_injective _ h)

theorem preserves_planePut (a : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.euclidean 3) (planePut a) := fun x => by
  have h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun y : EuclideanSpace ℝ (Fin 3) => y + WithLp.toLp 2 ![a, 0, 0]) (modelToEuclidean x) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [fderiv_add_const, fderiv_fun_id]
    simp [ContinuousLinearMap.det]
  exact h.comp (preserves_modelToEuclidean x)
    ((differentiableAt_id.add_const _).mdifferentiableAt)
    modelToEuclidean.differentiableAt.mdifferentiableAt

/-- The flat Y-clasper in the plane `x = v` of `ℝ³`. -/
def separatedY {m : ℕ} (v : Fin m) :
    GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  (flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map _ ∅ (planePut (v : ℕ)) (contMDiff_planePut _)
    (injective_planePut _) (preserves_planePut _)
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) (fun _ => Iff.rfl)

theorem planePut_apply_zero (a : ℝ) (p : ℝ × ℂ) : planePut a p 0 = p.1 + a := by
  obtain ⟨h, ζ⟩ := p
  have hp : ((h, ζ) : ℝ × ℂ) = h • Manifold3.realComplexBasis 0 +
      ζ.re • Manifold3.realComplexBasis 1 + ζ.im • Manifold3.realComplexBasis 2 := by
    simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two]
  conv_lhs => rw [planePut, hp, map_add, map_add, map_smul, map_smul, map_smul,
    modelToEuclidean_basis, modelToEuclidean_basis, modelToEuclidean_basis]
  simp

/-- The surface of `separatedY v` lies in the plane `x = v`. -/
theorem apply_zero_of_mem_separatedY {m : ℕ} {v : Fin m} {x : EuclideanSpace ℝ (Fin 3)}
    (h : x ∈ (separatedY v).carrier) : x 0 = (v : ℕ) := by
  rw [separatedY, GraphClasper.carrier_map, flatY_carrier] at h
  obtain ⟨p, hp, rfl⟩ := h
  suffices p.1 = 0 by rw [planePut_apply_zero, this, zero_add]
  simp only [Set.mem_union, Set.mem_iUnion] at hp
  rcases hp with (⟨k, q, hq, rfl⟩ | hp) | ⟨k, q, hq, rfl⟩
  · simpa [slotRot, stdFlip] using hq.1.1
  · exact hp.1
  · simpa [slotRot] using hq.1

theorem disjoint_separatedY {m : ℕ} :
    Pairwise fun v w : Fin m => Disjoint (separatedY v).carrier (separatedY w).carrier :=
  fun _ _ hvw => Set.disjoint_left.2 fun _ hv hw => hvw (Fin.ext (Nat.cast_injective (R := ℝ)
    ((apply_zero_of_mem_separatedY hv).symm.trans (apply_zero_of_mem_separatedY hw))))

theorem isYGraph_separatedY {m : ℕ} (v : Fin m) : (separatedY v).IsYGraph := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [separatedY, GraphClasper.carrier_map]
  exact isConnected_flatY_carrier.image _ (contMDiff_planePut _).continuous.continuousOn

/-- The atlas of `separatedY v` has no twists, and the band at each slot of the node goes to the
leaf of the same number. -/
theorem isAtlas_separatedY {m : ℕ} (v : Fin m) :
    IsAtlas (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3)))
      (separatedY v).leaf
      (separatedY v).diskLeaf (separatedY v).node (separatedY v).edge flatYEnds (fun _ => false)
      (fun c => planePut (v : ℕ) ∘ flatYChart c) :=
  (isAtlas_flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map (contMDiff_planePut _)
    (injective_planePut _) (preserves_planePut _)
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) (fun _ => Iff.rfl)

end Clasper

end

/-
The chart of space in which the drawn modification lies over a coordinate cube.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Model
import Canon.Bridge.Proofs.CGP.State.Realises
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceFrame

/-!
# The chart of a modification

A coordinate cube of an oriented manifold, moved by the model map, is an oriented injective local
diffeomorphism of all of space that carries the box of a modification onto the cube.

## Main definitions

* `CGP.ModelBox.coords`: triples of real numbers as points of Euclidean space.
* `CGP.ModelBox.cube`: the unit cube.
* `CGP.ModelBox.boxChart`: the chart of space.

## Main results

* `CGP.ModelBox.exists_map_mem`: the model map into a neighbourhood of the cube.
* `CGP.ModelBox.image_boxMap`: the box goes onto the cube.
* `CGP.ModelBox.isLocalDiffeomorphAt_spaceMap`, `CGP.ModelBox.injective_spaceMap`,
  `CGP.ModelBox.isOrientationPreserving_spaceMap`: charts of all of space.
-/

open Set Module Canon
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge (SpaceChart)

noncomputable section

namespace CGP.ModelBox

/-- The space of the box. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Triples of real numbers as points of Euclidean space. -/
def coords : (ℝ × ℝ × ℝ) ≃L[ℝ] E3 :=
  (RibbonGraphB.spaceCoord.trans
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm).toContinuousLinearEquiv

/-- The point of a triple. -/
theorem coords_apply (v : ℝ × ℝ × ℝ) : coords v = !₂[v.1, v.2.1, v.2.2] := rfl

/-- The triple of a point. -/
theorem coords_symm_apply (x : E3) : coords.symm x = (x 0, x 1, x 2) := rfl

variable {N : Set (ℝ × ℝ × ℝ)}

/-- The unit cube. -/
def cube : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- The cube is the product of three unit intervals. -/
theorem cube_eq : cube = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := rfl

/-- Some model map has its values in a given neighbourhood of the cube. -/
theorem exists_map_mem (hN : IsOpen N) (hc : cube ⊆ N) :
    ∃ ε > (0 : ℝ), ∀ p, map ε p ∈ N := by
  have hk : IsCompact cube := by
    rw [cube_eq]
    exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_cthickening_subset_open hN hc
  refine ⟨δ, hδ, fun p => hsub ?_⟩
  obtain ⟨h1, h2, h3⟩ := map_mem hδ p
  have key : ∀ u ∈ Ioo (-δ) (1 + δ), ∃ v ∈ Icc (0 : ℝ) 1, dist u v ≤ δ := by
    intro u hu
    refine ⟨max 0 (min u 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    rcases le_total u 1 with h | h <;> rcases le_total 0 u with h' | h' <;>
      simp only [min_eq_left h, min_eq_right h, max_eq_left, max_eq_right, h', zero_le_one] <;>
      constructor <;> linarith [hu.1, hu.2]
  obtain ⟨a, ha, ha'⟩ := key _ h1
  obtain ⟨b, hb, hb'⟩ := key _ h2
  obtain ⟨c, hc, hc'⟩ := key _ h3
  refine Metric.mem_cthickening_of_dist_le _ (a, b, c) _ _ (cube_eq ▸ ⟨ha, hb, hc⟩) ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le ha' (max_le hb' hc')

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (ψ : SpaceChart o) {ε : ℝ} (hε : 0 < ε)
  (hmem : ∀ p, map ε p ∈ ψ.nhd)

/-- The derivative of the model map in triples of real numbers. -/
theorem exists_fderiv_map_coords (hε : 0 < ε) (p : ℝ × ℝ × ℝ) :
    ∃ A B D S : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ (map ε ∘ coords) p v = (-(A * v.2.1), B * v.1 + S * v.2.2, D * v.2.2) := by
  obtain ⟨A, B, D, S, hA, hB, hD, h⟩ := exists_fderiv_map hε (coords p)
  refine ⟨A, B, D, S, hA, hB, hD, fun v => ?_⟩
  rw [coords.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  exact (h (coords v)).trans (by simp [coords_apply])

/-- The coordinate cube moved by the model map, as a chart of all of space. -/
def boxChart : SpaceChart o where
  nhd := univ
  chart := ψ.chart ∘ map ε ∘ coords
  isOpen_nhd := isOpen_univ
  contMDiffOn := (ψ.contMDiffOn.comp
    (contMDiff_iff_contDiff.2 ((contDiff_map ε).comp coords.contDiff)).contMDiffOn
      fun p _ => hmem (coords p))
  injOn := fun p _ q _ h =>
    coords.injective (injective_map hε (ψ.injOn (hmem _) (hmem _) h))
  preservesAt p _ := by
    have hd : DifferentiableAt ℝ (map ε ∘ coords) p :=
      ((contDiff_map ε).comp coords.contDiff).differentiable (by simp) p
    refine Manifold.Orientation.PreservesAt.comp (ψ.preservesAt _ (hmem _)) ?_
      (ψ.mdifferentiableAt_chart (hmem _)) (mdifferentiableAt_iff_differentiableAt.2 hd)
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
      RibbonGraphB.finrank_space RibbonGraphB.finrank_space
      (Basis.ofEquivFun RibbonGraphB.spaceCoord) (Basis.ofEquivFun RibbonGraphB.spaceCoord)
      rfl rfl ?_
    obtain ⟨A, B, D, S, hA, hB, hD, h⟩ := exists_fderiv_map_coords hε p
    have e0 : Basis.ofEquivFun RibbonGraphB.spaceCoord 0 = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      RibbonGraphB.spaceBasis_apply.1
    have e1 : Basis.ofEquivFun RibbonGraphB.spaceCoord 1 = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :=
      RibbonGraphB.spaceBasis_apply.2.1
    have e2 : Basis.ofEquivFun RibbonGraphB.spaceCoord 2 = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
      RibbonGraphB.spaceBasis_apply.2.2
    have hc (w : Fin 3 → ℝ × ℝ × ℝ) (h0 : w 0 = (0, B, 0)) (h1 : w 1 = (-A, 0, 0))
        (h2 : w 2 = (0, S, D)) : 0 < (Basis.ofEquivFun RibbonGraphB.spaceCoord).det w := by
      have hm : (Basis.ofEquivFun RibbonGraphB.spaceCoord).toMatrix w =
          !![(w 0).1, (w 1).1, (w 2).1; (w 0).2.1, (w 1).2.1, (w 2).2.1;
            (w 0).2.2, (w 1).2.2, (w 2).2.2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      refine lt_of_lt_of_eq (mul_pos (mul_pos hA hB) hD) ?_
      rw [Basis.det_apply, hm, h0, h1, h2, Matrix.det_fin_three]
      simp
    have hb (b : Basis (Fin 3) ℝ (ℝ × ℝ × ℝ)) :
        (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (map ε ∘ coords) p (b i)) =
        fun i => fderiv ℝ (map ε ∘ coords) p (b i) := by
      funext i
      rw [mfderiv_eq_fderiv] <;> rfl
    refine lt_of_lt_of_eq (hc (fun i => fderiv ℝ (map ε ∘ coords) p
      (Basis.ofEquivFun RibbonGraphB.spaceCoord i)) ?_ ?_ ?_)
      (congrArg (Basis.ofEquivFun RibbonGraphB.spaceCoord).det
        (hb (Basis.ofEquivFun RibbonGraphB.spaceCoord))).symm
    · simp only [e0, h]
      simp
    · simp only [e1, h]
      simp
    · simp only [e2, h]
      simp

/-- A chart of all of space, read on Euclidean space. -/
def spaceMap (Φ : SpaceChart o) : E3 → M :=
  Φ.chart ∘ coords.symm

variable {Φ : SpaceChart o}

/-- A chart of all of space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_spaceMap (h : Φ.nhd = univ) (x : E3) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (spaceMap Φ) x :=
  IsLocalDiffeomorphAt.comp (𝓡 3) M (coords.symm.toDiffeomorph.isLocalDiffeomorph x)
    (g := Φ.chart) (Φ.isLocalDiffeomorphAt (h ▸ mem_univ _))

/-- A chart of all of space is injective. -/
theorem injective_spaceMap (h : Φ.nhd = univ) : Function.Injective (spaceMap Φ) :=
  fun _ _ e => coords.symm.injective (Φ.injOn (h ▸ mem_univ _) (h ▸ mem_univ _) e)

/-- A chart of all of space preserves orientation. -/
theorem isOrientationPreserving_spaceMap (h : Φ.nhd = univ) :
    Canon.IsOrientationPreserving (Canon.standardOrientation 3) o.toOther (spaceMap Φ) := by
  rw [← Manifold.Orientation.toOther_euclidean]
  refine ((Manifold.Orientation.euclidean 3).preserves_toOther_iff o _).2 fun x => ?_
  refine Manifold.Orientation.PreservesAt.comp (Φ.preservesAt _ (h ▸ mem_univ _)) ?_
    (Φ.mdifferentiableAt_chart (h ▸ mem_univ _))
    (mdifferentiableAt_iff_differentiableAt.2 coords.symm.differentiableAt)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) RibbonGraphB.finrank_space
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (Basis.orientation_reindex _ _).symm rfl ?_
  have hb : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) coords.symm x
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      fun i => Basis.ofEquivFun RibbonGraphB.spaceCoord i := by
    funext i
    rw [mfderiv_eq_fderiv, coords.symm.fderiv]
    apply coords.injective
    show coords (coords.symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, coords_apply]
    obtain ⟨e0, e1, e2⟩ := RibbonGraphB.spaceBasis_apply
    fin_cases i <;> ext j <;> fin_cases j <;> simp [e0, e1, e2]
  exact lt_of_lt_of_eq one_pos (((congrArg (Basis.ofEquivFun RibbonGraphB.spaceCoord).det hb).trans
    (Basis.det_self _)).symm)

/-- The map of space of the coordinate cube. -/
theorem spaceMap_boxChart (x : E3) :
    spaceMap (boxChart ψ hε hmem) x = ψ.chart (map ε x) :=
  congrArg (fun q => ψ.chart (map ε q)) (coords.apply_symm_apply x)

/-- The box goes onto the cube. -/
theorem image_boxMap :
    spaceMap (boxChart ψ hε hmem) '' ColouredTriple.modificationBox = ψ.chart '' cube := by
  rw [show spaceMap (boxChart ψ hε hmem) = ψ.chart ∘ map ε from
    funext (spaceMap_boxChart ψ hε hmem), image_comp, image_modificationBox hε, cube_eq]

end CGP.ModelBox

end

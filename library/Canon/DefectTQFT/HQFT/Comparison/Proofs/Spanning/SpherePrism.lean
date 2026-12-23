/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Filling
import Canon.Lemmas.DefectTQFT.Orbifold.PrismCylinder
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The cylinder over a sphere in twelve tetrahedra

For a sphere triangulated by the boundary of a tetrahedron, the staircase prism over the order
`0, 2, 1, 3` of the vertices, numbered with the bottom vertices `0, ..., 3` and the top vertices
`4, ..., 7` in the order of the sphere, is a `C¹` triangulation of the cylinder.  Its twelve
tetrahedra are known by their vertices, and it fills the cylinder between the two copies of every
mark on the triangulation of the sphere.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.spherePrism`: the triangulation.

## Main results

* `FieldTheoryResults.SurgeryHQFT.mem_spherePrism`: its faces.
* `FieldTheoryResults.SurgeryHQFT.exists_prismFilling`: the filling.
-/

open Set Function AbstractSimplicialComplex HQFT HQFT.StateSum
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  (h : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ M)

/-- A sphere triangulated by the boundary of the tetrahedron. -/
abbrev tetrahedralSurface : TriangulationB M :=
  (TriangulationB.simplexBoundaryB 2).mapHomeomorph h

/-- The exchange of the middle two vertices of the sphere. -/
def layerSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2

/-- The exchange of the middle two vertices in both layers. -/
def middleSwap : Equiv.Perm (Fin (4 + 4)) :=
  Equiv.swap 1 2 * Equiv.swap 5 6

/-- The cylinder over the sphere in twelve tetrahedra. -/
abbrev spherePrism : TriangulationB (DefectTQFT.PrismSpace 2 M) :=
  (DefectTQFT.prismCylinder (m := 2)
    ((tetrahedralSurface h).reindex layerSwap)).reindex middleSwap

/-- The faces of the cylinder, as a condition on sets of numbers. -/
def IsPrismFace (s : Finset (Fin (4 + 4))) : Prop :=
  s.image (TriangulationB.prismProj 4) ≠ ∅ ∧
    s.image (TriangulationB.prismProj 4) ≠ Finset.univ ∧
      ∀ a b : Fin 4, Fin.natAdd 4 a ∈ s.image middleSwap → Fin.castAdd 4 b ∈ s.image middleSwap →
        b ≤ a

instance : DecidablePred IsPrismFace := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The projection commutes with the exchange. -/
theorem prismProj_middleSwap : ∀ v : Fin (4 + 4),
    layerSwap (TriangulationB.prismProj 4 (middleSwap v)) = TriangulationB.prismProj 4 v := by
  decide

/-- **The faces of the cylinder.** -/
theorem mem_spherePrism {s : Finset (Fin (4 + 4))} :
    s ∈ (spherePrism h).faces ↔ IsPrismFace s := by
  have hinv : ∀ v, middleSwap.symm v = middleSwap v := by decide
  have e₁ : s.map middleSwap.symm.toEmbedding = s.image middleSwap := by
    rw [Finset.map_eq_image]
    exact Finset.image_congr fun v _ => hinv v
  have e₂ : ((s.image middleSwap).image (TriangulationB.prismProj 4)).map
      layerSwap.symm.toEmbedding = s.image (TriangulationB.prismProj 4) := by
    rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => prismProj_middleSwap v
  show s.map middleSwap.symm.toEmbedding ∈
    ((tetrahedralSurface h).reindex layerSwap).prismFaces ↔ _
  rw [e₁]
  refine and_congr ?_ Iff.rfl |>.trans and_assoc
  show ((s.image middleSwap).image (TriangulationB.prismProj 4)).map
    layerSwap.symm.toEmbedding ∈
      (AbstractSimplicialComplex.simplexBoundaryB 2).faces ↔ _
  rw [e₂, AbstractSimplicialComplex.mem_faces_simplexBoundary, Finset.nonempty_iff_ne_empty]

/-- A face of the sphere in the bottom layer is a face of the cylinder. -/
theorem isPrismFace_image_castAdd : ∀ s : Finset (Fin 4), s ≠ ∅ → s ≠ Finset.univ →
    IsPrismFace (s.image (Fin.castAdd 4)) := by
  decide +kernel

/-- A face of the sphere in the top layer is a face of the cylinder. -/
theorem isPrismFace_image_natAdd : ∀ s : Finset (Fin 4), s ≠ ∅ → s ≠ Finset.univ →
    IsPrismFace (s.image (Fin.natAdd 4)) := by
  decide +kernel

variable [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M]

/-- The cylinder is of class `C¹`. -/
theorem isOfClass_spherePrism (hC : (tetrahedralSurface h).IsOfClass (𝓡 2) 1) :
    (spherePrism h).IsOfClass (𝓡∂ 3) 1 :=
  (DefectTQFT.isOfClass_prismCylinder (hC.reindex layerSwap)).reindex middleSwap

omit [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] in
/-- The bottom is the sphere at height zero. -/
theorem spherePrism_apply_bottom (y : (tetrahedralSurface h).complex.stdRealization)
    (y' : (spherePrism h).complex.stdRealization)
    (hy : ∀ v : Fin 4, y'.1 (Fin.castAdd 4 v) = y.1 v) :
    (spherePrism h).toHomeomorph y' = DefectTQFT.toPrismSpace 2 M (⊥, (tetrahedralSurface
        h).toHomeomorph y) := by
  have hpos := ((spherePrism h).complex.realization_subset_stdSimplex y'.2).1
  have hy1 : ∑ v : Fin 4, y.1 v = 1 :=
    ((tetrahedralSurface h).complex.realization_subset_stdSimplex y.2).2
  have hs : (∑ v : Fin 4, y'.1 (Fin.castAdd 4 v)) + ∑ v : Fin 4, y'.1 (Fin.natAdd 4 v) = 1 :=
    (Fin.sum_univ_add (a := 4) (b := 4) y'.1).symm.trans
      ((spherePrism h).complex.realization_subset_stdSimplex y'.2).2
  rw [Finset.sum_congr rfl fun v _ => hy v, hy1] at hs
  have htop : ∀ v : Fin 4, y'.1 (Fin.natAdd 4 v) = 0 := fun v =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos _).1 (by linarith) v (Finset.mem_univ v)
  have hswap : ∀ v : Fin 4, middleSwap (Fin.castAdd 4 v) = Fin.castAdd 4 (layerSwap v) ∧
      middleSwap (Fin.natAdd 4 v) = Fin.natAdd 4 (layerSwap v) := by decide
  have hls : ∀ v, layerSwap (layerSwap v) = v := by decide
  refine congrArg (DefectTQFT.toPrismSpace 2 M) (Prod.ext (Subtype.ext ?_)
    (congrArg (tetrahedralSurface h).toHomeomorph (Subtype.ext (funext fun i => ?_))))
  · show ∑ v : Fin 4, y'.1 (middleSwap (Fin.natAdd 4 v)) = 0
    refine Finset.sum_eq_zero fun v _ => ?_
    exact (congrArg y'.1 (hswap v).2).trans (htop _)
  · show y'.1 (middleSwap (Fin.castAdd 4 (layerSwap i))) +
      y'.1 (middleSwap (Fin.natAdd 4 (layerSwap i))) = _
    exact (congrArg₂ (· + ·) ((congrArg y'.1 ((hswap _).1.trans
      (congrArg (Fin.castAdd 4) (hls i)))).trans (hy i))
      ((congrArg y'.1 (hswap _).2).trans (htop _))).trans (add_zero _)

omit [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] in
/-- The top is the sphere at height one. -/
theorem spherePrism_apply_top (y : (tetrahedralSurface h).complex.stdRealization)
    (y' : (spherePrism h).complex.stdRealization)
    (hy : ∀ v : Fin 4, y'.1 (Fin.natAdd 4 v) = y.1 v) :
    (spherePrism h).toHomeomorph y' = DefectTQFT.toPrismSpace 2 M (⊤, (tetrahedralSurface
        h).toHomeomorph y) := by
  have hpos := ((spherePrism h).complex.realization_subset_stdSimplex y'.2).1
  have hy1 : ∑ v : Fin 4, y.1 v = 1 :=
    ((tetrahedralSurface h).complex.realization_subset_stdSimplex y.2).2
  have hs : (∑ v : Fin 4, y'.1 (Fin.castAdd 4 v)) + ∑ v : Fin 4, y'.1 (Fin.natAdd 4 v) = 1 :=
    (Fin.sum_univ_add (a := 4) (b := 4) y'.1).symm.trans
      ((spherePrism h).complex.realization_subset_stdSimplex y'.2).2
  rw [Finset.sum_congr rfl fun v _ => hy v, hy1] at hs
  have hbot : ∀ v : Fin 4, y'.1 (Fin.castAdd 4 v) = 0 := fun v =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos _).1 (by linarith) v (Finset.mem_univ v)
  have hswap : ∀ v : Fin 4, middleSwap (Fin.castAdd 4 v) = Fin.castAdd 4 (layerSwap v) ∧
      middleSwap (Fin.natAdd 4 v) = Fin.natAdd 4 (layerSwap v) := by decide
  have hls : ∀ v, layerSwap (layerSwap v) = v := by decide
  refine congrArg (DefectTQFT.toPrismSpace 2 M) (Prod.ext (Subtype.ext ?_)
    (congrArg (tetrahedralSurface h).toHomeomorph (Subtype.ext (funext fun i => ?_))))
  · show ∑ v, y'.1 (middleSwap (Fin.natAdd 4 v)) = 1
    refine Eq.trans ?_ hy1
    rw [← Equiv.sum_comp layerSwap y.1]
    exact Finset.sum_congr rfl fun v _ => (congrArg y'.1 (hswap v).2).trans (hy _)
  · show y'.1 (middleSwap (Fin.castAdd 4 (layerSwap i))) +
      y'.1 (middleSwap (Fin.natAdd 4 (layerSwap i))) = _
    exact (congrArg₂ (· + ·) ((congrArg y'.1 (hswap _).1).trans (hbot _))
      ((congrArg y'.1 ((hswap _).2.trans
        (congrArg (Fin.natAdd 4) (hls i)))).trans (hy i))).trans (zero_add _)

/-! ## The filling -/

section Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {S : XManifold.{0} X x 2}
  (e : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ S.M)
  (hC : (tetrahedralSurface e).IsOfClass (𝓡 2) 1)
  (η : ∀ v, Path (S.charMap ((tetrahedralSurface e).vertex v)) x)

/-- The cylinder fills the cylinder between two copies of a mark on the tetrahedral sphere, with
any signs of a fundamental cycle and any paths extending those of the mark. -/
def prismFilling (ε : (spherePrism e).Simplex 3 → ℤˣ)
    (hε : Manifold.IsFundamentalCycle S.cylinderCobordism.orientation.toOrientation
      (TriangulationB.signedChain (X := S.cylinderCobordism.W) (spherePrism e) ε))
    (p : ∀ v, Path (S.cylinderCobordism.charMap
      (TriangulationB.vertex (X := S.cylinderCobordism.W) (spherePrism e) v)) x)
    (hp₀ : ∀ v, ∃ h : S.cylinderCobordism.xBase₀.charMap ((tetrahedralSurface e).vertex v) =
        S.cylinderCobordism.charMap (TriangulationB.vertex (X := S.cylinderCobordism.W)
          (spherePrism e) (Fin.castAdd 4 v)),
      ((p (Fin.castAdd 4 v)).cast h rfl).Homotopic (η v))
    (hp₁ : ∀ v, ∃ h : S.cylinderCobordism.xBase₁.charMap ((tetrahedralSurface e).vertex v) =
        S.cylinderCobordism.charMap (TriangulationB.vertex (X := S.cylinderCobordism.W)
          (spherePrism e) (Fin.natAdd 4 v)),
      ((p (Fin.natAdd 4 v)).cast h rfl).Homotopic (η v)) :
    Filling S.cylinderCobordism (⟨tetrahedralSurface e, hC, η⟩ : Mark x S)
      (⟨tetrahedralSurface e, hC, η⟩ : Mark x S) where
  T := spherePrism e
  isOfClass := isOfClass_spherePrism e hC
  sign := ε
  isFundamentalCycle := hε
  ι₀ := Fin.castAdd 4
  ι₁ := Fin.natAdd 4
  injective₀ := Fin.castAdd_injective _ _
  injective₁ := Fin.natAdd_injective _ _
  lt₀ _ _ h _ := Fin.strictMono_castAdd _ h
  lt₁ _ _ h _ := Fin.strictMono_natAdd _ h
  mem₀ s hs := (mem_spherePrism e).2 (isPrismFace_image_castAdd s
    (Finset.nonempty_iff_ne_empty.1 (AbstractSimplicialComplex.mem_faces_simplexBoundary.1 hs).1)
    (AbstractSimplicialComplex.mem_faces_simplexBoundary.1 hs).2)
  mem₁ s hs := (mem_spherePrism e).2 (isPrismFace_image_natAdd s
    (Finset.nonempty_iff_ne_empty.1 (AbstractSimplicialComplex.mem_faces_simplexBoundary.1 hs).1)
    (AbstractSimplicialComplex.mem_faces_simplexBoundary.1 hs).2)
  apply₀ y y' hy := spherePrism_apply_bottom e y y' hy
  apply₁ y y' hy := spherePrism_apply_top e y y' hy
  path := p
  path₀ := hp₀
  path₁ := hp₁

/-- The cylinder in twelve tetrahedra fills, with some signs and paths. -/
theorem exists_prismFilling [PathConnectedSpace X] :
    ∃ Z : Filling S.cylinderCobordism (⟨tetrahedralSurface e, hC, η⟩ : Mark x S)
        (⟨tetrahedralSurface e, hC, η⟩ : Mark x S),
      ∃ ε hε p hp₀ hp₁, Z = prismFilling e hC η ε hε p hp₀ hp₁ := by
  obtain ⟨ε, hε⟩ := (isOfClass_spherePrism e hC).exists_signedChain_isFundamentalCycle
    S.cylinderCobordism.orientation.toOrientation (d := 2) (by rw [finrank_euclideanSpace_fin])
  have hv₀ : ∀ v, S.cylinderCobordism.xBase₀.charMap ((tetrahedralSurface e).vertex v) =
      S.cylinderCobordism.charMap (TriangulationB.vertex (X := S.cylinderCobordism.W)
        (spherePrism e) (Fin.castAdd 4 v)) := fun v =>
    congrArg S.cylinderCobordism.charMap
      (vertex_eq_apply (T := tetrahedralSurface e) (T' := spherePrism e) (f :=
          ⟨S.cylinderCobordism.incl₀,
        S.cylinderCobordism.isClosedEmbedding₀.continuous⟩)
        (spherePrism_apply_bottom e) (Fin.castAdd_injective _ _) v).symm
  have hv₁ : ∀ v, S.cylinderCobordism.xBase₁.charMap ((tetrahedralSurface e).vertex v) =
      S.cylinderCobordism.charMap (TriangulationB.vertex (X := S.cylinderCobordism.W)
        (spherePrism e) (Fin.natAdd 4 v)) := fun v =>
    congrArg S.cylinderCobordism.charMap
      (vertex_eq_apply (T := tetrahedralSurface e) (T' := spherePrism e) (f :=
          ⟨S.cylinderCobordism.incl₁,
        S.cylinderCobordism.isClosedEmbedding₁.continuous⟩)
        (spherePrism_apply_top e) (Fin.natAdd_injective _ _) v).symm
  obtain ⟨p, hp₀, hp₁⟩ := exists_paths_extending (W := S.cylinderCobordism)
    (⟨tetrahedralSurface e, hC, η⟩ : Mark x S) (⟨tetrahedralSurface e, hC, η⟩ : Mark x S)
    (T := spherePrism e) (Fin.castAdd_injective _ _) (Fin.natAdd_injective _ _) hv₀ hv₁
    fun a b h => TriangulationB.castAdd_ne_natAdd a b h
  exact ⟨_, ε, hε, p, fun v => ⟨hv₀ v, hp₀ v⟩, fun v => ⟨hv₁ v, hp₁ v⟩, rfl⟩

end Filling

end FieldTheoryResults.SurgeryHQFT

end

/-
Tests for filled surfaces and filled cobordisms.
-/
import Canon.Lemmas.Checks.HigherBord.EveryBoundedManifold
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.FurtherNotions.FilledBordism.Boundary
import Canon.Lemmas.FurtherNotions.FilledBordism.Compact
import Canon.Lemmas.FurtherNotions.FilledBordism.Determined
import Canon.Lemmas.FurtherNotions.FilledBordism.DisjointUnion
import Canon.Lemmas.FurtherNotions.FilledBordism.FilledManifold
import Canon.Lemmas.FurtherNotions.FilledBordism.SameBounding
import Canon.Lemmas.FurtherNotions.FilledBordism.SameFilling
import Canon.Lemmas.FurtherNotions.FilledBordism.Union
import Canon.Lemmas.FurtherNotions.FilledBordism.Witnesses.EveryObject
import Canon.FurtherNotions.FilledBordism
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.Higher.ColouredBoundaryCell
import Canon.Lemmas.Bordism.SignatureQuadric
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellMonodromy
import Canon.Lemmas.FurtherTheory.SignatureCircle.ComponentwiseBounding
import Canon.Lemmas.FurtherTheory.SurfaceBounds
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.FurtherNotions.FilledBordism.FilledSurface
import Canon.Manifold.Models.FourBallBounding
import Canon.Bordism.Higher.ColouredPoint
import Canon.Lemmas.Manifold.SignatureDiffeomorph

/-!
# Tests for filled surfaces and filled cobordisms

## Objects and arrows

* The manifold of an object or an arrow is compact (`isCompact_image_positiveFrames`).
* The object that is a 3-manifold times an interval, cut in the middle as in the source, is a copy
  of the 3-manifold, oriented as an incoming face (`isFace_objectFrames`).
* The arrow that is a compact oriented 4-manifold `W`, cut at the heights of the source, consists of
  the points of `W` (`image_arrowFrames`), and its frames are positive bases
  (`isPositiveBasis_of_mem_arrowFrames`).
* The tensor product is the disjoint union (`positiveFrames_tensor`), and the manifold of the unit
  is empty (`positiveFrames_unit`).

## Filled surfaces and filled cobordisms

* Every filling of a closed surface is a filled surface (`exists_filledSurface_eq`), every object of
  `filledBord E` comes from a filled surface (`exists_cell_eq`), and the closed 3-morphism
  determines the filling (`exists_diffeomorph_filling`).  A basis of the filling is positive if it
  gives a positive frame after a vector that points to smaller heights (`orientation_filling_eq`).
* The place of a filling does not matter: filled surfaces with the same filling are isomorphic
  (`nonempty_iso_of_diffeomorph`).
* Every two fillings have a tensor product, which is their disjoint union
  (`exists_filledSurface_sum`).
* The arrow of a filled cobordism determines the morphism, the bordism, the bounding 4-manifold and
  its signature (`hom_eq`, `bordism_equiv`, `isBoundedBy_of_cell_eq`, `signature_eq`).
* The place of the bounding 4-manifold does not matter: between given filled surfaces this
  4-manifold determines the morphism (`hom_eq_of_diffeomorph`).
* The boundary of the bounding 4-manifold is `H₀ ∪ M ∪ −H₁` for the bordism `M` and the fillings
  `H₀` and `H₁` (`exists_boundary_eq`).
* A cylinder bounds a filling times an interval and has signature zero
  (`exists_filledCobordism_eq_cylinder`).
* Every compact oriented 4-manifold is a filled cobordism whose bordism is its boundary
  (`exists_filledCobordism`), so the complex projective plane gives the integer `1` to the empty
  bordism (`exists_filledCobordism_projectivePlane`).
-/

namespace FurtherNotions.FilledBordismSanity

open Bundle CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace BordismB Module Set
open Opposite Simplicial PrTensor.BrTensPresentation.IsScalarValue
open scoped Manifold ContDiff

noncomputable section

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

variable (E) in
/-- The 3-morphisms of the bordisms with coloured boundary. -/
abbrev ThreeMorphism : Type :=
  (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌

variable (E) in
/-- The 4-morphisms of the bordisms with coloured boundary. -/
abbrev FourMorphism : Type :=
  (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌

/-- The arrow of a compact oriented 4-manifold with its boundary coloured. -/
abbrev arrow {P W : Type} {φ : P → OrthonormalFrameB 4 E} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
    {j : W → (Fin r → ℝ) × (Fin 4 → ℝ)} {p : FourMorphism E}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) :
    (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌ :=
  ClosedCells.cell (isClosed_loopCell h)

/-- The bordism under the arrow of a 4-manifold. -/
theorem toCell_arrow {P W : Type} {φ : P → OrthonormalFrameB 4 E} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
    {j : W → (Fin r → ℝ) × (Fin 4 → ℝ)} {p : FourMorphism E}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) :
    (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) (arrow h) =
        loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)) p :=
  closedCells.toCell_ofCell 3 (n := 1) _ _ _ (isClosed_loopCell h)

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)

/-- The manifold of an object, cut in the middle of its interval. -/
abbrev objectFrames (c : ((filledBord E).obj (1 : ℕ)).Obj) : Set (Ambient × (Fin 4 → Ambient)) :=
  positiveFrames hφ c (1 / 2) (1 / 2)

/-- The manifold of an arrow, cut at the heights of the source. -/
abbrev arrowFrames (c : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌) :
    Set (Ambient × (Fin 4 → Ambient)) :=
  positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) c (1 / 3) (2 / 3)

/-- The manifold of an object that is a 3-manifold times the interval from `a` to `b` is a copy of
the 3-manifold at the height `(a + b) / 2`.  It is oriented as an incoming face: a vector that
points to smaller heights, followed by a positive basis of the 3-manifold, is positive. -/
theorem isFace_objectFrames {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W] {o : Manifold.Orientation (𝓡∂ 3) W} {r : ℕ} {u : W → Fin r → ℝ}
    {p : ThreeMorphism E} (hp : closedCells.HasUnitFaces 3 (n := 1)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 1) p) {a b : ℝ}
    (ha : (p.1.1 3).a 0 (ExtSimplex.vertex 0) = a) (hb : (p.1.1 3).b 0 (ExtSimplex.vertex 0) = b)
    (h : IsSlab (n := 3) φ (p.1.2 0) o u a b) :
    IsFace (objectFrames hφ (ClosedCells.obj hp)) univ (fun v => v.2 3) o
      fun x => (u x, Pi.single 3 ((a + b) / 2)) := by
  subst ha hb
  have hab := (p.1.1 3).lt 0 (ExtSimplex.vertex 0)
  exact h.isFace_slice (closedCells.toCell_ofCell 3 _ (zeroIndex 1) p hp) (height_half 0)
    (height_half 0) (left_lt_add_div_two.2 hab) (add_div_two_lt_right.2 hab)

/-- The manifold of an arrow that is a compact oriented 4-manifold `W` with its boundary coloured
consists of the points of `W`. -/
theorem image_arrowFrames {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
    {j : W → (Fin r → ℝ) × (Fin 4 → ℝ)} {p : FourMorphism E}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) :
    Prod.fst '' arrowFrames hφ (arrow h) = range fun x => extend (j x) :=
  fst_image_positiveFrames_of_isEmbedding h (toCell_arrow h) (by norm_num) (by norm_num)

/-- The manifold of a tensor product is the disjoint union of the manifolds of the two factors. -/
theorem positiveFrames_tensor {K : Fin 1 → SimplexCategory}
    (c : (((filledBord E).obj (2 : ℕ)).obj (op K)) _⦋0⦌) (s t : ℝ) :
    let image := fun f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) =>
      positiveFrames hφ ((((filledBord E).map f).app (op K)).app (op ⦋0⦌) c) s t
    image (SegalGamma.ofFun (m := 2) (m' := 1) ![1, 1]) =
        image (SegalGamma.segalMorphism 2 0) ∪ image (SegalGamma.segalMorphism 2 1) ∧
      Disjoint (Prod.fst '' image (SegalGamma.segalMorphism 2 0))
        (Prod.fst '' image (SegalGamma.segalMorphism 2 1)) := by
  intro image
  refine ⟨(positiveFrames_map hφ c _).trans (Set.ext fun w => Iff.trans ?_ (Fin.exists_fin_two
    (p := fun i => w ∈ image (SegalGamma.segalMorphism 2 i)))),
      disjoint_positiveFrames hφ c Fin.zero_ne_one⟩
  have h : ∀ i : Fin 2, (SegalGamma.ofFun (m := 2) (m' := 1) ![1, 1]).hom.toFun i.succ =
      (1 : Fin 2) := by decide
  exact Set.mem_iUnion₂.trans (exists_congr fun i => exists_prop_of_true (h i))

/-- The manifold of the unit is empty. -/
theorem positiveFrames_unit {K : Fin 1 → SimplexCategory}
    (c : (((filledBord E).obj (0 : ℕ)).obj (op K)) _⦋0⦌) (s t : ℝ) :
    positiveFrames hφ ((((filledBord E).map (SegalGamma.unitHom (1 : ℕ))).app (op K)).app
      (op ⦋0⦌) c) s t = ∅ :=
  (positiveFrames_map hφ c _).trans (Set.iUnion_of_empty _)

/-- The manifold of an object or an arrow is compact: nothing leaves the box in the first three
directions, although the box is open. -/
theorem isCompact_image_positiveFrames {K : Fin 1 → SimplexCategory}
    (c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌) {s t : ℝ} (hs : 0 < s) (ht : t < 1) :
    IsCompact (Prod.fst '' positiveFrames hφ c s t) :=
  FurtherNotions.isCompact_image_positiveFrames hφ c hs ht

section Whole

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
  {j : W → (Fin r → ℝ) × (Fin 4 → ℝ)}
  {p : FourMorphism E}

/-- The frame `w` is the image of a positive basis of the oriented 4-manifold `W` under `j`. -/
def IsPositiveBasis (o : Manifold.Orientation (𝓡∂ 4) W) (j : W → (Fin r → ℝ) × (Fin 4 → ℝ))
    (w : Ambient × (Fin 4 → Ambient)) : Prop :=
  ∃ (x : W) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) x)),
    b.orientation = o.toFun x ∧ w = (extend (j x), fun i => extend
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i))))

/-- The frames of an arrow that is a compact oriented 4-manifold `W` with its boundary coloured are
positive bases of `W`. -/
theorem isPositiveBasis_of_mem_arrowFrames
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j)
    {w : Ambient × (Fin 4 → Ambient)} (hw : w ∈ arrowFrames hφ (arrow h)) :
    IsPositiveBasis o j w := by
  obtain ⟨x, hx⟩ := (image_arrowFrames hφ h).subset ⟨w, hw, rfl⟩
  obtain ⟨b, q, hb, hq⟩ := h.2.2.2.2.2.2 x
  have hb' : (extend (j x), fun i => extend (mfderiv (𝓡∂ 4) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x
      (b (Fin.cast finrank_euclideanSpace_fin.symm i)))) ∈ arrowFrames hφ (arrow h) :=
    (mem_positiveFrames_iff_of_isEmbedding h (toCell_arrow h) (by norm_num) (by norm_num)).2
      ⟨q, fun i => hq (Fin.cast finrank_euclideanSpace_fin.symm i)⟩
  obtain ⟨y, v⟩ := w
  obtain rfl : extend (j x) = y := hx
  obtain ⟨-, g, hg, hgv⟩ := exists_rotation_of_mem_positiveFrames hb' hw
  obtain ⟨b', hb'o, hb'g⟩ := exists_basis_sum_smul
    (b.reindex (finCongr finrank_euclideanSpace_fin)) (hg ▸ one_pos)
  refine ⟨x, b'.reindex (finCongr finrank_euclideanSpace_fin.symm), ?_, Prod.ext rfl
    (funext fun i => (hgv i).trans ?_)⟩
  · rw [Basis.orientation_reindex, hb'o, ← Basis.orientation_reindex, ← hb]
    exact congrArg Basis.orientation (DFunLike.ext _ _ fun i => by simp)
  · let Λ := (extendZeroProd r 4).comp
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x).toLinearMap
    refine Eq.trans ?_ (congrArg Λ ((Basis.reindex_apply b' _ _).trans (hb'g i))).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Basis.reindex_apply]
    rfl

end Whole

/-- Every filling of a closed surface is a filled surface. -/
theorem exists_filledSurface_eq {S : BordismB.ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) S) :
    ∃ N : FilledSurface hφ, (⟨N.surface, N.filling⟩ :
      Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ :=
  exists_filledSurface hφ H

/-- Every object of the category of filled cobordisms is the filling of a closed surface, its slice
in the middle of its interval. -/
theorem exists_cell_eq (c : ((filledBord E).obj (1 : ℕ)).Obj) :
    ∃ N : FilledSurface hφ, N.cell = c :=
  exists_filledSurface_cell_eq hφ c

/-- Every two fillings have places side by side, and the tensor product of these is the disjoint
union of the two fillings. -/
theorem exists_filledSurface_sum {S S' : BordismB.ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) S)
    (H' : BordismB (ClosedOrientedManifold.empty 2) S') :
    ∃ (N N' U : FilledSurface hφ) (T : ((filledBord E).obj (2 : ℕ)).Obj),
      (⟨N.surface, N.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ ∧
      (⟨N'.surface, N'.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S', H'⟩ ∧
      (⟨U.surface, U.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) =
        ⟨S.sum S', Published3.nullBordismSum H H'⟩ ∧
      objMap ((filledBord E).map (SegalGamma.segalMorphism 2 0)) T = N.cell ∧
      objMap ((filledBord E).map (SegalGamma.segalMorphism 2 1)) T = N'.cell ∧
      objMap ((filledBord E).map (SegalGamma.ofFun ![1, 1])) T = U.cell := by
  obtain ⟨N, N', T, hN, hN', h, h'⟩ := exists_filledSurface_pair hφ H H'
  obtain ⟨U, hU, hsum⟩ := exists_filledSurface_fold h h'
  exact ⟨N, N', U, T, hN, hN', hsum.trans (congrArg₂
    (fun x y : Σ S, BordismB (ClosedOrientedManifold.empty 2) S =>
      (⟨x.1.sum y.1, Published3.nullBordismSum x.2 y.2⟩ :
        Σ S, BordismB (ClosedOrientedManifold.empty 2) S)) hN hN'), h, h', hU⟩

variable {hφ}

/-- The closed 3-morphism of a filled surface determines the filling, with its orientation. -/
theorem exists_diffeomorph_filling (N N' : FilledSurface hφ) (h : N.cell = N'.cell) :
    ∃ e : N.filling.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N'.filling.carrier,
      N.filling.orientation.Preserves N'.filling.orientation e := by
  obtain ⟨a, ha⟩ := exists_coord_eq hφ N.cell (1 / 2)
  obtain ⟨e, he, -⟩ := IsFace.exists_diffeomorph
    (f := (LinearMap.proj 3).comp (LinearMap.snd ℝ _ _)) N.isFace (h ▸ N'.isFace) (a := a) (by
      rintro _ ⟨-, w, hw, rfl⟩
      exact ha w hw)
  exact ⟨e, he⟩

/-- The place of a filling does not matter: two filled surfaces with the same filling, up to a
diffeomorphism that keeps the orientation, are isomorphic. -/
theorem nonempty_iso_of_diffeomorph (N N' : FilledSurface hφ)
    (e : N.filling.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N'.filling.carrier)
    (he : N.filling.orientation.Preserves N'.filling.orientation e) : Nonempty (N ≅ N') :=
  N.nonempty_iso_of_preserves N' e he

/-- The positive frames determine the orientation of the filling: a basis of a tangent space is
positive if it is a positive frame after a vector that points to smaller heights. -/
theorem orientation_filling_eq (N : FilledSurface hφ) {x : N.filling.carrier}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x)}
    {ν : Ambient} (hν : ν.2 3 < 0)
    (h : (extend (N.embedding x), Fin.cons ν fun i => extend
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N.dim → ℝ) × (Fin 4 → ℝ)) N.embedding x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))) ∈ objectFrames hφ N.cell) :
    b.orientation = N.filling.orientation.toFun x := by
  obtain ⟨b', ν', hb', hν', h'⟩ := N.isFace.2.2.2 x
  obtain ⟨hli, g, hg, hgv⟩ := exists_rotation_of_mem_positiveFrames h h'
  obtain ⟨a, ha⟩ := exists_coord_eq hφ N.cell (1 / 2)
  let f : Ambient →ₗ[ℝ] ℝ := (LinearMap.proj 3).comp (LinearMap.snd ℝ _ _)
  have hf := N.isFace.apply_mfderiv_eq_zero (f := f) (a := a) (by
    rintro _ ⟨-, w, hw, rfl⟩
    exact ha w hw) x
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3 := finCongr finrank_euclideanSpace_fin
  let Λ := (extendZeroProd N.dim 4).comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N.dim → ℝ) × (Fin 4 → ℝ)) N.embedding x).toLinearMap
  have hΛ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x)) :
      (fun i => Λ (b.reindex e i)) = fun i => extend
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N.dim → ℝ) × (Fin 4 → ℝ)) N.embedding x
          (b (Fin.cast finrank_euclideanSpace_fin.symm i))) :=
    funext fun i => congrArg Λ (b.reindex_apply e i)
  have key := orientation_eq_of_cons (b := b.reindex e) (b' := b'.reindex e) (Λ := Λ) hf hν hν'
    (by rwa [hΛ]) (hg ▸ one_pos) (by rwa [hΛ, hΛ])
  rw [Basis.orientation_reindex, Basis.orientation_reindex] at key
  exact ((Orientation.reindex ℝ (TangentSpace (𝓡∂ 3) x) e).injective key).trans hb'

variable {N₀ N₁ : FilledSurface hφ} {f : N₀ ⟶ N₁}

/-- The arrow under a filled cobordism determines the morphism. -/
theorem hom_eq {f' : N₀ ⟶ N₁} (W : FilledCobordism f) (W' : FilledCobordism f')
    (h : W.cell = W'.cell) : f = f' := by
  obtain ⟨_, _, _, _, c, _, _, rfl⟩ := W
  obtain ⟨_, _, _, _, c', _, _, rfl⟩ := W'
  obtain rfl : c = c' := h
  rfl

/-- The place of the bounding 4-manifold does not matter: two filled cobordisms with the same
4-manifold, up to a diffeomorphism that keeps the orientation and fixes the points of the two
fillings, have the same morphism. -/
theorem hom_eq_of_diffeomorph {f' : N₀ ⟶ N₁} (W : FilledCobordism f) (W' : FilledCobordism f')
    (e : W.bounding.carrier ≃ₘ^∞⟮W.bounding.modelWithCorners, W'.bounding.modelWithCorners⟯
      W'.bounding.carrier)
    (he : W.bounding.orientation.Preserves W'.bounding.orientation e)
    (h₀ : ∀ x y, extend (W.boundingEmbedding x) = extend (N₀.embedding y) →
      extend (W'.boundingEmbedding (e x)) = extend (N₀.embedding y))
    (h₁ : ∀ x y, extend (W.boundingEmbedding x) = extend (N₁.embedding y) →
      extend (W'.boundingEmbedding (e x)) = extend (N₁.embedding y)) : f = f' :=
  W.eq_of_diffeomorph W' e he h₀ h₁

/-- The map `i` embeds the 3-manifold `N` in the boundary of the 4-manifold `W` with corners, and `N`
has the boundary orientation, outward normal first. -/
def IsBoundaryPart {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] (o : Manifold.Orientation (𝓡∂ 3) N) (W : Bordism.CornerPiece)
    (i : N → W.carrier) : Prop :=
  ContMDiff (𝓡∂ 3) W.modelWithCorners ∞ i ∧ Function.Injective i ∧
    ∀ x, Bordism.InducesAt o i W.orientation x

/-- The boundary of the bounding 4-manifold of a filled cobordism `M` is `H₀ ∪ M ∪ −H₁` for the
fillings `H₀` and `H₁`.  The ends of `M` are the boundaries of `H₀` and `H₁`. -/
theorem exists_boundary_eq (F : FilledCobordism f) :
    ∃ (i₀ : N₀.filling.carrier → F.bounding.carrier) (i : F.bordism.carrier → F.bounding.carrier)
      (i₁ : N₁.filling.carrier → F.bounding.carrier),
      IsBoundaryPart N₀.filling.orientation F.bounding i₀ ∧
      IsBoundaryPart F.bordism.orientation F.bounding i ∧
      IsBoundaryPart (-N₁.filling.orientation) F.bounding i₁ ∧
      F.bounding.modelWithCorners.boundary F.bounding.carrier = range i₀ ∪ range i ∪ range i₁ ∧
      (∀ x, i (F.bordism.inEnd x) = i₀ (N₀.filling.outEnd x)) ∧
      ∀ x, i (F.bordism.outEnd x) = i₁ (N₁.filling.outEnd x) :=
  F.exists_boundary_eq

/-- The arrow under a filled cobordism determines the 3-dimensional bordism. -/
theorem bordism_equiv (W W' : FilledCobordism f) (h : W.cell = W'.cell) :
    W.bordism.Equiv W'.bordism :=
  W.bordism_equiv W' h

/-- The arrow under a filled cobordism determines the signature. -/
theorem signature_eq (W W' : FilledCobordism f) (h : W.cell = W'.cell) :
    W.signature = W'.signature :=
  W.signature_eq W' h

/-- The filled cobordism `F` is bounded by the oriented 4-manifold `W`. -/
def IsBoundedBy (F : FilledCobordism f) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 4) W) : Prop :=
  ∃ e : F.bounding.carrier ≃ₘ^∞⟮F.bounding.modelWithCorners, 𝓡∂ 4⟯ W,
    F.bounding.orientation.Preserves o e

/-- The arrow under a filled cobordism determines the bounding 4-manifold, with its orientation. -/
theorem isBoundedBy_of_cell_eq {W : Type} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    [CompactSpace W] {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {j : W → (Fin r → ℝ) × (Fin 4 → ℝ)}
    {p : FourMorphism E}
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o j) (F : FilledCobordism f)
    (hF : F.cell = arrow h) : IsBoundedBy F o := by
  have key : IsWhole (positiveFrames hφ (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (arrow h)
      (1 / 2) (1 / 2)) (boundedPiece o) j :=
    isWhole_of_isEmbedding h (toCell_arrow h) (by norm_num) (by norm_num)
  obtain ⟨e, he, -⟩ := F.isWhole.exists_diffeomorph (hF ▸ key)
  exact ⟨e, he⟩

variable (hφ)

/-- The cylinder over a closed surface, bounded by the product of a filling with an interval, is a
filled cobordism with signature zero between two places of the filling. -/
theorem exists_filledCobordism_eq_cylinder {S : BordismB.ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) S) :
    ∃ N₀ N₁ : FilledSurface hφ,
      (⟨N₀.surface, N₀.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ ∧
      (⟨N₁.surface, N₁.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ ∧
      ∃ (f : N₀ ⟶ N₁) (F : FilledCobordism f), IsIso f ∧ F.signature = 0 ∧
        (⟨N₀.surface, N₁.surface, F.bordism⟩ : Σ S S', BordismB S S') = ⟨S, S, cylinder S⟩ :=
  exists_filledCobordism_cylinder hφ H

/-- The closed 3-manifold `M` is the oriented boundary of `W`. -/
def IsBoundaryOf (M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 4) W) : Prop :=
  ∃ i : M.carrier → W, ContMDiff (𝓡∂ 3) (𝓡∂ 4) ∞ i ∧ M.orientation.IsBoundary i o

/-- Every compact oriented 4-manifold `W` with boundary `M` gives a filled cobordism: the bordism is
`M`, between two empty surfaces, the bounding 4-manifold is `W`, and the integer is its
signature. -/
theorem exists_filledCobordism {W : Type} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    [CompactSpace W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (hM : IsBoundaryOf M o) {s : ℤ} (hs : Manifold.IsSignature 1 o s) :
    ∃ (N₀ N₁ : FilledSurface hφ) (f : N₀ ⟶ N₁) (F : FilledCobordism f),
      IsBoundedBy F o ∧ F.signature = s ∧
        (⟨N₀.surface, N₁.surface, F.bordism⟩ : Σ S S', BordismB S S') = ⟨_, _, M⟩ := by
  obtain ⟨i, hi, hM⟩ := hM
  obtain ⟨p, -, r, j, h⟩ := Checks.BoundedManifold.exists_isOrientedManifold hφ o
  obtain ⟨F, hF, rfl, -, rfl⟩ := exists_filledCobordism_of_isBoundary hφ h hi hM hs
  exact ⟨_, _, _, F, isBoundedBy_of_cell_eq h F hF, rfl, rfl⟩

/-- The complex projective plane bounds the empty bordism, and gives it the integer `1`.  So the
integer is not determined by the bordism: the empty 4-manifold gives `0`. -/
theorem exists_filledCobordism_projectivePlane : ∃ (N₀ N₁ : FilledSurface hφ) (f : N₀ ⟶ N₁)
    (F : FilledCobordism f), F.signature = 1 ∧
      (⟨N₀.surface, N₁.surface, F.bordism⟩ : Σ S S', BordismB S S') =
        ⟨ClosedOrientedManifold.empty 2, ClosedOrientedManifold.empty 2, emptyBordism _ _⟩ := by
  let W := Manifold.OverHalfSpace 4 Kirby.ProjectivePlane
  let o : Manifold.Orientation (𝓡∂ 4) W :=
    Manifold.OverHalfSpace.orientation 4 Kirby.ProjectivePlane.orientation
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) Kirby.ProjectivePlane
  have hs : Manifold.IsSignature 1 o 1 :=
    Kirby.ProjectivePlane.isSignature_orientation.map_diffeomorph
      (Manifold.OverHalfSpace.diffeomorph 4 _ ∞) (Manifold.ModelChange.preserves_equiv _ _ _) rfl
  let M := emptyBordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)
  have hM : IsBoundaryOf M o := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, .of_subsingleton _, by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, range_eq_empty], fun x => isEmptyElim x,
    by simp, fun x => isEmptyElim x⟩
  obtain ⟨N₀, N₁, f, F, -, hF, h⟩ := exists_filledCobordism hφ hM hs
  exact ⟨N₀, N₁, f, F, hF, h⟩

end

end FurtherNotions.FilledBordismSanity

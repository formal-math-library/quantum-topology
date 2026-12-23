import Canon.CobordismSingularities.Structured.Proofs.Collar.PointEquivariance
import Canon.CobordismSingularities.Proofs.Looping.Geometry.BoundaryThickening
import Canon.CobordismSingularities.Proofs.Looping.SuspensionAction

/-!
# The orthogonal group acting on the source of the collar square

A matrix `g` of size `n` changes the frames of a bordism of dimension `n + 1` with free boundary
by `diag(g, 1)`.  This moves neither points nor vectors and keeps the inward coordinate, so it
keeps exact collars and supported boundaries: the bordisms with both carry an action of `O(n)` in
every number of directions, and the suspension to one more direction commutes with it.

## Main definitions

* `CobordismSingularities.Looping.rotateBdry γ p`: a tuple with free boundary, rotated.
* `CobordismSingularities.Looping.sourceMod n d`: the bordisms with exact collar and supported
  boundary with the action of `O(n)`.

## Main results

* `CobordismSingularities.Looping.isModHom_suspSource`: the suspension is equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Fold (FrGraph frameCoord)
open CobordismSingularities.Collar (sourceSub rotateFrGraph)
open CobordismSingularities.Test (bdryDiagram IsCollared IsWallSupported wallTriple)

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

/-! ### Rotating graphs -/

/-- The value of a rotated triple. -/
theorem frameCoord_rotateFrGraph (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    (z : FrGraph n d l) :
    frameCoord (rotateFrGraph γ z) =
      orthogonalLinearEquiv (blockInclusion n (γ z.1.1.2.2)) (frameCoord z) :=
  rfl

/-- Rotating keeps the inward coordinate. -/
theorem frameCoord_rotateFrGraph_last (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    (z : FrGraph n d l) :
    frameCoord (rotateFrGraph γ z) (Fin.last n) = frameCoord z (Fin.last n) :=
  (orthogonalLinearEquiv_blockInclusion (γ z.1.1.2.2) (frameCoord z)).2

/-- `diag(g, 1)` fixes the last basis vector. -/
theorem orthogonalLinearEquiv_blockInclusion_single (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (a : ℝ) :
    orthogonalLinearEquiv (blockInclusion n g) (EuclideanSpace.single (Fin.last n) a) =
      EuclideanSpace.single (Fin.last n) a := by
  obtain ⟨hc, hl⟩ := orthogonalLinearEquiv_blockInclusion g (EuclideanSpace.single (Fin.last n) a)
  ext q
  induction q using Fin.lastCases with
  | last => exact hl
  | cast q =>
    rw [hc, show (WithLp.toLp 2 fun p : Fin n ↦
      EuclideanSpace.single (Fin.last n) a p.castSucc) = 0 from ?_, map_zero]
    · simp [Fin.castSucc_ne_last]
    · ext p
      simp [Fin.castSucc_ne_last]

/-- The triple of the boundary under a rotated triple is the rotated one. -/
theorem wallTriple_rotateFrGraph (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    (z : FrGraph n d l) :
    wallTriple (rotateFrGraph γ z) = rotateFrGraph γ (wallTriple z) := by
  refine Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))
  show frameCoord (rotateFrGraph γ z) - EuclideanSpace.single (Fin.last n)
      (frameCoord (rotateFrGraph γ z) (Fin.last n)) =
    orthogonalLinearEquiv (blockInclusion n (γ z.1.1.2.2))
      (frameCoord z - EuclideanSpace.single (Fin.last n) (frameCoord z (Fin.last n)))
  rw [frameCoord_rotateFrGraph_last, frameCoord_rotateFrGraph, map_sub,
    orthogonalLinearEquiv_blockInclusion_single]

/-- Rotating by a pointwise product rotates twice. -/
theorem rotateFrGraph_mul (γ γ' : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    (z : FrGraph n d l) :
    rotateFrGraph (fun s ↦ γ s * γ' s) z = rotateFrGraph γ (rotateFrGraph γ' z) := by
  refine Prod.ext rfl ?_
  show rotateTotal (fun s ↦ blockInclusion n (γ s * γ' s)) _ = _
  simp only [map_mul, rotateTotal_mul]
  rfl

/-- The unit matrix changes no triple. -/
theorem rotateFrGraph_one (z : FrGraph n d l) :
    rotateFrGraph (fun _ ↦ (1 : Matrix.orthogonalGroup (Fin n) ℝ)) z = z := by
  refine Prod.ext rfl ?_
  show rotateTotal (fun _ ↦ blockInclusion n 1) _ = _
  simp only [map_one, rotateTotal_one]

/-- A triple lies in the rotated set when rotating it back gives one of the set. -/
theorem mem_image_rotateFrGraph {γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ}
    {G : Set (FrGraph n d l)} {z : FrGraph n d l} :
    z ∈ rotateFrGraph γ '' G ↔ rotateFrGraph (fun s ↦ (γ s)⁻¹) z ∈ G := by
  refine ⟨?_, fun h ↦ ⟨_, h, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← rotateFrGraph_mul]
    simpa only [inv_mul_cancel, rotateFrGraph_one] using hw
  · rw [← rotateFrGraph_mul]
    simp only [mul_inv_cancel, rotateFrGraph_one]

/-- Rotating keeps exact collars. -/
theorem isCollared_image_rotateFrGraph (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ)
    {I : ∀ i : Fin d, IntSimplex (k i) l} {G : Set (FrGraph n d l)} (h : IsCollared I G) :
    IsCollared I (rotateFrGraph γ '' G) := by
  obtain ⟨ε, hc, hpos, hε⟩ := h
  refine ⟨ε, hc, hpos, fun z hz hlt ↦ ?_⟩
  rw [mem_image_rotateFrGraph, mem_image_rotateFrGraph, hε (rotateFrGraph _ z) hz hlt,
    frameCoord_rotateFrGraph_last, wallTriple_rotateFrGraph]
  exact Iff.rfl

/-- Rotating keeps supported boundaries. -/
theorem isWallSupported_image_rotateFrGraph
    (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin n) ℝ) {G : Set (FrGraph n d l)}
    (h : IsWallSupported G) : IsWallSupported (rotateFrGraph γ '' G) := by
  rintro _ ⟨w, hw, rfl⟩ h0 i hi
  exact h w hw h0 i hi

/-! ### Rotating tuples -/

/-- The rotated graphs of a tuple with free boundary form one. -/
theorem exists_rotateBdry (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableFrBdryTuple n d m k l) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l,
      q.1.1 = p.1.1.1 ∧ (∀ β, GraphInf.IsTransverse p.1.1.1 (q.1.2 β)) ∧
        ∀ β, rotateFrGraph γ '' p.1.1.2 β = q.1.2 β ∩ GraphInf.halfSpace _ _ d l := by
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  refine ⟨q.rotate ((blockInclusion n).toContinuousMap.comp γ), hI, fun β ↦ ⟨?_, ?_⟩, fun β ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ h0
    obtain ⟨w', hw', hpt, hne⟩ := (htr β).1 w hw h0
    exact ⟨_, ⟨w', hw', rfl⟩, hpt, hne⟩
  · rintro i j _ ⟨w, hw, rfl⟩ h0 h1 h2
    obtain ⟨w', hw', hpt, hne, hbox⟩ := (htr β).2 i j w hw h0 h1 h2
    exact ⟨_, ⟨w', hw', rfl⟩, hpt, hne, hbox⟩
  · rw [hG β]
    exact Set.image_inter_preimage (rotateFrGraph γ) (q.1.2 β) (GraphInf.halfSpace _ _ d l)

/-- A tuple with free boundary with its frames rotated by `diag(γ, 1)`. -/
def rotateBdry (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableFrBdryTuple n d m k l) : StableFrBdryTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β ↦ rotateFrGraph γ '' p.1.1.2 β), exists_rotateBdry γ p⟩, fun β ↦ by
    rintro _ ⟨w, hw, rfl⟩ h0
    refine (congrArg SignType.sign ?_).trans (p.2 β w hw h0)
    exact frameCoord_rotateFrGraph_last (⇑γ) w⟩

/-- The constant simplex at the unit matrix changes nothing. -/
theorem rotateBdry_one (p : StableFrBdryTuple n d m k l) :
    rotateBdry (ContinuousMap.const (ExtSimplex l) 1) p = p :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ ↦
    (Set.image_congr fun z _ ↦ rotateFrGraph_one z).trans (Set.image_id' _))))

/-- A pointwise product rotates twice. -/
theorem rotateBdry_mul (γ γ' : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : StableFrBdryTuple n d m k l) :
    rotateBdry (extSing.mulSimplex (n := op (SimplexCategory.mk l)) _ γ γ') p =
      rotateBdry γ (rotateBdry γ' p) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ ↦
    (Set.image_congr fun z _ ↦ rotateFrGraph_mul γ γ' z).trans (Set.image_image _ _ _).symm)))

/-- Rotating follows changes of the parameter. -/
theorem rotateBdry_spatial (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (f : Fin (l' + 1) →o Fin (l + 1)) (p : StableFrBdryTuple n d m k l) :
    rotateBdry (γ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) (p.spatial f) =
      (rotateBdry γ p).spatial f := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β ↦ ?_)))
  ext z
  exact mem_image_rotateFrGraph.trans (mem_image_rotateFrGraph (z := GraphInf.map f z)).symm

/-- Rotating commutes with reindexing. -/
theorem rotateBdry_reindex (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableFrBdryTuple n d m k l) :
    (rotateBdry γ p).reindex g = rotateBdry γ (p.reindex g) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β ↦
    (Set.image_inter_preimage (rotateFrGraph γ) (p.1.1.2 β)
      {z | z.1.1.2 ∈ boxFamily fun i ↦ (p.1.1.1 i).reindex (g i)}).symm)))

/-- Rotating commutes with pointed maps. -/
theorem rotateBdry_gamma (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (f : Fin (m + 1) → Fin (m' + 1)) (p : StableFrBdryTuple n d m k l) :
    (rotateBdry γ p).gamma f = rotateBdry γ (p.gamma f) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ ↦ (Set.image_iUnion₂ _ _).symm)))

/-- Rotated tuples of the source lie in the source. -/
theorem mem_sourceSub_rotateBdry {Y : Index d} {L : SimplexCategoryᵒᵖ}
    (γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ))
    {p : ((bdryDiagram n d).obj Y).obj L} (h : (sourceSub n d).Mem p) :
    (sourceSub n d).Mem (d := Y) (l := L) (rotateBdry γ p) :=
  ⟨fun β ↦ isCollared_image_rotateFrGraph γ (h.1 β),
    fun β ↦ isWallSupported_image_rotateFrGraph γ (h.2 β)⟩

/-! ### The action -/

variable (n d)

/-- The bordisms with exact collar and supported boundary with the action of `O(n)`. -/
def sourceMod : Index d ⥤ Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.orthogonalGroup (Fin n) ℝ)) where
  obj Y :=
    { X := (sourceSub n d).toDiagram.obj Y
      mod :=
        { smul :=
            { app := fun L ↦ ↾fun p ↦ ⟨rotateBdry p.1 p.2.1, mem_sourceSub_rotateBdry p.1 p.2.2⟩
              naturality := fun L L' θ ↦ by
                ext p
                exact Subtype.ext (rotateBdry_spatial p.1 θ.unop.toOrderHom p.2.1) }
          one_smul := by
            ext L p
            exact Subtype.ext (rotateBdry_one p.2.1)
          mul_smul := by
            ext L p
            exact Subtype.ext (rotateBdry_mul p.1.1 p.1.2 p.2.1) } }
  map f := Mod.Hom.mk' ((sourceSub n d).toDiagram.map f) (by
    ext L p
    refine Subtype.ext ?_
    exact (congrArg (StableFrBdryTuple.reindex _) (rotateBdry_gamma p.1 f.1.hom.toFun p.2.1)).trans
      (rotateBdry_reindex p.1 _ _))
  map_id Y := Mod.hom_ext _ _ ((sourceSub n d).toDiagram.map_id Y)
  map_comp f g := Mod.hom_ext _ _ ((sourceSub n d).toDiagram.map_comp f g)

/-- The action on a value of the source. -/
instance sourceModObj (Y : Index d) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((sourceSub n d).toDiagram.obj Y) :=
  ((sourceMod n d).obj Y).mod

/-- The structure maps of the source are equivariant. -/
instance isModHom_sourceSub_map (Y Y' : Index d) (f : Y ⟶ Y') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((sourceSub n d).toDiagram.map f) :=
  ((sourceMod n d).map f).isModHom

variable {n d}

/-- Rotating commutes with putting a tuple over a head. -/
theorem headTuple_rotateBdry {q : ℕ} {k : Fin (d + 1) → ℕ}
    (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ)) (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableFrBdryTuple n d q (fun i ↦ k i.succ) l) :
    headTuple φ (rotateBdry γ p) = rotateBdry γ (headTuple φ p) := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β ↦ ?_)))
  show headGraph φ p.1.1.1 (rotateFrGraph γ '' p.1.1.2 β) =
    rotateFrGraph γ '' headGraph φ p.1.1.1 (p.1.1.2 β)
  have e : Collar.thickenGraph '' (rotateFrGraph γ '' p.1.1.2 β) =
      rotateFrGraph γ '' (Collar.thickenGraph '' p.1.1.2 β) := by
    rw [Set.image_image, Set.image_image]
    rfl
  unfold headGraph
  rw [e]
  exact (Set.image_inter_preimage (rotateFrGraph γ) _
    {z | z.1.1.2 ∈ boxFamily (headIntervals φ p.1.1.1)}).symm

variable (n d)

/-- **The suspension of the source is equivariant.** -/
theorem isModHom_suspSource (X : Index (d + 1)) :
    letI := suspModObj (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)) (sourceSub n d).toDiagram X
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((suspSource n d).app X) := by
  let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)
  let _ := suspModObj G (sourceSub n d).toDiagram X
  refine (isModHom_iff_smulApp G _ _ _).2 fun L g p ↦ ?_
  exact Subtype.ext (headTuple_rotateBdry (k := fun i ↦ (X.2.unop i).len) g
    p.1.1.toOrderHom _)

end CobordismSingularities.Looping

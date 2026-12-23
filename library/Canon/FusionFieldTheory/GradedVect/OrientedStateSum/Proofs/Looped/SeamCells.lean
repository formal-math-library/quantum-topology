/-
The cells of closed manifolds cut around a seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamIntervals
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Surfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.UnitEnds

/-!
# Cells of a seam

Let a structured bordism be cut by the fixed intervals of a seam, with the coordinates zero in the
first two directions and a height of absolute value less than four in the last. It is a cell with
unit faces of multi-index `(1, 1, [2])` whose ends are units and whose middle vertex is the part
around the seam; its short edges depend only on the parts below and above the seam, and its long
edge is the whole manifold.

## Main results

* `FusionFieldTheory.exists_seamVertex`: the cell, its ends and its middle vertex.
* `FusionFieldTheory.seamFace_two_eq`, `FusionFieldTheory.seamFace_zero_eq`: the short edges.
* `FusionFieldTheory.exists_seamLongEdge`: the long edge.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherCat.NoAdjointGenerator
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The levels `(1, 1, K)`. -/
abbrev seamLevel (K : SimplexCategory) : Fin 3 → SimplexCategory :=
  loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0))

/-- The selected intervals of a seam contain a point with coordinates zero in the first two
directions when its height is between their ends. -/
theorem mem_seamBox_iff {K : SimplexCategory} (g : K ⟶ ⦋2⦌) (w : (Fin 3 → ℝ) × ExtSimplex 0)
    (h₀ : w.1 0 = 0) (h₁ : w.1 1 = 0) :
    w ∈ boxFamily (fun i => (seamIntervals i).reindex (loopedMap g i).toOrderHom) ↔
      ![-4 - 1, -(1 / 2), 4] (g.toOrderHom 0) < w.1 2 ∧
        w.1 2 < ![-4, 1 / 2, 4 + 1] (g.toOrderHom (Fin.last _)) := by
  constructor
  · exact fun h => h 2
  · intro h i
    fin_cases i
    · exact ⟨h₀ ▸ (by norm_num : (-2 : ℝ) < 0), h₀ ▸ (by norm_num : (0 : ℝ) < 2)⟩
    · exact ⟨h₁ ▸ (by norm_num : (-2 : ℝ) < 0), h₁ ▸ (by norm_num : (0 : ℝ) < 2)⟩
    · exact h

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- The part of a vertex over the intervals that a map selects in the last direction. -/
abbrev seamFace {K : SimplexCategory} (g : K ⟶ ⦋2⦌)
    (t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌) :
    (((oriented E).obj (1 : ℕ)).obj (op (seamLevel K))) _⦋0⦌ :=
  (((oriented E).obj (1 : ℕ)).map (loopedMap g).op).app (op ⦋0⦌) t

/-- Faces of vertices with the intervals of a seam are equal when the vertices agree on a set
containing the selected boxes. -/
theorem seamFace_eq_of_inter {K : SimplexCategory} (g : K ⟶ ⦋2⦌)
    {t t' : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (h : t.1.1 = seamIntervals) (h' : t'.1.1 = seamIntervals)
    (s : Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 0))
    (hs : ∀ z, z.1.1.2 ∈ boxFamily (fun i => (seamIntervals i).reindex (loopedMap g i).toOrderHom) →
      z ∈ s)
    (hG : t.1.2 0 ∩ s = t'.1.2 0 ∩ s) : seamFace g t = seamFace g t' := by
  refine Subtype.ext (Prod.ext ?_ (funext fun b => ?_))
  · exact congrArg (fun J : ∀ i, IntSimplex (seamSteps i) 0 => fun i =>
      (J i).reindex (loopedMap g i).toOrderHom) (h.trans h'.symm)
  · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    ext z
    change z ∈ t.1.2 0 ∧ z.1.1.2 ∈ boxFamily (fun i => (t.1.1 i).reindex _) ↔
      z ∈ t'.1.2 0 ∧ z.1.1.2 ∈ boxFamily (fun i => (t'.1.1 i).reindex _)
    rw [h, h']
    exact ⟨fun hz => ⟨(hG.le ⟨hz.1, hs z hz.2⟩).1, hz.2⟩,
      fun hz => ⟨(hG.ge ⟨hz.1, hs z hz.2⟩).1, hz.2⟩⟩

/-- **The lower edge of a seam depends only on the part below it.** -/
theorem seamFace_two_eq {t t' : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (h : t.1.1 = seamIntervals) (h' : t'.1.1 = seamIntervals)
    (hG : t.1.2 0 ∩ {z | z.1.1.2.1 2 < 1 / 2} = t'.1.2 0 ∩ {z | z.1.1.2.1 2 < 1 / 2}) :
    (((oriented E).obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) t =
    (((oriented E).obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌)
      t' :=
  seamFace_eq_of_inter _ h h' _ (fun _ hz => (hz 2).2) hG

/-- **The upper edge of a seam depends only on the part above it.** -/
theorem seamFace_zero_eq {t t' : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (h : t.1.1 = seamIntervals) (h' : t'.1.1 = seamIntervals)
    (hG : t.1.2 0 ∩ {z | -(1 / 2) < z.1.1.2.1 2} = t'.1.2 0 ∩ {z | -(1 / 2) < z.1.1.2.1 2}) :
    (((oriented E).obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) t =
    (((oriented E).obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌)
      t' :=
  seamFace_eq_of_inter _ h h' _ (fun _ hz => (hz 2).1) hG

/-- A vertex with the intervals of a seam whose points have coordinates zero in the first two
directions has unit faces there. -/
theorem hasUnitFaces_seam {t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (hI : t.1.1 = seamIntervals) (hpt : ∀ z ∈ t.1.2 0, z.1.1.2.1 0 = 0 ∧ z.1.1.2.1 1 = 0) :
    closedCells.HasUnitFaces 2 (n := 1) (oriented E) ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t := by
  refine closedCells.hasUnitFaces_of_haveSameFaces 2 (n := 1) _ _ t _
    (PBordStrGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 3)) E 3 2 (m := 1) _ t ?_)
  intro L g i hi hg
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨hzt, hbox⟩ := hz
  have hb := hbox i
  rw [hI] at hb
  obtain ⟨h₀, h₁⟩ := hpt z hzt
  change (seamIntervals i).a ((g i).toOrderHom 0) _ < _ ∧
    _ < (seamIntervals i).b ((g i).toOrderHom (Fin.last _)) _ at hb
  rw [← hg 0 (Fin.last _)] at hb
  generalize (g i).toOrderHom 0 = c at hb
  fin_cases i
  · fin_cases c
    · exact absurd (h₀ ▸ hb.2 : (0 : ℝ) < -1) (by norm_num)
    · exact absurd (h₀ ▸ hb.1 : (1 : ℝ) < 0) (by norm_num)
  · fin_cases c
    · exact absurd (h₁ ▸ hb.2 : (0 : ℝ) < -1) (by norm_num)
    · exact absurd (h₁ ▸ hb.1 : (1 : ℝ) < 0) (by norm_num)
  · exact absurd hi (by norm_num)

variable (E) in
/-- The empty cell over one of the intervals of a seam, as a cell of the unit part. -/
def seamEndCell (v : Fin 3) : (((oriented E).obj (0 : ℕ)).obj (op (seamLevel ⦋0⦌))) _⦋0⦌ :=
  StableStrTuple.empty (EuclideanSpace ℝ (Fin 3)) E 3 0
    fun i => (seamIntervals i).reindex (loopedMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) i).toOrderHom

variable (E) in
/-- The objects of the unit part over the intervals of a seam. -/
def seamUnit (v : Fin 3) : (onesCells 2 (n := 1) ((oriented E).obj (0 : ℕ))).Obj :=
  toObj _ ((onesCells.ofCell 2 (n := 1) ((oriented E).obj (0 : ℕ))
    ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).app (op ⦋0⦌) (seamEndCell E v))

/-- An end of a seam is the unit object over its interval. -/
theorem triangleVertex_seam_end {t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (hI : t.1.1 = seamIntervals) (hlt : ∀ z ∈ t.1.2 0, |z.1.1.2.1 2| < 4)
    (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
      ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t) {v : Fin 3} (hv : v ≠ 1) :
    triangleVertex (closedCells 2 (n := 1) (oriented E)).zeroSlice
        (loopedCell (oriented E) ⦋2⦌ t h) v =
      (closedCells 2 (n := 1) (oriented E)).objZero (unitObject (oriented E) (seamUnit E v)) := by
  refine (loopedCell_map (oriented E) (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) t h).trans ?_
  symm
  refine ((objZero_objMap (W := onesCells 2 (n := 1) ((oriented E).obj (0 : ℕ)))
    (W' := closedCells 2 (n := 1) (oriented E)) (closedCells.ofZero 2 (n := 1) (oriented E))
    _).symm.trans (congrArg _ (objZero_toObj _ _))).trans ?_
  refine (closedCells.ofZero_app_app 2 (n := 1) (oriented E) _ _).trans ?_
  refine closedCells.ofCell_congr 2 (n := 1) (oriented E) _ _ _ ?_
  refine (congrArg _ (congrArg (fun u => u.app (op ⦋0⦌) (seamEndCell E v))
    (onesCells.ofCell_toCell 2 (n := 1) ((oriented E).obj (0 : ℕ))
      ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))).trans ?_
  refine (StableStrTuple.empty_gamma 3 _ _).trans ?_
  have he : (seamFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) t).1.2 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨hzt, hbox⟩ := hz
    have hb := hbox 2
    rw [hI] at hb
    obtain ⟨hl, hr⟩ : ![-4 - 1, -(1 / 2), 4] v < z.1.1.2.1 2 ∧
      z.1.1.2.1 2 < ![-4, 1 / 2, 4 + 1] v := hb
    have habs := abs_lt.1 (hlt z hzt)
    fin_cases v
    · exact absurd (show z.1.1.2.1 2 < -4 from hr) (by linarith [habs.1])
    · exact absurd rfl hv
    · exact absurd (show (4 : ℝ) < z.1.1.2.1 2 from hl) (by linarith [habs.2])
  refine (Eq.trans ?_ (StableStrTuple.eq_empty_of_eq_empty _ he).symm :)
  exact congrArg (StableStrTuple.empty (EuclideanSpace ℝ (Fin 3)) E 3 1)
    (funext fun i => congrArg (fun I => (I i).reindex
      (loopedMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) i).toOrderHom) hI.symm)

/-- **The cell of a seam.** A structured bordism with the intervals of a seam, coordinates zero in
the first two directions and heights of absolute value less than four is a cell with unit faces;
its ends are units and its middle vertex is its part around the seam. -/
theorem exists_seamVertex {R : ℕ} (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E R 3 3
      (fun i => (seamLevel ⦋2⦌ i).len) 0) (hI : σ.I = seamIntervals)
    (hpt : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E σ.graphInf,
      y.2.1 0 = 0 ∧ y.2.1 1 = 0 ∧ |y.2.1 2| < 4)
    (p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p)
    (hpI : p.1.1 = seamSurfaceIntervals)
    (hmid : σ.graphInf ∩ {z | |z.1.1.2.1 2| < 1 / 2} = p.1.2 0) :
    ∃ (t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌)
      (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
        ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t)
      (d₀ d₂ : (onesCells 2 (n := 1) ((oriented E).obj (0 : ℕ))).Obj),
      t.1.1 = seamIntervals ∧ t.1.2 0 = σ.graphInf ∧
      triangleVertex (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋2⦌ t h) 0 =
        (closedCells 2 (n := 1) (oriented E)).objZero (unitObject (oriented E) d₀) ∧
      triangleVertex (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋2⦌ t h) 1 =
        (closedCells 2 (n := 1) (oriented E)).objZero (surfaceObj p hp) ∧
      triangleVertex (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋2⦌ t h) 2 =
        (closedCells 2 (n := 1) (oriented E)).objZero (unitObject (oriented E) d₂) := by
  let t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌ :=
    ⟨(seamIntervals, fun _ => σ.graphInf), ⟨R, fun _ => ⟨σ, hI, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  have hco : ∀ z ∈ t.1.2 0, z.1.1.2.1 0 = 0 ∧ z.1.1.2.1 1 = 0 ∧ |z.1.1.2.1 2| < 4 :=
    fun z hz => hpt _ ⟨z, hz, rfl⟩
  have h := hasUnitFaces_seam (t := t) rfl fun z hz => ⟨(hco z hz).1, (hco z hz).2.1⟩
  refine ⟨t, h, seamUnit E 0, seamUnit E 2, rfl, rfl,
    triangleVertex_seam_end rfl (fun z hz => (hco z hz).2.2) h (by decide), ?_,
    triangleVertex_seam_end rfl (fun z hz => (hco z hz).2.2) h (by decide)⟩
  refine (loopedCell_map (oriented E) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) t h).trans ?_
  symm
  refine (closedCells.map_ofCell 2 (n := 1) (oriented E)
    (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) p hp).trans ?_
  refine closedCells.ofCell_congr 2 (n := 1) (oriented E) _ _ _ ?_
  symm
  refine Subtype.ext (Prod.ext ?_ (funext fun b => ?_))
  · change (fun i => (seamIntervals i).reindex
      (loopedMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) i).toOrderHom) = fun i => (p.1.1 i).reindex
        (loopIndexMap 2 (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) i).toOrderHom
    rw [hpI]
    funext i
    fin_cases i <;> rfl
  · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    ext z
    change z ∈ σ.graphInf ∧ z.1.1.2 ∈ boxFamily (fun i => (seamIntervals i).reindex
      (loopedMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) i).toOrderHom) ↔
        z ∈ p.1.2 0 ∧ z.1.1.2 ∈ boxFamily (fun i => (p.1.1 i).reindex
          (loopIndexMap 2 (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) i).toOrderHom)
    rw [← hmid, hpI]
    constructor
    · rintro ⟨hz, hb⟩
      obtain ⟨h₀, h₁, -⟩ := hco z hz
      have hb' := (mem_seamBox_iff _ _ h₀ h₁).1 hb
      refine ⟨⟨hz, abs_lt.2 hb'⟩, fun i => ?_⟩
      have := hb i
      fin_cases i <;> exact this
    · rintro ⟨⟨hz, -⟩, hb⟩
      refine ⟨hz, fun i => ?_⟩
      have := hb i
      fin_cases i <;> exact this

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}

/-- **The long edge of a seam is the manifold.** -/
theorem exists_seamLongEdge {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {R : ℕ} {j : M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j) (hji : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x))
    (hj2 : ∀ x, (j x).2 0 = 0 ∧ (j x).2 1 = 0 ∧ |(j x).2 2| < 4)
    {t : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌}
    (h : t.1.1 = seamIntervals)
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (t.1.2 0) =
      range fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))
    (hpos : ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) m)) (q : Q), b.orientation = o.toFun m ∧
      ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
          (extendZero R (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i)).1,
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j m (b i)).2)),
          (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ∈ t.1.2 0) :
    ∃ p : (((oriented E).obj (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌,
      p ≍ (((oriented E).obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ (1 : Fin 3))).op).app
        (op ⦋0⦌) t ∧ PBordStrGamma.IsClosedOrientedManifold pr φ p M o := by
  have hL : (fun _ : Fin 3 => (⦋1⦌ : SimplexCategory)) = seamLevel ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  let g : (fun _ : Fin 3 => (⦋1⦌ : SimplexCategory)) ⟶ seamLevel ⦋2⦌ := fun i =>
    match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋1⦌
    | 2 => SimplexCategory.δ (1 : Fin 3)
  have hg : g = eqToHom hL ≫ loopedMap (SimplexCategory.δ (1 : Fin 3)) := funext fun i => by
    change g i = eqToHom hL i ≫ loopedMap (SimplexCategory.δ (1 : Fin 3)) i
    rw [Functor.eqToHom_proj]
    fin_cases i <;> rfl
  let p : (((oriented E).obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌ :=
    (((oriented E).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) t
  have hgraph : p.1.2 0 = t.1.2 0 := inter_eq_left.2 fun z hz i => by
    obtain ⟨m, hm⟩ := hsupp.le ⟨z, hz, rfl⟩
    obtain ⟨h₀, h₁, h₂⟩ := hj2 m
    obtain ⟨h₂, h₃⟩ := abs_lt.1 h₂
    have hz₂ : z.1.1.2.1 = (j m).2 := (congrArg (fun y : TotalInf 3 0 => y.2.1) hm).symm
    simp only [h]
    change _ < z.1.1.2.1 i ∧ z.1.1.2.1 i < _
    rw [hz₂]
    fin_cases i
    · exact ⟨h₀ ▸ (by norm_num : (-2 : ℝ) < 0), h₀ ▸ (by norm_num : (0 : ℝ) < 2)⟩
    · exact ⟨h₁ ▸ (by norm_num : (-2 : ℝ) < 0), h₁ ▸ (by norm_num : (0 : ℝ) < 2)⟩
    · exact ⟨show (-4 : ℝ) - 1 < (j m).2 2 by linarith,
        show (j m).2 2 < (4 : ℝ) + 1 by linarith⟩
  refine ⟨p, ?_, hφ, R, j, hj, hji, hd, (congrArg _ hgraph).trans hsupp, fun m i => ?_,
    fun m => ?_⟩
  · have hheq : ∀ {L L' : Fin 3 → SimplexCategory} (h : L = L')
        (q : (((oriented E).obj (1 : ℕ)).obj (op L')) _⦋0⦌),
        (((oriented E).obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌) q ≍ q := by
      intro L L' h q
      subst h
      rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
      rfl
    refine HEq.trans (heq_of_eq ?_) (hheq hL _)
    exact congrArg (fun a => a.app (op ⦋0⦌) t)
      ((congrArg (fun g => ((oriented E).obj (1 : ℕ)).map g.op) hg).trans
        (((oriented E).obj (1 : ℕ)).map_comp
          (loopedMap (SimplexCategory.δ (1 : Fin 3))).op (eqToHom hL).op))
  · change ((t.1.1 i).reindex (g i).toOrderHom).b 0 _ < _ ∧
      _ < ((t.1.1 i).reindex (g i).toOrderHom).a 1 _
    rw [h]
    obtain ⟨h₀, h₁, h₂⟩ := hj2 m
    fin_cases i
    · exact ⟨h₀ ▸ (by norm_num : (-1 : ℝ) < 0), h₀ ▸ (by norm_num : (0 : ℝ) < 1)⟩
    · exact ⟨h₁ ▸ (by norm_num : (-1 : ℝ) < 0), h₁ ▸ (by norm_num : (0 : ℝ) < 1)⟩
    · exact abs_lt.1 h₂
  · obtain ⟨b, q, hb, hbq⟩ := hpos m
    exact ⟨b, q, hb, fun i => hgraph.symm ▸ hbq i⟩

end FusionFieldTheory

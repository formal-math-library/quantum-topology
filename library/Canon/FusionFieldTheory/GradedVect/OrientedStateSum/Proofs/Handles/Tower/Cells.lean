/-
The graph of a height on space as a structured bordism.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.FusionFieldTheory.Closed.EquationSimplex

/-!
# Height functions on space as bordisms

Let `T` be a smooth function on space. The points `(z, y, x, T (x, y, z))` with `T` between two
values are a bordism in `ℝ × ℝ³`, for any intervals over which the last coordinates are
submersive, and the coordinates of space trivialise its tangent bundle. So a continuous family of
frames of a bundle over that part of space is a structure on it; a face is the same graph over a
smaller box, with the same frames.

## Main definitions

* `FusionFieldTheory.heightPoint`, `FusionFieldTheory.heightTangent`: the point over a point of
  space and the last coordinates of the tangent vector over a vector.
* `FusionFieldTheory.heightGraph`: the graph.

## Main results

* `FusionFieldTheory.exists_heightSimplex`: the structured bordism.
* `FusionFieldTheory.exists_boxedHeightVertex`, `FusionFieldTheory.exists_heightVertex`: it as a
  vertex, with its faces.
* `FusionFieldTheory.exists_boxedSlabVertex`, `FusionFieldTheory.exists_slabVertex`: a slab.
* `FusionFieldTheory.exists_loopedHeightCell`: the graph cut at regular levels, with unit faces.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory

variable (T : EuclideanSpace ℝ (Fin 3) → ℝ)

/-- The point `(z, (y, x, T))` of the graph of a height over the point `(x, y, z)` of space. -/
def heightPoint (q : EuclideanSpace ℝ (Fin 3)) : Total 1 3 0 :=
  (fun _ => q 2, ![q 1, q 0, T q], ExtSimplex.vertex 0)

/-- The coordinates in the directions of the intervals of the tangent vector of the graph over a
vector of space. -/
def heightTangent (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![EuclideanSpace.proj 1, EuclideanSpace.proj 0, fderiv ℝ T q]

/-- The coordinates of space `(x, y, z)` of a vector `(z, (y, x, t))`. -/
def heightProjection : (Fin 1 → ℝ) × (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).comp (ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _),
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _),
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)])

/-- The point of space under a point of the space containing the graphs, as a linear map. -/
def heightSpace (l : ℕ) : Ambient 1 3 l →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  heightProjection.comp ((ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

variable {T}

/-- The coordinates of space of the tangent vector over a vector. -/
theorem heightProjection_heightTangent (q v : EuclideanSpace ℝ (Fin 3)) :
    heightProjection (fun _ => v 2, heightTangent T q v) = v := by
  ext i
  fin_cases i <;> simp [heightProjection, heightTangent]

/-- The point of space under a point of the graph. -/
theorem heightSpace_heightPoint (q : EuclideanSpace ℝ (Fin 3)) :
    heightSpace 0 (heightPoint T q).toAmbient = q := by
  ext i
  fin_cases i <;> simp [heightSpace, heightProjection, heightPoint, Total.toAmbient]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

variable (T) in
/-- The graph of the bordism of a height: the points over a part of space, and the tangent
vectors over the vectors of space with their coordinates in the frames `e`. -/
def heightGraph {P : EuclideanSpace ℝ (Fin 3) → Prop} (e : C(Subtype P, OrthonormalFrameB 3 E)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 0) :=
  {w | ∃ q u, w = ((Total.toInf (heightPoint T q.1), (extendZero 1 fun _ => u 2,
      heightTangent T q.1 u)),
    (⟨(e q).proj, (e q).basis.repr.symm u⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))}

/-- **The graph of a height as a structured bordism.** Between the two ends the points form a
relatively compact set; over every interval the coordinates from that direction on are submersive
at the points in the boxes; and `e` gives frames of the bundle on the region of space between the
two ends. The bordism consists of the points in the boxes. -/
theorem exists_heightSimplex (hT : ContDiff ℝ ∞ T) {K : Fin 3 → ℕ} (I : ∀ i, IntSimplex (K i) 0)
    (hK : IsCompact {q | T q ∈ Icc ((I 2).a 0 (ExtSimplex.vertex 0))
      ((I 2).b (Fin.last _) (ExtSimplex.vertex 0))})
    (hcut : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → (heightPoint T q).2 ∈ boxFamily I → ∀ i j,
      (I i).a j (ExtSimplex.vertex 0) ≤ ![q 1, q 0, T q] i →
      ![q 1, q 0, T q] i ≤ (I i).b j (ExtSimplex.vertex 0) →
      ∀ v : Fin 3 → ℝ, ∃ u, ∀ i', i ≤ i' → heightTangent T q u i' = v i')
    (e : C({q : EuclideanSpace ℝ (Fin 3) // (I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)}, OrthonormalFrameB 3 E)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E 1 3 3 K 0, σ.I = I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E σ.graphInf =
        (fun q => Total.toInf (heightPoint T q)) '' {q | ((I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
          T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
          (heightPoint T q).2 ∈ boxFamily I} ∧
      σ.graphInf = heightGraph T e ∩ {w | w.1.1.2 ∈ boxFamily I} := by
  let a : ℝ := (I 2).a 0 (ExtSimplex.vertex 0)
  let b : ℝ := (I 2).b (Fin.last _) (ExtSimplex.vertex 0)
  let F : Ambient 1 3 0 → ℝ := fun v => v.2.1 2 - T (heightSpace 0 v)
  have hF : ContDiff ℝ ∞ F := (coordT 1 3 0 2).contDiff.sub (hT.comp (heightSpace 0).contDiff)
  have hdF : ∀ y v, fderiv ℝ F y v = v.2.1 2 - fderiv ℝ T (heightSpace 0 y) (heightSpace 0 v) :=
    fun y v => congrArg (fun A : Ambient 1 3 0 →L[ℝ] ℝ => A v)
      (((coordT 1 3 0 2).hasFDerivAt.sub
        (((hT.differentiable (by simp)) _).hasFDerivAt.comp y (heightSpace 0).hasFDerivAt)).fderiv)
  have hvertex : ∀ x : Total 1 3 0, x.2.2 = ExtSimplex.vertex 0 := fun x => Subsingleton.elim _ _
  -- the points of the zero set
  have hpts : ∀ x : Total 1 3 0, x.2 ∈ boxFamily I ∧ F x.toAmbient = 0 →
      (a < T (heightSpace 0 x.toAmbient) ∧ T (heightSpace 0 x.toAmbient) < b) ∧
        heightPoint T (heightSpace 0 x.toAmbient) = x := by
    intro x hx
    have h : x.2.1 2 = T (heightSpace 0 x.toAmbient) := sub_eq_zero.1 hx.2
    have h2 := hx.1 2
    rw [hvertex x, h] at h2
    refine ⟨h2, Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (hvertex x).symm)⟩
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightPoint, heightSpace, heightProjection, Total.toAmbient]
    · fin_cases i <;> simp [heightPoint, heightSpace, heightProjection, Total.toAmbient]
      simpa [heightSpace, heightProjection, Total.toAmbient] using h.symm
  have hmem : ∀ q, (heightPoint T q).2 ∈ boxFamily I →
      (heightPoint T q).2 ∈ boxFamily I ∧ F (heightPoint T q).toAmbient = 0 := by
    refine fun q hq => ⟨hq, ?_⟩
    show _ - T _ = (0 : ℝ)
    rw [heightSpace_heightPoint]
    exact sub_self (T q)
  have hpt : Continuous (heightPoint T) :=
    (continuous_pi fun _ => by fun_prop).prodMk
      ((continuous_pi fun i => by
        fin_cases i <;> simp <;> [fun_prop; fun_prop; exact hT.continuous]).prodMk continuous_const)
  -- the vertical kernels
  have hker : ∀ (x : Total 1 3 0) (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
      fderiv ℝ F x.toAmbient (v.1, v.2, 0) =
        v.2 2 - fderiv ℝ T (heightSpace 0 x.toAmbient) (heightProjection v) := fun x v => hdF _ _
  have hamb : Continuous fun x : Total 1 3 0 => heightSpace 0 x.toAmbient :=
    (heightSpace 0).continuous.comp (continuous_fst.prodMk ((continuous_fst.comp
      continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  obtain ⟨σ, hσI, hσM, hσ⟩ := exists_equationSimplex hF I
    ((hK.image (continuous_fst.comp hpt)).isBounded.subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨(hpts x hx).1.1.le, (hpts x hx).1.2.le⟩, congrArg Prod.fst (hpts x hx).2⟩))
    (fun x _ _ => ⟨0, Pi.single 2 1, by
      rw [hdF, show heightSpace 0 ((0, Pi.single 2 1, 0) : Ambient 1 3 0) = 0 by
        ext i; fin_cases i <;> simp [heightSpace, heightProjection]]
      simp⟩)
    (fun x h1 h2 i j ha hb => by
      obtain ⟨⟨hqa, hqb⟩, hq⟩ := hpts x ⟨h1, h2⟩
      have hco : x.2.1 i = ![(heightSpace 0 x.toAmbient) 1, (heightSpace 0 x.toAmbient) 0,
          T (heightSpace 0 x.toAmbient)] i := (congrArg (fun y : Total 1 3 0 => y.2.1 i) hq).symm
      rw [hvertex x, hco] at ha hb
      obtain ⟨u, hu⟩ := hcut _ hqa hqb (by rw [hq]; exact h1) i j ha hb (Pi.single 2 1)
      refine ⟨fun _ => u 2, fun i' => if i ≤ i' then 0 else heightTangent T
        (heightSpace 0 x.toAmbient) u i', fun i' hi' => if_pos hi', ?_⟩
      have hproj : heightProjection (fun _ => u 2, fun i' => if i ≤ i' then 0 else heightTangent T
          (heightSpace 0 x.toAmbient) u i') = u := by
        ext k
        fin_cases k
        · by_cases h : i ≤ (1 : Fin 3)
          · simpa [heightProjection, heightTangent, h] using (hu 1 h).symm
          · simp [heightProjection, heightTangent, h]
        · by_cases h : i ≤ (0 : Fin 3)
          · simpa [heightProjection, heightTangent, h] using (hu 0 h).symm
          · simp [heightProjection, heightTangent, h]
        · simp [heightProjection]
      have h2' : fderiv ℝ T (heightSpace 0 x.toAmbient) u = 1 := by
        simpa [heightTangent] using hu 2 (Fin.le_last i)
      rw [hker x (fun _ => u 2, fun i' => if i ≤ i' then 0 else heightTangent T
          (heightSpace 0 x.toAmbient) u i'), hproj, h2']
      show (if i ≤ (2 : Fin 3) then (0 : ℝ) else _) - 1 ≠ 0
      rw [if_pos (show i ≤ (2 : Fin 3) from Fin.le_last i)]
      norm_num)
    (fun _ => heightProjection) (heightProjection.continuous.comp continuous_snd)
    (fun x _ _ v hv h => by
      rw [hker, h, map_zero, sub_zero] at hv
      have h' := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simpa [heightProjection] using h' 2
      · fin_cases i
        · simpa [heightProjection] using h' 1
        · simpa [heightProjection] using h' 0
        · exact hv)
    (e.comp ⟨fun x => ⟨_, (hpts x.1 x.2).1⟩,
      (hamb.comp continuous_subtype_val).subtype_mk _⟩)
  refine ⟨σ, hσI, ?_, ?_⟩
  · refine σ.image_graphInf.trans ?_
    rw [hσM]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨(hpts x hx).1, (hpts x hx).2.symm ▸ hx.1⟩, congrArg Total.toInf (hpts x hx).2⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨_, hmem q hq, rfl⟩
  rw [hσ]
  ext w
  constructor
  · rintro ⟨x, v, hv, rfl⟩
    refine ⟨⟨⟨_, (hpts x.1 x.2).1⟩, heightProjection v, Prod.ext (Prod.ext
      (congrArg Total.toInf (hpts x.1 x.2).2).symm
        (Prod.ext (congrArg (extendZero 1)
          (show v.1 = fun _ => heightProjection v 2 from funext fun i => ?_))
          (show v.2 = heightTangent T _ (heightProjection v) from funext fun i => ?_))) rfl⟩,
      x.2.1⟩
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightProjection]
    · fin_cases i <;> simp [heightTangent, heightProjection]
      rw [hker, sub_eq_zero] at hv
      simpa [heightProjection] using hv
  · rintro ⟨⟨q, u, rfl⟩, hq⟩
    refine ⟨⟨_, hmem q.1 hq⟩, (fun _ => u 2, heightTangent T q.1 u), ?_, Prod.ext rfl ?_⟩
    · rw [hker, heightSpace_heightPoint, heightProjection_heightTangent]
      exact sub_self (fderiv ℝ T q.1 u)
    · dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [heightProjection_heightTangent]
      exact congrArg (fun f : OrthonormalFrameB 3 E =>
        (⟨f.proj, f.basis.repr.symm u⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
        (congrArg e (Subtype.ext (heightSpace_heightPoint q.1).symm))

/-- The part in the boxes of the graph of a height as a vertex of a level of the bordisms: a face
consists of the points in its box, and the frames are `e`. -/
theorem exists_boxedHeightVertex (hT : ContDiff ℝ ∞ T) {L : Fin 3 → SimplexCategory}
    (I : ∀ i, IntSimplex (L i).len 0)
    (hK : IsCompact {q | T q ∈ Icc ((I 2).a 0 (ExtSimplex.vertex 0))
      ((I 2).b (Fin.last _) (ExtSimplex.vertex 0))})
    (hcut : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → (heightPoint T q).2 ∈ boxFamily I → ∀ i j,
      (I i).a j (ExtSimplex.vertex 0) ≤ ![q 1, q 0, T q] i →
      ![q 1, q 0, T q] i ≤ (I i).b j (ExtSimplex.vertex 0) →
      ∀ v : Fin 3 → ℝ, ∃ u, ∀ i', i ≤ i' → heightTangent T q u i' = v i')
    (e : C({q : EuclideanSpace ℝ (Fin 3) // (I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)}, OrthonormalFrameB 3 E)) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌,
      p.1.1 = I ∧
      (∀ {L' : Fin 3 → SimplexCategory} (g : L' ⟶ L),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
            (op ⦋0⦌) p).1.2 0) =
          (fun q => Total.toInf (heightPoint T q)) ''
            {q | ((I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
              T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
              (heightPoint T q).2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom}) ∧
      p.1.2 0 = heightGraph T e ∩ {w | w.1.1.2 ∈ boxFamily I} := by
  obtain ⟨σ, hI, hS, hfr⟩ := exists_heightSimplex hT I hK hcut e
  refine ⟨⟨(I, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, hI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, fun {L'} g => ?_, hfr⟩
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
    obtain ⟨q, ⟨hq, -⟩, hqz⟩ := hS.subset ⟨z, hz, rfl⟩
    have hb : (heightPoint T q).2 = z.1.1.2 := congrArg (fun y : TotalInf 3 0 => y.2) hqz
    exact ⟨q, ⟨hq, hb ▸ hzb⟩, hqz⟩
  · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
    have hqI : (heightPoint T q).2 ∈ boxFamily I := fun i =>
      ⟨((I i).a_mono 0 _ (Fin.zero_le _) _).trans_lt (hqb i).1,
        (hqb i).2.trans_le ((I i).b_mono _ _ (Fin.le_last _) _)⟩
    obtain ⟨z, hz, hzq⟩ := hS.superset ⟨q, ⟨hq, hqI⟩, rfl⟩
    have hb : z.1.1.2 = (heightPoint T q).2 := congrArg (fun y : TotalInf 3 0 => y.2) hzq
    refine ⟨z, ⟨hz, ?_⟩, hzq⟩
    show z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom
    exact hb ▸ hqb

/-- The graph of a height as a vertex of a level of the bordisms: a face consists of the points in
its box, and the frames are `e`. -/
theorem exists_heightVertex (hT : ContDiff ℝ ∞ T) {L : Fin 3 → SimplexCategory}
    (I : ∀ i, IntSimplex (L i).len 0)
    (hK : IsCompact {q | T q ∈ Icc ((I 2).a 0 (ExtSimplex.vertex 0))
      ((I 2).b (Fin.last _) (ExtSimplex.vertex 0))})
    (hbox : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → ∀ i : Fin 3, i ≠ 2 →
      (I i).a 0 (ExtSimplex.vertex 0) < ![q 1, q 0, T q] i ∧
        ![q 1, q 0, T q] i < (I i).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → ∀ i j,
      (I i).a j (ExtSimplex.vertex 0) ≤ ![q 1, q 0, T q] i →
      ![q 1, q 0, T q] i ≤ (I i).b j (ExtSimplex.vertex 0) →
      ∀ v : Fin 3 → ℝ, ∃ u, ∀ i', i ≤ i' → heightTangent T q u i' = v i')
    (e : C({q : EuclideanSpace ℝ (Fin 3) // (I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)}, OrthonormalFrameB 3 E)) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌,
      p.1.1 = I ∧
      (∀ {L' : Fin 3 → SimplexCategory} (g : L' ⟶ L),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
            (op ⦋0⦌) p).1.2 0) =
          (fun q => Total.toInf (heightPoint T q)) ''
            {q | ((I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
              T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
              (heightPoint T q).2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom}) ∧
      p.1.2 0 = heightGraph T e := by
  obtain ⟨p, hI, hS, hG⟩ := exists_boxedHeightVertex hT I hK
    (fun q ha hb _ => hcut q ha hb) e
  refine ⟨p, hI, hS, hG.trans (inter_eq_left.2 ?_)⟩
  rintro w ⟨q, u, rfl⟩ i
  by_cases hi : i = 2
  · subst hi
    exact q.2
  · exact hbox q.1 q.2.1 q.2.2 i hi

/-- **A slab of a height.** The points in the boxes avoid the intervals of the first direction, at
the cuts of the second direction the height varies in the first or in the free coordinate, and it
is regular at its levels: then the graph in the boxes is a vertex. -/
theorem exists_boxedSlabVertex (hT : ContDiff ℝ ∞ T) {L : Fin 3 → SimplexCategory}
    (I : ∀ i, IntSimplex (L i).len 0)
    (hK : IsCompact {q | T q ∈ Icc ((I 2).a 0 (ExtSimplex.vertex 0))
      ((I 2).b (Fin.last _) (ExtSimplex.vertex 0))})
    (hy : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → (heightPoint T q).2 ∈ boxFamily I → ∀ j,
      q 1 < (I 0).a j (ExtSimplex.vertex 0) ∨ (I 0).b j (ExtSimplex.vertex 0) < q 1)
    (hx : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → (heightPoint T q).2 ∈ boxFamily I → ∀ j,
      (I 1).a j (ExtSimplex.vertex 0) ≤ q 0 → q 0 ≤ (I 1).b j (ExtSimplex.vertex 0) →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hreg : ∀ q j, (I 2).a j (ExtSimplex.vertex 0) ≤ T q →
      T q ≤ (I 2).b j (ExtSimplex.vertex 0) → fderiv ℝ T q ≠ 0)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // (I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)}, OrthonormalFrameB 3 E)) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌,
      p.1.1 = I ∧
      (∀ {L' : Fin 3 → SimplexCategory} (g : L' ⟶ L),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
            (op ⦋0⦌) p).1.2 0) =
          (fun q => Total.toInf (heightPoint T q)) ''
            {q | ((I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
              T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
              (heightPoint T q).2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom}) ∧
      p.1.2 0 = heightGraph T e ∩ {w | w.1.1.2 ∈ boxFamily I} := by
  refine exists_boxedHeightVertex hT I hK (fun q ha hb hq i j h1 h2 v => ?_) e
  fin_cases i
  · rcases hy q ha hb hq j with h | h
    · exact absurd h1 (not_le.2 h)
    · exact absurd h2 (not_le.2 h)
  · obtain ⟨k, hk, hk0⟩ : ∃ k : Fin 3, fderiv ℝ T q (EuclideanSpace.single k 1) ≠ 0 ∧ 0 ≠ k := by
      rcases hx q ha hb hq j h1 h2 with h | h
      exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
    refine ⟨v 1 • EuclideanSpace.single 0 1 + ((v 2 - v 1 * fderiv ℝ T q
        (EuclideanSpace.single 0 1)) / fderiv ℝ T q (EuclideanSpace.single k 1)) •
          EuclideanSpace.single k 1, fun i' hi' => ?_⟩
    fin_cases i'
    · exact absurd hi' (by decide)
    · simp [heightTangent, hk0]
    · simp only [heightTangent, map_add, map_smul]
      simp [div_mul_cancel₀ _ hk]
  · obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ T q w ≠ 0 := by
      by_contra h
      push Not at h
      exact hreg q j h1 h2 (ContinuousLinearMap.ext h)
    refine ⟨(v 2 / fderiv ℝ T q w) • w, fun i' hi' => ?_⟩
    obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
    show fderiv ℝ T q ((v 2 / fderiv ℝ T q w) • w) = v 2
    rw [map_smul]
    exact div_mul_cancel₀ _ hw

/-- **A slab of a height.** The points avoid the intervals of the first direction, at the cuts of
the second direction the height varies in the first or in the free coordinate, and it is regular
at its levels: then the graph is a vertex. -/
theorem exists_slabVertex (hT : ContDiff ℝ ∞ T) {L : Fin 3 → SimplexCategory}
    (I : ∀ i, IntSimplex (L i).len 0)
    (hK : IsCompact {q | T q ∈ Icc ((I 2).a 0 (ExtSimplex.vertex 0))
      ((I 2).b (Fin.last _) (ExtSimplex.vertex 0))})
    (hbox : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → ∀ i : Fin 3, i ≠ 2 →
      (I i).a 0 (ExtSimplex.vertex 0) < ![q 1, q 0, T q] i ∧
        ![q 1, q 0, T q] i < (I i).b (Fin.last _) (ExtSimplex.vertex 0))
    (hy : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → ∀ j,
      q 1 < (I 0).a j (ExtSimplex.vertex 0) ∨ (I 0).b j (ExtSimplex.vertex 0) < q 1)
    (hx : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → ∀ j,
      (I 1).a j (ExtSimplex.vertex 0) ≤ q 0 → q 0 ≤ (I 1).b j (ExtSimplex.vertex 0) →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hreg : ∀ q j, (I 2).a j (ExtSimplex.vertex 0) ≤ T q →
      T q ≤ (I 2).b j (ExtSimplex.vertex 0) → fderiv ℝ T q ≠ 0)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // (I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)}, OrthonormalFrameB 3 E)) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌,
      p.1.1 = I ∧
      (∀ {L' : Fin 3 → SimplexCategory} (g : L' ⟶ L),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
            (op ⦋0⦌) p).1.2 0) =
          (fun q => Total.toInf (heightPoint T q)) ''
            {q | ((I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
              T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
              (heightPoint T q).2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom}) ∧
      p.1.2 0 = heightGraph T e := by
  obtain ⟨p, hI, hS, hG⟩ := exists_boxedSlabVertex hT I hK (fun q ha hb _ => hy q ha hb)
    (fun q ha hb _ => hx q ha hb) hreg e
  refine ⟨p, hI, hS, hG.trans (inter_eq_left.2 ?_)⟩
  rintro w ⟨q, u, rfl⟩ i
  by_cases hi : i = 2
  · subst hi
    exact q.2
  · exact hbox q.1 q.2.1 q.2.2 i hi

/-- **The graph of a height cut at regular levels.** When the points lie outside all intervals of
the first two directions, the graph is a cell with unit faces in these two directions, and the
derivative of the height has only to be non-zero over the intervals of the last direction. -/
theorem exists_loopedHeightCell (hT : ContDiff ℝ ∞ T) (K : SimplexCategory)
    (I : ∀ i, IntSimplex ((loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0))) i).len 0)
    (hK : IsCompact {q | T q ∈ Icc ((I 2).a 0 (ExtSimplex.vertex 0))
      ((I 2).b (Fin.last _) (ExtSimplex.vertex 0))})
    (hbox : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T q →
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → ∀ i : Fin 3, i ≠ 2 →
      ((I i).a 0 (ExtSimplex.vertex 0) < ![q 1, q 0, T q] i ∧
        ![q 1, q 0, T q] i < (I i).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
      ∀ j, ![q 1, q 0, T q] i < (I i).a j (ExtSimplex.vertex 0) ∨
        (I i).b j (ExtSimplex.vertex 0) < ![q 1, q 0, T q] i)
    (hreg : ∀ q j, (I 2).a j (ExtSimplex.vertex 0) ≤ T q →
      T q ≤ (I 2).b j (ExtSimplex.vertex 0) → fderiv ℝ T q ≠ 0)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // (I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
      T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)}, OrthonormalFrameB 3 E)) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0))))) _⦋0⦌,
      p.1.1 = I ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (K, zeroIndex 0)) p ∧
      (∀ {L' : Fin 3 → SimplexCategory}
          (g : L' ⟶ loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0))),
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
            (op ⦋0⦌) p).1.2 0) =
          (fun q => Total.toInf (heightPoint T q)) ''
            {q | ((I 2).a 0 (ExtSimplex.vertex 0) < T q ∧
              T q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
              (heightPoint T q).2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom}) ∧
      p.1.2 0 = heightGraph T e := by
  obtain ⟨p, hI, hS, hfr⟩ := exists_slabVertex hT I hK
    (fun q ha hq i hi => (hbox q ha hq i hi).1)
    (fun q ha hq j => (hbox q ha hq 0 (by decide)).2 j)
    (fun q ha hq j h1 h2 => ((hbox q ha hq 1 (by decide)).2 j).elim
      (fun h => absurd h1 (not_le.2 h)) fun h => absurd h2 (not_le.2 h)) hreg e
  refine ⟨p, hI, ?_, hS, hfr⟩
  refine closedCells.hasUnitFaces_of_haveSameFaces 2 (n := 1) _ _ p _
    (PBordStrGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 3)) E 3 2 (m := 1) _ p
      fun L g i hi hg => ?_)
  refine image_eq_empty.1 ((hS g).trans (image_eq_empty.2 (eq_empty_iff_forall_notMem.2 ?_)))
  rintro q ⟨hq, hqb⟩
  have hi2 : i ≠ 2 := fun h => absurd hi (by simp [h])
  have h := hqb i
  change (I i).a ((g i).toOrderHom 0) _ < _ ∧ _ < (I i).b ((g i).toOrderHom (Fin.last _)) _ at h
  rw [← hg 0 (Fin.last _)] at h
  rcases (hbox q hq.1 hq.2 i hi2).2 ((g i).toOrderHom 0) with h' | h'
  · exact absurd h.1 (not_lt.2 h'.le)
  · exact absurd h.2 (not_lt.2 h'.le)

/-- Two graphs of one height with the same frames agree where they overlap: their faces over
equal intervals are equal. -/
theorem heightVertex_map_eq {L L' L'' : Fin 3 → SimplexCategory} (g : L'' ⟶ L) (g' : L'' ⟶ L')
    {P P' : EuclideanSpace ℝ (Fin 3) → Prop} (e : C(Subtype P, OrthonormalFrameB 3 E))
    (e' : C(Subtype P', OrthonormalFrameB 3 E))
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌}
    {p' : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L')) _⦋0⦌}
    (hI : (fun i => (p.1.1 i).reindex (g i).toOrderHom) =
      fun i => (p'.1.1 i).reindex (g' i).toOrderHom)
    (hP : ∀ q, (heightPoint T q).2 ∈ boxFamily (fun i => (p.1.1 i).reindex (g i).toOrderHom) →
      (P q ↔ P' q))
    (he : ∀ q h h', e ⟨q, h⟩ = e' ⟨q, h'⟩)
    (hp : p.1.2 0 = heightGraph T e) (hp' : p'.1.2 0 = heightGraph T e') :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) p =
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g'.op).app (op ⦋0⦌)
        p' := by
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  show p.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i).toOrderHom} =
    p'.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun i => (p'.1.1 i).reindex (g' i).toOrderHom}
  rw [hp, hp', ← hI]
  ext w
  constructor
  · rintro ⟨⟨⟨q, hq⟩, u, rfl⟩, hb⟩
    exact ⟨⟨⟨q, (hP q hb).1 hq⟩, u, by rw [he q hq ((hP q hb).1 hq)]⟩, hb⟩
  · rintro ⟨⟨⟨q, hq'⟩, u, rfl⟩, hb⟩
    exact ⟨⟨⟨q, (hP q hb).2 hq'⟩, u, by rw [he q ((hP q hb).2 hq') hq']⟩, hb⟩

end FusionFieldTheory

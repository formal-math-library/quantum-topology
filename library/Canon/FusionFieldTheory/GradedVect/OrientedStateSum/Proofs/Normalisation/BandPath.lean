/-
Paths of closed cells given by graphs of heights over moving bands.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.CellPath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.HeightFamily
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.Bordism.Higher.DegenerateArrow
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.Tangle.Higher.PointIntervals

/-!
# Bands of families of heights

A family of heights in intervals that move along straight segments, with bounded points outside
the intervals of the first two directions and regular at the cuts, is a path of closed cells
between the graphs at its two ends.  Isomorphisms of the sources and of the targets conjugate the
classes of these two cells.

## Main definitions

* `FusionFieldTheory.Normalisation.HaveConjugateClasses`: conjugate classes of two cells.
* `FusionFieldTheory.Normalisation.IsBand`: a family of heights fits moving intervals.

## Main results

* `FusionFieldTheory.Normalisation.exists_band`: the two cells, whose classes are conjugate.
* `FusionFieldTheory.Normalisation.map_eq_map_unit_of_empty`: simplices without points at a face.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace MonoidalCategory
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- The vertices of the path given by an edge. -/
theorem intervalVertex_comp_yonedaEquiv_symm {Y : SSet.{0}} (k : Fin 2) (τ : Y _⦋1⦌) :
    intervalVertex k ≫ (SSet.yonedaEquiv.symm τ : (Δ[1] : SSet.{0}) ⟶ Y) =
      SSet.const (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op τ) := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    refine congrArg SSet.const ?_
    exact congrArg (fun f => Y.map (Quiver.Hom.op f) τ)
      (show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by
        ext a; fin_cases a; rfl)
  · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    refine congrArg SSet.const ?_
    exact congrArg (fun f => Y.map (Quiver.Hom.op f) τ)
      (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by
        ext a; fin_cases a; rfl)

/-- The index of the cells of the closed cells of two steps at a level. -/
abbrev oneStepIndex : Fin 3 → SimplexCategory :=
  loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))

/-- The classes of two cells are conjugate by isomorphisms of their sources and of their
targets. -/
def HaveConjugateClasses {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (q q' : ((G.obj (1 : ℕ)).obj (op oneStepIndex)) _⦋0⦌) : Prop :=
  ∀ (h : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    (h' : closedCells.HasUnitFaces 2 (n := 1) G ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q')
    {x y x' y' : (closedCells 2 (n := 1) G).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q h) =
      (closedCells 2 (n := 1) G).objZero y)
    (hs' : edgeSource (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) G).objZero x')
    (ht' : edgeTarget (closedCells 2 (n := 1) G).zeroSlice (loopedCell G ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) G).objZero y'),
    ∃ (u : hoCat.mk x ≅ hoCat.mk x') (v : hoCat.mk y ≅ hoCat.mk y'),
      loopedHom q h hs ht ≫ v.hom = u.hom ≫ loopedHom q' h' hs' ht'

/-- The two vertices of an edge of cells whose faces in the first two directions come from the
unit have conjugate classes. -/
theorem haveConjugateClasses_of_edge {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {q q' : ((G.obj (1 : ℕ)).obj (op oneStepIndex)) _⦋0⦌}
    (τ : ((G.obj (1 : ℕ)).obj (op oneStepIndex)) _⦋1⦌)
    (hq : ((G.obj (1 : ℕ)).obj (op oneStepIndex)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op τ = q)
    (hq' : ((G.obj (1 : ℕ)).obj (op oneStepIndex)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op τ = q')
    (hτ : ∀ (L : Fin 3 → SimplexCategory) (g : L ⟶ oneStepIndex) (i : Fin 3), (i : ℕ) < 2 →
      (∀ a b, (g i).toOrderHom a = (g i).toOrderHom b) →
      ((G.obj (1 : ℕ)).map g.op).app (op ⦋1⦌) τ = ((G.obj (1 : ℕ)).map g.op).app (op ⦋1⦌)
        (((G.map (SegalGamma.unitHom (1 : ℕ))).app (op oneStepIndex)).app (op ⦋1⦌)
          (((G.map (SegalGamma.zeroHom (1 : ℕ))).app (op oneStepIndex)).app (op ⦋1⦌) τ))) :
    HaveConjugateClasses q q' := by
  intro h h' x y x' y' hs ht hs' ht'
  subst hq hq'
  let γ : (Δ[1] : SSet.{0}) ⟶ (G.obj (1 : ℕ)).obj (op oneStepIndex) := SSet.yonedaEquiv.symm τ
  have hγe : ∀ (L : Fin 3 → SimplexCategory) (g : L ⟶ oneStepIndex) (i : Fin 3), (i : ℕ) < 2 →
      (∀ a b, (g i).toOrderHom a = (g i).toOrderHom b) →
        γ ≫ (G.obj (1 : ℕ)).map g.op =
          ((γ ≫ (G.map (SegalGamma.zeroHom (1 : ℕ))).app _) ≫
            (G.map (SegalGamma.unitHom (1 : ℕ))).app _) ≫ (G.obj (1 : ℕ)).map g.op :=
    fun L g i hi hg => by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, γ, Equiv.apply_symm_apply]
      exact hτ L g i hi hg
  obtain ⟨α, β, hα₀, hα₁, hβ₀, hβ₁, -, -, -, -, hsq⟩ := exists_loopedHom_comp_pathHom G γ
    (intervalVertex_comp_yonedaEquiv_symm 0 τ) (intervalVertex_comp_yonedaEquiv_symm 1 τ) hγe
    h h' (objZero_injective _ (hs.symm.trans (loopedCell_end G 0 _ _)))
    (objZero_injective _ (ht.symm.trans (loopedCell_end G 1 _ _)))
    (objZero_injective _ (hs'.symm.trans (loopedCell_end G 0 _ _)))
    (objZero_injective _ (ht'.symm.trans (loopedCell_end G 1 _ _))) hs ht hs' ht'
  have := isIso_pathHom α hα₀ hα₁
  have := isIso_pathHom β hβ₀ hβ₁
  exact ⟨asIso (pathHom α hα₀ hα₁), asIso (pathHom β hβ₀ hβ₁), hsq⟩

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- A simplex without points at a face which is constant in one of the first two directions has
there the face of the unit cell. -/
theorem map_eq_map_unit_of_empty {l : ℕ} {L L' : Fin 3 → SimplexCategory} (g : L' ⟶ L)
    (σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋l⦌)
    (h : ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
      (op ⦋l⦌) σ).1.2 0 = ∅) :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app (op ⦋l⦌) σ =
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app (op ⦋l⦌)
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
          (SegalGamma.unitHom (1 : ℕ))).app (op L)).app (op ⦋l⦌)
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
            (SegalGamma.zeroHom (1 : ℕ))).app (op L)).app (op ⦋l⦌) σ)) := by
  refine (StableStrTuple.eq_empty_of_eq_empty _ h).trans (Eq.symm ?_)
  refine (congrArg (fun t => StableStrTuple.reindex (fun i => (g i).toOrderHom)
    (StableStrTuple.gamma _ t)) (StableStrTuple.gamma_eq_empty _ _)).trans ?_
  refine (congrArg (StableStrTuple.reindex fun i => (g i).toOrderHom)
    (StableStrTuple.empty_gamma 3 _ _)).trans ?_
  exact StableStrTuple.empty_reindex 3 1 _ _

/-- The left end of moving intervals at a time. -/
def movingLow (J J' : ∀ i, IntSimplex (oneStepIndex i).len 0) (μ : ℝ) (i : Fin 3)
    (j : Fin ((oneStepIndex i).len + 1)) : ℝ :=
  (1 - μ) * (J i).a j (ExtSimplex.vertex 0) + μ * (J' i).a j (ExtSimplex.vertex 0)

/-- The right end of moving intervals at a time. -/
def movingHigh (J J' : ∀ i, IntSimplex (oneStepIndex i).len 0) (μ : ℝ) (i : Fin 3)
    (j : Fin ((oneStepIndex i).len + 1)) : ℝ :=
  (1 - μ) * (J i).b j (ExtSimplex.vertex 0) + μ * (J' i).b j (ExtSimplex.vertex 0)

/-- A family of heights fits moving intervals: its points in the band are bounded and off the
intervals of the first two directions, and it is regular at the cuts. -/
def IsBand (T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (J J' : ∀ i, IntSimplex (oneStepIndex i).len 0) :
    Prop :=
  ∃ R, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p, movingLow J J' μ 2 0 < T μ p →
    T μ p < movingHigh J J' μ 2 (Fin.last _) →
    ‖p‖ ≤ R ∧ (∀ i : Fin 3, i ≠ 2 → ∀ j,
      ![p 1, p 0, T μ p] i < movingLow J J' μ i j ∨ movingHigh J J' μ i j < ![p 1, p 0, T μ p] i) ∧
    ∀ j, movingLow J J' μ 2 j ≤ T μ p → T μ p ≤ movingHigh J J' μ 2 j → fderiv ℝ (T μ) p ≠ 0

/-- **The negated band**: the negated family fits the intervals with the levels negated. -/
theorem IsBand.neg {T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {J J' K K' : ∀ i, IntSimplex (oneStepIndex i).len 0} (h : IsBand T J J')
    (hK : ∀ i, i ≠ 2 → K i = J i) (hK' : ∀ i, i ≠ 2 → K' i = J' i)
    (h2 : ∀ j, (K 2).a j (ExtSimplex.vertex 0) = -(J 2).b j.rev (ExtSimplex.vertex 0) ∧
      (K 2).b j (ExtSimplex.vertex 0) = -(J 2).a j.rev (ExtSimplex.vertex 0))
    (h2' : ∀ j, (K' 2).a j (ExtSimplex.vertex 0) = -(J' 2).b j.rev (ExtSimplex.vertex 0) ∧
      (K' 2).b j (ExtSimplex.vertex 0) = -(J' 2).a j.rev (ExtSimplex.vertex 0)) :
    IsBand (fun μ p => -T μ p) K K' := by
  obtain ⟨R, hR⟩ := h
  have hlo : ∀ μ j, movingLow K K' μ 2 j = -movingHigh J J' μ 2 j.rev := fun μ j => by
    simp only [movingLow, movingHigh, (h2 j).1, (h2' j).1]
    ring
  have hhi : ∀ μ j, movingHigh K K' μ 2 j = -movingLow J J' μ 2 j.rev := fun μ j => by
    simp only [movingLow, movingHigh, (h2 j).2, (h2' j).2]
    ring
  refine ⟨R, fun μ hμ p h1 h1' => ?_⟩
  rw [hlo, Fin.rev_zero] at h1
  rw [hhi, Fin.rev_last] at h1'
  obtain ⟨hp, hav, hreg⟩ := hR μ hμ p (neg_lt_neg_iff.1 h1') (neg_lt_neg_iff.1 h1)
  refine ⟨hp, fun i hi j => ?_, fun j ha hb => ?_⟩
  · have := hav i hi j
    simp only [movingLow, movingHigh, hK i hi, hK' i hi] at this ⊢
    fin_cases i <;> first | exact this | exact absurd rfl hi
  · rw [hlo] at ha
    rw [hhi] at hb
    rw [fderiv_fun_neg, neg_ne_zero]
    exact hreg j.rev (neg_le_neg_iff.1 hb) (neg_le_neg_iff.1 ha)

/-- **The band of a family of heights**: its two ends are closed cells, graphs of the heights,
whose classes are conjugate. -/
theorem exists_band {T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => T p.1 p.2)
    {J J' : ∀ i, IntSimplex (oneStepIndex i).len 0} (hband : IsBand T J J')
    (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)) :
    ∃ q q' : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op oneStepIndex)) _⦋0⦌,
      q.1.1 = J ∧ q.1.2 0 = heightGraphIn (T 0) J e ∧
      q'.1.1 = J' ∧ q'.1.2 0 = heightGraphIn (T 1) J' e ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q' ∧
      HaveConjugateClasses q q' := by
  obtain ⟨R, hband⟩ := hband
  let F := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3
  let Y := (F.obj (1 : ℕ)).obj (op oneStepIndex)
  let I : ∀ i, IntSimplex (oneStepIndex i).len 1 := fun i => IntSimplex.segment (J i) (J' i)
  have hx : ∀ x : Total 1 3 1, x.2 ∈ boxFamily I → heightFamilyEquation T x.toAmbient = 0 →
      ‖heightSpace 1 x.toAmbient‖ ≤ R ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ j, x.2.1 i < (I i).a j x.2.2 ∨ (I i).b j x.2.2 < x.2.1 i) ∧
      ∀ j, (I 2).a j x.2.2 ≤ x.2.1 2 → x.2.1 2 ≤ (I 2).b j x.2.2 →
        fderiv ℝ (T (retimeStep x.toAmbient)) (heightSpace 1 x.toAmbient) ≠ 0 := by
    intro x hb hF
    have h2 : x.2.1 2 = T (retimeStep x.toAmbient) (heightSpace 1 x.toAmbient) := sub_eq_zero.1 hF
    obtain ⟨h1, hav, hreg⟩ := hband (retimeStep x.toAmbient)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      (heightSpace 1 x.toAmbient) (lt_of_lt_of_eq (hb 2).1 h2) (h2.symm.trans_lt (hb 2).2)
    refine ⟨h1, fun i hi j => ?_, fun j ha hb' => hreg j (ha.trans_eq h2) (h2.symm.trans_le hb')⟩
    have he : ![heightSpace 1 x.toAmbient 1, heightSpace 1 x.toAmbient 0,
        T (retimeStep x.toAmbient) (heightSpace 1 x.toAmbient)] i = x.2.1 i := by
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    rw [← he]
    exact hav i hi j
  obtain ⟨σ, hσI, hσk, hσe⟩ := exists_heightFamilyEdge hT I (fun x hb hF => (hx x hb hF).1)
    (fun x hb hF i j h1 h2 => by
      by_cases hi : i = 2
      · subst hi
        by_contra h
        push Not at h
        refine (hx x hb hF).2.2 j h1 h2 (ContinuousLinearMap.ext fun u => by_contra fun hu => ?_)
        obtain ⟨i', hi', hne⟩ := h u hu
        obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
        exact hne rfl
      · rcases (hx x hb hF).2.1 i hi j with h | h
        · exact absurd h1 (not_le.2 h)
        · exact absurd h2 (not_le.2 h))
    e
  -- no points at the faces in the first two directions
  have hempty : ∀ (L : Fin 3 → SimplexCategory) (g : L ⟶ oneStepIndex) (i : Fin 3), (i : ℕ) < 2 →
      (∀ a b, (g i).toOrderHom a = (g i).toOrderHom b) →
      (((F.obj (1 : ℕ)).map g.op).app (op ⦋1⦌) σ).1.2 0 = ∅ := by
    refine fun L g i hi hg => hσe g fun x hb hF hb' => ?_
    have h' := hb' i
    change (I i).a ((g i).toOrderHom 0) _ < _ ∧ _ < (I i).b ((g i).toOrderHom (Fin.last _)) _ at h'
    rw [← hg 0 (Fin.last _)] at h'
    rcases (hx x hb hF).2.1 i (fun h => absurd hi (by simp [h])) ((g i).toOrderHom 0) with hh | hh
    · exact absurd h'.1 (not_lt.2 hh.le)
    · exact absurd h'.2 (not_lt.2 hh.le)
  let v : Fin 2 → Y _⦋0⦌ := fun k => Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op σ
  have hu : ∀ k, closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (v k) := fun k =>
    closedCells.hasUnitFaces_of_haveSameFaces 2 (n := 1) _ _ _ _
      (PBordStrGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 3)) E 3 2 (m := 1) _ (v k)
        fun L g i hi hg => by
          refine (congrArg (fun w => w.1.2 0) (ConcreteCategory.congr_hom
            (((F.obj (1 : ℕ)).map g.op).naturality
              (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op) σ)).trans ?_
          exact (congrArg (fun G => GraphInf.map (fun _ : Fin 1 => k) ⁻¹' G)
            (hempty L g i hi hg)).trans Set.preimage_empty)
  have hI : ∀ k, (v k).1.1 = fun i => (I i).spatial fun _ : Fin 1 => k := fun k =>
    congrArg (fun I' => fun i : Fin 3 => (I' i).spatial fun _ : Fin 1 => k) hσI
  have hJ : (v 0).1.1 = J := (hI 0).trans (funext fun i => IntSimplex.segment_spatial_zero _ _)
  have hJ' : (v 1).1.1 = J' := (hI 1).trans (funext fun i => IntSimplex.segment_spatial_one _ _)
  refine ⟨v 0, v 1, hJ, (hσk 0).trans ?_, hJ', (hσk 1).trans ?_, hu 0, hu 1,
    haveConjugateClasses_of_edge σ rfl rfl
      fun L g i hi hg => map_eq_map_unit_of_empty g σ (hempty L g i hi hg)⟩
  · rw [← hI 0, hJ]
    exact congrArg (fun t => heightGraphIn (T t) J e) Nat.cast_zero
  · rw [← hI 1, hJ']
    exact congrArg (fun t => heightGraphIn (T t) J' e) Nat.cast_one

end FusionFieldTheory.Normalisation

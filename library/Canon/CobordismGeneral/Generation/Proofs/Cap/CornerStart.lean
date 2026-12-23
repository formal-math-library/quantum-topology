import Canon.CobordismGeneral.Generation.Proofs.Cap.CornerPath
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair

/-!
# The start of the path lowering a corner

At time zero the path is the cube times the square of the corner in any map of models of births
with the framing by the first vector, the standard cubic and the intervals of the corner, as the
intervals of a pair over the cube.

## Main results

* `CobordismGeneral.Generation.cornerPath_start`.
* `CobordismGeneral.Generation.pairCubeGrid_cornerVertices`: the intervals of the corner.
* `CobordismGeneral.Generation.cornerPath_start_pairFamilies`: in the configuration of a pair of
  indices zero and one, at the framing by the first vector.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index corep insertParam vertexMap cornerVertices)
open CobordismLow.Sites (intervalReading pairProfile pairGrid cornerGrid cornerLo cornerHi)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {B : C(P, FramingSpace 1 (j + 2))}
  {D : MovingGrid P fun r ↦ (cubePairIndex j r).len} {μ : ℝ × P → ℝ}
  {X : Local.Diagram (j + 2)} {ρ : X ⟶ corep (Index.mk 1 (cubePairIndex j))}
  {hρ : ∀ {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ} (x : (X.obj c).obj l),
    IsBirthModel 1 (faceGrid (k := cubePairIndex j) D
      ((ρ.app c).app l x : Index.mk 1 (cubePairIndex j) ⟶ c)) μ
      (colour (k := cubePairIndex j) ((ρ.app c).app l x : Index.mk 1 (cubePairIndex j) ⟶ c))}
  {S : SSet.{0}} {Rd : DimensionOne.SimplexReading S P}

/-- **The path starts at the cube times the corner** of a map of models of births. -/
theorem cornerPath_start {s : S _⦋0⦌} {p : P} (hs : Rd.read s = ContinuousMap.const _ p)
    (hB : B p = cornerFraming j 0) (hμ : ∀ x, μ (x, p) = pairProfile 0 x)
    (hlo : ∀ r i, D.lo r (cubeBox j cornerVertices r i) p = (cornerCubeGrid j).lo r i 0)
    (hhi : ∀ r i, D.hi r (cubeBox j cornerVertices r i) p = (cornerCubeGrid j).hi r i 0)
    (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ X) (hc : c ≫ ρ = cornerCube j) :
    insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
        ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ cornerPath j =
      c ≫ insertParam X s ≫ birthMap B le_rfl (by omega) ρ hρ Rd := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  have e : ((ρ.app d).app l ((c.app d).app l z) : Index.mk 1 (cubePairIndex j) ⟶ d) =
      Local.faceHom (cubeBox j cornerVertices) (Function.Embedding.refl (Fin 1)) ≫ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hc d) l) z
  have h0 : ∀ x, intervalReading.read ((Δ[1] : SSet.{0}).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 0)) x = 0 :=
    fun x ↦ by
      rw [intervalReading.read_map]
      exact Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 0 _).trans (by simp))
  have hp : ∀ x, Rd.read (S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s) x = p := fun x ↦ by
    rw [Rd.read_map, hs]
    rfl
  refine IsProfileModel.family_congr (isProfileModel_corner z)
    (framingLabel (cornerFraming j)).continuous.continuousOn
    (intervalReading.read ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 0)))
    ((hρ ((c.app d).app l z)).isProfileModel_standardFrame B le_rfl (by omega))
    (framingLabel B).continuous.continuousOn
    (Rd.read (S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s))
    ?_ ?_ (fun u x ↦ ?_) fun u x _ ↦ ⟨rfl, ?_⟩
  · rw [e]
    exact (colour_faceHom_comp _ z).symm
  · refine funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun x ↦ ?_)
      (funext fun i ↦ funext fun x ↦ ?_)
    · refine (congrArg ((cornerCubeGrid j).lo r _) (h0 x)).trans ((hlo r _).symm.trans ?_)
      refine Eq.trans ?_ (congrArg (D.lo r _) (hp x)).symm
      rw [e]
      rfl
    · refine (congrArg ((cornerCubeGrid j).hi r _) (h0 x)).trans ((hhi r _).symm.trans ?_)
      refine Eq.trans ?_ (congrArg (D.hi r _) (hp x)).symm
      rw [e]
      rfl
  · have hr : timedRows B p = timedRows (cornerFraming j) 0 :=
      congrArg (fun F : FramingSpace 1 (j + 2) ↦ timedRow F.1) hB
    have hf : modelForm B (1 - 1) p = modelForm (cornerFraming j) (1 - 1) 0 :=
      congrArg (fun F : FramingSpace 1 (j + 2) ↦ modelBilin (1 - 1) F.1) hB
    refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      show profileTimes (timedRows B) _ _ (u, Rd.read _ x) _ =
        profileTimes (timedRows (cornerFraming j)) _ _ (u, intervalReading.read _ x) _
      simp only [profileTimes_last, foldProfile]
      rw [hp x, hμ, hr, hf]
      rw [h0 x]
      rfl
    | cast r =>
      show profileTimes (timedRows B) _ _ (u, Rd.read _ x) _ =
        profileTimes (timedRows (cornerFraming j)) _ _ (u, intervalReading.read _ x) _
      simp only [profileTimes_castSucc]
      rw [hp x, hr]
      rw [h0 x]
  · change framingLabel B (u, Rd.read _ x) =
      framingLabel (cornerFraming j) (u, intervalReading.read _ x)
    rw [hp x]
    rw [h0 x]
    funext i
    simp only [framingLabel, ContinuousMap.coe_mk, hB]

omit [T2Space P] in
/-- In an earlier direction a box extended by the cube has both intervals there. -/
theorem prefixGrid_cubeBox_lt {p : Fin 2 → SimplexCategory} (D : MovingGrid P fun r ↦ (p r).len)
    (v : ∀ r, Fin 2 ↪o Fin ((p r).len + 1)) :
    ∀ (j : ℕ) (r : Fin (j + 2)), (r : ℕ) < j → ∀ (x : Fin 2) (s : P),
      (prefixGrid D j).lo r (cubeBox j v r x) s = (![-9, 8] : Fin 2 → ℝ) x ∧
        (prefixGrid D j).hi r (cubeBox j v r x) s = (![-8, 9] : Fin 2 → ℝ) x := by
  intro j
  induction j with
  | zero => exact fun r h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro r h x s
    induction r using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact ih r (by simp at h; omega) x s

omit [T2Space P] in
/-- **The intervals of a pair over the cube along the corner** are those of the path at its
start. -/
theorem pairCubeGrid_cornerVertices (r : Fin (j + 2)) (i : Fin 2) (p : P) :
    (pairCubeGrid P j).lo r (cubeBox j cornerVertices r i) p = (cornerCubeGrid j).lo r i 0 ∧
      (pairCubeGrid P j).hi r (cubeBox j cornerVertices r i) p = (cornerCubeGrid j).hi r i 0 := by
  cases r using Fin.lastCases with
  | last =>
    obtain ⟨h, h'⟩ := prefixGrid_cubeBox_last (pairGrid P) cornerVertices j (Fin.last (j + 1))
      (1 : Fin 2) (by simp) i
    rw [pairCubeGrid, h, h', cornerCubeGrid_lo_last, cornerCubeGrid_hi_last]
    fin_cases i <;>
      simp [pairGrid, cornerGrid, cornerLo, cornerHi, Sites.Exchange.boxGrid, Local.boxVertices] <;>
      exact ⟨rfl, rfl⟩
  | cast r =>
    cases r using Fin.lastCases with
    | last =>
      obtain ⟨h, h'⟩ := prefixGrid_cubeBox_last (pairGrid P) cornerVertices j
        (Fin.last j).castSucc (0 : Fin 2) (by simp) i
      rw [pairCubeGrid, h, h', cornerCubeGrid_lo_castSucc_last, cornerCubeGrid_hi_castSucc_last]
      fin_cases i <;>
        simp [pairGrid, cornerGrid, cornerLo, cornerHi, Sites.Exchange.boxGrid,
          Local.boxVertices] <;> exact ⟨rfl, rfl⟩
    | cast r =>
      rw [cornerCubeGrid_lo_castSucc, cornerCubeGrid_hi_castSucc]
      exact prefixGrid_cubeBox_lt (pairGrid P) cornerVertices j _ r.isLt i p

/-- Of one vector nothing is taken away. -/
theorem orthLast_one {n : ℕ} (F : FramingSpace 1 n) : orthLast F = F :=
  Subtype.ext (funext fun l ↦ by
    obtain rfl : l = Fin.last 0 := Fin.ext (by simp)
    rw [orthLast_last, frameProjection_eq_zero_of_rows (funext fun i ↦ i.elim0), sub_zero])

/-- The vertex of the framing by the first vector is read as that framing. -/
theorem read_coordinateFraming :
    (Sites.singReading (FramingSpace 1 (j + 2))).read
        (Values.coordinateFraming (n := j + 2) (k := 1) (by omega)) =
      ContinuousMap.const _ (cornerFraming j 0) :=
  (congrArg _ (rfl : (Values.coordinateFraming (n := j + 2) (k := 1) (by omega)) =
    (TopCat.toSSetObj₀Equiv.symm (cornerFraming j 0) :
      (framingSimplices 1 (j + 2)) _⦋0⦌))).trans (ContinuousMap.ext fun x ↦ by
    obtain rfl : x = stdSimplex.vertex 0 := Subsingleton.elim (α := Canon.TopologicalSimplex 0) _ _
    exact (TopCat.toSSetObj₀Equiv_apply _).symm.trans (Equiv.apply_symm_apply _ _))

/-- **The path starts at the corner in the configuration of a pair of indices zero and one**, at
the framing by the first vector. -/
theorem cornerPath_start_pairFamilies
    (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ (Local.part (cubeRegion j)).toDiagram)
    (hc : c ≫ (Local.part (cubeRegion j)).ι = cornerCube j) :
    insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
        ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ cornerPath j =
      c ≫ insertParam (Local.part (cubeRegion j)).toDiagram
        (Values.coordinateFraming (n := j + 2) (k := 1) (by omega)) ≫
          pairFamilies j 0 (by omega) :=
  cornerPath_start read_coordinateFraming (orthLast_one _) (fun _ ↦ rfl)
    (fun r i ↦ (pairCubeGrid_cornerVertices r i _).1)
    (fun r i ↦ (pairCubeGrid_cornerVertices r i _).2) c hc

end CobordismGeneral.Generation

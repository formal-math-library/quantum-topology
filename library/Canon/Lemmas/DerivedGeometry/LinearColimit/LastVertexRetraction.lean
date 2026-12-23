import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramShape
import Canon.Lemmas.DerivedGeometry.LinearColimit.HomotopyRetraction
import Canon.Lemmas.DerivedGeometry.LinearColimit.LastVertexCone

/-!
# The complex of a diagram on a simplex retracts to the last vertex

The cone shows that the normalised complex of a diagram on `Δ[n]` contracts to the complex at the
last vertex, so that restriction of the maps out of it to the last vertex is a Moore equivalence.

* `DerivedGeometry.isMooreEquivalence_precompMap_lastVertex`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

variable {𝔄 : Type} [Category.{u} 𝔄] {k : Type u} [Field k] {n l : ℕ}

/-- The inclusion of the last vertex. -/
abbrev lastVertexIncl (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

theorem subsingleton_pointSimplices (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj d) :=
  ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)))⟩

/-- A point has no nondegenerate simplices of positive dimension. -/
theorem mem_degenerate_point (τ : (Δ[0] : SSet.{u}) _⦋l + 1⦌) :
    τ ∈ (Δ[0] : SSet.{u}).degenerate (l + 1) := by
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate, SSet.stdSimplex.mem_nonDegenerate_iff_mono,
    SimplexCategory.mono_iff_injective]
  intro h
  exact absurd (h (a₁ := 0) (a₂ := 1) (Subsingleton.elim (α := Fin 1) _ _)) (by simp)

/-- Vertices are left in. -/
theorem diagramSect_proj_zero {K : SSet.{u}} (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)
    (a : DiagramBasis p W (op ⦋0⦌) →₀ k) : diagramSect p W 0 (diagramProj p W 0 a) = a := by
  suffices h : diagramSect p W 0 ∘ₗ diagramProj p W 0 = LinearMap.id from LinearMap.congr_fun h a
  refine diagramChains_hom_ext p W fun σ v => ?_
  exact diagramSect_proj_incl p W (by simp [SSet.degenerate_zero]) v

variable (q : (Δ[n] : SSet.{u}) ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The elements moved to the last vertex. -/
def toLastVertex : (DiagramBasis q W (op ⦋0⦌) →₀ k) →ₗ[k] DiagramBasis q W (op ⦋0⦌) →₀ k :=
  diagramModuleMap q W (SimplexCategory.δ (0 : Fin 2)).op ∘ₗ diagramCone q W 0

/-- The pushforward of the elements at the last vertex. -/
abbrev lastVertexPush : (DiagramBasis (lastVertexIncl n ≫ q) W (op ⦋0⦌) →₀ k) →ₗ[k]
    DiagramBasis q W (op ⦋0⦌) →₀ k :=
  diagramPush q W (lastVertexIncl n) (op ⦋0⦌)

theorem exists_lastVertexPush_eq (a : DiagramBasis q W (op ⦋0⦌) →₀ k) :
    ∃ y, lastVertexPush q W y = toLastVertex q W a := by
  suffices h : LinearMap.range (toLastVertex q W) ≤ LinearMap.range (lastVertexPush q W) from
    h ⟨a, rfl⟩
  rintro _ ⟨b, rfl⟩
  induction b using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add b b' hb hb' => rw [map_add]; exact add_mem hb hb'
  | single i c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      ← diagramModuleIncl_basis q W i]
    refine Submodule.smul_mem _ _ ?_
    rw [toLastVertex, LinearMap.comp_apply, diagramCone_incl]
    let τ := (Δ[n] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op (coneSimplex i.1)
    obtain ⟨w, hw⟩ : ∃ w, diagramModuleMap q W (SimplexCategory.δ (0 : Fin 2)).op
        (liftLastFace q W (coneSimplex i.1) (map_lastFace_coneSimplex i.1)
          (Module.Free.chooseBasis k _ i.2)) =
          diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) w :=
      ⟨_, diagramModuleMap_incl q W (CategoryOfElements.homMk
        ((Δ[n] : SSet.{u}).elementsMk _ (coneSimplex i.1)) ((Δ[n] : SSet.{u}).elementsMk _ τ)
          (SimplexCategory.δ (0 : Fin 2)).op rfl) _⟩
    rw [hw]
    obtain ⟨σ, hσ⟩ : ∃ σ, (lastVertexIncl n).app (op ⦋0⦌) σ = τ := by
      refine ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))⟩
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      show Fin.last n = simplexVertex (coneSimplex i.1) 1
      rw [simplexVertex_coneSimplex]
      exact (Fin.snoc_last (α := fun _ => Fin (n + 1)) (Fin.last n) (simplexVertex i.1)).symm
    have key : ∀ σ' w, (lastVertexIncl n).app (op ⦋0⦌) σ = σ' →
        diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ σ') w ∈
          LinearMap.range (lastVertexPush q W) := by
      rintro _ w rfl
      exact ⟨_, diagramPush_incl q W (lastVertexIncl n) (op ⦋0⦌) σ w⟩
    exact key _ w hσ

theorem injective_lastVertexPush : Function.Injective (lastVertexPush q W) :=
  Finsupp.mapDomain_injective fun i j h => by
    obtain ⟨σ, b⟩ := i
    obtain ⟨τ, c⟩ := j
    obtain rfl : σ = τ := (subsingleton_pointSimplices _).elim _ _
    exact congrArg (Sigma.mk σ) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- A left inverse of the pushforward at the last vertex. -/
def lastVertexPull : (DiagramBasis q W (op ⦋0⦌) →₀ k) →ₗ[k]
    DiagramBasis (lastVertexIncl n ≫ q) W (op ⦋0⦌) →₀ k :=
  ((lastVertexPush q W).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_lastVertexPush q W))).choose

theorem lastVertexPull_push (y : DiagramBasis (lastVertexIncl n ≫ q) W (op ⦋0⦌) →₀ k) :
    lastVertexPull q W (lastVertexPush q W y) = y :=
  LinearMap.congr_fun ((lastVertexPush q W).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_lastVertexPush q W))).choose_spec y

theorem lastVertexPush_pull (a : DiagramBasis q W (op ⦋0⦌) →₀ k) :
    lastVertexPush q W (lastVertexPull q W (toLastVertex q W a)) = toLastVertex q W a := by
  obtain ⟨y, hy⟩ := exists_lastVertexPush_eq q W a
  rw [← hy, lastVertexPull_push]

/-- Elements at the last vertex stay. -/
theorem toLastVertex_push (y : DiagramBasis (lastVertexIncl n ≫ q) W (op ⦋0⦌) →₀ k) :
    toLastVertex q W (lastVertexPush q W y) = lastVertexPush q W y := by
  suffices h : toLastVertex q W ∘ₗ lastVertexPush q W = lastVertexPush q W from
    LinearMap.congr_fun h y
  refine diagramChains_hom_ext (lastVertexIncl n ≫ q) W fun σ v => ?_
  simp only [LinearMap.comp_apply]
  rw [diagramPush_incl]
  let τ := (lastVertexIncl n).app (op ⦋0⦌) σ
  let x := diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) v
  let s := (SimplexCategory.σ (0 : Fin 1)).op
  obtain ⟨w, hw⟩ : ∃ w, diagramModuleMap q W s x =
      diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ ((Δ[n] : SSet.{u}).map s τ)) w :=
    ⟨_, diagramModuleMap_incl q W (CategoryOfElements.homMk ((Δ[n] : SSet.{u}).elementsMk _ τ)
      ((Δ[n] : SSet.{u}).elementsMk _ ((Δ[n] : SSet.{u}).map s τ)) s rfl) v⟩
  have hP : diagramModuleMap q W (SimplexCategory.δ (Fin.last 1)).op
      (diagramModuleMap q W s x) = x := by
    rw [diagramModuleMap_diagramModuleMap, ← op_comp]
    refine (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => diagramModuleMap q W θ.op x)
      (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 1)))).trans ?_
    exact diagramModuleMap_id q W _ x
  have hc : diagramCone q W 0 x = diagramModuleMap q W s x := by
    conv_lhs => rw [← hP]
    rw [hw]
    refine diagramCone_lastFace q W ?_ w
    show simplexVertex τ ((SimplexCategory.σ (0 : Fin 1)).toOrderHom (Fin.last 1)) = _
    rfl
  show diagramModuleMap q W (SimplexCategory.δ (0 : Fin 2)).op (diagramCone q W 0 x) = x
  rw [hc, diagramModuleMap_diagramModuleMap, ← op_comp]
  refine (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => diagramModuleMap q W θ.op x)
    (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1)))).trans ?_
  exact diagramModuleMap_id q W _ x

/-- Boundaries go to zero at the last vertex. -/
theorem toLastVertex_diagramD (a : DiagramBasis q W (op ⦋1⦌) →₀ k) :
    toLastVertex q W (diagramD q W 0 a) = 0 := by
  have h : ∀ j : Fin 2, toLastVertex q W (diagramModuleMap q W (SimplexCategory.δ j).op a) =
      diagramModuleMap q W ((SimplexCategory.δ j.castSucc).op ≫ (SimplexCategory.δ (0 : Fin 2)).op)
        (diagramCone q W 1 a) := fun j =>
    (congrArg (diagramModuleMap q W _) (face_diagramCone q W j a).symm).trans
      (diagramModuleMap_diagramModuleMap q W _ _ _)
  rw [diagramD_apply, map_sum, Fin.sum_univ_two, map_zsmul, map_zsmul, h, h, ← op_comp, ← op_comp]
  have e : (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 2).castSucc) =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 2).castSucc :=
    SimplexCategory.δ_comp_δ_self (i := (0 : Fin 2))
  rw [e]
  simp

/-- The cone on the nondegenerate simplices. -/
def cellCone (l : ℕ) :
    (DiagramModuleCell q W l →₀ k) →ₗ[k] DiagramModuleCell q W (l + 1) →₀ k :=
  diagramProj q W (l + 1) ∘ₗ diagramCone q W l ∘ₗ diagramSect q W l

theorem diagramProj_sect (l : ℕ) (z : DiagramModuleCell q W l →₀ k) :
    diagramProj q W l (diagramSect q W l z) = z :=
  LinearMap.congr_fun (diagramProj_diagramSect q W l) z

theorem diagramCellD_cellCone_zero (z : DiagramModuleCell q W 0 →₀ k) :
    diagramCellD q W 0 (cellCone q W 0 z) =
      diagramProj q W 0 (toLastVertex q W (diagramSect q W 0 z)) - z := by
  refine (diagramCellD_proj q W _).trans ?_
  rw [LinearMap.comp_apply, diagramD_apply, map_sum, Fin.sum_univ_two, map_zsmul, map_zsmul]
  rw [show diagramModuleMap q W (SimplexCategory.δ (1 : Fin 2)).op
    (diagramCone q W 0 (diagramSect q W 0 z)) = diagramSect q W 0 z from
      lastFace_diagramCone q W _, diagramProj_sect]
  simp [toLastVertex, sub_eq_add_neg]

theorem diagramCellD_cellCone (z : DiagramModuleCell q W (l + 1) →₀ k) :
    diagramCellD q W (l + 1) (cellCone q W (l + 1) z) =
      cellCone q W l (diagramCellD q W l z) + (-1 : ℤ) ^ l • z := by
  refine (diagramCellD_proj q W _).trans ?_
  rw [LinearMap.comp_apply, diagramD_apply, Fin.sum_univ_castSucc, map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [cellCone, diagramCellD, LinearMap.comp_apply]
    rw [diagramProj_diagramCone, diagramD_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, face_diagramCone, Fin.val_castSucc]
  · rw [map_zsmul, lastFace_diagramCone, diagramProj_sect, Fin.val_last]
    rw [pow_add]
    simp

/-- The value of the contraction at a generator. -/
def coneValue (i : DiagramGenerator q W) : DiagramGenerator q W →₀ k :=
  (-1 : ℤ) ^ (i.1 + 1) •
    Finsupp.mapDomain (diagramGenerator q W (i.1 + 1)) (cellCone q W i.1 (Finsupp.single i.2 1))

/-- The contraction of the complex. -/
def coneHomotopy :
    (diagramComplex q W).toDGModule.carrier →+ (diagramComplex q W).toDGModule.carrier :=
  show (DiagramGenerator q W →₀ k) →+ (DiagramGenerator q W →₀ k) from
    (Finsupp.linearCombination k (coneValue q W)).toAddMonoidHom

theorem coneHomotopy_incl (z : DiagramModuleCell q W l →₀ k) :
    coneHomotopy q W (diagramComplexIncl q W l z) =
      (-1 : ℤ) ^ (l + 1) • diagramComplexIncl q W (l + 1) (cellCone q W l z) := by
  have h : Finsupp.linearCombination k (coneValue q W) ∘ₗ
      Finsupp.lmapDomain k k (diagramGenerator q W l) =
        (-1 : ℤ) ^ (l + 1) •
          (Finsupp.lmapDomain k k (diagramGenerator q W (l + 1)) ∘ₗ cellCone q W l) :=
    Finsupp.lhom_ext' fun i => LinearMap.ext_ring <| by
      show Finsupp.linearCombination k (coneValue q W)
        (Finsupp.mapDomain (diagramGenerator q W l) (Finsupp.single i 1)) = _
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
      rfl
  exact LinearMap.congr_fun h z

theorem single_eq_incl (l : ℕ) (c : DiagramModuleCell q W l) (a : k) :
    (Finsupp.single (diagramGenerator q W l c) a : DiagramGenerator q W →₀ k) =
      diagramComplexIncl q W l (Finsupp.single c a) :=
  Finsupp.mapDomain_single.symm

theorem coneHomotopy_mem :
    coneHomotopy q W ∈ DGModule.gradedHom (diagramComplex q W).toDGModule
      (diagramComplex q W).toDGModule 1 := by
  refine ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩
  · let x' : DiagramGenerator q W →₀ k := x
    have hs : x = (∑ i ∈ x'.support, Finsupp.single i (x' i) : DiagramGenerator q W →₀ k) :=
      x'.sum_single.symm
    rw [hs]
    refine Eq.subst (motive := fun y => y ∈ _) (map_sum (coneHomotopy q W) _ _).symm
      (sum_mem fun i hi => ?_)
    have hne := Finsupp.mem_support_iff.1 hi
    obtain ⟨l, c⟩ := i
    have hm : m - (l : ℤ) = 0 := by
      by_contra h
      exact hne (eq_zero_of_mem_groundDeg k h (hx ⟨l, c⟩))
    obtain rfl : m = (l : ℤ) := by omega
    rw [single_eq_incl, coneHomotopy_incl]
    refine zsmul_mem ?_ _
    have h := diagramComplexIncl_mem q W (l + 1) (cellCone q W l (Finsupp.single c (x' ⟨l, c⟩)))
    push_cast at h
    exact h
  · rcases eq_or_ne e 0 with rfl | he
    · rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      exact map_smul (Finsupp.linearCombination k (coneValue q W)) (show k from a) _
    · obtain rfl : a = (0 : k) := eq_zero_of_mem_groundDeg k he ha
      refine Eq.trans ?_ (smul_zero (A := (diagramComplex q W).toDGModule.carrier) _).symm |>.trans
        (congrArg _ (zero_smul k (show DiagramGenerator q W →₀ k from coneHomotopy q W x)).symm)
      exact (congrArg (coneHomotopy q W)
        (zero_smul k (show DiagramGenerator q W →₀ k from x))).trans (map_zero _)

/-- The retraction on the nondegenerate simplices. -/
def cellRetraction (l : ℕ) :
    (DiagramModuleCell q W l →₀ k) →ₗ[k] DiagramModuleCell (lastVertexIncl n ≫ q) W l →₀ k :=
  match l with
  | 0 => diagramProj (lastVertexIncl n ≫ q) W 0 ∘ₗ lastVertexPull q W ∘ₗ toLastVertex q W ∘ₗ
      diagramSect q W 0
  | _ + 1 => 0

theorem cellRetraction_diagramCellD (z : DiagramModuleCell q W (l + 1) →₀ k) :
    cellRetraction q W l (diagramCellD q W l z) = 0 := by
  cases l with
  | zero =>
    show diagramProj _ W 0 (lastVertexPull q W (toLastVertex q W
      (diagramSect q W 0 (diagramProj q W 0 _)))) = 0
    rw [diagramSect_proj_zero, LinearMap.comp_apply, toLastVertex_diagramD, map_zero, map_zero]
  | succ l => rfl

/-- The retraction to the last vertex. -/
def lastVertexRetraction :
    (diagramComplex q W).toDGModule ⟶ (diagramComplex (lastVertexIncl n ≫ q) W).toDGModule :=
  (diagramComplex q W).lift
    (fun i => diagramComplexIncl _ W i.1 (cellRetraction q W i.1 (Finsupp.single i.2 1)))
    (fun i => diagramComplexIncl_mem _ W i.1 _)
    (by
      rintro ⟨l, i⟩
      cases l with
      | zero =>
        refine (d_diagramComplexIncl_zero _ W _).trans (Eq.symm ?_)
        exact map_zero _
      | succ l =>
        refine (d_diagramComplexIncl _ W _).trans (Eq.symm ?_)
        refine (extend_diagramComplexIncl _ W q (cellRetraction q W) _).trans ?_
        rw [cellRetraction_diagramCellD]
        exact congrArg _ (map_zero _).symm)

theorem lastVertexRetraction_incl (z : DiagramModuleCell q W l →₀ k) :
    (lastVertexRetraction q W).toLinearMap (diagramComplexIncl q W l z) =
      diagramComplexIncl _ W l (cellRetraction q W l z) :=
  extend_diagramComplexIncl _ W q (cellRetraction q W) z

theorem diagramComplexMap_lastVertexRetraction :
    diagramComplexMap q W (lastVertexIncl n) ≫ lastVertexRetraction q W = 𝟙 _ := by
  refine SemifreeModule.hom_ext (M := diagramComplex (lastVertexIncl n ≫ q) W) fun i => ?_
  obtain ⟨l, c⟩ := i
  cases l with
  | succ l => exact absurd (mem_degenerate_point c.1.1) c.2
  | zero =>
    refine (congrArg (lastVertexRetraction q W).toLinearMap
      (diagramComplexMap_gen q W _ ⟨0, c⟩)).trans ?_
    rw [lastVertexRetraction_incl]
    show diagramComplexIncl _ W 0 (diagramProj _ W 0 (lastVertexPull q W (toLastVertex q W
      (diagramSect q W 0 (diagramProj q W 0 (lastVertexPush q W _)))))) = _
    rw [diagramSect_proj_zero, toLastVertex_push, lastVertexPull_push]
    exact (congrArg (diagramComplexIncl _ W 0)
      (LinearMap.congr_fun (diagramProj_diagramSect _ W 0) _)).trans
        Finsupp.mapDomain_single

theorem homD_coneHomotopy (x : (diagramComplex q W).toDGModule.carrier) :
    DGModule.homD (diagramComplex q W).toDGModule (diagramComplex q W).toDGModule 1
        (coneHomotopy q W) x =
      x - (diagramComplexMap q W (lastVertexIncl n)).toLinearMap
        ((lastVertexRetraction q W).toLinearMap x) := by
  let F := DGModule.homD (diagramComplex q W).toDGModule (diagramComplex q W).toDGModule 1
    (coneHomotopy q W)
  suffices h : F = AddMonoidHom.id _ -
      ((diagramComplexMap q W (lastVertexIncl n)).toLinearMap.toAddMonoidHom.comp
        (lastVertexRetraction q W).toLinearMap.toAddMonoidHom) from DFunLike.congr_fun h x
  refine Finsupp.addHom_ext fun i a => ?_
  obtain ⟨l, c⟩ := i
  have e := single_eq_incl q W l c a
  refine (congrArg F e).trans (Eq.trans ?_ (congrArg _ e).symm)
  generalize Finsupp.single c a = z
  show DGModule.homD _ _ 1 (coneHomotopy q W) _ = diagramComplexIncl q W l z -
    (diagramComplexMap q W (lastVertexIncl n)).toLinearMap
      ((lastVertexRetraction q W).toLinearMap (diagramComplexIncl q W l z))
  rw [DGModule.homD_apply, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
    sub_neg_eq_add, coneHomotopy_incl, map_zsmul, d_diagramComplexIncl, lastVertexRetraction_incl,
    diagramComplexMap_incl]
  cases l with
  | zero =>
    rw [d_diagramComplexIncl_zero, map_zero, add_zero, diagramCellD_cellCone_zero]
    have hr : diagramCellPush q W (lastVertexIncl n) 0 (cellRetraction q W 0 z) =
        diagramProj q W 0 (toLastVertex q W (diagramSect q W 0 z)) :=
      (diagramCellPush_proj q W _ _).trans (congrArg _ (lastVertexPush_pull q W _))
    rw [hr, map_sub]
    simp
  | succ l =>
    rw [d_diagramComplexIncl, coneHomotopy_incl, diagramCellD_cellCone, map_add, map_zsmul,
      show cellRetraction q W (l + 1) z = 0 from rfl, map_zero, map_zero, sub_zero, smul_add,
      smul_smul, ← pow_add, pow_succ, pow_succ]
    rw [show (-1 : ℤ) ^ (l + 1 + 1 + l) = 1 from Even.neg_one_pow ⟨l + 1, by omega⟩, one_smul]
    simp

variable (T : SemifreeModule (groundAlgebra k).obj)

/-- Restriction of the maps out of the complex of a diagram on a simplex to its last vertex is a
Moore equivalence. -/
theorem isMooreEquivalence_precompMap_lastVertex :
    IsMooreEquivalence (DGModule.precompMap (diagramComplexMap q W (lastVertexIncl n)) T) :=
  DGModule.isMooreEquivalence_precompMap _ (lastVertexRetraction q W)
    (diagramComplexMap_lastVertexRetraction q W) (coneHomotopy_mem q W) (homD_coneHomotopy q W)

end DerivedGeometry

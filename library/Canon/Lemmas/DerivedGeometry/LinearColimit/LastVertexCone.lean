import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramComplex
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The cone on the elements over a simplex

For a diagram on `Δ[n]` an element over a simplex extends uniquely to the simplex with the last
vertex appended, since this does not move the first vertex. The cone so defined is a contraction
of the elements to those over the last vertex.

* `DerivedGeometry.diagramCone`, with `DerivedGeometry.lastFace_diagramCone`,
  `DerivedGeometry.face_diagramCone` and `DerivedGeometry.diagramProj_diagramCone`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

variable {𝔄 : Type} [Category.{u} 𝔄] {k : Type u} [Field k]

/-- Operators on the elements compose. -/
theorem diagramModuleMap_diagramModuleMap {K : SSet.{u}} (p : K ⟶ nerve 𝔄)
    (W : 𝔄 ⥤ ModuleCat.{u} k) {d e e' : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (θ' : e ⟶ e')
    (a : DiagramBasis p W d →₀ k) :
    diagramModuleMap p W θ' (diagramModuleMap p W θ a) = diagramModuleMap p W (θ ≫ θ') a :=
  (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom ((diagramModuleChains p W).map_comp θ θ')) a).symm

/-- The identity operator fixes the elements. -/
theorem diagramModuleMap_id {K : SSet.{u}} (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)
    (d : SimplexCategoryᵒᵖ) (a : DiagramBasis p W d →₀ k) : diagramModuleMap p W (𝟙 d) a = a :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((diagramModuleChains p W).map_id d)) a

variable {n l : ℕ}

/-- The vertices of a simplex of `Δ[n]`. -/
abbrev simplexVertex (τ : (Δ[n] : SSet.{u}) _⦋l⦌) (i : Fin (l + 1)) : Fin (n + 1) :=
  (SSet.stdSimplex.objEquiv τ).toOrderHom i

/-- A simplex with the last vertex appended. -/
def coneSimplex (τ : (Δ[n] : SSet.{u}) _⦋l⦌) : (Δ[n] : SSet.{u}) _⦋l + 1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨Fin.snoc (simplexVertex τ) (Fin.last n), fun i j hij => by
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact Fin.le_last _
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact (SSet.stdSimplex.objEquiv τ).toOrderHom.monotone
            (Fin.castSucc_le_castSucc_iff.1 hij)⟩)

theorem simplexVertex_coneSimplex (τ : (Δ[n] : SSet.{u}) _⦋l⦌) (i : Fin (l + 2)) :
    simplexVertex (coneSimplex τ) i =
      (Fin.snoc (simplexVertex τ) (Fin.last n) : Fin (l + 2) → _) i := by
  rw [simplexVertex, coneSimplex, Equiv.apply_symm_apply]
  rfl

/-- The last face of a cone is the simplex. -/
theorem map_lastFace_coneSimplex (τ : (Δ[n] : SSet.{u}) _⦋l⦌) :
    (Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op (coneSimplex τ) = τ := by
  refine SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
  show simplexVertex (coneSimplex τ) ((Fin.last (l + 1)).succAbove i) = _
  rw [simplexVertex_coneSimplex, Fin.succAbove_last]
  exact Fin.snoc_castSucc _ _ _

/-- A simplex ending at the last vertex is the cone on its last face. -/
theorem coneSimplex_map_lastFace {τ : (Δ[n] : SSet.{u}) _⦋l + 1⦌}
    (h : simplexVertex τ (Fin.last (l + 1)) = Fin.last n) :
    coneSimplex ((Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op τ) = τ := by
  refine SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
  show simplexVertex (coneSimplex _) i = simplexVertex τ i
  rw [simplexVertex_coneSimplex]
  cases i using Fin.lastCases with
  | last => exact (Fin.snoc_last _ _).trans h.symm
  | cast i =>
    refine (Fin.snoc_castSucc _ _ _).trans ?_
    show simplexVertex τ ((Fin.last (l + 1)).succAbove i) = _
    rw [Fin.succAbove_last]

/-- The cone on a degenerate simplex is degenerate. -/
theorem coneSimplex_mem_degenerate {τ : (Δ[n] : SSet.{u}) _⦋l⦌}
    (h : τ ∈ (Δ[n] : SSet.{u}).degenerate l) :
    coneSimplex τ ∈ (Δ[n] : SSet.{u}).degenerate (l + 1) := by
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate, SSet.stdSimplex.mem_nonDegenerate_iff_mono,
    SimplexCategory.mono_iff_injective] at h ⊢
  refine fun hinj => h fun i j hij => Fin.castSucc_injective _ (hinj ?_)
  show simplexVertex (coneSimplex τ) i.castSucc = simplexVertex (coneSimplex τ) j.castSucc
  rw [simplexVertex_coneSimplex, simplexVertex_coneSimplex]
  simpa only [Fin.snoc_castSucc] using hij

variable (q : (Δ[n] : SSet.{u}) ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The map of modules to the last face. -/
abbrev lastFaceMap (y : (Δ[n] : SSet.{u}) _⦋l + 1⦌) {τ : (Δ[n] : SSet.{u}) _⦋l⦌}
    (h : (Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op y = τ) :=
  (firstModules q W).map (CategoryOfElements.homMk ((Δ[n] : SSet.{u}).elementsMk _ y)
    ((Δ[n] : SSet.{u}).elementsMk _ τ) (SimplexCategory.δ (Fin.last (l + 1))).op h)

theorem isIso_lastFaceMap (y : (Δ[n] : SSet.{u}) _⦋l + 1⦌) {τ : (Δ[n] : SSet.{u}) _⦋l⦌}
    (h : (Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op y = τ) :
    IsIso (lastFaceMap q W y h) := by
  have h₀ := isIso_firstVertexMap q (CategoryOfElements.homMk ((Δ[n] : SSet.{u}).elementsMk _ y)
    ((Δ[n] : SSet.{u}).elementsMk _ τ) (SimplexCategory.δ (Fin.last (l + 1))).op h)
    (show (Fin.last (l + 1)).succAbove 0 = 0 by rw [Fin.succAbove_last]; rfl)
  exact Functor.map_isIso W _

/-- The elements over `y` with a given last face. -/
def liftLastFace (y : (Δ[n] : SSet.{u}) _⦋l + 1⦌) {τ : (Δ[n] : SSet.{u}) _⦋l⦌}
    (h : (Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op y = τ) :
    (firstModules q W).obj ((Δ[n] : SSet.{u}).elementsMk _ τ) →ₗ[k]
      DiagramBasis q W (op ⦋l + 1⦌) →₀ k :=
  have := isIso_lastFaceMap q W y h
  diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ y) ∘ₗ (inv (lastFaceMap q W y h)).hom

/-- The cone on the elements. -/
def diagramCone (l : ℕ) :
    (DiagramBasis q W (op ⦋l⦌) →₀ k) →ₗ[k] DiagramBasis q W (op ⦋l + 1⦌) →₀ k :=
  Finsupp.linearCombination k fun b => liftLastFace q W (coneSimplex b.1)
    (map_lastFace_coneSimplex b.1) (Module.Free.chooseBasis k _ b.2)

theorem diagramCone_incl (τ : (Δ[n] : SSet.{u}) _⦋l⦌)
    (v : (firstModules q W).obj ((Δ[n] : SSet.{u}).elementsMk _ τ)) :
    diagramCone q W l (diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) v) =
      liftLastFace q W (coneSimplex τ) (map_lastFace_coneSimplex τ) v := by
  suffices h : diagramCone q W l ∘ₗ diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) =
      liftLastFace q W (coneSimplex τ) (map_lastFace_coneSimplex τ) from LinearMap.congr_fun h v
  refine (Module.Free.chooseBasis k _).ext fun b => ?_
  refine (congrArg (diagramCone q W l)
    (diagramModuleIncl_basis q W (d := op ⦋l⦌) ⟨τ, b⟩)).trans ?_
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- The last face of the cone is the element. -/
theorem lastFace_diagramCone (a : DiagramBasis q W (op ⦋l⦌) →₀ k) :
    diagramModuleMap q W (SimplexCategory.δ (Fin.last (l + 1))).op (diagramCone q W l a) = a := by
  suffices h : diagramModuleMap q W (SimplexCategory.δ (Fin.last (l + 1))).op ∘ₗ
      diagramCone q W l = LinearMap.id from LinearMap.congr_fun h a
  refine diagramChains_hom_ext q W fun τ v => ?_
  refine (congrArg (diagramModuleMap q W _) (diagramCone_incl q W τ v)).trans ?_
  refine (diagramModuleMap_incl q W (CategoryOfElements.homMk
    ((Δ[n] : SSet.{u}).elementsMk _ (coneSimplex τ)) ((Δ[n] : SSet.{u}).elementsMk _ τ)
      (SimplexCategory.δ (Fin.last (l + 1))).op (map_lastFace_coneSimplex τ)) _).trans ?_
  have := isIso_lastFaceMap q W (coneSimplex τ) (map_lastFace_coneSimplex τ)
  exact congrArg (diagramModuleIncl q W _) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (IsIso.inv_hom_id (lastFaceMap q W (coneSimplex τ) (map_lastFace_coneSimplex τ)))) v)

/-- An element over a simplex ending at the last vertex is the cone on its last face. -/
theorem diagramCone_lastFace {τ : (Δ[n] : SSet.{u}) _⦋l + 1⦌}
    (h : simplexVertex τ (Fin.last (l + 1)) = Fin.last n)
    (v : (firstModules q W).obj ((Δ[n] : SSet.{u}).elementsMk _ τ)) :
    diagramCone q W l (diagramModuleMap q W (SimplexCategory.δ (Fin.last (l + 1))).op
        (diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) v)) =
      diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) v := by
  refine (congrArg (diagramCone q W l) (diagramModuleMap_incl q W (CategoryOfElements.homMk
    ((Δ[n] : SSet.{u}).elementsMk _ τ) ((Δ[n] : SSet.{u}).elementsMk _
      ((Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op τ))
      (SimplexCategory.δ (Fin.last (l + 1))).op rfl) v)).trans ?_
  refine (diagramCone_incl q W _ _).trans ?_
  have key : ∀ y, y = τ →
    ∀ (hy : (Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op y =
      (Δ[n] : SSet.{u}).map (SimplexCategory.δ (Fin.last (l + 1))).op τ),
      liftLastFace q W y hy ((lastFaceMap q W τ rfl).hom v) =
        diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) v := by
    rintro _ rfl hy
    have := isIso_lastFaceMap q W _ hy
    exact congrArg (diagramModuleIncl q W _) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (IsIso.hom_inv_id (lastFaceMap q W _ hy))) v)
  exact key _ (coneSimplex_map_lastFace h) _

/-- An operator keeping the last vertex carries cones to cones. -/
theorem map_diagramCone {m : ℕ} (θ : ⦋m + 1⦌ ⟶ ⦋l + 1⦌)
    (hθ : θ.toOrderHom (Fin.last (m + 1)) = Fin.last (l + 1))
    (a : DiagramBasis q W (op ⦋l⦌) →₀ k) :
    diagramModuleMap q W θ.op (diagramCone q W l a) =
      diagramCone q W m (diagramModuleMap q W (SimplexCategory.δ (Fin.last (m + 1))).op
        (diagramModuleMap q W θ.op (diagramCone q W l a))) := by
  suffices h : diagramModuleMap q W θ.op ∘ₗ diagramCone q W l =
      diagramCone q W m ∘ₗ diagramModuleMap q W (SimplexCategory.δ (Fin.last (m + 1))).op ∘ₗ
        diagramModuleMap q W θ.op ∘ₗ diagramCone q W l from LinearMap.congr_fun h a
  refine diagramChains_hom_ext q W fun τ v => ?_
  simp only [LinearMap.comp_apply]
  obtain ⟨w, hw⟩ : ∃ w, diagramModuleMap q W θ.op (diagramCone q W l
      (diagramModuleIncl q W ((Δ[n] : SSet.{u}).elementsMk _ τ) v)) =
        diagramModuleIncl q W
          ((Δ[n] : SSet.{u}).elementsMk _ ((Δ[n] : SSet.{u}).map θ.op (coneSimplex τ))) w :=
    ⟨_, (congrArg (diagramModuleMap q W θ.op) (diagramCone_incl q W τ v)).trans
      (diagramModuleMap_incl q W (CategoryOfElements.homMk
        ((Δ[n] : SSet.{u}).elementsMk _ (coneSimplex τ))
        ((Δ[n] : SSet.{u}).elementsMk _ ((Δ[n] : SSet.{u}).map θ.op (coneSimplex τ))) θ.op rfl) _)⟩
  rw [hw]
  refine (diagramCone_lastFace q W ?_ w).symm
  show simplexVertex (coneSimplex τ) (θ.toOrderHom (Fin.last (m + 1))) = _
  rw [simplexVertex_coneSimplex, hθ]
  exact Fin.snoc_last _ _

/-- The faces before the last of a cone are the cones on the faces. -/
theorem face_diagramCone (i : Fin (l + 2)) (a : DiagramBasis q W (op ⦋l + 1⦌) →₀ k) :
    diagramModuleMap q W (SimplexCategory.δ i.castSucc).op (diagramCone q W (l + 1) a) =
      diagramCone q W l (diagramModuleMap q W (SimplexCategory.δ i).op a) := by
  refine (map_diagramCone q W (SimplexCategory.δ i.castSucc) ?_ a).trans
    (congrArg (diagramCone q W l) ?_)
  · exact (Fin.succAbove_of_le_castSucc _ _
      (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))).trans (Fin.succ_last (l + 1))
  rw [diagramModuleMap_diagramModuleMap, ← op_comp,
    ← SimplexCategory.δ_comp_δ (Fin.le_last i), op_comp, ← diagramModuleMap_diagramModuleMap,
    Fin.succ_last, lastFace_diagramCone]

/-- Cones on degenerate elements are left out. -/
theorem diagramProj_diagramCone (a : DiagramBasis q W (op ⦋l⦌) →₀ k) :
    diagramProj q W (l + 1) (diagramCone q W l (diagramSect q W l (diagramProj q W l a))) =
      diagramProj q W (l + 1) (diagramCone q W l a) := by
  suffices h : diagramProj q W (l + 1) ∘ₗ diagramCone q W l ∘ₗ diagramSect q W l ∘ₗ
      diagramProj q W l = diagramProj q W (l + 1) ∘ₗ diagramCone q W l from LinearMap.congr_fun h a
  refine diagramChains_hom_ext q W fun τ v => ?_
  simp only [LinearMap.comp_apply]
  by_cases h : τ ∈ (Δ[n] : SSet.{u}).degenerate l
  · rw [diagramProj_incl_eq_zero q W h, map_zero, map_zero, map_zero]
    refine Eq.symm ((congrArg (diagramProj q W (l + 1)) (diagramCone_incl q W τ v)).trans ?_)
    exact diagramProj_incl_eq_zero q W (coneSimplex_mem_degenerate h) _
  · rw [diagramSect_proj_incl q W h]

end DerivedGeometry

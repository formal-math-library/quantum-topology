import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Pairing

/-!
# The 1-morphisms of a point of a symmetric monoidal complete 2-fold Segal space

Every point of a level over `⟨m⟩` has 1-morphisms of the underlying space, one for each morphism
`⟨m⟩ ⟶ ⟨1⟩` and each edge of the level. When the components of a 1-morphism over `⟨m⟩` are
adjointable, so are all its images, as adjointable morphisms are closed under products and units.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.edgeImage`, `HasAdjointableEdges`
* `isCompleteSegalSpace_cells_row`: the rows of the cells are complete.
* `isWeakEquivalence_lift_segalMorphism`: the cells over two labels are pairs of cells over one.
* `isAdjointable_edgeImage_of_segalMorphism`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory

namespace CobordismLow.DimensionTwo.DualPart

/-- The index of the cells at a pair of simplices. -/
abbrev cellIndex (a b : ℕ) : Fin 2 → SimplexCategory :=
  (cellIndexFunctor 1 2).obj (⦋a⦌, ⦋b⦌)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}

/-- The 1-morphisms of the underlying space. -/
abbrev Edges (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) : Type u :=
  levelPoint ((C.obj (1 : ℕ)).cells 1) 1

/-- The 1-morphism of a point of a level along an edge of the level and a morphism to `⟨1⟩`. -/
def edgeImage {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 2 → SimplexCategory}
    (v : cellIndex 1 0 ⟶ K) (z : ((C.obj m).obj (op K)) _⦋0⦌) : Edges C :=
  ((C.map g).app (op (cellIndex 1 0))).app (op ⦋0⦌) (((C.obj m).map v.op).app (op ⦋0⦌) z)

/-- All the 1-morphisms of a point of a level are adjointable. -/
def HasAdjointableEdges (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) (m : SegalGamma)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) (z : ((C.obj m).obj K) _⦋0⦌) : Prop :=
  ∀ (g : m ⟶ (1 : ℕ)) (v : cellIndex 1 0 ⟶ K.unop),
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) (edgeImage g v z)

/-- The 1-morphisms only depend on the path component. -/
theorem π₀_edgeImage_congr {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K : Fin 2 → SimplexCategory}
    (v : cellIndex 1 0 ⟶ K) {z w : ((C.obj m).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk w) :
    SSet.π₀.mk (edgeImage g v z) = SSet.π₀.mk (edgeImage g v w) :=
  π₀_mk_app_eq ((C.map g).app _) (π₀_mk_app_eq ((C.obj m).map v.op) h)

/-- The 1-morphisms of a restriction are 1-morphisms of the point. -/
theorem edgeImage_map {m : SegalGamma} (g : m ⟶ (1 : ℕ)) {K K' : Fin 2 → SimplexCategory}
    (v : cellIndex 1 0 ⟶ K') (f : K' ⟶ K) (z : ((C.obj m).obj (op K)) _⦋0⦌) :
    edgeImage g v (((C.obj m).map f.op).app (op ⦋0⦌) z) = edgeImage g (v ≫ f) z := by
  simp only [edgeImage, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
  rfl

/-- The 1-morphisms of an image are 1-morphisms of the point. -/
theorem edgeImage_gammaMap {m m' : SegalGamma} (h : m ⟶ m') (g : m' ⟶ (1 : ℕ))
    {K : Fin 2 → SimplexCategory} (v : cellIndex 1 0 ⟶ K) (z : ((C.obj m).obj (op K)) _⦋0⦌) :
    edgeImage g v (((C.map h).app (op K)).app (op ⦋0⦌) z) = edgeImage (h ≫ g) v z := by
  rw [edgeImage, edgeImage, Functor.map_comp]
  exact congrArg (((C.map g).app (op (cellIndex 1 0))).app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) z) ((C.map h).naturality v.op)).symm

variable (hC : IsSymmetricMonoidalComplete C) (m : SegalGamma)

include hC in
/-- The levels are Kan complexes. -/
theorem kanComplex_obj (K : (Fin 2 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((C.obj m).obj K) :=
  (hC.2 m).2.1 K.unop

include hC in
/-- The rows of the cells are Segal spaces. -/
theorem isSegalSpace_cells_row (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (((C.obj m).cells 1).obj a) :=
  (hC.2 m).1.1.isSegalSpace_cells_row (by decide) a

include hC in
/-- The columns of the cells are Segal spaces. -/
theorem isSegalSpace_cells_column (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((C.obj m).cells 1 ⋙ (evaluation _ _).obj b) :=
  (hC.2 m).1.1.isSegalSpace_cells_column one_pos (by decide) b

include hC in
/-- The rows of the cells are complete. -/
theorem isCompleteSegalSpace_cells_row (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace (((C.obj m).cells 1).obj a) := by
  have h : IsCompleteSegalSpace
      ((Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor 1 2).op ⋙ C.obj m) := by
    rw [sectR_comp_cellIndexFunctor (by decide : 1 < 2) a.unop]
    have := (hC.2 m).2.2 ⟨1, by decide⟩ ((cellIndexFunctor 1 2).obj (a.unop, ⦋0⦌))
    rwa [show zeroAfter (⟨1, by decide⟩ : Fin 2) ((cellIndexFunctor 1 2).obj (a.unop, ⦋0⦌)) =
      (cellIndexFunctor 1 2).obj (a.unop, ⦋0⦌) from funext fun j => if_neg (by
        have := j.isLt
        simp only [Fin.lt_def, not_lt]
        omega)] at this
  exact h

include hC in
/-- The levels over `⟨0⟩` are connected. -/
theorem subsingleton_π₀_gammaZero (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Subsingleton (SSet.π₀ ((C.obj (0 : ℕ)).obj K)) := by
  refine ⟨fun x y => (hC.1.2 0 K).bijective_mapπ₀.1 ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_)
  exact Limits.Pi.hom_ext _ _ fun i => i.elim0

variable {m}

include hC in
/-- The images of 1-morphisms over `⟨0⟩` are adjointable. -/
theorem isAdjointable_unitHom (t : levelPoint ((C.obj (0 : ℕ)).cells 1) 1) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (mapPoint (cellsMap 1 (C.map (SegalGamma.unitHom (1 : ℕ)))) t) := by
  exact ((isAdjointable_degenerate (startOf t)).congr
    ((subsingleton_π₀_gammaZero hC (op (cellIndex 1 0))).elim
      (SSet.π₀.mk (degenerateSimplex _ 1 (startOf t))) (SSet.π₀.mk t))).map _

include hC in
/-- Over two labels the cells are levelwise the pairs of cells over one. -/
theorem isWeakEquivalence_lift_segalMorphism (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (lift (((cellsMap 1 (C.map (SegalGamma.segalMorphism 2 0))).app a).app b)
      (((cellsMap 1 (C.map (SegalGamma.segalMorphism 2 1))).app a).app b)) := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 2).obj (a.unop, b.unop))
  let A := (C.obj (1 : ℕ)).obj K
  let e : (∏ᶜ fun _ : Fin 2 => A) ≅ A ⊗ A :=
    { hom := lift (Limits.Pi.π _ 0) (Limits.Pi.π _ 1)
      inv := Limits.Pi.lift fun i => ![fst A A, snd A A] i
      hom_inv_id := Limits.Pi.hom_ext _ _ fun i => by fin_cases i <;> simp
      inv_hom_id := by ext : 1 <;> simp }
  have : IsIso e.hom := Iso.isIso_hom e
  have h := (hC.1.2 2 K).comp (isWeakEquivalence_of_isIso e.hom)
  have he : Limits.Pi.lift (fun β : Fin 2 => (C.map (SegalGamma.segalMorphism 2 β)).app K) ≫
      e.hom = lift ((C.map (SegalGamma.segalMorphism 2 0)).app K)
        ((C.map (SegalGamma.segalMorphism 2 1)).app K) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, Limits.Pi.lift_π]
    · rw [Category.assoc, lift_snd, lift_snd, Limits.Pi.lift_π]
  rw [he] at h
  exact h

include hC in
/-- An edge over `⟨2⟩` with adjointable components has an adjointable fold. -/
theorem isAdjointable_gammaFold (t : levelPoint ((C.obj (2 : ℕ)).cells 1) 1)
    (h₀ : IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (mapPoint (cellsMap 1 (C.map (SegalGamma.segalMorphism 2 0))) t))
    (h₁ : IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (mapPoint (cellsMap 1 (C.map (SegalGamma.segalMorphism 2 1))) t)) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) (mapPoint (cellsMap 1 (C.map gammaFold)) t) := by
  have hK : ∀ (m : SegalGamma) a b, SSet.KanComplex ((((C.obj m).cells 1).obj a).obj b) :=
    fun m _ _ => kanComplex_obj hC m _
  exact IsAdjointable.map _ (isAdjointable_of_components _ _ (hK _) (hK _) (hK _)
    (isWeakEquivalence_lift_segalMorphism hC)
    (isSegalSpace_cells_row hC _) (isSegalSpace_cells_column hC _)
    (isCompleteSegalSpace_cells_row hC _ _) (isCompleteSegalSpace_cells_row hC _ _) h₀ h₁)

include hC in
/-- When the components of a 1-morphism over `⟨m⟩` are adjointable, so are all its images. -/
theorem isAdjointable_edgeImage_of_segalMorphism {m : ℕ} {K : Fin 2 → SimplexCategory}
    (v : cellIndex 1 0 ⟶ K) (z : ((C.obj m).obj (op K)) _⦋0⦌)
    (hz : ∀ β, IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (edgeImage (SegalGamma.segalMorphism m β) v z))
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) (edgeImage g v z) := by
  let t : levelPoint ((C.obj (m : ℕ)).cells 1) 1 := ((C.obj (m : ℕ)).map v.op).app (op ⦋0⦌) z
  have key : ∀ s : Finset (Fin m), IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (edgeImage (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0) v z) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [show SegalGamma.ofFun (m' := 1) (fun i : Fin m => if i ∈ (∅ : Finset (Fin m)) then 1
            else 0) = gammaToZero m ≫ SegalGamma.unitHom (1 : ℕ) from
          SegalGamma.hom_ext fun j => Fin.cases rfl (fun i => by simp; rfl) j,
        ← edgeImage_gammaMap]
      exact (edgeImage_gammaMap (gammaToZero m) (SegalGamma.unitHom (1 : ℕ)) v z).symm ▸
        (isAdjointable_unitHom hC (mapPoint (cellsMap 1 (C.map (gammaToZero m))) t)).congr
          (congrArg SSet.π₀.mk (by simp [edgeImage, Functor.map_comp, t]; rfl))
    | @insert β s hβ ih =>
      let σ : GammaSplit (SegalGamma.segalMorphism m β)
          (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0)
          (SegalGamma.ofFun fun i => if i ∈ insert β s then 1 else 0) :=
        GammaSplit.ofValues fun j => by
          refine Fin.cases (Or.inl ⟨(SegalGamma.segalMorphism m β).hom.map_point, rfl⟩)
            (fun i => ?_) j
          by_cases hi : i = β
          · subst hi
            exact Or.inr ⟨if_neg hβ, (if_pos (Finset.mem_insert_self i s)).trans
              (if_pos rfl).symm⟩
          · exact Or.inl ⟨if_neg fun h => hi (Fin.succ_injective _ (Fin.ext h)),
              if_congr (by simp [hi]) rfl rfl⟩
      have image : ∀ f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
          mapPoint (cellsMap 1 (C.map f)) (mapPoint (cellsMap 1 (C.map σ.map)) t) =
            edgeImage (σ.map ≫ f) v z := fun f => by
        simp [edgeImage, Functor.map_comp, t]
        rfl
      rw [← σ.fold_eq, ← image]
      exact isAdjointable_gammaFold hC _ (by rw [image, σ.fst_eq]; exact hz β)
        (by rw [image, σ.snd_eq]; exact ih)
  have hg : g = SegalGamma.ofFun (fun i => if i ∈ Finset.univ.filter
      (fun i : Fin m => g.hom.toFun i.succ = 1) then 1 else 0) :=
    SegalGamma.hom_ext fun j => Fin.cases g.hom.map_point (fun i => by
      have e : ∀ x : Fin 2, x = if x = 1 then 1 else 0 := by decide
      exact (e _).trans (if_congr (by simp) rfl rfl)) j
  rw [hg]
  exact key _

end CobordismLow.DimensionTwo.DualPart

import Canon.HigherCat.InftyCategory
import Canon.HigherCat.NCategory
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ArrowCells
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ClassCharts
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StepProduct

/-!
# Classes of paths over a step are isomorphisms of 2-morphisms

Over a step the paths between two values in the fillers over the rows are the paths between two
2-morphisms of the same ends. So their classes are the isomorphisms between these in the homotopy
category, and for a 3-category they are homotopy discrete.

## Main definitions

* `HigherFusion.rowsAt`, `HigherFusion.rowsChart`: spaces over the rows of a cell.
* `HigherFusion.IsRow`: an object over given objects is the value at a row.
* `HigherFusion.pairsChart`: the arrows between the rows of a cell with one step, as a chart.
* `HigherFusion.stepChart`: the 2-morphisms between the rows of a step.

## Main results

* `HigherFusion.rowsAt_naturality`, `exists_isRow`, `pairsChart_comap`
* `HigherFusion.isWeakEquivalence_toComponents_cellPaths_step`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

/-- The first vertex of an index. -/
def fromZero {n : ℕ} (K : Fin n → SimplexCategory) : zeroIndex n ⟶ K :=
  fun i => SimplexCategory.const ⦋0⦌ (K i) 0

/-- The first vertex of an index whose entries are `0`. -/
theorem toZero_fromZero {n : ℕ} (K : Fin n → SimplexCategory) (hK : ∀ i, K i = ⦋0⦌) :
    toZero K ≫ fromZero K = 𝟙 K :=
  funext fun i => by
    have : Subsingleton (K i ⟶ K i) := by rw [hK i]; infer_instance
    exact Subsingleton.elim _ _

/-- Every vertex of a level with no steps is that of an object. -/
theorem exists_objZero_eq (Z : NUpleSimplicialSpace.{0} 2)
    (v : (Z.obj (op (arrowIndex 0))) _⦋0⦌) : ∃ A : Z.Obj, Z.objZero A = v := by
  refine ⟨(Z.map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌) v, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp
    (fromZero (arrowIndex 0)).op (toZero (arrowIndex 0)).op) (op ⦋0⦌)) _).symm.trans ?_
  rw [← op_comp, toZero_fromZero _ fun i => by fin_cases i <;> rfl, op_id,
    CategoryTheory.Functor.map_id]
  rfl

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

/-- The value of the first map at a row. -/
abbrev rowSelf {a b : ℕ} (w : S.obj (op (biIndex a b))) (r : Fin (b + 1)) :
    ((arrowFillers μ).obj (op (biIndex a 0))) _⦋0⦌ :=
  ((arrowSelf μ).app (op (biIndex a 0))).app (op ⦋0⦌)
    (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ r)).op w)

section Rows

variable {a b : ℕ} (w : S.obj (op (biIndex a b))) {L C : NUpleSimplicialSpace.{0} 1} (f : L ⟶ C)
  (g : (Functor.const _).obj Δ[0] ⟶ C)
  (ι : L.core ⟶ (arrowFillers μ).obj (op (biIndex a b)))
  (π : Fin (b + 1) → (C.core ⟶ (arrowFillers μ).obj (op (biIndex a 0))))
  (hf : ∀ r, f.app (op (zeroIndex 1)) ≫ π r =
    ι ≫ (arrowFillers μ).map
      (biHom (K := biIndex a b) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ r)).op)
  (hg : ∀ r, g.app (op (zeroIndex 1)) ≫ π r = SSet.const (rowSelf μ w r))

/-- A row of a cell, as its vertex in the second direction. -/
abbrev rowsCorner (r : Fin (b + 1)) :
    C.core ⟶ (arrowFillers μ).obj (op ((rowIndex 1).obj (biIndex a b))) :=
  π r ≫ (arrowFillers μ).map (rowSnd a b).op

include hf in
/-- The rows of a point over a cell. -/
theorem rowsCorner_fst (r : Fin (b + 1)) :
    f.app (op (zeroIndex 1)) ≫ rowsCorner μ π r =
      ι ≫ (arrowFillers μ).map (rowVertex (1 : Fin 2) (biIndex a b) r).op :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf r)).trans
    ((Category.assoc _ _ _).trans (congrArg (ι ≫ ·) (((arrowFillers μ).map_comp _ _).symm.trans
      (congrArg (fun t => (arrowFillers μ).map (Quiver.Hom.op t)) (rowSnd_comp a b r))))))

include hg in
/-- The objects of a point over a cell. -/
theorem rowsCorner_snd (r : Fin (b + 1)) :
    g.app (op (zeroIndex 1)) ≫ rowsCorner μ π r =
      SSet.const (((arrowFillers μ).map (rowVertex (1 : Fin 2) (biIndex a b) r).op).app (op ⦋0⦌)
        (((arrowSelf μ).app (op (biIndex a b))).app (op ⦋0⦌) w)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hg r)).trans
    ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
  rw [← rowSnd_comp a b r, op_comp, Functor.map_comp]
  exact congrArg (((arrowFillers μ).map (rowSnd a b).op).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((arrowSelf μ).naturality _) (op ⦋0⦌)) w)

/-- **A space over the rows of a cell, in the fillers over the rows.** -/
def rowsAt : (hoPullbackFunctor f g).obj (op (zeroIndex 1)) ⟶
    (fillers (rowsMap 1 (arrowFillers μ)) (arrowSelf μ)).obj (op (biIndex a b)) :=
  fillersAt 1 (arrowSelf μ) w (ι := ι) (π := fun r : Fin (b + 1) => rowsCorner μ π r)
    (rowsCorner_fst μ f ι π hf) (rowsCorner_snd μ w g π hg)

variable (hι : IsComponentInclusion ι) (hπ : IsComponentInclusion (vertexPower.lift (op ⦋b⦌) π))

include hπ in
/-- The rows form a union of components. -/
theorem isComponentInclusion_rowsCorners :
    IsComponentInclusion (vertexPower.lift (op ⦋b⦌) fun r => rowsCorner μ π r) := by
  have hr : IsIso (rowSnd a b) := (CategoryTheory.isIso_pi_iff _).2 fun i => by
    unfold rowSnd; infer_instance
  have := Functor.map_isIso (arrowFillers μ) (rowSnd a b).op
  exact isComponentInclusion_familyLift hπ fun _ => .of_isIso _

/-- **The chart of a space over the rows of a cell** that has both values. -/
def rowsChart
    (hs : ((arrowSelf μ).app (op (biIndex a b))).app (op ⦋0⦌) w ∈ Set.range (ι.app (op ⦋0⦌)))
    (ho : ((arrowLift μ μ' h).app (op (biIndex a b))).app (op ⦋0⦌) w ∈
      Set.range (ι.app (op ⦋0⦌))) :
    ClassChart (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
      (arrowSelf_comp_rowsMap μ μ' h) w where
  space := hoPullbackFunctor f g
  toFillers := rowsAt μ w f g ι π hf hg
  incl := isComponentInclusion_fillersAt _ _ _ _ _ hι (isComponentInclusion_rowsCorners μ π hπ)
  self := (exists_fillersAt_eq 1 (arrowSelf μ) w (π := fun r : Fin (b + 1) => rowsCorner μ π r)
    (rowsCorner_fst μ f ι π hf) (rowsCorner_snd μ w g π hg)
    (isComponentInclusion_rowsCorners μ π hπ) (arrowSelf μ) rfl hs).choose
  other := (exists_fillersAt_eq 1 (arrowSelf μ) w (π := fun r : Fin (b + 1) => rowsCorner μ π r)
    (rowsCorner_fst μ f ι π hf) (rowsCorner_snd μ w g π hg)
    (isComponentInclusion_rowsCorners μ π hπ) (arrowLift μ μ' h)
    (arrowSelf_comp_rowsMap μ μ' h) ho).choose
  self_eq := (exists_fillersAt_eq 1 (arrowSelf μ) w (π := fun r : Fin (b + 1) => rowsCorner μ π r)
    (rowsCorner_fst μ f ι π hf) (rowsCorner_snd μ w g π hg)
    (isComponentInclusion_rowsCorners μ π hπ) (arrowSelf μ) rfl hs).choose_spec
  other_eq := (exists_fillersAt_eq 1 (arrowSelf μ) w (π := fun r : Fin (b + 1) => rowsCorner μ π r)
    (rowsCorner_fst μ f ι π hf) (rowsCorner_snd μ w g π hg)
    (isComponentInclusion_rowsCorners μ π hπ) (arrowLift μ μ' h)
    (arrowSelf_comp_rowsMap μ μ' h) ho).choose_spec

/-- **The maps are natural in the cell.** -/
theorem rowsAt_naturality {a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌)
    {w' : S.obj (op (biIndex a' b'))}
    (hw : S.map (biHom (K := biIndex a b) θ φ).op w = w') {L' C' : NUpleSimplicialSpace.{0} 1}
    (f' : L' ⟶ C') (g' : (Functor.const _).obj Δ[0] ⟶ C')
    (ι' : L'.core ⟶ (arrowFillers μ).obj (op (biIndex a' b')))
    (π' : Fin (b' + 1) → (C'.core ⟶ (arrowFillers μ).obj (op (biIndex a' 0))))
    (hf' : ∀ r, f'.app (op (zeroIndex 1)) ≫ π' r = ι' ≫ (arrowFillers μ).map
      (biHom (K := biIndex a' b') (𝟙 ⦋a'⦌) (SimplexCategory.const ⦋0⦌ ⦋b'⦌ r)).op)
    (hg' : ∀ r, g'.app (op (zeroIndex 1)) ≫ π' r = SSet.const (rowSelf μ w' r))
    (η : L ⟶ L') (γ : C ⟶ C') (h₁ : f ≫ γ = η ≫ f') (h₂ : g ≫ γ = 𝟙 _ ≫ g')
    (hη : η.app (op (zeroIndex 1)) ≫ ι' =
      ι ≫ (arrowFillers μ).map (biHom (K := biIndex a b) θ φ).op)
    (hγ : ∀ r, γ.app (op (zeroIndex 1)) ≫ π' r =
      π (φ.toOrderHom r) ≫ (arrowFillers μ).map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op) :
    rowsAt μ w f g ι π hf hg ≫
        (fillers (rowsMap 1 (arrowFillers μ)) (arrowSelf μ)).map
          (biHom (K := biIndex a b) θ φ).op =
      (hoPullbackFunctor.map η (𝟙 _) γ h₁ h₂).app (op (zeroIndex 1)) ≫
        rowsAt μ w' f' g' ι' π' hf' hg' := by
  refine (fillersAt_naturality 1 (arrowSelf μ) w _ _ _ _ (ι' := ι')
    (π' := fun r : Fin (b' + 1) => rowsCorner μ π' r) hw (rowsCorner_fst μ f' ι' π' hf')
    (rowsCorner_snd μ w' g' π' hg') _ _ hη ?_
    (NatTrans.congr_app h₁ (op (zeroIndex 1))) (NatTrans.congr_app h₂ (op (zeroIndex 1)))).symm
  show ∀ r : Fin (b' + 1), _
  intro r
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hγ r)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (π _ ≫ ·) (((arrowFillers μ).map_comp _ _).symm.trans (Eq.trans ?_
    ((arrowFillers μ).map_comp _ _)))
  exact (congrArg (fun t => (arrowFillers μ).map (Quiver.Hom.op t))
    (rowIndex_map_comp_rowSnd θ φ)).symm

end Rows

section Pairs

variable {a : ℕ} {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o)

/-- An object over given objects is the value at a row. -/
def IsRow (u : S.obj (op (biIndex a 0))) (A : N.space.Obj) : Prop :=
  ∃ hu : IsOver μ o u, (ObjectsSpan.cellsAt μ N u hu).app (op ⦋0⦌) (N.space.objZero A) =
    ((arrowSelf μ).app (op (biIndex a 0))).app (op ⦋0⦌) u

/-- **Every row is the value at an object.** -/
theorem exists_isRow (u : S.obj (op (biIndex a 0))) (hu : IsOver μ o u) :
    ∃ A, IsRow μ N u A := by
  obtain ⟨v, hv⟩ := ObjectsSpan.exists_cellsAt_eq μ N u hu μ rfl
  obtain ⟨A, hA⟩ := exists_objZero_eq N.space v
  exact ⟨A, hu, (congrArg _ hA).trans hv⟩

variable {μ N} in
/-- A row is the value at one object only. -/
theorem IsRow.unique {u : S.obj (op (biIndex a 0))} {A A' : N.space.Obj} (hA : IsRow μ N u A)
    (hA' : IsRow μ N u A') : A = A' := by
  have e := (ObjectsSpan.isComponentInclusion_cellsAt μ N u hA.1).injective _
    (hA.2.trans hA'.2.symm)
  have key : ∀ B : N.space.Obj,
      (N.space.map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌) (N.space.objZero B) = B :=
    fun B => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (N.space.map_comp
      (toZero (arrowIndex 0)).op (fromZero (arrowIndex 0)).op) (op ⦋0⦌)) _).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (fromZero (arrowIndex 0) ≫ toZero (arrowIndex 0)) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id]
    rfl
  exact (key A).symm.trans ((congrArg _ e).trans (key A'))

variable {μ N} in
/-- Restricting a row in the first number restricts its object. -/
theorem IsRow.comap {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} {N' : ObjectsSpan X o'}
    {θ : ⦋a'⦌ ⟶ ⦋a⦌} (F : ObjectsSpan.Map N N' θ) {u : S.obj (op (biIndex a 0))} {A : N.space.Obj}
    (hA : IsRow μ N u A)
    (hu' : IsOver μ o' (S.map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op u)) :
    IsRow μ N' (S.map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op u) (objMap F.spaceMap A) := by
  refine ⟨hu', ?_⟩
  refine (congrArg (fun t => (ObjectsSpan.cellsAt μ N' _ hu').app (op ⦋0⦌) t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.spaceMap.naturality
      (toZero (arrowIndex 0)).op) (op ⦋0⦌)) A).symm).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ObjectsSpan.cellsAt_comap μ N u hA.1 F hu') (op ⦋0⦌)) _).trans ?_
  exact (congrArg (fun t => ((arrowFillers μ).map _).app (op ⦋0⦌) t) hA.2).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((arrowSelf μ).naturality _) (op ⦋0⦌)) u).symm

variable (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) (A T : N.space.Obj)
  (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)

/-- The ends of an arrow over a cell with one step, as rows. -/
abbrev pairRow (r : Fin 2) :
    (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) ⟶
      (arrowFillers μ).obj (op (biIndex a 0)) :=
  ![fst _ _, snd _ _] r ≫
    ObjectsSpan.cellsAt μ N _ (hw.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ r))

/-- The rows of an arrow over a cell with one step. -/
theorem pairRow_fst (r : Fin 2) :
    (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 1)) ≫
        pairRow μ N w hw r =
      ObjectsSpan.cellsAt μ N w hw ≫ (arrowFillers μ).map
        (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op := by
  fin_cases r <;> exact ObjectsSpan.cellsAt_map μ N w hw _

include hA hT in
/-- The ends of an arrow over a cell with one step are its rows. -/
theorem pairRow_snd (r : Fin 2) :
    (lift (N.space.objPoint A) (N.space.objPoint T)).app (op (zeroIndex 1)) ≫
        pairRow μ N w hw r = SSet.const (rowSelf μ w r) := by
  fin_cases r
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hA.2)
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hT.2)

/-- The rows of a cell with one step form a union of components. -/
theorem isComponentInclusion_pairRows :
    IsComponentInclusion (vertexPower.lift (op ⦋1⦌) fun r => pairRow μ N w hw r) :=
  isComponentInclusion_familyLift (isComponentInclusion_pairs _) fun _ =>
    ObjectsSpan.isComponentInclusion_cellsAt μ N _ _

/-- **The arrows between the rows of a cell with one step, as a chart of the classes over it.** -/
def pairsChart :
    ClassChart (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
      (arrowSelf_comp_rowsMap μ μ' h) w :=
  let R := rowsChart μ μ' h w
    (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (N.space.objPoint A) (N.space.objPoint T)) (ObjectsSpan.cellsAt μ N w hw)
    (fun r : Fin 2 => pairRow μ N w hw r)
    (pairRow_fst μ N w hw) (pairRow_snd μ N w hw A T hA hT)
    (ObjectsSpan.isComponentInclusion_cellsAt μ N w hw) (isComponentInclusion_pairRows μ N w hw)
    (ObjectsSpan.exists_cellsAt_eq μ N w hw μ rfl)
    (ObjectsSpan.exists_cellsAt_eq μ N w hw μ'
      (comp_rowsMap_eq 0 μ μ' fun k hk => h k (.inl hk)))
  { space := N.space.homSpace A T
    toFillers := R.toFillers
    incl := R.incl
    self := R.self
    other := R.other
    self_eq := R.self_eq
    other_eq := R.other_eq }

variable {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} {N' : ObjectsSpan X o'} {θ : ⦋a'⦌ ⟶ ⦋a⦌}

/-- **The charts are natural in the first number.** -/
theorem pairsChart_comap (F : ObjectsSpan.Map N N' θ) {w' : S.obj (op (biIndex a' 1))}
    (hw' : S.map (biHom (K := biIndex a 1) θ (𝟙 ⦋1⦌)).op w = w') (hw₁ : IsOver μ o' w')
    {A' T' : N'.space.Obj}
    (hA' : IsRow μ N' (S.map (biHom (K := biIndex a' 1) (𝟙 ⦋a'⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w') A')
    (hT' : IsRow μ N' (S.map (biHom (K := biIndex a' 1) (𝟙 ⦋a'⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w') T')
    (eA : objMap F.spaceMap A = A') (eT : objMap F.spaceMap T = T') :
    (pairsChart μ μ' h N w hw A T hA hT).toFillers ≫
        (fillers (rowsMap 1 (arrowFillers μ)) (arrowSelf μ)).map
          (biHom (K := biIndex a 1) θ (𝟙 ⦋1⦌)).op =
      (homSpaceMapOfEq F.spaceMap eA eT).app (op (zeroIndex 1)) ≫
        (pairsChart μ μ' h N' w' hw₁ A' T' hA' hT').toFillers := by
  subst hw'
  refine rowsAt_naturality μ w _ _ _ _ (pairRow_fst μ N w hw) (pairRow_snd μ N w hw A T hA hT)
    θ (𝟙 ⦋1⦌) rfl _ _ _ _ (pairRow_fst μ N' _ hw₁) (pairRow_snd μ N' _ hw₁ A' T' hA' hT')
    ((curryMap F.spaceMap).app (op ⦋1⦌))
    ((curryMap F.spaceMap).app (op ⦋0⦌) ⊗ₘ (curryMap F.spaceMap).app (op ⦋0⦌)) _ _
    (ObjectsSpan.cellsAt_comap μ N w hw F hw₁) ?_
  intro r
  have e : ∀ (u u' : S.obj (op (biIndex a' 0))) (hu : IsOver μ o' u) (hu' : IsOver μ o' u'),
      u = u' → ObjectsSpan.cellsAt μ N' u hu = ObjectsSpan.cellsAt μ N' u' hu' := by
    rintro u _ hu hu' rfl
    rfl
  have hr : ∀ r : Fin 2, S.map (biHom (K := biIndex a' 1) (𝟙 ⦋a'⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op (S.map (biHom (K := biIndex a 1) θ (𝟙 ⦋1⦌)).op w) =
      S.map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w) := fun r => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact congrArg (fun t => S.map (Quiver.Hom.op t) w)
      (funext fun i => by fin_cases i <;> rfl)
  have hu : ∀ r : Fin 2, IsOver μ o' (S.map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op
      (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w)) :=
    fun r => hr r ▸ hw₁.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)
  have key : ∀ r : Fin 2, ((curryMap F.spaceMap).app (op ⦋0⦌)).app (op (zeroIndex 1)) ≫
      ObjectsSpan.cellsAt μ N' _ (hw₁.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)) =
      ObjectsSpan.cellsAt μ N _ (hw.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)) ≫
        (arrowFillers μ).map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op := fun r =>
    (congrArg (_ ≫ ·) (e _ _ _ (hu r) (hr r))).trans
      (ObjectsSpan.cellsAt_comap μ N _ (hw.map μ _) F (hu r))
  fin_cases r
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_fst _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key 0)).trans (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_snd _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key 1)).trans (Category.assoc _ _ _).symm)))

end Pairs

variable (x y : X.Obj) (w : S.obj (op (biIndex 1 1))) (hw : IsOver μ ![x, y] w)
  (A T : (X.homSpace x y).Obj)
  (hA : IsRow μ (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)

/-- **The 2-morphisms between the rows of a step, as a chart of the classes over it.** -/
abbrev stepChart :
    ClassChart (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
      (arrowSelf_comp_rowsMap μ μ' h) w :=
  pairsChart μ μ' h (arrowsSpan x y) w hw A T hA hT

/-- In a 3-category the chart of a step is a 1-category. -/
theorem isNCategory_stepChart (hn : IsNCategory X) :
    IsNCategory (stepChart μ μ' h x y w hw A T hA hT).space := by
  have h₂ : IsNCategory (X.homSpace x y) := hn.2 x y
  have h₁ : IsNCategory ((X.homSpace x y).homSpace A T) := h₂.2 A T
  exact h₁

/-- In a 3-category the paths between the values at a step are homotopy discrete. -/
theorem isHomotopicallyDiscrete_stepPaths (hn : IsNCategory X) :
    IsHomotopicallyDiscrete (objPaths (stepChart μ μ' h x y w hw A T hA hT).self
      (stepChart μ μ' h x y w hw A T hA hT).other) :=
  have key : ∀ {V : NUpleSimplicialSpace.{0} 1} (_ : IsNCategory V) (p q : V.Obj),
      IsHomotopicallyDiscrete (objPaths p q) := fun hV p q =>
    isHomotopicallyDiscrete_objPaths hV.1 (hV.2 p q).2
  key (isNCategory_stepChart μ μ' h x y w hw A T hA hT hn) _ _

/-- The fillers over the rows form Kan complexes. -/
theorem kanComplex_rowFillers (hX : ∀ k, SSet.KanComplex (X.obj k)) (k : (MultiSimplex 2)ᵒᵖ) :
    SSet.KanComplex ((fillers (rowsMap 1 (arrowFillers μ)) (arrowSelf μ)).obj k) :=
  have hK : ∀ k, SSet.KanComplex (((truncation 2 1).obj X).obj k) := fun _ => hX _
  kanComplex_fillers (rowsMap 1 (arrowFillers μ)) (arrowSelf μ)
    (kanComplex_arrowFillers μ hK) (kanComplex_rowDiagram 1 (kanComplex_arrowFillers μ hK)) k

/-- **Over a step the paths are homotopy discrete** in a 3-category. -/
theorem isWeakEquivalence_toComponents_cellPaths_step (hn : IsNCategory X)
    (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hobj : ∀ w : S.obj (op (biIndex 1 1)), ∃ x y, IsOver μ ![x, y] w) :
    IsWeakEquivalence (toComponentsSSet.app ((cellPaths μ μ' h).obj (op (biIndex 1 1)))) := by
  have := kanComplex_rowFillers μ hX (op (biIndex 1 1))
  have : SSet.KanComplex ((S ⋙ discrete).obj (op (biIndex 1 1))) := discrete_kanComplex _
  have : SSet.KanComplex ((cellPaths μ μ' h).obj (op (biIndex 1 1))) := kanComplex_hoPullback _ _
  refine isHomotopicallyDiscrete_of_cover
    (H := (cellPaths μ μ' h).obj (op (biIndex 1 1))) fun c => ?_
  obtain ⟨x, y, hw⟩ := hobj ((cellClassesπ μ μ' h).app _ c)
  obtain ⟨A, hA⟩ := exists_isRow μ (arrowsSpan x y) _ (hw.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  obtain ⟨T, hT⟩ := exists_isRow μ (arrowsSpan x y) _ (hw.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  obtain ⟨d, hd⟩ := (stepChart μ μ' h x y _ hw A T hA hT).exists_toClass_eq c rfl
  exact ⟨_, _, (stepChart μ μ' h x y _ hw A T hA hT).isComponentInclusion_toPaths,
    isHomotopicallyDiscrete_stepPaths μ μ' h x y _ hw A T hA hT hn, d, hd⟩

end HigherFusion

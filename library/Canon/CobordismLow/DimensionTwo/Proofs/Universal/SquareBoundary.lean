import Canon.CobordismLow.DimensionTwo.Proofs.Universal.BoxRestriction
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins

/-!
# The boundary of the unit square

Maps out of the boundary of the unit cell into an injectively fibrant complete diagram have
values at the four sides, and form the homotopy pullback of the two pairs of opposite sides over
the corners: the label-free faces of the cell add nothing, and the sides alone are a pushout of
the pairs along the corners.

## Main definitions

* `CobordismLow.DimensionTwo.DualPart.unitValue`: the square of a map out of the unit cell.
* `CobordismLow.DimensionTwo.DualPart.sideValue`, `boundaryRows`, `boundaryColumns`,
  `squareBoundary`: the values at the sides, and the restriction of a square to its boundary.

## Main results

* `CobordismLow.DimensionTwo.DualPart.isHomotopyPullback_boundary`
* `CobordismLow.DimensionTwo.DualPart.sideValue_precomp`: the sides of the boundary of a box of
  the configuration.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

/-- The face of the unit cell with given vertices in the two directions. -/
def squareFace {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌) :
    Local.Index.mk 1 Local.unitIndex ⟶ Local.Index.mk 1 (cellIndex a b) :=
  Local.vertexIndex 1 fun i => match i with
    | 0 => α
    | 1 => β

/-- A face missing a vertex in one of the directions is proper. -/
theorem squareFace_mem_boundary {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋1⦌} {β : ⦋b⦌ ⟶ ⦋1⦌}
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (squareFace α β) ∈
      Local.boundary 1 Local.unitIndex := fun e => by
  have e' := fun i x => (Finset.ext_iff.1 (congrFun (congrArg Prod.fst e) i) x).2
    (Finset.mem_univ x)
  refine h.elim (fun h => h fun x => ?_) fun h => h fun x => ?_
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (e' 0 x)
    exact ⟨q, hq⟩
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (e' 1 x)
    exact ⟨q, hq⟩

/-- A map to one interval from a point misses an end. -/
theorem not_surjective_const (i : Fin 2) :
    ¬Function.Surjective (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom := fun h => by
  obtain ⟨x, hx⟩ := h (1 - i)
  exact (by decide : ∀ j : Fin 2, j ≠ 1 - j) i hx

/-- The projection of the unit cell to a side. -/
def squareProj {a b : ℕ} (p : ⦋1⦌ ⟶ ⦋a⦌) (q : ⦋1⦌ ⟶ ⦋b⦌) :
    Local.Index.mk 1 (cellIndex a b) ⟶ Local.Index.mk 1 Local.unitIndex :=
  Local.vertexIndex 1 fun i => match i with
    | 0 => p
    | 1 => q

/-- The inclusion of a side in the boundary of the unit cell. -/
noncomputable def sideMap {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    Local.corep (Local.Index.mk 1 (cellIndex a b)) ⟶
      (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram :=
  Local.Sub.lift (Local.corepMap (squareFace α β)) _ fun {d _} z =>
    (Local.boundary 1 Local.unitIndex).lower
      (Local.face_comp_le (d' := d) (squareFace α β) z) (squareFace_mem_boundary h)

/-- A map out of the unit cell whose vertices lie in a side factors through the projection. -/
theorem squareFace_proj_comp {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋1⦌} {β : ⦋b⦌ ⟶ ⦋1⦌} {p : ⦋1⦌ ⟶ ⦋a⦌}
    {q : ⦋1⦌ ⟶ ⦋b⦌} {d : Local.Index 2} (z : Local.Index.mk 1 Local.unitIndex ⟶ d)
    (h₀ : ∀ x, α.toOrderHom (p.toOrderHom (Local.vertexMap z 0 x)) = Local.vertexMap z 0 x)
    (h₁ : ∀ x, β.toOrderHom (q.toOrderHom (Local.vertexMap z 1 x)) = Local.vertexMap z 1 x) :
    squareFace α β ≫ squareProj p q ≫ z = z :=
  Prod.ext ((Category.id_comp _).trans (Category.id_comp _))
    (Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x => by fin_cases i; exacts [h₀ x, h₁ x]))))

/-- The unit cell is its own face with the identities of the two intervals. -/
theorem squareFace_proj : squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) ≫ squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) = 𝟙 _ := by
  refine Eq.trans ?_ (squareFace_proj_comp (p := 𝟙 ⦋1⦌) (q := 𝟙 ⦋1⦌) (α := 𝟙 ⦋1⦌) (β := 𝟙 ⦋1⦌)
    (𝟙 _) (fun _ => rfl) fun _ => rfl)
  rw [Category.comp_id]

/-- The same composed in the other order. -/
theorem squareProj_face : squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) ≫ squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) = 𝟙 _ :=
  Prod.ext (Category.id_comp _)
    (Quiver.Hom.unop_inj (funext fun i => by fin_cases i <;> rfl))

/-- The map of corepresented diagrams of an identity. -/
theorem corepMap_id (d : Local.Index 2) : Local.corepMap (𝟙 d) = 𝟙 (Local.corep d) := by
  ext d' l g
  exact Category.id_comp (X := d) (Y := d') g

/-- Composing with a face whose vertices are distinct is injective. -/
theorem squareFace_comp_injective {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋1⦌} {β : ⦋b⦌ ⟶ ⦋1⦌}
    (hα : Function.Injective α.toOrderHom) (hβ : Function.Injective β.toOrderHom)
    {d : Local.Index 2} {g g' : Local.Index.mk 1 (cellIndex a b) ⟶ d}
    (e : squareFace α β ≫ g = squareFace α β ≫ g') : g = g' := by
  refine Prod.ext ((Category.id_comp _).symm.trans
    ((congrArg Prod.fst e).trans (Category.id_comp _))) (Quiver.Hom.unop_inj (funext fun i =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))
  have ex := congrArg (fun f => Local.vertexMap f i x) e
  fin_cases i
  exacts [hα ex, hβ ex]

/-- The faces of the unit cell lying in its sides. -/
def rim : LowerSet (Local.Face 1 Local.unitIndex) where
  carrier := {G | ∃ i, G.1 i ≠ Finset.univ}
  lower' := fun _ _ hle ⟨i, hi⟩ => ⟨i, fun e => hi (Finset.univ_subset_iff.1 (e ▸ hle.1 i))⟩

/-- The sides lie in the boundary. -/
theorem rim_le : rim ≤ Local.boundary 1 Local.unitIndex :=
  fun _ ⟨i, hi⟩ e => hi (congrFun (congrArg Prod.fst e) i)

/-- The inclusion of the sides in the boundary is local: the faces added carry no label. -/
theorem isLocal_rim : Local.IsLocal (Local.Sub.homOfLE (Local.part_mono rim_le)) := by
  refine Local.isLocal_part_of_boundary rim_le fun G hG hGr _ => Local.isLocal_boundary ?_ _
  intro hc
  have h : G.2 = Finset.univ := Finset.eq_univ_of_card _ (hc.trans (Fintype.card_fin 1).symm)
  refine hG (Prod.ext (funext fun i => ?_) h)
  by_contra hi
  exact hGr ⟨i, hi⟩

/-- A map out of a side into the sides. -/
noncomputable def rimSide {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    Local.corep (Local.Index.mk 1 (cellIndex a b)) ⟶ (Local.part rim).toDiagram :=
  Local.Sub.lift (Local.corepMap (squareFace α β)) _ fun {d _} z => by
    refine rim.lower (Local.face_comp_le (d' := d) (squareFace α β) z) ?_
    refine h.elim (fun h => ⟨0, fun e => h fun x => ?_⟩) fun h => ⟨1, fun e => h fun x => ?_⟩
    all_goals
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (e ▸ Finset.mem_univ x)
      exact ⟨q, hq⟩

/-- An identity is injective on vertices. -/
theorem injective_toOrderHom_id (k : ℕ) : Function.Injective (𝟙 ⦋k⦌ : ⦋k⦌ ⟶ ⦋k⦌).toOrderHom :=
  Function.injective_id

/-- A map from a point is injective. -/
theorem injective_toOrderHom_const (i : Fin 2) :
    Function.Injective (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom :=
  fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The two sides in the first direction. -/
noncomputable def rimRows :
    Local.sigmaDiagram (fun _ : Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 1 0))) ⟶
      (Local.part rim).toDiagram :=
  Local.sigmaDesc fun j => rimSide (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    (.inr (not_surjective_const j))

/-- The two sides in the second direction. -/
noncomputable def rimColumns :
    Local.sigmaDiagram (fun _ : Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 0 1))) ⟶
      (Local.part rim).toDiagram :=
  Local.sigmaDesc fun j => rimSide (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋1⦌)
    (.inl (not_surjective_const j))

/-- The four corners in the sides of the first direction. -/
noncomputable def cornerRows :
    Local.sigmaDiagram (fun _ : Fin 2 × Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 0 0))) ⟶
      Local.sigmaDiagram (fun _ : Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 1 0))) :=
  Local.sigmaDesc fun p => Local.corepMap (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1, 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)))) ≫
      Local.sigmaι (X := fun _ : Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 1 0))) p.2

/-- The four corners in the sides of the second direction. -/
noncomputable def cornerColumns :
    Local.sigmaDiagram (fun _ : Fin 2 × Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 0 0))) ⟶
      Local.sigmaDiagram (fun _ : Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 0 1))) :=
  Local.sigmaDesc fun p => Local.corepMap (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋1⦌)))) ≫
      Local.sigmaι (X := fun _ : Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 0 1))) p.1

/-- A side in the first direction followed to one of its ends is that corner. -/
theorem squareFace_cornerRow (p : Fin 2 × Fin 2) :
    squareFace (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) ≫
      Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1, 𝟙 ⦋0⦌) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) =
      squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) :=
  (Local.vertexIndex_comp 1 _ _).trans
    (congrArg (Local.vertexIndex 1) (funext fun i => by fin_cases i <;> rfl))

/-- A side in the second direction followed to one of its ends is that corner. -/
theorem squareFace_cornerColumn (p : Fin 2 × Fin 2) :
    squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1) (𝟙 ⦋1⦌) ≫
      Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋1⦌))) =
      squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) :=
  (Local.vertexIndex_comp 1 _ _).trans
    (congrArg (Local.vertexIndex 1) (funext fun i => by fin_cases i <;> rfl))

/-- A face in the sides lies in a side. -/
theorem exists_rimSide {d : Local.Index 2} {z : Local.Index.mk 1 Local.unitIndex ⟶ d}
    (h : Local.face (d := d) z ∈ rim) :
    (∃ v g, squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌) ≫ g = z) ∨
      ∃ v g, squareFace (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) ≫ g = z := by
  obtain ⟨i, hi⟩ := h
  have hconst : ∀ x, Local.vertexMap z i x = Local.vertexMap z i 0 := fun x => by
    by_contra hne
    refine hi (Finset.eq_univ_of_forall fun t => ?_)
    by_cases ht : t = Local.vertexMap z i x
    · exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, ht.symm⟩
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _,
        (by decide : ∀ a b c : Fin 2, a ≠ b → c ≠ a → b = c) _ _ _ hne ht⟩
  match i, hconst with
  | 0, hconst =>
    exact Or.inl ⟨_, squareProj (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌) ≫ z,
      squareFace_proj_comp z (fun x => (hconst x).symm) fun _ => rfl⟩
  | 1, hconst =>
    exact Or.inr ⟨_, squareProj (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ z,
      squareFace_proj_comp z (fun _ => rfl) fun x => (hconst x).symm⟩

/-- The sides are the two pairs glued at the corners. -/
theorem isPushout_rim : IsPushout cornerColumns cornerRows rimColumns rimRows := by
  let E (p : Fin 2 × Fin 2) := squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2)
  have w : cornerColumns ≫ rimColumns = cornerRows ≫ rimRows := by
    refine Local.sigma_hom_ext fun p => ?_
    refine (cancel_mono (Local.part rim).ι).1 ?_
    have key : ∀ {d : Local.Index 2} (g : Local.Index.mk 1 (cellIndex 0 0) ⟶ d),
        squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1) (𝟙 ⦋1⦌) ≫ Local.vertexIndex 1
          ((cellIndexFunctor 1 2).map ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) :
            ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋1⦌))) ≫ g =
        squareFace (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) ≫ Local.vertexIndex 1
          ((cellIndexFunctor 1 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1, 𝟙 ⦋0⦌) :
            ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) ≫ g := fun g => by
      rw [← Category.assoc, squareFace_cornerColumn, ← squareFace_cornerRow, Category.assoc]
    ext d l g
    exact key g
  refine Local.Sub.isPushout_of_app w fun d n => ?_
  let v₀ := fun (z : Local.Index.mk 1 Local.unitIndex ⟶ d) i => Local.vertexMap z i 0
  have hcolinj : Function.Injective ((rimColumns.app d).app n) := by
    rintro ⟨v, g⟩ ⟨v', g'⟩ e
    have e' := congrArg Subtype.val e
    obtain rfl : v = v' := congrArg (fun z => v₀ z 0) e'
    exact congrArg (Sigma.mk v)
      (squareFace_comp_injective (injective_toOrderHom_const v) (injective_toOrderHom_id 1) e')
  have hrowinj : Function.Injective ((rimRows.app d).app n) := by
    rintro ⟨v, g⟩ ⟨v', g'⟩ e
    have e' := congrArg Subtype.val e
    obtain rfl : v = v' := congrArg (fun z => v₀ z 1) e'
    exact congrArg (Sigma.mk v)
      (squareFace_comp_injective (injective_toOrderHom_id 1) (injective_toOrderHom_const v) e')
  have : Mono ((rimColumns.app d).app n) := (mono_iff_injective _).2 hcolinj
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨congr_app (congr_app w d) n, ?_, ?_⟩) ?_ fun _ _ _ _ e => hrowinj e
  · rintro ⟨⟨v, i⟩, (g : Local.Index.mk 1 (cellIndex 0 0) ⟶ d)⟩
      ⟨⟨v', i'⟩, (g' : Local.Index.mk 1 (cellIndex 0 0) ⟶ d)⟩ ⟨e₁, e₂⟩
    obtain rfl : v = v' := congrArg Sigma.fst e₁
    obtain rfl : i = i' := congrArg Sigma.fst e₂
    have e := eq_of_heq (Sigma.mk.inj e₁).2
    refine congrArg (Sigma.mk (v, i)) (squareFace_comp_injective
      (α := SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (β := SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (injective_toOrderHom_const v) (injective_toOrderHom_const i) ?_)
    exact (congrArg (· ≫ g) (squareFace_cornerColumn (v, i))).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (squareFace _ _ ≫ ·) e).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ g') (squareFace_cornerColumn (v, i))))))
  · rintro ⟨v, g⟩ ⟨i, g'⟩ e
    have e' : squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌) ≫ g =
      squareFace (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ g' := congrArg Subtype.val e
    let z := squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌) ≫ g
    let c : Local.Index.mk 1 (cellIndex 0 0) ⟶ d := squareProj (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ z
    have hz : E (v, i) ≫ c = z := squareFace_proj_comp z (fun _ => rfl) fun x =>
      (congrArg (fun f => Local.vertexMap f 1 x) e').symm
    refine ⟨⟨(v, i), c⟩, congrArg (Sigma.mk v) (squareFace_comp_injective
      (injective_toOrderHom_const v) (injective_toOrderHom_id 1) ?_), congrArg (Sigma.mk i)
      (squareFace_comp_injective (injective_toOrderHom_id 1) (injective_toOrderHom_const i) ?_)⟩
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c) (squareFace_cornerColumn (v, i))).trans hz)
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c) (squareFace_cornerRow (v, i))).trans (hz.trans e'))
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨v, g, e⟩ | ⟨v, g, e⟩ := exists_rimSide z.2
    · exact Or.inl ⟨⟨v, g⟩, Subtype.ext e⟩
    · exact Or.inr ⟨⟨v, g⟩, Subtype.ext e⟩

variable (Z : Local.Diagram 2)

/-- The value at an index of a map out of the diagram it corepresents. -/
noncomputable def valueAt (d : Local.Index 2) : mapSpace (Local.corep d) Z ≅ Z.obj d :=
  mapSpace.evalCorep d Z

/-- Values are natural in the index. -/
theorem precomp_valueAt {d d' : Local.Index 2} (f : d ⟶ d') :
    mapSpace.precomp (Local.corepMap f) Z ≫ (valueAt Z d').hom = (valueAt Z d).hom ≫ Z.map f :=
  Canon.mapSpace.precomp_corepMap f Z

/-- The value at a side of a map out of the boundary of the unit cell. -/
noncomputable def sideValue {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    mapSpace (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram Z ⟶
      ((diagramCells Z) _⦋a⦌) _⦋b⦌ :=
  mapSpace.precomp (sideMap α β h) Z ≫
    (valueAt Z (Local.Index.mk 1 (cellIndex a b))).hom

/-- The sides in the first direction of a map out of the boundary of the unit cell. -/
noncomputable abbrev boundaryRows :
    mapSpace (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram Z ⟶
      ((diagramCells Z) _⦋1⦌) _⦋0⦌ ⊗ ((diagramCells Z) _⦋1⦌) _⦋0⦌ :=
  lift (sideValue Z (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (.inr (not_surjective_const 0)))
    (sideValue Z (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (.inr (not_surjective_const 1)))

/-- The sides in the second direction of a map out of the boundary of the unit cell. -/
noncomputable abbrev boundaryColumns :
    mapSpace (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram Z ⟶
      ((diagramCells Z) _⦋0⦌) _⦋1⦌ ⊗ ((diagramCells Z) _⦋0⦌) _⦋1⦌ :=
  lift (sideValue Z (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌) (.inl (not_surjective_const 0)))
    (sideValue Z (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (.inl (not_surjective_const 1)))

/-- The square of a map out of the unit cell. -/
noncomputable def unitValue :
    mapSpace (Local.corep (Local.Index.mk 1 Local.unitIndex)) Z ≅
      ((diagramCells Z) _⦋1⦌) _⦋1⦌ :=
  ({ hom := mapSpace.precomp (Local.corepMap (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))) Z
     inv := mapSpace.precomp (Local.corepMap (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))) Z
     hom_inv_id := by
      rw [← Canon.mapSpace.precomp_comp, Local.corepMap_comp, squareFace_proj, corepMap_id,
        Canon.mapSpace.precomp_id]
     inv_hom_id := by
      rw [← Canon.mapSpace.precomp_comp, Local.corepMap_comp, squareProj_face, corepMap_id,
        Canon.mapSpace.precomp_id] } :
    mapSpace (Local.corep (Local.Index.mk 1 Local.unitIndex)) Z ≅
      mapSpace (Local.corep (Local.Index.mk 1 (cellIndex 1 1))) Z) ≪≫
    valueAt Z (Local.Index.mk 1 (cellIndex 1 1))

/-- The sides of the boundary of a square are its faces. -/
theorem squareBoundary_sideValue {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    ((unitValue Z).inv ≫ mapSpace.precomp (Local.part (Local.boundary 1 Local.unitIndex)).ι Z) ≫
        sideValue Z α β h =
      Z.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((α, β) : ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))) := by
  have e : squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) ≫ squareFace α β = Local.vertexIndex 1
      ((cellIndexFunctor 1 2).map
        ((α, β) : ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌))) :=
    (Local.vertexIndex_comp 1 _ _).trans
      (congrArg (Local.vertexIndex 1) (funext fun i => by
        fin_cases i <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => ?_))
        all_goals rfl))
  have e' : sideMap α β h ≫ (Local.part (Local.boundary 1 Local.unitIndex)).ι ≫
      Local.corepMap (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) = Local.corepMap (Local.vertexIndex 1
        ((cellIndexFunctor 1 2).map
          ((α, β) : ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))) := by
    rw [← e, ← Local.corepMap_comp, ← Category.assoc]
    rfl
  have k : (valueAt Z (Local.Index.mk 1 (cellIndex 1 1))).inv ≫
      mapSpace.precomp (sideMap α β h ≫ (Local.part (Local.boundary 1 Local.unitIndex)).ι ≫
        Local.corepMap (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex a b))).hom =
      Z.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((α, β) : ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))) := by
    rw [e', Iso.inv_comp_eq]
    exact precomp_valueAt Z _
  refine Eq.trans ?_ k
  simp only [Canon.mapSpace.precomp_comp, Category.assoc]
  rfl

/-- The boundary of a square. -/
noncomputable abbrev squareBoundary : ((diagramCells Z) _⦋1⦌) _⦋1⦌ ⟶
    mapSpace (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram Z :=
  (unitValue Z).inv ≫ mapSpace.precomp (Local.part (Local.boundary 1 Local.unitIndex)).ι Z

/-- The sides of the boundary of a square in the first direction are its sides. -/
theorem squareBoundary_rows : squareBoundary Z ≫ boundaryRows Z = squareRows (diagramCells Z) := by
  ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd] <;> rw [← Category.assoc]
  · exact (squareBoundary_sideValue Z _ _ _).trans rfl
  · exact (squareBoundary_sideValue Z _ _ _).trans rfl

/-- The sides of the boundary of a square in the second direction are its sides. -/
theorem squareBoundary_columns :
    squareBoundary Z ≫ boundaryColumns Z = squareColumns (diagramCells Z) (op ⦋1⦌) := by
  ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd] <;> rw [← Category.assoc]
  · exact (squareBoundary_sideValue Z _ _ _).trans rfl
  · exact (squareBoundary_sideValue Z _ _ _).trans rfl

/-- The pair of values of a map out of two copies of an index. -/
noncomputable def pairValue (d : Local.Index 2) :
    mapSpace (Local.sigmaDiagram fun _ : Fin 2 => Local.corep d) Z ⟶ Z.obj d ⊗ Z.obj d :=
  lift (mapSpace.precomp (Local.sigmaι (0 : Fin 2)) Z ≫ (valueAt Z d).hom)
    (mapSpace.precomp (Local.sigmaι (1 : Fin 2)) Z ≫ (valueAt Z d).hom)

/-- A product over two indices is a pair. -/
theorem isIso_lift_pair {A B : SSet.{0}} (e : A ≅ B) :
    IsIso (lift (Pi.π (fun _ : Fin 2 => A) 0 ≫ e.hom) (Pi.π (fun _ : Fin 2 => A) 1 ≫ e.hom)) := by
  refine ⟨Pi.lift ![fst B B ≫ e.inv, snd B B ≫ e.inv], Pi.hom_ext _ _ fun t => ?_,
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, Pi.lift_π]
    fin_cases t <;> simp
  · simp
  · simp

/-- Maps out of two copies of an index are the pairs of values. -/
theorem isIso_pairValue (d : Local.Index 2) : IsIso (pairValue Z d) := by
  have := Local.isIso_mapSpace_sigma (fun _ : Fin 2 => Local.corep d) Z
  let e := valueAt Z d
  have := isIso_lift_pair e
  have h : pairValue Z d = (Pi.lift fun t : Fin 2 =>
      mapSpace.precomp (Local.sigmaι (X := fun _ : Fin 2 => Local.corep d) t) Z) ≫
      lift (Pi.π (fun _ : Fin 2 => mapSpace (Local.corep d) Z) 0 ≫ e.hom)
        (Pi.π (fun _ : Fin 2 => mapSpace (Local.corep d) Z) 1 ≫ e.hom) := by
    rw [comp_lift, ← Category.assoc, Pi.lift_π, ← Category.assoc, Pi.lift_π]
    rfl
  rw [h]
  exact IsIso.comp_isIso

/-- The values at the four corners, in the order of `edgeVertices`. -/
noncomputable def cornerValue :
    mapSpace (Local.sigmaDiagram fun _ : Fin 2 × Fin 2 =>
        Local.corep (Local.Index.mk 1 (cellIndex 0 0))) Z ⟶
      (((diagramCells Z) _⦋0⦌) _⦋0⦌ ⊗ ((diagramCells Z) _⦋0⦌) _⦋0⦌) ⊗
        (((diagramCells Z) _⦋0⦌) _⦋0⦌ ⊗ ((diagramCells Z) _⦋0⦌) _⦋0⦌) :=
  let e (p : Fin 2 × Fin 2) := mapSpace.precomp (Local.sigmaι p) Z ≫
    (valueAt Z (Local.Index.mk 1 (cellIndex 0 0))).hom
  lift (lift (e (0, 0)) (e (1, 0))) (lift (e (0, 1)) (e (1, 1)))

/-- A map out of the corners is determined by its four values. -/
theorem mono_cornerValue : Mono (cornerValue Z) := by
  have := Local.isIso_mapSpace_sigma
    (fun _ : Fin 2 × Fin 2 => Local.corep (Local.Index.mk 1 (cellIndex 0 0))) Z
  refine ⟨fun φ ψ e => (cancel_mono (Pi.lift fun p : Fin 2 × Fin 2 =>
    mapSpace.precomp (Local.sigmaι (X := fun _ : Fin 2 × Fin 2 =>
      Local.corep (Local.Index.mk 1 (cellIndex 0 0))) p) Z)).1 (Pi.hom_ext _ _ fun p => ?_)⟩
  rw [Category.assoc, Category.assoc, Pi.lift_π]
  refine (cancel_mono (valueAt Z (Local.Index.mk 1 (cellIndex 0 0))).hom).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  obtain ⟨v, i⟩ := p
  fin_cases v <;> fin_cases i
  · have h := (e =≫ fst _ _) =≫ fst _ _
    simp [cornerValue] at h
    exact h
  · have h := (e =≫ snd _ _) =≫ fst _ _
    simp [cornerValue] at h
    exact h
  · have h := (e =≫ fst _ _) =≫ snd _ _
    simp [cornerValue] at h
    exact h
  · have h := (e =≫ snd _ _) =≫ snd _ _
    simp [cornerValue] at h
    exact h

/-- The corners of the sides in the first direction. -/
theorem precomp_cornerRows : mapSpace.precomp cornerRows Z ≫ cornerValue Z =
    pairValue Z (Local.Index.mk 1 (cellIndex 1 0)) ≫ edgeVertices (diagramCells Z) := by
  have key : ∀ p : Fin 2 × Fin 2,
      mapSpace.precomp cornerRows Z ≫ mapSpace.precomp (Local.sigmaι p) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex 0 0))).hom =
      mapSpace.precomp (Local.sigmaι p.2) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex 1 0))).hom ≫
          Z.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
            ((SimplexCategory.const ⦋0⦌ ⦋1⦌ p.1, 𝟙 ⦋0⦌) :
              ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)))) := fun p => by
    rw [← Category.assoc, ← Canon.mapSpace.precomp_comp]
    refine Eq.trans ?_ (congrArg (mapSpace.precomp _ Z ≫ ·)
      (precomp_valueAt Z _))
    rw [← Category.assoc, ← Canon.mapSpace.precomp_comp]
    rfl
  ext : 2 <;> simp [cornerValue, pairValue]
  exacts [key (0, 0), key (1, 0), key (0, 1), key (1, 1)]

/-- The corners of the sides in the second direction. -/
theorem precomp_cornerColumns : mapSpace.precomp cornerColumns Z ≫ cornerValue Z =
    pairValue Z (Local.Index.mk 1 (cellIndex 0 1)) ≫ columnVertices (diagramCells Z) := by
  have key : ∀ p : Fin 2 × Fin 2,
      mapSpace.precomp cornerColumns Z ≫ mapSpace.precomp (Local.sigmaι p) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex 0 0))).hom =
      mapSpace.precomp (Local.sigmaι p.1) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex 0 1))).hom ≫
          Z.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
            ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ p.2) :
              ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋1⦌)))) := fun p => by
    rw [← Category.assoc, ← Canon.mapSpace.precomp_comp]
    refine Eq.trans ?_ (congrArg (mapSpace.precomp _ Z ≫ ·)
      (precomp_valueAt Z _))
    rw [← Category.assoc, ← Canon.mapSpace.precomp_comp]
    rfl
  ext : 2 <;> simp [cornerValue, pairValue]
  exacts [key (0, 0), key (1, 0), key (0, 1), key (1, 1)]

variable {Z}

/-- Restriction of edges to their ends is a fibration. -/
theorem fibration_squareColumns_objects (hF : Canon.IsInjectivelyFibrant Z) :
    Fibration (squareColumns (diagramCells Z) (op ⦋0⦌)) := by
  let f (v : Fin 2) : Local.Index.mk 1 (cellIndex 1 0) ⟶ Local.Index.mk 1 (cellIndex 0 0) :=
    Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 ⦋0⦌) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)))
  let s := Local.sigmaDesc fun v : Fin 2 => Local.corepMap (f v)
  have : Mono s := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 (by
      rintro ⟨v, g⟩ ⟨v', g'⟩ e
      have e' : f v ≫ g = f v' ≫ g' := e
      obtain rfl : v = v' := congrArg (fun z => Local.vertexMap z 0 0) e'
      refine congrArg (Sigma.mk v) (Prod.ext ((Category.id_comp _).symm.trans
        ((congrArg Prod.fst e').trans (Category.id_comp _))) (Quiver.Hom.unop_inj (funext fun i =>
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_)))))
      fin_cases i <;> exact Subsingleton.elim (α := Fin 1) _ _)
  have := Canon.mapSpace.fibration_precomp s hF
  have := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 0 0))
  have key : ∀ v, (valueAt Z (Local.Index.mk 1 (cellIndex 1 0))).inv ≫ mapSpace.precomp s Z ≫
      mapSpace.precomp (Local.sigmaι v) Z ≫ (valueAt Z (Local.Index.mk 1 (cellIndex 0 0))).hom =
        Z.map (f v) := fun v => by
    rw [Iso.inv_comp_eq, ← precomp_valueAt Z (f v), ← Category.assoc,
      ← Canon.mapSpace.precomp_comp]
    rfl
  have h : Fibration ((valueAt Z (Local.Index.mk 1 (cellIndex 1 0))).inv ≫ mapSpace.precomp s Z ≫
      pairValue Z (Local.Index.mk 1 (cellIndex 0 0))) := inferInstance
  have e : squareColumns (diagramCells Z) (op ⦋0⦌) =
      (valueAt Z (Local.Index.mk 1 (cellIndex 1 0))).inv ≫ mapSpace.precomp s Z ≫
        pairValue Z (Local.Index.mk 1 (cellIndex 0 0)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (lift_fst _ _).trans ((key 0).symm.trans ?_)
      simp only [pairValue, comp_lift]
      exact (lift_fst _ _).symm
    · refine (lift_snd _ _).trans ((key 1).symm.trans ?_)
      simp only [pairValue, comp_lift]
      exact (lift_snd _ _).symm
  exact e ▸ h

/-- Restriction of squares to their boundaries is a fibration. -/
theorem fibration_squareBoundary (hF : Canon.IsInjectivelyFibrant Z) :
    Fibration (squareBoundary Z) :=
  have := Canon.mapSpace.fibration_precomp
    (Local.part (Local.boundary 1 Local.unitIndex)).ι hF
  inferInstance

/-- **The boundary of a square.**  Maps out of the boundary of the unit cell form the homotopy
pullback of the pairs of opposite sides over the corners. -/
theorem isHomotopyPullback_boundary (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsHomotopyPullback (boundaryRows Z) (boundaryColumns Z) (edgeVertices (diagramCells Z))
      (columnVertices (diagramCells Z)) := by
  have hK := fun a b => hF.kanComplex_obj (Local.Index.mk 1 (cellIndex a b))
  have k10 : SSet.KanComplex ((diagramCells Z _⦋1⦌) _⦋0⦌) := hK 1 0
  have k01 : SSet.KanComplex ((diagramCells Z _⦋0⦌) _⦋1⦌) := hK 0 1
  have k00 : SSet.KanComplex ((diagramCells Z _⦋0⦌) _⦋0⦌) := hK 0 0
  have := kanComplex_tensor ((diagramCells Z _⦋1⦌) _⦋0⦌) ((diagramCells Z _⦋1⦌) _⦋0⦌)
  have := kanComplex_tensor ((diagramCells Z _⦋0⦌) _⦋1⦌) ((diagramCells Z _⦋0⦌) _⦋1⦌)
  have := kanComplex_tensor ((diagramCells Z _⦋0⦌) _⦋0⦌) ((diagramCells Z _⦋0⦌) _⦋0⦌)
  have := kanComplex_tensor ((diagramCells Z _⦋0⦌) _⦋0⦌ ⊗ (diagramCells Z _⦋0⦌) _⦋0⦌)
    ((diagramCells Z _⦋0⦌) _⦋0⦌ ⊗ (diagramCells Z _⦋0⦌) _⦋0⦌)
  have := fibration_squareColumns_objects hF
  have : Fibration (edgeVertices (diagramCells Z)) :=
    fibration_tensorHom (squareColumns (diagramCells Z) (op ⦋0⦌))
      (squareColumns (diagramCells Z) (op ⦋0⦌))
  have := kanComplex_tensor (Z.obj (Local.Index.mk 1 (cellIndex 1 0)))
    (Z.obj (Local.Index.mk 1 (cellIndex 1 0)))
  have := kanComplex_tensor (Z.obj (Local.Index.mk 1 (cellIndex 0 1)))
    (Z.obj (Local.Index.mk 1 (cellIndex 0 1)))
  have pb := (mapSpace.isPullback_precomp isPushout_rim Z).flip
  have := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 1 0))
  have := isIso_pairValue Z (Local.Index.mk 1 (cellIndex 0 1))
  have := mono_cornerValue Z
  have h₀ : IsPullback (mapSpace.precomp rimRows Z) (mapSpace.precomp rimColumns Z)
      (mapSpace.precomp cornerRows Z ≫ cornerValue Z)
      (mapSpace.precomp cornerColumns Z ≫ cornerValue Z) :=
    ⟨⟨by rw [reassoc_of% pb.w]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => pb.lift s.fst s.snd
        ((cancel_mono (cornerValue Z)).1 (by simpa only [Category.assoc] using s.condition)))
      (fun s => pb.lift_fst _ _ _) (fun s => pb.lift_snd _ _ _)
      fun s m h₁ h₂ => pb.hom_ext (h₁.trans (pb.lift_fst _ _ _).symm)
        (h₂.trans (pb.lift_snd _ _ _).symm)⟩⟩
  have h₁ : IsPullback (mapSpace.precomp rimRows Z ≫ pairValue Z _)
      (mapSpace.precomp rimColumns Z ≫ pairValue Z _) (edgeVertices (diagramCells Z))
      (columnVertices (diagramCells Z)) :=
    h₀.of_iso (Iso.refl _) (asIso (pairValue Z _)) (asIso (pairValue Z _)) (Iso.refl _)
      (Category.id_comp _).symm (Category.id_comp _).symm
      ((Category.comp_id _).trans (precomp_cornerRows Z))
      ((Category.comp_id _).trans (precomp_cornerColumns Z))
  have h₂ := isHomotopyPullback_comp_of_isWeakEquivalence
    (isHomotopyPullback_of_isPullback_of_fibration_left
      (X := (diagramCells Z _⦋1⦌) _⦋0⦌ ⊗ (diagramCells Z _⦋1⦌) _⦋0⦌)
      (Y := (diagramCells Z _⦋0⦌) _⦋1⦌ ⊗ (diagramCells Z _⦋0⦌) _⦋1⦌) (f := edgeVertices _) h₁)
    ((Bridge.isWeakEquivalence_iff _).1 (isLocal_rim.isWeakEquivalence_precomp_of_fibrant hF
      (Local.isTarget_of_isSymmetricMonoidalComplete hZ)))
  have side : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌) (h) {ι : Type}
      (X : ι → Local.Diagram 2) (t : ι) (m : Local.sigmaDiagram X ⟶ (Local.part rim).toDiagram)
      (c : Local.corep (Local.Index.mk 1 (cellIndex a b)) ⟶ X t),
      (c ≫ Local.sigmaι t ≫ m) ≫ Local.Sub.homOfLE (Local.part_mono rim_le) = sideMap α β h →
      mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono rim_le)) Z ≫ mapSpace.precomp m Z ≫
        mapSpace.precomp (Local.sigmaι t) Z ≫ mapSpace.precomp c Z ≫
          (valueAt Z (Local.Index.mk 1 (cellIndex a b))).hom =
      mapSpace.precomp (sideMap α β h) Z ≫ (valueAt Z (Local.Index.mk 1 (cellIndex a b))).hom := by
    intro a b α β h ι X t m c e
    rw [← e]
    simp only [Canon.mapSpace.precomp_comp, Category.assoc]
  have er : mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono rim_le)) Z ≫
      mapSpace.precomp rimRows Z ≫ pairValue Z _ = boundaryRows Z := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine Eq.trans ?_ ((side _ _ (.inr (not_surjective_const 0)) _ (0 : Fin 2) rimRows (𝟙 _)
        (by rw [Category.id_comp]; rfl)).trans (lift_fst _ _).symm)
      simp [pairValue, Canon.mapSpace.precomp_id]
    · refine Eq.trans ?_ ((side _ _ (.inr (not_surjective_const 1)) _ (1 : Fin 2) rimRows (𝟙 _)
        (by rw [Category.id_comp]; rfl)).trans (lift_snd _ _).symm)
      simp [pairValue, Canon.mapSpace.precomp_id]
  have ec : mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono rim_le)) Z ≫
      mapSpace.precomp rimColumns Z ≫ pairValue Z _ = boundaryColumns Z := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine Eq.trans ?_ ((side _ _ (.inl (not_surjective_const 0)) _ (0 : Fin 2) rimColumns (𝟙 _)
        (by rw [Category.id_comp]; rfl)).trans (lift_fst _ _).symm)
      simp [pairValue, Canon.mapSpace.precomp_id]
    · refine Eq.trans ?_ ((side _ _ (.inl (not_surjective_const 1)) _ (1 : Fin 2) rimColumns (𝟙 _)
        (by rw [Category.id_comp]; rfl)).trans (lift_snd _ _).symm)
      simp [pairValue, Canon.mapSpace.precomp_id]
  exact (congrArg₂ (fun a b => IsHomotopyPullback a b _ _) er ec).mp h₂

/-- The sides of the boundary of a box of the configuration are the values there. -/
theorem sideValue_precomp {s : LowerSet (Local.Face 1 Local.pairIndex)}
    {v : ∀ i : Fin 2,
      Fin ((Local.unitIndex i).len + 1) ↪o Fin ((Local.pairIndex i).len + 1)}
    {w : (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram ⟶ (Local.part s).toDiagram}
    (hw : w ≫ (Local.part s).ι = (Local.part (Local.boundary 1 Local.unitIndex)).ι ≫
      Local.faceMap v (Function.Embedding.refl (Fin 1)))
    (o : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌) {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) {α' : ⦋a⦌ ⟶ ⦋3⦌}
    {β' : ⦋b⦌ ⟶ ⦋2⦌} (hα : ∀ x, α'.toOrderHom x = v 0 (α.toOrderHom x))
    (hβ : ∀ x, β'.toOrderHom x = v 1 (β.toOrderHom x))
    (h' : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α' β') ∈ s) :
    (sideValue Z α β h).app _ ((mapSpace.precomp w Z).app _ o) = cellValue o α' β' h' := by
  let g : Local.unitIndex ⟶ Local.pairIndex := fun i => SimplexCategory.Hom.mk (v i).toOrderHom
  have e : Local.faceHom v (Function.Embedding.refl (Fin 1)) ≫ squareFace α β ≫ 𝟙 _ =
      pairFace α' β' := by
    rw [Local.faceHom_refl v g fun _ _ => rfl, Category.comp_id]
    refine (Local.vertexIndex_comp 1 _ _).trans (congrArg (Local.vertexIndex 1) (funext fun i =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))
    fin_cases i
    exacts [(hα x).symm, (hβ x).symm]
  refine congrArg (fun t => (o.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app hw (Local.Index.mk 1 (cellIndex a b))) (op ⦋0⦌))
    (((sideMap α β h).app _).app (op ⦋0⦌) (𝟙 (Local.Index.mk 1 (cellIndex a b))))).trans e

end CobordismLow.DimensionTwo.DualPart

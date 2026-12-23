import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull

/-!
# Pins with labels

In the pinned space of a bisimplicial space the vertices carry points of level `(0, 0)` as marks.
With labels, which name points not necessarily injectively, one gets the full part on chosen
objects in which two labels of one point stay two objects.  A further label per vertex may be
added to the marks along any family, row by row, and an injective map of labels is an inclusion
of components containing the arrows and triangles between its labels.

## Main definitions and results

* `CobordismProgram.Noncompact.labelledPins`, `labelMap`, `labelsToMarks`
* `CobordismProgram.Noncompact.labelSection`: labels added row by row.
* `CobordismProgram.Noncompact.isAdjunctionCell_of_labelMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

noncomputable section

namespace CobordismProgram.Noncompact

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}

/-- The maps of families of labels. -/
abbrev labelRows (g : S → S') : vertexRows (discreteSpace S) ⟶ vertexRows (discreteSpace S') :=
  vertexRowsMap ((Functor.const _).map (discrete.map (↾g)))

/-- Labels go to their points. -/
abbrev labelLeg (π : S → levelPoint Y 0) : vertexRows (discreteSpace S) ⟶ vertexRows (Y _⦋0⦌) :=
  labelRows π ≫ markLeg Y

/-- A bisimplicial space with labels of the vertices and paths to their points. -/
def labelledPins (π : S → levelPoint Y 0) : SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows (vertexLeg Y) (labelLeg π)

variable {π : S → levelPoint Y 0} {π' : S' → levelPoint Y 0}

variable (π) in
/-- Labels give marks. -/
def labelsToMarks : labelledPins π ⟶ pinned Y :=
  hoPullbackRows.map (𝟙 _) (labelRows π) (𝟙 _) (by simp) (Category.comp_id _)

/-- Maps of labels compose. -/
theorem labelLeg_comp (g : S → S') (hg : π' ∘ g = π) :
    labelLeg π ≫ 𝟙 _ = labelRows g ≫ labelLeg π' := by
  subst hg
  rfl

/-- A map of labels over the points. -/
def labelMap (g : S → S') (hg : π' ∘ g = π) : labelledPins π ⟶ labelledPins π' :=
  hoPullbackRows.map (𝟙 _) (labelRows g) (𝟙 _) (by simp) (labelLeg_comp g hg)

variable (π) in
/-- The labels of the vertices. -/
def labelsLeg : labelledPins π ⟶ vertexRows (discreteSpace S) :=
  hoPullbackRows.snd _ _

/-- The labels of the vertices of a point. -/
abbrev labelsOf {a b : SimplexCategoryᵒᵖ} (x : (((labelledPins π).obj a).obj b) _⦋0⦌) :
    Fin (a.unop.len + 1) → S :=
  (((labelsLeg π).app a).app b).app (op ⦋0⦌) x

/-- The labels do not change along operators of the second direction. -/
theorem labelsOf_map {a b b' : SimplexCategoryᵒᵖ} (θ : b ⟶ b')
    (x : (((labelledPins π).obj a).obj b) _⦋0⦌) :
    labelsOf ((((labelledPins π).obj a).map θ).app (op ⦋0⦌) x) = labelsOf x :=
  congrArg (fun t => t.app (op ⦋0⦌) x) (((labelsLeg π).app a).naturality θ)

/-- The labels go along maps of labels. -/
theorem labelsOf_labelMap (g : S → S') (hg : π' ∘ g = π) {a b : SimplexCategoryᵒᵖ}
    (x : (((labelledPins π).obj a).obj b) _⦋0⦌) :
    labelsOf ((((labelMap g hg).app a).app b).app (op ⦋0⦌) x) = g ∘ labelsOf x :=
  congrArg (fun t => t.app (op ⦋0⦌) x) (hoPullback.map_snd _ _ _
    (congrArg (fun t => (t.app a).app b) (by simp : vertexLeg Y ≫ 𝟙 _ = 𝟙 _ ≫ vertexLeg Y))
    (congrArg (fun t => (t.app a).app b) (labelLeg_comp g hg)))

variable {g : S → S'} (hg : π' ∘ g = π) (hinj : Function.Injective g)

include hinj in
/-- An injective map of families of labels is an inclusion of components. -/
theorem isComponentInclusion_labelRows (a b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion (((labelRows g).app a).app b) where
  injective _ x y h := funext fun v => hinj (congrFun h v)
  mem_range := by
    rintro m s v ⟨x, hx⟩
    exact ⟨x, hx⟩

include hg hinj in
/-- An injective map of labels is levelwise an inclusion of components. -/
theorem isComponentInclusion_labelMap (a b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion (((labelMap g hg).app a).app b) :=
  (IsComponentInclusion.of_isIso _).hoPullback_map (isComponentInclusion_labelRows hinj a b)
    (.of_isIso _)
    (congrArg (fun t => (t.app a).app b) (by simp : vertexLeg Y ≫ 𝟙 _ = 𝟙 _ ≫ vertexLeg Y))
    (congrArg (fun t => (t.app a).app b) (labelLeg_comp g hg))

include hinj in
/-- The image of an injective map of labels consists of the points with these labels. -/
theorem mem_range_labelMap {a b : SimplexCategoryᵒᵖ}
    (x : (((labelledPins π').obj a).obj b) _⦋0⦌) :
    x ∈ Set.range ((((labelMap g hg).app a).app b).app (op ⦋0⦌)) ↔
      ∀ v, labelsOf x v ∈ Set.range g := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩ v
    exact ⟨labelsOf y v, (congrFun (labelsOf_labelMap g hg y) v).symm⟩
  choose l hl using h
  obtain ⟨k, hk⟩ := IsComponentInclusion.exists_lift_hoPullback
    (IsComponentInclusion.of_isIso (𝟙 ((Y.obj a).obj b))) (isComponentInclusion_labelRows hinj a b)
    (.of_isIso (𝟙 _))
    (congrArg (fun t => (t.app a).app b) (by simp : vertexLeg Y ≫ 𝟙 _ = 𝟙 _ ≫ vertexLeg Y))
    (congrArg (fun t => (t.app a).app b) (labelLeg_comp g hg))
    (SSet.yonedaEquiv.symm x) (fun t => ⟨_, rfl⟩)
    fun t => ⟨l, (funext hl).trans (((congrArg (fun k : Δ[0] ⟶ _ => k.app (op ⦋0⦌) t)
      (symm_comp_eq_const x (((labelsLeg π').app a).app b))).trans
        (const_app_vertex _ t)).symm)⟩
  exact ⟨SSet.yonedaEquiv k, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))⟩

/-- The rows of labelled pins are Segal spaces. -/
theorem isSegalSpace_labelledPins_row (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((labelledPins π).obj a) :=
  isSegalSpace_hoPullbackFunctor _ _ (hrows a)
    (isSegalSpace_comp_vertexPower_obj (hrows _) a)
    (isSegalSpace_comp_vertexPower_obj (isSegalSpace_discreteSpace _) a)

include hg hinj in
/-- An adjunction cell whose labels come from fewer labels is one over these. -/
theorem isAdjunctionCell_of_labelMap (hrows : ∀ a, IsSegalSpace (Y.obj a))
    {ω : levelPoint (labelledPins π) 4}
    (h : AdmitsAdjoints.IsAdjunctionCell (labelledPins π') (mapPoint (labelMap g hg) ω)) :
    AdmitsAdjoints.IsAdjunctionCell (labelledPins π) ω := by
  refine isAdjunctionCell_of_componentInclusion
    (fun a b => isComponentInclusion_labelMap hg hinj a b)
    (fun a b => (isSegalSpace_labelledPins_row hrows a).kanComplex_obj b)
    (fun a e h₀ _ => (mem_range_labelMap hg hinj e).2 fun v => ?_)
    (fun a t ht => (mem_range_labelMap hg hinj t).2 fun v => ?_) h
  · exact congrFun (labelsOf_map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) v ▸
      (mem_range_labelMap hg hinj _).1 h₀ v
  · exact congrFun (labelsOf_map (SimplexCategory.δ (0 : Fin 3)).op t) v ▸
      (mem_range_labelMap hg hinj _).1 (ht 0) v

section Section

variable (Y) (L : Type u)

/-- The points with a label. -/
abbrev pointOfPair : levelPoint Y 0 × L → levelPoint Y 0 :=
  Prod.fst

variable {Y L}

/-- A family of further labels added to the families of marks. -/
def pairRows (a : SimplexCategoryᵒᵖ) (l : Fin (a.unop.len + 1) → L) :
    (vertexRows (discreteSpace (levelPoint Y 0))).obj a ⟶
      (vertexRows (discreteSpace (levelPoint Y 0 × L))).obj a where
  app _ := { app := fun _ => ↾fun x v => (x v, l v) }

/-- Further labels added to the marks of the points of one row. -/
def labelSection (a : SimplexCategoryᵒᵖ) (l : Fin (a.unop.len + 1) → L) :
    (pinned Y).obj a ⟶ (labelledPins (pointOfPair Y L)).obj a :=
  hoPullbackFunctor.map (𝟙 _) (pairRows a l) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)

/-- Adding labels commutes with operators. -/
theorem map_comp_labelSection {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a')
    (l : Fin (a.unop.len + 1) → L) :
    (pinned Y).map θ ≫ labelSection a' (l ∘ θ.unop.toOrderHom) =
      labelSection a l ≫ (labelledPins (pointOfPair Y L)).map θ := by
  exact hoPullbackFunctor.map_comp_eq ((vertexLeg Y).naturality θ).symm
    ((markLeg Y).naturality θ).symm _ _ _ _ ((vertexLeg Y).naturality θ).symm
    ((labelLeg (pointOfPair Y L)).naturality θ).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The labels of a labelled point. -/
theorem labelsOf_labelSection {a b : SimplexCategoryᵒᵖ} (l : Fin (a.unop.len + 1) → L)
    (x : (((pinned Y).obj a).obj b) _⦋0⦌) (v : Fin (a.unop.len + 1)) :
    labelsOf (((labelSection a l).app b).app (op ⦋0⦌) x) v =
      ((((marksLeg Y).app a).app b).app (op ⦋0⦌) x v, l v) :=
  congrFun (congrArg (fun t => t.app (op ⦋0⦌) x) (hoPullback.map_snd
    (f := ((vertexLeg Y).app a).app b) (g := ((markLeg Y).app a).app b)
    (f' := ((vertexLeg Y).app a).app b) (g' := ((labelLeg (pointOfPair Y L)).app a).app b)
    (𝟙 _) ((pairRows a l).app b) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _))) v

/-- An injective map of labels which keeps the points adds labels to the marks. -/
theorem labelMap_eq_labelSection {g : S → levelPoint Y 0 × L} (hg : pointOfPair Y L ∘ g = π)
    {a b : SimplexCategoryᵒᵖ} (x : (((labelledPins π).obj a).obj b) _⦋0⦌) :
    (((labelMap g hg).app a).app b).app (op ⦋0⦌) x =
      ((labelSection a fun v => (g (labelsOf x v)).2).app b).app (op ⦋0⦌)
        ((((labelsToMarks π).app a).app b).app (op ⦋0⦌) x) := by
  let l : Fin (a.unop.len + 1) → L := fun v => (g (labelsOf x v)).2
  let F := ((vertexLeg Y).app a).app b
  let Gπ := ((labelLeg π).app a).app b
  let G := ((labelLeg (pointOfPair Y L)).app a).app b
  let M := ((markLeg Y).app a).app b
  let γ : ((vertexRows (Y _⦋0⦌)).obj a).obj b ⟶ _ := 𝟙 _
  let α : (Y.obj a).obj b ⟶ _ := 𝟙 _
  have ef : F ≫ γ = α ≫ F := (Category.comp_id _).trans (Category.id_comp _).symm
  have e₁ : Gπ ≫ γ = ((labelRows g).app a).app b ≫ G :=
    congrArg (fun t => (t.app a).app b) (labelLeg_comp g hg)
  have e₂ : Gπ ≫ γ = ((labelRows π).app a).app b ≫ M := Category.comp_id _
  have e₃ : M ≫ γ = (pairRows a l).app b ≫ G := Category.comp_id _
  let φ₁ : hoPullback F Gπ ⟶ hoPullback F G := hoPullback.map α _ γ ef e₁
  let φ₂ : hoPullback F Gπ ⟶ hoPullback F M := hoPullback.map α _ γ ef e₂
  let φ₃ : hoPullback F M ⟶ hoPullback F G := hoPullback.map α _ γ ef e₃
  let z : (hoPullback F Gπ) _⦋0⦌ := x
  have key : φ₁.app (op ⦋0⦌) z = φ₃.app (op ⦋0⦌) (φ₂.app (op ⦋0⦌) z) := by
    rw [← NatTrans.comp_app_apply]
    refine eq_of_const_eq (((SSet.const_comp z φ₁).symm.trans ?_).trans
      (SSet.const_comp z (φ₂ ≫ φ₃)))
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [φ₁, φ₂, φ₃, Category.assoc, hoPullback.map_fst, α,
        Category.comp_id]
    · have hs : φ₁ ≫ hoPullback.snd F G = hoPullback.snd F Gπ ≫ ((labelRows g).app a).app b :=
        hoPullback.map_snd _ _ _ _ _
      have hs' : (φ₂ ≫ φ₃) ≫ hoPullback.snd F G = hoPullback.snd F Gπ ≫
          ((labelRows π).app a).app b ≫ (pairRows a l).app b := by
        simp only [φ₂, φ₃, Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc]
      rw [Category.assoc, Category.assoc, hs, hs', SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (funext fun v => Prod.ext (congrFun hg (labelsOf x v)) rfl)
    · simp only [φ₁, φ₂, φ₃, Category.assoc, hoPullback.map_path, γ,
        CategoryTheory.Functor.map_id, Category.comp_id]
  exact key

end Section

end CobordismProgram.Noncompact

import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo

/-!
# Arrows out of the point

The corepresented diagrams of the first row, an arrow with collapsed source, and the forks which
compare maps out of it: a triangle whose first edge is collapsed compares the third edge with the
second one, and a cylinder compares its two ends.

## Main definitions

* `CobordismProgram.Retract.rowMap r g`: the maps of corepresented diagrams of the first row.
* `CobordismProgram.Retract.pointedArrow n`: the arrow with collapsed source.
* `CobordismProgram.Retract.triangleShort n`, `triangleLong n`: the two edges.

## Main results

* `CobordismProgram.Retract.isEquivFor_triangleLong`: from the short edge to the long one.
* `CobordismProgram.Retract.isEquivFor_cylinder`: from one end to the other.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local CobordismLow.Local.DiagonalCylinder

noncomputable section

namespace CobordismProgram.Retract

variable {n : ℕ} {r : ℕ} {a b c : SimplexCategory}

/-- The index of `r` labels over `a` intervals in the first direction. -/
abbrev rowIndex (n r : ℕ) (a : SimplexCategory) : Index (n + 1) :=
  Index.mk r ((consFunctor n).obj (a, zeroIndex n))

/-- The diagram it corepresents. -/
abbrev row (n r : ℕ) (a : SimplexCategory) : Diagram (n + 1) := corep (rowIndex n r a)

/-- The map of rows of a map of the first entries. -/
def rowMap (n r : ℕ) (g : a ⟶ b) : row n r a ⟶ row n r b :=
  corepMap (vertexIndex r ((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map g)))

/-- Maps of rows compose. -/
theorem rowMap_comp (g : a ⟶ b) (g' : b ⟶ c) :
    rowMap n r g ≫ rowMap n r g' = rowMap n r (g ≫ g') := by
  rw [rowMap, rowMap, rowMap, corepMap_comp, vertexIndex_comp, Functor.map_comp]
  exact congrArg (fun u => corepMap (vertexIndex r u)) ((consFunctor n).map_comp _ _).symm

/-- The map of rows of an identity. -/
theorem rowMap_id (a : SimplexCategory) : rowMap n r (𝟙 a) = 𝟙 _ := by
  rw [rowMap, CategoryTheory.Functor.map_id]
  refine (congrArg (fun u => corepMap (vertexIndex r u)) ((consFunctor n).map_id _)).trans ?_
  exact NatTrans.ext (funext fun d => by ext l f; exact Category.id_comp f)

/-- Rows of split monomorphisms are monomorphisms. -/
theorem mono_rowMap {g : a ⟶ b} {g' : b ⟶ a} (h : g ≫ g' = 𝟙 a) : Mono (rowMap n r g) :=
  mono_of_mono_fac (show rowMap n r g ≫ rowMap n r g' = 𝟙 _ by rw [rowMap_comp, h, rowMap_id])

/-- The source of an arrow. -/
abbrev sourceEnd : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0

/-- The target of an arrow. -/
abbrev targetEnd : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1

/-- The projection of an arrow. -/
abbrev arrowEnd : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0

instance : Mono (rowMap n r sourceEnd) :=
  mono_rowMap (g' := arrowEnd) (by decide)

instance : Mono (rowMap n r targetEnd) :=
  mono_rowMap (g' := arrowEnd) (by decide)

instance : Mono (rowMap n r (SimplexCategory.δ (2 : Fin 3))) :=
  mono_rowMap (g' := SimplexCategory.σ 1) (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2)))

/-- The arrow with collapsed source. -/
abbrev pointedArrow (n : ℕ) : Diagram (n + 1) := collapse (rowMap n 1 sourceEnd)

/-- The triangle with collapsed first edge. -/
abbrev pointedTriangle (n : ℕ) : Diagram (n + 1) :=
  collapse (rowMap n 1 (SimplexCategory.δ (2 : Fin 3)))

/-- The last edge of the triangle. -/
def triangleShort (n : ℕ) : pointedArrow n ⟶ pointedTriangle n :=
  collapseMap (rowMap n 1 targetEnd) (rowMap n 1 (SimplexCategory.δ (0 : Fin 3)))
    (by rw [rowMap_comp, rowMap_comp]; exact congrArg (rowMap n 1) (by decide))

/-- The long edge of the triangle. -/
def triangleLong (n : ℕ) : pointedArrow n ⟶ pointedTriangle n :=
  collapseMap (rowMap n 1 sourceEnd) (rowMap n 1 (SimplexCategory.δ (1 : Fin 3)))
    (by rw [rowMap_comp, rowMap_comp]; exact congrArg (rowMap n 1) (by decide))

/-- Two edges with a common end. -/
abbrev spine (n : ℕ) : Diagram (n + 1) := pushout (rowMap n 1 sourceEnd) (rowMap n 1 targetEnd)

/-- The two edges in the triangle. -/
def spineMap (n : ℕ) : spine n ⟶ row n 1 ⦋2⦌ :=
  pushout.desc (rowMap n 1 (SimplexCategory.δ (0 : Fin 3)))
    (rowMap n 1 (SimplexCategory.δ (2 : Fin 3)))
    (by rw [rowMap_comp, rowMap_comp]; exact congrArg (rowMap n 1) (by decide))

/-- The Segal square of the first row. -/
theorem isHomotopyPullback_row {N : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)} (hC : IsTarget C) :
    IsHomotopyPullback
      ((Functor.uncurry.obj C).map (vertexIndex 1 ((consFunctor N).map
        ((Prod.sectL SimplexCategory (zeroIndex N)).map (SimplexCategory.δ (2 : Fin 3))))))
      ((Functor.uncurry.obj C).map (vertexIndex 1 ((consFunctor N).map
        ((Prod.sectL SimplexCategory (zeroIndex N)).map (SimplexCategory.δ (0 : Fin 3))))))
      ((Functor.uncurry.obj C).map (vertexIndex 1 ((consFunctor N).map
        ((Prod.sectL SimplexCategory (zeroIndex N)).map targetEnd))))
      ((Functor.uncurry.obj C).map (vertexIndex 1 ((consFunctor N).map
        ((Prod.sectL SimplexCategory (zeroIndex N)).map sourceEnd)))) := by
  let P (F : SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory)) : Prop :=
    IsHomotopyPullback
      ((Functor.uncurry.obj C).map (vertexIndex 1 (F.map
        (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)))))
      ((Functor.uncurry.obj C).map (vertexIndex 1 (F.map
        (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl))))
      ((Functor.uncurry.obj C).map (vertexIndex 1 (F.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)))))
      ((Functor.uncurry.obj C).map (vertexIndex 1 (F.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))))
  have h : P (sliceFunctor 0 (zeroIndex (N + 1))) :=
    isHomotopyPullback_levels hC 1 0 (zeroIndex (N + 1)) 1 1
  rw [sliceFunctor_zero_eq] at h
  have e₁ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) =
      SimplexCategory.δ (2 : Fin 3) := by decide
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl =
      SimplexCategory.δ (0 : Fin 3) := by decide
  have h' : P (Prod.sectL SimplexCategory (zeroIndex N) ⋙ consFunctor N) := h
  simp only [P, e₁, e₂] at h'
  exact h'

/-- The two edges are local in the triangle. -/
theorem isLocal_spineMap : IsLocal (spineMap n) :=
  isLocal_of_isHomotopyPullback (IsPushout.of_hasPushout _ _) _ fun C hC ↦ by
    let Z := model C
    let g {a b : SimplexCategory} (u : a ⟶ b) :=
      vertexIndex 1 ((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map u))
    have hcomm {a b : SimplexCategory} (u : a ⟶ b) :
        levelMap C (rowIndex n 1 b) ≫ Canon.mapSpace.precomp (rowMap n 1 u) Z =
          (Functor.uncurry.obj C).map (g u) ≫ levelMap C (rowIndex n 1 a) :=
      levelMap_naturality _
    have hlm (d : Index (n + 1)) : HigherCat.IsWeakEquivalence (levelMap C d) :=
      (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_levelMap C d)
    rw [spineMap, pushout.inl_desc, pushout.inr_desc]
    exact (isHomotopyPullback_iff_of_isWeakEquivalence (hlm _) (hlm _) (hlm _) (hlm _)
      (hcomm _).symm (hcomm _).symm (hcomm _).symm (hcomm _).symm
      (isHomotopyPullback_row hC).w
      ((Canon.mapSpace.precomp_comp _ _ Z).symm.trans (Eq.trans
        (congrArg (fun u => Canon.mapSpace.precomp u Z) ((rowMap_comp _ _).trans
          ((congrArg (rowMap n 1) (by decide)).trans (rowMap_comp _ _).symm)))
        (Canon.mapSpace.precomp_comp _ _ Z)))).1
      (isHomotopyPullback_row hC)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- The short edge of the triangle is an equivalence. -/
theorem isEquivFor_triangleShort (hC : IsTarget C) : IsEquivFor C (triangleShort n) := by
  let ι₁ : row n 1 ⦋1⦌ ⟶ spine n := pushout.inl _ _
  let ι₂ : row n 1 ⦋1⦌ ⟶ spine n := pushout.inr _ _
  have hι₂ : ι₂ ≫ spineMap n = rowMap n 1 (SimplexCategory.δ (2 : Fin 3)) := pushout.inr_desc _ _ _
  have : Mono ι₂ := mono_of_mono_fac hι₂
  have w₀ : rowMap n 1 sourceEnd ≫ ι₁ = rowMap n 1 targetEnd ≫ ι₂ := pushout.condition
  let u : pointedArrow n ⟶ collapse ι₂ := collapseMap (rowMap n 1 targetEnd) ι₁ w₀
  let v₀ : spine n ⟶ pointedArrow n :=
    pushout.desc (pushout.inl _ _) (toPoint _ ≫ pushout.inr _ _) (by
      rw [pushout.condition, ← Category.assoc]
      exact congrArg (· ≫ _) (point_hom_ext _ _))
  have hv₁ : ι₁ ≫ v₀ = pushout.inl _ _ := pushout.inl_desc _ _ _
  have hv₂ : ι₂ ≫ v₀ = toPoint _ ≫ pushout.inr _ _ := pushout.inr_desc _ _ _
  let v : collapse ι₂ ⟶ pointedArrow n := pushout.desc v₀ (pushout.inr _ _) hv₂
  have hv₀ : pushout.inl ι₂ (toPoint _) ≫ v = v₀ := pushout.inl_desc _ _ _
  have hv : pushout.inr ι₂ (toPoint _) ≫ v = pushout.inr _ _ := pushout.inr_desc _ _ _
  have huv : u ≫ v = 𝟙 _ := collapse_hom_ext
    (by rw [← Category.assoc, inl_collapseMap, Category.assoc, hv₀, hv₁, Category.comp_id])
    (by rw [← Category.assoc, inr_collapseMap, hv, Category.comp_id])
  have hvu : v ≫ u = 𝟙 _ := collapse_hom_ext
    (by
      rw [← Category.assoc, hv₀, Category.comp_id]
      refine pushout.hom_ext ?_ ?_
      · show ι₁ ≫ v₀ ≫ u = ι₁ ≫ pushout.inl ι₂ (toPoint _)
        rw [← Category.assoc, hv₁, inl_collapseMap]
      · show ι₂ ≫ v₀ ≫ u = ι₂ ≫ pushout.inl ι₂ (toPoint _)
        rw [← Category.assoc, hv₂, Category.assoc, inr_collapseMap, pushout.condition])
    (by rw [← Category.assoc, hv, inr_collapseMap, Category.comp_id])
  have : IsIso u := ⟨v, huv, hvu⟩
  have hu : IsEquivFor C u := .of_isLocal (isLocal_of_isIso u) hC
  have hm := IsEquivFor.collapse_map (C := C) hC
    (i := ι₂) (i' := rowMap n 1 (SimplexCategory.δ (2 : Fin 3))) (φ := 𝟙 _) (ψ := spineMap n)
    (by rw [hι₂, Category.id_comp]) (.of_isLocal (isLocal_of_isIso _) hC)
    (.of_isLocal isLocal_spineMap hC)
  have e : triangleShort n = u ≫ collapseMap (𝟙 _) (spineMap n)
      (hι₂.trans (Category.id_comp _).symm) := collapse_hom_ext
    (by
      rw [triangleShort, inl_collapseMap, ← Category.assoc, inl_collapseMap, Category.assoc,
        inl_collapseMap, ← Category.assoc]
      exact congrArg (· ≫ _) (pushout.inl_desc _ _ _).symm)
    (by rw [triangleShort, inr_collapseMap, ← Category.assoc, inr_collapseMap, inr_collapseMap])
  exact e ▸ hu.comp hm

/-- A map which sees the short edge as an equivalence sees the long edge as one. -/
theorem isEquivFor_triangleLong (hC : IsTarget C) {Q : Diagram (n + 1)}
    {σ : pointedTriangle n ⟶ Q} (h : IsEquivFor C (triangleShort n ≫ σ)) :
    IsEquivFor C (triangleLong n ≫ σ) := by
  refine IsEquivFor.of_sections hC (s := collapseMap (rowMap n 1 arrowEnd)
    (rowMap n 1 (SimplexCategory.σ (0 : Fin 2)))
    (by rw [rowMap_comp, rowMap_comp]; exact congrArg (rowMap n 1) (by decide)))
    (isEquivFor_triangleShort hC) ?_ ?_ h
  · rw [triangleShort]
    exact collapseMap_comp_eq_id _ _ ((rowMap_comp _ _).trans
      ((congrArg (rowMap n 1) (by decide)).trans (rowMap_id _)))
  · rw [triangleLong]
    exact collapseMap_comp_eq_id _ _ ((rowMap_comp _ _).trans
      ((congrArg (rowMap n 1) (by decide)).trans (rowMap_id _)))

/-- The cylinder over the source of an arrow. -/
abbrev cylinderSource (n : ℕ) :
    row n 1 ⦋0⦌ ⋙ tensorRight Δ[1] ⟶ row n 1 ⦋1⦌ ⋙ tensorRight Δ[1] :=
  Functor.whiskerRight (rowMap n 1 sourceEnd) (tensorRight Δ[1])

instance : Mono (cylinderSource n) :=
  mono_of_mono_fac (show cylinderSource n ≫ Functor.whiskerRight (rowMap n 1 arrowEnd)
      (tensorRight Δ[1]) = 𝟙 _ by
    rw [← Functor.whiskerRight_comp, rowMap_comp,
      show sourceEnd ≫ arrowEnd = 𝟙 _ by decide, rowMap_id, Functor.whiskerRight_id'])

/-- The cylinder over the arrow with collapsed source. -/
abbrev pointedCylinder (n : ℕ) : Diagram (n + 1) := collapse (cylinderSource n)

/-- The start of the cylinder. -/
def cylinderStart (n : ℕ) : pointedArrow n ⟶ pointedCylinder n :=
  collapseMap (start _) (start _) (by ext d l x; rfl)

/-- The end of the cylinder. -/
def cylinderFinish (n : ℕ) : pointedArrow n ⟶ pointedCylinder n :=
  collapseMap (finish _) (finish _) (by ext d l x; rfl)

/-- A map out of the cylinder which sees one end as an equivalence sees the other as one. -/
theorem isEquivFor_cylinder (hC : IsTarget C) {Q : Diagram (n + 1)}
    {γ : pointedCylinder n ⟶ Q} :
    IsEquivFor C (cylinderStart n ≫ γ) ↔ IsEquivFor C (cylinderFinish n ≫ γ) := by
  let s : pointedCylinder n ⟶ pointedArrow n :=
    collapseMap (cylinderFst _) (cylinderFst _) (by ext d l x; rfl)
  have h₀ : IsEquivFor C (cylinderStart n) :=
    IsEquivFor.collapse_map hC (by ext d l x; rfl) (.of_isLocal (isLocal_start _) hC)
      (.of_isLocal (isLocal_start _) hC)
  have e₀ : cylinderStart n ≫ s = 𝟙 _ := by
    rw [cylinderStart]
    exact collapseMap_comp_eq_id _ _ rfl
  have e₁ : cylinderFinish n ≫ s = 𝟙 _ := by
    rw [cylinderFinish]
    exact collapseMap_comp_eq_id _ _ rfl
  have h₁ : IsEquivFor C (cylinderFinish n) := by
    have hid : IsEquivFor C (𝟙 (pointedArrow n)) := .of_isLocal (isLocal_of_isIso _) hC
    exact (h₀.of_comp_left (e₀ ▸ hid)).of_comp_right (e₁ ▸ hid)
  exact ⟨IsEquivFor.of_sections hC h₀ e₀ e₁, IsEquivFor.of_sections hC h₁ e₁ e₀⟩

end CobordismProgram.Retract

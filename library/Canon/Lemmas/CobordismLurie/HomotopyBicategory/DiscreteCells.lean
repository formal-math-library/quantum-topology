import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarTwoCells
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarWeights

/-!
# The 2-morphisms of a 2-fold Segal set

When the multi-simplices of a 2-fold Segal space form sets, a 2-morphism of its homotopy
2-category has a multi-simplex under it. This multi-simplex is degenerate for an identity, and
those of two composable 2-morphisms and of their composite are the three faces of one
multi-simplex. When moreover the multi-simplices with a side `0` are points, there is one object
and one 1-morphism, and the 2-morphisms are the multi-simplices.

## Main definitions and results

* `Supplements.discreteCell u`: the multi-simplex under a 2-morphism `u`.
* `Supplements.discreteCell_id`, `exists_discreteCell_comp`: identities and composites.
* `Supplements.subsingleton_homotopyBicategory_of_discrete`, `subsingleton_hom_of_discrete`,
  `discreteCell_bijective`: the case of one object and one 1-morphism.
-/

universe u

namespace Supplements

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace CobordismLurie
  LabelledSimplex

/-- The index of a grid with two sides. -/
abbrev gridIndex (x y : SimplexCategory) : Fin (0 + 2) → SimplexCategory :=
  (consFunctor (0 + 1)).obj (x, (consFunctor 0).obj (y, zeroIndex 0))

/-- The map of grids given by a map of the second side. -/
abbrev gridMapSecond (x : SimplexCategory) {y y' : SimplexCategory} (g : y ⟶ y') :
    gridIndex x y ⟶ gridIndex x y' :=
  (consFunctor (0 + 1)).map ((𝟙 _, (consFunctor 0).map ((g, 𝟙 _) :
    ((y, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (y', zeroIndex 0))) :
      ((x, (consFunctor 0).obj (y, zeroIndex 0)) :
        SimplexCategory × (Fin (0 + 1) → SimplexCategory)) ⟶
          (x, (consFunctor 0).obj (y', zeroIndex 0)))

variable {S : (Fin (0 + 2) → SimplexCategory)ᵒᵖ ⥤ Type u}
  {hX : IsNFoldSegal (n := 0 + 2) (S ⋙ discrete)}
  {s : LabelledSimplex (NUpleSimplicialSpace.Obj (n := 0 + 2) (S ⋙ discrete))}

/-- The projection of a space of 2-morphisms to the multi-simplices. -/
noncomputable def discreteCellMap
    (x y : (simplexSpace (n := 0 + 1) (S ⋙ discrete) s.vert).Obj) :
    mapSpace (simplexSpace (n := 0 + 1) (S ⋙ discrete) s.vert).zeroSlice
      ((simplexSpace (n := 0 + 1) (S ⋙ discrete) s.vert).objZero x)
      ((simplexSpace (n := 0 + 1) (S ⋙ discrete) s.vert).objZero y) ⟶
      discrete.obj (S.obj (op (gridIndex ⦋s.len⦌ ⦋1⦌))) :=
  hoPullback.fst _ _ ≫
    (hoPullbackFunctor.fst _ _ : simplexSpace (n := 0 + 1) (S ⋙ discrete) s.vert ⟶ _).app
      (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- The multi-simplex under a 2-morphism. -/
noncomputable def discreteCell {p q : level (simplexDiagram (n := 0) hX).toFunctor s}
    (u : p ⟶ q) : S.obj (op (gridIndex ⦋s.len⦌ ⦋1⦌)) :=
  SSet.π₀.lift (fun z => (discreteCellMap p.obj q.obj).app (op ⦋0⦌) z)
    (fun _ _ e => (e.map (discreteCellMap p.obj q.obj)).src_eq.symm.trans
      (e.map (discreteCellMap p.obj q.obj)).tgt_eq) u

/-- The multi-simplex of an identity is degenerate. -/
theorem discreteCell_id (p : level (simplexDiagram (n := 0) hX).toFunctor s) :
    ∃ c : S.obj (op (gridIndex ⦋s.len⦌ ⦋0⦌)),
      discreteCell (𝟙 p) = S.map (gridMapSecond ⦋s.len⦌ (SimplexCategory.σ 0)).op c := by
  let T := simplexSpace (n := 0 + 1) (S ⋙ discrete) s.vert
  let Z := T.zeroSlice
  let x := T.objZero p.obj
  have h : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.idPoint Z x) =
      (Z.σ 0).app (op ⦋0⦌) x :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
  let ψ : T ⟶ _ := hoPullbackFunctor.fst _ _
  let f := (consFunctor 0).map ((SimplexCategory.σ 0, 𝟙 _) :
    ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 0))
  have h' := congrArg (fun g => g.app (op ⦋0⦌) x) (ψ.naturality f.op)
  exact ⟨(ψ.app (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app (op ⦋0⦌) x,
    (congrArg ((ψ.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)) h).trans h'⟩

/-- The multi-simplices of two 2-morphisms and of their composite are the faces of one. -/
theorem exists_discreteCell_comp {p q r : level (simplexDiagram (n := 0) hX).toFunctor s}
    (u : p ⟶ q) (v : q ⟶ r) :
    ∃ c : S.obj (op (gridIndex ⦋s.len⦌ ⦋2⦌)),
      S.map (gridMapSecond ⦋s.len⦌ (SimplexCategory.δ 2)).op c = discreteCell u ∧
      S.map (gridMapSecond ⦋s.len⦌ (SimplexCategory.δ 0)).op c = discreteCell v ∧
      S.map (gridMapSecond ⦋s.len⦌ (SimplexCategory.δ 1)).op c = discreteCell (u ≫ v) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := FirstHoCat.isComposite_comp u v
  let T := simplexSpace (n := 0 + 1) (S ⋙ discrete) s.vert
  let Z := T.zeroSlice
  let ψ : T ⟶ _ := hoPullbackFunctor.fst _ _
  let w := (hoPullback.fst _ _).app (op ⦋0⦌) t
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  let c : S.obj (op (gridIndex ⦋s.len⦌ ⦋2⦌)) :=
    (ψ.app (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).app (op ⦋0⦌) w
  have key : ∀ i : Fin 3, S.map (gridMapSecond ⦋s.len⦌ (SimplexCategory.δ i)).op c =
      (ψ.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
          ((Z.δ i).app (op ⦋0⦌) w) := fun i =>
    (congrArg (fun g => g.app (op ⦋0⦌) w) (ψ.naturality ((consFunctor 0).map
      ((SimplexCategory.δ i, 𝟙 _) : ((⦋1⦌, zeroIndex 0) :
        SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 0))).op)).symm
  have f₁ : compSpace.first Z (T.objZero p.obj) (T.objZero q.obj) (T.objZero r.obj) ≫
      hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Z.δ 2 := hoPullback.map_fst _ _ _ _ _
  have f₂ : compSpace.second Z (T.objZero p.obj) (T.objZero q.obj) (T.objZero r.obj) ≫
      hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Z.δ 0 := hoPullback.map_fst _ _ _ _ _
  have f₃ : compSpace.composite Z (T.objZero p.obj) (T.objZero q.obj) (T.objZero r.obj) ≫
      hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Z.δ 1 := hoPullback.map_fst _ _ _ _ _
  refine ⟨c, (key 2).trans ?_, (key 0).trans ?_, (key 1).trans ?_⟩
  · rw [← h₁]
    exact congrArg ((ψ.app K).app (op ⦋0⦌)) (congrArg (fun g => g.app (op ⦋0⦌) t) f₁).symm
  · rw [← h₂]
    exact congrArg ((ψ.app K).app (op ⦋0⦌)) (congrArg (fun g => g.app (op ⦋0⦌) t) f₂).symm
  · rw [show u ≫ v = FirstHoCat.comp u v from rfl, ← h₃]
    exact congrArg ((ψ.app K).app (op ⦋0⦌)) (congrArg (fun g => g.app (op ⦋0⦌) t) f₃).symm

section OneObject

/-! ### One object and one 1-morphism -/

variable (h₀ : ∀ K, Subsingleton (S.obj (op ((consFunctor (0 + 1)).obj (⦋0⦌, K)))))

include h₀ in
/-- With one multi-simplex wherever the first side is `0` there is one object. -/
theorem subsingleton_homotopyBicategory_of_discrete :
    Subsingleton (HomotopyBicategory (n := 0) (S ⋙ discrete) hX) := by
  have e : (consFunctor (0 + 1)).obj (⦋0⦌, zeroIndex (0 + 1)) = zeroIndex (0 + 2) :=
    funext fun i => by induction i using Fin.cases <;> rfl
  have h := h₀ (zeroIndex (0 + 1))
  rw [e] at h
  exact ⟨fun a b => congrArg HomotopyBicategory.mk (h.elim a.obj b.obj)⟩

variable (a b : NUpleSimplicialSpace.Obj (n := 0 + 2) (S ⋙ discrete))

include h₀ in
/-- The space of arrows is then the level `1` of the first direction. -/
theorem isIso_fst_homSpace_of_discrete :
    IsIso (hoPullbackFunctor.fst _ _ :
      NUpleSimplicialSpace.homSpace (n := 0 + 1) (S ⋙ discrete) a b ⟶
        NUpleSimplicialSpace.curry (n := 0 + 1) (S ⋙ discrete) _⦋1⦌) :=
  isIso_fst_homSpace_of_subsingleton (n := 0 + 1) (S ⋙ discrete) (fun K _ => h₀ K.unop) a b

variable (h₁ : ∀ K, Subsingleton (S.obj (op ((consFunctor (0 + 1)).obj
  (⦋1⦌, (consFunctor 0).obj (⦋0⦌, K))))))

include h₀ h₁ in
/-- With one multi-simplex wherever one of the two sides is `0` there is one 1-morphism. -/
theorem subsingleton_hom_of_discrete (x y : HomotopyBicategory (n := 0) (S ⋙ discrete) hX) :
    Subsingleton (x ⟶ y) := by
  let ψ : NUpleSimplicialSpace.homSpace (n := 0 + 1) (S ⋙ discrete) x.obj y.obj ⟶
    NUpleSimplicialSpace.curry (n := 0 + 1) (S ⋙ discrete) _⦋1⦌ := hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_of_discrete h₀ x.obj y.obj
  have e : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) = zeroIndex (0 + 1) :=
    funext fun i => by induction i using Fin.cases <;> rfl
  have h := h₁ (zeroIndex 0)
  rw [e] at h
  have hs : Subsingleton (NUpleSimplicialSpace.homSpace (n := 0 + 1) (S ⋙ discrete)
    x.obj y.obj).Obj := subsingleton_obj_of_isIso ψ h
  exact ⟨fun f g => congrArg HomotopyBicategory.homMk
    (hs.elim (HomotopyBicategory.Hom.arrow f) (HomotopyBicategory.Hom.arrow g))⟩

include h₀ h₁ in
/-- The 2-morphisms are then the multi-simplices with both sides `1`. -/
theorem discreteCell_bijective (p q : level (simplexDiagram (n := 0) hX).toFunctor (pair a b)) :
    Function.Bijective (discreteCell : (p ⟶ q) → S.obj (op (gridIndex ⦋1⦌ ⦋1⦌))) := by
  let Y := NUpleSimplicialSpace.homSpace (n := 0 + 1) (S ⋙ discrete) a b
  let ψ : Y ⟶ NUpleSimplicialSpace.curry (n := 0 + 1) (S ⋙ discrete) _⦋1⦌ :=
    hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_of_discrete h₀ a b
  let χ : Y.homSpace p.obj q.obj ⟶ Y.curry _⦋1⦌ := hoPullbackFunctor.fst _ _
  have : IsIso χ := isIso_fst_homSpace_of_subsingleton (n := 0) Y
    (fun K j => subsingleton_obj_of_isIso ψ (h₁ K.unop)) p.obj q.obj
  have i₁ : IsIso (hoPullback.fst _ _ :
      mapSpace Y.zeroSlice (Y.objZero p.obj) (Y.objZero q.obj) ⟶ Y.zeroSlice _⦋1⦌) :=
    inferInstanceAs (IsIso (χ.app (op (zeroIndex 0))))
  have i₂ : IsIso (ψ.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) := inferInstance
  have hi : IsIso (discreteCellMap (S := S) (s := pair a b) p.obj q.obj) := by
    delta discreteCellMap
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
    · exact i₁
    · exact i₂
  have hb := (isIso_iff_bijective ((discreteCellMap (S := S) (s := pair a b) p.obj q.obj).app
    (op ⦋0⦌))).1 inferInstance
  refine ⟨fun u v h => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective v
    exact congrArg SSet.π₀.mk (hb.1 h)
  · obtain ⟨z, hz⟩ := hb.2 c
    exact ⟨SSet.π₀.mk z, hz⟩

end OneObject

end Supplements

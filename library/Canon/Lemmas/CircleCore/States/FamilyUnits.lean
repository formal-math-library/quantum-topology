/-
Products with an empty factor, in families.
-/
import Canon.Lemmas.CircleCore.States.GridLaw
import Canon.Lemmas.CircleCore.States.SimplexCovers

/-!
# Products with an empty factor in families

Let cells with two factors depend on the points of a contractible space, and let one of the factors
always be empty. If one of these cells is degenerate, then for each of them the product with the
empty factor is the isomorphism between the other factor and the whole cell.

## Main results

* `AdditionalLemmas.CircleCore.IsRightUnit.comp_productAt_eq`,
  `AdditionalLemmas.CircleCore.IsLeftUnit.comp_productAt_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift lift_snd lift_snd_assoc whiskerLeft_snd)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {B : Type*} [Category* B] [MonoidalCategory B] {W W' Y Y₂ : NUpleSimplicialSpace.{0} 1}

/-- Maps of families on the paths between the values of two points. -/
theorem SimplexFamily.IsMap.pathAt_comp {C C' : Type*} {F : SimplexFamily C W Y₂}
    {F' : SimplexFamily C' W' Y} {g : Y₂ ⟶ Y} {k : W ⟶ W'} {ψ : C → C'} (hF : F.IsMap F' g k ψ)
    {w : W.Obj} {w' : W'.Obj} (hw : objMap k w = w') (c c' : C) :
    F.pathAt c c' w ≫ g.app _ = F'.pathAt (ψ c) (ψ c') w' := by
  subst hw
  have h := congrArg (fun t => lift (𝟙 _) (SSet.const w) ≫ t.app (op (zeroIndex 1)))
    (hF.map_comp ![c, c'])
  rw [show ψ ∘ ![c, c'] = ![ψ c, ψ c'] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at h
  refine (Category.assoc _ _ _).trans (h.trans ((Category.assoc _ _ _).symm.trans ?_))
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp only [Functor.whiskerRight_app, curriedTensor_obj_map, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, lift_snd]
    exact SSet.const_comp _ _

theorem SimplexFamily.IsMap.objMap_eq_of_eq {C C' : Type*} {F : SimplexFamily C W Y₂}
    {F' : SimplexFamily C' W' Y} {g : Y₂ ⟶ Y} {k : W ⟶ W'} {ψ : C → C'} (hF : F.IsMap F' g k ψ)
    {w : W.Obj} {w' : W'.Obj} (hw : objMap k w = w') {c : C} {y : Y.Obj}
    (h : objMap g (objMap (F.obj c) w) = y) : objMap (F'.obj (ψ c)) w' = y := by
  subst hw
  exact (hF.objMap_eq rfl).trans h

variable {V : hoCat Y ⥤ B} {f₀ f₁ f₂ : Y₂ ⟶ Y}
  {τ : (hoCat.map f₀ ⋙ V).prod' (hoCat.map f₂ ⋙ V) ⋙ tensor B ≅ hoCat.map f₁ ⋙ V} {s : Y ⟶ Y₂}
  {o : Y.Obj} {u : 𝟙_ B ⟶ V.obj (hoCat.mk o)} {C I P : Type*} {F : SimplexFamily C W Y₂}
  {S : SimplexCover I P W' Y} {i j : I} {k k' : W ⟶ W'} {w : W.Obj} {w' : W'.Obj}
  (hk : objMap k w = w') (hk' : objMap k' w = w') {c c' : C} {T l l' : Y.Obj}
  (hT : objMap (F.obj c') w = objMap s T)

omit [MonoidalCategory B] in
/-- Two points with a common third one. -/
theorem SimplexCover.map_iso_comp {p p' : S.carrier i} {q q' : S.carrier j} (hc : (p' : P) = q')
    (e₁ : objMap ((S.family i).obj p) w' = l) (e₀ : objMap ((S.family i).obj p') w' = T)
    (e₃ : objMap ((S.family j).obj q) w' = l') (e₀' : objMap ((S.family j).obj q') w' = T) :
    V.map (SimplexCover.iso (S := S) e₁ e₃).hom ≫ V.map ((S.family j).isoAt e₃ e₀').hom =
      V.map ((S.family i).isoAt e₁ e₀).hom := by
  rw [← V.map_comp, SimplexCover.iso_eq e₁ e₃ hc e₀]
  refine congrArg V.map ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
    (Category.comp_id _)))
  exact congrArg Iso.hom (((S.family j).isoAt_trans _ e₃ e₀').trans ((S.family j).isoAt_self e₀'))

include hT

/-- **Products with an empty second factor.** -/
theorem IsRightUnit.comp_productAt_eq (h : IsRightUnit τ s u) {ψ : C → S.carrier i}
    {ψ' : C → S.carrier j} (hψ : F.IsMap (S.family i) f₀ k ψ)
    (hψ' : F.IsMap (S.family j) f₁ k' ψ') (hc : (ψ c' : P) = ψ' c')
    (ho : F.pathAt c c' w ≫ f₂.app _ = SSet.const o) (h₀ : objMap f₀ (objMap s T) = T)
    (h₂ : objMap f₂ (objMap s T) = o) (h₁ : objMap f₁ (objMap s T) = T)
    (k₁ : objMap f₀ (objMap (F.obj c) w) = l) (k₂ : objMap f₂ (objMap (F.obj c) w) = o)
    (k₃ : objMap f₁ (objMap (F.obj c) w) = l') :
    (ρ_ _).inv ≫ _ ◁ u ≫ (productAt τ (objMap (F.obj c) w) k₁ k₂ k₃).hom =
      V.map (SimplexCover.iso (S := S) (hψ.objMap_eq_of_eq hk k₁)
        (hψ'.objMap_eq_of_eq hk' k₃)).hom := by
  have e₀ := hψ.objMap_eq_of_eq hk ((congrArg (objMap f₀) hT).trans h₀)
  have e₁ := hψ'.objMap_eq_of_eq hk' ((congrArg (objMap f₁) hT).trans h₁)
  have H := h.comp_productAt (F.vertex_comp_pathAt 0 rfl) (F.vertex_comp_pathAt 1 hT)
    (hψ.pathAt_comp hk c c') ho (hψ'.pathAt_comp hk' c c') (k₁ := k₁) (k₂ := k₂) (k := k₃) h₀ h₂ h₁
    (e₁ := (S.family i).vertex_comp_pathAt 0 (hψ.objMap_eq_of_eq hk k₁))
    (e₁' := (S.family i).vertex_comp_pathAt 1 e₀)
    (e := (S.family j).vertex_comp_pathAt 0 (hψ'.objMap_eq_of_eq hk' k₃))
    (e' := (S.family j).vertex_comp_pathAt 1 e₁) (i₁ := 𝟙 _)
    (i := V.map (SimplexCover.iso (S := S) (hψ.objMap_eq_of_eq hk k₁)
        (hψ'.objMap_eq_of_eq hk' k₃)).hom) ?_
  · exact (Category.id_comp _).symm.trans H
  · exact (Category.id_comp _).trans (SimplexCover.map_iso_comp hc _ e₀ _ e₁).symm

/-- **Products with an empty first factor.** -/
theorem IsLeftUnit.comp_productAt_eq (h : IsLeftUnit τ s u) {ψ : C → S.carrier i}
    {ψ' : C → S.carrier j} (hψ : F.IsMap (S.family i) f₂ k ψ)
    (hψ' : F.IsMap (S.family j) f₁ k' ψ') (hc : (ψ c' : P) = ψ' c')
    (ho : F.pathAt c c' w ≫ f₀.app _ = SSet.const o) (h₀ : objMap f₀ (objMap s T) = o)
    (h₂ : objMap f₂ (objMap s T) = T) (h₁ : objMap f₁ (objMap s T) = T)
    (k₁ : objMap f₀ (objMap (F.obj c) w) = o) (k₂ : objMap f₂ (objMap (F.obj c) w) = l)
    (k₃ : objMap f₁ (objMap (F.obj c) w) = l') :
    (λ_ _).inv ≫ u ▷ _ ≫ (productAt τ (objMap (F.obj c) w) k₁ k₂ k₃).hom =
      V.map (SimplexCover.iso (S := S) (hψ.objMap_eq_of_eq hk k₂)
        (hψ'.objMap_eq_of_eq hk' k₃)).hom := by
  have e₂ := hψ.objMap_eq_of_eq hk ((congrArg (objMap f₂) hT).trans h₂)
  have e₁ := hψ'.objMap_eq_of_eq hk' ((congrArg (objMap f₁) hT).trans h₁)
  have H := h.comp_productAt (F.vertex_comp_pathAt 0 rfl) (F.vertex_comp_pathAt 1 hT) ho
    (hψ.pathAt_comp hk c c') (hψ'.pathAt_comp hk' c c') (k₁ := k₁) (k₂ := k₂) (k := k₃) h₀ h₂ h₁
    (e₂ := (S.family i).vertex_comp_pathAt 0 (hψ.objMap_eq_of_eq hk k₂))
    (e₂' := (S.family i).vertex_comp_pathAt 1 e₂)
    (e := (S.family j).vertex_comp_pathAt 0 (hψ'.objMap_eq_of_eq hk' k₃))
    (e' := (S.family j).vertex_comp_pathAt 1 e₁) (i₂ := 𝟙 _)
    (i := V.map (SimplexCover.iso (S := S) (hψ.objMap_eq_of_eq hk k₂)
        (hψ'.objMap_eq_of_eq hk' k₃)).hom) ?_
  · exact (Category.id_comp _).symm.trans H
  · exact (Category.id_comp _).trans (SimplexCover.map_iso_comp hc _ e₂ _ e₁).symm

end AdditionalLemmas.CircleCore

end

/-
Back traces of cycles of bent mates.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Cycle
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Square

/-!
# Back traces of cycles of bent mates

Three squares and three 2-morphisms around a pentagon, with the squares replaced by their bent
mates, form a cycle on the exchanged 1-morphisms.  For a spherical structure its back trace is
that of the old cycle, as bending and mates keep back traces.

## Main results

* `DouglasReutter.Reorder.backTrace_bendCyclePos`, `backTrace_bendCycleNeg`: the back traces in
  the two directions.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P)

/-- A conjugate by an isomorphism has the same back trace. -/
theorem backTrace_conj {x y : B} {f g : x ⟶ y} (e : f ≅ g) (α : g ⟶ g) :
    S.backTrace (e.hom ≫ α ≫ e.inv) = S.backTrace α := by
  rw [S.backTrace_comp_comm, Category.assoc, e.inv_hom_id, Category.comp_id]

omit [Bicategory.Strict B] in
/-- A 2-morphism equal to a second one along equalities is a conjugate of it. -/
theorem eq_conj_of_cell_heq {x y : B} {f g f' g' : x ⟶ y} {α : f ⟶ g} {β : f' ⟶ g'}
    (hf : f = f') (hg : g' = g) (hα : HEq α β) : α = eqToHom hf ≫ β ≫ eqToHom hg := by
  subst hf hg
  simp [eq_of_heq hα]

/-- An equation of 2-morphisms between composites of isomorphisms, read backwards. -/
theorem inv_comp_eq_of_comp_eq {C : Type*} [Category C] {x y z w : C} {e : x ≅ y} {d : z ≅ w}
    {α : x ⟶ z} {β : y ⟶ w} (h : e.hom ≫ β = α ≫ d.hom) : e.inv ≫ α = β ≫ d.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, d.hom_inv_id, Category.comp_id]

variable {a X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : B} {n : M.tensorObj a X₀ ⟶ Y₀}
  {m : M.tensorObj a X₁ ⟶ Y₁} {t : M.tensorObj a X₂ ⟶ Y₂} {n' : M.tensorObj a X₃ ⟶ Y₃}
  {G : M.tensorObj (S.dualObj a) Y₀ ⟶ X₀} {GM : M.tensorObj (S.dualObj a) Y₁ ⟶ X₁}
  {GT : M.tensorObj (S.dualObj a) Y₂ ⟶ X₂} {G' : M.tensorObj (S.dualObj a) Y₃ ⟶ X₃}
  (νn : SwapIso S n G) (νm : SwapIso S m GM) (νt : SwapIso S t GT) (νn' : SwapIso S n' G')
  {r : X₀ ⟶ X₁} {r' : X₁ ⟶ X₂} {rs : X₀ ⟶ X₃} {rw' : X₃ ⟶ X₂}
  {p : Y₀ ⟶ Y₁} {q : Y₁ ⟶ Y₂} {s : Y₀ ⟶ Y₃} {m' : Y₃ ⟶ Y₂}

/-- The slide through the fold commutes with a 2-morphism of composites. -/
theorem foldSlide_cell (y₀ : rs ≫ rw' ⟶ r ≫ r') :
    𝟙 ((M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj rs) ≫
          (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj rw') ≫ swapFold S a X₂) ⊗≫
        tensorLeftCell (S.dualObj a) (tensorLeftCell a y₀) ▷ swapFold S a X₂ ⊗≫
        (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj r) ◁ (foldSlide S a r').hom ⊗≫
        (foldSlide S a r).hom ▷ r' ⊗≫ 𝟙 (swapFold S a X₀ ≫ r ≫ r') =
      𝟙 _ ⊗≫ (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj rs) ◁
          (foldSlide S a rw').hom ⊗≫
        (foldSlide S a rs).hom ▷ rw' ⊗≫ swapFold S a X₀ ◁ y₀ ⊗≫ 𝟙 _ := by
  have h := foldSlide_natural S a y₀
  have h₁ := eq_conj_of_cell_heq
    (by rw [M.tensorLeft_comp, M.tensorLeft_comp, Strict.assoc]) rfl (foldSlide_comp S a rs rw')
  have h₂ := eq_conj_of_cell_heq
    (by rw [M.tensorLeft_comp, M.tensorLeft_comp, Strict.assoc]) rfl (foldSlide_comp S a r r')
  rw [h₁, h₂] at h
  simp only [tensorLeftCell, bicategoricalComp, BicategoricalCoherence.iso,
    Strict.associator_eqToIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
    eqToHom_whiskerRight, id_whiskerRight, Functor.map_comp, eqToHom_map,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc] at h ⊢
  rw [h]
  simp

/-- The slide back through the fold commutes with a 2-morphism of composites. -/
theorem foldSlide_inv_cell (y₀ : r ≫ r' ⟶ rs ≫ rw') :
    𝟙 (swapFold S a X₀ ≫ r ≫ r') ⊗≫ (foldSlide S a r).inv ▷ r' ⊗≫
        (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj r) ◁ (foldSlide S a r').inv ⊗≫
        tensorLeftCell (S.dualObj a) (tensorLeftCell a y₀) ▷ swapFold S a X₂ ⊗≫
        𝟙 ((M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj rs) ≫
          (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj rw') ≫ swapFold S a X₂) =
      𝟙 _ ⊗≫ swapFold S a X₀ ◁ y₀ ⊗≫ (foldSlide S a rs).inv ▷ rw' ⊗≫
        (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj rs) ◁
          (foldSlide S a rw').inv ⊗≫ 𝟙 _ := by
  let F : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z),
      (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj f) ≫
          (M.tensorLeft (S.dualObj a)).obj ((M.tensorLeft a).obj g) ≫ swapFold S a z ≅
        swapFold S a x ≫ f ≫ g := fun f g =>
    whiskerLeftIso _ (foldSlide S a g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (foldSlide S a f) g ≪≫ α_ _ _ _
  have h := foldSlide_cell S (a := a) y₀
  have h' : (F r r').hom ≫ swapFold S a X₀ ◁ y₀ =
      ((α_ _ _ _).inv ≫ tensorLeftCell (S.dualObj a) (tensorLeftCell a y₀) ▷ swapFold S a X₂ ≫
        (α_ _ _ _).hom) ≫ (F rs rw').hom := by
    simp [F, bicategoricalComp, BicategoricalCoherence.iso] at h ⊢
    simpa using h.symm
  have key := inv_comp_eq_of_comp_eq h'
  simp only [F, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv] at key
  simp [bicategoricalComp, BicategoricalCoherence.iso] at key ⊢
  exact key

/-- **Back traces of cycles of bent mates**, in the direction of a positive 4-simplex. -/
theorem backTrace_bendCyclePos (hS : S.IsSpherical)
    (x₄ : (M.tensorLeft a).obj r ≫ m ⟶ n ≫ p) (x₂ : (M.tensorLeft a).obj r' ≫ t ⟶ m ≫ q)
    (y₁ : p ≫ q ⟶ s ≫ m') (σ : n ≫ s ⟶ (M.tensorLeft a).obj rs ≫ n')
    (y₃ : n' ≫ m' ⟶ (M.tensorLeft a).obj rw' ≫ t) (y₀ : rs ≫ rw' ⟶ r ≫ r') :
    S.backTrace (𝟙 (G ≫ r ≫ r') ⊗≫ bendSquare S νn νm r p x₄ ▷ r' ⊗≫
        (M.tensorLeft (S.dualObj a)).obj p ◁ bendSquare S νm νt r' q x₂ ⊗≫
        tensorLeftCell (S.dualObj a) y₁ ▷ GT ⊗≫
        (M.tensorLeft (S.dualObj a)).obj s ◁ coBendSquare S νn' νt rw' m' y₃ ⊗≫
        coBendSquare S νn νn' rs s σ ▷ rw' ⊗≫ G ◁ y₀ ⊗≫ 𝟙 (G ≫ r ≫ r')) =
      S.backTrace (𝟙 (n ≫ p ≫ q) ⊗≫ n ◁ y₁ ⊗≫ σ ▷ m' ⊗≫
        (M.tensorLeft a).obj rs ◁ y₃ ⊗≫ tensorLeftCell a y₀ ▷ t ⊗≫
        (M.tensorLeft a).obj r ◁ x₂ ⊗≫ x₄ ▷ q ⊗≫ 𝟙 _) := by
  rw [← trace_mateCyclePos P.toPlanarPivotal (fun γ => S.backTrace γ)
    (fun γ δ => S.backTrace_comp_comm γ δ) (fun γ => S.backTrace_rightTrace γ)
    (fun γ => S.backTrace_leftTrace γ) x₄ x₂ y₁ σ y₃ (tensorLeftCell a y₀)]
  let L : ∀ {x y : B}, (x ⟶ y) ⥤ _ := fun {x y} => M.tensorLeft (S.dualObj a) (X := x) (Y := y)
  let cM := mateCyclePos P.toPlanarPivotal x₄ x₂ y₁ σ y₃ (tensorLeftCell a y₀)
  have hL : L.obj (P.dual n ≫ (M.tensorLeft a).obj r ≫ (M.tensorLeft a).obj r') =
      L.obj (P.dual n) ≫ L.obj ((M.tensorLeft a).obj r) ≫ L.obj ((M.tensorLeft a).obj r') := by
    simp only [L, M.tensorLeft_comp]
  have key := bentCyclePos_eq (triIso S νn) (triIso S νm) (triIso S νt) (triIso S νn')
    (foldSlide S a r) (foldSlide S a r') (foldSlide S a rs) (foldSlide S a rw')
    (tensorLeftCell _ (mate P.toPlanarPivotal x₄)) (tensorLeftCell _ (mate P.toPlanarPivotal x₂))
    (tensorLeftCell _ y₁) (tensorLeftCell _ (comate P.toPlanarPivotal y₃))
    (tensorLeftCell _ (comate P.toPlanarPivotal σ))
    (tensorLeftCell _ (tensorLeftCell a y₀)) y₀ (coBendSquare S νn νn' rs s σ)
    (foldSlide_cell S y₀) (by
      simp [coBendSquare, bicategoricalComp, BicategoricalCoherence.iso])
  refine (congrArg S.backTrace key).trans ((backTrace_conj S _ _).trans ?_)
  refine Eq.trans ?_ ((backTrace_conj S (whiskerRightIso (eqToIso hL.symm) (swapFold S a X₂))
    ((swapBend S a X₂ Y₀).map cM)).trans (backTrace_swapBend S hS cM))
  congr 1
  simp only [cM, L, tensorLeftCell, swapBend, Functor.comp_map, postcomp,
    bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, id_whiskerRight, Functor.map_comp, eqToHom_map,
    M.tensorLeft_whiskerLeft, M.tensorLeft_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc]

/-- **Back traces of cycles of bent mates**, in the direction of a negative 4-simplex. -/
theorem backTrace_bendCycleNeg (hS : S.IsSpherical)
    (y₀ : r ≫ r' ⟶ rs ≫ rw') (σ : (M.tensorLeft a).obj rs ≫ n' ⟶ n ≫ s)
    (y₃ : (M.tensorLeft a).obj rw' ≫ t ⟶ n' ≫ m') (y₁ : s ≫ m' ⟶ p ≫ q)
    (x₂ : m ≫ q ⟶ (M.tensorLeft a).obj r' ≫ t) (x₄ : n ≫ p ⟶ (M.tensorLeft a).obj r ≫ m) :
    S.backTrace (𝟙 (G ≫ r ≫ r') ⊗≫ G ◁ y₀ ⊗≫ bendSquare S νn νn' rs s σ ▷ rw' ⊗≫
        (M.tensorLeft (S.dualObj a)).obj s ◁ bendSquare S νn' νt rw' m' y₃ ⊗≫
        tensorLeftCell (S.dualObj a) y₁ ▷ GT ⊗≫
        (M.tensorLeft (S.dualObj a)).obj p ◁ coBendSquare S νm νt r' q x₂ ⊗≫
        coBendSquare S νn νm r p x₄ ▷ r' ⊗≫ 𝟙 (G ≫ r ≫ r')) =
      S.backTrace (𝟙 (n ≫ p ≫ q) ⊗≫ x₄ ▷ q ⊗≫ (M.tensorLeft a).obj r ◁ x₂ ⊗≫
        tensorLeftCell a y₀ ▷ t ⊗≫ (M.tensorLeft a).obj rs ◁ y₃ ⊗≫ σ ▷ m' ⊗≫
        n ◁ y₁ ⊗≫ 𝟙 _) := by
  rw [← trace_mateCycleNeg P.toPlanarPivotal (fun γ => S.backTrace γ)
    (fun γ δ => S.backTrace_comp_comm γ δ) (fun γ => S.backTrace_rightTrace γ)
    (fun γ => S.backTrace_leftTrace γ) (tensorLeftCell a y₀) σ y₃ y₁ x₂ x₄]
  let L : ∀ {x y : B}, (x ⟶ y) ⥤ _ := fun {x y} => M.tensorLeft (S.dualObj a) (X := x) (Y := y)
  let cM := mateCycleNeg P.toPlanarPivotal (tensorLeftCell a y₀) σ y₃ y₁ x₂ x₄
  have hL : L.obj (P.dual n ≫ (M.tensorLeft a).obj r ≫ (M.tensorLeft a).obj r') =
      L.obj (P.dual n) ≫ L.obj ((M.tensorLeft a).obj r) ≫ L.obj ((M.tensorLeft a).obj r') := by
    simp only [L, M.tensorLeft_comp]
  have key := bentCycleNeg_eq (triIso S νn) (triIso S νm) (triIso S νt) (triIso S νn')
    (foldSlide S a r) (foldSlide S a r') (foldSlide S a rs) (foldSlide S a rw')
    (tensorLeftCell _ (comate P.toPlanarPivotal x₄))
    (tensorLeftCell _ (comate P.toPlanarPivotal x₂)) (tensorLeftCell _ y₁)
    (tensorLeftCell _ (mate P.toPlanarPivotal y₃))
    (tensorLeftCell _ (mate P.toPlanarPivotal σ))
    (tensorLeftCell _ (tensorLeftCell a y₀)) y₀ (bendSquare S νn νn' rs s σ)
    (foldSlide_inv_cell S y₀) (by
      simp [bendSquare, bicategoricalComp, BicategoricalCoherence.iso])
  refine (congrArg S.backTrace key).trans ((backTrace_conj S _ _).trans ?_)
  refine Eq.trans ?_ ((backTrace_conj S (whiskerRightIso (eqToIso hL.symm) (swapFold S a X₂))
    ((swapBend S a X₂ Y₀).map cM)).trans (backTrace_swapBend S hS cM))
  congr 1
  simp only [cM, L, tensorLeftCell, swapBend, Functor.comp_map, postcomp,
    bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    eqToIso.hom, eqToIso.inv, comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, id_whiskerRight, Functor.map_comp, eqToHom_map,
    M.tensorLeft_whiskerLeft, M.tensorLeft_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc]

end DouglasReutter.Reorder

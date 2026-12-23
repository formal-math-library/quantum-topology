import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerEdges

/-!
# The endomorphisms at the steps come from those at the degenerate steps

A step is its composite with the degenerate step on its last row. So the endomorphism that cells
with one more index give at a step is the natural endomorphism of composing with the identity of
the last row, taken at the endomorphism at the degenerate step.

## Main definitions

* `HigherFusion.rightCorner`: the natural endomorphism given by an endomorphism of a unit.

## Main results

* `HigherFusion.pairsChart_self_degenerate`: the value at a degenerate step is an identity.
* `HigherFusion.CornerCells.endo_eq_rightCorner`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

section Category

variable {C D : Type*} [Category C] [Category D] {F : C × D ⥤ C} {d : D}

/-- **The natural endomorphism given by an endomorphism of a right unit.** -/
def rightCorner (ρ : Prod.sectL C d ⋙ F ≅ 𝟭 C) (e : d ⟶ d) : 𝟭 C ⟶ 𝟭 C :=
  ρ.inv ≫ (show Prod.sectL C d ⋙ F ⟶ Prod.sectL C d ⋙ F from
    { app := fun x => F.map (Prod.mkHom (𝟙 x) e)
      naturality := fun x y f => by
        refine (F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map ?_) (F.map_comp _ _))
        exact Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
          ((Category.id_comp e).trans (Category.comp_id e).symm) }) ≫ ρ.hom

/-- The value of the natural endomorphism at a composite with the unit, between any
identification. -/
theorem eq_rightCorner_app (ρ : Prod.sectL C d ⋙ F ≅ 𝟭 C) (e : d ⟶ d) {x : C}
    (i : F.obj (x, d) ≅ x) :
    i.inv ≫ F.map (Prod.mkHom (𝟙 x) e) ≫ i.hom = (rightCorner ρ e).app x := by
  have h := (rightCorner ρ e).naturality (ρ.inv.app x ≫ i.hom)
  change (ρ.inv.app x ≫ i.hom) ≫ (rightCorner ρ e).app x =
    (rightCorner ρ e).app x ≫ ρ.inv.app x ≫ i.hom at h
  have : IsIso (ρ.inv.app x ≫ i.hom) :=
    (asIso (ρ.inv.app x) ≪≫ i : (𝟭 C).obj x ≅ x).isIso_hom
  rw [← cancel_epi (ρ.inv.app x ≫ i.hom), h]
  have key : ∀ {y z : C} (r : y ⟶ z) (r' : z ⟶ y) (j : z ≅ y) (m : z ⟶ z), r' ≫ r = 𝟙 z →
      (r ≫ j.hom) ≫ j.inv ≫ m ≫ j.hom = (r ≫ m ≫ r') ≫ r ≫ j.hom :=
    fun r r' j m hr => by simp [reassoc_of% hr]
  exact key _ _ i _ (ρ.hom_inv_id_app x)

/-- An endomorphism of a witness with identity first side is, at the long side, the natural
endomorphism given by its second side. -/
theorem eq_rightCorner_of_square {P : Type*} [Category P] {G₀ G₂ : P ⥤ C} {G₁ : P ⥤ D}
    (ι : G₀.prod' G₁ ⋙ F ≅ G₂) (ρ : Prod.sectL C d ⋙ F ≅ 𝟭 C) (e : d ⟶ d) {s : P} {x : C}
    (h₀ : G₀.obj s = x) (h₁ : G₁.obj s = d) (h₂ : G₂.obj s = x) (η : s ⟶ s) (ξ : x ⟶ x)
    (k₀ : eqToHom h₀.symm ≫ G₀.map η = 𝟙 x ≫ eqToHom h₀.symm)
    (k₁ : eqToHom h₁.symm ≫ G₁.map η = e ≫ eqToHom h₁.symm)
    (k₂ : eqToHom h₂.symm ≫ G₂.map η = ξ ≫ eqToHom h₂.symm) :
    ξ = (rightCorner ρ e).app x := by
  subst h₀ h₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at k₀ k₁
  have n := ι.hom.naturality η
  simp only [Functor.comp_map, Functor.prod'_map, k₀, k₁] at n
  refine Eq.trans ?_ (eq_rightCorner_app ρ e (ι.app s ≪≫ eqToIso h₂))
  rw [← cancel_mono (eqToHom h₂.symm), ← k₂]
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  change _ = eqToHom h₂.symm ≫ ι.inv.app s ≫ F.map (Prod.mkHom (𝟙 _) _) ≫ ι.hom.app s
  rw [n, ι.inv_hom_id_app_assoc]

/-- Renaming the object of an endomorphism along a further equality. -/
theorem eqToHom_comp_eq_of_eq {a b c : C} (hs : a = b) (hi : b = c) {m : a ⟶ a} {e : b ⟶ b}
    (k : eqToHom hs.symm ≫ m = e ≫ eqToHom hs.symm) :
    eqToHom (hs.trans hi).symm ≫ m =
      (eqToHom hi.symm ≫ e ≫ eqToHom hi) ≫ eqToHom (hs.trans hi).symm := by
  subst hs hi
  simpa using k

end Category

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  {μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- **The value at a degenerate step is the identity of its row.** -/
theorem pairsChart_self_degenerate {a : ℕ} {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
    {r : S.obj (op (biIndex a 0))} {T : N.space.Obj} (hr : IsRow μ N r T)
    {u : S.obj (op (biIndex a 1))}
    (eu : S.map (biHom (K := biIndex a 0) (𝟙 ⦋a⦌) (SimplexCategory.σ 0)).op r = u)
    (hu : IsOver μ o u)
    (h₀ : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op u) T)
    (h₁ : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op u) T) :
    (pairsChart μ μ' h N u hu T T h₀ h₁).self = N.space.idHom T := by
  subst eu
  have e : N.valueAt μ (S.map (biHom (K := biIndex a 0) (𝟙 ⦋a⦌) (SimplexCategory.σ 0)).op r) hu =
      ((N.space.curry.σ 0).app (op (zeroIndex 1))).app (op ⦋0⦌) (N.space.objZero T) := by
    rw [hr.objZero_eq hr.1]
    exact (N.map_valueAt r hr.1 (SimplexCategory.σ 0)).symm
  refine (pairsChart_self μ N h _ hu h₀ h₁).trans ?_
  refine congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ ?_ rfl)
  exact (congrArg SSet.const e).trans (SSet.const_comp _ _).symm

namespace CornerCells

variable {a : ℕ} {o : Fin (a + 1) → X.Obj} {N : ObjectsSpan X o}
  (E : CornerCells μ) (hN : HasCells N)
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
  (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) {A T : N.space.Obj}
  (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)

/-- The degenerate step on the last row of a step. -/
abbrev lastStep : S.obj (op (biIndex a 1)) :=
  S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)).op w

/-- The rows of the degenerate step on the last row. -/
theorem isRow_lastStep (r : Fin 2) (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T) :
    IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op (lastStep w)) T := by
  rw [← Functor.map_comp_apply, ← op_comp]
  exact Eq.mpr (congrArg (fun t => IsRow μ N (S.map (Quiver.Hom.op t) w) T)
    (funext fun i => by fin_cases i <;> rfl)) hT

include hT in
/-- The value at the degenerate step on the last row is the identity of the row. -/
theorem lastStep_self : (pairsChart μ μ' h N (lastStep w)
      (hw.map μ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) T T (isRow_lastStep w 0 hT)
        (isRow_lastStep w 1 hT)).self = N.space.idHom T :=
  pairsChart_self_degenerate N h hT (by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun t => S.map (Quiver.Hom.op t) w) (funext fun i => by fin_cases i <;> rfl))
    _ _ _

/-- The endomorphism at the degenerate step on the last row, of the identity of the row. -/
abbrev unitEndo : hoCat.mk (N.space.idHom T) ⟶ hoCat.mk (N.space.idHom T) :=
  eqToHom (congrArg hoCat.mk (lastStep_self h w hw hT)).symm ≫
    E.endo hN (lastStep w) (hw.map μ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) (isRow_lastStep w 0 hT)
      (isRow_lastStep w 1 hT) h (𝟙 _) ≫ eqToHom (congrArg hoCat.mk (lastStep_self h w hw hT))

/-- **The endomorphism at a step is the natural one given by that at the degenerate step on its
last row.** -/
theorem endo_eq_rightCorner
    (Ψ : hoCat (N.space.homSpace A T) × hoCat (N.space.homSpace T T) ⥤
      hoCat (N.space.homSpace A T))
    (ι : (hoCat.map (N.space.compFirst A T T)).prod' (hoCat.map (N.space.compSecond A T T)) ⋙ Ψ ≅
      hoCat.map (N.space.compComposite A T T))
    (ρ : Prod.sectL _ (hoCat.mk (N.space.idHom T)) ⋙ Ψ ≅ 𝟭 _) :
    E.endo hN w hw hA hT h (𝟙 _) =
      (rightCorner ρ (E.unitEndo hN h w hw hT)).app _ := by
  let v := S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (SimplexCategory.σ 1 : ⦋2⦌ ⟶ ⦋1⦌)).op w
  have hv : IsOver μ o v := hw.map μ (SimplexCategory.σ 1 : ⦋2⦌ ⟶ ⦋1⦌)
  have face : ∀ (φ : ⦋1⦌ ⟶ ⦋2⦌) (ψ : ⦋1⦌ ⟶ ⦋1⦌), φ ≫ SimplexCategory.σ 1 = ψ →
      S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) φ).op v =
        S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) ψ).op w := fun φ ψ e => by
    rw [← Functor.map_comp_apply, ← op_comp, ← e]
    exact congrArg (fun t => S.map (Quiver.Hom.op t) w) (funext fun i => by fin_cases i <;> rfl)
  have row : ∀ (r : Fin 3) (r' : Fin 2) (P : N.space.Obj),
      (SimplexCategory.σ 1 : ⦋2⦌ ⟶ ⦋1⦌).toOrderHom r = r' →
      IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r')).op w) P →
      IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ r)).op v) P := by
    rintro r _ P rfl hP
    rw [← Functor.map_comp_apply, ← op_comp]
    exact Eq.mpr (congrArg (fun t => IsRow μ N (S.map (Quiver.Hom.op t) w) P)
      (funext fun i => by fin_cases i <;> rfl)) hP
  have r₀ := row 0 0 A (by decide) hA
  have r₁ := row 1 1 T (by decide) hT
  have r₂ := row 2 1 T (by decide) hT
  have fid : ∀ φ : ⦋1⦌ ⟶ ⦋2⦌, φ ≫ SimplexCategory.σ 1 = 𝟙 _ →
      S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) φ).op v = w := fun φ e => by
    rw [face φ _ e, show (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (𝟙 ⦋1⦌)).op = 𝟙 (op (biIndex a 1)) from
      congrArg Quiver.Hom.op (funext fun i => by fin_cases i <;> rfl), Functor.map_id_apply]
  have d₂ := fid (SimplexCategory.δ 2) (by decide)
  have d₁ := fid (SimplexCategory.δ 1) (by decide)
  have d₀ : S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (SimplexCategory.δ 0)).op v = lastStep w :=
    face _ _ (by decide)
  let hu := hw.map μ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
  let u₀ := isRow_lastStep (N := N) (μ := μ) w 0 hT
  let u₁ := isRow_lastStep (N := N) (μ := μ) w 1 hT
  obtain ⟨η, hη⟩ := E.exists_carries_vcomp hN h v hv r₀ r₁ r₂ (SimplexCategory.σ 0)
  have e₀ := triplesChart_face μ μ' h N v hv _ _ _ r₀ r₁ r₂ (SimplexCategory.δ 2) d₂ hw hA hT
    (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ (N.space.compFirst A T T) rfl
  have e₁ := triplesChart_face μ μ' h N v hv _ _ _ r₀ r₁ r₂ (SimplexCategory.δ 0) d₀ hu u₀ u₁
    (snd _ _) (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ (N.space.compSecond A T T) rfl
  have e₂ := triplesChart_face μ μ' h N v hv _ _ _ r₀ r₁ r₂ (SimplexCategory.δ 1) d₁ hw hA hT
    (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (fun r : Fin 2 => by fin_cases r <;> rfl) _ _ (N.space.compComposite A T T) rfl
  obtain ⟨s₀, k₀⟩ := hη (SimplexCategory.δ 2) w d₂ hw A T hA hT _ _ _ (N.space.compFirst A T T)
    rfl (ClassChart.objMap_self d₂ _ e₀)
  obtain ⟨s₁, k₁⟩ := hη (SimplexCategory.δ 0) (lastStep w) d₀ hu T T u₀ u₁ _ _ _
    (N.space.compSecond A T T) rfl (ClassChart.objMap_self d₀ _ e₁)
  obtain ⟨s₂, k₂⟩ := hη (SimplexCategory.δ 1) w d₁ hw A T hA hT _ _ _
    (N.space.compComposite A T T) rfl (ClassChart.objMap_self d₁ _ e₂)
  rw [show SimplexCategory.δ 0 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ by decide] at k₁
  rw [show SimplexCategory.δ 1 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ by decide] at k₂
  rw [E.endo_of_isFixed hN w hw hA hT h _ (E.cell_vertex _ _ _ (.inr ⟨0, by decide⟩))] at k₀
  refine eq_rightCorner_of_square ι ρ _ (congrArg hoCat.mk s₀)
    (congrArg hoCat.mk (s₁.trans (lastStep_self h w hw hT))) (congrArg hoCat.mk s₂) η _ k₀ ?_ k₂
  exact eqToHom_comp_eq_of_eq (congrArg hoCat.mk s₁) (congrArg hoCat.mk (lastStep_self h w hw hT))
    k₁

end CornerCells

end HigherFusion

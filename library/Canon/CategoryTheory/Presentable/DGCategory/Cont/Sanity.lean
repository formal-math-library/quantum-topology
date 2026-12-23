import Canon.CategoryTheory.Presentable.DGCategory.Cont
import Canon.CategoryTheory.Presentable.DGCategory.Sanity

/-!
# Tests for the morphisms of DG categories

The identity functor is a morphism of `DGCat`: with the constant comparison it is linear over any
`W ⟶ V`, thus over the compact objects.
-/

namespace SSet.DGCatMapsSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open ComplementaryLemmas ComplementaryLemmas.comparedFunctors AdditionalLemmas.DGCategorySanity

theorem δ_zero_comp_σ_zero : stdSimplex.δ 0 ≫ stdSimplex.σ 0 = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (0 : Fin 2))

theorem δ_one_comp_σ_zero : stdSimplex.δ 1 ≫ stdSimplex.σ 0 = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (0 : Fin 2))

theorem δ_one_comp_σ_one : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (1 : Fin 2))

theorem δ_two_comp_σ_one : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (1 : Fin 2))

theorem δ_zero_comp_σ_one : stdSimplex.δ 0 ≫ stdSimplex.σ 1 =
    (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :=
  (CosimplicialObject.δ_comp_σ_of_le (X := stdSimplex.{u}) (i := (0 : Fin 2)) (j := (0 : Fin 1))
    le_rfl).trans ((congrArg (_ ≫ ·) stdSimplex.δ_zero_eq_const).trans (comp_const _ _))

theorem δ_two_comp_σ_zero : stdSimplex.δ 2 ≫ stdSimplex.σ 0 =
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :=
  (CosimplicialObject.δ_comp_σ_of_gt (X := stdSimplex.{u}) (i := (1 : Fin 2)) (j := (0 : Fin 1))
    (by decide)).trans ((congrArg (_ ≫ ·) stdSimplex.δ_one_eq_const).trans (comp_const _ _))

theorem whiskerLeft_const_zero {K X Y : SSet.{u}} (f : K ⟶ X) {a b : X ⟶ Y} (H : Homotopy a b) :
    K ◁ (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ f ▷ Δ[1] ≫ H.h =
      fst K Δ[1] ≫ f ≫ a := by
  have e : K ◁ (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ f ▷ Δ[1] =
      fst K Δ[1] ≫ f ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀]
  rw [reassoc_of% e, H.h₀]

theorem whiskerLeft_const_one {K X Y : SSet.{u}} (f : K ⟶ X) {a b : X ⟶ Y} (H : Homotopy a b) :
    K ◁ (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ f ▷ Δ[1] ≫ H.h =
      fst K Δ[1] ≫ f ≫ b := by
  have e : K ◁ (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ f ▷ Δ[1] =
      fst K Δ[1] ≫ f ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]
  rw [reassoc_of% e, H.h₁]

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- The identity functor with the constant comparison is linear, over any `W ⟶ V`. -/
theorem isOplaxLinear_id {W M : SSet.{u}} (ι : W ⟶ V) (A : μ.LeftAction M) :
    IsOplaxLinear ι A A (𝟙 M) (fst _ _ ≫ ι ▷ M ≫ A.act) where
  associativity {K} v w vw m h := by
    refine ⟨_ ◁ stdSimplex.σ 1 ≫ lift (v ≫ ι) (lift (w ≫ ι) m) ▷ Δ[1] ≫ A.associator.h,
      _ ◁ stdSimplex.σ 1 ≫ lift (v ≫ ι) (lift (w ≫ ι) m) ▷ Δ[1] ≫ A.associator.h,
      _ ◁ stdSimplex.σ 0 ≫ lift (v ≫ ι) (lift (w ≫ ι) m) ▷ Δ[1] ≫ A.associator.h,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← whiskerLeft_comp_assoc, δ_two_comp_σ_one, whiskerLeft_id, Category.id_comp,
        Category.comp_id]
    · rw [← whiskerLeft_comp_assoc, δ_zero_comp_σ_one, whiskerLeft_const_one]
      simp
    · rw [← whiskerLeft_comp_assoc, δ_two_comp_σ_one, ← whiskerLeft_comp_assoc, δ_one_comp_σ_one]
    · rw [← whiskerLeft_comp_assoc, δ_zero_comp_σ_one, whiskerLeft_const_one]
      simp only [← Category.assoc]
      congr 1
    · rw [← whiskerLeft_comp_assoc, δ_two_comp_σ_zero, whiskerLeft_const_zero]
      have h' := congrArg (fun f => lift f m ≫ A.act) h
      simp at h' ⊢
      simp [← h']
    · rw [← whiskerLeft_comp_assoc, δ_zero_comp_σ_zero, whiskerLeft_id, Category.id_comp,
        Category.comp_id]
    · rw [← whiskerLeft_comp_assoc, δ_one_comp_σ_zero, ← whiskerLeft_comp_assoc, δ_one_comp_σ_one]
  unit {K} e m h := by
    refine ⟨_ ◁ stdSimplex.σ 0 ≫ m ▷ Δ[1] ≫ A.unitor.h, ?_, ?_, ?_⟩
    · rw [← whiskerLeft_comp_assoc, δ_two_comp_σ_zero, whiskerLeft_const_zero]
      simp only [whiskerRight_fst_assoc, lift_whiskerRight_assoc, h]
      simp only [← Category.assoc]
      congr 1
    · rw [← whiskerLeft_comp_assoc, δ_zero_comp_σ_zero, whiskerLeft_id, Category.id_comp,
        Category.comp_id]
    · rw [← whiskerLeft_comp_assoc, δ_one_comp_σ_zero, whiskerLeft_id, Category.id_comp,
        Category.comp_id]

theorem mapsToColimit_id {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (hc : IsColimitCocone c) : MapsToColimit (𝟙 X) c := by
  rw [MapsToColimit, Category.comp_id]
  refine ⟨c, rfl, ?_, hc⟩
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

theorem isExact_id (X : SSet.{u}) : IsExact (𝟙 X) := fun K _ p c hc => by
  rw [CategoryTheory.Functor.map_id]
  exact mapsToColimit_id c hc

/-- The identity of a DG category is a morphism of `DGCat`. -/
theorem exists_id_mem_maps (D : DGCat.{w} V μ) :
    ∃ x ∈ (DGCat.maps D D).obj (.op ⦋0⦌), functor x = 𝟙 D.carrier := by
  have h : ((compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act) ≫ 𝟙 D.carrier =
      (compactObjects.{w} V : SSet.{u}) ◁ 𝟙 D.carrier ≫
        (compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act := by
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
  obtain ⟨x, hx, hx'⟩ := exists_eq (𝟙 D.carrier) (constHomotopy h)
  refine ⟨x, fun f => ?_, hx⟩
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  have e : (comparedFunctors ((compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act)
      ((compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act)).map (𝟙 _) x = x := by simp
  rw [op_id, e]
  refine ⟨hx ▸ ⟨isExact_id _, .aleph0, Cardinal.isRegular_aleph0, fun _ _ _ c _ hc =>
    mapsToColimit_id c hc⟩, componentwiseInvertible_congr hx'.symm
      (componentwiseInvertible_constHomotopy h), ?_⟩
  rw [hx']
  convert isOplaxLinear_id (compactObjects.{w} V).ι D.action using 1
  simp [constHomotopy]

end SSet.DGCatMapsSanity

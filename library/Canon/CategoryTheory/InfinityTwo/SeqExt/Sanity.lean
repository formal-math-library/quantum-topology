import Canon.CategoryTheory.InfinityTwo.SeqExt
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.SquareSides

/-!
# Tests for the extended simplicial category

* `bijective_strings`: the objects of the level `n` of the grids in `H` are the strings of `n`
  1-morphisms of `H`.
* `bijective_columns`: the `m`-simplices of the level `0` are the strings of `m` 1-morphisms of `H`.
* `exists_cell`: a morphism of the level `1` is a square filled by a 2-morphism.
* `exists_ne`: for the category `[1]` the level `0` has a morphism between different objects.
-/

section

universe u

open CategoryTheory Opposite Simplicial CategoryTheory.SimplicialObject

namespace ComplementaryLemmas.TwoCategory.SeqExtTests

variable {H : SimplicialObject SSet.{u}} {m n p q : SimplexCategory}

/-- The value of a grid in `H` at a string of 1-morphisms of `[m] ⊛ [n]`. -/
def value (φ : gray.obj (m, n) ⟶ H) (s : GraySimplex m n p ⦋0⦌) : (H.obj (op p)) _⦋0⦌ :=
  (φ.app (op p)).app (op ⦋0⦌) ⟨s⟩

theorem map_value (φ : gray.obj (m, n) ⟶ H) (s : GraySimplex m n p ⦋0⦌) (θ : q ⟶ p) :
    (H.map θ.op).app _ (value φ s) = value φ (s.restrict θ) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality θ.op) (op ⦋0⦌)) ⟨s⟩).symm

/-- Grids in `H` are equal when they agree on a string from which all simplices arise. -/
theorem grid_ext {φ ψ : gray.obj (m, n) ⟶ H} (t : GraySimplex m n p ⦋0⦌)
    (ht : ∀ {a b : SimplexCategory} (s : GraySimplex m n a b), ∃ θ : a ⟶ p,
      s = (t.restrict θ).reindex (SimplexCategory.const b ⦋0⦌ 0))
    (h : value φ t = value ψ t) : φ = ψ := by
  have key (φ : gray.obj (m, n) ⟶ H) {a b : SimplexCategory} (θ : a ⟶ p) :
      (φ.app (op a)).app (op b) ⟨(t.restrict θ).reindex (SimplexCategory.const b ⦋0⦌ 0)⟩ =
        (H.obj (op a)).map (SimplexCategory.const b ⦋0⦌ 0).op ((H.map θ.op).app _ (value φ t)) := by
    rw [map_value]
    exact NatTrans.naturality_apply (φ.app (op a)) (SimplexCategory.const b ⦋0⦌ 0).op
      ⟨t.restrict θ⟩
  ext a b ⟨s⟩
  obtain ⟨θ, rfl⟩ := ht s
  exact (key φ θ).trans ((congrArg _ (congrArg _ h)).trans (key ψ θ).symm)

theorem value_gridMap (f : Fin (m.len + 1) × Fin (n.len + 1) →o Fin (p.len + 1))
    (x : (H.obj (op p)) _⦋0⦌) (s : GraySimplex m n q ⦋0⦌) :
    value (gridMap H f x) s = (H.map (gridIndex f s.row s.col).op).app _ x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))
  change (H.obj (op q)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
  rw [h, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The objects of the level `n` are the strings of `n` 1-morphisms. -/
theorem bijective_strings : Function.Bijective
    fun φ : ((gridObject H).obj (op n)) _⦋0⦌ => value φ (GraySimplex.chain ⦋0⦌ n) := by
  refine ⟨fun φ ψ h => grid_ext _ (fun s => ⟨s.col, GraySimplex.ext_zero ?_⟩) h,
    fun x => ⟨gridMap H OrderHom.snd x, (value_gridMap OrderHom.snd x _).trans ?_⟩⟩
  · exact (Category.comp_id s.col).symm
  · rw [show gridIndex OrderHom.snd (GraySimplex.chain ⦋0⦌ n).row (GraySimplex.chain ⦋0⦌ n).col =
      𝟙 n from rfl, op_id, H.map_id]
    rfl

/-- A simplex of `[m] ⊛ [0]` is determined by its rows. -/
theorem ext_row {s t : GraySimplex m ⦋0⦌ p q} (h : s.row = t.row) : s = t :=
  GraySimplex.ext h (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))) (funext fun _ => funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)

/-- The longest string in `[m] ⊛ [0]`. -/
def column (m : SimplexCategory) : GraySimplex m ⦋0⦌ m ⦋0⦌ :=
  ⟨𝟙 m, SimplexCategory.const m ⦋0⦌ 0, fun _ _ => 0, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
    fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩

/-- The `m`-simplices of the level `0` are the strings of `m` 1-morphisms. -/
theorem bijective_columns : Function.Bijective
    fun φ : ((gridObject H) _⦋0⦌).obj (op m) => value φ (column m) := by
  refine ⟨fun φ ψ h => grid_ext _ (fun s => ⟨s.row, ext_row ?_⟩) h,
    fun x => ⟨gridMap H OrderHom.fst x, (value_gridMap OrderHom.fst x _).trans ?_⟩⟩
  · exact (Category.comp_id s.row).symm
  · rw [show gridIndex OrderHom.fst (column m).row (column m).col = 𝟙 m from rfl, op_id, H.map_id]
    rfl

/-- The values of a grid at the faces of a 2-morphism of `[m] ⊛ [n]`. -/
theorem hasCell_value (φ : gray.obj (m, n) ⟶ H) (s : GraySimplex m n ⦋1⦌ ⦋1⦌) :
    HasCell H (value φ (s.reindex (SimplexCategory.δ 1)))
      (value φ (s.reindex (SimplexCategory.δ 0))) :=
  ⟨(φ.app (op ⦋1⦌)).app (op ⦋1⦌) ⟨s⟩,
    (NatTrans.naturality_apply (φ.app (op ⦋1⦌)) (SimplexCategory.δ 1).op ⟨s⟩).symm,
    (NatTrans.naturality_apply (φ.app (op ⦋1⦌)) (SimplexCategory.δ 0).op ⟨s⟩).symm⟩

theorem δ_one_eq : (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  fin_cases a
  rfl

theorem δ_zero_eq : (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  fin_cases a
  rfl

/-- A morphism of the level `1` from the 1-morphism `f` to the 1-morphism `g` has 1-morphisms `a`
and `b` as components, and a 2-morphism from the composite of `f` and `b` to that of `a` and `g`. -/
theorem exists_cell (φ : ((gridObject H) _⦋1⦌) _⦋1⦌) : ∃ h h' : (H _⦋1⦌) _⦋0⦌,
    IsComposite H (value (((gridObject H) _⦋1⦌).δ 1 φ) (GraySimplex.chain ⦋0⦌ ⦋1⦌))
      (value (((gridObject H).δ 0).app (op ⦋1⦌) φ) (column ⦋1⦌)) h ∧
    IsComposite H (value (((gridObject H).δ 1).app (op ⦋1⦌) φ) (column ⦋1⦌))
      (value (((gridObject H) _⦋1⦌).δ 0 φ) (GraySimplex.chain ⦋0⦌ ⦋1⦌)) h' ∧
    HasCell H h h' := by
  have key (φ : gray.obj (⦋1⦌, ⦋1⦌) ⟶ H) : ∃ h h' : (H _⦋1⦌) _⦋0⦌,
      IsComposite H
        (value φ ((GraySimplex.chain ⦋0⦌ ⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)))
        (value φ ((GraySimplex.vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))) h ∧
      IsComposite H
        (value φ ((GraySimplex.vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
        (value φ ((GraySimplex.chain ⦋0⦌ ⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _))) h' ∧
      HasCell H h h' := by
    have h := hasCell_value φ GraySimplex.corner
    rw [GraySimplex.corner_reindex_one, GraySimplex.corner_reindex_zero] at h
    refine ⟨_, _, ⟨value φ GraySimplex.rightDown, ?_, ?_, map_value φ _ _⟩,
      ⟨value φ GraySimplex.downRight, ?_, ?_, map_value φ _ _⟩, h⟩
    · rw [← GraySimplex.rightDown_restrict_two]
      exact map_value φ _ _
    · rw [← GraySimplex.rightDown_restrict_zero]
      exact map_value φ _ _
    · rw [← GraySimplex.downRight_restrict_two]
      exact map_value φ _ _
    · rw [← GraySimplex.downRight_restrict_zero]
      exact map_value φ _ _
  have h := key φ
  rw [← δ_one_eq, ← δ_zero_eq, show GraySimplex.vertical ⦋1⦌ ⦋0⦌ 1 0 = column ⦋1⦌ from
    ext_row (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
      fin_cases a <;> rfl)))] at h
  exact h

/-- The ends of a morphism of the level `0` are those of its 1-morphism. -/
theorem value_face (i : Fin 2) (e : ((gridObject H) _⦋0⦌) _⦋1⦌) :
    value (((gridObject H) _⦋0⦌).δ i e) (column ⦋0⦌) = (H.δ i).app _ (value e (column ⦋1⦌)) :=
  (congrArg (value (m := ⦋1⦌) (n := ⦋0⦌) e) (ext_row ((Category.id_comp _).trans
    (Category.comp_id _).symm))).trans (map_value e (column ⦋1⦌) (SimplexCategory.δ i)).symm

/-- For the category `[1]` the level `0` has a morphism between different objects. -/
theorem exists_ne : ∃ e : ((gridObject AdditionalLemmas.arrow.{u}) _⦋0⦌) _⦋1⦌,
    ((gridObject AdditionalLemmas.arrow.{u}) _⦋0⦌).δ 1 e ≠
      ((gridObject AdditionalLemmas.arrow.{u}) _⦋0⦌).δ 0 e := by
  let x : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  obtain ⟨e, he⟩ := (bijective_columns (H := AdditionalLemmas.arrow.{u}) (m := ⦋1⦌)).2 x
  refine ⟨e, fun h => ?_⟩
  have h₁ := (value_face 1 e).symm.trans ((congrArg (value · (column ⦋0⦌)) h).trans
    (value_face 0 e))
  have h₂ : (Δ[1] : SSet.{u}).δ 1 x = (Δ[1] : SSet.{u}).δ 0 x := by
    rw [← show _ = x from he]
    exact h₁
  exact absurd (congrArg (fun t => (SSet.stdSimplex.objEquiv t).toOrderHom 0) h₂) (by decide)

end ComplementaryLemmas.TwoCategory.SeqExtTests

end

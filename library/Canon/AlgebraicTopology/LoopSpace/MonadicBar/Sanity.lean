import Canon.AlgebraicTopology.LoopSpace.MonadicBar
import Canon.AlgebraicTopology.Operad.Basic

universe v₁ v₂ v₃ u₁ u₂ u₃ u v

open CategoryTheory Limits Opposite CartesianMonoidalCategory Simplicial

namespace CategoryTheory.Monad

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {T : Monad C}

variable (X : T.Algebra) (F : RightModule T D)

/-- `d₀ d₁ = d₀ d₀ : F T² X ⟶ F X` (associativity of the right action `λ`). -/
theorem barFace_one_zero : T.barFace X F 1 0 ≫ T.barFace X F 0 0 =
    T.barFace X F 1 1 ≫ T.barFace X F 0 0 :=
  (F.assoc X.A).symm

/-- `d₀ d₂ = d₁ d₀ : F T² X ⟶ F X` (naturality of `λ` at `ξ`). -/
theorem barFace_two_zero : T.barFace X F 1 2 ≫ T.barFace X F 0 0 =
    T.barFace X F 1 0 ≫ T.barFace X F 0 1 :=
  F.act.naturality X.a

/-- `d₁ d₂ = d₁ d₁ : F T² X ⟶ F X` (associativity of the algebra `ξ`). -/
theorem barFace_two_one : T.barFace X F 1 1 ≫ T.barFace X F 0 1 =
    T.barFace X F 1 2 ≫ T.barFace X F 0 1 := by
  show F.F.map (T.μ.app X.A) ≫ F.F.map X.a = F.F.map (T.map X.a) ≫ F.F.map X.a
  rw [← F.F.map_comp, ← F.F.map_comp, X.assoc]

/-- `d₀ s₀ = 1 = d₁ s₀ : F X ⟶ F X` (unit laws of `λ` and `ξ`). -/
theorem barFace_barTailDegeneracy :
    F.F.map (T.barTailDegeneracy X 0 0) ≫ T.barFace X F 0 0 = 𝟙 _ ∧
      F.F.map (T.barTailDegeneracy X 0 0) ≫ T.barFace X F 0 1 = 𝟙 _ := by
  refine ⟨F.unit X.A, ?_⟩
  show F.F.map (T.η.app X.A) ≫ F.F.map X.a = 𝟙 _
  rw [← F.F.map_comp, X.unit]
  exact F.F.map_id _

/-- Over the identity monad, the constant simplicial object on `F X` (with the identifications
`F Tᵠ X = F X`) is a two-sided bar construction `B_*(F, 1, X)`. -/
theorem nonempty_twoSidedBar_id (X : (Monad.id C).Algebra) (F : RightModule (Monad.id C) D) :
    Nonempty ((Monad.id C).TwoSidedBar X F) := by
  have hX : X.a = 𝟙 X.A := (Category.id_comp _).symm.trans X.unit
  have hF (Y : C) : F.act.app Y = 𝟙 _ :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ F.act.app Y) (F.F.map_id Y).symm).trans
      (F.unit Y))
  have hI (q : ℕ) : (Monad.id C).barIter X q = X.A := by
    induction q with
    | zero => rfl
    | succ q ih => exact ih
  have hface (k : ℕ) (j : Fin (k + 1)) : (Monad.id C).barTailFace X k j = 𝟙 _ := by
    induction k with
    | zero => exact hX
    | succ k ih =>
      obtain ⟨_ | j, h⟩ := j
      · rfl
      · exact (congrArg (Monad.id C).map (ih ⟨j, by omega⟩)).trans ((Monad.id C).map_id _)
  have hdeg (k : ℕ) (j : Fin (k + 1)) : (Monad.id C).barTailDegeneracy X k j = 𝟙 _ := by
    induction k with
    | zero =>
      obtain ⟨_ | j, h⟩ := j
      · rfl
      · omega
    | succ k ih =>
      obtain ⟨_ | j, h⟩ := j
      · rfl
      · exact (congrArg (Monad.id C).map (ih ⟨j, by omega⟩)).trans ((Monad.id C).map_id _)
  have hbar (k : ℕ) (i : Fin (k + 2)) : (Monad.id C).barFace X F k i = 𝟙 _ := by
    induction i using Fin.cases with
    | zero => exact hF _
    | succ j => exact (congrArg F.F.map (hface k j)).trans (F.F.map_id _)
  exact ⟨{
    toSimplicialObject := (Functor.const _).obj (F.F.obj X.A)
    iso := fun q ↦ eqToIso (congrArg F.F.obj (hI q).symm)
    δ_eq := fun k i ↦ by
      rw [show (Monad.id C).barFace X F k i =
          eqToHom (congrArg F.F.obj ((hI (k + 1)).trans (hI k).symm)) from
        (hbar k i).trans (eqToHom_refl _ _).symm]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_refl]
      rfl
    σ_eq := fun k j ↦ by
      rw [show F.F.map ((Monad.id C).barTailDegeneracy X k j) =
          eqToHom (congrArg F.F.obj ((hI k).trans (hI (k + 1)).symm)) from
        ((congrArg F.F.map (hdeg k j)).trans (F.F.map_id _)).trans (eqToHom_refl _ _).symm]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_refl]
      rfl }⟩

namespace TwoSidedBar

variable {X} {X' X'' : T.Algebra} {F} {F' F'' : RightModule T D}

/-- `B_*(1, 1, 1) = 1`. -/
theorem map_id (B : T.TwoSidedBar X F) : B.map B (𝟙 X) (𝟙 F) = 𝟙 _ := by
  have h (q : ℕ) : barIterMap (𝟙 X) q = 𝟙 _ := by
    induction q with
    | zero => rfl
    | succ q ih => exact (congrArg T.map ih).trans (T.map_id _)
  ext n
  simp [map, mapApp, h]

/-- `B_*(ψ φ, 1, g f) = B_*(ψ, 1, g) B_*(φ, 1, f)`. -/
theorem map_comp (B : T.TwoSidedBar X F) (B' : T.TwoSidedBar X' F')
    (B'' : T.TwoSidedBar X'' F'') (f : X ⟶ X') (g : X' ⟶ X'') (φ : F ⟶ F') (ψ : F' ⟶ F'') :
    B.map B'' (f ≫ g) (φ ≫ ψ) = B.map B' f φ ≫ B'.map B'' g ψ := by
  have h (q : ℕ) : barIterMap (f ≫ g) q = barIterMap f q ≫ barIterMap g q := by
    induction q with
    | zero => rfl
    | succ q ih => exact (congrArg T.map ih).trans (T.map_comp _ _)
  ext n
  simp [map, mapApp, h, φ.τ.naturality_assoc]

end TwoSidedBar

end CategoryTheory.Monad

namespace CategoryTheory.SimplicialObject

/-- The map induced by `f : Z₀ ⟶ Y` restricts to `f` on the vertices. -/
theorem realizationιZero_desc (Z : SimplicialObject TopCat.{u}) {Y : TopCat.{u}}
    (f : Z _⦋0⦌ ⟶ Y) (hf : Z.δ 0 ≫ f = Z.δ 1 ≫ f) :
    Z.realizationιZero ≫ Z.realizationDescZero f hf = f := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _
    (coend.ι_desc (F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj Z) _ _ ⦋0⦌)).trans ?_
  refine (lift_fst_assoc _ _ _).trans ?_
  simp only [h, op_id, Z.map_id, Category.id_comp]

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Monad.TwoSidedBar

variable {C : Type u₁} [Category.{v₁} C] {T : Monad C} {X X' : T.Algebra}
  {F F' : RightModule T TopCat.{u}} (B : T.TwoSidedBar X F) (B' : T.TwoSidedBar X' F')

/-- `ε(α) τ(ξ) = α ξ`. -/
theorem tau_comp_epsilon {Y Y' : TopCat.{u}} (ξ : Y ⟶ F.F.obj X.A) (α : F.F.obj X.A ⟶ Y')
    (hα : F.act.app X.A ≫ α = F.F.map X.a ≫ α) : B.tau ξ ≫ B.epsilon α hα = ξ ≫ α := by
  refine (Category.assoc _ _ _).trans (congrArg (ξ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  rw [epsilon, SimplicialObject.realizationιZero_desc]
  exact Iso.inv_hom_id_assoc (B.iso 0) α

/-- Naturality of `τ` in `(φ, f)`: `B(φ, 1, f) τ(ξ) = τ(φ F f ξ)`. -/
theorem tau_comp_realizationMap {Y : TopCat.{u}} (ξ : Y ⟶ F.F.obj X.A) (f : X ⟶ X')
    (φ : F ⟶ F') :
    B.tau ξ ≫ B.realizationMap B' f φ = B'.tau (ξ ≫ F.F.map f.f ≫ φ.τ.app X'.A) := by
  have hι {Z Z' : SimplicialObject TopCat.{u}} (g : Z ⟶ Z') :
      Z.realizationιZero ≫ SimplicialObject.geometricRealization.map g =
        g.app _ ≫ Z'.realizationιZero := by
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ (coend.ι_map (F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj Z)
      ((SimplexCategory.realizationBifunctor (𝟭 _)).map g) ⦋0⦌)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    congr 1
  unfold tau realizationMap
  refine (Category.assoc _ _ _).trans ((whisker_eq ξ ?_).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).trans ((whisker_eq _ (hι _)).trans ?_)
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ((Iso.inv_hom_id_assoc (B.iso 0) _).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((whisker_eq _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)

/-- Naturality of `ε` in `(φ, f)`: `ε(α) B(φ, 1, f) = ε(α φ F f)`. -/
theorem realizationMap_comp_epsilon {Y : TopCat.{u}} (f : X ⟶ X') (φ : F ⟶ F')
    (α : F'.F.obj X'.A ⟶ Y) (hα : F'.act.app X'.A ≫ α = F'.F.map X'.a ≫ α)
    (hα' : F.act.app X.A ≫ F.F.map f.f ≫ φ.τ.app X'.A ≫ α =
      F.F.map X.a ≫ F.F.map f.f ≫ φ.τ.app X'.A ≫ α) :
    B.realizationMap B' f φ ≫ B'.epsilon α hα =
      B.epsilon (F.F.map f.f ≫ φ.τ.app X'.A ≫ α) hα' := by
  unfold epsilon SimplicialObject.realizationDescZero realizationMap
  refine coend.hom_ext fun n ↦ ?_
  refine (coend.ι_map_assoc (F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj
    B.toSimplicialObject) ((SimplexCategory.realizationBifunctor (𝟭 _)).map (B.map B' f φ))
    n _).trans ?_
  refine (whisker_eq _ (coend.ι_desc _ _ n)).trans ((whiskerRight_fst_assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (coend.ι_desc (F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj
    B.toSimplicialObject) _ _ n).symm
  refine whisker_eq _ ((((B.map B' f φ).naturality_assoc _ _).symm.trans ?_))
  refine whisker_eq _ ?_
  simp only [map, mapApp, Category.assoc]
  exact whisker_eq _ (whisker_eq _ (whisker_eq _ (Iso.inv_hom_id_assoc (B'.iso 0) α)))

end CategoryTheory.Monad.TwoSidedBar

/-- Under the right action of `π ≤ Σⱼ` on `C(j)`, `θ(c σ, y) = θ(c, σ y)`, `(σy)ᵢ = y_{σ⁻¹ i}`:
the identification made in `e[C(j), π, X]`. -/
theorem Operad.Algebra.act_smul {C : Operad.{u}} {X : Type v} [TopologicalSpace X] {x₀ : X}
    (A : C.Algebra X x₀) {j : ℕ} {π : Subgroup (Equiv.Perm (Fin j))} (σ : πᵐᵒᵖ) (c : C.ops j)
    (y : Fin j → X) : A.act (σ • c) y = A.act c (y ∘ (σ.unop : Equiv.Perm (Fin j)).symm) :=
  A.act_relabel _ _ _

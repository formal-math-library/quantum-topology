import Canon.AlgebraicTopology.Spectrum.Sequential.StableModelStructure

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Sequential.StableModelStructure

/-- The codiscrete simplicial set on `S`, whose `k`-simplices are `(k+1)`-tuples in `S`. -/
def codiscrete (S : Type u) : SSet.{u} where
  obj k := Fin (k.unop.len + 1) → S
  map θ := ↾fun x => x ∘ θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map into `codiscrete S` with vertex function `g`. -/
def codiscreteLift (Y : SSet.{u}) {S : Type u} (g : Y _⦋0⦌ → S) : Y ⟶ codiscrete S where
  app k := ↾fun y i => g (Y.map (SimplexCategory.const ⦋0⦌ k.unop i).op y)
  naturality k k' θ := by
    ext y
    funext i
    change g (Y.map (SimplexCategory.const ⦋0⦌ k'.unop i).op (Y.map θ y)) =
      g (Y.map (SimplexCategory.const ⦋0⦌ k.unop (θ.unop.toOrderHom i)).op y)
    rw [← Functor.map_comp_apply]
    rfl

/-- `codiscreteLift Y g` has vertex function `g`. -/
theorem codiscreteLift_app_zero (Y : SSet.{u}) {S : Type u} (g : Y _⦋0⦌ → S) (y : Y _⦋0⦌) :
    (codiscreteLift Y g).app _ y 0 = g y := by
  change g (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = g y
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- A map into `codiscrete S` is determined by its vertex function. -/
theorem codiscrete_hom_ext {Y : SSet.{u}} {S : Type u} {φ ψ : Y ⟶ codiscrete S}
    (h : ∀ y : Y _⦋0⦌, φ.app _ y 0 = ψ.app _ y 0) : φ = ψ := by
  ext k y
  funext i
  have key : ∀ χ : Y ⟶ codiscrete S,
      χ.app k y i = χ.app _ (Y.map (SimplexCategory.const ⦋0⦌ k.unop i).op y) 0 := fun χ =>
    (congrFun (ConcreteCategory.congr_hom
      (χ.naturality (SimplexCategory.const ⦋0⦌ k.unop i).op) y) 0).symm
  exact (key φ).trans ((h _).trans (key ψ).symm)

/-- The vertex `false` of `codiscrete (ULift Bool)`. -/
def codiscreteBase : (codiscrete (ULift.{u} Bool)) _⦋0⦌ := fun _ => ⟨false⟩

/-- The levelwise-codiscrete spectrum on `ULift Bool`, based at `false`, with constant
structure maps. -/
def codiscreteBool : SSet.Spectrum.{u} where
  X _ := codiscrete (ULift.{u} Bool)
  base _ := SSet.const codiscreteBase
  σ _ := SSet.const codiscreteBase
  σ_base _ := rfl
  σ_boundary _ := rfl

/-- The collapse of `codiscreteBool` onto its base point, levelwise constant at `false`. -/
def collapse : codiscreteBool.{u} ⟶ codiscreteBool.{u} where
  app _ := SSet.const codiscreteBase
  base _ := rfl
  σ _ := rfl

/-- A constant map of simplicial sets takes the value `v` on vertices. -/
theorem const_app_zero {X Y : SSet.{u}} (v : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const v : X ⟶ Y).app _ x = v := by
  change Y.map _ v = v
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The level maps of the contraction of `codiscreteBool`: the map
`codiscrete Bool ⊗ Δ[1] → codiscrete Bool` with vertex function `(x, 0) ↦ x`,
`(x, 1) ↦ false`. -/
def contractionLevel : codiscrete (ULift.{u} Bool) ⊗ Δ[1] ⟶ codiscrete (ULift.{u} Bool) :=
  codiscreteLift _ fun p => if SSet.stdSimplex.obj₀Equiv p.2 = 1 then ⟨false⟩ else p.1 0

/-- The vertex function of `contractionLevel`. -/
theorem contractionLevel_app_zero (p : (codiscrete (ULift.{u} Bool) ⊗ Δ[1]) _⦋0⦌) :
    contractionLevel.app _ p 0 =
      if SSet.stdSimplex.obj₀Equiv p.2 = 1 then ⟨false⟩ else p.1 0 :=
  codiscreteLift_app_zero _ _ p

/-- `ι₀` puts a vertex at the vertex `0` of `Δ[1]`. -/
theorem ι₀_app_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.stdSimplex.obj₀Equiv (SSet.ι₀.app _ x).2 = 0 := by
  change SSet.stdSimplex.obj₀Equiv ((SSet.const _ : X ⟶ Δ[1]).app _ x) = 0
  rw [const_app_zero, Equiv.apply_symm_apply]

/-- `ι₁` puts a vertex at the vertex `1` of `Δ[1]`. -/
theorem ι₁_app_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.stdSimplex.obj₀Equiv (SSet.ι₁.app _ x).2 = 1 := by
  change SSet.stdSimplex.obj₀Equiv ((SSet.const _ : X ⟶ Δ[1]).app _ x) = 1
  rw [const_app_zero, Equiv.apply_symm_apply]

/-- The contraction of the levelwise-codiscrete spectrum on two points: a homotopy
`codiscreteBool ∧ Δ[1]₊ → codiscreteBool` from its identity to its collapse onto the base point,
levelwise the map `Aₙ ⊗ Δ[1] → Aₙ` with vertex function `(x, 0) ↦ x`, `(x, 1) ↦ ∗`, based and
compatible with the structure maps (Hovey–Shipley–Smith, Symmetric spectra, Definition 4.2.1,
part 1). -/
def boolContraction :
    SSet.Spectrum.Homotopy (𝟙 codiscreteBool.{u}) collapse where
  app n :=
    { h := contractionLevel
      h₀ := codiscrete_hom_ext fun y => by
        refine (contractionLevel_app_zero (SSet.ι₀.app _ y)).trans ?_
        refine (if_neg ((ι₀_app_zero y).trans_ne zero_ne_one)).trans ?_
        rfl
      h₁ := codiscrete_hom_ext fun y => by
        refine (contractionLevel_app_zero (SSet.ι₁.app _ y)).trans ?_
        refine (if_pos (ι₁_app_zero y)).trans ?_
        rfl
      rel := by
        ext k ⟨⟨x, hx⟩, _⟩
        exact hx.elim }
  base n := codiscrete_hom_ext fun y => by
    refine (contractionLevel_app_zero _).trans ?_
    split_ifs <;> rfl
  σ n := codiscrete_hom_ext fun y => by
    refine Eq.trans ?_ (contractionLevel_app_zero _).symm
    split_ifs <;> rfl

/-- The contraction is not the constant homotopy: its endpoints `𝟙` and `collapse` differ
(the vertex `true` of level `0` is not fixed by `collapse`). -/
theorem id_ne_collapse : (𝟙 codiscreteBool.{u}) ≠ collapse := by
  intro h
  have := congrArg (fun f : codiscreteBool.{u} ⟶ codiscreteBool.{u} =>
    ((SSet.Spectrum.Hom.app f 0).app _
      (show (codiscrete (ULift.{u} Bool)) _⦋0⦌ from fun _ => ⟨true⟩)) 0) h
  exact Bool.noConfusion (congrArg ULift.down this)

end HT.Witnesses.AlgebraicTopology.Spectrum.Sequential.StableModelStructure

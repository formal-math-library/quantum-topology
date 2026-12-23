/-
The centralizer of a monoidal category by its universal natural transformation.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad
import Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix
import Canon.Lemmas.CategoryTheory.CentralMonad.CentralizerOfConjCoend
import Canon.Lemmas.CategoryTheory.CentralMonad.SourceForm

/-!
# Centralizers by universal natural transformations

Bruguières and Virelizier define the centralizer of an endofunctor, here the identity, by a
universal natural transformation `∂_{V,Y} : V ⊗ Y ⟶ Y ⊗ Z(V)`, and the monad, the comonoidal
structure and the R-matrix by equations for `∂`. The library takes the coends
`∫^Y ∨Y ⊗ V ⊗ Y` and equations on their legs. Here the source's definitions are stated in full and
the two are shown to agree.

## Main statements

* `Checks.HopfMonad.isCentralizerAt_transpose`, `Checks.HopfMonad.exists_centralizer`:
  centralizers.
* `Checks.HopfMonad.existsUnique_map`: the functor.
* `Checks.HopfMonad.exists_structure_iff`, `Checks.HopfMonad.isSourceStructure_toMonad`: the
  product, the unit and the comonoidal structure.
* `Checks.HopfMonad.rMatrix_eq`, `Checks.HopfMonad.eq_centerAction_iff`: the R-matrix and the
  action of a half-braiding.
-/

universe v u

namespace Checks.HopfMonad

open CategoryTheory MonoidalCategory Limits CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The source's centralizer of the identity functor at `V`: an object `T` with a natural
transformation `d_Y : V ⊗ Y ⟶ Y ⊗ T` through which every natural transformation
`V ⊗ Y ⟶ Y ⊗ W` factors, by exactly one morphism `T ⟶ W`. -/
structure IsCentralizerAt (V T : C) (d : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ T) : Prop where
  /-- Naturality. -/
  natural : ∀ {X Y : C} (f : X ⟶ Y), V ◁ f ≫ d Y = d X ≫ f ▷ T
  /-- The universal property. -/
  existsUnique : ∀ (W : C) (e : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ W),
    (∀ {X Y : C} (f : X ⟶ Y), V ◁ f ≫ e Y = e X ≫ f ▷ W) →
      ∃! r : T ⟶ W, ∀ Y : C, d Y ≫ Y ◁ r = e Y

variable [RightRigidCategory C]

/-- The source's transformation `∂_{V,Y} = (Y ⊗ i^V_Y)(coev_Y ⊗ V ⊗ Y)` of a centralizer. -/
def transpose (Z : Centralizer C) (V Y : C) : V ⊗ Y ⟶ Y ⊗ (Z.cowedge V).pt :=
  (λ_ (V ⊗ Y)).inv ≫ η_ Y (Yᘁ : C) ▷ (V ⊗ Y) ≫ (α_ Y (Yᘁ : C) (V ⊗ Y)).hom ≫
    Y ◁ ((α_ (Yᘁ : C) V Y).inv ≫ Z.ι V Y)

/-- The transformation is the bent leg. -/
theorem transpose_eq (Z : Centralizer C) (V Y : C) : transpose Z V Y = bend (Z.leg V) Y := by
  simp [transpose, bend, tensorLeftHomEquiv, Centralizer.leg]

/-- The coends of a centralizer with the transformations `∂` are centralizers in the sense of the
source. -/
theorem isCentralizerAt_transpose (Z : Centralizer C) (V : C) :
    IsCentralizerAt V (Z.cowedge V).pt (transpose Z V) where
  natural f := by
    simpa only [transpose_eq] using bend_natural (Z.isDinatural_leg V) f
  existsUnique W e he := by
    simpa only [transpose_eq] using Z.existsUnique_natural_factor V W e he

/-- The family `∨Y ⊗ V ⊗ Y ⟶ T` that a natural transformation gives by an evaluation of `Y` is
dinatural. -/
theorem isDinatural_symm {V T : C} {d : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ T}
    (hd : ∀ {X Y : C} (f : X ⟶ Y), V ◁ f ≫ d Y = d X ≫ f ▷ T) :
    IsDinatural fun Y : C => (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) T).symm (d Y) := by
  intro A B f
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ ((fᘁ : (Bᘁ : C) ⟶ (Aᘁ : C)) ▷ (V ⊗ A) ≫ (Aᘁ : C) ◁ d A) ⊗≫
          ε_ A (Aᘁ : C) ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ d A ⊗≫
          ((fᘁ : (Bᘁ : C) ⟶ (Aᘁ : C)) ▷ A ≫ ε_ A (Aᘁ : C)) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ (d A ≫ f ▷ T) ⊗≫ ε_ B (Bᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [rightAdjointMate_comp_evaluation]; monoidal
    _ = _ := by
      rw [← hd]; monoidal

/-- Conversely centralizers of the identity at all objects, in the sense of the source, are the
coends of a centralizer with the transformations `∂`. -/
theorem exists_centralizer {T : C → C} {d : ∀ V Y : C, V ⊗ Y ⟶ Y ⊗ T V}
    (h : ∀ V : C, IsCentralizerAt V (T V) (d V)) :
    ∃ (Z : Centralizer C) (e : ∀ V : C, (Z.cowedge V).pt = T V),
      ∀ V Y : C, transpose Z V Y ≫ Y ◁ eqToHom (e V) = d V Y := by
  have hb (V Y : C) :
      bend (fun Y : C => (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) (T V)).symm (d V Y)) Y = d V Y :=
    Equiv.apply_symm_apply _ _
  let K (V : C) : ConjCoend V := conjCoendOfUniversal _ (isDinatural_symm (h V).natural)
    fun {W} g hg => (existsUnique_congr fun r => forall_congr' fun Y =>
      (comp_eq_iff_bend _ g r Y).trans (by rw [hb])).2
        ((h V).existsUnique W (bend g) fun f => bend_natural hg f)
  refine ⟨centralizerOfConjCoend K, fun V => rfl, fun V Y => ?_⟩
  have hl : (centralizerOfConjCoend K).leg V Y = unbend (K V) Y :=
    Iso.inv_hom_id_assoc (α_ (Yᘁ : C) V Y) (unbend (K V) Y)
  exact ((whisker_eq (transpose (centralizerOfConjCoend K) V Y)
    (MonoidalCategory.whiskerLeft_id Y _)).trans (Category.comp_id _)).trans <|
      (transpose_eq _ V Y).trans <|
        ((congrArg (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) (K V).T) hl).trans
          (bend_unbend (K V) Y)).trans (hb V Y)

variable (Z : Centralizer C)

/-- The functor of a centralizer is the source's: on a morphism `f` it is the only morphism that
makes `∂` natural in `V`. -/
theorem existsUnique_map {V W : C} (f : V ⟶ W) :
    ∃! g : Z.functor.obj V ⟶ Z.functor.obj W,
      ∀ Y : C, transpose Z V Y ≫ Y ◁ g = f ▷ Y ≫ transpose Z W Y := by
  simp only [transpose_eq]
  refine ⟨Z.map f, fun Y => Z.u_map_leg f Y, fun g hg => ?_⟩
  exact (Z.conjCoend V).hom_ext₀ _ _ fun Y => (hg Y).trans (Z.u_map_leg f Y).symm

/-- The source's equations for the product `m`, the unit `e` and the comonoidal structure
`(d, c)` of the centralizer of the identity:
`(X ⊗ Y ⊗ m_V) ∂²_{V,X,Y} = ∂_{V,X⊗Y}` with `∂²_{V,X,Y} = (X ⊗ ∂_{ZV,Y})(∂_{V,X} ⊗ Y)`,
`e_V = ∂_{V,𝟙}`, `(Y ⊗ d_{V,W}) ∂_{V⊗W,Y} = (∂_{V,Y} ⊗ ZW)(V ⊗ ∂_{W,Y})` and
`(Y ⊗ c) ∂_{𝟙,Y} = Y`. -/
structure IsSourceStructure (m : ∀ V : C, Z.functor.obj (Z.functor.obj V) ⟶ Z.functor.obj V)
    (e : ∀ V : C, V ⟶ Z.functor.obj V)
    (d : ∀ V W : C, Z.functor.obj (V ⊗ W) ⟶ Z.functor.obj V ⊗ Z.functor.obj W)
    (c : Z.functor.obj (𝟙_ C) ⟶ 𝟙_ C) : Prop where
  /-- The product. -/
  mul : ∀ V X Y : C, transpose Z V X ▷ Y ≫ (α_ X (Z.functor.obj V) Y).hom ≫
    X ◁ (transpose Z (Z.functor.obj V) Y ≫ Y ◁ m V) =
      (α_ V X Y).hom ≫ transpose Z V (X ⊗ Y) ≫ (α_ X Y (Z.functor.obj V)).hom
  /-- The unit. -/
  unit : ∀ V : C, e V = (ρ_ V).inv ≫ transpose Z V (𝟙_ C) ≫ (λ_ (Z.functor.obj V)).hom
  /-- The comonoidal structure at a pair of objects. -/
  comul : ∀ V W Y : C, transpose Z (V ⊗ W) Y ≫ Y ◁ d V W =
    (α_ V W Y).hom ≫ V ◁ transpose Z W Y ≫ (α_ V Y (Z.functor.obj W)).inv ≫
      transpose Z V Y ▷ Z.functor.obj W ≫ (α_ Y (Z.functor.obj V) (Z.functor.obj W)).hom
  /-- The comonoidal structure at the unit object. -/
  counit : ∀ Y : C, transpose Z (𝟙_ C) Y ≫ Y ◁ c = (λ_ Y).hom ≫ (ρ_ Y).inv

/-- The structure maps of the library satisfy the equations of the source. -/
theorem isSourceStructure (s : Z.Structure) :
    IsSourceStructure Z s.μ.app s.η.app s.δ s.ε where
  mul V X Y := by
    rw [s.μ_app]
    simp only [transpose_eq]
    exact u_u_mu Z.conjCoend V X Y
  unit V := by
    rw [s.η_app, transpose_eq]
    rfl
  comul V W Y := by
    simp only [transpose_eq]
    exact s.u_δ V W Y
  counit Y := by
    rw [transpose_eq]
    exact s.u_ε Y

/-- Maps satisfy the equations of the source exactly when they are the structure maps of the
library. -/
theorem exists_structure_iff {m : ∀ V : C, Z.functor.obj (Z.functor.obj V) ⟶ Z.functor.obj V}
    {e : ∀ V : C, V ⟶ Z.functor.obj V}
    {d : ∀ V W : C, Z.functor.obj (V ⊗ W) ⟶ Z.functor.obj V ⊗ Z.functor.obj W}
    {c : Z.functor.obj (𝟙_ C) ⟶ 𝟙_ C} :
    IsSourceStructure Z m e d c ↔ ∃ s : Z.Structure,
      s.μ.app = m ∧ s.η.app = e ∧ s.δ = d ∧ s.ε = c := by
  refine ⟨fun h => ⟨Z.centralStructure, ?_, ?_, ?_, ?_⟩, ?_⟩
  · funext V
    refine u_u_hom_ext Z.conjCoend _ _ fun X Y => ?_
    have h₁ := (isSourceStructure Z Z.centralStructure).mul V X Y
    have h₂ := h.mul V X Y
    simp only [transpose_eq] at h₁ h₂
    exact h₁.trans h₂.symm
  · funext V
    exact ((isSourceStructure Z Z.centralStructure).unit V).trans (h.unit V).symm
  · funext V W
    refine (Z.conjCoend (V ⊗ W)).hom_ext₀ _ _ fun Y => ?_
    have h₁ := (isSourceStructure Z Z.centralStructure).comul V W Y
    have h₂ := h.comul V W Y
    simp only [transpose_eq] at h₁ h₂
    exact h₁.trans h₂.symm
  · refine (Z.conjCoend (𝟙_ C)).hom_ext₀ _ _ fun Y => ?_
    have h₁ := (isSourceStructure Z Z.centralStructure).counit Y
    have h₂ := h.counit Y
    simp only [transpose_eq] at h₁ h₂
    exact h₁.trans h₂.symm
  · rintro ⟨s, rfl, rfl, rfl, rfl⟩
    exact isSourceStructure Z s

/-- The monad and the comonoidal functor of the library are those of the source. -/
theorem isSourceStructure_toMonad (s : Z.Structure) :
    IsSourceStructure Z s.toMonad.μ.app s.toMonad.η.app
      (Functor.OplaxMonoidal.δ s.toMonad.toFunctor) (Functor.OplaxMonoidal.η s.toMonad.toFunctor) :=
  isSourceStructure Z s

/-- The R-matrix is the source's `R = (u ⊗ id) ∂` for the unit `u` of the monad. -/
theorem rMatrix_eq (s : Z.Structure) (X Y : C) :
    s.rMatrix X Y = transpose Z X Y ≫ s.η.app Y ▷ Z.functor.obj X :=
  (Z.rMatrix_aux X Y (s.η.app Y)).trans (by rw [transpose_eq])

/-- The action of a half-braiding `σ` on `M` is the only morphism `r` with
`(Y ⊗ r) ∂_{M,Y} = σ_Y`: the source's assignment `r ↦ (Y ⊗ r) ∂_{M,Y}` inverts it. -/
theorem eq_centerAction_iff (M : Center C) (r : Z.functor.obj M.1 ⟶ M.1) :
    r = Z.centerAction M ↔ ∀ Y : C, transpose Z M.1 Y ≫ Y ◁ r = (M.2.β Y).hom := by
  have h (Y : C) : transpose Z M.1 Y ≫ Y ◁ Z.centerAction M = (M.2.β Y).hom := by
    rw [transpose_eq]
    exact ((comp_eq_iff_bend (Z.leg M.1) (fun Y => Z.leg M.1 Y ≫ Z.centerAction M)
      (Z.centerAction M) Y).1 rfl).trans (Z.bend_centerAction M Y)
  refine ⟨fun hr => hr ▸ h, fun hr => ?_⟩
  exact ((isCentralizerAt_transpose Z M.1).existsUnique M.1 (fun Y => (M.2.β Y).hom)
    fun f => M.2.naturality f).unique hr h

end Checks.HopfMonad

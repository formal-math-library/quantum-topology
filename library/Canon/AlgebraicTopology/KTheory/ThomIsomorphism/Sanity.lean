import Canon.AlgebraicTopology.KTheory.ThomIsomorphism

universe u

open CategoryTheory Opposite Bundle TopPair

namespace KTheoryThomIsomorphismSanity

/-- `f* ∘ g* = (f ≫ g)*` for a contravariant functor to abelian groups. -/
theorem map_hom_map_hom {C : Type*} [Category C] (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (c : G.obj (op Z)) :
    (G.map f.op).hom ((G.map g.op).hom c) = (G.map (f ≫ g).op).hom c := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- `f ≫ g = 𝟙` gives `f* ∘ g* = id`. -/
theorem map_hom_map_hom_of_comp_eq_id {C : Type*} [Category C] (G : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X) (c : G.obj (op X)) :
    (G.map f.op).hom ((G.map g.op).hom c) = c := by
  rw [map_hom_map_hom, hfg, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The projection `X × Y → X` of `X × (Y, A)`. -/
abbrev prFst (X : TopCat.{u}) (P : TopPair.{u}) : (prodLeft X P).fst ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The projection `X × Y → Y` of `X × (Y, A)`. -/
abbrev prSnd (X : TopCat.{u}) (P : TopPair.{u}) : (prodLeft X P).fst ⟶ P.fst :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The zero multiplicative theory, `Aⁿ(X, A) = 0`. -/
def zeroTheory : MultiplicativeCohomologyTheory.{u} where
  A _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  δ _ := { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  excision _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  additive _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul _ _ _ _ _ := 0
  one _ := 0
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl

/-- The laws of a relative external product are satisfiable (by the zero theory).
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
theorem relCross_nonempty : Nonempty (MultiplicativeCohomologyTheory.RelCross zeroTheory.{u}) :=
  ⟨{ cross := fun _ _ _ _ _ _ => 0
     map_cross := by intros; rfl
     one_cross := by intros; rfl
     mul_cross := by intros; rfl
     cross_restrict := by intros; rfl }⟩

section Bundle

variable {B : Type u} [TopologicalSpace B] (F : Type u) [NormedAddCommGroup F] (E : B → Type u)
  [∀ b, AddCommMonoid (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] {T : MultiplicativeCohomologyTheory.{u}}

/-- The projection `π : E → X` in `TopCat`. -/
abbrev projHom : TopCat.of (TotalSpace F E) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩

/-- `1 · y = y`: the unit of `K(X)` acts as the identity on `K̃(Tξ)`.
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
theorem thomSMul_one (R : T.RelCross) {n : ℤ} (y : (T.A n).obj (op (thomPair F E))) :
    thomSMul F E R (zero_add n) (T.one (TopCat.of B)) y = y := by
  have hc : thomDiagonalPair F E ≫ prodLeftSnd (TopCat.of B) (thomPair F E) = 𝟙 _ :=
    MorphismProperty.Arrow.Hom.ext (by ext; rfl) (by ext; rfl)
  rw [thomSMul, AddMonoidHom.compr₂_apply, R.one_cross, map_hom_map_hom, hc, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- `(x · y)|E = π*x · (y|E)`: restricted along `(E, ∅) → (E, E₀)`, the module product is the
product of `K(E)` with `x` pulled back along `π`.
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
theorem restrict_thomSMul (R : T.RelCross) {k n m : ℤ} (h : k + n = m)
    (x : (incl.op ⋙ T.A k).obj (op (TopCat.of B))) (y : (T.A n).obj (op (thomPair F E))) :
    ((T.A m).map (TopPair.j (thomPair F E)).op).hom (thomSMul F E R h x y) =
      T.mul (thomPair F E).fst h (((incl.op ⋙ T.A k).map (projHom F E).op).hom x)
        (((T.A n).map (TopPair.j (thomPair F E)).op).hom y) := by
  let Δ₁ := TopPair.Hom.fst (thomDiagonalPair F E)
  have hj : TopPair.j (thomPair F E) ≫ thomDiagonalPair F E =
      incl.map Δ₁ ≫ TopPair.j (prodLeft (TopCat.of B) (thomPair F E)) :=
    MorphismProperty.Arrow.Hom.ext (by ext x; exact PEmpty.elim x) (by ext; rfl)
  have h1 : Δ₁ ≫ prFst (TopCat.of B) (thomPair F E) = projHom F E :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  have h2 : Δ₁ ≫ prSnd (TopCat.of B) (thomPair F E) = 𝟙 _ :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  have e1 : ((incl.op ⋙ T.A k).map Δ₁.op).hom
      (((incl.op ⋙ T.A k).map (prFst (TopCat.of B) (thomPair F E)).op).hom x) =
        ((incl.op ⋙ T.A k).map (projHom F E).op).hom x :=
    (map_hom_map_hom (incl.op ⋙ T.A k) Δ₁ (prFst (TopCat.of B) (thomPair F E)) x).trans
      (by rw [h1]; rfl)
  have e2 := map_hom_map_hom_of_comp_eq_id (incl.op ⋙ T.A n) Δ₁
    (prSnd (TopCat.of B) (thomPair F E)) h2 (((T.A n).map (TopPair.j (thomPair F E)).op).hom y)
  rw [thomSMul, AddMonoidHom.compr₂_apply, map_hom_map_hom, hj, ← map_hom_map_hom,
    R.cross_restrict]
  exact (T.map_mul Δ₁ h _ _).trans (congrArg₂ (fun a b => T.mul (thomPair F E).fst h a b) e1 e2)

/-- `(x · x') · y = x · (x' · y)`: the product makes `K̃(Tξ)` a `K(X)`-module.
Catalogue: ht-con-k-x-module-product-on-k-t-via-the-thom-diagonal. -/
theorem thomSMul_mul (R : T.RelCross) {k k' n kk' k'n m : ℤ} (h₁ : k + k' = kk')
    (h₂ : kk' + n = m) (h₃ : k' + n = k'n) (h₄ : k + k'n = m)
    (x : (incl.op ⋙ T.A k).obj (op (TopCat.of B))) (x' : (incl.op ⋙ T.A k').obj (op (TopCat.of B)))
    (y : (T.A n).obj (op (thomPair F E))) :
    thomSMul F E R h₂ (T.mul (TopCat.of B) h₁ x x') y =
      thomSMul F E R h₄ x (thomSMul F E R h₃ x' y) := by
  simp only [thomSMul, AddMonoidHom.compr₂_apply]
  rw [← R.mul_cross _ _ h₁ h₂ h₃ h₄, ← R.map_cross _ (thomDiagonalPair F E) h₄, map_hom_map_hom,
    map_hom_map_hom]
  rfl

end Bundle

end KTheoryThomIsomorphismSanity

import Canon.CategoryTheory.Presentable.DGCategory.Coalgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Defs

universe v u

open CategoryTheory MonoidalCategory ComonObj MonObj Simplicial MonoidalLeftAction
  MonoidalRightAction ModObj

namespace CategoryTheory.CoalgebraSanity

variable {O : Type u} [Category.{v} O] [MonoidalCategory O]

/-- Every coalgebra `A` is a left comodule over itself, with coaction `Δ`.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem nonempty_comod_regular (A : Comon O) : Nonempty A.Comod :=
  ⟨⟨A.X, Δ[A.X], ComonObj.counit_comul A.X, ComonObj.comul_assoc A.X⟩⟩

/-- The coaction of a comodule is a split monomorphism, split by the counit.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem comod_coact_split {A : Comon O} (M : A.Comod) :
    M.coact ≫ ε[A.X] ▷ M.X ≫ (λ_ M.X).hom = 𝟙 _ := by
  rw [reassoc_of% M.coact_counit, Iso.inv_hom_id]

/-- Concrete evaluation in the non-cartesian symmetric category `ModuleCat R`: the braiding of
two coalgebras is `x ⊗ y ↦ y ⊗ x`.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem comon_braiding_moduleCat {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R} [ComonObj X]
    [ComonObj Y] (x : X) (y : Y) :
    (β_ (Comon.mk X) (Comon.mk Y)).hom.hom.hom (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := rfl

variable [SymmetricCategory O]

/-- Concrete evaluation in `(Type, ×)`: the braiding of two coalgebras is `(a, b) ↦ (b, a)`.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem comon_braiding_types {X Y : Type u} [ComonObj X] [ComonObj Y] (a : X) (b : Y) :
    (β_ (Comon.mk X) (Comon.mk Y)).hom.hom (a, b) = (b, a) := rfl

/-- The forgetful functor `co-Alg(O) → O` sends the braiding of coalgebras to that of `O`.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem comon_braiding_hom (A B : Comon O) : (β_ A B).hom.hom = (β_ A.X B.X).hom := rfl

/-- The braiding of coalgebras against the unitors: `β_{A,𝟙} ≫ λ_A = ρ_A` in `co-Alg(O)`.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem comon_braiding_leftUnitor (A : Comon O) :
    (β_ A (𝟙_ (Comon O))).hom ≫ (λ_ A).hom = (ρ_ A).hom :=
  braiding_leftUnitor A

/-- Uniqueness: a coalgebra map `A ⊗ B → B ⊗ A` lying over `β_{A.X,B.X}` is the braiding of
`co-Alg(O)`.
Catalogue: rt-con-category-coalgebras-symmetric-monoidal-category. -/
theorem comon_braiding_unique (A B : Comon O) (f : A ⊗ B ⟶ B ⊗ A)
    (hf : f.hom = (β_ A.X B.X).hom) : f = (β_ A B).hom :=
  Comon.Hom.ext hf

/-- The tensor of the regular comodules of `A` and `B` is the regular comodule of `A ⊗ B`: its
coaction is the comultiplication `Δ` of the coalgebra `A ⊗ B`.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem comod_tensor_regular (A B : Comon O) :
    (Comon.Comod.tensor (⟨A.X, Δ[A.X], ComonObj.counit_comul A.X, ComonObj.comul_assoc A.X⟩ :
      A.Comod) (⟨B.X, Δ[B.X], ComonObj.counit_comul B.X, ComonObj.comul_assoc B.X⟩ :
      B.Comod)).coact = Δ[(A ⊗ B).X] :=
  (Comon.tensorObj_comul A.X B.X).symm

/-- The braiding of pairs is `β` on the comodules and the braiding of `co-Alg(O)` on the
coalgebras; it is an involution.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem pair_braiding (P Q : CoalgComodPair O) :
    (CoalgComodPair.braiding P Q).hom.g = (β_ P.M.X Q.M.X).hom ∧
      (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 _ :=
  ⟨rfl, SymmetricCategory.symmetry P Q⟩

/-- Degenerate case: a comodule over the unit coalgebra `𝟙_ (Comon O)` has coaction `λ⁻¹`.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem comod_unit_coact (M : (𝟙_ (Comon O)).Comod) : M.coact = (λ_ M.X).inv := by
  have h := M.coact_counit
  change M.coact ≫ 𝟙 (𝟙_ O) ▷ M.X = _ at h
  rw [id_whiskerRight] at h
  exact (Category.comp_id M.coact).symm.trans h

/-- The coaugmentation `e : 𝟙 → A` of a pair is split by the counit: `ε ∘ e = 1`.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem coaug_counit (P : CoalgComodPair O) : P.coaug ≫ ε[P.A.right.X] = 𝟙 (𝟙_ O) :=
  IsComonHom.hom_counit P.A.hom.hom

/-- A map of pairs `(f, g)` is compatible with the counits: `(ε ⊗ 1)(f ⊗ g) coact = λ⁻¹ g`.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem pairHom_counit {P Q : CoalgComodPair O} (h : P ⟶ Q) :
    P.M.coact ≫ (h.f.right.hom ⊗ₘ h.g) ≫ ε[Q.A.right.X] ▷ Q.M.X = h.g ≫ (λ_ Q.M.X).inv := by
  rw [reassoc_of% h.comm, Q.M.coact_counit]

/-- Degenerate case of co-Bar at the unit pair `(𝟙, 𝟙)`: the cofaces `d⁰, d¹ : [0] → [1]` agree.
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBar_unit_face : (𝟙_ (CoalgComodPair O)).coBarFace 0 0 =
    (𝟙_ (CoalgComodPair O)).coBarFace 0 1 := by
  change (λ_ (𝟙_ O)).inv ≫ 𝟙 (𝟙_ O) ▷ 𝟙_ O = (λ_ (𝟙_ O)).inv
  rw [id_whiskerRight, Category.comp_id]

/-- `co-Bar` on maps: the level maps of the identity are identities, and the level maps commute
with the first coface.
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBarLevelMap_id (P : CoalgComodPair O) (n : ℕ) :
    CoalgComodPair.coBarLevelMap (𝟙 P) n = 𝟙 _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Comon.Hom.hom (𝟙 P.A.right) ⊗ₘ CoalgComodPair.coBarLevelMap (𝟙 P) n = 𝟙 _
    rw [ih]
    exact id_tensorHom_id _ _

open CoalgComodPair in
/-- The levelwise maps `f^{⊗n} ⊗ g` of `(E.1)` commute with the cofaces.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBarLevelMap_face {P Q : CoalgComodPair O} (h : P ⟶ Q) (n : ℕ) (i : Fin (n + 2)) :
    P.coBarFace n i ≫ coBarLevelMap h (n + 1) = coBarLevelMap h n ≫ Q.coBarFace n i := by
  have he : P.coaug ≫ h.f.right.hom = Q.coaug := by
    change (P.A.hom ≫ h.f.right).hom = Q.A.hom.hom
    rw [Under.w h.f]
  induction n with
  | zero =>
    match i with
    | ⟨0, _⟩ =>
      change ((λ_ _).inv ≫ P.coaug ▷ _) ≫ (h.f.right.hom ⊗ₘ h.g) =
        h.g ≫ (λ_ _).inv ≫ Q.coaug ▷ _
      rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, he, Category.id_comp,
        tensorHom_def', leftUnitor_inv_naturality_assoc]
    | ⟨1, _⟩ => exact h.comm
  | succ n ih =>
    match i with
    | ⟨0, _⟩ =>
      change ((λ_ _).inv ≫ P.coaug ▷ _) ≫ (h.f.right.hom ⊗ₘ coBarLevelMap h (n + 1)) =
        coBarLevelMap h (n + 1) ≫ (λ_ _).inv ≫ Q.coaug ▷ _
      rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, he, Category.id_comp,
        tensorHom_def', leftUnitor_inv_naturality_assoc]
    | ⟨1, _⟩ =>
      change (Δ[P.A.right.X] ▷ _ ≫ (α_ _ _ _).hom) ≫
          (h.f.right.hom ⊗ₘ (h.f.right.hom ⊗ₘ coBarLevelMap h n)) =
        (h.f.right.hom ⊗ₘ coBarLevelMap h n) ≫ Δ[Q.A.right.X] ▷ _ ≫ (α_ _ _ _).hom
      rw [Category.assoc, ← associator_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        ← IsComonHom.hom_comul, Category.id_comp, MonoidalCategory.tensorHom_def,
        MonoidalCategory.tensorHom_def, comp_whiskerRight]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc]
    | ⟨k + 2, hk⟩ =>
      change P.A.right.X ◁ P.coBarFace n ⟨k + 1, by omega⟩ ≫
          (h.f.right.hom ⊗ₘ coBarLevelMap h (n + 1)) =
        (h.f.right.hom ⊗ₘ coBarLevelMap h n) ≫ Q.A.right.X ◁ Q.coBarFace n ⟨k + 1, by omega⟩
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        ih, Category.id_comp, Category.comp_id]

open CoalgComodPair in
/-- The levelwise maps `f^{⊗n} ⊗ g` of `(E.1)` commute with the codegeneracies.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.1, equation (E.1).
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBarLevelMap_degen {P Q : CoalgComodPair O} (h : P ⟶ Q) (n : ℕ) (i : Fin (n + 1)) :
    P.coBarDegen n i ≫ coBarLevelMap h n = coBarLevelMap h (n + 1) ≫ Q.coBarDegen n i := by
  induction n with
  | zero =>
    match i with
    | ⟨0, _⟩ =>
      change (ε[P.A.right.X] ▷ _ ≫ (λ_ _).hom) ≫ h.g =
        (h.f.right.hom ⊗ₘ h.g) ≫ ε[Q.A.right.X] ▷ _ ≫ (λ_ _).hom
      rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
        MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
        IsComonHom.hom_counit]
  | succ n ih =>
    match i with
    | ⟨0, _⟩ =>
      change (ε[P.A.right.X] ▷ _ ≫ (λ_ _).hom) ≫ coBarLevelMap h (n + 1) =
        (h.f.right.hom ⊗ₘ coBarLevelMap h (n + 1)) ≫ ε[Q.A.right.X] ▷ _ ≫ (λ_ _).hom
      rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
        MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
        IsComonHom.hom_counit]
    | ⟨k + 1, hk⟩ =>
      change P.A.right.X ◁ P.coBarDegen n ⟨k, by omega⟩ ≫
          (h.f.right.hom ⊗ₘ coBarLevelMap h n) =
        (h.f.right.hom ⊗ₘ coBarLevelMap h (n + 1)) ≫ Q.A.right.X ◁ Q.coBarDegen n ⟨k, by omega⟩
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        ih, Category.id_comp, Category.comp_id]

/-- Cosimplicial identity `d²d¹ = d¹d¹` on `co-Bar₀(A, M) = M`: coassociativity of the coaction.
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBar_face_face (P : CoalgComodPair O) :
    P.coBarFace 0 1 ≫ P.coBarFace 1 2 = P.coBarFace 0 1 ≫ P.coBarFace 1 1 := by
  show P.M.coact ≫ P.A.right.X ◁ P.M.coact =
    P.M.coact ≫ Δ[P.A.right.X] ▷ P.M.X ≫ (α_ _ _ _).hom
  exact P.M.coact_assoc

/-- Cosimplicial identity `s⁰d⁰ = 1` on `co-Bar₀(A, M)`: the coaugmentation is split by `ε`.
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBar_degen_face_zero (P : CoalgComodPair O) :
    P.coBarFace 0 0 ≫ P.coBarDegen 0 0 = 𝟙 _ := by
  show ((λ_ P.M.X).inv ≫ P.coaug ▷ P.M.X) ≫ ε[P.A.right.X] ▷ P.M.X ≫ (λ_ P.M.X).hom = 𝟙 _
  rw [Category.assoc, ← comp_whiskerRight_assoc, coaug_counit, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

/-- Cosimplicial identity `s¹d² = 1` on `co-Bar₁(A, M) = A ⊗ M`: the counit on the second factor
undoes the coaction on `M`.
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBar_degen_face_one (P : CoalgComodPair O) : P.coBarFace 1 2 ≫ P.coBarDegen 1 1 = 𝟙 _ := by
  show P.A.right.X ◁ P.M.coact ≫ P.A.right.X ◁ (ε[P.A.right.X] ▷ P.M.X ≫ (λ_ P.M.X).hom) = 𝟙 _
  rw [← MonoidalCategory.whiskerLeft_comp, comod_coact_split, MonoidalCategory.whiskerLeft_id]

/-- A `co-Bar(A, M)` datum pins its codegeneracy `s⁰ : [1] → [0]` to the counit.
Catalogue: rt-con-monoidal-functor-co-bar. -/
theorem coBar_σ_zero {P : CoalgComodPair O} (B : P.CoBar) :
    (B.iso 1).inv ≫ B.obj.σ 0 ≫ (B.iso 0).hom = P.coBarDegen 0 0 := by
  rw [B.σ_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable (A : O) [BimonObj A]

/-- Degenerate case of `(E.2)`: the trivial comodule `𝟙` goes to the algebra `(A, 𝟙)` itself, acting
on itself by its multiplication `(μ, λ)`.
Catalogue: rt-con-functor-comod-mod. -/
theorem toMod_trivial :
    ((Comon.Comod.toMod A).obj (Comon.Comod.trivial A (𝟙_ O))).X = CoalgComodPair.unitPair A ∧
      (γ[CoalgComodPair.unitPair A, ((Comon.Comod.toMod A).obj
        (Comon.Comod.trivial A (𝟙_ O))).X] : CoalgComodPair.unitPair A ⊗ CoalgComodPair.unitPair A ⟶
        CoalgComodPair.unitPair A) = μ[CoalgComodPair.unitPair A] ∧
      ((μ[CoalgComodPair.unitPair A]).g = (λ_ (𝟙_ O)).hom) :=
  ⟨rfl, rfl, rfl⟩

/-- The lift `(E.2)` `A-comod → (A, 𝟙)-mod(coAlg+comod(O))` lies over `toPair` (forgetting the
action gives back `M ↦ (A, M)`), and it is faithful.
Catalogue: rt-con-functor-comod-mod. -/
theorem toMod_forget :
    Comon.Comod.toMod A ⋙ Mod.forget (CoalgComodPair.unitPair A) = Comon.Comod.toPair A ∧
      (Comon.Comod.toMod A).Faithful :=
  ⟨rfl, ⟨fun {_ _} f g h => Comon.Comod.Hom.ext
    (congrArg (fun k => k.hom.g) h : f.hom = g.hom)⟩⟩

/-- `(E.2)` is faithful: it is the identity on comodule maps.
Catalogue: rt-con-functor-comod-mod. -/
theorem toPair_faithful {M N : (Comon.mk A).Comod} :
    Function.Injective ((Comon.Comod.toPair A).map (X := M) (Y := N)) := fun _ _ h =>
  Comon.Comod.Hom.ext (congrArg CoalgComodPair.Hom.g h)

/-- `(E.2)` is full onto maps of pairs whose coalgebra component is the identity.
Catalogue: rt-con-functor-comod-mod. -/
theorem toPair_full {M N : (Comon.mk A).Comod}
    (h : (Comon.Comod.toPair A).obj M ⟶ (Comon.Comod.toPair A).obj N) (hf : h.f = 𝟙 _) :
    ∃ f : M ⟶ N, (Comon.Comod.toPair A).map f = h := by
  have hc := h.comm
  rw [hf] at hc
  exact ⟨⟨h.g, (congrArg (M.coact ≫ ·) (id_tensorHom A h.g)).symm.trans hc⟩,
    CoalgComodPair.Hom.ext hf.symm rfl⟩

/-- Unit law of the `co-Bar₁(A)`-action on `co-Bar₁(A, M)`: the unit `η ⊗ 1 : 𝟙 → A ⊗ 𝟙` acts
trivially.
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
theorem coBarAct_one_unit (M : O) :
    (λ_ (A ⊗ M)).inv ≫ ((λ_ (𝟙_ O)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ O))) ▷ (A ⊗ M) ≫
      (coBarAct A M 1 : (A ⊗ 𝟙_ O) ⊗ (A ⊗ M) ⟶ A ⊗ M) = 𝟙 _ := by
  have h1 := tensorμ_natural_left η[A] (𝟙 (𝟙_ O)) A M
  have h2 := tensor_left_unitality A M
  change (λ_ (A ⊗ M)).inv ≫ ((λ_ (𝟙_ O)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ O))) ▷ (A ⊗ M) ≫
      tensorμ A (𝟙_ O) A M ≫ (μ[A] ⊗ₘ (λ_ M).hom) = 𝟙 _
  rw [comp_whiskerRight, Category.assoc, reassoc_of% h1, tensorHom_comp_tensorHom,
    MonObj.one_mul, id_whiskerRight, Category.id_comp, ← h2, Iso.inv_hom_id]

/-- Module associativity at level 1: `(a b) m = a (b m)` for `co-Bar_1(A) = A ⊗ 𝟙`.
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
theorem coBarAct_one_assoc (M : O) :
    coBarAct A (𝟙_ O) 1 ▷ coBarLevel A M 1 ≫ coBarAct A M 1 =
      (α_ _ _ _).hom ≫ coBarLevel A (𝟙_ O) 1 ◁ coBarAct A M 1 ≫ coBarAct A M 1 := by
  have hl : (tensorμ A (𝟙_ O) A (𝟙_ O) ≫ (μ[A] ⊗ₘ (λ_ (𝟙_ O)).hom)) ▷ (A ⊗ M) ≫
      tensorμ A (𝟙_ O) A M ≫ (μ[A] ⊗ₘ (λ_ M).hom) =
      𝟙 (((A ⊗ 𝟙_ O) ⊗ (A ⊗ 𝟙_ O)) ⊗ (A ⊗ M)) ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ M := by
    simp only [tensorμ, braiding_tensorUnit_left, comp_whiskerRight, MonoidalCategory.tensorHom_def]
    monoidal
  have hr : (α_ (A ⊗ 𝟙_ O) (A ⊗ 𝟙_ O) (A ⊗ M)).hom ≫
      (A ⊗ 𝟙_ O) ◁ (tensorμ A (𝟙_ O) A M ≫ (μ[A] ⊗ₘ (λ_ M).hom)) ≫
      tensorμ A (𝟙_ O) A M ≫ (μ[A] ⊗ₘ (λ_ M).hom) =
      𝟙 (((A ⊗ 𝟙_ O) ⊗ (A ⊗ 𝟙_ O)) ⊗ (A ⊗ M)) ⊗≫ (A ◁ μ[A] ≫ μ[A]) ▷ M := by
    simp only [tensorμ, braiding_tensorUnit_left, comp_whiskerRight, MonoidalCategory.tensorHom_def]
    monoidal
  have hm : 𝟙 (((A ⊗ 𝟙_ O) ⊗ (A ⊗ 𝟙_ O)) ⊗ (A ⊗ M)) ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ M =
      𝟙 (((A ⊗ 𝟙_ O) ⊗ (A ⊗ 𝟙_ O)) ⊗ (A ⊗ M)) ⊗≫ (A ◁ μ[A] ≫ μ[A]) ▷ M := by
    rw [MonObj.mul_assoc]
    simp only [comp_whiskerRight]
    monoidal
  exact hl.trans (hm.trans hr.symm)

/-- `coBarAct A 𝟙 n` is the multiplication of the algebra `co-Bar_n(A)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §E.2.2, equation (E.3).
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
theorem coBarAct_eq_mul (n : ℕ) : coBarAct A (𝟙_ O) n = μ[coBarLevel A (𝟙_ O) n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorμ A _ A _ ≫ (μ[A] ⊗ₘ coBarAct A (𝟙_ O) n) = tensorμ A _ A _ ≫ (μ[A] ⊗ₘ μ)
    rw [ih]

/-- Degenerate case of `(E.3)` at `A = 𝟙`-like level 0: the action of `co-Bar₀(A) = 𝟙` on
`co-Bar₀(A, M) = M` is the left unitor, and the algebra `co-Bar₁(A)` has multiplication
`coBarAct A 𝟙 1`.
Catalogue: rt-con-composite-functor-comod-co-bar-mod. -/
theorem coBarAct_zero (M : O) :
    coBarAct A M 0 = (λ_ M).hom ∧ μ[coBarLevel A (𝟙_ O) 1] = coBarAct A (𝟙_ O) 1 :=
  ⟨rfl, (coBarAct_eq_mul A 1).symm⟩

/-- Degenerate case of `(E.4)`: for the trivial comodule (coaction `λ⁻¹ ≫ η ▷ X`) the gluing
automorphism of any realisation is the identity; and a Hopf monoid has a realisation.
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem comodToTot_trivial (T : ComodToTot A) (X : O) :
    T.φ (Comon.Comod.trivial A X) = Iso.refl _ := by
  apply Iso.ext
  apply Mod.restrictUnit_injective A
  rw [T.restrict]
  exact (Mod.restrictUnit_id A X).symm

/-- A Hopf monoid realises `(E.4)` (`ComodToTot.ofHopf`).
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem nonempty_comodToTot_hopf (H : O) [HopfObj H] : Nonempty (ComodToTot H) :=
  ⟨ComodToTot.ofHopf H⟩

/-- The trivial descent datum: every `x ∈ O` with `φ = 1` (the image of the trivial comodule).
Catalogue: rt-con-co-simplicial-category-co-bar-mod-totalization. -/
theorem exists_trivial_descent (X : O) : ∃ D : CoBarDescent A, D.X = X := by
  refine ⟨⟨X, Iso.refl _, ?_, ?_⟩, rfl⟩
  · rw [Iso.refl_hom, Mod.restrictUnit_id]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, Bimon.one_comul, MonoidalCategory.tensorHom_def]
    monoidal
  · rw [Iso.refl_hom, Mod.restrictUnit_id, Category.assoc, ← comp_whiskerRight,
      BimonObj.one_counit, id_whiskerRight, Category.comp_id]

/-- `Tot → A-comod`: the restriction of a descent datum's `φ` is a comodule coaction.
Catalogue: rt-con-co-simplicial-category-co-bar-mod-totalization. -/
theorem descent_comod (D : CoBarDescent A) :
    ∃ M : (Comon.mk A).Comod, ∃ h : M.X = D.X,
      M.coact = eqToHom h ≫ Mod.restrictUnit A D.φ.hom ≫ A ◁ eqToHom h.symm :=
  ⟨⟨D.X, _, D.normal, D.cocycle⟩, rfl, by
    simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]⟩

/-- `(E.4)` lands in `Tot`: `(M, φ_M)` is a descent datum.
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem comodToTot_descent (T : ComodToTot A) (M : (Comon.mk A).Comod) :
    ∃ D : CoBarDescent A, ∃ h : D.X = M.X,
      Mod.restrictUnit A D.φ.hom = eqToHom h ≫ M.coact ≫ A ◁ eqToHom h.symm :=
  ⟨⟨M.X, T.φ M, by rw [T.restrict]; exact M.coact_assoc,
    by rw [T.restrict]; exact M.coact_counit⟩, rfl, by
      simp only [T.restrict, eqToHom_refl, Category.id_comp, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]⟩

/-- `(E.4)` is determined by the coactions: any two realisations have the same `φ_M`.
Catalogue: rt-con-functor-comod-tot-mod. -/
theorem comodToTot_unique (T T' : ComodToTot A) (M : (Comon.mk A).Comod) : T.φ M = T'.φ M := by
  apply Iso.ext
  apply ((Mod.freeForgetAdj A).homEquiv _ _).injective
  exact (T.restrict M).trans (T'.restrict M).symm

end CategoryTheory.CoalgebraSanity

namespace CategoryTheory.CoalgebraSanity

variable {O : Type u} [Category.{v} O] [MonoidalCategory O] {D : Type*} [Category* D]
  [MonoidalLeftAction O D] [MonoidalRightAction O D] [BimoduleAction O O D]

/-- Non-vacuity: the identity of the regular bimodule `O` is a co-tensor object of `D = O`.
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
theorem nonempty_coTensor_self : Nonempty (CoTensorProduct O O) :=
  ⟨MonoidalCategory.BimoduleFunctor.id O O O⟩

/-- A co-tensor object `F(𝟙)` centralises `O`: `F(𝟙) ⊙ᵣ o ≅ o ⊙ₗ F(𝟙)`.
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
theorem coTensor_centralising (T : CoTensorProduct O D) (o : O) :
    Nonempty (T.functor.obj (𝟙_ O) ⊙ᵣ o ≅ o ⊙ₗ T.functor.obj (𝟙_ O)) := by
  exact ⟨Functor.RightLinear.μᵣIso T.functor (𝟙_ O) o ≪≫
    T.functor.mapIso ((λ_ o) ≪≫ (ρ_ o).symm) ≪≫ (Functor.LeftLinear.μₗIso T.functor o (𝟙_ O)).symm⟩

/-- A co-tensor object is free on `F(𝟙)`: `F(o) ≅ o ⊙ₗ F(𝟙)`.
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
theorem coTensor_free (T : CoTensorProduct O D) (o : O) :
    Nonempty (T.functor.obj o ≅ o ⊙ₗ T.functor.obj (𝟙_ O)) := by
  exact ⟨T.functor.mapIso (ρ_ o).symm ≪≫ (Functor.LeftLinear.μₗIso T.functor o (𝟙_ O)).symm⟩

/-- An object `F` of the relative centre `Z_O(D)` makes `F(𝟙)` centralise `O`:
`F(𝟙) ⊙ᵣ o ≅ o ⊙ₗ F(𝟙)`.
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
theorem bimoduleCenter_centralising (T : BimoduleCenter O D) (o : O) :
    Nonempty (T.functor.obj (𝟙_ O) ⊙ᵣ o ≅ o ⊙ₗ T.functor.obj (𝟙_ O)) := by
  exact ⟨Functor.RightLinear.μᵣIso T.functor (𝟙_ O) o ≪≫
    T.functor.mapIso ((λ_ o) ≪≫ (ρ_ o).symm) ≪≫ (Functor.LeftLinear.μₗIso T.functor o (𝟙_ O)).symm⟩

/-- An object `F` of the relative centre `Z_O(D)` is free on `F(𝟙)`: `F(o) ≅ o ⊙ₗ F(𝟙)`.
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
theorem bimoduleCenter_free (T : BimoduleCenter O D) (o : O) :
    Nonempty (T.functor.obj o ≅ o ⊙ₗ T.functor.obj (𝟙_ O)) := by
  exact ⟨T.functor.mapIso (ρ_ o).symm ≪≫ (Functor.LeftLinear.μₗIso T.functor o (𝟙_ O)).symm⟩

/-- The auxiliary `CoTensorProduct O D` is the relative centre `BimoduleCenter O D`.
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
theorem bimoduleCenter_eq_coTensorProduct : BimoduleCenter O D = CoTensorProduct O D :=
  rfl

end CategoryTheory.CoalgebraSanity

noncomputable section

open CategoryTheory MonoidalCategory ComonObj MonObj Simplicial CartesianMonoidalCategory

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.Coalgebra

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev G := Multiplicative (ZMod 2)

/-- `ℤ/2` as a coalgebra of `(Type, ×)`: the diagonal and the map to the point. -/
def coalgG : Comon (Type) := (cartesianComon (Type)).obj G

/-- A set `X` graded by `f : X → ℤ/2`, as a left `ℤ/2`-comodule `x ↦ (f x, x)`. -/
def gradedComod (X : Type) (f : X → G) : coalgG.Comod where
  X := X
  coact := ↾fun x => (f x, x)
  coact_counit := by ext x; rfl
  coact_assoc := by ext x <;> rfl

/-- The parity of an integer, in `ℤ/2`. -/
def parity (n : ℤ) : G := Multiplicative.ofAdd (n : ZMod 2)

/-- The integers graded by parity: the `ℤ/2`-comodule `n ↦ (n mod 2, n)`. -/
def intComod : coalgG.Comod := gradedComod ℤ parity

/-- The regular comodule `ℤ/2` (coaction the diagonal). -/
def regComod : coalgG.Comod := gradedComod G id

/-- The parity map `ℤ → ℤ/2` as a map of comodules to the regular comodule. -/
def parityHom : Comon.Comod.Hom intComod regComod where
  hom := ↾parity
  comm := by ext n <;> rfl

/-- The coalgebra map `𝟙 → ℤ/2` picking the unit `1`. -/
def pointG : 𝟙_ (Comon (Type)) ⟶ coalgG :=
  Comon.Hom.mk' (↾fun _ => (1 : G)) (f_counit := by ext) (f_comul := by ext <;> rfl)

/-- `ℤ/2` augmented by the point `1`. -/
def augG : Under (𝟙_ (Comon (Type))) := Under.mk pointG

/-- The coalgebra–comodule pair `(ℤ/2, ℤ)`, `ℤ` graded by parity. -/
def intPair : CoalgComodPair (Type) := ⟨augG, intComod⟩

/-- The pair `(ℤ/2, ℤ/2)`, the regular comodule. -/
def regPair : CoalgComodPair (Type) := ⟨augG, regComod⟩

/-- The map of pairs `(1, parity) : (ℤ/2, ℤ) → (ℤ/2, ℤ/2)`. -/
def parityPairHom : CoalgComodPair.Hom intPair regPair where
  f := 𝟙 augG
  g := ↾parity
  comm := by ext n <;> rfl

/-- `ℤ/2` as a monoid of `(Type, ×)`. -/
instance monObjG : MonObj G where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by ext ⟨_, x⟩; exact one_mul x
  mul_one := by ext ⟨x, _⟩; exact mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z

/-- `ℤ/2` as a bimonoid (a Hopf monoid) of `(Type, ×)`: the group with the diagonal. -/
instance bimonObjG : BimonObj G where
  toComonObj := coalgG.comon
  mul_comul := by ext ⟨x, y⟩ <;> rfl
  one_comul := by ext <;> rfl
  mul_counit := by ext
  one_counit := by ext

/-- The `ℤ/2`-linear automorphism `a ⊗ m ↦ a m₋₁ ⊗ m₀` of the free module `ℤ/2 ⊗ M`
attached to a comodule `M` (inverse `a ⊗ m ↦ a m₋₁⁻¹ ⊗ m₀`). -/
def glue (M : (Comon.mk G).Comod) : (Mod.free G).obj M.X ≅ (Mod.free G).obj M.X where
  hom := Mod.Hom.mk' (↾fun p => (p.1 * (M.coact p.2).1, p.2))
    (by ext ⟨a, b, m⟩; exact Prod.ext (_root_.mul_assoc a b _) rfl)
  inv := Mod.Hom.mk' (↾fun p => (p.1 * (M.coact p.2).1⁻¹, p.2))
    (by ext ⟨a, b, m⟩; exact Prod.ext (_root_.mul_assoc a b _) rfl)
  hom_inv_id := by ext ⟨a, m⟩; exact Prod.ext (mul_inv_cancel_right a _) rfl
  inv_hom_id := by ext ⟨a, m⟩; exact Prod.ext (inv_mul_cancel_right a _) rfl

/-- The coaction of a comodule of `(Type, ×)` leaves the element in place. -/
theorem coact_snd {A : Comon (Type)} (M : A.Comod) (x : M.X) : (M.coact x).2 = x :=
  congrArg Prod.snd (types_congr_hom M.coact_counit x)

/-- The functor `(E.4)` for the Hopf monoid `ℤ/2` of `(Type, ×)`: `M ↦ (M, a ⊗ m ↦ a m₋₁ ⊗ m₀)`. -/
def comodToTotG : ComodToTot G where
  φ := glue
  restrict M := by
    ext x
    · exact _root_.one_mul ((M.coact x).1 : G)
    · exact (coact_snd M x).symm

/-- The descent datum of `ℤ` graded by parity: `φ(a ⊗ n) = a (n mod 2) ⊗ n`. -/
def intDescent : CoBarDescent G where
  X := ℤ
  φ := glue intComod
  cocycle := rfl
  normal := rfl

/-- The descent datum of the regular comodule `ℤ/2`: `φ(a ⊗ g) = a g ⊗ g`. -/
def regDescent : CoBarDescent G where
  X := G
  φ := glue regComod
  cocycle := rfl
  normal := rfl

/-- The parity map `ℤ → ℤ/2` as a map of descent data. -/
def parityDescentHom : CoBarDescent.Hom G intDescent regDescent where
  hom := ↾parity
  comm := rfl

/-- `ℤ/2 × - : Type ⥤ Type`, left linear for the regular left action by the braiding. -/
instance leftLinearG : (tensorLeft G).LeftLinear (Type) where
  μₗ c d := ↾fun p => (p.2.1, (p.1, p.2.2))
  δₗ c d := ↾fun p => (p.2.1, (p.1, p.2.2))
  μₗ_naturality_left := by intros; rfl
  μₗ_naturality_right := by intros; rfl
  μₗ_associativity _ _ _ := rfl
  μₗ_unitality _ := rfl
  δₗ_naturality_left := by intros; rfl
  δₗ_naturality_right := by intros; rfl
  δₗ_associativity _ _ _ := rfl
  δₗ_unitality_inv _ := rfl
  μₗ_comp_δₗ _ _ := rfl
  δₗ_comp_μₗ _ _ := rfl

/-- `ℤ/2 × - : Type ⥤ Type`, right linear for the regular right action by `α`. -/
instance rightLinearG : (tensorLeft G).RightLinear (Type) where
  μᵣ d c := (α_ G d c).hom
  δᵣ d c := (α_ G d c).inv
  μᵣ_naturality_right := by intros; rfl
  μᵣ_naturality_left := by intros; rfl
  μᵣ_associativity _ _ _ := rfl
  μᵣ_unitality _ := rfl
  δᵣ_naturality_right := by intros; rfl
  δᵣ_naturality_left := by intros; rfl
  δᵣ_associativity _ _ _ := rfl
  δᵣ_unitality_inv _ := rfl
  μᵣ_comp_δᵣ _ _ := rfl
  δᵣ_comp_μᵣ _ _ := rfl

/-- An object of the relative centre `BimoduleCenter (Type) (Type)` (auxiliary name
`CoTensorProduct`): `ℤ/2 × - : Type ⥤ Type`, left linear by the braiding and right linear by the
associator. -/
def coTensorG : CoTensorProduct (Type) (Type) where
  functor := tensorLeft G
  μ_middleAssoc _ _ _ := rfl

section CoBar

variable {X : Type} (f : X → G)

/-- The pair `(ℤ/2, X)` of a set `X` graded by `f`. -/
def gradedPair : CoalgComodPair (Type) := ⟨augG, gradedComod X f⟩

/-- The path of a point `(g, m)` of level `n`: `0 ↦ 1`, `k ↦ g (k - 1)` for
`1 ≤ k ≤ n`, `n + 1 ↦ f m`. -/
def ev {n : ℕ} (g : Fin n → G) (m : X) (k : ℕ) : G :=
  if k = 0 then 1 else if h : k - 1 < n then g ⟨k - 1, h⟩ else f m

/-- Joyal duality `θ ↦ θ*`: `θ* j` is the least `k` with `j ≤ θ k` (`a.len + 1` if
there is none). -/
def star {a b : SimplexCategory} (θ : a ⟶ b) (j : ℕ) : ℕ := by
  classical
  exact Nat.find (p := fun k => k = a.len + 1 ∨
    ∃ hk : k < a.len + 1, j ≤ (θ.toOrderHom ⟨k, hk⟩ : ℕ)) ⟨_, Or.inl rfl⟩

/-- `θ* j ≤ a.len + 1`. -/
theorem star_le {a b : SimplexCategory} (θ : a ⟶ b) (j : ℕ) : star θ j ≤ a.len + 1 := by
  classical
  unfold star
  exact Nat.find_min' _ (Or.inl rfl)

/-- The defining property of `θ*`: `θ i < j ↔ i < θ* j`. -/
theorem star_spec {a b : SimplexCategory} (θ : a ⟶ b) (j : ℕ) (i : Fin (a.len + 1)) :
    (θ.toOrderHom i : ℕ) < j ↔ (i : ℕ) < star θ j := by
  classical
  unfold star
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hs := Nat.find_spec (p := fun k => k = a.len + 1 ∨
      ∃ hk : k < a.len + 1, j ≤ (θ.toOrderHom ⟨k, hk⟩ : ℕ)) ⟨_, Or.inl rfl⟩
    rcases hs with hs | ⟨hk, hs⟩
    · omega
    · have := θ.toOrderHom.monotone (show (⟨_, hk⟩ : Fin (a.len + 1)) ≤ i from hc)
      rw [Fin.le_def] at this
      omega
  · intro h
    have := Nat.find_min (p := fun k => k = a.len + 1 ∨
      ∃ hk : k < a.len + 1, j ≤ (θ.toOrderHom ⟨k, hk⟩ : ℕ)) ⟨_, Or.inl rfl⟩ h
    push Not at this
    exact this.2 i.isLt

/-- `θ* j` is the unique `k ≤ a.len + 1` with `θ i < j ↔ i < k`. -/
theorem star_eq {a b : SimplexCategory} (θ : a ⟶ b) (j k : ℕ) (hk : k ≤ a.len + 1)
    (h : ∀ i : Fin (a.len + 1), (θ.toOrderHom i : ℕ) < j ↔ (i : ℕ) < k) : star θ j = k := by
  have hs := star_le θ j
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := (star_spec θ j ⟨star θ j, by omega⟩).symm.trans (h ⟨star θ j, by omega⟩)
    simp only at this
    omega
  · have := (star_spec θ j ⟨k, by omega⟩).symm.trans (h ⟨k, by omega⟩)
    simp only at this
    omega

/-- `θ* 0 = 0`. -/
theorem star_zero {a b : SimplexCategory} (θ : a ⟶ b) : star θ 0 = 0 :=
  star_eq θ 0 0 (by omega) (fun i => by simp)

/-- `θ*` preserves the top endpoint. -/
theorem star_last {a b : SimplexCategory} (θ : a ⟶ b) : star θ (b.len + 1) = a.len + 1 :=
  star_eq θ _ _ le_rfl (fun i => by simp [(θ.toOrderHom i).isLt, i.isLt])

/-- `(𝟙 a)* = 𝟙`. -/
theorem star_id (a : SimplexCategory) (j : ℕ) (hj : j ≤ a.len + 1) : star (𝟙 a) j = j :=
  star_eq _ j j hj (fun i => by simp)

/-- `(θ ≫ θ')* = θ* ∘ θ'*`. -/
theorem star_comp {a b c : SimplexCategory} (θ : a ⟶ b) (θ' : b ⟶ c) (j : ℕ) :
    star (θ ≫ θ') j = star θ (star θ' j) :=
  star_eq _ _ _ (star_le θ _) (fun i => (star_spec θ' j (θ.toOrderHom i)).trans (star_spec θ _ i))

/-- The cosimplicial structure map `θ : a → b` on `(Fin a.len → ℤ/2) × X`:
the path is pulled back along `θ*`. -/
def coBarMap {a b : SimplexCategory} (θ : a ⟶ b) (p : (Fin a.len → G) × X) :
    (Fin b.len → G) × X :=
  (fun j => ev f p.1 p.2 (star θ (j + 1)), p.2)

/-- The path of `θ(g, m)` is the path of `(g, m)` pulled back along `θ*`. -/
theorem ev_coBarMap {a b : SimplexCategory} (θ : a ⟶ b) (p : (Fin a.len → G) × X) (k : ℕ)
    (hk : k ≤ b.len + 1) : ev f (coBarMap f θ p).1 p.2 k = ev f p.1 p.2 (star θ k) := by
  unfold ev coBarMap
  by_cases h0 : k = 0
  · simp [h0, star_zero]
  by_cases h1 : k - 1 < b.len
  · simp only [h0, h1, if_false, dif_pos]
    congr 2
    omega
  · have : k = b.len + 1 := by omega
    subst this
    simp [star_last]

/-- Functoriality of `coBarMap` on identities. -/
theorem coBarMap_id (a : SimplexCategory) : coBarMap f (𝟙 a) = id := by
  funext ⟨g, m⟩
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [coBarMap, star_id a (j + 1) (by omega), ev]
  simp [j.isLt]

/-- Functoriality of `coBarMap` on composites. -/
theorem coBarMap_comp {a b c : SimplexCategory} (θ : a ⟶ b) (θ' : b ⟶ c) :
    coBarMap f (θ ≫ θ') = coBarMap f θ' ∘ coBarMap f θ := by
  funext ⟨g, m⟩
  refine Prod.ext (funext fun j => ?_) rfl
  show ev f g m (star (θ ≫ θ') (j + 1)) = ev f (coBarMap f θ (g, m)).1 m (star θ' (j + 1))
  rw [ev_coBarMap f θ (g, m) _ (star_le _ _), star_comp]

/-- The cosimplicial set `co-Bar_•(ℤ/2, X)`, `[n] ↦ (ℤ/2)ⁿ × X`. -/
def coBarObj : CosimplicialObject (Type) where
  obj a := (Fin a.len → G) × X
  map θ := ↾coBarMap f θ
  map_id a := by rw [coBarMap_id]; rfl
  map_comp θ θ' := by rw [coBarMap_comp]; rfl

/-- `(ℤ/2)ⁿ × X ≃ co-Bar_n(ℤ/2, X) = ℤ/2 × (ℤ/2 × ⋯ × X)`. -/
def levelEquiv (n : ℕ) : ((Fin n → G) × X) ≃ coBarLevel (O := Type) G X n := match n with
  | 0 =>
    { toFun := fun p => p.2
      invFun := fun m => (Fin.elim0, m)
      left_inv := fun p => Prod.ext (funext fun j => j.elim0) rfl
      right_inv := fun _ => rfl }
  | n + 1 =>
    { toFun := fun p => (p.1 0, levelEquiv n (Fin.tail p.1, p.2))
      invFun := fun q => (Fin.cons q.1 ((levelEquiv n).symm q.2).1, ((levelEquiv n).symm q.2).2)
      left_inv := fun p => by
        simp only [Equiv.symm_apply_apply]
        exact Prod.ext (Fin.cons_self_tail p.1) rfl
      right_inv := fun q => by
        simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta, Equiv.apply_symm_apply]
        rfl }

/-- `(δⁱ)*` doubles the vertex `i`. -/
theorem star_δ {n : ℕ} (i : Fin (n + 2)) (j : ℕ) (hj : j ≤ n + 2) :
    star (SimplexCategory.δ i) j = if j ≤ i then j else j - 1 := by
  have := i.isLt
  refine star_eq _ _ _ (by rw [SimplexCategory.len_mk]; split_ifs <;> omega) (fun l => ?_)
  have := l.isLt
  show (i.succAbove l : ℕ) < j ↔ _
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, SimplexCategory.len_mk] at * <;> omega

/-- `(σⁱ)*` skips the vertex `i + 1`. -/
theorem star_σ {n : ℕ} (i : Fin (n + 1)) (j : ℕ) (hj : j ≤ n + 1) :
    star (SimplexCategory.σ i) j = if j ≤ i then j else j + 1 := by
  have := i.isLt
  refine star_eq _ _ _ (by rw [SimplexCategory.len_mk]; split_ifs <;> omega) (fun l => ?_)
  have := l.isLt
  show (i.predAbove l : ℕ) < j ↔ _
  unfold Fin.predAbove
  simp only [SimplexCategory.len_mk] at this
  split_ifs with h1 h2 h2
  all_goals first
    | (have h : (i : ℕ) < (l : ℕ) := h1
       simp only [Fin.val_pred]
       omega)
    | (have h : ¬ (i : ℕ) < (l : ℕ) := h1
       simp only [Fin.coe_castPred] <;> omega)

/-- The path of `(g, m)` shifted by one is the path of `(tail g, m)` off `0`. -/
theorem ev_succ {n : ℕ} (g : Fin (n + 1) → G) (m : X) (k : ℕ) (hk : k ≠ 0) :
    ev f g m (k + 1) = ev f (Fin.tail g) m k := by
  unfold ev
  by_cases h : k - 1 < n
  · rw [if_neg (by omega), if_neg hk, dif_pos (by omega), dif_pos h]
    exact congrArg g (Fin.ext (by simp; omega))
  · rw [if_neg (by omega), if_neg hk, dif_neg (by omega), dif_neg h]

/-- The coface `δⁱ` of `coBarObj` on coordinates. -/
theorem coBarMap_δ_apply {n : ℕ} (i : Fin (n + 2)) (g : Fin n → G) (m : X) (j : Fin (n + 1)) :
    (coBarMap f (SimplexCategory.δ i) (g, m)).1 j =
      ev f g m (if (j : ℕ) + 1 ≤ i then j + 1 else j) := by
  show ev f g m (star (SimplexCategory.δ i) (j + 1)) = _
  rw [star_δ i _ (by omega)]
  split_ifs <;> simp

/-- The codegeneracy `σⁱ` of `coBarObj` on coordinates. -/
theorem coBarMap_σ_apply {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 1) → G) (m : X) (j : Fin n) :
    (coBarMap f (SimplexCategory.σ i) (g, m)).1 j =
      ev f g m (if (j : ℕ) + 1 ≤ i then j + 1 else j + 2) := by
  show ev f g m (star (SimplexCategory.σ i) (j + 1)) = _
  rw [star_σ i _ (by omega)]

/-- The cofaces of `coBarObj` are `coBarFace` under `levelEquiv`. -/
theorem face_L : ∀ (n : ℕ) (i : Fin (n + 2)) (g : Fin n → G) (m : X),
    levelEquiv (n + 1) (coBarMap f (SimplexCategory.δ i) (g, m)) =
      (gradedPair f).coBarFace n i (levelEquiv n (g, m)) := fun n i g m =>
  match n, i, g, m with
  | n, ⟨0, h⟩, g, m => by
    rw [CoalgComodPair.coBarFace.eq_1]
    show ((coBarMap f (SimplexCategory.δ (n := n) ⟨0, h⟩) (g, m)).1 0,
      levelEquiv n (Fin.tail (coBarMap f (SimplexCategory.δ (n := n) ⟨0, h⟩) (g, m)).1, m)) =
      ((1 : G), levelEquiv n (g, m))
    refine Prod.ext ?_ (congrArg (fun g' => levelEquiv n (g', m)) (funext fun j => ?_))
    · rw [coBarMap_δ_apply]; simp [ev]
    · rw [Fin.tail, coBarMap_δ_apply]; simp [ev]
  | 0, ⟨1, h⟩, g, m => by
    show ((coBarMap f (SimplexCategory.δ (n := 0) ⟨1, h⟩) (g, m)).1 0, m) = (f m, m)
    rw [coBarMap_δ_apply]; simp [ev]
  | n + 1, ⟨1, h⟩, g, m => by
    show ((coBarMap f _ (g, m)).1 0, ((coBarMap f _ (g, m)).1 1,
      levelEquiv n (Fin.tail (Fin.tail (coBarMap f _ (g, m)).1), m))) =
      (g 0, (g 0, levelEquiv n (Fin.tail g, m)))
    refine Prod.ext ?_ (Prod.ext ?_ (congrArg (fun g' => levelEquiv n (g', m))
      (funext fun j => ?_)))
    · dsimp only; rw [coBarMap_δ_apply]; simp [ev]
    · dsimp only; rw [coBarMap_δ_apply]; simp [ev]
    · rw [Fin.tail, Fin.tail, coBarMap_δ_apply]; simp [ev, Fin.tail]; rfl
  | n + 1, ⟨i + 2, h⟩, g, m => by
    have ih := face_L n ⟨i + 1, by omega⟩ (Fin.tail g) m
    show ((coBarMap f _ (g, m)).1 0, levelEquiv (n + 1) (Fin.tail (coBarMap f _ (g, m)).1, m)) =
      (g 0, (gradedPair f).coBarFace n ⟨i + 1, _⟩ (levelEquiv n (Fin.tail g, m)))
    rw [← ih]
    refine Prod.ext ?_ (congrArg (fun g' => levelEquiv (n + 1) (g', m)) (funext fun j => ?_))
    · rw [coBarMap_δ_apply]; simp [ev]
    · show ev f g m (star (SimplexCategory.δ ⟨i + 2, h⟩) ((j.succ : ℕ) + 1)) =
        ev f (Fin.tail g) m (star (SimplexCategory.δ ⟨i + 1, _⟩) ((j : ℕ) + 1))
      rw [star_δ _ _ (by omega), star_δ _ _ (by omega)]
      simp only [Fin.val_succ]
      split_ifs with h1 h2 h2 <;> first | omega | exact ev_succ f g m _ (by omega)
  | 0, ⟨_ + 2, h⟩, _, _ => absurd h (by omega)

/-- The codegeneracies of `coBarObj` are `coBarDegen` under `levelEquiv`. -/
theorem degen_L : ∀ (n : ℕ) (i : Fin (n + 1)) (g : Fin (n + 1) → G) (m : X),
    levelEquiv n (coBarMap f (SimplexCategory.σ i) (g, m)) =
      (gradedPair f).coBarDegen n i (levelEquiv (n + 1) (g, m)) := fun n i g m =>
  match n, i, g, m with
  | n, ⟨0, h⟩, g, m => by
    rw [CoalgComodPair.coBarDegen.eq_1]
    show levelEquiv n (coBarMap f (SimplexCategory.σ (n := n) ⟨0, h⟩) (g, m)) =
      levelEquiv n (Fin.tail g, m)
    refine congrArg (fun g' => levelEquiv n (g', m)) (funext fun j => ?_)
    have hj : (j : ℕ) < n := j.isLt
    show ev f g m (star (SimplexCategory.σ (n := n) ⟨0, h⟩) ((j : ℕ) + 1)) = g j.succ
    rw [star_σ _ _ (by omega), if_neg (by simp), ev, if_neg (by omega), dif_pos (by omega)]
    exact congrArg g (Fin.ext (by simp only [Fin.val_succ]; omega))
  | n + 1, ⟨j + 1, h⟩, g, m => by
    have ih := degen_L n ⟨j, by omega⟩ (Fin.tail g) m
    show ((coBarMap f (SimplexCategory.σ (n := n + 1) ⟨j + 1, h⟩) (g, m)).1 0,
      levelEquiv n (Fin.tail (coBarMap f (SimplexCategory.σ (n := n + 1) ⟨j + 1, h⟩) (g, m)).1,
        m)) = (g 0, (gradedPair f).coBarDegen n ⟨j, _⟩ (levelEquiv (n + 1) (Fin.tail g, m)))
    rw [← ih]
    refine Prod.ext ?_ (congrArg (fun g' => levelEquiv n (g', m)) (funext fun k => ?_))
    · dsimp only; rw [coBarMap_σ_apply]; simp [ev]
    · show ev f g m (star (SimplexCategory.σ ⟨j + 1, h⟩) ((k.succ : ℕ) + 1)) =
        ev f (Fin.tail g) m (star (SimplexCategory.σ ⟨j, _⟩) ((k : ℕ) + 1))
      rw [star_σ _ _ (by omega), star_σ _ _ (by omega)]
      simp only [Fin.val_succ]
      split_ifs with h1 h2 h2 <;> first | omega | exact ev_succ f g m _ (by omega)
  | 0, ⟨_ + 1, h⟩, _, _ => absurd h (by omega)

/-- The two-sided cobar construction `co-Bar_•(ℤ/2, X)` of a set `X` graded by `f : X → ℤ/2`,
`[n] ↦ (ℤ/2)ⁿ × X`, with cofaces the insertion of `1`, the doubling of a factor and the
coaction, and codegeneracies the deletion of a factor. -/
def coBarGraded : (gradedPair f).CoBar where
  obj := coBarObj f
  iso n := (levelEquiv n).toIso
  δ_eq n i := by
    ext1
    refine TypeCat.Fun.ext (funext fun ⟨g, m⟩ => ?_)
    exact ((levelEquiv (n + 1)).symm_apply_apply _).symm.trans
      (congrArg (levelEquiv (n + 1)).symm (face_L f n i g m))
  σ_eq n i := by
    ext1
    refine TypeCat.Fun.ext (funext fun ⟨g, m⟩ => ?_)
    exact ((levelEquiv n).symm_apply_apply _).symm.trans
      (congrArg (levelEquiv n).symm (degen_L f n i g m))

end CoBar

/-- `co-Bar_•(ℤ/2, ℤ)`, `ℤ` graded by parity: `[n] ↦ (ℤ/2)ⁿ × ℤ`, cofaces inserting `1`,
doubling a factor or adding the parity of the integer, codegeneracies deleting a factor. -/
def intCoBar : intPair.CoBar := coBarGraded parity

/-- `co-Bar_•(ℤ/2, ℤ/2)` of the regular comodule: `[n] ↦ (ℤ/2)ⁿ × ℤ/2`. -/
def regCoBar : regPair.CoBar := coBarGraded (id : G → G)

/-- The levelwise map `(g, m) ↦ (g, parity m)` is `coBarLevelMap` of `(1, parity)`. -/
theorem levelEquiv_parity (n : ℕ) (g : Fin n → G) (m : ℤ) :
    levelEquiv (X := G) n (g, parity m) =
      CoalgComodPair.coBarLevelMap (parityPairHom : intPair ⟶ regPair) n
        (levelEquiv (X := ℤ) n (g, m)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih (Fin.tail g))

/-- The map `co-Bar_•(ℤ/2, ℤ) → co-Bar_•(ℤ/2, ℤ/2)` of `(E.1)` on the map of pairs
`(1, parity)`: on each level `(g, n) ↦ (g, n mod 2)`. -/
def parityCoBarHom : CoalgComodPair.CoBar.Hom intPair (parityPairHom : intPair ⟶ regPair)
    intCoBar regCoBar where
  τ :=
    { app := fun _ => ↾fun p => (p.1, parity p.2)
      naturality := fun _ _ _ => rfl }
  τ_eq n := by
    ext1
    refine TypeCat.Fun.ext (funext fun ⟨g, m⟩ => ?_)
    exact ((levelEquiv (X := G) n).symm_apply_apply _).symm.trans
      (congrArg (levelEquiv (X := G) n).symm (levelEquiv_parity n g m))

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.Coalgebra

end

namespace CategoryTheory.CoalgebraSanity

/-- The relative centre of the regular `(Type, ×)`-bimodule `Type` has an object whose value at
the unit has two distinct points (`ℤ/2 × -`).
Catalogue: rt-con-co-tensor-product-module-categories-o. -/
theorem bimoduleCenter_type_two_points :
    ∃ T : BimoduleCenter (Type) (Type), ∃ x y : T.functor.obj (𝟙_ (Type)), x ≠ y :=
  ⟨RT.Witnesses.CategoryTheory.Presentable.DGCategory.Coalgebra.coTensorG,
    ((1 : Multiplicative (ZMod 2)), PUnit.unit), (Multiplicative.ofAdd 1, PUnit.unit), fun h =>
      absurd (congrArg (fun p : Multiplicative (ZMod 2) × PUnit.{1} => p.1) h)
        (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1)⟩

end CategoryTheory.CoalgebraSanity

namespace CategoryTheory.CoalgebraSanity

/-- Regime check: in `(Type, ×)`, over any coalgebra `A`, a map `ρ : X → A ⊗ X` satisfying the
counit law of `Comon.Comod` (`ρ ≫ ε ▷ X = λ⁻¹`) satisfies its coassociativity law
(`ρ ≫ A ◁ ρ = ρ ≫ Δ ▷ X ≫ α`) as well: the comultiplication is the diagonal, and the counit
law says that `ρ` leaves the element in place. A witness of `Comon.Comod` in `(Type, ×)` thus
does not test the field `coact_assoc`.
Catalogue: rt-con-category-coalg-comod-coalgebra-comodule-pairs. -/
theorem types_coassoc_of_counit (A : Comon (Type u)) {X : Type u} (ρ : X ⟶ A.X ⊗ X)
    (h : ρ ≫ ε[A.X] ▷ X = (λ_ X).inv) :
    ρ ≫ A.X ◁ ρ = ρ ≫ Δ[A.X] ▷ X ≫ (α_ A.X A.X X).hom := by
  have hs : ∀ x, (ρ x).2 = x := fun x => by
    have e : ((ρ ≫ ε[A.X] ▷ X) x).2 = ((λ_ X).inv x).2 := by rw [h]
    exact e
  rw [comul_eq_lift]
  ext x
  · rfl
  · show (ρ (ρ x).2).1 = (ρ x).1
    rw [hs x]
  · show (ρ (ρ x).2).2 = (ρ x).2
    rw [hs x]
    exact hs x

end CategoryTheory.CoalgebraSanity

import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.Multiset.Functor
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.Sign

universe v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.MonoidalOperad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section Initial

variable (C) [HasInitial C] [∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X)]

/-- Degenerate arity `0`: `oS(0) = ∗` is initial. Catches the unital variant `oS(0) = S`.
Catalogue: ht-def-initial-operad. -/
theorem initial_ops_zero_isInitial : Nonempty (IsInitial ((initial C).ops 0)) :=
  ⟨initialIsInitial⟩

/-- `oS(n + 2) = ∗` is initial. Catches `oS(n) = S` for all `n` (the commutative operad).
Catalogue: ht-def-initial-operad. -/
theorem initial_ops_add_two_isInitial (n : ℕ) : Nonempty (IsInitial ((initial C).ops (n + 2))) :=
  ⟨initialIsInitial⟩

/-- The unit `S → oS(1)` is an isomorphism. Catches `oS(1)` other than the unit object.
Catalogue: ht-def-initial-operad. -/
theorem initial_unit_isIso : IsIso (initial C).unit :=
  inferInstanceAs (IsIso (𝟙 _))

/-- For the initial operad, `η : X → oS[X]` is an isomorphism for every monad
structure (`oS[X] ≅ X`, so `oS`-algebras are just objects). Catches a non-initial `oS(k)` for
`k ≠ 1`, and a `MonadStructure` whose `O[X]` lacks the universal property or whose `η` is not
`ι₁ ∘ (ι ∧ Id)`.
Catalogue: ht-def-initial-operad. -/
theorem initial_η_isIso [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    (T : (initial C).MonadStructure) (X : C) :
    IsIso (T.toMonad.η.app X) := by
  have hk : ∀ k, k ≠ 1 → IsInitial ((initial C).ops k ⊗ rightTensorPow X k) := by
    intro k hk
    rcases k with _ | _ | k
    · exact isInitialTensorRight _ initialIsInitial
    · exact absurd rfl hk
    · exact isInitialTensorRight _ initialIsInitial
  let f : ∀ k, (initial C).ops k ⊗ rightTensorPow X k ⟶ X := fun k =>
    match k with
    | 0 => (hk 0 (by decide)).to X
    | 1 => (λ_ X).hom
    | k + 2 => (hk (k + 2) (by omega)).to X
  have hinv : ∀ k σ,
      (((initial C).act k σ).hom ⊗ₘ ((T.powAction X k).act σ).hom) ≫ f k = f k := by
    intro k σ
    rcases k with _ | _ | k
    · exact (hk 0 (by decide)).hom_ext _ _
    · obtain rfl : σ = 1 := Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _
      simp only [map_one]
      change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = (λ_ X).hom
      simp only [tensorHom_id, id_whiskerRight, Category.id_comp]
    · exact (hk _ (by omega)).hom_ext _ _
  obtain ⟨g, hg, -⟩ := T.existsUnique_desc X X f hinv
  have hg1 : T.ι 1 X ≫ g = (λ_ X).hom := hg 1
  refine ⟨g, ?_, ?_⟩
  · calc T.toMonad.η.app X ≫ g
        = (λ_ X).inv ≫ ((initial C).unit ▷ X ≫ T.ι 1 X ≫ g) := by
          rw [T.η_app]; exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
      _ = (λ_ X).inv ≫ ((initial C).unit ▷ X ≫ (λ_ X).hom) :=
          congrArg (fun t => (λ_ X).inv ≫ (initial C).unit ▷ X ≫ t) hg1
      _ = 𝟙 X := by
          change (λ_ X).inv ≫ (𝟙 (𝟙_ C) ▷ X) ≫ (λ_ X).hom = 𝟙 X
          simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  · obtain ⟨_, -, huniq⟩ := T.existsUnique_desc X (T.toMonad.obj X) (fun k => T.ι k X)
      (T.ι_invariant · X)
    rw [huniq (g ≫ T.toMonad.η.app X) ?_, huniq (𝟙 _) (fun k => Category.comp_id _)]
    intro k
    rcases k with _ | _ | k
    · exact (hk 0 (by decide)).hom_ext _ _
    · rw [← Category.assoc, hg1, T.η_app]
      change (λ_ X).hom ≫ (λ_ X).inv ≫ (𝟙 (𝟙_ C) ▷ X) ≫ T.ι 1 X = T.ι 1 X
      rw [id_whiskerRight, Iso.hom_inv_id_assoc]
      exact Category.id_comp _
    · exact (hk _ (by omega)).hom_ext _ _

end Initial

section Laws

variable (O : MonoidalOperad C)

/-- `O(1)` with the unit `𝟙 → O(1)` and `∘₀ : O(1) ⊗ O(1) → O(1)` is a monoid object
(from the two unit laws and sequential associativity). Catches an operad without `comp_unit_left`,
`comp_unit_right` or `comp_assoc`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem ops_one_monObj :
    ∃ h : MonObj (O.ops 1), h.one = O.unit ∧ h.mul = O.comp (m := 0) (n := 1) 0 :=
  ⟨{ one := O.unit
     mul := O.comp (m := 0) (n := 1) 0
     one_mul := by simpa only [eqToHom_refl, Category.comp_id] using O.comp_unit_left 1
     mul_one := O.comp_unit_right 0 0
     mul_assoc := by
       simpa only [Fin.val_zero, add_zero, Fin.zero_eta, eqToHom_refl, Category.comp_id] using
         O.comp_assoc (l := 0) (m := 0) (n := 1) 0 0 }, rfl, rfl⟩

/-- For `i < j` the right actions of `O(1)` on `O(l+2)` by `∘ᵢ` and `∘ⱼ` commute:
`(a ∘ᵢ b) ∘ⱼ c = (a ∘ⱼ c) ∘ᵢ b` (parallel associativity at `m = n = 1`). Catches an
operad without `comp_comm`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem comp_one_comm {l : ℕ} (i j : Fin (l + 1 + 1)) (h : i < j) :
    (O.comp (n := 1) i ▷ O.ops 1) ≫ O.comp (n := 1) j =
      (α_ _ _ _).hom ≫ (O.ops (l + 1 + 1) ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (O.comp (n := 1) j ▷ O.ops 1) ≫ O.comp (n := 1) i := by
  simpa only [Nat.add_sub_cancel, Fin.eta, eqToHom_refl, id_whiskerRight, Category.id_comp,
    Category.comp_id] using O.comp_comm (m := 1) (n := 1) i j h

end Laws

section Monad

variable {O : MonoidalOperad C} [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  (T : O.MonadStructure)

/-- Balanced smash `O(k) ∧_{Σₖ} X^(k)`: `(σc, x)` and `(c, σ⁻¹x)` have the same class in
`O[X]`. Catches summand inclusions that are not `Σₖ`-balanced (`O(k) ∧ X^(k)` instead of the
orbits).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem ι_act_left (k : ℕ) (X : C) (σ : Equiv.Perm (Fin k)) :
    ((O.act k σ).hom ▷ _) ≫ T.ι k X =
      (_ ◁ ((T.powAction X k).act σ⁻¹).hom) ≫ T.ι k X := by
  have e : ((T.powAction X k).act σ⁻¹).hom ≫ ((T.powAction X k).act σ).hom = 𝟙 _ := by
    rw [map_inv]
    exact Iso.inv_hom_id _
  conv_rhs => rw [← T.ι_invariant k X σ]
  rw [tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, e, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- `m ∘ O[η] = Id` on generators: `m[c; η x₁, …, η xₖ] = [c; x]`. Catches `ι` not
natural.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem ι_η_μ (k : ℕ) (X : C) :
    (O.ops k ◁ rightTensorPowMap (T.toMonad.η.app X) k) ≫ T.ι k (T.toMonad.obj X) ≫
      T.toMonad.μ.app X = T.ι k X := by
  rw [← Category.assoc, T.ι_naturality, Category.assoc, Monad.right_unit, Category.comp_id]
  rfl

/-- (6.4) at `c ∈ O(1)` on a generator `[d; y]` of `O[X]`: `m[c; [d; y]] = [c ∘₀ d; y]`
(`μ_slot` at `m = 0`, then `m ∘ O[η] = Id`). Catches a multiplication that does not compose
the operations of `O` (e.g. `m[c; [d; y]] = [d; y]`).
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem μ_ι_one_ι (n : ℕ) (X : C) :
    (O.ops 1 ◁ ((T.ι n X ▷ 𝟙_ C) ≫ (ρ_ _).hom)) ≫ T.ι 1 (T.toMonad.obj X) ≫
        T.toMonad.μ.app X =
      (O.ops 1 ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (O.comp (n := n) 0 ▷ _) ≫
        (eqToHom (congrArg O.ops (Nat.add_comm 0 n)) ▷ _) ≫
        (O.ops (n + 0) ◁ (rightTensorPowAdd X n 0).hom) ≫ T.ι (n + 0) X := by
  have key : ∀ {Y Z : C} (f : Y ⟶ Z) (k : ℕ),
      (rightTensorPowMap f k ▷ rightTensorPow Z 0) ≫ (rightTensorPowAdd Z k 0).hom =
        (rightTensorPowAdd Y k 0).hom ≫ rightTensorPowMap f k := by
    intro Y Z f k
    induction k with
    | zero =>
      show (𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ =
        ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ 𝟙 _
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id]
    | succ k ih =>
      cases k with
      | zero =>
        show f ▷ 𝟙_ C ≫ (ρ_ Z).hom ≫ 𝟙 _ = ((ρ_ Y).hom ≫ 𝟙 _) ≫ f
        rw [Category.comp_id, Category.comp_id]
        exact rightUnitor_naturality f
      | succ k =>
        show ((f ⊗ₘ rightTensorPowMap f (k + 1)) ▷ rightTensorPow Z 0) ≫ (α_ _ _ _).hom ≫
            (Z ◁ (rightTensorPowAdd Z (k + 1) 0).hom) ≫ 𝟙 _ ≫ 𝟙 _ =
          ((α_ _ _ _).hom ≫ (Y ◁ (rightTensorPowAdd Y (k + 1) 0).hom) ≫
            𝟙 _ ≫ 𝟙 _) ≫
            (f ⊗ₘ rightTensorPowMap f (k + 1))
        simp only [Category.comp_id, Category.assoc]
        rw [← tensorHom_id, associator_naturality_assoc]
        erw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          tensorHom_id, ih, Category.comp_id, Category.id_comp]
        rfl
  have h := T.μ_slot X 0 n
  rw [key] at h
  refine h.trans ?_
  erw [MonoidalCategory.whiskerLeft_comp_assoc, ι_η_μ]
  rfl

/-- Maps out of `O[X]` are determined by their restrictions to the summands. Catches an `O[X]`
without the universal property of the wedge `⋁ₖ O(k) ∧_{Σₖ} X^(k)`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem hom_ext {X Y : C} (g h : T.toMonad.obj X ⟶ Y)
    (w : ∀ k, T.ι k X ≫ g = T.ι k X ≫ h) :
    g = h := by
  obtain ⟨_, -, huniq⟩ := T.existsUnique_desc X Y (fun k => T.ι k X ≫ h) (fun k σ => by
    rw [← Category.assoc, T.ι_invariant])
  exact (huniq g w).trans (huniq h fun _ => rfl).symm

/-- Every `O`-algebra `A` has a unital action `θ₁ = α ∘ ι₁ : O(1) ⊗ A → A`,
`θ₁ ∘ (ι ∧ Id) = Id`.
Catches algebras without the unit law (endofunctor algebras) or a wrong `η`.
Catalogue: ht-def-algebra-over-a-monad-3. -/
theorem algebra_unital_action (A : T.Algebra) :
    ∃ θ : O.ops 1 ⊗ A.A ⟶ A.A, (λ_ A.A).inv ≫ (O.unit ▷ A.A) ≫ θ = 𝟙 _ := by
  refine ⟨T.ι 1 A.A ≫ A.a, ?_⟩
  calc (λ_ A.A).inv ≫ (O.unit ▷ A.A) ≫ (T.ι 1 A.A ≫ A.a)
      = ((λ_ A.A).inv ≫ (O.unit ▷ A.A) ≫ T.ι 1 A.A) ≫ A.a :=
        ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    _ = 𝟙 _ := by rw [← T.η_app]; exact A.unit

/-- The action maps `θₖ = α ∘ ιₖ` of an `O`-algebra are associative:
`θ₁(c, θₙ(d, a)) = θₙ(c ∘₀ d, a)` (from `A.assoc`, `μ_slot` at `m = 0` and
`m ∘ O[η] = Id`).
Catches an algebra without the associativity law (an endofunctor algebra of `O[-]`).
Catalogue: ht-def-algebra-over-a-monad-3. -/
theorem algebra_action_assoc (A : T.Algebra) (n : ℕ) :
    (O.ops 1 ◁ (((T.ι n A.A ≫ A.a) ▷ 𝟙_ C) ≫ (ρ_ _).hom)) ≫ T.ι 1 A.A ≫ A.a =
      (O.ops 1 ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (O.comp (n := n) 0 ▷ _) ≫
        (eqToHom (congrArg O.ops (Nat.add_comm 0 n)) ▷ _) ≫
        (O.ops (n + 0) ◁ (rightTensorPowAdd A.A n 0).hom) ≫ T.ι (n + 0) A.A ≫ A.a := by
  have hn : (O.ops 1 ◁ A.a) ≫ T.ι 1 A.A = T.ι 1 (T.toMonad.obj A.A) ≫ T.toMonad.map A.a :=
    T.ι_naturality 1 A.a
  calc _ = (O.ops 1 ◁ ((T.ι n A.A ▷ 𝟙_ C) ≫ (ρ_ _).hom)) ≫
        ((O.ops 1 ◁ A.a) ≫ T.ι 1 A.A) ≫ A.a := by
        rw [comp_whiskerRight, Category.assoc, rightUnitor_naturality, ← Category.assoc (_ ▷ _),
          MonoidalCategory.whiskerLeft_comp_assoc]
        erw [Category.assoc]
    _ = (O.ops 1 ◁ ((T.ι n A.A ▷ 𝟙_ C) ≫ (ρ_ _).hom)) ≫
        ((T.ι 1 (T.toMonad.obj A.A) ≫ T.toMonad.μ.app A.A) ≫ A.a) := by
        congr 1
        rw [hn]
        erw [Category.assoc, Category.assoc, A.assoc]
    _ = _ := by
        erw [← Category.assoc, μ_ι_one_ι]
        erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        rfl

/-- Free–forgetful adjunction: algebra maps `O[X] → A` correspond to maps `X → A`, by
precomposition with the unit `η : X → O[X]`. Catches a free functor that is not
`X ↦ (O[X], m_X)` (for such a functor, on `O[O[X]]` the composite `η ≫ g` does not typecheck).
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
theorem free_homEquiv (X : C) (A : T.Algebra) :
    ∃ e : (T.free.obj X ⟶ A) ≃ (X ⟶ A.A), ∀ g, e g = T.toMonad.η.app X ≫ g.f :=
  ⟨T.toMonad.adj.homEquiv X A, fun g => by
    have h := T.toMonad.adj.homEquiv_unit X A g
    rw [Monad.adj_unit] at h
    exact h⟩

/-- The free `O`-algebra on `X` is `O[X]` with structure map the multiplication `m_X`.
Catches a free functor on the wrong carrier (e.g. `O[O[X]]`).
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
theorem free_obj_a (X : C) : (T.free.obj X).a = T.toMonad.μ.app X :=
  rfl

variable {n : ℕ} (M : T.ModuleFunctor n)

/-- Maps of `Σₙ`-objects out of `O_n[X]` are determined by their restrictions to the summands.
Catches an `O_n[X]` without the universal property of the wedge `⋁ₖ O(k+n) ∧_{Σₖ} X^(k)`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem moduleFunctor_hom_ext {X : C} {Y : Action C (Equiv.Perm (Fin n))}
    (g h : M.toRightModule.F.obj X ⟶ Y) (w : ∀ k, M.ι k X ≫ g.hom = M.ι k X ≫ h.hom) :
    g = h := by
  obtain ⟨_, -, huniq⟩ := M.existsUnique_desc X Y (fun k => M.ι k X ≫ h.hom)
    (fun k σ => by rw [← Category.assoc, M.ι_invariant])
    (fun k τ => by
      rw [← Category.assoc, M.ι_equivariant, Category.assoc, h.comm, Category.assoc])
  exact (huniq g w).trans (huniq h fun _ => rfl).symm

/-- The right action on generators: `m[c; η x₁, …, η xₖ] = [c; x]` in `O_n[X]` (the unit law
of the action). Catches summand inclusions of `O_n[-]` that are not natural in `X`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem moduleFunctor_ι_η_act (k : ℕ) (X : C) :
    (O.ops (k + n) ◁ rightTensorPowMap (T.toMonad.η.app X) k) ≫ M.ι k (T.toMonad.obj X) ≫
      (M.toRightModule.act.app X).hom = M.ι k X := by
  rw [← Category.assoc, M.ι_naturality, Category.assoc, ← Action.comp_hom]
  erw [M.toRightModule.unit X]
  rw [Action.id_hom]
  exact Category.comp_id _

/-- (6.4) for `O_n[-]` at `c ∈ O(1+n)` on a generator `[d; y]` of `O[X]`:
`m[c; [d; y]] = [c ∘₀ d; y]` in `O_n[X]` (`act_slot` at `m = 0`, then the unit law of the
action). Catches a right action of `O[-]` on `O_n[-]` that does not compose the operations of
`O`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem moduleFunctor_act_one (j : ℕ) (X : C) :
    (O.ops (0 + 1 + n) ◁ ((T.ι j X ▷ 𝟙_ C) ≫ (ρ_ _).hom)) ≫ M.ι 1 (T.toMonad.obj X) ≫
        (M.toRightModule.act.app X).hom =
      (O.ops (0 + 1 + n) ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ((eqToHom (congrArg O.ops (Nat.add_right_comm 0 1 n)) ▷ _) ▷ _) ≫
        (O.comp (m := 0 + n) (n := j) 0 ▷ _) ≫
        (eqToHom (congrArg O.ops (by omega : 0 + n + j = j + 0 + n)) ▷ _) ≫
        (O.ops (j + 0 + n) ◁ (rightTensorPowAdd X j 0).hom) ≫ M.ι (j + 0) X := by
  have key : ∀ {Y Z : C} (f : Y ⟶ Z) (k : ℕ),
      (rightTensorPowMap f k ▷ rightTensorPow Z 0) ≫ (rightTensorPowAdd Z k 0).hom =
        (rightTensorPowAdd Y k 0).hom ≫ rightTensorPowMap f k := by
    intro Y Z f k
    induction k with
    | zero =>
      show (𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ =
        ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ 𝟙 _
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id]
    | succ k ih =>
      cases k with
      | zero =>
        show f ▷ 𝟙_ C ≫ (ρ_ Z).hom ≫ 𝟙 _ = ((ρ_ Y).hom ≫ 𝟙 _) ≫ f
        rw [Category.comp_id, Category.comp_id]
        exact rightUnitor_naturality f
      | succ k =>
        show ((f ⊗ₘ rightTensorPowMap f (k + 1)) ▷ rightTensorPow Z 0) ≫ (α_ _ _ _).hom ≫
            (Z ◁ (rightTensorPowAdd Z (k + 1) 0).hom) ≫ 𝟙 _ ≫ 𝟙 _ =
          ((α_ _ _ _).hom ≫ (Y ◁ (rightTensorPowAdd Y (k + 1) 0).hom) ≫
            𝟙 _ ≫ 𝟙 _) ≫
            (f ⊗ₘ rightTensorPowMap f (k + 1))
        simp only [Category.comp_id, Category.assoc]
        rw [← tensorHom_id, associator_naturality_assoc]
        erw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          tensorHom_id, ih, Category.comp_id, Category.id_comp]
        rfl
  have h := M.act_slot X 0 j
  rw [key] at h
  refine h.trans ?_
  erw [MonoidalCategory.whiskerLeft_comp_assoc, moduleFunctor_ι_η_act]
  rfl

/-- Degenerate case `n = 0`, `O_0[-] = O[-]`: the underlying object of `O_0[X]` is `O[X]`,
compatibly with the summand inclusions (both are the wedge of the `O(k) ∧_{Σₖ} X^(k)`, since
`− + 1₀` is the identity of `Σₖ`). Catches an `O_n[-]` whose summands or balancing are not
those of `O[-]` at `n = 0`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem moduleFunctor_zero_iso (M : T.ModuleFunctor 0) :
    ∃ e : ∀ X, (M.toRightModule.F.obj X).V ≅ T.toMonad.obj X,
      ∀ k X, M.ι k X ≫ (e X).hom = T.ι k X := by
  have hL : ∀ k (σ : Equiv.Perm (Fin k)), sumPermLeft 0 σ = σ := by
    intro k σ
    ext i
    change (finSumFinEquiv (Equiv.sumCongr σ (Equiv.refl (Fin 0))
      (finSumFinEquiv.symm (Fin.castAdd 0 i))) : ℕ) = σ i
    rw [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
    rfl
  have hR : ∀ k (τ : Equiv.Perm (Fin 0)), sumPermRight k τ = 1 := by
    intro k τ
    rw [Subsingleton.elim τ (Equiv.refl _)]
    simp only [sumPermRight, Equiv.sumCongr_refl, Equiv.permCongr_refl, Equiv.Perm.one_def]
  have hF : ∀ (Y : Action C (Equiv.Perm (Fin 0))) (τ : Equiv.Perm (Fin 0)),
      Y.ρ τ = 𝟙 Y.V := by
    intro Y τ
    rw [Subsingleton.elim τ 1, map_one]
    rfl
  have this : ∀ X, ∃ e : (M.toRightModule.F.obj X).V ≅ T.toMonad.obj X,
      ∀ k, M.ι k X ≫ e.hom = T.ι k X := by
    intro X
    obtain ⟨g, hg, -⟩ := M.existsUnique_desc X
      (Action.trivial (Equiv.Perm (Fin 0)) (T.toMonad.obj X))
      (fun k => T.ι k X)
      (fun k σ => by rw [hL]; exact T.ι_invariant k X σ)
      (fun k τ => by
        rw [hR, map_one, hF]
        change (𝟙 _ ▷ _) ≫ _ = _ ≫ 𝟙 _
        rw [id_whiskerRight]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
    obtain ⟨h, hh, -⟩ := T.existsUnique_desc X (M.toRightModule.F.obj X).V (fun k => M.ι k X)
      (fun k σ => by
        have := M.ι_invariant k X σ
        rw [hL] at this
        exact this)
    let h' : Action.trivial (Equiv.Perm (Fin 0)) (T.toMonad.obj X) ⟶ M.toRightModule.F.obj X :=
      ⟨h, fun τ => by rw [hF, hF]; exact (Category.id_comp _).trans (Category.comp_id _).symm⟩
    refine ⟨⟨g.hom, h, ?_, ?_⟩, hg⟩
    · have := moduleFunctor_hom_ext T M (g ≫ h') (𝟙 _) fun k => by
        rw [Action.comp_hom, ← Category.assoc, hg, Action.id_hom, Category.comp_id]
        exact hh k
      exact congrArg Action.Hom.hom this
    · refine hom_ext T _ _ fun k => ?_
      rw [Category.comp_id]
      erw [← Category.assoc, hh, hg]
  choose e he using this
  exact ⟨e, fun k X => he X k⟩

end Monad

section Pushforward

variable (O : MonoidalOperad C)

/-- Pushing forward along the identity keeps the `Σₙ`-actions. Catches a pushforward that drops
or twists the actions.
Catalogue: ht-con-homotopy-operad-of-an-operad-of-symmetric-spectra-and-the-gr. -/
theorem map_id_act (n : ℕ) (σ : Equiv.Perm (Fin n)) : (O.map (𝟭 C)).act n σ = O.act n σ :=
  Iso.ext rfl

/-- Pushing forward along the identity keeps the partial compositions. Catches a pushforward
that forgets the lax structure `μ` or the compositions.
Catalogue: ht-con-homotopy-operad-of-an-operad-of-symmetric-spectra-and-the-gr. -/
theorem map_id_comp {m n : ℕ} (i : Fin (m + 1)) :
    (O.map (𝟭 C)).comp (n := n) i = O.comp i := by
  simp only [map, Functor.id_obj, Functor.LaxMonoidal.id_μ, Functor.id_map, Category.id_comp]

/-- Pushing forward along the identity keeps the unit. Catches a unit not through `ε`.
Catalogue: ht-con-homotopy-operad-of-an-operad-of-symmetric-spectra-and-the-gr. -/
theorem map_id_unit : (O.map (𝟭 C)).unit = O.unit := by
  simp only [map, Functor.id_obj, Functor.LaxMonoidal.id_ε, Functor.id_map, Category.id_comp]

variable {D : Type*} [Category D] [MonoidalCategory D] [SymmetricCategory D]
  {E : Type*} [Category E] [MonoidalCategory E] [SymmetricCategory E]
  (F : C ⥤ D) (G : D ⥤ E) [F.LaxBraided] [G.LaxBraided]

/-- The unit of `G_*(F_*O)` is that of `(F ⋙ G)_*O`: the pushforward reads the lax unit
`ε` of the functor (for `π_*`, `(πO)(1)` receives the class of the operad unit). Catches a
pushforward whose unit is not `ε ≫ F(ι)`.
Catalogue: ht-con-homotopy-operad-of-an-operad-of-symmetric-spectra-and-the-gr. -/
theorem map_map_unit : ((O.map F).map G).unit = (O.map (F ⋙ G)).unit := by
  simp only [map, Functor.LaxMonoidal.comp_ε, Functor.comp_map, Functor.map_comp,
    Category.assoc]

/-- The compositions of `G_*(F_*O)` are those of `(F ⋙ G)_*O`: the pushforward reads the lax
structure `μ` of the functor (for `π_*`, the composition of `πO` is the pairing of homotopy
classes followed by `π_*(∘ᵢ)`). Catches a pushforward whose compositions are not
`μ ≫ F(∘ᵢ)`.
Catalogue: ht-con-homotopy-operad-of-an-operad-of-symmetric-spectra-and-the-gr. -/
theorem map_map_comp {m n : ℕ} (i : Fin (m + 1)) :
    ((O.map F).map G).comp (n := n) i = (O.map (F ⋙ G)).comp i := by
  simp only [map, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.map_comp,
    Category.assoc]

end Pushforward

section Comm

/-- Two `Σₖ`-actions on `X^(k)` acting on adjacent transpositions by the factor swaps agree
(adjacent transpositions generate `Σₖ`), so `powAction` is no free parameter of a
`MonadStructure`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem tensorPowPermAction_eq {X : C} {k : ℕ} (a b : TensorPowPermAction X k) : a = b := by
  obtain ⟨fa, ha⟩ := a
  obtain ⟨fb, hb⟩ := b
  obtain rfl : fa = fb := by
    rcases k with _ | k
    · exact MonoidHom.ext fun σ => by
        rw [Subsingleton.elim σ 1, map_one, map_one]
    · refine MonoidHom.eq_of_eqOn_denseM (Equiv.Perm.mclosure_swap_castSucc_succ k) ?_
      rintro _ ⟨i, rfl⟩
      exact Iso.ext ((ha i i.succ.isLt).trans (hb i i.succ.isLt).symm)
  rfl

variable (C) in
/-- Catalogue: ht-def-algebra-over-a-monad-3. -/
def commOperad : MonoidalOperad C where
  ops _ := 𝟙_ C
  act _ := 1
  unit := 𝟙 _
  comp _ := (λ_ (𝟙_ C)).hom
  comp_unit_left _ := by
    simp only [whiskerRight_id, Category.id_comp, Iso.hom_inv_id, eqToHom_refl, Category.comp_id]
  comp_unit_right _ _ := by simp only [whiskerLeft_id, unitors_equal, Category.id_comp]
  comp_assoc _ _ := by
    simp only [whiskerRight_id, Category.assoc, id_whiskerLeft, Iso.hom_inv_id, Category.comp_id,
      eqToHom_refl]
    monoidal
  comp_comm _ _ _ := by
    simp only [unitors_equal, whiskerRight_id, Iso.hom_inv_id, Category.comp_id, eqToHom_refl,
      Category.id_comp, braiding_tensorUnit_right, whiskerLeft_comp, whiskerLeft_rightUnitor,
      id_whiskerLeft, Category.assoc, Iso.hom_inv_id_assoc, Iso.cancel_iso_hom_left]
    monoidal
  comp_act_right _ _ := by
    change (𝟙_ C ◁ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]
  comp_act_left _ _ := by
    change (𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    simp only [whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

namespace ComType

variable (X : Type u)

/-- The coordinates of `X^(n)` in `(Type, ×)`: the `n` factors of a point.
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
def powToFun : ∀ n, rightTensorPow X n → (Fin n → X)
  | 0, _ => Fin.elim0
  | 1, x => fun _ => x
  | n + 2, p => Fin.cons (p : X × rightTensorPow X (n + 1)).1 (powToFun (n + 1) p.2)

/-- The point of `X^(n)` with given coordinates.
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
def powOfFun : ∀ n, (Fin n → X) → rightTensorPow X n
  | 0, _ => PUnit.unit
  | 1, f => f 0
  | n + 2, f => ((f 0, powOfFun (n + 1) (Fin.tail f)) : X × rightTensorPow X (n + 1))

/-- `powOfFun` is a left inverse of `powToFun`.
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
theorem powOfFun_powToFun : ∀ n (p : rightTensorPow X n), powOfFun X n (powToFun X n p) = p
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, p => by
    change ((p : X × rightTensorPow X (n + 1)).1,
      powOfFun X (n + 1) (Fin.tail (α := fun _ => X) (Fin.cons p.1 (powToFun X (n + 1) p.2)))) = p
    rw [Fin.tail_cons, powOfFun_powToFun]
    rfl

/-- `powOfFun` is a right inverse of `powToFun`.
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
theorem powToFun_powOfFun : ∀ n (f : Fin n → X), powToFun X n (powOfFun X n f) = f
  | 0, _ => funext fun i => i.elim0
  | 1, f => funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  | n + 2, f => by
    change Fin.cons (f 0) (powToFun X (n + 1) (powOfFun X (n + 1) (Fin.tail f))) = f
    rw [powToFun_powOfFun, Fin.cons_self_tail]

/-- The factor swap at `i, i + 1` permutes the coordinates by the transposition.
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
theorem powToFun_swap : ∀ (n i : ℕ) (h : i + 1 < n) (p : rightTensorPow X n),
    powToFun X n (rightTensorPowSwap X n i h p) =
      powToFun X n p ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩
  | 0, _, h, _ => absurd h (by omega)
  | 1, _, h, _ => absurd h (by omega)
  | 2, 0, _, p => by
    funext j
    fin_cases j <;> rfl
  | n + 3, 0, _, p => by
    funext j
    change Fin.cons (α := fun _ => X) p.2.1 (Fin.cons p.1 (powToFun X (n + 1) p.2.2)) j =
      Fin.cons (α := fun _ => X) p.1 (Fin.cons p.2.1 (powToFun X (n + 1) p.2.2))
        (Equiv.swap 0 (Fin.succ 0) j)
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun m => ?_) k) j
    · rw [Equiv.swap_apply_left]; rfl
    · rw [Equiv.swap_apply_right]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))]
      rfl
  | 2, _ + 1, h, _ => absurd h (by omega)
  | n + 3, i + 1, h, p => by
    funext j
    change Fin.cons (α := fun _ => X) p.1
        (powToFun X (n + 2) (rightTensorPowSwap X (n + 2) i (by omega) p.2)) j =
      Fin.cons (α := fun _ => X) p.1 (powToFun X (n + 2) p.2)
        (Equiv.swap (Fin.succ ⟨i, by omega⟩) (Fin.succ ⟨i + 1, by omega⟩) j)
    rw [powToFun_swap]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      rfl
    · rw [(Fin.succ_injective _).swap_apply]
      rfl

/-- `Σₙ` permuting the factors of `X^(n)`: `σ` moves the factor at `j` to `σ j`.
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
def powAction (n : ℕ) : TensorPowPermAction X n where
  act :=
    { toFun σ := ((⟨powToFun X n, powOfFun X n, powOfFun_powToFun X n,
        powToFun_powOfFun X n⟩ : rightTensorPow X n ≃ (Fin n → X)).trans
        ((σ.arrowCongr (Equiv.refl X)).trans
        (⟨powOfFun X n, powToFun X n, powToFun_powOfFun X n, powOfFun_powToFun X n⟩ :
          (Fin n → X) ≃ rightTensorPow X n))).toIso
      map_one' := Iso.ext (by ext p; exact powOfFun_powToFun X n p)
      map_mul' σ τ := Iso.ext (by
        ext p
        change powOfFun X n (powToFun X n p ∘ (σ * τ).symm) =
          powOfFun X n (powToFun X n (powOfFun X n (powToFun X n p ∘ τ.symm)) ∘ σ.symm)
        rw [powToFun_powOfFun]
        rfl) }
  act_swap i h := by
    ext p
    change powOfFun X n (powToFun X n p ∘ (Equiv.swap _ _).symm) = _
    rw [Equiv.symm_swap, ← powToFun_swap, powOfFun_powToFun]
    rfl

variable {X}

/-- A bijection of positions carrying one list onto a permutation of it.
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
theorem exists_finEquiv_of_perm {l l' : List X} (h : l.Perm l') :
    ∃ e : Fin l.length ≃ Fin l'.length, ∀ i, l'.get (e i) = l.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv _).trans (e.optionCongr.trans (finSuccEquiv _).symm), fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [List.length_cons, Equiv.trans_apply, finSuccEquiv_zero, Equiv.optionCongr_apply,
        Option.map_none, finSuccEquiv_symm_none, List.get_eq_getElem, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, List.getElem_cons_zero]
    · simpa only [List.length_cons, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some, List.get_eq_getElem, Fin.val_succ,
        List.getElem_cons_succ] using he k
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) i
    · rfl
    · rfl
    · change (x :: y :: l).get (Equiv.swap (0 : Fin (l.length + 2)) (Fin.succ 0) j.succ.succ) = _
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₂ _).trans (he₁ i)⟩

end ComType

open ComType in
/-- Test, `Com` half, transcribed to `(Type, ×)`: for EVERY monad structure `T` of the
commutative operad `Com` (`Com(n) = 𝟙`), the free `Com`-algebra on `X` is the free commutative
monoid `Multiset X` (`Com[X] = PX`): maps both ways from the universal properties of `T X` and
of `Multiset X` (lists up to permutation). Catches a free functor on the wrong carrier, or an
`O[X]` without the universal property of `⋁ₖ X^(k)/Σₖ`. (The `Ass` half needs `Ass` as a
`MonoidalOperad`, which is not declared.)
Catalogue: ht-con-free-algebra-over-an-operad-2. -/
theorem comm_free_obj [∀ X : Type u, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    (T : (commOperad (Type u)).MonadStructure) (X : Type u) :
    Nonempty ((T.free.obj X).A ≅ Multiset X) := by
  have hp : ∀ k, T.powAction X k = powAction X k := fun _ => tensorPowPermAction_eq _ _
  let pt : ∀ n, (Fin n → X) → T.toMonad.obj X := fun n x =>
    T.ι n X ((PUnit.unit, powOfFun X n x) : PUnit.{u + 1} × rightTensorPow X n)
  have pt_perm : ∀ {n n'} (hn : n = n') (x : Fin n → X) (y : Fin n' → X)
      (e : Fin n ≃ Fin n'), (∀ i, y (e i) = x i) → pt n x = pt n' y := by
    intro n n' hn x y e he
    subst hn
    obtain rfl : x = y ∘ e := funext fun i => (he i).symm
    have := ConcreteCategory.congr_hom (C := Type u) (T.ι_invariant n X e.symm)
      ((PUnit.unit, powOfFun X n y) : PUnit.{u + 1} × rightTensorPow X n)
    refine Eq.trans ?_ this
    rw [hp]
    change _ = T.ι n X ((PUnit.unit, powOfFun X n (powToFun X n (powOfFun X n y) ∘
      e.symm.symm)) : PUnit.{u + 1} × rightTensorPow X n)
    rw [powToFun_powOfFun]
    rfl
  let h : Multiset X ⟶ T.toMonad.obj X :=
    ↾(Quot.lift (fun l : List X => pt l.length l.get) fun l l' hl => by
      obtain ⟨e, he⟩ := exists_finEquiv_of_perm hl
      exact pt_perm hl.length_eq _ _ e he)
  obtain ⟨g, hg, -⟩ := T.existsUnique_desc X (Multiset X)
    (fun k => ↾fun p => ((List.ofFn (powToFun X k p.2) : List X) : Multiset X))
    (fun k σ => by
      rw [hp]
      ext p
      change ((List.ofFn (powToFun X k (powOfFun X k (powToFun X k p.2 ∘ σ.symm))) : List X) :
        Multiset X) = (List.ofFn (powToFun X k p.2) : Multiset X)
      rw [powToFun_powOfFun]
      exact Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm _ _))
  refine ⟨⟨g, h, ?_, ?_⟩⟩
  · obtain ⟨_, -, hu⟩ := T.existsUnique_desc X _ (fun k => T.ι k X) (T.ι_invariant · X)
    refine (hu (g ≫ h) fun k => ?_).trans (hu (𝟙 _) fun k => Category.comp_id _).symm
    ext p
    have hgk : g (T.ι k X p) = ((List.ofFn (powToFun X k p.2) : List X) : Multiset X) :=
      ConcreteCategory.congr_hom (C := Type u) (hg k) p
    change h (g (T.ι k X p)) = T.ι k X p
    rw [hgk]
    change pt _ (List.ofFn (powToFun X k p.2)).get = T.ι k X p
    refine (pt_perm (List.length_ofFn (f := powToFun X k p.2)) _ (powToFun X k p.2)
      (finCongr (List.length_ofFn (f := powToFun X k p.2))) fun i => ?_).trans ?_
    · exact (List.get_ofFn _ _).symm
    · change T.ι k X ((PUnit.unit, powOfFun X k (powToFun X k p.2)) :
        PUnit.{u + 1} × rightTensorPow X k) = T.ι k X p
      rw [powOfFun_powToFun]
      rfl
  · ext s
    induction s using Quot.ind with | mk l => ?_
    have hgk := ConcreteCategory.congr_hom (C := Type u) (hg l.length)
      ((PUnit.unit, powOfFun X l.length l.get) : PUnit.{u + 1} × rightTensorPow X l.length)
    refine hgk.trans ?_
    change ((List.ofFn (powToFun X l.length (powOfFun X l.length l.get)) : List X) :
      Multiset X) = Quot.mk _ l
    rw [powToFun_powOfFun, List.ofFn_get]
    rfl

variable (C) in
/-- Test (stated, not proved), transcribed to the module's generality: for every monad
structure `T` of the commutative operad `Com` in `C`, `Com`-algebras are the commutative monoid
objects of `C` (for `C = Sp^Σ`: commutative symmetric ring spectra). A proof needs the iterated
multiplications `A^(k) → A` of a commutative monoid to be `Σₖ`-invariant for `powAction`, and
`m` on all generators of `O[O[A]]`, not only those with `O[A]` in slot `0`.
Catalogue: ht-def-algebra-over-a-monad-3. -/
def CommAlgebraEquivTest [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] : Prop :=
  ∀ T : (commOperad C).MonadStructure, Nonempty (T.Algebra ≌ CommMon C)

end Comm

end CategoryTheory.MonoidalOperad

noncomputable section

namespace CategoryTheory.MonoidalOperad

namespace ComPrep

open ComType

section Lists

variable {X : Type u}

/-- The list of factors of a point of `X^(n)` in `(Type, ×)`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def powList {n : ℕ} (p : rightTensorPow X n) : List X := List.ofFn (powToFun X n p)

/-- The factors of the point with coordinates `x` are `List.ofFn x`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem powList_powOfFun {n : ℕ} (x : Fin n → X) : powList (powOfFun X n x) = List.ofFn x := by
  rw [powList, powToFun_powOfFun]

/-- The factors are unchanged by a cast `X^(a) = X^(b)`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem powList_cast {a b : ℕ} (h : a = b) (p : rightTensorPow X a) :
    powList (eqToHom (congrArg (rightTensorPow X) h) p) = powList p := by
  subst h
  rfl

/-- The join of `{A} + L` is the join of the singletons of `A` and of `L`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem join_cons_coe (A : List X) (L : List (Multiset X)) :
    ((((A : Multiset X) :: L : List (Multiset X)) : Multiset (Multiset X)).bind fun a => a) =
      (((A.map singleton ++ L : List (Multiset X))) : Multiset (Multiset X)).bind fun a => a := by
  rw [← Multiset.cons_coe, Multiset.cons_bind, ← Multiset.coe_add, Multiset.add_bind,
    ← Multiset.map_coe, Multiset.bind_map, Multiset.bind_singleton, Multiset.map_id']

/-- The coordinates of `f^(n)(p)` are `f` applied to those of `p`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem powToFun_map {Y : Type u} (f : X ⟶ Y) : ∀ n (p : rightTensorPow X n),
    powToFun Y n (rightTensorPowMap f n p) = f ∘ powToFun X n p
  | 0, _ => funext fun i => i.elim0
  | 1, _ => rfl
  | n + 2, p => by
    funext j
    change Fin.cons (α := fun _ => Y) (f p.1)
        (powToFun Y (n + 1) (rightTensorPowMap f (n + 1) p.2)) j =
      f (Fin.cons (α := fun _ => X) p.1 (powToFun X (n + 1) p.2) j)
    rw [powToFun_map]
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

/-- The factors of `f^(n)(p)` are the images of those of `p`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem powList_map {Y : Type u} (f : X ⟶ Y) (n : ℕ) (p : rightTensorPow X n) :
    powList (rightTensorPowMap f n p) = (powList p).map f := by
  rw [powList, powToFun_map, powList, List.map_ofFn]

/-- `X ⊗ X^(m) ≅ X^(m+1)` puts the new factor first.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem powList_cons (m : ℕ) (a : X) (z : rightTensorPow X m) :
    powList ((rightTensorPowCons X m).hom ((a, z) : X × rightTensorPow X m)) =
      a :: powList z := by
  rcases m with _ | m
  · rfl
  · change List.ofFn (Fin.cons (α := fun _ => X) a (powToFun X (m + 1) z)) = _
    rw [List.ofFn_succ]
    rfl

/-- Concatenation `X^(a) ⊗ X^(b) ≅ X^(a+b)` concatenates the factors.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem powList_add : ∀ (a b : ℕ) (u : rightTensorPow X a) (v : rightTensorPow X b),
    powList ((rightTensorPowAdd X a b).hom ((u, v) : rightTensorPow X a × rightTensorPow X b)) =
      powList u ++ powList v
  | 0, b, u, v => by
    change powList (eqToHom (congrArg (rightTensorPow X) (Nat.zero_add b).symm)
      ((λ_ (rightTensorPow X b)).hom (u, v))) = _
    rw [powList_cast (Nat.zero_add b).symm]
    rfl
  | 1, b, u, v => by
    change powList (eqToHom (congrArg (rightTensorPow X) (Nat.add_comm b 1))
      ((rightTensorPowCons X b).hom (u, v))) = _
    rw [powList_cast (Nat.add_comm b 1)]
    erw [powList_cons]
    rfl
  | a + 2, b, u, v => by
    change powList (eqToHom (congrArg (rightTensorPow X)
        (show a + 1 + b + 1 = a + 2 + b by omega))
      ((rightTensorPowCons X (a + 1 + b)).hom
      (u.1, (rightTensorPowAdd X (a + 1) b).hom (u.2, v)))) = _
    rw [powList_cast (show a + 1 + b + 1 = a + 2 + b by omega), powList_cons, powList_add]
    change _ = List.ofFn (Fin.cons (α := fun _ => X) u.1 (powToFun X (a + 1) u.2)) ++ _
    rw [List.ofFn_succ]
    rfl

end Lists

/-- The free commutative monoid monad `X ↦ Multiset X` on `Type`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def multisetMonad : Monad (Type u) := ofTypeMonad Multiset

/-- The summand inclusions `Com(k) × X^k → Multiset X`, `(x₁, …, xₖ) ↦ {x₁, …, xₖ}`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def multisetι (k : ℕ) (X : Type u) :
    (commOperad (Type u)).ops k ⊗ rightTensorPow X k ⟶ multisetMonad.obj X :=
  ↾fun p => ((powList p.2 : List X) : Multiset X)

/-- The value of a `Σₖ`-invariant family `f` on the tuple `x`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def descAt {X Y : Type u}
    (f : ∀ k, (commOperad (Type u)).ops k ⊗ rightTensorPow X k ⟶ Y) (n : ℕ) (x : Fin n → X) :
    Y :=
  f n ((PUnit.unit, powOfFun X n x) : PUnit.{u + 1} × rightTensorPow X n)

/-- A `Σₖ`-invariant family takes the same value on tuples that are permutations of each other.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem descAt_perm {X Y : Type u}
    (f : ∀ k, (commOperad (Type u)).ops k ⊗ rightTensorPow X k ⟶ Y)
    (hf : ∀ k σ, (((commOperad (Type u)).act k σ).hom ⊗ₘ
      ((ComType.powAction X k).act σ).hom) ≫ f k = f k)
    {n n' : ℕ} (h : n = n') (x : Fin n → X) (y : Fin n' → X) (e : Fin n ≃ Fin n')
    (he : ∀ i, y (e i) = x i) : descAt f n x = descAt f n' y := by
  subst h
  have hx : x = y ∘ e := funext fun i => (he i).symm
  subst hx
  have := ConcreteCategory.congr_hom (C := Type u) (hf n e.symm)
    ((PUnit.unit, powOfFun X n y) : PUnit.{u + 1} × rightTensorPow X n)
  refine Eq.trans ?_ this
  change _ = f n ((PUnit.unit, powOfFun X n (powToFun X n (powOfFun X n y) ∘ e.symm.symm)) :
    PUnit.{u + 1} × rightTensorPow X n)
  rw [powToFun_powOfFun]
  rfl

/-- `O[-]` of the commutative operad in `(Type, ×)`: `Com[X] = ⊔ₖ X^k/Σₖ = Multiset X`, the free
commutative monoid monad, with `ιₖ(x₁, …, xₖ) = {x₁, …, xₖ}`, `η x = {x}` and `m` the join.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def commMonadStructure : (commOperad (Type u)).MonadStructure where
  toMonad := multisetMonad
  powAction := ComType.powAction
  ι := multisetι
  ι_naturality k X Y f := by
    ext p
    change ((powList (rightTensorPowMap f k p.2) : List Y) : Multiset Y) =
      Multiset.map f (powList p.2 : Multiset X)
    rw [powList_map, Multiset.map_coe]
  ι_invariant k X σ := by
    ext p
    change ((powList (powOfFun X k (powToFun X k p.2 ∘ σ.symm)) : List X) : Multiset X) =
      (powList p.2 : Multiset X)
    rw [powList_powOfFun, powList]
    exact Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm _ _)
  existsUnique_desc X Y f hf := by
    refine ⟨↾(Quot.lift (fun l : List X => descAt f l.length l.get) (fun l l' h => ?_)),
      fun k => ?_, fun g hg => ?_⟩
    · obtain ⟨e, he⟩ := exists_finEquiv_of_perm h
      exact descAt_perm f hf (List.Perm.length_eq h) _ _ e he
    · ext p
      change descAt f (powList p.2).length (powList p.2).get = f k p
      refine (descAt_perm f hf (List.length_ofFn (f := powToFun X k p.2)) _ (powToFun X k p.2)
        (finCongr (List.length_ofFn (f := powToFun X k p.2))) fun i => ?_).trans ?_
      · exact (List.get_ofFn _ _).symm
      · change f k ((PUnit.unit, powOfFun X k (powToFun X k p.2)) :
          PUnit.{u + 1} × rightTensorPow X k) = f k p
        rw [powOfFun_powToFun]
        rfl
    · ext s
      induction s using Quot.ind with | mk l => ?_
      have := ConcreteCategory.congr_hom (C := Type u) (hg l.length)
        ((PUnit.unit, powOfFun X l.length l.get) : PUnit.{u + 1} × rightTensorPow X l.length)
      refine Eq.trans ?_ this
      change g (Quot.mk _ l) = g ((powList (powOfFun X l.length l.get) : List X) : Multiset X)
      rw [powList_powOfFun, List.ofFn_get]
      rfl
  η_app X := by
    ext x
    rfl
  μ_slot X m n := by
    ext ⟨c, ⟨⟨d, y⟩, z⟩⟩
    change joinM ((powList ((rightTensorPowCons (Multiset X) m).hom
        (((powList y : List X) : Multiset X), z)) : List (Multiset X)) : Multiset (Multiset X)) =
      joinM ((powList ((rightTensorPowAdd (Multiset X) n m).hom
        (rightTensorPowMap (↾(pure : X → Multiset X)) n y, z)) : List (Multiset X)) :
          Multiset (Multiset X))
    erw [powList_cons, powList_add, powList_map]
    simp only [joinM, Multiset.bind_def, id_eq]
    exact join_cons_coe _ _

variable (G : Type) [Group G]

/-- `X ↦ X` with the trivial `G`-action, as a functor into `G`-objects of `Type`.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def trivFunctor : Type u ⥤ Action (Type u) G where
  obj X := Action.trivial G X
  map f := ⟨f, fun _ => rfl⟩

/-- `Com_n[-] = Multiset` with the trivial `Σₙ`-action and right action of `Com[-]` the join.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def commRightModule (n : ℕ) :
    (multisetMonad.{u}).RightModule (Action (Type u) (Equiv.Perm (Fin n))) where
  F := (multisetMonad.{u} : Type u ⥤ Type u) ⋙ trivFunctor (Equiv.Perm (Fin n))
  act :=
    { app X := ⟨multisetMonad.μ.app X, fun _ => rfl⟩
      naturality _ _ f := Action.Hom.ext (multisetMonad.μ.naturality f) }
  unit X := Action.Hom.ext (multisetMonad.right_unit X)
  assoc X := Action.Hom.ext (multisetMonad.assoc X)

/-- `O_n[-]` of the commutative operad in `(Type, ×)`: `Com_n[X] = ⊔ₖ X^k/Σₖ = Multiset X`, with
the trivial `Σₙ`-action, `ιₖ(x₁, …, xₖ) = {x₁, …, xₖ}` and the right action of `Com[-]` the
join.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def commModuleFunctor (n : ℕ) : (commMonadStructure.{u}).ModuleFunctor n where
  toRightModule := commRightModule n
  ι k X := multisetι k X
  ι_naturality k X Y f := commMonadStructure.ι_naturality k f
  ι_invariant k X σ := commMonadStructure.ι_invariant k X σ
  ι_equivariant k X τ := rfl
  existsUnique_desc X Y f hf _ := by
    obtain ⟨g, hg, hu⟩ := commMonadStructure.existsUnique_desc X Y.V f hf
    have hgτ : ∀ τ, g ≫ Y.ρ τ = g := fun τ => hu _ fun k => by
      rw [← Category.assoc, hg k]
      have := (‹∀ k τ, _› : ∀ k τ, _) k τ
      exact this.symm
    refine ⟨⟨g, fun τ => (hgτ τ).symm⟩, hg, fun g' hg' => Action.Hom.ext (hu g'.hom hg')⟩
  act_slot X m j := by
    ext ⟨c, ⟨⟨d, y⟩, z⟩⟩
    change joinM ((powList ((rightTensorPowCons (Multiset X) m).hom
        (((powList y : List X) : Multiset X), z)) : List (Multiset X)) : Multiset (Multiset X)) =
      joinM ((powList ((rightTensorPowAdd (Multiset X) j m).hom
        (rightTensorPowMap (↾(pure : X → Multiset X)) j y, z)) : List (Multiset X)) :
          Multiset (Multiset X))
    erw [powList_cons, powList_add, powList_map]
    simp only [joinM, Multiset.bind_def, id_eq]
    exact join_cons_coe _ _

end ComPrep

/-- Inhabitant of `MonoidalOperad`: the commutative operad of abelian groups, `Com(n) = ℤ` in
`(ModuleCat ℤ, ⊗)`, compositions `ℤ ⊗ ℤ ≅ ℤ`; its algebras are the commutative rings.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def comOpZ_prepWitness : MonoidalOperad (ModuleCat.{0} ℤ) := commOperad _

/-- Inhabitant of `MonadStructure`: the monad `Com[X] = ⊔ₖ X^k/Σₖ = Multiset X` of the
commutative operad in `(Type, ×)`, the free commutative monoid monad.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def comMonad_prepWitness : (commOperad Type).MonadStructure := ComPrep.commMonadStructure

/-- Inhabitant of `ModuleFunctor`: `Com_2[X] = ⊔ₖ X^k/Σₖ = Multiset X` with the trivial
`Σ₂`-action, a right `Com[-]`-module under the join.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
def comModTwo_prepWitness : (ComPrep.commMonadStructure.{0}).ModuleFunctor 2 :=
  ComPrep.commModuleFunctor 2

/-- The inputs of `a ∘₁ b`, `a` ternary and `b` binary, in blocks: input `0` of the composite is
input `0` of `a` (block `0`), inputs `1, 2` are those of `b` in their order (block `1`), input
`3` is input `2` of `a` (block `2`). Catches a `slotEquiv` numbering the inputs of a composite
in another order (e.g. from the right), which changes `innerPerm`, `blockPerm` and so the
equivariance laws of an operad, hence which `O` the monad `O[-]` is built from.
Catalogue: ht-con-monad-triple-associated-to-an-operad. -/
theorem slotEquiv_one_two :
    (List.finRange (2 + 2)).map (fun k => ((slotEquiv (m := 2) (1 : Fin 3) 2 k).1.val,
      ((slotEquiv (m := 2) (1 : Fin 3) 2 k).2 : ℕ))) = [(0, 0), (1, 0), (1, 1), (2, 0)] := by
  decide

end CategoryTheory.MonoidalOperad

end


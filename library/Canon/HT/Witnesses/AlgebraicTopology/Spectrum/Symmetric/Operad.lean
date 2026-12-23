import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.Functor

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad

universe v u

section Comm

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The commutative operad `Com`: `Com(n) = 𝟙` for every `n`, trivial actions, unit the
identity, partial compositions the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
def commOperad : MonoidalOperad C where
  ops _ := 𝟙_ C
  act _ := 1
  unit := 𝟙 _
  comp _ := (λ_ (𝟙_ C)).hom
  comp_unit_left _ := by simp
  comp_unit_right _ _ := by simp [unitors_equal]
  comp_assoc _ _ := by simp; monoidal
  comp_comm _ _ _ := by simp [unitors_equal]; monoidal
  comp_act_right _ _ := by
    change (𝟙_ C ◁ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    simp
  comp_act_left _ _ := by
    change (𝟙 (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    simp

end Comm

/-- The commutative operad of abelian groups (`ℤ`-modules), `Com(n) = ℤ`; its algebras are the
commutative rings. -/
def commOperadZ : MonoidalOperad (ModuleCat.{0} ℤ) := commOperad _

section Types

variable (X : Type u)

/-- The coordinates of `X^(n)` in `(Type, ×)`: the `n` factors of a point. -/
def powToFun : ∀ n, rightTensorPow X n → (Fin n → X)
  | 0, _ => Fin.elim0
  | 1, x => fun _ => x
  | n + 2, p => Fin.cons (p : X × rightTensorPow X (n + 1)).1 (powToFun (n + 1) p.2)

/-- The point of `X^(n)` with given coordinates. -/
def powOfFun : ∀ n, (Fin n → X) → rightTensorPow X n
  | 0, _ => PUnit.unit
  | 1, f => f 0
  | n + 2, f => ((f 0, powOfFun (n + 1) (Fin.tail f)) : X × rightTensorPow X (n + 1))

theorem powOfFun_powToFun : ∀ n (p : rightTensorPow X n), powOfFun X n (powToFun X n p) = p
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, p => by
    change ((p : X × rightTensorPow X (n + 1)).1,
      powOfFun X (n + 1) (Fin.tail (α := fun _ => X) (Fin.cons p.1 (powToFun X (n + 1) p.2)))) = p
    rw [Fin.tail_cons, powOfFun_powToFun]
    rfl

theorem powToFun_powOfFun : ∀ n (f : Fin n → X), powToFun X n (powOfFun X n f) = f
  | 0, _ => funext fun i => i.elim0
  | 1, f => funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  | n + 2, f => by
    change Fin.cons (f 0) (powToFun X (n + 1) (powOfFun X (n + 1) (Fin.tail f))) = f
    rw [powToFun_powOfFun, Fin.cons_self_tail]

/-- `X^(n) ≃ (Fin n → X)` in `(Type, ×)`. -/
def powEquiv (n : ℕ) : rightTensorPow X n ≃ (Fin n → X) :=
  ⟨powToFun X n, powOfFun X n, powOfFun_powToFun X n, powToFun_powOfFun X n⟩

/-- `Σₙ` permuting the factors of `X^(n)`: `σ` moves the factor at `j` to `σ j`. -/
def powAct (n : ℕ) : Equiv.Perm (Fin n) →* Aut (rightTensorPow X n) where
  toFun σ := ((powEquiv X n).trans ((σ.arrowCongr (Equiv.refl X)).trans
    (powEquiv X n).symm)).toIso
  map_one' := Iso.ext (by ext p; exact powOfFun_powToFun X n p)
  map_mul' σ τ := Iso.ext (by
    ext p
    change powOfFun X n (powToFun X n p ∘ (σ * τ).symm) =
      powOfFun X n (powToFun X n (powOfFun X n (powToFun X n p ∘ τ.symm)) ∘ σ.symm)
    rw [powToFun_powOfFun]
    rfl)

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

/-- The permutation action of `Σₙ` on `X^(n)` in `(Type, ×)`. -/
def powAction (n : ℕ) : TensorPowPermAction X n where
  act := powAct X n
  act_swap i h := by
    ext p
    change powOfFun X n (powToFun X n p ∘ (Equiv.swap _ _).symm) = _
    rw [Equiv.symm_swap, ← powToFun_swap, powOfFun_powToFun]
    rfl

variable {X}

/-- The list of factors of a point of `X^(n)`. -/
def powList {n : ℕ} (p : rightTensorPow X n) : List X := List.ofFn (powToFun X n p)

theorem powList_powOfFun {n : ℕ} (x : Fin n → X) : powList (powOfFun X n x) = List.ofFn x := by
  rw [powList, powToFun_powOfFun]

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

theorem powList_map {Y : Type u} (f : X ⟶ Y) (n : ℕ) (p : rightTensorPow X n) :
    powList (rightTensorPowMap f n p) = (powList p).map f := by
  rw [powList, powToFun_map, powList, List.map_ofFn]

theorem powList_cast {a b : ℕ} (h : a = b) (p : rightTensorPow X a) :
    powList (eqToHom (congrArg (rightTensorPow X) h) p) = powList p := by
  subst h
  rfl

theorem powList_cons (m : ℕ) (a : X) (z : rightTensorPow X m) :
    powList ((rightTensorPowCons X m).hom ((a, z) : X × rightTensorPow X m)) = a :: powList z := by
  rcases m with _ | m
  · rfl
  · change List.ofFn (Fin.cons (α := fun _ => X) a (powToFun X (m + 1) z)) = _
    rw [List.ofFn_succ]
    rfl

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
    change powList (eqToHom (congrArg (rightTensorPow X) (show a + 1 + b + 1 = a + 2 + b by omega))
      ((rightTensorPowCons X (a + 1 + b)).hom
      (u.1, (rightTensorPowAdd X (a + 1) b).hom (u.2, v)))) = _
    rw [powList_cast (show a + 1 + b + 1 = a + 2 + b by omega), powList_cons, powList_add]
    change _ = List.ofFn (Fin.cons (α := fun _ => X) u.1 (powToFun X (a + 1) u.2)) ++ _
    rw [List.ofFn_succ]
    rfl

/-- A bijection of positions carrying one list onto another. -/
theorem List.Perm.exists_finEquiv {l l' : List X} (h : l.Perm l') :
    ∃ e : Fin l.length ≃ Fin l'.length, ∀ i, l'.get (e i) = l.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv _).trans (e.optionCongr.trans (finSuccEquiv _).symm), fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simpa using he k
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

end Types

section Multiset

/-- The free commutative monoid monad `X ↦ Multiset X` on `Type`. -/
def multisetMonad : Monad (Type u) := ofTypeMonad Multiset

/-- The summand inclusions `Com(k) × X^k → Multiset X`, `(x₁, …, xₖ) ↦ {x₁, …, xₖ}`. -/
def multisetι (k : ℕ) (X : Type u) :
    (commOperad (Type u)).ops k ⊗ rightTensorPow X k ⟶ multisetMonad.obj X :=
  ↾fun p => ((powList p.2 : List X) : Multiset X)

/-- The value of a `Σₖ`-invariant family `f` on the tuple `x`. -/
def descAt {X Y : Type u}
    (f : ∀ k, (commOperad (Type u)).ops k ⊗ rightTensorPow X k ⟶ Y) (n : ℕ) (x : Fin n → X) : Y :=
  f n ((PUnit.unit, powOfFun X n x) : PUnit.{u + 1} × rightTensorPow X n)

theorem descAt_perm {X Y : Type u}
    (f : ∀ k, (commOperad (Type u)).ops k ⊗ rightTensorPow X k ⟶ Y)
    (hf : ∀ k σ, (((commOperad (Type u)).act k σ).hom ⊗ₘ ((powAction X k).act σ).hom) ≫ f k = f k)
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

theorem join_aux {X : Type u} (A : List X) (L : List (Multiset X)) :
    ((((A : Multiset X) :: L : List (Multiset X)) : Multiset (Multiset X)).bind fun a => a) =
      (((A.map singleton ++ L : List (Multiset X))) : Multiset (Multiset X)).bind fun a => a := by
  rw [← Multiset.cons_coe, Multiset.cons_bind, ← Multiset.coe_add, Multiset.add_bind,
    ← Multiset.map_coe, Multiset.bind_map, Multiset.bind_singleton, Multiset.map_id']

/-- `O[-]` of the commutative operad in `(Type, ×)`: `Com[X] = ⊔ₖ X^k/Σₖ = Multiset X`, the free
commutative monoid monad, with `ιₖ(x₁, …, xₖ) = {x₁, …, xₖ}`, `η x = {x}` and `m` the join. -/
def commMonadStructure : (commOperad (Type u)).MonadStructure where
  toMonad := multisetMonad
  powAction := powAction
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
    · obtain ⟨e, he⟩ := List.Perm.exists_finEquiv h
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
    exact join_aux _ _

end Multiset

section ModuleFunctor

variable (G : Type) [Group G]

/-- `X ↦ X` with the trivial `G`-action, as a functor into `G`-objects of `Type`. -/
def trivFunctor : Type u ⥤ Action (Type u) G where
  obj X := Action.trivial G X
  map f := ⟨f, fun _ => rfl⟩

/-- `Com_n[-] = Multiset` with the trivial `Σₙ`-action and right action of `Com[-]` the join. -/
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
join. -/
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
    exact join_aux _ _

end ModuleFunctor

/-- The monad `Com[X] = ⊔ₖ X^k/Σₖ = Multiset X` of the commutative operad in `(Type, ×)`. -/
def commMonadStructureType : (commOperad Type).MonadStructure := commMonadStructure

/-- `Com_2[X] = ⊔ₖ X^k/Σₖ = Multiset X` with the trivial `Σ₂`-action, as a right
`Com[-]`-module. -/
def commModuleFunctorTwo : (commMonadStructure.{0}).ModuleFunctor 2 := commModuleFunctor 2

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad

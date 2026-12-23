import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure
import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure.Sanity
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Multiset.Functor

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure

section Types

variable (X : Type)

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

end Types

section Cube

/-- The coordinates of a mixed tensor `c₀ ⊗ (c₁ ⊗ ⋯)` in `(Type, ×)`. -/
def piToFun : ∀ (n : ℕ) (c : Fin n → Type), (piTensor n).obj c → ∀ j, c j
  | 0, _, _ => fun j => j.elim0
  | 1, c, x => fun j => Fin.cases (motive := c) x (fun k => k.elim0) j
  | n + 2, c, p => Fin.cons (α := c) (p : c 0 × (piTensor (n + 1)).obj (fun j => c j.succ)).1
      (piToFun (n + 1) (fun j => c j.succ) p.2)

/-- The point of a mixed tensor `c₀ ⊗ (c₁ ⊗ ⋯)` in `(Type, ×)` with given coordinates. -/
def piOfFun : ∀ (n : ℕ) (c : Fin n → Type), (∀ j, c j) → (piTensor n).obj c
  | 0, _, _ => PUnit.unit
  | 1, _, x => x 0
  | n + 2, c, x => ((x 0, piOfFun (n + 1) (fun j => c j.succ) (fun j => x j.succ)) :
      c 0 × (piTensor (n + 1)).obj (fun j => c j.succ))

theorem piOfFun_piToFun : ∀ n c (p : (piTensor n).obj c), piOfFun n c (piToFun n c p) = p
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n + 2, c, p => by
    change (((p : c 0 × (piTensor (n + 1)).obj (fun j => c j.succ)).1,
      piOfFun (n + 1) _ (piToFun (n + 1) (fun j => c j.succ) p.2)) :
        c 0 × (piTensor (n + 1)).obj (fun j => c j.succ)) = p
    rw [piOfFun_piToFun]
    rfl

theorem piToFun_piOfFun : ∀ n c (x : ∀ j, c j), piToFun n c (piOfFun n c x) = x
  | 0, _, _ => funext fun j => j.elim0
  | 1, _, x => funext fun j => by obtain rfl := Fin.fin_one_eq_zero j; rfl
  | n + 2, c, x => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      change piToFun (n + 1) (fun j => c j.succ) (piOfFun (n + 1) _ fun j => x j.succ) k = _
      rw [piToFun_piOfFun]

theorem piToFun_map : ∀ n {c c' : Fin n → Type} (φ : c ⟶ c') (p : (piTensor n).obj c) j,
    piToFun n c' ((piTensor n).map φ p) j = φ j (piToFun n c p j)
  | 0, _, _, _, _, j => j.elim0
  | 1, _, _, _, _, j => by obtain rfl := Fin.fin_one_eq_zero j; rfl
  | n + 2, c, c', φ, p, j => by
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      exact piToFun_map (n + 1) (c := fun j => c j.succ) (c' := fun j => c' j.succ)
        (fun j => φ j.succ) (p : c 0 × (piTensor (n + 1)).obj (fun j => c j.succ)).2 k

/-- Two points of a mixed tensor with the same coordinates are equal. -/
theorem piTensor_ext {n : ℕ} {c : Fin n → Type} {p q : (piTensor n).obj c}
    (h : ∀ j, HEq (piToFun n c p j) (piToFun n c q j)) : p = q := by
  rw [← piOfFun_piToFun n c p, ← piOfFun_piToFun n c q]
  exact congrArg _ (funext fun j => eq_of_heq (h j))

theorem piToFun_heq {n : ℕ} {c : Fin n → Type} (p : (piTensor n).obj c) {j k : Fin n}
    (h : j = k) : HEq (piToFun n c p j) (piToFun n c p k) := by
  subst h
  rfl

theorem eqToHom_heq {A B : Type} (h : A = B) (x : A) : HEq (eqToHom h x) x := by
  subst h
  rfl

/-- A map of mixed tensors acting by casts keeps the coordinates. -/
theorem piToFun_map_heq {n : ℕ} {c c' : Fin n → Type} (φ : c ⟶ c')
    (hφ : ∀ j x, HEq (φ j x) x) (q : (piTensor n).obj c) (k : Fin n) :
    HEq (piToFun n c' ((piTensor n).map φ q) k) (piToFun n c q k) :=
  (heq_of_eq (piToFun_map n φ q k)).trans (hφ k _)

/-- `piTensorSwap` in `(Type, ×)` swaps the coordinates `i, i+1`. -/
theorem piToFun_swap : ∀ (n i : ℕ) (h : i + 1 < n) (c : Fin n → Type) (p : (piTensor n).obj c)
    (j : Fin n), HEq (piToFun n _ (piTensorSwap n i h c p) j)
      (piToFun n c p (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ j))
  | 0, _, h, _, _, _ => absurd h (by omega)
  | 1, _, h, _, _, _ => absurd h (by omega)
  | 2, 0, _, c, p, j => by
    rw [piTensorSwap]
    fin_cases j
    · exact HEq.rfl
    · exact HEq.rfl
  | 2, _ + 1, h, _, _, _ => absurd h (by omega)
  | n + 3, 0, _, c, p, j => by
    rw [piTensorSwap]
    cases j using Fin.cases with
    | zero => exact HEq.rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => exact HEq.rfl
      | succ m =>
        have e : Equiv.swap (⟨0, by omega⟩ : Fin (n + 3)) ⟨0 + 1, by omega⟩ m.succ.succ =
            m.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne
            (fun e => by have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega)
            (fun e => by have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega)
        exact (piToFun_map_heq _ (fun _ _ => eqToHom_heq _ _) _ m).trans (piToFun_heq p e.symm)
  | n + 3, i + 1, h, c, p, j => by
    rw [piTensorSwap]
    cases j using Fin.cases with
    | zero =>
      have e : Equiv.swap (⟨i + 1, by omega⟩ : Fin (n + 3)) ⟨i + 1 + 1, h⟩ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne
          (fun e => by have := congrArg Fin.val e; simp at this)
          (fun e => by have := congrArg Fin.val e; simp at this)
      exact HEq.trans (b := piToFun (n + 3) c p 0) HEq.rfl (piToFun_heq p e.symm)
    | succ k =>
      have e := ((Fin.succ_injective (n + 2)).swap_apply
        (⟨i, by omega⟩ : Fin (n + 2)) ⟨i + 1, by omega⟩ k).symm
      exact (piToFun_map_heq _ (fun _ _ => eqToHom_heq _ _) _ k).trans
        ((piToFun_swap (n + 2) i (by omega) (fun j => c j.succ) _ k).trans
          (piToFun_heq (n := n + 3) p e))

variable {X Y : Type} (f : X ⟶ Y) (n : ℕ)

theorem subsetIndicator_perm (σ : Equiv.Perm (Fin n)) {S S' : Finset (Fin n)}
    (h : S.map σ.toEmbedding = S') (j : Fin n) :
    (subsetIndicator (σ.symm j)).obj S = (subsetIndicator j).obj S' := by
  subst h
  change (if _ ∈ S then 1 else 0) = if j ∈ _ then 1 else 0
  simp only [Finset.mem_map_equiv]

theorem mk₁_map_heq {a a' b b' : Fin 2} (φ : a ⟶ b) (φ' : a' ⟶ b') (ha : a = a') (hb : b = b')
    {x : (ComposableArrows.mk₁ f).obj a} {x' : (ComposableArrows.mk₁ f).obj a'} (hx : HEq x x') :
    HEq ((ComposableArrows.mk₁ f).map φ x) ((ComposableArrows.mk₁ f).map φ' x') := by
  subst ha hb
  cases eq_of_heq hx
  rw [Subsingleton.elim φ φ']

/-- `σ : W(S) → W(σS)` on points: the factor at `σ⁻¹ j` moves to `j`. -/
def cubeActFun (σ : Equiv.Perm (Fin n)) {S S' : Finset (Fin n)}
    (h : S.map σ.toEmbedding = S') : (tensorCube f n).obj S → (tensorCube f n).obj S' :=
  fun p => piOfFun n _ fun j => cast (congrArg (ComposableArrows.mk₁ f).obj
    (subsetIndicator_perm n σ h j)) (piToFun n _ p (σ.symm j))

theorem cubeActFun_heq (σ : Equiv.Perm (Fin n)) {S S' : Finset (Fin n)}
    (h : S.map σ.toEmbedding = S') (p : (tensorCube f n).obj S) (j : Fin n) :
    HEq (piToFun n _ (cubeActFun f n σ h p) j) (piToFun n _ p (σ.symm j)) := by
  rw [cubeActFun, piToFun_piOfFun]
  exact cast_heq _ _

theorem map_inv_eq (σ : Equiv.Perm (Fin n)) {S S' : Finset (Fin n)}
    (h : S.map σ.toEmbedding = S') : S'.map (σ⁻¹).toEmbedding = S := by
  subst h
  rw [Finset.map_map]
  convert Finset.map_refl
  ext j
  simp

/-- `σ : W(S) ≅ W(σS)` in `(Type, ×)`, permuting the coordinates. -/
def cubeAct (σ : Equiv.Perm (Fin n)) (S S' : Finset (Fin n)) (h : S.map σ.toEmbedding = S') :
    (tensorCube f n).obj S ≅ (tensorCube f n).obj S' where
  hom := ↾(cubeActFun f n σ h)
  inv := ↾(cubeActFun f n σ⁻¹ (map_inv_eq n σ h))
  hom_inv_id := by
    ext p
    refine piTensor_ext fun j => (cubeActFun_heq f n σ⁻¹ (map_inv_eq n σ h) _ j).trans
      ((cubeActFun_heq f n σ h p _).trans (piToFun_heq p ?_))
    simp [Equiv.Perm.inv_def]
  inv_hom_id := by
    ext p
    refine piTensor_ext fun j => (cubeActFun_heq f n σ h _ j).trans
      ((cubeActFun_heq f n σ⁻¹ (map_inv_eq n σ h) p _).trans (piToFun_heq p ?_))
    simp [Equiv.Perm.inv_def]

/-- `W(⊤) ≅ Y^(n)` keeps the coordinates. -/
theorem powToFun_piTensorConstIso (Y : Type) : ∀ n (p : (piTensor n).obj (fun _ => Y)) j,
    powToFun Y n ((piTensorConstIso Y n).hom p) j = piToFun n (fun _ => Y) p j
  | 0, _, j => j.elim0
  | 1, _, j => by obtain rfl := Fin.fin_one_eq_zero j; rfl
  | n + 2, p, j => by
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact powToFun_piTensorConstIso Y (n + 1) p.2 k

theorem topCoord_eq (i : Fin n) :
    (Functor.pi' fun i => subsetIndicator i ⋙ ComposableArrows.mk₁ f).obj ⊤ i = Y := by
  change (ComposableArrows.mk₁ f).obj (if i ∈ (⊤ : Finset (Fin n)) then 1 else 0) = Y
  simp only [Finset.top_eq_univ, Finset.mem_univ, ↓reduceIte]
  rfl

theorem powToFun_topIso (q : (tensorCube f n).obj ⊤) (j : Fin n) :
    HEq (powToFun Y n ((tensorCubeTopIso f n).hom q) j) (piToFun n _ q j) :=
  (heq_of_eq (powToFun_piTensorConstIso Y n _ j)).trans
    (piToFun_map_heq (c' := fun _ => Y) (fun i => eqToHom (topCoord_eq f n i))
      (fun _ _ => eqToHom_heq _ _) q j)

theorem powToFun_powAct (Y : Type) (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : rightTensorPow Y n)
    (j : Fin n) : powToFun Y n (((powAction Y n).act σ).hom x) j = powToFun Y n x (σ.symm j) := by
  change powToFun Y n (powOfFun Y n _) j = _
  rw [powToFun_powOfFun]
  rfl

/-- The `Σₙ`-action on the cube of `f : X → Y` in `(Type, ×)`: `σ` moves the coordinate at `j`
to `σ j`; on `W(⊤) = Y^(n)` it is the permutation action `powAction Y n`. -/
def cubePermAction : TensorCubePermAction f n (powAction Y n) where
  act := cubeAct f n
  act_one S h := Iso.ext (by
    ext p
    exact piTensor_ext fun j => (cubeActFun_heq f n 1 h p j).trans HEq.rfl)
  act_mul σ τ S S' S'' h h' h'' := Iso.ext (by
    ext p
    exact piTensor_ext fun j => (cubeActFun_heq f n _ h'' p j).trans
      (((cubeActFun_heq f n τ h p _).symm.trans (cubeActFun_heq f n σ h' _ j).symm)))
  naturality σ S T S' T' hST hS hT := by
    have hST' : S' ≤ T' := by
      subst hS hT
      exact Finset.map_subset_map.2 hST
    ext p
    exact piTensor_ext fun j => (cubeActFun_heq f n σ hT _ j).trans
      ((heq_of_eq (piToFun_map n _ p (σ.symm j))).trans
        ((mk₁_map_heq f ((subsetIndicator (σ.symm j)).map (homOfLE hST))
          ((subsetIndicator j).map (homOfLE hST'))
          (subsetIndicator_perm n σ hS j) (subsetIndicator_perm n σ hT j)
          (cubeActFun_heq f n σ hS p j).symm).trans
          (heq_of_eq (piToFun_map n ((Functor.pi' fun i => subsetIndicator i ⋙
            ComposableArrows.mk₁ f).map (homOfLE hST')) (cubeActFun f n σ hS p) j)).symm))
  act_swap i h S S' hS := by
    ext p
    exact piTensor_ext fun j => (cubeActFun_heq f n _ hS p j).trans
      ((piToFun_heq p (by rw [Equiv.symm_swap])).trans
        ((piToFun_swap n i h _ p j).symm.trans
          (piToFun_map_heq _ (fun _ _ => eqToHom_heq _ _) _ j).symm))
  act_top σ h := by
    ext p
    apply (powEquiv Y n).injective
    funext j
    exact eq_of_heq ((powToFun_topIso f n (cubeActFun f n σ h p) j).trans
      ((cubeActFun_heq f n σ h p j).trans ((powToFun_topIso f n p (σ.symm j)).symm.trans
        (heq_of_eq (powToFun_powAct Y n σ _ j)).symm)))

end Cube

section InitialOperad

open MonoidalOperad

/-- The initial operad `oS` in `(Type, ×)`: `oS(1) = pt`, `oS(n) = ∅` for `n ≠ 1`. -/
abbrev oS : MonoidalOperad Type := MonoidalOperad.initial Type

/-- `∅ × Z` is initial in `(Type, ×)`. -/
def isInitialEmptyTensor (Z : Type) : IsInitial ((⊥_ Type) ⊗ Z) :=
  isInitialTensorRight Z initialIsInitial

/-- The summand inclusions `ιₖ : oS(k) × X^k → X`: the unitor for `k = 1`, out of `∅` else. -/
def initι : ∀ (k : ℕ) (X : Type), oS.ops k ⊗ rightTensorPow X k ⟶ (Monad.id Type).obj X
  | 0, X => (isInitialEmptyTensor (rightTensorPow X 0)).to X
  | 1, X => (λ_ X).hom
  | k + 2, X => (isInitialEmptyTensor (rightTensorPow X (k + 2))).to X

/-- `O[-]` of the initial operad in `(Type, ×)`: `oS[X] = ⋁ₖ oS(k) × X^k/Σₖ = oS(1) × X = X`,
the identity monad, with `ι₁` the unitor. -/
def initMonadStructure : oS.MonadStructure where
  toMonad := Monad.id Type
  powAction := powAction
  ι := initι
  ι_naturality k X Y f := by
    rcases k with _ | _ | k
    · exact (isInitialEmptyTensor _).hom_ext _ _
    · rfl
    · exact (isInitialEmptyTensor _).hom_ext _ _
  ι_invariant k X σ := by
    rcases k with _ | _ | k
    · exact (isInitialEmptyTensor _).hom_ext _ _
    · have hσ : σ = 1 := Equiv.ext fun i => Fin.ext (by have := (σ i).2; have := i.2; omega)
      rw [hσ, map_one, map_one]
      exact (Category.id_comp _).trans rfl
    · exact (isInitialEmptyTensor _).hom_ext _ _
  existsUnique_desc X Y f _ := by
    refine ⟨(λ_ X).inv ≫ f 1, fun k => ?_, fun g hg => ?_⟩
    · rcases k with _ | _ | k
      · exact (isInitialEmptyTensor _).hom_ext _ _
      · exact (λ_ X).hom_inv_id_assoc (f 1)
      · exact (isInitialEmptyTensor _).hom_ext _ _
    · rw [← hg 1]
      exact ((λ_ X).inv_hom_id_assoc g).symm
  η_app X := by
    ext x
    rfl
  μ_slot X m n := by
    rcases m with _ | m
    · rcases n with _ | _ | n
      · exact (isInitialTensorLeft _ (isInitialTensorRight _ (isInitialEmptyTensor _))).hom_ext _ _
      · ext ⟨c, ⟨⟨d, y⟩, z⟩⟩
        rfl
      · exact (isInitialTensorLeft _ (isInitialTensorRight _ (isInitialEmptyTensor _))).hom_ext _ _
    · exact (isInitialEmptyTensor _).hom_ext _ _

/-- `X ↦ X` with the trivial `G`-action, as a functor into `G`-objects of `Type`. -/
def trivFunctor (G : Type) [Group G] : Type ⥤ Action Type G where
  obj X := Action.trivial G X
  map f := ⟨f, fun _ => rfl⟩

/-- The constant functor at `Z` with the trivial `G`-action, a right module over the identity
monad (acting by the identity). -/
def constRightModule (G : Type) [Group G] (Z : Type) :
    (Monad.id Type).RightModule (Action Type G) where
  F := (Functor.const Type).obj (Action.trivial G Z)
  act := (Functor.leftUnitor _).hom
  unit _ := Action.Hom.ext rfl
  assoc _ := Action.Hom.ext rfl

/-- `oS_0[-] = oS[-]`: `X ↦ X` (trivial `Σ₀`-action) with the right action of `oS[-]` the
multiplication (the identity). -/
def initModuleZero : initMonadStructure.ModuleFunctor 0 where
  toRightModule :=
    { F := trivFunctor (Equiv.Perm (Fin 0))
      act := (Functor.leftUnitor _).hom
      unit _ := Action.Hom.ext rfl
      assoc _ := Action.Hom.ext rfl }
  ι k X := initι k X
  ι_naturality k _ _ f := initMonadStructure.ι_naturality k f
  ι_invariant k X σ := initMonadStructure.ι_invariant k X σ
  ι_equivariant k X τ := by
    ext p
    rfl
  existsUnique_desc X Y f hf hτ := by
    obtain ⟨g, hg, hu⟩ := initMonadStructure.existsUnique_desc X Y.V f hf
    have hgτ : ∀ τ, g ≫ Y.ρ τ = g := fun τ => hu _ fun k => by
      rw [← Category.assoc, hg k]
      exact (hτ k τ).symm
    exact ⟨⟨g, fun τ => (hgτ τ).symm⟩, hg, fun g' hg' => Action.Hom.ext (hu g'.hom hg')⟩
  act_slot X m j := by
    rcases m with _ | m
    · rcases j with _ | _ | j
      · exact (isInitialTensorLeft _ (isInitialTensorRight _ (isInitialEmptyTensor _))).hom_ext _ _
      · ext ⟨c, ⟨⟨d, y⟩, z⟩⟩
        rfl
      · exact (isInitialTensorLeft _ (isInitialTensorRight _ (isInitialEmptyTensor _))).hom_ext _ _
    · exact (isInitialEmptyTensor _).hom_ext _ _

/-- The point of `oS(1) × X⁰ = pt × pt`. -/
def unitPt (X : Type) : oS.ops (0 + 1) ⊗ rightTensorPow X 0 :=
  ((PUnit.unit, PUnit.unit) : PUnit.{1} × PUnit.{1})

/-- `oS_1[X] = ⋁ₖ oS(k+1) × X^k/Σₖ = oS(1) × X⁰ = pt` (trivial `Σ₁`-action), with `ι₀` the
map to the point and `ιₖ` out of `oS(k+1) = ∅` for `k ≥ 1`. -/
def initModuleOne : initMonadStructure.ModuleFunctor 1 where
  toRightModule := constRightModule _ (𝟙_ Type)
  ι _ _ := ↾fun _ => PUnit.unit
  ι_naturality _ _ _ _ := rfl
  ι_invariant _ _ _ := rfl
  ι_equivariant _ _ _ := rfl
  existsUnique_desc X Y f _ hτ := by
    refine ⟨⟨↾fun _ => f 0 (unitPt X), fun τ => ?_⟩, fun k => ?_, fun g hg => ?_⟩
    · ext u
      exact ConcreteCategory.congr_hom (C := Type) (hτ 0 τ) (unitPt X)
    · rcases k with _ | k
      · ext ⟨u, v⟩
        rfl
      · exact (isInitialEmptyTensor _).hom_ext _ _
    · refine Action.Hom.ext ?_
      ext u
      exact ConcreteCategory.congr_hom (C := Type) (hg 0) (unitPt X)
  act_slot _ _ _ := rfl

/-- `oS_n[X] = ⋁ₖ oS(k+n) × X^k/Σₖ = ∅` for `n ≥ 2` (`oS(k+n) = ∅`). -/
def initModuleTwo (n : ℕ) : initMonadStructure.ModuleFunctor (n + 2) where
  toRightModule := constRightModule _ (⊥_ Type)
  ι k X := (isInitialEmptyTensor (rightTensorPow X k)).to _
  ι_naturality _ _ _ _ := (isInitialEmptyTensor _).hom_ext _ _
  ι_invariant _ _ _ := (isInitialEmptyTensor _).hom_ext _ _
  ι_equivariant _ _ _ := (isInitialEmptyTensor _).hom_ext _ _
  existsUnique_desc _ Y _ _ _ :=
    ⟨⟨initialIsInitial.to Y.V, fun _ => initialIsInitial.hom_ext _ _⟩,
      fun _ => (isInitialEmptyTensor _).hom_ext _ _,
      fun _ _ => Action.Hom.ext (initialIsInitial.hom_ext _ _)⟩
  act_slot _ _ _ := (isInitialEmptyTensor _).hom_ext _ _

/-- The functors `oS_n[-]` of the initial operad, `n ≥ 0`. -/
def initModule : ∀ n, initMonadStructure.ModuleFunctor n
  | 0 => initModuleZero
  | 1 => initModuleOne
  | n + 2 => initModuleTwo n

end InitialOperad

section Filtration

open MonoidalOperad

section Balanced

variable (U : Action Type (Equiv.Perm (Fin 1)))

theorem rho_eq_id (W : Action Type (Equiv.Perm (Fin 1))) (γ : Equiv.Perm (Fin 1)) :
    W.ρ γ = 𝟙 W.V := by
  rw [Subsingleton.elim γ 1, map_one]
  rfl

/-- The map `U ∧_{Σ₁} Q → Z` induced by `φ : Q → Z` (`Σ₁` is trivial). -/
def descBal (Q : Action Type (Equiv.Perm (Fin 1))) {Z : Type} (φ : Q.V ⟶ Z) :
    (Action.balancedTensor U).obj Q ⟶ Z :=
  colimit.desc ((Action.functorCategoryEquivalence Type _).functor.obj ((tensorLeft U).obj Q))
    { pt := Z
      ι :=
        { app := fun _ => ↾fun p : U.V × Q.V => φ p.2
          naturality := fun _ _ γ => by
            have hU := rho_eq_id U γ
            have hQ := rho_eq_id Q γ
            ext ⟨u, q⟩
            change φ (Q.ρ γ q) = φ q
            rw [hQ]
            rfl } }

/-- The inclusion `Q → U ∧_{Σ₁} Q`, `q ↦ [u, q]`, at a point `u` of `U`. -/
def incl (u : U.V) (Q : Action Type (Equiv.Perm (Fin 1))) :
    Q.V ⟶ (Action.balancedTensor U).obj Q :=
  (↾fun q => ((u, q) : U.V × Q.V)) ≫
    colimit.ι ((Action.functorCategoryEquivalence Type _).functor.obj
      ((tensorLeft U).obj Q)) (SingleObj.star _)

theorem incl_descBal (u : U.V) (Q : Action Type (Equiv.Perm (Fin 1))) {Z : Type}
    (φ : Q.V ⟶ Z) : incl U u Q ≫ descBal U Q φ = φ := by
  rw [incl, descBal]
  erw [Category.assoc, colimit.ι_desc]
  rfl

theorem incl_map (u : U.V) {Q Q' : Action Type (Equiv.Perm (Fin 1))} (γ : Q ⟶ Q') :
    incl U u Q ≫ (Action.balancedTensor U).map γ = γ.hom ≫ incl U u Q' := by
  dsimp only [incl, Action.balancedTensor, Functor.comp_map, colim_map]
  erw [Category.assoc, ι_colimMap]
  rfl

theorem incl_bijective (u : U.V) [Subsingleton U.V] (Q : Action Type (Equiv.Perm (Fin 1))) :
    Function.Bijective (incl U u Q) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · have h' := congrArg (descBal U Q (𝟙 Q.V)) h
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, incl_descBal] at h'
  · obtain ⟨j, ⟨u', q⟩, rfl⟩ := Types.jointly_surjective' x
    cases j
    obtain rfl := Subsingleton.elim u' u
    exact ⟨q, rfl⟩

/-- `Q ≅ U ∧_{Σ₁} Q` for `U` a point. -/
def balIso (u : U.V) [Subsingleton U.V] (Q : Action Type (Equiv.Perm (Fin 1))) :
    Q.V ≅ (Action.balancedTensor U).obj Q :=
  (Equiv.ofBijective _ (incl_bijective U u Q)).toIso

end Balanced

variable (A : initMonadStructure.Algebra) {X Y : Type} (f : X ⟶ Y)
  (g : initMonadStructure.free.obj X ⟶ A)

instance preservesSpan :
    PreservesColimitsOfShape WalkingSpan (initMonadStructure.toMonad : Type ⥤ Type) :=
  inferInstanceAs (PreservesColimitsOfShape WalkingSpan (𝟭 Type))

instance hasPushoutAlgebra : HasPushout g (initMonadStructure.free.map f) :=
  Monad.forget_creates_colimits_of_monad_preserves _

/-- `U₁A = oS(1) × A⁰` is a point: a point of it. -/
def envOnePt : ((initModule 1).envelope A).V :=
  (coequalizer.π (C := Action Type (Equiv.Perm (Fin 1))) _ _).hom PUnit.unit

instance subsingleton_envOne : Subsingleton ((initModule 1).envelope A).V := by
  have hs : Function.Surjective
      (coequalizer.π (C := Action Type (Equiv.Perm (Fin 1)))
        ((initModule 1).toRightModule.F.map A.a)
        ((initModule 1).toRightModule.act.app A.A)).hom :=
    (epi_iff_surjective _).1 ((Action.forget Type _).map_epi _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  rfl

/-- `U_nA = ∅` for `n ≥ 2`: a map `U_nA → ∅`, out of the coequalizer of maps of `oS_n[-] = ∅`. -/
def envelopeToEmpty (n : ℕ) :
    (initModule (n + 2)).envelope A ⟶ Action.trivial (Equiv.Perm (Fin (n + 2))) PEmpty :=
  coequalizer.desc (⟨(initialIsInitial : IsInitial (⊥_ Type)).to PEmpty,
      fun _ => initialIsInitial.hom_ext _ _⟩ :
      (initModule (n + 2)).toRightModule.F.obj A.A ⟶ Action.trivial _ PEmpty)
    (Action.Hom.ext (initialIsInitial.hom_ext _ _))

instance isEmpty_envelope (n : ℕ) : IsEmpty ((initModule (n + 2)).envelope A).V :=
  ⟨fun u => ((envelopeToEmpty A n).hom u).elim⟩

/-- `U_nA ∧_{Σₙ} Q = ∅` for `n ≥ 2`: a map to `∅`. -/
def balancedToEmpty (n : ℕ) (Q : Action Type (Equiv.Perm (Fin (n + 2)))) :
    (Action.balancedTensor ((initModule (n + 2)).envelope A)).obj Q ⟶ PEmpty :=
  colimit.desc _
    { pt := PEmpty
      ι :=
        { app := fun _ => ↾fun p : ((initModule (n + 2)).envelope A).V × Q.V =>
            (IsEmpty.false p.1).elim
          naturality := fun _ _ _ => by
            ext p
            exact (IsEmpty.false (p : ((initModule (n + 2)).envelope A).V × Q.V).1).elim } }

/-- `U_nA ∧_{Σₙ} Q` is initial for `n ≥ 2`. -/
def isInitialBalanced (n : ℕ) (Q : Action Type (Equiv.Perm (Fin (n + 2)))) :
    IsInitial ((Action.balancedTensor ((initModule (n + 2)).envelope A)).obj Q) :=
  IsInitial.ofUniqueHom (fun _ => balancedToEmpty A n Q ≫ ↾PEmpty.elim)
    (fun _ _ => by
      ext x
      exact (balancedToEmpty A n Q x).elim)

/-- The vertex `∅` of the punctured `1`-cube, its terminal object. -/
def pz : PuncturedCube (Fin 1) := ⟨∅, by decide⟩

theorem pz_le (S : PuncturedCube (Fin 1)) : S.1 ≤ ∅ := by
  have hz : ∀ S : Finset (Fin 1), S ≠ Finset.univ → S ⊆ ∅ := by decide
  exact hz S.1 S.2

/-- `∅` is terminal in the punctured `1`-cube. -/
def pzTerminal : IsTerminal pz :=
  IsTerminal.ofUniqueHom (fun S => homOfLE (pz_le S)) (fun _ _ => Subsingleton.elim _ _)

theorem cubeZero_eq : (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1).obj pz = X :=
  congrArg (ComposableArrows.mk₁ f).obj (by decide : (subsetIndicator (0 : Fin 1)).obj ∅ = 0)

/-- `X ≅ Q¹(f)`: the punctured `1`-cube is the vertex `W(∅) = X`. -/
def latchingOneIso : X ≅ tensorCubeLatching f 1 :=
  eqToIso (cubeZero_eq f).symm ≪≫ (colimit.isoColimitCocone
    ⟨_, colimitOfDiagramTerminal pzTerminal
      (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1)⟩).symm

theorem latchingOneIso_hom : (latchingOneIso f).hom = eqToHom (cubeZero_eq f).symm ≫
    colimit.ι (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1) pz := by
  have he := colimit.isoColimitCocone_ι_hom
    ⟨_, colimitOfDiagramTerminal pzTerminal (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1)⟩ pz
  have hι : (colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal pzTerminal
      (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1)⟩).inv =
      colimit.ι (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1) pz := by
    rw [← cancel_mono (colimit.isoColimitCocone _).hom, Iso.inv_hom_id, he]
    exact ((congrArg (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1).map
      (Subsingleton.elim (pzTerminal.from pz) (𝟙 pz))).trans
      ((PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1).map_id pz)).symm
  change eqToHom (cubeZero_eq f).symm ≫ _ = _
  rw [Iso.symm_hom, hι]

theorem latchingOneIso_γ :
    (latchingOneIso f).hom ≫ tensorCubeLatchingMap f 1 ≫ (tensorCubeTopIso f 1).hom = f := by
  have h2 : colimit.ι (PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1) pz ≫
      tensorCubeLatchingMap f 1 = (tensorCube f 1).map (homOfLE (le_top : pz.1 ≤ ⊤)) := by
    rw [tensorCubeLatchingMap, colimit.ι_desc]
    exact congrArg (tensorCube f 1).map
      (Subsingleton.elim (isTerminalTop.from ((PuncturedCube.inclusion (Fin 1)).obj pz)) _)
  rw [latchingOneIso_hom, Category.assoc, reassoc_of% h2]
  ext x
  rfl

theorem balIso_hom (U : Action Type (Equiv.Perm (Fin 1))) (u : U.V) [Subsingleton U.V]
    (Q : Action Type (Equiv.Perm (Fin 1))) : (balIso U u Q).hom = incl U u Q :=
  rfl

/-- The pushout `A ∪_{oS(X)} oS(Y)` of `oS`-algebras is the pushout `A ∪_X Y` of types. -/
theorem isPushout_base : IsPushout g.f f (pushout.inl g (initMonadStructure.free.map f)).f
    (pushout.inr g (initMonadStructure.free.map f)).f :=
  (Monad.forget _).map_isPushout (IsPushout.of_hasPushout g (initMonadStructure.free.map f))

/-- `U_{n+1}A ∧_{Σ_{n+1}} −`. -/
abbrev bal (n : ℕ) := Action.balancedTensor ((initModule (n + 1)).envelope A)

/-- `X ≅ U₁A ∧_{Σ₁} Q¹(f)` (`U₁A` a point, `Q¹(f) = X`). -/
def cubeBalIso : X ≅ (bal A 0).obj (cubePermAction f 1).latching :=
  latchingOneIso f ≪≫ balIso _ (envOnePt A) (cubePermAction f 1).latching

/-- `Y ≅ U₁A ∧_{Σ₁} Y¹` (`U₁A` a point). -/
def powerBalIso : Y ≅ (bal A 0).obj (powAction Y 1).toAction :=
  balIso _ (envOnePt A) (powAction Y 1).toAction

theorem cubeBalIso_comm : f ≫ (powerBalIso A (Y := Y)).hom =
    (cubeBalIso A f).hom ≫ (bal A 0).map (cubePermAction f 1).latchingHom := by
  have h := incl_map _ (envOnePt A) (cubePermAction f 1).latchingHom
  exact (congrArg (· ≫ incl _ (envOnePt A) (powAction Y 1).toAction)
    (latchingOneIso_γ f).symm).trans
    (((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg ((latchingOneIso f).hom ≫ ·) h.symm))).trans (Category.assoc _ _ _).symm)

/-- The stages: `A₀ = A`, `A_n = A ∪_{oS(X)} oS(Y)` for `n ≥ 1`. -/
def stage : ℕ → Type
  | 0 => A.A
  | _ + 1 => (pushout g (initMonadStructure.free.map f)).A

/-- `A₀ → A₁` the inclusion of `A`, `A_n → A_{n+1}` the identity for `n ≥ 1`. -/
def stageMap : ∀ n, stage A f g n ⟶ stage A f g (n + 1)
  | 0 => (pushout.inl g (initMonadStructure.free.map f)).f
  | _ + 1 => 𝟙 _

/-- The attaching maps: `U₁A ∧ Q¹(f) ≅ X → A` through `g`, then out of `U_{n+2}A ∧ − = ∅`. -/
def stageAttach : ∀ n, (bal A n).obj (cubePermAction f (n + 1)).latching ⟶ stage A f g n
  | 0 => (cubeBalIso A f).inv ≫ g.f
  | n + 1 => (isInitialBalanced A n _).to _

/-- The cells: `U₁A ∧ Y ≅ Y → A ∪_X Y`, then out of `U_{n+2}A ∧ − = ∅`. -/
def stageCell : ∀ n, (bal A n).obj (powAction Y (n + 1)).toAction ⟶ stage A f g (n + 1)
  | 0 => (powerBalIso A).inv ≫ (pushout.inr g (initMonadStructure.free.map f)).f
  | n + 1 => (isInitialBalanced A n _).to _

theorem stage_isPushout : ∀ n, IsPushout (stageAttach A f g n)
    ((bal A n).map (cubePermAction f (n + 1)).latchingHom) (stageMap A f g n) (stageCell A f g n)
  | 0 => (isPushout_base A f g).of_iso (cubeBalIso A f) (Iso.refl _) (powerBalIso A)
      (Iso.refl _) ((Category.comp_id _).trans ((cubeBalIso A f).hom_inv_id_assoc g.f).symm)
      (cubeBalIso_comm A f) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans ((powerBalIso A).hom_inv_id_assoc
        (pushout.inr g (initMonadStructure.free.map f)).f).symm)
  | n + 1 => by
    have := isIso_of_isInitial (isInitialBalanced A n _) (isInitialBalanced A n _)
      ((bal A (n + 1)).map (cubePermAction f (n + 2)).latchingHom)
    have : IsIso (stageMap A f g (n + 1)) := inferInstanceAs (IsIso (𝟙 _))
    exact IsPushout.of_vert_isIso ⟨(isInitialBalanced A n _).hom_ext _ _⟩

/-- The maps `A_n → A ∪_{O(X)} O(Y)`. -/
def stageToPushout : ∀ n, stage A f g n ⟶ (pushout g (initMonadStructure.free.map f)).A
  | 0 => (pushout.inl g _).f
  | _ + 1 => 𝟙 _

theorem cocone_app_succ (s : Cocone (Functor.ofSequence (stageMap A f g))) :
    ∀ k, s.ι.app (k + 1) = s.ι.app 1
  | 0 => rfl
  | k + 1 => by
    rw [← cocone_app_succ s k, ← s.w (homOfLE (Nat.le_add_right (k + 1) 1)),
      Functor.ofSequence_map_homOfLE_succ]
    exact (Category.id_comp _).symm

/-- Schwede's filtration (6.9) of the pushout `A ∪_{oS(X)} oS(Y)` of algebras over the initial
operad `oS` in `(Type, ×)`: `A₀ = A`, `A_n = A ∪_X Y` for `n ≥ 1`, with the cube's genuine
`Σₙ`-action `cubePermAction`. -/
def initFiltration : MonoidalOperad.MonadStructure.PushoutFiltration initModule A f g where
  cubeAction n := cubePermAction f n
  obj := stage A f g
  objZeroIso := Iso.refl _
  map := stageMap A f g
  attach := stageAttach A f g
  cell := stageCell A f g
  isPushout := stage_isPushout A f g
  toPushout := stageToPushout A f g
  toPushout_zero := Category.id_comp _
  map_toPushout
    | 0 => Category.comp_id _
    | _ + 1 => Category.id_comp _
  isColimit :=
    { desc := fun s => s.ι.app 1
      fac := fun s n => by
        change stageToPushout A f g n ≫ s.ι.app 1 = s.ι.app n
        cases n with
        | zero =>
          rw [← s.w (homOfLE (Nat.le_add_right 0 1)), Functor.ofSequence_map_homOfLE_succ]
          rfl
        | succ k =>
          rw [cocone_app_succ A f g s k]
          exact Category.id_comp _
      uniq := fun s m hm => (Category.id_comp m).symm.trans (hm 1) }

/-- `ℕ` as an algebra over the initial operad `oS` (an `oS`-algebra is just an object). -/
def natAlgebra : initMonadStructure.Algebra where
  A := ℕ
  a := 𝟙 ℕ
  unit := rfl
  assoc := rfl

/-- The endpoints `S⁰ = Bool → Fin 3` of the subdivided interval `0 — 1 — 2`. -/
def endpoints : Bool ⟶ Fin 3 :=
  ↾fun b => if b then 2 else 0

/-- The attaching map `oS(S⁰) = Bool → ℕ`, `false ↦ 0`, `true ↦ 1`. -/
def endpointsToNat : initMonadStructure.free.obj Bool ⟶ natAlgebra where
  f := ↾fun b : Bool => (if b then 1 else 0 : ℕ)
  h := rfl

/-- The `Σ₂`-action on the square `W` of `endpoints : S⁰ → Fin 3` in `(Type, ×)`:
`W(∅) = S⁰ × S⁰`, `W({0}) = Fin 3 × S⁰`, `W({1}) = S⁰ × Fin 3`, `W(⊤) = Fin 3 × Fin 3`, the
transposition swapping the two factors (and the vertices `{0}`, `{1}`), and acting on `W(⊤)` by
the permutation action of `Σ₂` on `Fin 3 × Fin 3`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6). -/
def intervalCubeAction : TensorCubePermAction endpoints 2 (powAction (Fin 3) 2) :=
  cubePermAction endpoints 2

/-- The transposition acts on `W(⊤) = Fin 3 × Fin 3` by swapping the factors. -/
theorem intervalCubeAction_swap_top :
    (intervalCubeAction.act (Equiv.swap 0 1) ⊤ ⊤ (Finset.map_univ_equiv _)).hom
      ((0, 2) : Fin 3 × Fin 3) = ((2, 0) : Fin 3 × Fin 3) :=
  rfl

/-- Schwede's filtration (6.9) of the pushout of `oS`-algebras attaching the interval `Fin 3`
to `ℕ` along its endpoints: `A₀ = ℕ`, `A_n = ℕ ∪_{S⁰} Fin 3` for `n ≥ 1` (`oS` the initial
operad in `(Type, ×)`, `U₁A` a point, `U_nA = ∅` for `n ≥ 2`), with the cube's `Σₙ`-actions.
See more: Schwede, Symmetric spectra, §6, unnumbered, including equation (6.9); Remark 7.10. -/
def oSIntervalFiltration :
    MonoidalOperad.MonadStructure.PushoutFiltration initModule natAlgebra endpoints
      endpointsToNat :=
  initFiltration natAlgebra endpoints endpointsToNat

/-- The interval is a genuine cell: `A₀ = ℕ → A₁ = ℕ ∪_{S⁰} Fin 3` misses the midpoint. -/
theorem oSIntervalFiltration_map_zero_not_surjective :
    ¬ Function.Surjective (oSIntervalFiltration.map 0) := by
  have hP := isPushout_base natAlgebra endpoints endpointsToNat
  let d := hP.desc (↾fun _ : ℕ => false) (↾fun y : Fin 3 => decide (y = 1)) (by
    ext b
    cases b <;> rfl)
  intro hs
  obtain ⟨a, ha⟩ := hs ((pushout.inr endpointsToNat
    (initMonadStructure.free.map endpoints)).f (1 : Fin 3))
  have h1 : d (oSIntervalFiltration.map 0 a) = false :=
    ConcreteCategory.congr_hom (hP.inl_desc _ _ _) a
  have h2 : d ((pushout.inr endpointsToNat (initMonadStructure.free.map endpoints)).f
      (1 : Fin 3)) = true :=
    ConcreteCategory.congr_hom (hP.inr_desc _ _ _) (1 : Fin 3)
  rw [ha, h2] at h1
  exact absurd h1 (by decide)

end Filtration

section CommOperad

/-- The commutative operad `Com` in `(Type, ×)`: `Com(n) = pt` for every `n`. -/
def comOps : MonoidalOperad Type where
  ops _ := PUnit
  act _ := 1
  unit := ↾fun _ => PUnit.unit
  comp _ := ↾fun _ => PUnit.unit
  comp_unit_left _ := by ext
  comp_unit_right _ _ := by ext
  comp_assoc _ _ := by ext
  comp_comm _ _ _ := by ext
  comp_act_right _ _ := by ext
  comp_act_left _ _ := by ext

variable {X : Type}

/-- The coordinates of a point of `X^(n)`, as a list. -/
def lst (n : ℕ) (p : rightTensorPow X n) : List X := List.ofFn (powToFun X n p)

theorem lst_length (n : ℕ) (p : rightTensorPow X n) : (lst n p).length = n := List.length_ofFn

theorem lst_succ_succ (n : ℕ) (p : rightTensorPow X (n + 2)) :
    lst (n + 2) p = (p : X × rightTensorPow X (n + 1)).1 :: lst (n + 1) p.2 := by
  simp only [lst, List.ofFn_succ]
  rfl

theorem lst_cons : ∀ (n : ℕ) (a : X) (z : rightTensorPow X n),
    lst (n + 1) ((rightTensorPowCons X n).hom (a, z)) = a :: lst n z
  | 0, _, _ => rfl
  | _ + 1, _, _ => by
    simp only [lst, rightTensorPowCons, Iso.refl_hom]
    exact List.ofFn_succ

theorem lst_eqToHom {n m : ℕ} (h : n = m) (p : rightTensorPow X n) :
    lst m (eqToHom (congrArg (rightTensorPow X) h) p) = lst n p := by
  subst h
  rfl

theorem lst_add : ∀ (a b : ℕ) (p : rightTensorPow X a) (q : rightTensorPow X b),
    lst (a + b) ((rightTensorPowAdd X a b).hom (p, q)) = lst a p ++ lst b q
  | 0, b, p, q => lst_eqToHom (X := X) (Nat.zero_add b).symm q
  | 1, b, p, q => (lst_eqToHom (X := X) (Nat.add_comm b 1) _).trans (lst_cons b p q)
  | a + 2, b, p, q => by
    refine (lst_eqToHom (X := X) (by omega) _).trans ?_
    refine (lst_cons _ _ _).trans ?_
    change p.1 :: lst (a + 1 + b) ((rightTensorPowAdd X (a + 1) b).hom (p.2, q)) = _
    rw [lst_add, lst_succ_succ]
    rfl

theorem lst_map {Y : Type} (f : X ⟶ Y) : ∀ (n : ℕ) (p : rightTensorPow X n),
    lst n (rightTensorPowMap f n p) = (lst n p).map f
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, p => by
    rw [lst_succ_succ, lst_succ_succ]
    change f p.1 :: lst (n + 1) (rightTensorPowMap f (n + 1) p.2) = _
    rw [lst_map]
    rfl

theorem lst_powOfFun (n : ℕ) (x : Fin n → X) : lst n (powOfFun X n x) = List.ofFn x := by
  simp only [lst, powToFun_powOfFun]

theorem count_ofFn (k : ℕ) (z : Fin k → X) (v : X) [DecidableEq X] :
    Multiset.count v (List.ofFn z : Multiset X) = Fintype.card {i // z i = v} := by
  rw [← Fin.univ_val_map, Multiset.count_map, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val, eq_comm]

/-- Two tuples with the same multiset of entries differ by a permutation. -/
theorem exists_perm_of_ofFn {k : ℕ} (x y : Fin k → X)
    (h : (List.ofFn x : Multiset X) = List.ofFn y) : ∃ σ : Equiv.Perm (Fin k), y = x ∘ σ := by
  classical
  have hc : ∀ v, Fintype.card {i // y i = v} = Fintype.card {i // x i = v} := fun v => by
    have h1 := count_ofFn k y v
    have h2 := count_ofFn k x v
    rw [h] at h2
    convert h1.symm.trans h2
  refine ⟨Equiv.ofFiberEquiv fun v => Fintype.equivOfCardEq (hc v), funext fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-- The point `(∗, p)` of `Com(k) × X^k`. -/
def pt (k : ℕ) (p : rightTensorPow X k) : comOps.ops k ⊗ rightTensorPow X k :=
  ((PUnit.unit, p) : PUnit × rightTensorPow X k)

/-- A family on the `X^(k)` that is invariant under permutations takes the same value on tuples
with the same multiset of entries. -/
theorem eq_of_ofFn {Y : Type} (f : ∀ k, comOps.ops k ⊗ rightTensorPow X k ⟶ Y)
    (hf : ∀ k σ, ((comOps.act k σ).hom ⊗ₘ ((powAction X k).act σ).hom) ≫ f k = f k)
    {k k' : ℕ} (x : Fin k → X) (x' : Fin k' → X)
    (h : (List.ofFn x : Multiset X) = List.ofFn x') :
    f k (pt k (powOfFun X k x)) = f k' (pt k' (powOfFun X k' x')) := by
  obtain rfl : k = k' := by
    simpa using congrArg Multiset.card h
  obtain ⟨σ, rfl⟩ := exists_perm_of_ofFn x x' h
  have := ConcreteCategory.congr_hom (C := Type) (hf k σ.symm) (pt k (powOfFun X k x))
  refine this.symm.trans ?_
  change f k (pt k (powOfFun X k (powToFun X k (powOfFun X k x) ∘ σ.symm.symm))) = _
  rw [powToFun_powOfFun]
  rfl

/-- The tuple of entries of a multiset (in some order). -/
def entries (s : Multiset X) : Fin (Multiset.card s) → X :=
  fun i => s.toList.get (i.cast (Multiset.length_toList s).symm)

theorem ofFn_entries (s : Multiset X) : (List.ofFn (entries s) : Multiset X) = s := by
  have : List.ofFn (entries s) = s.toList := by
    apply List.ext_get (by simp)
    intro n h1 h2
    simp [entries]
  rw [this, Multiset.coe_toList]

theorem join_cons_eq (y : List X) (l : List (Multiset X)) :
    Multiset.bind (↑((y : Multiset X) :: l) : Multiset (Multiset X)) id =
      Multiset.bind (↑(y.map (fun x => ({x} : Multiset X)) ++ l) : Multiset (Multiset X)) id := by
  rw [← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.map_coe, Multiset.cons_bind,
    Multiset.add_bind, Multiset.bind_map]
  simp only [id]
  rw [Multiset.bind_singleton, Multiset.map_id']

/-- The summand inclusions `ιₖ : Com(k) × X^k → Multiset X`, `(∗, x) ↦ {x₀, …, x_{k-1}}`. -/
def comι (k : ℕ) (X : Type) : comOps.ops k ⊗ rightTensorPow X k ⟶ (ofTypeMonad Multiset).obj X :=
  ↾fun p => (lst k p.2 : Multiset X)

/-- `O[-]` of the commutative operad in `(Type, ×)`: `Com[X] = ⋁ₖ X^k/Σₖ = Multiset X`, the
free commutative monoid monad. -/
def comMonadStructure : comOps.MonadStructure where
  toMonad := ofTypeMonad Multiset
  powAction := powAction
  ι := comι
  ι_naturality k X Y f := by
    ext p
    change ((lst k (rightTensorPowMap f k p.2)) : Multiset Y) = Multiset.map f (lst k p.2)
    rw [lst_map, Multiset.map_coe]
  ι_invariant k X σ := by
    ext p
    change (lst k (powOfFun X k (powToFun X k p.2 ∘ σ.symm)) : Multiset X) = lst k p.2
    rw [lst_powOfFun]
    exact Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm _ _)
  existsUnique_desc X Y f hf := by
    refine ⟨↾fun s => f _ (pt _ (powOfFun X _ (entries s))), fun k => ?_, fun g hg => ?_⟩
    · ext p
      change f _ (pt _ (powOfFun X _ (entries (lst k p.2 : Multiset X)))) = f k p
      rw [eq_of_ofFn f hf _ (powToFun X k p.2) (by rw [ofFn_entries]; rfl), powOfFun_powToFun]
      rfl
    · ext s
      have := ConcreteCategory.congr_hom (C := Type) (hg _) (pt _ (powOfFun X _ (entries s)))
      have e : (lst _ (powOfFun X _ (entries s)) : Multiset X) = s := by
        rw [lst_powOfFun]
        exact ofFn_entries (X := X) s
      exact (congrArg g e).symm.trans this
  η_app X := by
    ext x
    rfl
  μ_slot X m n := by
    ext ⟨c, ⟨⟨d, y⟩, z⟩⟩
    change joinM (m := Multiset) ((lst (m + 1)
        ((rightTensorPowCons ((ofTypeMonad Multiset).obj X) m).hom
        (((lst n y : Multiset X) : (ofTypeMonad Multiset).obj X), z)) :
          Multiset ((ofTypeMonad Multiset).obj X))) =
      joinM (m := Multiset) ((lst (n + m)
        ((rightTensorPowAdd ((ofTypeMonad Multiset).obj X) n m).hom
        (rightTensorPowMap ((ofTypeMonad Multiset).η.app X) n y, z)) :
          Multiset ((ofTypeMonad Multiset).obj X)))
    refine (congrArg (fun l : List ((ofTypeMonad Multiset).obj X) =>
      joinM (m := Multiset) (α := X) (Multiset.ofList l))
      (lst_cons (X := (ofTypeMonad Multiset).obj X) m _ z)).trans ?_
    refine Eq.trans ?_ (congrArg (fun l : List ((ofTypeMonad Multiset).obj X) =>
      joinM (m := Multiset) (α := X) (Multiset.ofList l))
      (lst_add (X := (ofTypeMonad Multiset).obj X) n m _ z)).symm
    rw [lst_map]
    exact join_cons_eq _ _

/-- `Com_n[X] = ⋁ₖ Com(k+n) × X^k/Σₖ = Multiset X` with the trivial `Σₙ`-action, the right
action of `Com[-]` the multiplication `join`. -/
def comModuleRight (n : ℕ) :
    comMonadStructure.toMonad.RightModule (Action Type (Equiv.Perm (Fin n))) where
  F := (ofTypeMonad Multiset : Type ⥤ Type) ⋙ trivFunctor (Equiv.Perm (Fin n))
  act :=
    { app X := ⟨(ofTypeMonad Multiset).μ.app X, fun _ => rfl⟩
      naturality _ _ f := Action.Hom.ext ((ofTypeMonad Multiset).μ.naturality f) }
  unit X := Action.Hom.ext ((ofTypeMonad Multiset).right_unit X)
  assoc X := Action.Hom.ext ((ofTypeMonad Multiset).assoc X)

/-- The functors `Com_n[-]` of the commutative operad, summand inclusions `(∗, x) ↦ {x₀, …}`. -/
def comModule (n : ℕ) : comMonadStructure.ModuleFunctor n where
  toRightModule := comModuleRight n
  ι k X := ↾fun p => (lst k (p : PUnit × rightTensorPow X k).2 : Multiset X)
  ι_naturality k X Y f := comMonadStructure.ι_naturality k f
  ι_invariant k X σ := comMonadStructure.ι_invariant k X σ
  ι_equivariant k X τ := rfl
  existsUnique_desc X Y f hf hτ := by
    obtain ⟨g, hg, hu⟩ := comMonadStructure.existsUnique_desc X Y.V f hf
    have hgτ : ∀ τ, g ≫ Y.ρ τ = g := fun τ => hu _ fun k => by
      rw [← Category.assoc, hg k]
      exact (hτ k τ).symm
    exact ⟨⟨g, fun τ => (hgτ τ).symm⟩, hg, fun g' hg' => Action.Hom.ext (hu g'.hom hg')⟩
  act_slot X m j := by
    ext ⟨c, ⟨⟨d, y⟩, z⟩⟩
    change joinM (m := Multiset) ((lst (m + 1) ((rightTensorPowCons
        ((ofTypeMonad Multiset).obj X) m).hom
        (((lst j y : Multiset X) : (ofTypeMonad Multiset).obj X), z)) :
          Multiset ((ofTypeMonad Multiset).obj X))) =
      joinM (m := Multiset) ((lst (j + m)
        ((rightTensorPowAdd ((ofTypeMonad Multiset).obj X) j m).hom
        (rightTensorPowMap ((ofTypeMonad Multiset).η.app X) j y, z)) :
          Multiset ((ofTypeMonad Multiset).obj X)))
    refine (congrArg (fun l : List ((ofTypeMonad Multiset).obj X) =>
      joinM (m := Multiset) (α := X) (Multiset.ofList l))
      (lst_cons (X := (ofTypeMonad Multiset).obj X) m _ z)).trans ?_
    refine Eq.trans ?_ (congrArg (fun l : List ((ofTypeMonad Multiset).obj X) =>
      joinM (m := Multiset) (α := X) (Multiset.ofList l))
      (lst_add (X := (ofTypeMonad Multiset).obj X) j m _ z)).symm
    rw [lst_map]
    exact join_cons_eq _ _

end CommOperad

section ComFiltration

theorem sum_bind_id (S : Multiset (Multiset ℕ)) :
    Multiset.sum (Multiset.bind S id) = Multiset.sum (Multiset.map Multiset.sum S) := by
  induction S using Multiset.induction_on <;> simp_all

/-- The sum `Multiset ℕ → ℕ`. -/
def natSum (s : Multiset ℕ) : ℕ := s.sum

/-- `ℕ` under addition as a `Com`-algebra (a commutative monoid): `Multiset ℕ → ℕ` the sum. -/
def natComAlgebra : comMonadStructure.Algebra where
  A := ℕ
  a := ↾natSum
  unit := by
    ext x
    exact Multiset.sum_singleton (M := ℕ) x
  assoc := by
    ext (S : Multiset (Multiset ℕ))
    exact sum_bind_id S

variable (Y : Type)

/-- The structure map of `ℕ × Multiset Y` as a `Com`-algebra. -/
def pushA (S : Multiset (ℕ × Multiset Y)) : ℕ × Multiset Y :=
  ((S.map Prod.fst).sum, (S.map Prod.snd).join)

theorem pushA_bind (S : Multiset (Multiset (ℕ × Multiset Y))) :
    pushA Y (Multiset.bind S id) = pushA Y (S.map (pushA Y)) := by
  simp only [pushA, Multiset.map_map, Function.comp_def]
  refine Prod.ext ?_ ?_ <;> induction S using Multiset.induction_on <;> simp_all

/-- The `Com`-algebra `ℕ × Multiset Y` (the coproduct of commutative monoids `ℕ ⊔ Com[Y]`). -/
def pushAlg : comMonadStructure.Algebra where
  A := ℕ × Multiset Y
  a := ↾(pushA Y)
  unit := by
    ext x
    · exact (Multiset.sum_singleton x.1 : _)
    · exact (Multiset.singleton_join x.2 : _)
  assoc := by
    ext S
    · exact congrArg Prod.fst (pushA_bind Y S)
    · exact congrArg Prod.snd (pushA_bind Y S)

/-- `ℕ → ℕ × Multiset Y`, `a ↦ (a, 0)`, a map of `Com`-algebras. -/
def pushInl : natComAlgebra ⟶ pushAlg Y where
  f := ↾fun a : ℕ => ((a, 0) : ℕ × Multiset Y)
  h := by
    ext (S : Multiset ℕ)
    change pushA Y (S.map fun a => ((a, 0) : ℕ × Multiset Y)) = (natSum S, 0)
    simp [pushA, natSum, Multiset.join]

/-- `Com[Y] → ℕ × Multiset Y`, `s ↦ (0, s)`, a map of `Com`-algebras. -/
def pushInr : comMonadStructure.free.obj Y ⟶ pushAlg Y where
  f := ↾fun s : Multiset Y => ((0, s) : ℕ × Multiset Y)
  h := by
    ext (S : Multiset (Multiset Y))
    change pushA Y (S.map fun s => ((0, s) : ℕ × Multiset Y)) = (0, Multiset.bind S id)
    simp [pushA, Multiset.bind]

/-- The map `Com[∅] = {0} → ℕ` of `Com`-algebras. -/
def gE : comMonadStructure.free.obj PEmpty ⟶ natComAlgebra where
  f := ↾fun _ => (0 : ℕ)
  h := by
    ext (S : Multiset (Multiset PEmpty))
    change natSum (S.map fun _ => (0 : ℕ)) = 0
    simp [natSum]

/-- The cell inclusion `∅ → Y`. -/
def fE : PEmpty ⟶ Y := ↾PEmpty.elim

theorem multiset_pEmpty (s : Multiset PEmpty) : s = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x => x.elim

theorem pushW : gE ≫ pushInl Y = comMonadStructure.free.map (fE Y) ≫ pushInr Y := by
  ext (s : Multiset PEmpty)
  change ((0 : ℕ), (0 : Multiset Y)) = ((0 : ℕ), Multiset.map (fE Y) s)
  rw [multiset_pEmpty s]
  rfl

variable {Y}

theorem alg_assoc (B : comMonadStructure.Algebra) (Z : Multiset (Multiset B.A)) :
    B.a (Multiset.bind Z id) = B.a (Z.map B.a) :=
  ConcreteCategory.congr_hom (C := Type) B.assoc Z

theorem alg_unit (B : comMonadStructure.Algebra) (b : B.A) : B.a ({b} : Multiset B.A) = b :=
  ConcreteCategory.congr_hom (C := Type) B.unit b

theorem alg_hom {B B' : comMonadStructure.Algebra} (φ : B ⟶ B') (t : Multiset B.A) :
    B'.a (t.map φ.f) = φ.f (B.a t) :=
  ConcreteCategory.congr_hom (C := Type) φ.h t

theorem alg_add (B : comMonadStructure.Algebra) (X₁ X₂ : Multiset B.A) :
    B.a (X₁ + X₂) = B.a ({B.a X₁, B.a X₂} : Multiset B.A) := by
  have := alg_assoc B {X₁, X₂}
  simp only [Multiset.insert_eq_cons] at this
  refine Eq.trans (congrArg B.a ?_) (this.trans (congrArg B.a ?_))
  · simp [Multiset.bind]
    rfl
  · rfl

/-- The map out of the pushout: `(a, t) ↦ [l a, r t]`. -/
def pushDescF (s : PushoutCocone gE (comMonadStructure.free.map (fE Y))) (p : ℕ × Multiset Y) :
    s.pt.A :=
  s.pt.a ({s.inl.f p.1, s.inr.f p.2} : Multiset s.pt.A)

theorem bind_pair {α β γ : Type} (l : α → γ) (r : β → γ) (S : Multiset (α × β)) :
    Multiset.bind (S.map fun p => ({l p.1, r p.2} : Multiset γ)) id =
      (S.map Prod.fst).map l + (S.map Prod.snd).map r := by
  induction S using Multiset.induction_on with
  | empty => rfl
  | cons p S ih =>
    rw [Multiset.map_cons, Multiset.cons_bind, ih]
    simp only [id, Multiset.insert_eq_cons, ← Multiset.singleton_add,
      Multiset.map_add, Multiset.map_singleton]
    abel

/-- The map out of `ℕ × Multiset Y` of `Com`-algebras given by a cocone. -/
def pushDesc (s : PushoutCocone gE (comMonadStructure.free.map (fE Y))) : pushAlg Y ⟶ s.pt where
  f := ↾pushDescF s
  h := by
    ext (S : Multiset (ℕ × Multiset Y))
    change s.pt.a (S.map (pushDescF s)) = pushDescF s (pushA Y S)
    have e : S.map (pushDescF s) =
        (S.map fun p => ({s.inl.f p.1, s.inr.f p.2} : Multiset s.pt.A)).map s.pt.a := by
      exact (Multiset.map_map _ _ S).symm
    rw [e, ← alg_assoc]
    refine (congrArg s.pt.a (bind_pair _ _ S)).trans ?_
    rw [alg_add]
    simp only [pushDescF, pushA]
    have hj : (comMonadStructure.free.obj Y).a (S.map Prod.snd) = (S.map Prod.snd).join := by
      change (Multiset.map id (S.map Prod.snd)).join = _
      rw [Multiset.map_id]
    erw [alg_hom s.inl, alg_hom s.inr, hj]
    rfl

theorem pushDesc_inl (s : PushoutCocone gE (comMonadStructure.free.map (fE Y))) :
    pushInl Y ≫ pushDesc s = s.inl := by
  ext a
  change s.pt.a ({s.inl.f a, s.inr.f (0 : Multiset Y)} : Multiset s.pt.A) = s.inl.f a
  have h0 : s.inr.f (0 : Multiset Y) = s.pt.a (0 : Multiset s.pt.A) := by
    have := alg_hom s.inr (0 : Multiset (Multiset Y))
    exact this.symm
  have h1 : s.pt.a ({s.inl.f a} : Multiset s.pt.A) = s.inl.f a := alg_unit _ _
  have h2 := alg_add s.pt ({s.inl.f a} : Multiset s.pt.A) 0
  rw [h1, add_zero, h1] at h2
  rw [h0]
  exact h2.symm

theorem pushDesc_inr (s : PushoutCocone gE (comMonadStructure.free.map (fE Y))) :
    pushInr Y ≫ pushDesc s = s.inr := by
  ext (t : Multiset Y)
  change s.pt.a ({s.inl.f (0 : ℕ), s.inr.f t} : Multiset s.pt.A) = s.inr.f t
  have h0 : s.inl.f (0 : ℕ) = s.pt.a (0 : Multiset s.pt.A) := (alg_hom s.inl (0 : Multiset ℕ)).symm
  have h1 : s.pt.a ({s.inr.f t} : Multiset s.pt.A) = s.inr.f t := alg_unit _ _
  have h2 := alg_add s.pt 0 ({s.inr.f t} : Multiset s.pt.A)
  rw [h1, zero_add, h1] at h2
  rw [h0]
  exact h2.symm

theorem pushDesc_uniq (s : PushoutCocone gE (comMonadStructure.free.map (fE Y)))
    (m : pushAlg Y ⟶ s.pt) (hl : pushInl Y ≫ m = s.inl) (hr : pushInr Y ≫ m = s.inr) :
    m = pushDesc s := by
  have hl' : ∀ a : ℕ, m.f ((a, 0) : ℕ × Multiset Y) = s.inl.f a := fun a =>
    ConcreteCategory.congr_hom (C := Type) (congrArg Monad.Algebra.Hom.f hl) a
  have hr' : ∀ t : Multiset Y, m.f ((0, t) : ℕ × Multiset Y) = s.inr.f t := fun t =>
    ConcreteCategory.congr_hom (C := Type) (congrArg Monad.Algebra.Hom.f hr) t
  ext (p : ℕ × Multiset Y)
  have hp : pushA Y ({(p.1, 0), (0, p.2)} : Multiset (ℕ × Multiset Y)) = p := by
    simp [pushA]
  have := alg_hom m ({(p.1, 0), (0, p.2)} : Multiset (ℕ × Multiset Y))
  change m.f p = s.pt.a ({s.inl.f p.1, s.inr.f p.2} : Multiset s.pt.A)
  rw [← hl', ← hr']
  refine Eq.trans ?_ this.symm
  exact congrArg m.f hp.symm

/-- `ℕ × Multiset Y` is the pushout `ℕ ∪_{Com[∅]} Com[Y]` of `Com`-algebras. -/
def pushIsColimit : IsColimit (PushoutCocone.mk (pushInl Y) (pushInr Y) (pushW Y)) :=
  PushoutCocone.IsColimit.mk _ pushDesc pushDesc_inl pushDesc_inr pushDesc_uniq

instance hasPushoutCom : HasPushout gE (comMonadStructure.free.map (fE Y)) :=
  HasColimit.mk ⟨_, pushIsColimit⟩

/-- The chosen pushout is `ℕ × Multiset Y`. -/
def pushIso : pushout gE (comMonadStructure.free.map (fE Y)) ≅ pushAlg Y :=
  (colimit.isColimit _).coconePointUniqueUpToIso pushIsColimit

theorem pushIso_hom_inv (x : (pushout gE (comMonadStructure.free.map (fE Y))).A) :
    (pushIso (Y := Y)).inv.f ((pushIso (Y := Y)).hom.f x) = x :=
  ConcreteCategory.congr_hom (C := Type) (congrArg Monad.Algebra.Hom.f pushIso.hom_inv_id) x

theorem pushIso_inv_hom (x : ℕ × Multiset Y) :
    (pushIso (Y := Y)).hom.f ((pushIso (Y := Y)).inv.f x) = x :=
  ConcreteCategory.congr_hom (C := Type) (congrArg Monad.Algebra.Hom.f pushIso.inv_hom_id) x

variable (n : ℕ)

/-- The sum `Com_n[ℕ] = Multiset ℕ → ℕ`, as a map to `ℕ` with the trivial `Σₙ`-action. -/
def envπ : (comModule n).toRightModule.F.obj natComAlgebra.A ⟶
    Action.trivial (Equiv.Perm (Fin n)) ℕ :=
  ⟨↾natSum, fun _ => rfl⟩

/-- `U_nℕ = ℕ`: the coequalizer of `Com_n(α), m : Com_n[Com[ℕ]] ⇉ Com_n[ℕ]` is split by
`a ↦ {a}` and `s ↦ {s}`. -/
def envSplit : IsSplitCoequalizer ((comModule n).toRightModule.F.map natComAlgebra.a)
    ((comModule n).toRightModule.act.app natComAlgebra.A) (envπ n) where
  rightSection := ⟨↾fun a : ℕ => ({a} : Multiset ℕ), fun _ => rfl⟩
  leftSection := ⟨↾fun s : Multiset ℕ => ({s} : Multiset (Multiset ℕ)), fun _ => rfl⟩
  condition := Action.Hom.ext (by
    ext (S : Multiset (Multiset ℕ))
    exact (sum_bind_id S).symm)
  rightSection_π := Action.Hom.ext (by
    ext (a : ℕ)
    exact Multiset.sum_singleton (M := ℕ) a)
  leftSection_bottom := Action.Hom.ext (by
    ext (s : Multiset ℕ)
    exact Multiset.singleton_bind s id)
  leftSection_top := Action.Hom.ext (by
    ext (s : Multiset ℕ)
    rfl)

/-- `U_nℕ ≅ ℕ` (trivial `Σₙ`-action). -/
def envIso : (comModule n).envelope natComAlgebra ≅ Action.trivial (Equiv.Perm (Fin n)) ℕ :=
  (colimit.isColimit _).coconePointUniqueUpToIso (envSplit n).isCoequalizer

/-- The value in `ℕ` of a point of `U_nℕ`. -/
def uval (u : ((comModule n).envelope natComAlgebra).V) : ℕ := (envIso n).hom.hom u

theorem uval_inv (a : ℕ) : uval n ((envIso n).inv.hom a) = a :=
  ConcreteCategory.congr_hom (C := Type)
    (congrArg Action.Hom.hom (envIso n).inv_hom_id) a

theorem uval_injective : Function.Injective (uval n) := fun u u' h => by
  have e : ∀ u, (envIso n).inv.hom (uval n u) = u := fun u =>
    ConcreteCategory.congr_hom (C := Type) (congrArg Action.Hom.hom (envIso n).hom_inv_id) u
  rw [← e u, ← e u', h]

theorem rho_envelope (σ : Equiv.Perm (Fin n)) (u : ((comModule n).envelope natComAlgebra).V) :
    ((comModule n).envelope natComAlgebra).ρ σ u = u :=
  uval_injective n (ConcreteCategory.congr_hom (C := Type) ((envIso n).hom.comm σ) u)

/-- `U_kℕ ∧_{Σₖ} −`. -/
abbrev cbal (k : ℕ) := Action.balancedTensor ((comModule k).envelope natComAlgebra)

/-- The diagram over `Σₖ` whose colimit is `U_kℕ ∧_{Σₖ} Y^k`. -/
abbrev cdiag (k : ℕ) : SingleObj (Equiv.Perm (Fin k)) ⥤ Type :=
  (Action.functorCategoryEquivalence Type _).functor.obj
    ((tensorLeft ((comModule k).envelope natComAlgebra)).obj (powAction Y k).toAction)

variable (Y) in
/-- The cell map `U_kℕ ∧_{Σₖ} Y^k → ℕ × Multiset Y`, `[u, y] ↦ (u, {y₀, …, y_{k-1}})`. -/
def cellMap (k : ℕ) : (cbal k).obj (powAction Y k).toAction ⟶ ℕ × Multiset Y :=
  colimit.desc (cdiag (Y := Y) k)
    { pt := ℕ × Multiset Y
      ι :=
        { app := fun _ => ↾fun p : ((comModule k).envelope natComAlgebra).V ×
              rightTensorPow Y k => (uval k p.1, (lst k p.2 : Multiset Y))
          naturality := fun _ _ γ => by
            ext ⟨u, q⟩
            change (uval k (((comModule k).envelope natComAlgebra).ρ γ u),
              (lst k (powOfFun Y k (powToFun Y k q ∘ (γ : Equiv.Perm (Fin k)).symm)) :
                Multiset Y)) = (uval k u, (lst k q : Multiset Y))
            rw [rho_envelope, lst_powOfFun]
            exact Prod.ext rfl (Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm _ _)) } }

theorem cellMap_ι (k : ℕ) (u : ((comModule k).envelope natComAlgebra).V)
    (q : rightTensorPow Y k) :
    cellMap Y k (colimit.ι (cdiag (Y := Y) k) (SingleObj.star _)
      ((u, q) : ((comModule k).envelope natComAlgebra).V × rightTensorPow Y k)) =
      (uval k u, (lst k q : Multiset Y)) :=
  ConcreteCategory.congr_hom (C := Type) (colimit.ι_desc _ _) _

theorem cellMap_card (k : ℕ) (b : (cbal k).obj (powAction Y k).toAction) :
    Multiset.card (cellMap Y k b).2 = k := by
  obtain ⟨⟨⟩, ⟨u, q⟩, rfl⟩ := Types.jointly_surjective' b
  refine (congrArg (fun p => Multiset.card (p : ℕ × Multiset Y).2) (cellMap_ι k u q)).trans ?_
  exact (Multiset.coe_card _).trans (lst_length k q)

theorem cellMap_injective (k : ℕ) : Function.Injective (cellMap Y k) := by
  intro b b' h
  obtain ⟨⟨⟩, ⟨u, q⟩, rfl⟩ := Types.jointly_surjective' b
  obtain ⟨⟨⟩, ⟨u', q'⟩, rfl⟩ := Types.jointly_surjective' b'
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((cellMap_ι k u q).symm.trans (h.trans (cellMap_ι k u' q')))
  obtain rfl : u = u' := uval_injective k h1
  obtain ⟨σ, hσ⟩ := exists_perm_of_ofFn (powToFun Y k q) (powToFun Y k q') h2
  have e : (cdiag (Y := Y) k).map (X := SingleObj.star _) (Y := SingleObj.star _) σ.symm
      ((u, q) : ((comModule k).envelope natComAlgebra).V × rightTensorPow Y k) = (u, q') := by
    change (((comModule k).envelope natComAlgebra).ρ σ.symm u,
      powOfFun Y k (powToFun Y k q ∘ σ.symm.symm)) = (u, q')
    rw [rho_envelope, Equiv.symm_symm, ← hσ]
    exact congrArg _ (powOfFun_powToFun Y k q')
  have w := ConcreteCategory.congr_hom (C := Type)
    (colimit.w (cdiag (Y := Y) k) (j := SingleObj.star _) (j' := SingleObj.star _) σ.symm)
    ((u, q) : ((comModule k).envelope natComAlgebra).V × rightTensorPow Y k)
  exact w.symm.trans (congrArg _ e)

theorem cellMap_surj (k : ℕ) (a : ℕ) (t : Multiset Y) (h : Multiset.card t = k) :
    ∃ b, cellMap Y k b = (a, t) := by
  subst h
  refine ⟨colimit.ι (cdiag (Y := Y) _) (SingleObj.star _)
    (((envIso _).inv.hom a, powOfFun Y _ (entries t)) :
      ((comModule _).envelope natComAlgebra).V × rightTensorPow Y _), ?_⟩
  refine (cellMap_ι _ _ _).trans ?_
  rw [uval_inv, lst_powOfFun, ofFn_entries]

theorem latching_isEmpty (n : ℕ) : IsEmpty (cubePermAction (fE Y) (n + 1)).latching.V := by
  constructor
  intro x
  obtain ⟨S, w, -⟩ := Types.jointly_surjective' x
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S.1 := by
    by_contra h
    exact S.2 (Finset.eq_univ_iff_forall.2 fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have c := piToFun (n + 1)
    (fun i => (ComposableArrows.mk₁ (fE Y)).obj ((subsetIndicator i).obj S.1)) w i
  have e : (subsetIndicator i).obj S.1 = 0 := if_neg hi
  revert c
  rw [e]
  exact fun c => (c : PEmpty).elim

instance isEmpty_balLatching (n : ℕ) :
    IsEmpty ((cbal (n + 1)).obj (cubePermAction (fE Y) (n + 1)).latching) := by
  have := latching_isEmpty (Y := Y) n
  constructor
  intro x
  obtain ⟨⟨⟩, ⟨u, q⟩, -⟩ := Types.jointly_surjective' x
  exact IsEmpty.false (α := (cubePermAction (fE Y) (n + 1)).latching.V) q

/-- `U_{n+1}ℕ ∧_{Σ_{n+1}} Q^{n+1}(∅ → Y)` is initial: the cube has `∅` at every vertex but `⊤`. -/
def isInitialBalLatching (n : ℕ) :
    IsInitial ((cbal (n + 1)).obj (cubePermAction (fE Y) (n + 1)).latching) :=
  IsInitial.ofUniqueHom (fun _ => ↾fun x => (IsEmpty.false x).elim)
    (fun _ _ => by
      ext x
      exact (IsEmpty.false x).elim)

variable (Y) in
/-- The stages `A_n = ℕ ⊔ ⨆_{1 ≤ k ≤ n} U_kℕ ∧_{Σₖ} Y^k`. -/
def cstage : ℕ → Type
  | 0 => ℕ
  | n + 1 => cstage n ⊕ (cbal (n + 1)).obj (powAction Y (n + 1)).toAction

variable (Y) in
/-- The maps `A_n → ℕ × Multiset Y`. -/
def cstageTo : ∀ n, cstage Y n → ℕ × Multiset Y
  | 0 => fun a => (a, 0)
  | n + 1 => Sum.elim (cstageTo n) fun b => cellMap Y (n + 1) b

theorem cstageTo_card : ∀ (n : ℕ) (x : cstage Y n), Multiset.card (cstageTo Y n x).2 ≤ n
  | 0, _ => le_of_eq rfl
  | n + 1, Sum.inl x => (cstageTo_card n x).trans (Nat.le_succ n)
  | _ + 1, Sum.inr b => le_of_eq (cellMap_card _ b)

theorem cstageTo_injective : ∀ n, Function.Injective (cstageTo Y n)
  | 0 => fun a b h => congrArg Prod.fst h
  | n + 1 => Function.Injective.sumElim (cstageTo_injective n) (cellMap_injective _)
      fun x b h => by
        have h1 := cstageTo_card n x
        have h2 := cellMap_card (n + 1) b
        rw [show cstageTo Y n x = cellMap Y (n + 1) b from h, h2] at h1
        omega

theorem cstageTo_surj (p : ℕ × Multiset Y) : ∃ n x, cstageTo Y n x = p := by
  rcases hk : Multiset.card p.2 with _ | n
  · refine ⟨0, p.1, Prod.ext rfl ?_⟩
    exact (Multiset.card_eq_zero.1 hk).symm
  · obtain ⟨b, hb⟩ := cellMap_surj (n + 1) p.1 p.2 hk
    exact ⟨n + 1, Sum.inr b, hb⟩

theorem isPushout_initial {I A B : Type} (hI : IsInitial I) (φ : I ⟶ A) (ψ : I ⟶ B) :
    IsPushout φ ψ (↾(Sum.inl : A → A ⊕ B)) (↾(Sum.inr : B → A ⊕ B)) := by
  have h := (IsPushout.of_isColimit_binaryCofan_of_isInitial
    (Types.binaryCoproductColimit A B) hI).flip
  rw [hI.hom_ext φ (hI.to _), hI.hom_ext ψ (hI.to _)]
  exact h

variable (Y) in
/-- The maps `A_n → A ∪_{Com[∅]} Com[Y]`. -/
def ctoPushout (n : ℕ) : cstage Y n ⟶ (pushout gE (comMonadStructure.free.map (fE Y))).A :=
  (↾(cstageTo Y n)) ≫ (pushIso (Y := Y)).inv.f

theorem ctoPushout_injective (n : ℕ) : Function.Injective (ctoPushout Y n) := by
  intro x y h
  have h' := congrArg (pushIso (Y := Y)).hom.f h
  change (pushIso (Y := Y)).hom.f ((pushIso (Y := Y)).inv.f (cstageTo Y n x)) =
    (pushIso (Y := Y)).hom.f ((pushIso (Y := Y)).inv.f (cstageTo Y n y)) at h'
  rw [pushIso_inv_hom, pushIso_inv_hom] at h'
  exact cstageTo_injective n h'

theorem ctoPushout_map_add (a : ℕ) : ∀ (d : ℕ) (x : cstage Y a),
    ctoPushout Y (a + d) ((Functor.ofSequence fun n =>
      (↾(Sum.inl : cstage Y n → cstage Y (n + 1)))).map (homOfLE (Nat.le_add_right a d)) x) =
      ctoPushout Y a x
  | 0, x => by
    rw [show homOfLE (Nat.le_add_right a 0) = 𝟙 a from rfl, CategoryTheory.Functor.map_id]
    rfl
  | d + 1, x => by
    have e : homOfLE (Nat.le_add_right a (d + 1)) =
        homOfLE (Nat.le_add_right a d) ≫ homOfLE (Nat.le_succ (a + d)) := rfl
    rw [e, CategoryTheory.Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]
    exact ctoPushout_map_add a d x

theorem ctoPushout_map (a b : ℕ) (hab : a ≤ b) (x : cstage Y a) :
    ctoPushout Y b ((Functor.ofSequence fun n =>
      (↾(Sum.inl : cstage Y n → cstage Y (n + 1)))).map (homOfLE hab) x) = ctoPushout Y a x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ctoPushout_map_add a d x

variable (Y) in
/-- The filtration (6.9) of the pushout `ℕ ∪_{Com[∅]} Com[Y]` of `Com`-algebras (commutative
monoids) along the free cell `Com[∅] → Com[Y]`, for the commutative operad in `(Type, ×)`:
`A₀ = ℕ`, `A_{n+1} = A_n ⊔ U_{n+1}ℕ ∧_{Σ_{n+1}} Y^{n+1}` (the punctured cube of `∅ → Y` is empty,
so each square (6.9) is a coproduct), `U_{n+1}ℕ ≅ ℕ`, and `A_n ⊆ ℕ × Multiset Y` the part with
at most `n` letters of `Y`. -/
def comFiltration :
    MonoidalOperad.MonadStructure.PushoutFiltration comModule natComAlgebra (fE Y) gE where
  cubeAction n := cubePermAction (fE Y) n
  obj := cstage Y
  objZeroIso := Iso.refl _
  map _ := ↾Sum.inl
  attach n := (isInitialBalLatching (Y := Y) n).to _
  cell _ := ↾Sum.inr
  isPushout n := isPushout_initial (isInitialBalLatching (Y := Y) n) _ _
  toPushout := ctoPushout Y
  toPushout_zero := by
    have h : pushInl Y ≫ (pushIso (Y := Y)).inv =
        pushout.inl gE (comMonadStructure.free.map (fE Y)) :=
      IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) pushIsColimit
        WalkingSpan.left
    exact (Category.id_comp _).trans (congrArg Monad.Algebra.Hom.f h)
  map_toPushout _ := rfl
  isColimit := by
    refine Types.FilteredColimit.isColimitOf _ _ (fun x => ?_) (fun i j xi xj h => ?_)
    · obtain ⟨n, y, hy⟩ := cstageTo_surj ((pushIso (Y := Y)).hom.f x)
      refine ⟨n, y, ?_⟩
      change x = (pushIso (Y := Y)).inv.f (cstageTo Y n y)
      rw [hy, pushIso_hom_inv]
    · refine ⟨max i j, homOfLE (le_max_left i j), homOfLE (le_max_right i j), ?_⟩
      apply ctoPushout_injective (max i j)
      exact (ctoPushout_map i _ _ xi).trans (h.trans (ctoPushout_map j _ _ xj).symm)

/-- Schwede's filtration (6.9) for the commutative operad in `(Type, ×)`: the pushout
`ℕ ∪_{Com[∅]} Com[Bool] = ℕ × Multiset Bool` of commutative monoids along the free cell on two
generators, `A_n` the elements with at most `n` letters; every stage is proper
(`comBoolFiltration_map_not_surjective`). -/
def comBoolFiltration :
    MonoidalOperad.MonadStructure.PushoutFiltration comModule natComAlgebra (fE Bool) gE :=
  comFiltration Bool

theorem comBoolFiltration_map_not_surjective (n : ℕ) :
    ¬ Function.Surjective (comBoolFiltration.map n) := by
  intro h
  obtain ⟨b, -⟩ := cellMap_surj (Y := Bool) (n + 1) 0 (Multiset.replicate (n + 1) true)
    (Multiset.card_replicate _ _)
  obtain ⟨x, hx⟩ := h (Sum.inr b)
  cases hx

end ComFiltration

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure

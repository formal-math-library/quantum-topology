/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Internal/Types/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Canon.AlgebraicTopology.Spectrum.THH.CyclicBar
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.THH.CyclicBar

variable (M : Type) [Monoid M]

attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- A monoid `M` as a monoid object of `(Type, ×, PUnit)`. -/
instance monObj : MonObj M where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by cat_disch
  mul_one := by cat_disch
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; simp [_root_.mul_assoc]

/-- Chains of `SingleObj Mᵐᵒᵖ` of length `n`. -/
abbrev Chain (n : ℕ) : Type := ComposableArrows (SingleObj Mᵐᵒᵖ) n

variable {M}

/-- An arrow of a chain depends only on its endpoints. -/
theorem map_congr {n : ℕ} (F : Chain M n) {p q p' q' : Fin (n + 1)} (f : p ⟶ q) (g : p' ⟶ q')
    (hp : (p : ℕ) = p') (hq : (q : ℕ) = q') : @Eq Mᵐᵒᵖ (F.map f) (F.map g) := by
  obtain rfl : p = p' := Fin.ext hp
  obtain rfl : q = q' := Fin.ext hq
  rw [Subsingleton.elim f g]

/-- An arrow of a chain between equal endpoints is `1`. -/
theorem map_eq_one {n : ℕ} (F : Chain M n) {p q : Fin (n + 1)} (f : p ⟶ q)
    (h : (p : ℕ) = q) : @Eq Mᵐᵒᵖ (F.map f) 1 := by
  obtain rfl : p = q := Fin.ext h
  rw [Subsingleton.elim f (𝟙 p), F.map_id]
  rfl

/-- An arrow of a chain is the product of the two halves of any subdivision. -/
theorem map_split {n : ℕ} (F : Chain M n) {p q r : Fin (n + 1)} (f : p ⟶ r) (g : p ⟶ q)
    (h : q ⟶ r) : @Eq Mᵐᵒᵖ (F.map f) (@HMul.hMul Mᵐᵒᵖ Mᵐᵒᵖ Mᵐᵒᵖ _ (F.map h) (F.map g)) := by
  rw [Subsingleton.elim f (g ≫ h), F.map_comp]
  rfl

/-- Composition in `SingleObj Mᵐᵒᵖ` as multiplication in `Mᵐᵒᵖ`. -/
theorem comp_eq {x y z : SingleObj Mᵐᵒᵖ} (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g = @HMul.hMul Mᵐᵒᵖ Mᵐᵒᵖ Mᵐᵒᵖ _ g f := rfl

/-- Identities in `SingleObj Mᵐᵒᵖ` are `1`. -/
theorem id_eq_one (x : SingleObj Mᵐᵒᵖ) : @Eq Mᵐᵒᵖ (𝟙 x) 1 := rfl

/-- Chains with the same consecutive arrows are equal. -/
theorem chain_ext {n : ℕ} {F G : Chain M n}
    (h : ∀ (i : ℕ) (hi : i < n), @Eq Mᵐᵒᵖ (F.map' i (i + 1)) (G.map' i (i + 1))) : F = G :=
  ComposableArrows.ext (fun _ => rfl) fun i hi => (h i hi).trans (by simp)

/-- The arrows of a whiskered chain. -/
theorem whisker_map {k n : ℕ} (G : Chain M n) (Φ : Fin (k + 1) ⥤ Fin (n + 1)) {p q : Fin (k + 1)}
    (f : p ⟶ q) : (G.whiskerLeft Φ).map f = G.map (Φ.map f) := rfl

/-- The arrows of a chain with its last arrow dropped. -/
theorem δlast_map {n : ℕ} (G : Chain M (n + 1)) {p q : Fin (n + 1)} (f : p ⟶ q) :
    @Eq Mᵐᵒᵖ ((ComposableArrows.δlast G).map f) (G.map (homOfLE (Fin.castSucc_le_castSucc_iff.2
      (leOfHom f)))) := rfl

/-- The arrows `p → q` of `G.precomp m` with `p ≥ 1` are arrows of `G`. -/
theorem precomp_map_succ {n : ℕ} (G : Chain M n) (m : Mᵐᵒᵖ) {p q : Fin (n + 2)} (f : p ⟶ q)
    (a b : ℕ) (hp : (p : ℕ) = a + 1) (hq : (q : ℕ) = b + 1) (hab : a ≤ b) (hb : b ≤ n) :
    @Eq Mᵐᵒᵖ ((G.precomp (X := SingleObj.star _) m).map f) (G.map' a b) := by
  obtain ⟨p, hp'⟩ := p
  obtain ⟨q, hq'⟩ := q
  simp only at hp hq
  subst hp hq
  rfl

/-- The arrows `0 → q` of `G.precomp m` with `q ≥ 1` are `m` followed by `G`. -/
theorem precomp_map_zero {n : ℕ} (G : Chain M n) (m : Mᵐᵒᵖ) {p q : Fin (n + 2)} (f : p ⟶ q)
    (b : ℕ) (hp : (p : ℕ) = 0) (hq : (q : ℕ) = b + 1) (hb : b ≤ n) :
    @Eq Mᵐᵒᵖ ((G.precomp (X := SingleObj.star _) m).map f)
      (@HMul.hMul Mᵐᵒᵖ Mᵐᵒᵖ Mᵐᵒᵖ _ (G.map' 0 b) m) := by
  obtain ⟨p, hp'⟩ := p
  obtain ⟨q, hq'⟩ := q
  simp only at hp hq
  subst hp hq
  cases b with
  | zero =>
    rw [G.map'_self 0 (by omega)]
    exact (one_mul m).symm
  | succ b => rfl

/-- The face and cyclic operators commute up to a shift: if `θ 0 = 0` and
`θ (a + 1) = θ' a + 1` with `θ'` keeping the last vertex, then `θ^* t = t θ'^*`. -/
theorem map_cyclicOperator {k n : ℕ} (θ θ' : Fin (k + 2) →o Fin (n + 2))
    (h0 : ∀ h : 0 < k + 2, (θ ⟨0, h⟩ : ℕ) = 0)
    (hs : ∀ (a : ℕ) (h : a + 1 < k + 2), (θ ⟨a + 1, h⟩ : ℕ) = θ' ⟨a, by omega⟩ + 1)
    (hl : ∀ h : k + 1 < k + 2, (θ' ⟨k + 1, h⟩ : ℕ) = n + 1)
    (x : Monoid.CyclicBarSimplex M (n + 1)) :
    Monoid.CyclicBarSimplex.map θ (Monoid.cyclicOperator M x) =
      Monoid.cyclicOperator M (Monoid.CyclicBarSimplex.map θ' x) := by
  obtain ⟨F, m⟩ := x
  have hle (a : ℕ) (h : a + 1 < k + 2) : (θ' ⟨a, by omega⟩ : ℕ) ≤ n := by
    have := hs a h; have := (θ ⟨a + 1, h⟩).2; omega
  simp only [Monoid.cyclicOperator, Monoid.CyclicBarSimplex.map]
  refine Prod.ext (chain_ext fun j hj => ?_) ?_
  · cases j with
    | zero =>
      dsimp only [ComposableArrows.map']
      rw [whisker_map]
      refine (precomp_map_zero _ _ _ (θ' ⟨0, by omega⟩) (h0 _) (hs 0 (by omega))
        (hle 0 (by omega))).trans ((precomp_map_zero _ _ _ 0 rfl rfl (Nat.zero_le _)).trans ?_).symm
      rw [ComposableArrows.map'_self _ 0 (by omega), comp_eq, comp_eq,
        map_eq_one F (homOfLE (Fin.le_last (θ' (Fin.last _)))) (hl _), id_eq_one,
        one_mul, mul_one]
      exact congrArg (· * m) (map_congr F _ _ (by simp) (by simp))
    | succ j =>
      dsimp only [ComposableArrows.map']
      rw [whisker_map]
      refine (precomp_map_succ _ _ _ (θ' ⟨j, by omega⟩) (θ' ⟨j + 1, by omega⟩) (hs j (by omega))
        (hs (j + 1) (by omega)) (θ'.monotone (by simp [Fin.le_def])) (hle (j + 1) (by omega))).trans
        ((precomp_map_succ _ _ _ j (j + 1) rfl rfl (by omega) (by omega)).trans ?_).symm
      exact map_congr F _ _ (by simp) (by simp)
  · dsimp only [ComposableArrows.map']
    have hk : (θ' ⟨k, by omega⟩ : ℕ) ≤ n := hle k (by omega)
    have h0' : ((0 : Fin (n + 2)) : ℕ) = θ 0 := by
      have := h0 (by omega); simp only [Fin.zero_eta] at this; simp [this]
    rw [comp_eq, comp_eq, map_eq_one _ (homOfLE (Fin.zero_le (θ 0))) h0', one_mul,
      precomp_map_succ _ _ (homOfLE (Fin.le_last (θ (Fin.last (k + 1))))) (θ' ⟨k, by omega⟩) n
        (hs k (by omega)) rfl hk le_rfl, whisker_map]
    refine Eq.trans ?_ ((map_split F (homOfLE (show θ' ⟨k, by omega⟩ ≤ ⟨n + 1, by omega⟩ from
      Fin.le_def.2 (by simp only; omega))) (homOfLE (show θ' ⟨k, by omega⟩ ≤ ⟨n, by omega⟩ from hk))
        (homOfLE (show (⟨n, by omega⟩ : Fin (n + 2)) ≤ ⟨n + 1, by omega⟩ from
          Nat.le_succ n))).symm.trans (map_congr F _ _ (by simp) (by simp [hl])))
    exact congrArg₂ (· * ·) (map_congr F _ _ (by simp) (by simp))
      (map_congr F _ _ (by simp) (by simp))

/-- The values of the coface `δ i`. -/
theorem δ_val {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom a : ℕ) = if (a : ℕ) < i then (a : ℕ) else (a : ℕ) + 1 := by
  change ((i.succAbove a : Fin (n + 2)) : ℕ) = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- The values of the codegeneracy `σ i`. -/
theorem σ_val {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2)) :
    ((SimplexCategory.σ i).toOrderHom a : ℕ) = if (a : ℕ) ≤ i then (a : ℕ) else (a : ℕ) - 1 := by
  change ((i.predAbove a : Fin (n + 1)) : ℕ) = _
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_pred, Fin.coe_castPred] <;> omega

variable (M) in
/-- The cyclic bar construction `B^cyc_• M` of a discrete monoid, as a simplicial set:
`(m₀; m₁, …, mₙ)` in degree `n`, `θ^*` as in `Monoid.CyclicBarSimplex.map`. -/
def cyclicBarSSet : SimplicialObject Type where
  obj n := Monoid.CyclicBarSimplex M n.unop.len
  map f := ↾(Monoid.CyclicBarSimplex.map f.unop.toOrderHom)
  map_id n := by
    ext ⟨F, m₀⟩
    refine Prod.ext rfl ?_
    change (Monoid.CyclicBarSimplex.map (𝟙 n).unop.toOrderHom (F, m₀)).2 = m₀
    simp only [Monoid.CyclicBarSimplex.map]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  map_comp {a _ _} f g := by
    ext ⟨F, m₀⟩
    refine Prod.ext rfl ?_
    change (Monoid.CyclicBarSimplex.map (f ≫ g).unop.toOrderHom (F, m₀)).2 =
      (Monoid.CyclicBarSimplex.map g.unop.toOrderHom
        (Monoid.CyclicBarSimplex.map f.unop.toOrderHom (F, m₀))).2
    simp only [Monoid.CyclicBarSimplex.map, ComposableArrows.whiskerLeft, Functor.comp_map,
      Category.assoc]
    erw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
    rfl

/-- The consecutive arrows `m₁ ⊗ (m₂ ⊗ ⋯ ⊗ 𝟙)` of a chain. -/
def toPow (n : ℕ) (F : Chain M n) : MonObj.tensorPow M n :=
  match n, F with
  | 0, _ => PUnit.unit
  | n + 1, F => (MulOpposite.unop (F.map' 0 1), toPow n F.δ₀)

/-- The chain with consecutive arrows `m₁, m₂, …`. -/
def ofPow (n : ℕ) (x : MonObj.tensorPow M n) : Chain M n :=
  match n, x with
  | 0, _ => ComposableArrows.mk₀ (SingleObj.star _)
  | n + 1, x => (ofPow n (x : M × MonObj.tensorPow M n).2).precomp (X := SingleObj.star _)
      (MulOpposite.op (x : M × MonObj.tensorPow M n).1)

/-- `toPow` undoes `ofPow`. -/
theorem toPow_ofPow (n : ℕ) (x : MonObj.tensorPow M n) : toPow n (ofPow n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih _)

/-- `ofPow` undoes `toPow`. -/
theorem ofPow_toPow (n : ℕ) (F : Chain M n) : ofPow n (toPow n F) = F := by
  induction n with
  | zero => exact ComposableArrows.ext₀ rfl
  | succ n ih =>
    refine chain_ext fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i =>
      change @Eq Mᵐᵒᵖ ((ofPow n (toPow n F.δ₀)).map' i (i + 1)) _
      rw [ih]
      rfl

variable (M) in
/-- `B^cyc_n M ≃ M^{⊗(n+1)}`, `(m₀; m₁, …, mₙ) ↦ m₀ ⊗ m₁ ⊗ ⋯ ⊗ mₙ ⊗ 𝟙`. -/
def simplexEquiv (n : ℕ) : Monoid.CyclicBarSimplex M n ≃ MonObj.tensorPow M (n + 1) where
  toFun x := (x.2.unop, toPow n x.1)
  invFun x := (ofPow n (x : M × MonObj.tensorPow M n).2, MulOpposite.op (x : M × _).1)
  left_inv x := Prod.ext (ofPow_toPow n x.1) rfl
  right_inv x := Prod.ext rfl (toPow_ofPow n (x : M × _).2)

/-- Appending the last arrow to the chain with it dropped. -/
theorem tensorPowAppend_toPow (n : ℕ) (F : Chain M (n + 1)) :
    (MonObj.tensorPowAppend M n).hom ((toPow n (ComposableArrows.δlast F),
      MulOpposite.unop (F.map' n (n + 1))) : MonObj.tensorPow M n ⊗ M) = toPow (n + 1) F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (ComposableArrows.δlast F).δ₀ = ComposableArrows.δlast F.δ₀ :=
      chain_ext fun i hi => map_congr F _ _ (by simp) (by simp)
    have := ih F.δ₀
    rw [← h] at this
    exact Prod.ext rfl this

/-- The cyclic bar construction of a discrete monoid `M`, a monoid object of `(Type, ×)`:
`[n] ↦ M^{⊗(n+1)}` with the simplicial operators and the cyclic operator of `B^cyc_• M`. -/
def cyclicBarOfMonoid : MonObj.CyclicBar M where
  obj := cyclicBarSSet M
  t n := ↾(Monoid.cyclicOperator M (n := n))
  iso n := (simplexEquiv M n).toIso
  δ_zero n := by
    ext ⟨F, m⟩
    apply (simplexEquiv M n).injective
    change Chain M (n + 1) at F
    change (simplexEquiv M n) (Monoid.CyclicBarSimplex.map (SimplexCategory.δ 0).toOrderHom
        ((F, m) : Monoid.CyclicBarSimplex M (n + 1))) =
      (simplexEquiv M n) ((simplexEquiv M n).symm
        ((m.unop * MulOpposite.unop (F.map' 0 1), toPow n F.δ₀) : M × MonObj.tensorPow M n))
    refine Eq.trans ?_ (Equiv.apply_symm_apply (simplexEquiv M n) _).symm
    refine Prod.ext ?_ (congrArg (toPow n) (chain_ext fun i hi => map_congr F _ _ ?_ ?_))
    · change MulOpposite.unop (@HMul.hMul Mᵐᵒᵖ Mᵐᵒᵖ Mᵐᵒᵖ _
        (@HMul.hMul Mᵐᵒᵖ Mᵐᵒᵖ Mᵐᵒᵖ _ (F.map _) m) (F.map _)) = _
      rw [map_eq_one F (homOfLE (Fin.le_last ((SimplexCategory.δ 0).toOrderHom (Fin.last n))))
        (by simp [δ_val]), mul_one, MulOpposite.unop_mul]
      exact congrArg (MulOpposite.unop m * ·) (congrArg MulOpposite.unop (map_congr F _ _ (by simp)
        (by simp [δ_val])))
    all_goals simp [δ_val]
  σ_zero n := by
    ext ⟨F, m⟩
    apply (simplexEquiv M (n + 1)).injective
    change Chain M n at F
    change (simplexEquiv M (n + 1))
        (Monoid.CyclicBarSimplex.map (SimplexCategory.σ 0).toOrderHom
          ((F, m) : Monoid.CyclicBarSimplex M n)) =
      (simplexEquiv M (n + 1)) ((simplexEquiv M (n + 1)).symm
        ((m.unop, ((1 : M), toPow n F)) : M × M × MonObj.tensorPow M n))
    refine Eq.trans ?_ (Equiv.apply_symm_apply (simplexEquiv M (n + 1)) _).symm
    refine Prod.ext ?_ (Prod.ext ?_ (congrArg (toPow n) (chain_ext fun i hi =>
      map_congr F _ _ ?_ ?_)))
    · change MulOpposite.unop (@HMul.hMul Mᵐᵒᵖ Mᵐᵒᵖ Mᵐᵒᵖ _
        (@HMul.hMul Mᵐᵒᵖ Mᵐᵒᵖ Mᵐᵒᵖ _ (F.map _) m) (F.map _)) = _
      rw [map_eq_one F (homOfLE (Fin.le_last ((SimplexCategory.σ 0).toOrderHom (Fin.last (n + 1)))))
        (by simp [σ_val]), map_eq_one F (homOfLE (Fin.zero_le ((SimplexCategory.σ 0).toOrderHom 0)))
        (by simp [σ_val]), mul_one, one_mul]
    · change MulOpposite.unop (F.map _) = 1
      rw [map_eq_one F _ (by simp [σ_val])]
      rfl
    all_goals simp
  t_rotate n := by
    ext ⟨F, m⟩
    cases n with
    | zero => rfl
    | succ n =>
      change (MonObj.tensorPowAppend M (n + 1)).hom
        (((m.unop, toPow n (ComposableArrows.δlast F)), MulOpposite.unop (F.map' n (n + 1))) :
          MonObj.tensorPow M (n + 1) ⊗ M) = (m.unop, toPow (n + 1) F)
      exact Prod.ext rfl (tensorPowAppend_toPow n F)
  t_δ n i := by
    ext x
    cases n with
    | zero =>
      obtain ⟨F, m⟩ := x
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      change Chain M 1 at F
      refine Prod.ext (ComposableArrows.ext₀ rfl) ?_
      change (Monoid.CyclicBarSimplex.map (SimplexCategory.δ 1).toOrderHom
          (((ComposableArrows.δlast F).precomp (X := SingleObj.star _) m, F.map' 0 1) :
            Monoid.CyclicBarSimplex M 1)).2 =
        (Monoid.CyclicBarSimplex.map (SimplexCategory.δ 0).toOrderHom
          ((F, m) : Monoid.CyclicBarSimplex M 1)).2
      simp only [Monoid.CyclicBarSimplex.map, comp_eq]
      rw [map_eq_one _ (homOfLE (Fin.zero_le ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)))
          (by simp [δ_val]),
        precomp_map_zero _ _ (homOfLE (Fin.le_last ((SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (Fin.last 0)))) 0 (by simp [δ_val]) (by simp) le_rfl,
        map_eq_one F (homOfLE (Fin.le_last ((SimplexCategory.δ (0 : Fin 2)).toOrderHom
          (Fin.last 0)))) (by simp [δ_val]),
        ComposableArrows.map'_self _ 0, id_eq_one, one_mul, one_mul, mul_one]
      exact congrArg (· * m) (map_congr F _ _ (by simp) (by simp [δ_val]))
    | succ n =>
      exact map_cyclicOperator (SimplexCategory.δ i.succ).toOrderHom
        (SimplexCategory.δ i.castSucc).toOrderHom
        (fun _ => by simp [δ_val])
        (fun a ha => by
          simp only [δ_val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
        (fun _ => by simp only [δ_val, Fin.val_castSucc]; split_ifs <;> omega) x
  t_σ n i := by
    ext x
    cases n with
    | zero => exact i.elim0
    | succ n =>
      exact map_cyclicOperator (SimplexCategory.σ i.succ).toOrderHom
        (SimplexCategory.σ i.castSucc).toOrderHom
        (fun _ => by simp [σ_val])
        (fun a ha => by
          simp only [σ_val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
        (fun _ => by simp only [σ_val, Fin.val_castSucc]; split_ifs <;> omega) x

/-- The cyclic bar construction of the symmetric group `S₃ = Perm (Fin 3)` (a non-commutative
monoid) in `(Type, ×)`: `[n] ↦ S₃^{n+1}`, `d₀(g₀, g₁, …) = (g₀g₁, …)`, `s₀` inserting `1`,
`t(g₀, …, gₙ) = (gₙ, g₀, …, gₙ₋₁)`; the space-level `THH` of `S₃` is its realisation.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 116 and Definition III.2.3;
Blumberg–Cohen–Schlichtkrull, Topological Hochschild homology of Thom spectra and the free loop
space, arXiv:0811.0553, §1; Blumberg–Mandell, Localization for THH(ku), arXiv:1111.4003. Catalogue:
ht-def-topological-hochschild-homology-4. -/
def perm3 : MonObj.CyclicBar (Equiv.Perm (Fin 3)) :=
  cyclicBarOfMonoid

end HT.Witnesses.AlgebraicTopology.Spectrum.THH.CyclicBar

import Canon.AlgebraicGeometry.Spectral.CartierDuality.Functor

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial
  SSet TypeCat

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)" => nerve (AsSmall.{u} FinBasedSet.Skel)

namespace HT.Witnesses.AlgebraicGeometry.Spectral.CartierDuality.Functor

section Nat

/-- Pushforward `(φ_* x)ⱼ = Σ_{φ i = j} xᵢ` of `x : ℕᵐ` along a based map. -/
def pushNat {m n : ℕ} (φ : Option (Fin m) → Option (Fin n)) (x : Fin m → ℕ) (j : Fin n) : ℕ :=
  ∑ i, if φ (some i) = some j then x i else 0

/-- Pushforward along the identity. -/
theorem pushNat_id {m : ℕ} (x : Fin m → ℕ) : pushNat id x = x := by
  funext j
  simp only [pushNat, id_eq, Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `[ψ o = k] c = Σⱼ [ψ j = k] [o = j] c` for a based `ψ`. -/
theorem ite_eq_sum_ite {m n : ℕ} {k : Fin n} (ψ : Option (Fin m) → Option (Fin n))
    (hψ : ψ none = none) (o : Option (Fin m)) (c : ℕ) :
    (if ψ o = some k then c else 0) =
      ∑ j, if ψ (some j) = some k then (if o = some j then c else 0) else 0 := by
  rcases o with _ | j0
  · simp only [hψ, reduceCtorEq, ↓reduceIte, ite_self, Finset.sum_const_zero]
  · simp only [Option.some_inj]
    rw [Finset.sum_eq_single j0 (fun j _ hj => by simp only [Ne.symm hj, ↓reduceIte, ite_self])
      (by simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, ite_eq_right_iff,
        IsEmpty.forall_iff])]
    simp only [↓reduceIte]

/-- Pushforward along a composite of based maps. -/
theorem pushNat_comp {l m n : ℕ} (φ : Option (Fin l) → Option (Fin m))
    (ψ : Option (Fin m) → Option (Fin n)) (hψ : ψ none = none) (x : Fin l → ℕ) :
    pushNat (ψ ∘ φ) x = pushNat ψ (pushNat φ x) := by
  funext k
  have e : ∀ j : Fin m, (if ψ (some j) = some k then ∑ i, (if φ (some i) = some j then x i
      else 0) else 0) = ∑ i, if ψ (some j) = some k then (if φ (some i) = some j then x i
      else 0) else 0 := fun j => by split_ifs <;> simp only [Finset.sum_const_zero]
  simp only [pushNat, Function.comp_apply, e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => ite_eq_sum_ite ψ hψ (φ (some i)) (x i)

/-- The product `(x ⊗ y)_{(i,j)} = xᵢ yⱼ`, indexed through `finProdFinEquiv`. -/
def mulNat {m n : ℕ} (x : Fin m → ℕ) (y : Fin n → ℕ) (k : Fin (Nat.mul m n)) : ℕ :=
  x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2

/-- The smash `φ ∧ ψ` of based maps, as in `FinBasedSet.smashSkel`. -/
def smashFun {m n m' n' : ℕ} (φ : Option (Fin m) → Option (Fin m'))
    (ψ : Option (Fin n) → Option (Fin n')) (o : Option (Fin (Nat.mul m n))) :
    Option (Fin (Nat.mul m' n')) :=
  Option.bind o fun k => (φ (some (finProdFinEquiv.symm k).1)).bind fun a =>
    (ψ (some (finProdFinEquiv.symm k).2)).map fun b =>
      (finProdFinEquiv (m := m') (n := n') (a, b) : Fin (Nat.mul m' n'))

/-- The smash condition splits as a product of the two conditions. -/
theorem ite_smash {m' n' : ℕ} (o₁ : Option (Fin m')) (o₂ : Option (Fin n')) (a : Fin m')
    (b : Fin n') (c d : ℕ) :
    (if (o₁.bind fun a' => o₂.map fun b' =>
        (finProdFinEquiv (m := m') (n := n') (a', b') : Fin (Nat.mul m' n'))) =
        some (finProdFinEquiv (a, b) : Fin (Nat.mul m' n')) then c * d else 0) =
      (if o₁ = some a then c else 0) * (if o₂ = some b then d else 0) := by
  rcases o₁ with _ | a' <;> rcases o₂ with _ | b'
  · simp only [Option.map_none, Option.bind_fun_none, reduceCtorEq, ↓reduceIte, mul_zero]
  · simp only [Option.map_some, Option.bind_none, reduceCtorEq, ↓reduceIte, Option.some.injEq,
      mul_ite, zero_mul, mul_zero, ite_self]
  · simp only [Option.map_none, Option.bind_fun_none, reduceCtorEq, ↓reduceIte,
      Option.some.injEq, mul_zero]
  · simp only [Option.bind_some, Option.map_some, Option.some_inj]
    by_cases ha : a' = a <;> by_cases hb : b' = b <;>
      simp only [ha, hb, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, and_false, and_true,
        and_self, ↓reduceIte, mul_zero, zero_mul]

/-- The pairing is natural: `(φ ∧ ψ)_* (x ⊗ y) = φ_* x ⊗ ψ_* y` (distributivity in `ℕ`). -/
theorem pushNat_smashFun {m n m' n' : ℕ} (φ : Option (Fin m) → Option (Fin m'))
    (ψ : Option (Fin n) → Option (Fin n')) (x : Fin m → ℕ) (y : Fin n → ℕ) :
    pushNat (smashFun φ ψ) (mulNat x y) = mulNat (pushNat φ x) (pushNat ψ y) := by
  funext k'
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := m') (n := n')).surjective k'
  refine Eq.trans (Equiv.sum_comp (finProdFinEquiv (m := m) (n := n)) _).symm ?_
  simp only [mulNat, pushNat, Equiv.symm_apply_apply, smashFun, Option.bind_some]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    ite_smash _ _ a b (x i) (y j)

/-- The Segal `Γ`-set of the commutative monoid `(ℕ, +)`: `⟨n⟩ ↦ ℕⁿ`, a based map `φ` acting by
`(φ_* x)ⱼ = Σ_{φ i = j} xᵢ`. -/
def gammaNat : AsSmall.{0} FinBasedSet.Skel ⥤ Type where
  obj P := Fin ((AsSmall.down : AsSmall.{0} FinBasedSet.Skel ⥤ FinBasedSet.Skel).obj P) → ℕ
  map f := ↾pushNat (AsSmall.down.map f).hom.hom.toFun
  map_id _ := by ext x; exact congrFun (pushNat_id x) _
  map_comp f g := by
    ext x; exact congrFun (pushNat_comp _ _ (AsSmall.down.map g).hom.hom.map_point x) _

/-- The smash `∧ : Fin∗ × Fin∗ ⥤ Fin∗` on `AsSmall`, as in `SSet.finPointedSmash`. -/
abbrev smashSmall : AsSmall.{0} FinBasedSet.Skel × AsSmall.{0} FinBasedSet.Skel ⥤
    AsSmall.{0} FinBasedSet.Skel :=
  (AsSmall.down.prod AsSmall.down) ⋙ FinBasedSet.smashSkel ⋙ AsSmall.up

/-- The multiplication of `ℕ` on categories of elements: `(⟨m⟩, x), (⟨n⟩, y) ↦ (⟨mn⟩, x ⊗ y)`,
lying over `∧`. -/
def mulPair : gammaNat.Elements × gammaNat.Elements ⥤ gammaNat.Elements where
  obj p := ⟨smashSmall.obj (p.1.1, p.2.1), mulNat p.1.2 p.2.2⟩
  map {p q} f := ⟨smashSmall.map (f.1.1, f.2.1), by
    change pushNat (smashFun (AsSmall.down.map f.1.1).hom.hom.toFun
      (AsSmall.down.map f.2.1).hom.hom.toFun) (mulNat p.1.2 p.2.2) = mulNat q.1.2 q.2.2
    exact (pushNat_smashFun _ _ _ _).trans (congrArg₂ mulNat f.1.2 f.2.2)⟩
  map_id p := by
    apply CategoryOfElements.ext
    exact smashSmall.map_id (X := (p.1.1, p.2.1))
  map_comp {p q r} f g := by
    apply CategoryOfElements.ext
    exact smashSmall.map_comp (X := (p.1.1, p.2.1)) (Y := (q.1.1, q.2.1)) (Z := (r.1.1, r.2.1))
      (f.1.1, f.2.1) (g.1.1, g.2.1)

/-- A functor `C × D ⥤ E` on nerves, `N(C) × N(D) ⟶ N(E)`. -/
def nerveProdMap {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (F : C × D ⥤ E) : nerve C ⊗ nerve D ⟶ nerve E where
  app _ := ↾fun x => x.1.prod' x.2 ⋙ F
  naturality _ _ _ := rfl

/-- `ℕ` as an `E∞`-space, unstraightened: `N(∫ Γℕ) ⟶ Δ⁰ × N(Fin∗)`. -/
def gammaNatProj :
    nerve gammaNat.Elements ⟶ (Δ[0] : SSet.{0}) ⊗ nerve (AsSmall.{0} FinBasedSet.Skel) :=
  lift (stdSimplex.isTerminalObj₀.from _) (nerveMap (CategoryOfElements.π gammaNat))

/-- `mulPair` lies over `N(∧)`. -/
theorem nerveProdMap_mulPair_π :
    nerveProdMap mulPair ≫ nerveMap (CategoryOfElements.π gammaNat) =
      lift (fst _ _ ≫ nerveMap (CategoryOfElements.π gammaNat))
        (snd _ _ ≫ nerveMap (CategoryOfElements.π gammaNat)) ≫ finPointedSmash.{0} :=
  rfl

end Nat

/-- The vertex `(⟨1⟩, c)` of `∫ Γℕ`, the element `c ∈ ℕ`. -/
abbrev natElt (c : ℕ) : gammaNat.Elements :=
  ⟨AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)), fun _ => c⟩

/-- Test (non-degeneracy): the pairing multiplies, `2 · 3 = 6` in arity `⟨1⟩ ∧ ⟨1⟩ = ⟨1⟩`. -/
theorem mulPair_two_three : mulPair.obj (natElt 2, natElt 3) = natElt 6 := rfl

/-- Test (non-degeneracy): in arity `⟨2⟩ ∧ ⟨1⟩ = ⟨2⟩`, `(1, 2) ⊗ 3 = (3, 6)`. -/
theorem mulNat_pair : mulNat (m := 2) (n := 1) ![1, 2] ![3] = ![3, 6] := by
  funext k; fin_cases k <;> rfl

/-- The multiplication of the semiring `ℕ` as a pairing `ℕ ^ ℕ → ℕ` of `E∞`-spaces:
`ℕᵐ × ℕⁿ → ℕᵐⁿ`, `(x, y) ↦ (xᵢ yⱼ)`, natural in `(⟨m⟩, ⟨n⟩)` by distributivity.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2 (pairings `X ^ Y → Z` of `E∞`-spaces). -/
def natMulPairing : CMonPairing gammaNatProj gammaNatProj gammaNatProj where
  map := lift (pullback.fst _ _) (pullback.snd _ _) ≫ nerveProdMap mulPair
  map_proj := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [pairingBase, lift_snd, Category.assoc, Category.assoc, gammaNatProj, lift_snd,
        nerveProdMap_mulPair_π, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc]

end HT.Witnesses.AlgebraicGeometry.Spectral.CartierDuality.Functor

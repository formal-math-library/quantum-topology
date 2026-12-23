/-
One lower and one upper circle whose cointegral is a primitive vector.
-/
import Canon.Lemmas.Kuperberg.ObjectCode
import Canon.Lemmas.Kuperberg.SwapWord
import Canon.Lemmas.Kuperberg.TypedCode
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Kuperberg's rule for a primitive vector

The coproduct of a primitive vector `x` has one summand `1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1` for every crossing of a
lower circle. Exchanges of neighbours take such a summand to another one, and the product takes it
back to `x`. So one lower circle and one upper circle give the sum over the crossings, whatever the
order in which the circles meet them.

## Main definitions

* `Kuperberg.IsInsertion H n f`: the map `f` is `x ↦ 1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1`.

## Main results

* `Kuperberg.TypedIntegrals.contraction_of_primitive`: the sum over the crossings.
* `Kuperberg.TypedIntegrals.crossing_counit_eq`: without phase only the parity of the exponent of
  the antipode counts at a crossing.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vector `1 ⊗ ⋯ ⊗ 1` of a tensor power. -/
def onePow (H : C) [MonObj H] : (n : ℕ) → (𝟙_ C ⟶ tensorPow H n)
  | 0 => 𝟙 _
  | n + 1 => (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ onePow H n)

/-- The map `f` is `x ↦ 1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1` from `H` to its `n`-th tensor power. -/
inductive IsInsertion (H : C) [MonObj H] : (n : ℕ) → (H ⟶ tensorPow H n) → Prop
  | here (n : ℕ) : IsInsertion H (n + 1) ((ρ_ H).inv ≫ H ◁ onePow H n)
  | there {n : ℕ} {f : H ⟶ tensorPow H n} : IsInsertion H n f →
      IsInsertion H (n + 1) ((λ_ H).inv ≫ (η ⊗ₘ f))

theorem onePow_mulPow (H : C) [MonObj H] (n : ℕ) : onePow H n ≫ mulPow H n = η := by
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih =>
    show ((λ_ _).inv ≫ (η ⊗ₘ onePow H n)) ≫ H ◁ mulPow H n ≫ μ = η
    rw [Category.assoc, tensorHom_comp_whiskerLeft_assoc, ih, tensorHom_def', Category.assoc,
      MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

theorem IsInsertion.mulPow {H : C} [MonObj H] {n : ℕ} {f : H ⟶ tensorPow H n}
    (hf : IsInsertion H n f) : f ≫ mulPow H n = 𝟙 H := by
  induction hf with
  | here n =>
    show ((ρ_ H).inv ≫ H ◁ onePow H n) ≫ H ◁ Kuperberg.mulPow H n ≫ μ = _
    rw [Category.assoc, ← whiskerLeft_comp_assoc, onePow_mulPow, MonObj.mul_one, Iso.inv_hom_id]
  | there _ ih =>
    show ((λ_ H).inv ≫ (η ⊗ₘ _)) ≫ H ◁ Kuperberg.mulPow H _ ≫ μ = _
    rw [Category.assoc, tensorHom_comp_whiskerLeft_assoc, ih, tensorHom_id, MonObj.one_mul,
      Iso.inv_hom_id]

variable [SymmetricCategory C]

/-- Exchanging the neighbours `1` and `x`. -/
theorem one_tensor_swap {H : C} [MonObj H] {T : C} (u : 𝟙_ C ⟶ T) :
    ((ρ_ H).inv ≫ H ◁ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ u))) ≫ (α_ H H T).inv ≫ (β_ H H).hom ▷ T ≫
      (α_ H H T).hom = (λ_ H).inv ≫ (η ⊗ₘ ((ρ_ H).inv ≫ H ◁ u)) := by
  have h : H ◁ (η : 𝟙_ C ⟶ H) ≫ (β_ H H).hom = (ρ_ H).hom ≫ (λ_ H).inv ≫ η ▷ H := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
  have h' : H ◁ (η ▷ 𝟙_ C ≫ H ◁ u) ≫ (α_ H H T).inv ≫ (β_ H H).hom ▷ T =
      (α_ H (𝟙_ C) (𝟙_ C)).inv ≫ (H ◁ (η : 𝟙_ C ⟶ H) ≫ (β_ H H).hom) ▷ 𝟙_ C ≫ (H ⊗ H) ◁ u := by
    rw [comp_whiskerRight, Category.assoc, ← whisker_exchange (β_ H H).hom u, whiskerLeft_comp,
      Category.assoc, associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  rw [tensorHom_def, tensorHom_def, Category.assoc, whiskerLeft_comp, Category.assoc,
    reassoc_of% h', h]
  monoidal

/-- Exchanging two neighbours `1`. -/
theorem one_one_swap {H : C} [MonObj H] {X T : C} (g : X ⟶ T) :
    ((λ_ X).inv ≫ ((η : 𝟙_ C ⟶ H) ⊗ₘ ((λ_ X).inv ≫ ((η : 𝟙_ C ⟶ H) ⊗ₘ g)))) ≫ (α_ H H T).inv ≫
      (β_ H H).hom ▷ T ≫ (α_ H H T).hom = (λ_ X).inv ≫ (η ⊗ₘ ((λ_ X).inv ≫ (η ⊗ₘ g))) := by
  have h : ((η : 𝟙_ C ⟶ H) ⊗ₘ (η : 𝟙_ C ⟶ H)) ≫ (β_ H H).hom = η ⊗ₘ η := by
    rw [BraidedCategory.braiding_naturality, braiding_tensorUnit_right, unitors_inv_equal,
      Iso.hom_inv_id, Category.id_comp]
  have h' : ((η : 𝟙_ C ⟶ H) ⊗ₘ ((η : 𝟙_ C ⟶ H) ⊗ₘ g)) ≫ (α_ H H T).inv ≫ (β_ H H).hom ▷ T ≫
      (α_ H H T).hom = η ⊗ₘ (η ⊗ₘ g) := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, h,
      associator_naturality, Iso.inv_hom_id_assoc]
  have h'' : ((η : 𝟙_ C ⟶ H) ⊗ₘ ((λ_ X).inv ≫ ((η : 𝟙_ C ⟶ H) ⊗ₘ g))) =
      𝟙_ C ◁ (λ_ X).inv ≫ (η ⊗ₘ (η ⊗ₘ g)) := by
    rw [whiskerLeft_comp_tensorHom]
  rw [h'', Category.assoc, Category.assoc, h']

theorem onePow_swap (H : C) [MonObj H] : ∀ n i : ℕ, onePow H n ≫ swap H n i = onePow H n
  | 0, _ => Category.comp_id _
  | 1, 0 => Category.comp_id _
  | n + 2, 0 => one_one_swap (onePow H n)
  | n + 1, i + 1 => by
    rw [swap_succ]
    show ((λ_ _).inv ≫ (η ⊗ₘ onePow H n)) ≫ H ◁ swap H n i = (λ_ _).inv ≫ (η ⊗ₘ onePow H n)
    rw [Category.assoc, tensorHom_comp_whiskerLeft, onePow_swap]

omit [SymmetricCategory C] in
theorem IsInsertion.of_eq {H : C} [MonObj H] {n : ℕ} {f g : H ⟶ tensorPow H n}
    (hf : IsInsertion H n f) (h : g = f) : IsInsertion H n g :=
  h ▸ hf

/-- An exchange of neighbours takes an insertion to an insertion. -/
theorem IsInsertion.swap {H : C} [MonObj H] {n : ℕ} {f : H ⟶ tensorPow H n}
    (hf : IsInsertion H n f) (i : ℕ) : IsInsertion H n (f ≫ Kuperberg.swap H n i) := by
  induction hf generalizing i with
  | here n =>
    cases i with
    | zero =>
      cases n with
      | zero => exact .of_eq (.here 0) (Category.comp_id _)
      | succ n => exact .of_eq (.there (.here n)) (one_tensor_swap (onePow H n))
    | succ i =>
      rw [swap_succ]
      refine .of_eq (.here n) ?_
      show ((ρ_ H).inv ≫ H ◁ onePow H n) ≫ H ◁ Kuperberg.swap H n i = (ρ_ H).inv ≫ H ◁ onePow H n
      rw [Category.assoc, ← whiskerLeft_comp, onePow_swap]
  | @there n f hf ih =>
    cases i with
    | zero =>
      cases hf with
      | here n =>
        refine .of_eq (.here (n + 1)) ?_
        exact (congrArg (· ≫ _) (one_tensor_swap (onePow H n)).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (swap_comp_self H (n + 2) 0)).trans
            (Category.comp_id _)))
      | there hf => exact .of_eq (.there (.there hf)) (one_one_swap _)
    | succ i =>
      rw [swap_succ]
      refine .of_eq (.there (ih i)) ?_
      show ((λ_ H).inv ≫ (η ⊗ₘ f)) ≫ H ◁ Kuperberg.swap H n i =
        (λ_ H).inv ≫ (η ⊗ₘ (f ≫ Kuperberg.swap H n i))
      rw [Category.assoc, tensorHom_comp_whiskerLeft]

theorem IsInsertion.swapWord {H : C} [MonObj H] {n : ℕ} {f : H ⟶ tensorPow H n}
    (hf : IsInsertion H n f) (w : List ℕ) : IsInsertion H n (f ≫ Kuperberg.swapWord H n w) := by
  induction w generalizing f with
  | nil => exact .of_eq hf (Category.comp_id _)
  | cons i w ih => exact .of_eq (ih (hf.swap i)) (Category.assoc _ _ _).symm

omit [SymmetricCategory C] in
theorem IsInsertion.eqToHom {H : C} [MonObj H] {n m : ℕ} {f : H ⟶ tensorPow H n}
    (hf : IsInsertion H n f) (h : n = m) :
    IsInsertion H m (f ≫ CategoryTheory.eqToHom (congrArg (tensorPow H) h)) := by
  subst h
  exact .of_eq hf (Category.comp_id _)

omit [SymmetricCategory C] in
theorem onePow_append_nil {X : Type w} (H : C) [MonObj H] : ∀ L : List X,
    (ρ_ (𝟙_ C)).inv ≫ onePow H L.length ▷ 𝟙_ C ≫ (tensorPowAppend H L []).hom =
      onePow H (L ++ []).length
  | [] => by
    show (ρ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
    rw [id_whiskerRight, Category.id_comp, unitors_equal, Iso.inv_hom_id]
  | x :: L => by
    have h := onePow_append_nil H L
    show (ρ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ onePow H L.length)) ▷ 𝟙_ C ≫
      (α_ H _ (𝟙_ C)).hom ≫ H ◁ (tensorPowAppend H L []).hom = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ onePow H _)
    rw [← h, tensorHom_def, tensorHom_def]
    monoidal

omit [SymmetricCategory C] in
theorem IsInsertion.append_nil {X : Type w} {H : C} [MonObj H] : ∀ {L : List X}
    {f : H ⟶ tensorPow H L.length}, IsInsertion H L.length f →
      IsInsertion H (L ++ ([] : List X)).length
        ((ρ_ H).inv ≫ (f ▷ 𝟙_ C ≫ (tensorPowAppend H L []).hom :))
  | x :: L, _, .here _ => by
    refine .of_eq (.here _) ?_
    show (ρ_ H).inv ≫ ((ρ_ H).inv ≫ H ◁ onePow H L.length) ▷ 𝟙_ C ≫
      (α_ H _ (𝟙_ C)).hom ≫ H ◁ (tensorPowAppend H L []).hom = (ρ_ H).inv ≫ H ◁ onePow H _
    rw [← onePow_append_nil]
    monoidal
  | x :: L, _, .there (f := f) hf => by
    refine .of_eq (.there hf.append_nil) ?_
    show (ρ_ H).inv ≫ ((λ_ H).inv ≫ (η ⊗ₘ f)) ▷ 𝟙_ C ≫
      (α_ H _ (𝟙_ C)).hom ≫ H ◁ (tensorPowAppend H L []).hom = (λ_ H).inv ≫ (η ⊗ₘ (_ ≫ _))
    rw [tensorHom_def, tensorHom_def]
    monoidal

omit [SymmetricCategory C] in
theorem append_nil_mulPow {X : Type w} (H : C) [MonObj H] : ∀ L : List X,
    (tensorPowAppend H L []).inv ≫ mulPow H L.length ▷ 𝟙_ C ≫ (ρ_ H).hom = mulPow H (L ++ []).length
  | [] => by
    show (λ_ (𝟙_ C)).inv ≫ (η : 𝟙_ C ⟶ H) ▷ 𝟙_ C ≫ (ρ_ H).hom = η
    rw [rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  | x :: L => by
    have h := append_nil_mulPow H L
    show (H ◁ (tensorPowAppend H L []).inv ≫ (α_ H _ (𝟙_ C)).inv) ≫ (H ◁ mulPow H L.length ≫ μ) ▷
      𝟙_ C ≫ (ρ_ H).hom = H ◁ mulPow H _ ≫ μ
    rw [← h]
    monoidal

omit [SymmetricCategory C] in
/-- The coproduct of the unit is `1 ⊗ ⋯ ⊗ 1`. -/
theorem one_comulPow_tensorMap {X : Type w} [BraidedCategory C] {H : C} [HopfObj H]
    {f : X → (H ⟶ H)} (hf : ∀ x, η ≫ f x = η) : ∀ L : List X,
      η ≫ comulPow H L.length ≫ tensorMap H f L = onePow H L.length
  | [] => by
    show η ≫ ε ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, BimonObj.one_counit]
  | x :: L => by
    have h := one_comulPow_tensorMap hf L
    show η ≫ (Δ ≫ H ◁ comulPow H L.length) ≫ (f x ⊗ₘ tensorMap H f L) = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ _)
    rw [← h, Category.assoc, whiskerLeft_comp_tensorHom, BimonObj.one_comul_assoc,
      MonObj.tensorObj.one_def, Category.assoc, tensorHom_comp_tensorHom, hf]

section Sum

variable [Preadditive C] [MonoidalPreadditive C] {H K : C} [HopfObj H]

/-- The coproduct of a primitive vector is a sum of insertions. -/
theorem exists_isInsertion {X : Type w} {f : X → (H ⟶ H)} (hf : ∀ x, η ≫ f x = η) {e : K ⟶ H}
    (he : e ≫ Δ = e ≫ (ρ_ H).inv ≫ H ◁ η + e ≫ (λ_ H).inv ≫ η ▷ H) (he' : e ≫ ε = 0) :
    ∀ L : List X, ∃ j : Fin L.length → (H ⟶ tensorPow H L.length),
      (∀ i, IsInsertion H L.length (j i)) ∧
        e ≫ comulPow H L.length ≫ tensorMap H f L = ∑ i, e ≫ f (L.get i) ≫ j i
  | [] => ⟨Fin.elim0, fun i => i.elim0, by
    show e ≫ ε ≫ 𝟙 _ = _
    rw [Category.comp_id, he']
    rfl⟩
  | x :: L => by
    obtain ⟨j, hj, h⟩ := exists_isInsertion hf he he' L
    refine ⟨Fin.cons ((ρ_ H).inv ≫ H ◁ onePow H L.length) fun i => (λ_ H).inv ≫ (η ⊗ₘ j i),
      Fin.cases (.here _) fun i => .there (hj i), ?_⟩
    have h₁ : e ≫ ((ρ_ H).inv ≫ H ◁ η) ≫ (f x ⊗ₘ comulPow H L.length ≫ tensorMap H f L) =
        e ≫ f x ≫ (ρ_ H).inv ≫ H ◁ onePow H L.length := by
      rw [← one_comulPow_tensorMap hf, Category.assoc, whiskerLeft_comp_tensorHom, tensorHom_def,
        ← rightUnitor_inv_naturality_assoc (f x)]
    have h₂ : e ≫ ((λ_ H).inv ≫ η ▷ H) ≫ (f x ⊗ₘ comulPow H L.length ≫ tensorMap H f L) =
        ∑ i, e ≫ f (L.get i) ≫ (λ_ H).inv ≫ (η ⊗ₘ j i) := by
      rw [Category.assoc, whiskerRight_comp_tensorHom, hf, leftUnitor_inv_naturality_assoc,
        whiskerLeft_comp_tensorHom, h, tensor_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
        whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom]
    have key : e ≫ (Δ ≫ H ◁ comulPow H L.length) ≫ (f x ⊗ₘ tensorMap H f L) =
        e ≫ f x ≫ ((ρ_ H).inv ≫ H ◁ onePow H L.length) +
          ∑ i, e ≫ f (L.get i) ≫ (λ_ H).inv ≫ (η ⊗ₘ j i) := by
      rw [← h₁, ← h₂, ← Category.assoc e (_ ≫ _) (_ ⊗ₘ _), ← Category.assoc e (_ ≫ _) (_ ⊗ₘ _),
        ← Category.assoc e (_ ≫ _) (_ ⊗ₘ _), ← Preadditive.add_comp, ← he, Category.assoc,
        Category.assoc, Category.assoc, whiskerLeft_comp_tensorHom]
    exact key.trans (Fin.sum_univ_succ (fun i : Fin (L.length + 1) => (e ≫ f ((x :: L).get i) ≫
      Fin.cons (α := fun _ => H ⟶ tensorPow H (L.length + 1)) ((ρ_ H).inv ≫ H ◁ onePow H L.length)
        (fun i => (λ_ H).inv ≫ (η ⊗ₘ j i)) i))).symm

omit [SymmetricCategory C] [HopfObj H] in
/-- A sum of maps with one left inverse. -/
theorem sum_whiskerRight_comp {ι : Type*} [Fintype ι] {S T : C} {c : ι → (K ⟶ H)} {j : ι → (H ⟶ T)}
    {s : K ⟶ T} (hs : s = ∑ i, c i ≫ j i) {T₁ T₂ : C} {a : T ⊗ 𝟙_ C ⟶ T₁} {b : T₁ ⟶ T₂}
    {d : T₂ ⟶ S ⊗ 𝟙_ C} {m : S ⟶ H} {m' : T₂ ⟶ H} (hm : d ≫ m ▷ 𝟙_ C ≫ (ρ_ H).hom = m')
    (h : ∀ i, (((ρ_ H).inv ≫ j i ▷ 𝟙_ C ≫ a) ≫ b) ≫ m' = 𝟙 H) (q : H ⟶ K) :
    ((s ⊗ₘ 𝟙 (𝟙_ C)) ≫ a) ≫ b ≫ d ≫ ((m ≫ q) ⊗ₘ 𝟙 (𝟙_ C)) = (∑ i, c i ≫ q) ▷ 𝟙_ C := by
  have h' (i) : j i ▷ 𝟙_ C ≫ a ≫ b ≫ d ≫ m ▷ 𝟙_ C = 𝟙 (H ⊗ 𝟙_ C) := by
    rw [← cancel_epi (ρ_ H).inv, ← cancel_mono (ρ_ H).hom]
    simpa only [← hm, Category.assoc, Category.comp_id, Iso.inv_hom_id] using h i
  rw [hs, tensorHom_id, tensorHom_id, sum_whiskerRight, sum_whiskerRight, Category.assoc,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, Category.assoc, reassoc_of% h' i]

/-- **One lower and one upper circle with a primitive cointegral**: the sum over the crossings of
the cointegral, the map of the crossing and the integral, in whatever order the circles meet
them. -/
theorem TypedIntegrals.contraction_of_primitive {X : Type w} [DecidableEq X]
    (P : TypedIntegrals H K) {a : 𝟙_ C ⟶ H} {α : H ⟶ 𝟙_ C} (m m' : ℤ) {L U : List X}
    (hLU : L.Perm U) (f : X → (H ⟶ H)) (hf : ∀ x, η ≫ f x = η)
    (he : P.twistedCointegral α m ≫ Δ = P.twistedCointegral α m ≫ (ρ_ H).inv ≫ H ◁ η +
      P.twistedCointegral α m ≫ (λ_ H).inv ≫ η ▷ H) (he' : P.twistedCointegral α m ≫ ε = 0) :
    P.contraction a α f [(m, L)] [(m', U)] (by simpa using hLU) =
      (∑ i, (P.twistedCointegral α m ≫ f (L.get i)) ≫ P.twistedIntegral a m') ▷ 𝟙_ C := by
  have hl : (L ++ ([] : List X)).length = (U ++ ([] : List X)).length := by
    simpa using hLU.length_eq
  obtain ⟨j, hj, h⟩ := exists_isInsertion (f := f) hf he he' L
  rw [contraction]
  generalize hw : sortWord ([(m, L)].flatMap Prod.snd) ([(m', U)].flatMap Prod.snd) 0 = w
  have h₁ := sum_whiskerRight_comp (j := j) (c := fun i => P.twistedCointegral α m ≫
    f (L.get i)) (h.trans (by simp only [Category.assoc]))
    (a := (tensorPowAppend H L []).hom) (b := swapWord H (L ++ ([] : List X)).length w ≫
      eqToHom (congrArg (tensorPow H) hl)) (append_nil_mulPow H U) (fun i => ?_)
    (P.twistedIntegral a m')
  · exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans h₁
  · have h₂ := ((((hj i).append_nil).swapWord w).eqToHom hl).mulPow
    exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans h₂

end Sum

/-- If the dual phase element is the counit and the antipode an involution, then only the parity of
the exponent of the antipode counts, and the tilt is the identity. -/
theorem TypedIntegrals.crossing_counit_eq [Preadditive C] {H : C} [HopfObj H]
    (h : 𝒮[H] ≫ 𝒮[H] = 𝟙 H) (n t : ℤ) :
    (endZPow 𝒮[H] n * endZPow (endZPow 𝒮[H] (-2) * coadjointEnd ε[H] (𝒮[H] ≫ ε[H])) t : End H) =
      if Even n then 𝟙 H else 𝒮[H] := by
  have hS (S : End H) (h2 : S * S = 1) (n : ℤ) : endZPow S n = if Even n then 1 else S := by
    have hn (m : ℕ) : S ^ m = if Even m then 1 else S := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih]
        by_cases h : Even m <;> simp [h, h2, Nat.even_add_one]
    cases n with
    | ofNat m => exact (hn m).trans (by simp)
    | negSucc m =>
      exact (endZPow_neg_of_mul_eq_one h2 h2 m).trans ((hn _).trans (by
        simp [Int.negSucc_eq, parity_simps]))
  have ht : endZPow 𝒮[H] (-2) * coadjointEnd ε[H] (𝒮[H] ≫ ε[H]) = 1 := by
    have h3 : coadjointEnd ε[H] (𝒮[H] ≫ ε[H]) = 1 := by
      rw [HopfObj.antipode_counit, coadjointEnd, ComonObj.comul_counit_assoc, Iso.inv_hom_id_assoc,
        ComonObj.counit_comul_assoc, Iso.inv_hom_id]
      rfl
    rw [h3, hS 𝒮 h]
    simp
  rw [ht, endZPow_one_eq, mul_one]
  exact hS 𝒮 h n

end Kuperberg

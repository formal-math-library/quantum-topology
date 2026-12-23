/-
The transferred operations of a retract of an A-infinity module over the field with two elements.
-/
import Canon.Lemmas.BorderedKnot.BoxProductRelation

/-!
# Homological perturbation for modules over the field with two elements

A right A-infinity module is given by its operations on lists of basis inputs, the empty list
giving the differential.  A retraction onto a complex by a chain inclusion, a chain projection
and a homotopy transfers the operations: an input list is cut into non-empty blocks, each acts,
and the homotopy is applied between consecutive blocks.  The main result says that the
transferred operations satisfy the module relation.  All sums are finite.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Coefficients.relation_transfer`: the relation of the transferred operations.
-/

namespace BorderedKnot.Coefficients

variable {α M N P : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N]
  [Module (ZMod 2) N] [AddCommGroup P] [Module (ZMod 2) P]

/-- The linear extension to combinations of lists of a function with values in a module. -/
noncomputable def extend (f : List α → P) : (List α →₀ ZMod 2) →ₗ[ZMod 2] P :=
  Finsupp.linearCombination (ZMod 2) f

/-- An element of a module over the field with two elements added to itself vanishes. -/
theorem add_self_zmod (a : P) : a + a = 0 := ZModModule.add_self a

variable (mul : α → α → α →₀ ZMod 2) (d : α → α →₀ ZMod 2)

/-- The differential of a list only has lists that are not empty. -/
theorem extend_barD_congr (f g : List α → P) (h : ∀ a r, f (a :: r) = g (a :: r)) :
    ∀ as, extend f (barD mul d as) = extend g (barD mul d as)
  | [] => by simp [barD, dList, pList]
  | [a] => by
    simp only [barD, dList, pList, map_add, map_zero, extend, Finsupp.linearCombination_mapDomain,
      Function.comp_def, h]
  | a :: b :: r => by
    simp only [barD, dList, pList, map_add, extend, Finsupp.linearCombination_mapDomain,
      Function.comp_def, h]

/-- The differential of the bar construction respects cutting, with values in a module. -/
theorem extend_splitSum_barD (f : List α → List α → P) (as : List α) :
    extend (splitSum f) (barD mul d as) = splitSum (fun u v =>
      extend (fun u' => f u' v) (barD mul d u) + extend (f u) (barD mul d v)) as := by
  have key : ∀ (g : List α → (List α × List α) →₀ ZMod 2) (v : List α →₀ ZMod 2),
      Finsupp.linearCombination (ZMod 2) (fun p : List α × List α => f p.1 p.2) (spread g v) =
        extend (fun w => Finsupp.linearCombination (ZMod 2)
          (fun p : List α × List α => f p.1 p.2) (g w)) v := by
    intro g v
    induction v using Finsupp.induction_linear <;> simp_all [spread, extend]
  have h := congrArg (Finsupp.linearCombination (ZMod 2) fun p : List α × List α => f p.1 p.2)
    (spread_splitSum_barD mul d (fun u v => Finsupp.single (u, v) (1 : ZMod 2)) as)
  have hL : ∀ (g : List α → List α → (List α × List α) →₀ ZMod 2) (w : List α),
      Finsupp.linearCombination (ZMod 2) (fun p : List α × List α => f p.1 p.2) (splitSum g w) =
        splitSum (fun u v => Finsupp.linearCombination (ZMod 2)
          (fun p : List α × List α => f p.1 p.2) (g u v)) w := fun g w =>
    map_splitSum (Finsupp.linearCombination (ZMod 2)
      fun p : List α × List α => f p.1 p.2).toAddMonoidHom g w
  simp only [key, hL, map_add, Finsupp.linearCombination_single, one_smul] at h
  exact h

omit [Module (ZMod 2) P] in
/-- A cutting sum over a list that is not empty, with the two uncut terms split off. -/
theorem splitSum_ends (f : List α → List α → P) (as : List α) (h : as ≠ []) :
    splitSum f as = f [] as + f as [] +
      splitSum (fun u v => if u = [] ∨ v = [] then 0 else f u v) as := by
  have : ∀ g : List α → List α → P, ∀ r, splitSum g r =
      g r [] + splitSum (fun u v => if v = [] then 0 else g u v) r := by
    intro g r
    induction r generalizing g with
    | nil => simp [splitSum]
    | cons a r ih => simp only [splitSum, reduceCtorEq, ↓reduceIte, ih fun u => g (a :: u)]; abel
  cases as with
  | nil => exact absurd rfl h
  | cons a r =>
    simp only [splitSum, this (fun u => f (a :: u)) r, reduceCtorEq, false_or,
      or_false, ↓reduceIte, zero_add]
    abel

/-- Cutting sums agree when the summands do on the cuts of the list. -/
theorem splitSum_congr_cut {M : Type*} [AddCommMonoid M] {f g : List α → List α → M} :
    ∀ as : List α, (∀ u v, u ++ v = as → f u v = g u v) → splitSum f as = splitSum g as
  | [], h => h [] [] rfl
  | a :: r, h => by
    rw [splitSum, splitSum, h [] (a :: r) rfl,
      splitSum_congr_cut r fun u v huv => h (a :: u) v (by simp [huv])]

variable {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]

/-- A cutting sum followed by a linear map. -/
theorem comp_splitSum (g : P →ₗ[ZMod 2] Q) (f : List α → List α → M →ₗ[ZMod 2] P) (as : List α) :
    g ∘ₗ splitSum f as = splitSum (fun u v => g ∘ₗ f u v) as := by
  induction as generalizing f with
  | nil => rfl
  | cons a r ih => simp only [splitSum, LinearMap.comp_add, ih]

/-- A linear map followed by a cutting sum. -/
theorem splitSum_comp (g : M →ₗ[ZMod 2] P) (f : List α → List α → P →ₗ[ZMod 2] Q) (as : List α) :
    splitSum f as ∘ₗ g = splitSum (fun u v => f u v ∘ₗ g) as := by
  induction as generalizing f with
  | nil => rfl
  | cons a r ih => simp only [splitSum, LinearMap.add_comp, ih]

/-- A linear extension between two linear maps. -/
theorem extend_comp_comp {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (g : P →ₗ[ZMod 2] Q)
    (h : R →ₗ[ZMod 2] M) (f : List α → M →ₗ[ZMod 2] P) (v : List α →₀ ZMod 2) :
    extend (fun u => g ∘ₗ f u ∘ₗ h) v = g ∘ₗ extend f v ∘ₗ h := by
  induction v using Finsupp.induction_linear <;>
    simp_all [extend, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add,
      LinearMap.add_comp]

variable (m : List α → M →ₗ[ZMod 2] M) (ι : N →ₗ[ZMod 2] M) (p : M →ₗ[ZMod 2] N)
  (η : M →ₗ[ZMod 2] M) (b₀ : N →ₗ[ZMod 2] N)

/-- The sum over cuts of the rest of a list, a first block being fixed, of the actions of the
blocks with the homotopy before each and the projection at the end. -/
def blocksFrom : List α → List α → M →ₗ[ZMod 2] N
  | u, [] => p ∘ₗ m u ∘ₗ η
  | u, a :: r => blocksFrom [a] r ∘ₗ m u ∘ₗ η + blocksFrom (u ++ [a]) r

/-- The sum over cuts into non-empty blocks of the actions of the blocks with the homotopy
before each and the projection at the end. -/
def blocks : List α → M →ₗ[ZMod 2] N
  | [] => p
  | a :: r => blocksFrom m p η [a] r

/-- The transferred operations. -/
noncomputable def transfer (as : List α) : N →ₗ[ZMod 2] N :=
  if as = [] then b₀ else
    splitSum (fun u v => if u = [] then 0 else blocks m p η v ∘ₗ m u ∘ₗ ι) as

/-- The recursion for the sum over cuts, from a fixed first block. -/
theorem blocksFrom_eq (u r : List α) :
    blocksFrom m p η u r = splitSum (fun s t => blocks m p η t ∘ₗ m (u ++ s) ∘ₗ η) r := by
  induction r generalizing u with
  | nil => simp [blocksFrom, splitSum, blocks]
  | cons a r ih =>
    rw [blocksFrom, splitSum, ih (u ++ [a]), List.append_nil, blocks]
    simp only [List.append_assoc, List.singleton_append]

/-- The recursion for the sum over cuts, by the first block. -/
theorem blocks_eq (as : List α) (h : as ≠ []) :
    blocks m p η as = splitSum (fun u v => if u = [] then 0 else blocks m p η v ∘ₗ m u ∘ₗ η) as := by
  cases as with
  | nil => exact absurd rfl h
  | cons a r =>
    rw [blocks, blocksFrom_eq, splitSum, if_pos rfl, zero_add]
    simp

/-- The key identity for sums over cuts: their failure to be chain maps. -/
theorem blocks_chain (hm : ∀ as, splitSum (fun u v => m v ∘ₗ m u) as + extend m (barD mul d as) = 0)
    (hp : p ∘ₗ m [] = b₀ ∘ₗ p) (hη : m [] ∘ₗ η + η ∘ₗ m [] + LinearMap.id = ι ∘ₗ p) (as : List α) :
    b₀ ∘ₗ blocks m p η as + blocks m p η as ∘ₗ m [] + extend (blocks m p η) (barD mul d as) +
        splitSum (fun u v => if u = [] then 0 else blocks m p η v ∘ₗ m u) as +
        splitSum (fun u v => if v = [] then 0 else transfer m ι p η b₀ v ∘ₗ blocks m p η u) as =
      0 := by
  induction hn : as.length using Nat.strong_induction_on generalizing as with
  | _ k ih =>
  by_cases has : as = []
  · subst has
    simp [blocks, barD, dList, pList, hp, splitSum, add_self_zmod]
  set K := blocks m p η with hK
  -- terms with the first block split off
  have hshort : ∀ u v : List α, u ≠ [] → u ++ v = as → v.length < k := by
    intro u v hu huv
    have h0 := List.length_pos_iff.2 hu
    subst huv hn
    simp; omega
  have hb₀ : b₀ ∘ₗ K as = splitSum (fun u v => if u = [] then 0 else
      (b₀ ∘ₗ K v) ∘ₗ m u ∘ₗ η) as := by
    rw [hK, blocks_eq m p η as has]
    rw [comp_splitSum]
    refine splitSum_congr as fun u v => ?_
    split_ifs <;> simp [LinearMap.comp_assoc]
  have hB : K as ∘ₗ m [] = splitSum (fun u v => if u = [] then 0 else
      K v ∘ₗ m u ∘ₗ (η ∘ₗ m [])) as := by
    rw [hK, blocks_eq m p η as has, splitSum_comp]
    refine splitSum_congr as fun u v => ?_
    split_ifs <;> simp [LinearMap.comp_assoc]
  have hD : extend K (barD mul d as) = splitSum (fun u v => if u = [] then 0 else
      K v ∘ₗ extend m (barD mul d u) ∘ₗ η + extend K (barD mul d v) ∘ₗ m u ∘ₗ η) as := by
    rw [extend_barD_congr mul d K
      (splitSum fun u v => if u = [] then 0 else K v ∘ₗ m u ∘ₗ η) (fun a r =>
        hK ▸ blocks_eq m p η _ (List.cons_ne_nil a r)) as, extend_splitSum_barD]
    refine splitSum_congr as fun u v => ?_
    rcases eq_or_ne u [] with rfl | hu
    · simp [barD, dList, pList, extend, Finsupp.linearCombination_apply]
    · rw [if_neg hu, extend_barD_congr mul d _ (fun u' => K v ∘ₗ m u' ∘ₗ η)
        (fun a r => if_neg (List.cons_ne_nil a r)) u]
      simp only [hu, if_false]
      rw [extend_comp_comp]
      congr 1
      exact extend_comp_comp LinearMap.id (m u ∘ₗ η) K _
  have hT : splitSum (fun u v => if v = [] then 0 else transfer m ι p η b₀ v ∘ₗ K u) as =
      splitSum (fun u v => if u = [] then 0 else K v ∘ₗ m u ∘ₗ (ι ∘ₗ p)) as +
        splitSum (fun u v => if u = [] then 0 else
          splitSum (fun s t => if t = [] then 0 else transfer m ι p η b₀ t ∘ₗ K s) v
            ∘ₗ m u ∘ₗ η) as := by
    cases as with
    | nil => exact absurd rfl has
    | cons a r =>
      have hcons : ∀ s, K (a :: s) =
          splitSum (fun u t => K t ∘ₗ m (a :: u) ∘ₗ η) s := fun s => by
        rw [hK, blocks_eq m p η _ (List.cons_ne_nil a s)]
        simp [splitSum]
      simp only [splitSum, reduceCtorEq, ↓reduceIte, zero_add, hcons]
      congr 1
      · rw [show transfer m ι p η b₀ (a :: r) = splitSum (fun u v => K v ∘ₗ m (a :: u) ∘ₗ ι) r by
          simp [transfer, splitSum, hK]]
        rw [splitSum_comp]
        exact splitSum_congr r fun u v => by simp [hK, blocks, LinearMap.comp_assoc]
      · have h1 : ∀ u v, (if v = [] then 0 else
            transfer m ι p η b₀ v ∘ₗ splitSum (fun s t => K t ∘ₗ m (a :: s) ∘ₗ η) u) =
            splitSum (fun s t => if v = [] then 0 else
              transfer m ι p η b₀ v ∘ₗ K t ∘ₗ m (a :: s) ∘ₗ η) u := by
          intro u v
          split_ifs
          · simp
          · rw [comp_splitSum]
        simp only [h1]
        rw [← splitSum_assoc fun s t v => if v = [] then 0 else
          transfer m ι p η b₀ v ∘ₗ K t ∘ₗ m (a :: s) ∘ₗ η]
        refine splitSum_congr r fun s w => ?_
        rw [splitSum_comp]
        refine splitSum_congr w fun t v => ?_
        split_ifs <;> simp [LinearMap.comp_assoc]
  rw [hb₀, hB, hD, hT, ← splitSum_add, ← splitSum_add, ← splitSum_add, ← add_assoc,
    ← splitSum_add, ← splitSum_add]
  -- the relation and the induction hypothesis, block by block
  have alg : ∀ a b c e f g t s₁ s₂ x y : M →ₗ[ZMod 2] N, x + y + s₂ + c = 0 →
      a + y + e + s₁ + t = 0 → x + b + f = g → a + b + (c + e) + f + g + t = s₁ + s₂ := by
    intro a b c e f g t s₁ s₂ x y h₁ h₂ h₃
    have h₄ : s₁ = a + y + e + t := by
      rw [← ZModModule.neg_eq_self (a + y + e + t), ← add_eq_zero_iff_eq_neg, ← h₂]; abel
    have h₅ : s₂ = x + y + c := by
      rw [← ZModModule.neg_eq_self (x + y + c), ← add_eq_zero_iff_eq_neg, ← h₁]; abel
    rw [h₄, h₅, ← h₃]
    calc _ = a + x + c + e + t + (b + b) + (f + f) := by abel
      _ = a + x + c + e + t + (y + y) := by simp [add_self_zmod]
      _ = _ := by abel
  have hstep : ∀ u v, u ++ v = as → u ≠ [] →
      (b₀ ∘ₗ K v) ∘ₗ m u ∘ₗ η + K v ∘ₗ m u ∘ₗ (η ∘ₗ m []) +
        (K v ∘ₗ extend m (barD mul d u) ∘ₗ η + extend K (barD mul d v) ∘ₗ m u ∘ₗ η) +
        K v ∘ₗ m u + K v ∘ₗ m u ∘ₗ (ι ∘ₗ p) +
        splitSum (fun s t => if t = [] then 0 else transfer m ι p η b₀ t ∘ₗ K s) v ∘ₗ m u ∘ₗ η =
      (splitSum (fun s t => if s = [] then 0 else K t ∘ₗ m s) v) ∘ₗ m u ∘ₗ η +
        K v ∘ₗ (splitSum (fun s t => if s = [] ∨ t = [] then 0 else m t ∘ₗ m s) u) ∘ₗ η := by
    intro u v huv hu
    have h1 := hm u
    rw [splitSum_ends _ u hu] at h1
    have h2 := ih _ (hshort u v hu huv) v rfl
    have e1 := congrArg (fun f => K v ∘ₗ f ∘ₗ η) h1
    have e2 := congrArg (fun f => f ∘ₗ m u ∘ₗ η) h2
    have e3 := congrArg (fun f => K v ∘ₗ m u ∘ₗ f) hη
    simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.zero_comp, LinearMap.comp_zero,
      LinearMap.comp_assoc, LinearMap.comp_id] at e1 e2 e3 ⊢
    exact alg _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3
  have hsum : ∀ u v, u ++ v = as → u ≠ [] →
      (b₀ ∘ₗ K v) ∘ₗ m u ∘ₗ η + K v ∘ₗ m u ∘ₗ (η ∘ₗ m []) +
        (K v ∘ₗ extend m (barD mul d u) ∘ₗ η + extend K (barD mul d v) ∘ₗ m u ∘ₗ η) +
        K v ∘ₗ m u + K v ∘ₗ m u ∘ₗ (ι ∘ₗ p) +
        splitSum (fun s t => if t = [] then 0 else transfer m ι p η b₀ t ∘ₗ K s) v ∘ₗ m u ∘ₗ η =
      splitSum (fun s t => if s = [] then 0 else K t ∘ₗ m s ∘ₗ m u ∘ₗ η) v +
        splitSum (fun s t => if s = [] ∨ t = [] then 0 else K v ∘ₗ m t ∘ₗ m s ∘ₗ η) u := by
    intro u v huv hu
    rw [hstep u v huv hu, splitSum_comp, splitSum_comp, comp_splitSum]
    congr 1 <;> exact splitSum_congr _ fun s t => by split_ifs <;> simp [LinearMap.comp_assoc]
  rw [splitSum_congr_cut as (g := fun u v =>
    splitSum (fun s t => if u = [] ∨ s = [] then 0 else K t ∘ₗ m s ∘ₗ m u ∘ₗ η) v +
      splitSum (fun s t => if s = [] ∨ t = [] then 0 else K v ∘ₗ m t ∘ₗ m s ∘ₗ η) u)]
  · rw [splitSum_add, splitSum_assoc, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  · intro u v huv
    rcases eq_or_ne u [] with rfl | hu
    · simp [splitSum]
    · simpa [hu] using hsum u v huv hu

/-- The transferred operations satisfy the module relation. -/
theorem relation_transfer
    (hm : ∀ as, splitSum (fun u v => m v ∘ₗ m u) as + extend m (barD mul d as) = 0)
    (hι : m [] ∘ₗ ι = ι ∘ₗ b₀) (hp : p ∘ₗ m [] = b₀ ∘ₗ p)
    (hη : m [] ∘ₗ η + η ∘ₗ m [] + LinearMap.id = ι ∘ₗ p) (hb : b₀ ∘ₗ b₀ = 0) (as : List α) :
    splitSum (fun u v => transfer m ι p η b₀ v ∘ₗ transfer m ι p η b₀ u) as +
        extend (transfer m ι p η b₀) (barD mul d as) = 0 := by
  by_cases has : as = []
  · subst has
    simp [transfer, barD, dList, pList, splitSum, hb]
  set K := blocks m p η with hK
  set T := transfer m ι p η b₀ with hT
  have hT0 : T [] = b₀ := if_pos rfl
  have hTe : ∀ bs : List α, bs ≠ [] →
      T bs = splitSum (fun u v => if u = [] then 0 else K v ∘ₗ m u ∘ₗ ι) bs := fun bs h => by
    simp [hT, hK, transfer, h]
  have hb₀ : b₀ ∘ₗ T as = splitSum (fun u v => if u = [] then 0 else
      b₀ ∘ₗ K v ∘ₗ m u ∘ₗ ι) as := by
    rw [hTe as has, comp_splitSum]
    exact splitSum_congr as fun u v => by split_ifs <;> simp
  have hB : T as ∘ₗ b₀ = splitSum (fun u v => if u = [] then 0 else
      K v ∘ₗ m u ∘ₗ m [] ∘ₗ ι) as := by
    rw [hTe as has, splitSum_comp]
    exact splitSum_congr as fun u v => by split_ifs <;> simp [hι, LinearMap.comp_assoc]
  have hD : extend T (barD mul d as) = splitSum (fun u v => if u = [] then 0 else
      K v ∘ₗ extend m (barD mul d u) ∘ₗ ι + extend K (barD mul d v) ∘ₗ m u ∘ₗ ι) as := by
    rw [extend_barD_congr mul d T
      (splitSum fun u v => if u = [] then 0 else K v ∘ₗ m u ∘ₗ ι)
      (fun a r => hTe _ (List.cons_ne_nil a r)) as, extend_splitSum_barD]
    refine splitSum_congr as fun u v => ?_
    rcases eq_or_ne u [] with rfl | hu
    · simp [barD, dList, pList, extend, Finsupp.linearCombination_apply]
    · rw [if_neg hu, extend_barD_congr mul d _ (fun u' => K v ∘ₗ m u' ∘ₗ ι)
        (fun a r => if_neg (List.cons_ne_nil a r)) u]
      simp only [hu, if_false]
      rw [extend_comp_comp]
      congr 1
      exact extend_comp_comp LinearMap.id (m u ∘ₗ ι) K _
  have hmid : splitSum (fun u v => if u = [] ∨ v = [] then 0 else T v ∘ₗ T u) as =
      splitSum (fun u v => if u = [] then 0 else
        splitSum (fun s t => if t = [] then 0 else T t ∘ₗ K s) v ∘ₗ m u ∘ₗ ι) as := by
    have e₁ : ∀ u v, (if u = [] ∨ v = [] then 0 else T v ∘ₗ T u) = splitSum
        (fun s t => if s = [] ∨ v = [] then 0 else T v ∘ₗ K t ∘ₗ m s ∘ₗ ι) u := by
      intro u v
      rcases eq_or_ne u [] with rfl | hu
      · simp [splitSum]
      rcases eq_or_ne v [] with rfl | hv
      · simp
      rw [if_neg (by simp [hu, hv]), hTe u hu, comp_splitSum]
      exact splitSum_congr u fun s t => by split_ifs <;> simp_all
    simp only [e₁]
    rw [← splitSum_assoc fun s t v => if s = [] ∨ v = [] then 0 else T v ∘ₗ K t ∘ₗ m s ∘ₗ ι]
    refine splitSum_congr as fun s w => ?_
    rcases eq_or_ne s [] with rfl | hs
    · simp
    rw [if_neg hs, splitSum_comp]
    exact splitSum_congr w fun t v => by split_ifs <;> simp_all [LinearMap.comp_assoc]
  rw [splitSum_ends _ as has, hT0, hb₀, hB, hmid, hD, ← splitSum_add, ← splitSum_add,
    ← splitSum_add]
  have hstep : ∀ u v, u ++ v = as → u ≠ [] →
      K v ∘ₗ m u ∘ₗ m [] ∘ₗ ι + b₀ ∘ₗ K v ∘ₗ m u ∘ₗ ι +
        splitSum (fun s t => if t = [] then 0 else T t ∘ₗ K s) v ∘ₗ m u ∘ₗ ι +
        (K v ∘ₗ extend m (barD mul d u) ∘ₗ ι + extend K (barD mul d v) ∘ₗ m u ∘ₗ ι) =
      splitSum (fun s t => if s = [] then 0 else K t ∘ₗ m s ∘ₗ m u ∘ₗ ι) v +
        splitSum (fun s t => if s = [] ∨ t = [] then 0 else K v ∘ₗ m t ∘ₗ m s ∘ₗ ι) u := by
    intro u v huv hu
    have h1 := hm u
    rw [splitSum_ends _ u hu] at h1
    have h2 := blocks_chain mul d m ι p η b₀ hm hp hη v
    have e1 := congrArg (fun f => K v ∘ₗ f ∘ₗ ι) h1
    have e2 := congrArg (fun f => f ∘ₗ m u ∘ₗ ι) h2
    simp only [← hK, ← hT, LinearMap.add_comp, LinearMap.comp_add, LinearMap.zero_comp,
      LinearMap.comp_zero, LinearMap.comp_assoc] at e1 e2 ⊢
    have r₁ : splitSum (fun s t => if s = [] then 0 else K t ∘ₗ m s) v ∘ₗ m u ∘ₗ ι =
        splitSum (fun s t => if s = [] then 0 else K t ∘ₗ m s ∘ₗ m u ∘ₗ ι) v := by
      rw [splitSum_comp]
      exact splitSum_congr v fun s t => by split_ifs <;> simp [LinearMap.comp_assoc]
    have r₂ : K v ∘ₗ splitSum (fun s t => if s = [] ∨ t = [] then 0 else m t ∘ₗ m s) u ∘ₗ ι =
        splitSum (fun s t => if s = [] ∨ t = [] then 0 else K v ∘ₗ m t ∘ₗ m s ∘ₗ ι) u := by
      rw [splitSum_comp, comp_splitSum]
      exact splitSum_congr u fun s t => by split_ifs <;> simp [LinearMap.comp_assoc]
    rw [r₁] at e2
    rw [r₂] at e1
    have key : ∀ a b c e t s₁ s₂ y : N →ₗ[ZMod 2] N, a + y + s₂ + c = 0 →
        b + y + e + s₁ + t = 0 → a + b + t + (c + e) = s₁ + s₂ := by
      intro a b c e t s₁ s₂ y h₁ h₂
      rw [← ZModModule.neg_eq_self (s₁ + s₂), ← add_eq_zero_iff_eq_neg]
      calc _ = a + b + t + (c + e) + (s₁ + s₂) + (y + y) := by rw [add_self_zmod, add_zero]
        _ = a + y + s₂ + c + (b + y + e + s₁ + t) := by abel
        _ = 0 := by rw [h₁, h₂, add_zero]
    exact key _ _ _ _ _ _ _ _ e1 e2
  rw [splitSum_congr_cut as (g := fun u v =>
    splitSum (fun s t => if u = [] ∨ s = [] then 0 else K t ∘ₗ m s ∘ₗ m u ∘ₗ ι) v +
      splitSum (fun s t => if s = [] ∨ t = [] then 0 else K v ∘ₗ m t ∘ₗ m s ∘ₗ ι) u)]
  · rw [splitSum_add, splitSum_assoc, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  · intro u v huv
    rcases eq_or_ne u [] with rfl | hu
    · simp [splitSum]
    · simpa [hu] using hstep u v huv hu

end BorderedKnot.Coefficients

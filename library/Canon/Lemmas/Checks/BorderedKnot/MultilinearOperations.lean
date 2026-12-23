/-
The maps of type DA bimodules on all elements of the algebras of slices.
-/
import Canon.BorderedKnot.Bimodule
import Mathlib.Algebra.BigOperators.Fin

/-!
# Type DA bimodules as multilinear maps

The operations of a type DA bimodule are recorded on pure elements.  They are the coefficients of
exactly one family of maps `δ¹` that are linear in every element of the incoming algebra, and the
structure equation of Ozsváth and Szabó holds for these maps on all elements exactly if it holds on
pure elements.

## Main results

* `Checks.BorderedKnot.existsUnique_maps`
* `Checks.BorderedKnot.forall_relation_eq_zero_iff`
-/

open BorderedKnot SliceAlgebra

namespace Checks.BorderedKnot

variable {m k m' k' : ℕ} {S S' : Finset ℕ} {V W : Type*} [AddCommGroup V] [Module SliceField V]
  [AddCommGroup W] [Module SliceField W]

/-- The extension of a function of lists of pure elements to lists of elements of the algebra,
linear in every entry. -/
noncomputable def extendList : (List (PureElement m k S) → V) → List (SliceAlgebra m k S) → V
  | f, [] => f []
  | f, b :: bs => extend (fun p => extendList (fun ps => f (p :: ps)) bs) b

/-- The extension of a function to a list with a first entry. -/
theorem extendList_cons (f : List (PureElement m k S) → V) (b : SliceAlgebra m k S)
    (bs : List (SliceAlgebra m k S)) :
    extendList f (b :: bs) = extend (fun p => extendList (fun ps => f (p :: ps)) bs) b :=
  rfl

/-- The extension has the given values on pure elements. -/
theorem extendList_map (f : List (PureElement m k S) → V) (as : List (PureElement m k S)) :
    extendList f (as.map basisElem) = f as := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact (extend_basisElem _ a).trans (ih _)

/-- A linear map extends a function of pure elements by linearity. -/
theorem extend_linearMap (φ : SliceAlgebra m k S →ₗ[SliceField] V) (b : SliceAlgebra m k S) :
    extend (fun p => φ (basisElem p)) b = φ b :=
  LinearMap.congr_fun (f := extend fun p => φ (basisElem p)) (g := φ)
    (ext_basisElem fun p => extend_basisElem _ p) b

/-- Linear maps commute with the extension in one entry. -/
theorem extend_comp (φ : V →ₗ[SliceField] W) (f : PureElement m k S → V) (b : SliceAlgebra m k S) :
    extend (fun p => φ (f p)) b = φ (extend f b) := by
  refine Eq.trans ?_ (extend_linearMap (φ ∘ₗ extend f) b)
  exact congrArg (extend · b) (funext fun p => congrArg φ (extend_basisElem f p).symm)

/-- The extension in one entry is additive in the function. -/
theorem extend_add (f g : PureElement m k S → V) (b : SliceAlgebra m k S) :
    extend (fun p => f p + g p) b = extend f b + extend g b := by
  refine Eq.trans ?_ (extend_linearMap (extend f + extend g) b)
  exact congrArg (extend · b) (funext fun p =>
    (congrArg₂ (· + ·) (extend_basisElem f p) (extend_basisElem g p)).symm)

/-- Linear maps commute with the extension. -/
theorem extendList_linearMap (φ : V →ₗ[SliceField] W) (f : List (PureElement m k S) → V)
    (bs : List (SliceAlgebra m k S)) :
    extendList (fun as => φ (f as)) bs = φ (extendList f bs) := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    exact (congrArg (extend · b) (funext fun p => ih _)).trans (extend_comp φ _ b)

/-- The extension is additive in the function. -/
theorem extendList_add (f g : List (PureElement m k S) → V) (bs : List (SliceAlgebra m k S)) :
    extendList (fun as => f as + g as) bs = extendList f bs + extendList g bs := by
  induction bs generalizing f g with
  | nil => rfl
  | cons b bs ih =>
    exact (congrArg (extend · b) (funext fun p => ih _ _)).trans (extend_add _ _ b)

/-- The extension of zero is zero. -/
theorem extendList_zero (bs : List (SliceAlgebra m k S)) :
    extendList (fun _ : List (PureElement m k S) => (0 : V)) bs = 0 := by
  have h := extendList_linearMap (0 : V →ₗ[SliceField] V) (fun _ : List (PureElement m k S) => 0) bs
  exact h

/-- The extension of a sum is the sum of the extensions. -/
theorem extendList_sum {ι : Type*} (s : Finset ι) (f : ι → List (PureElement m k S) → V)
    (bs : List (SliceAlgebra m k S)) :
    extendList (fun as => ∑ i ∈ s, f i as) bs = ∑ i ∈ s, extendList (f i) bs := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using extendList_zero bs
  | insert i s hi ih => simp only [Finset.sum_insert hi, extendList_add, ih]

/-- Two extensions may be exchanged. -/
theorem extendList_extend (g : PureElement m' k' S' → List (PureElement m k S) → V)
    (c : SliceAlgebra m' k' S') (bs : List (SliceAlgebra m k S)) :
    extendList (fun ps => extend (fun q => g q ps) c) bs =
      extend (fun q => extendList (g q) bs) c := by
  induction bs generalizing g with
  | nil => rfl
  | cons b bs ih =>
    refine (congrArg (extend · b) (funext fun p => ih _)).trans ?_
    have h : ∀ b' : SliceAlgebra m k S, ∀ G : PureElement m' k' S' → PureElement m k S → V,
        extend (fun p => extend (fun q => G q p) c) b' = extend (fun q => extend (G q) b') c := by
      intro b' G
      let Φ : SliceAlgebra m' k' S' →ₗ[SliceField] SliceAlgebra m k S →ₗ[SliceField] V :=
        extend fun q => extend (G q)
      have h1 : ∀ b'', extend (fun q => extend (G q) b'') c = Φ c b'' := fun b'' =>
        extend_comp (LinearMap.applyₗ b'') (fun q => extend (G q)) c
      rw [h1, ← extend_linearMap (Φ c) b']
      refine congrArg (extend · b') (funext fun p => ?_)
      rw [← h1]
      exact congrArg (extend · c) (funext fun q => (extend_basisElem _ p).symm)
    exact h b _

/-- The extension in one entry of a sum is the sum of the extensions. -/
theorem extend_sum {ι : Type*} (s : Finset ι) (f : ι → PureElement m k S → V)
    (b : SliceAlgebra m k S) :
    extend (fun p => ∑ i ∈ s, f i p) b = ∑ i ∈ s, extend (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := extend_comp (0 : V →ₗ[SliceField] V) (fun _ : PureElement m k S => 0) b
    simpa using h
  | insert i s hi ih => simp only [Finset.sum_insert hi, extend_add, ih]

/-- A linear map in one place after another. -/
theorem sum_extendList_set (f : List (PureElement m k S) → V)
    (d : SliceAlgebra m k S →ₗ[SliceField] SliceAlgebra m k S) (bs : List (SliceAlgebra m k S)) :
    ∑ j : Fin bs.length, extendList f (bs.set (j : ℕ) (d bs[(j : ℕ)])) =
      extendList (fun as => ∑ j : Fin as.length,
        extend (fun b => f (as.set (j : ℕ) b)) (d (basisElem as[(j : ℕ)]))) bs := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    have hR : (fun p => extendList (fun ps => ∑ j : Fin (p :: ps).length,
          extend (fun b => f ((p :: ps).set (j : ℕ) b)) (d (basisElem (p :: ps)[(j : ℕ)]))) bs) =
        fun p => extend (fun q => extendList (fun ps => f (q :: ps)) bs) (d (basisElem p)) +
          ∑ j : Fin bs.length,
            extendList (fun ps => f (p :: ps)) (bs.set (j : ℕ) (d bs[(j : ℕ)])) := by
      funext p
      rw [ih, ← extendList_extend, ← extendList_add]
      exact congrArg (extendList · bs) (funext fun ps => Fin.sum_univ_succ _)
    refine Eq.trans ?_ (congrArg (extend · b) hR).symm
    rw [extend_add, extend_sum]
    exact (Fin.sum_univ_succ _).trans (congrArg (· + _) (extend_linearMap ((extend _) ∘ₗ d) b).symm)

/-- A linear map of a product. -/
theorem extend_extend_mul (φ : SliceAlgebra m k S →ₗ[SliceField] V) (b c : SliceAlgebra m k S) :
    extend (fun p => extend (fun q => φ (basisElem p * basisElem q)) c) b = φ (b * c) :=
  (congrArg (extend · b) (funext fun p =>
    extend_linearMap (φ ∘ₗ mulHom (basisElem p)) c)).trans
      (extend_linearMap (φ ∘ₗ mulHom.flip c) b)

/-- The product of two neighbours, one pair after another. -/
theorem sum_extendList_mul (f : List (PureElement m k S) → V) (bs : List (SliceAlgebra m k S)) :
    ∑ j : Fin (bs.length - 1), extendList f (bs.take (j : ℕ) ++
        ((bs[(j : ℕ)]'(by omega)) * (bs[(j : ℕ) + 1]'(by omega))) :: bs.drop ((j : ℕ) + 2)) =
      extendList (fun as => ∑ j : Fin (as.length - 1),
        extend (fun b => f (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)))
          (basisElem (as[(j : ℕ)]'(by omega)) * basisElem (as[(j : ℕ) + 1]'(by omega)))) bs := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => exact (extend_sum (V := V) (∅ : Finset ℕ) (fun _ _ => 0) b).symm
    | cons c bs =>
      have hR : (fun p => extendList (fun ps => ∑ j : Fin ((p :: ps).length - 1),
          extend (fun b => f ((p :: ps).take (j : ℕ) ++ b :: (p :: ps).drop ((j : ℕ) + 2)))
            (basisElem ((p :: ps)[(j : ℕ)]'(by omega)) *
              basisElem ((p :: ps)[(j : ℕ) + 1]'(by omega)))) (c :: bs)) =
          fun p => extend (fun q => extend (fun r => extendList (fun ps => f (r :: ps)) bs)
            (basisElem p * basisElem q)) c +
            ∑ j : Fin ((c :: bs).length - 1), extendList (fun ps => f (p :: ps))
              ((c :: bs).take (j : ℕ) ++ (((c :: bs)[(j : ℕ)]'(by omega)) *
                ((c :: bs)[(j : ℕ) + 1]'(by omega))) :: (c :: bs).drop ((j : ℕ) + 2)) :=
        funext fun p => by
          rw [ih, extendList_cons, extendList_cons, ← extend_add]
          refine congrArg (extend · c) (funext fun q => ?_)
          rw [← extendList_extend, ← extendList_add]
          exact congrArg (extendList · bs) (funext fun ps => Fin.sum_univ_succ _)
      refine Eq.trans ?_ (congrArg (extend · b) hR).symm
      rw [extend_add, extend_sum, extend_extend_mul]
      exact Fin.sum_univ_succ _

/-- The product of the algebra as a bilinear map. -/
theorem mul_eq (a b : SliceAlgebra m k S) : a * b = mulHom a b :=
  rfl

/-- The composites of two extensions. -/
theorem sum_extendList_take (f g : List (PureElement m k S) → SliceAlgebra m' k' S')
    (bs : List (SliceAlgebra m k S)) :
    ∑ j ∈ Finset.range (bs.length + 1), extendList f (bs.take j) * extendList g (bs.drop j) =
      extendList (fun as =>
        ∑ j ∈ Finset.range (as.length + 1), f (as.take j) * g (as.drop j)) bs := by
  induction bs generalizing f with
  | nil => simp [extendList]
  | cons b bs ih =>
    have hR : (fun p => extendList (fun ps => ∑ j ∈ Finset.range ((p :: ps).length + 1),
          f ((p :: ps).take j) * g ((p :: ps).drop j)) bs) =
        fun p => (∑ j ∈ Finset.range (bs.length + 1),
          extendList (fun ps => f (p :: ps)) (bs.take j) * extendList g (bs.drop j)) +
            f [] * extendList (fun ps => g (p :: ps)) bs := funext fun p => by
      rw [ih, mul_eq, ← extendList_linearMap, ← extendList_add]
      exact congrArg (extendList · bs) (funext fun ps => Finset.sum_range_succ' _ _)
    refine Eq.trans ?_ (congrArg (extend · b) hR).symm
    rw [extend_add, extend_sum]
    exact (Finset.sum_range_succ' _ _).trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ =>
        (extend_comp (mulHom.flip (extendList g (bs.drop j))) _ b).symm)
      (extend_comp (mulHom (f [])) _ b).symm)

/-- A function that is linear in every entry is the extension of its values on pure elements. -/
theorem eq_extendList {F : List (SliceAlgebra m k S) → V}
    (hF : ∀ l l', IsLinearMap SliceField fun b => F (l ++ b :: l'))
    (bs : List (SliceAlgebra m k S)) :
    F bs = extendList (fun as => F (as.map basisElem)) bs := by
  induction bs generalizing F with
  | nil => rfl
  | cons b bs ih =>
    refine Eq.trans ?_ (congrArg (extend · b) (funext fun p =>
      ih (F := fun l => F (basisElem p :: l)) fun l l' => hF (basisElem p :: l) l'))
    exact (extend_linearMap (IsLinearMap.mk' _ (hF [] bs)) b).symm

/-- The extension is linear in every entry. -/
theorem isLinearMap_extendList (f : List (PureElement m k S) → V)
    (l l' : List (SliceAlgebra m k S)) :
    IsLinearMap SliceField fun b => extendList f (l ++ b :: l') := by
  induction l generalizing f with
  | nil => exact (extend fun p => extendList (fun ps => f (p :: ps)) l').isLinear
  | cons c l ih =>
    have e : (fun b => extendList f (c :: l ++ b :: l')) = extend (fun p =>
        IsLinearMap.mk' _ (ih fun ps => f (p :: ps))) c := funext fun b =>
      extend_comp (LinearMap.applyₗ b) (fun p => IsLinearMap.mk' _ (ih fun ps => f (p :: ps))) c
    exact e ▸ LinearMap.isLinear _

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- **The maps of a type DA bimodule.**  Operations on pure elements are the coefficients of
exactly one family of maps `δ¹` that are linear in every element of the incoming algebra: the
coefficient of `y` in `δ¹(x, b₁, …, bₗ)` is `δ x [b₁, …, bₗ] y`. -/
theorem existsUnique_maps (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    ∃! δ : X.Gen → List (SliceAlgebra m₁ k₁ S₁) → X.Gen → SliceAlgebra m₂ k₂ S₂,
      (∀ x y l l', IsLinearMap SliceField fun b => δ x (l ++ b :: l') y) ∧
        ∀ x as y, δ x (as.map basisElem) y = X.op x as y :=
  ⟨fun x bs y => extendList (fun as => X.op x as y) bs,
    ⟨fun _ _ l l' => isLinearMap_extendList _ l l', fun _ as _ => extendList_map _ as⟩,
    fun δ h => funext fun x => funext fun bs => funext fun y =>
      (eq_extendList (F := fun l => δ x l y) (h.1 x y) bs).trans
        (congrArg (extendList · bs) (funext fun as => h.2 x as y))⟩

/-- **The structure equation on all elements.**  Let `δ` be the maps `δ¹` of the operations `X`:
they are linear in every element of the incoming algebra and have the coefficients `X.op` on pure
elements.  Their structure equation holds for all elements of the algebra exactly if it holds for
pure elements, where it is the relation of `X`. -/
theorem forall_relation_eq_zero_iff (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    {δ : X.Gen → List (SliceAlgebra m₁ k₁ S₁) → X.Gen → SliceAlgebra m₂ k₂ S₂}
    (hlin : ∀ x y l l', IsLinearMap SliceField fun b => δ x (l ++ b :: l') y)
    (hδ : ∀ x as y, δ x (as.map basisElem) y = X.op x as y) :
    (∀ x as y, X.relation x as y = 0) ↔ ∀ x (bs : List (SliceAlgebra m₁ k₁ S₁)) y,
      differential (δ x bs y) +
        (∑ j : Fin bs.length, δ x (bs.set (j : ℕ) (differential bs[(j : ℕ)])) y) +
        (∑ j : Fin (bs.length - 1), δ x (bs.take (j : ℕ) ++
          ((bs[(j : ℕ)]'(by omega)) * (bs[(j : ℕ) + 1]'(by omega))) :: bs.drop ((j : ℕ) + 2)) y) +
        ∑ j ∈ Finset.range (bs.length + 1), ∑ z, δ x (bs.take j) z * δ z (bs.drop j) y = 0 := by
  have e : ∀ x bs y, δ x bs y = extendList (fun as => X.op x as y) bs := fun x bs y =>
    (eq_extendList (F := fun l => δ x l y) (hlin x y) bs).trans
      (congrArg (extendList · bs) (funext fun as => hδ x as y))
  have key : ∀ x (bs : List (SliceAlgebra m₁ k₁ S₁)) y,
      extendList (fun as => X.relation x as y) bs = differential (δ x bs y) +
        (∑ j : Fin bs.length, δ x (bs.set (j : ℕ) (differential bs[(j : ℕ)])) y) +
        (∑ j : Fin (bs.length - 1), δ x (bs.take (j : ℕ) ++
          ((bs[(j : ℕ)]'(by omega)) * (bs[(j : ℕ) + 1]'(by omega))) :: bs.drop ((j : ℕ) + 2)) y) +
        ∑ j ∈ Finset.range (bs.length + 1), ∑ z, δ x (bs.take j) z * δ z (bs.drop j) y := by
    intro x bs y
    simp only [e]
    rw [sum_extendList_set, sum_extendList_mul, Finset.sum_comm, ← extendList_linearMap,
      ← extendList_add, ← extendList_add]
    simp only [sum_extendList_take]
    rw [← extendList_sum, ← extendList_add]
    exact congrArg (extendList · bs) (funext fun as => congrArg (_ + ·) Finset.sum_comm)
  refine ⟨fun h x bs y => ?_, fun h x as y => ?_⟩
  · rw [← key]
    simp only [h]
    exact extendList_zero bs
  · rw [← extendList_map (fun as => X.relation x as y) as, key]
    exact h x _ y

end Checks.BorderedKnot

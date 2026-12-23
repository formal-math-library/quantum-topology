import Canon.AlgebraicTopology.SimplicialSet.BousfieldKanCompletion
import Mathlib.CategoryTheory.Monad.Types

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.SimplicialSet.BousfieldKanCompletion

/-- The maybe monad `X ↦ X ⊔ {∗}` on `Type`: unit `some`, multiplication `join`. -/
abbrev maybe : Monad Type := ofTypeMonad Option

variable (X : Type)

/-- The cosimplicial type `[n] ↦ [n] ⊔ X`, a monotone map acting on the vertices. -/
def maybeRes : CosimplicialObject Type where
  obj n := Fin (n.len + 1) ⊕ X
  map f := ↾Sum.map f.toOrderHom id
  map_id _ := by ext (k | x) <;> rfl
  map_comp _ _ := by ext (k | x) <;> rfl

/-- The augmented cosimplicial type `X → [•] ⊔ X`, augmented by the inclusion of `X`. -/
def maybeAug : CosimplicialObject.Augmented Type where
  left := X
  right := maybeRes X
  hom := { app _ := ↾Sum.inr, naturality _ _ _ := rfl }

/-- `Optionⁿ X → Fin n ⊕ X`: the point added at depth `k` (from the outside) goes to `k`. -/
def flat : (n : ℕ) → maybe.powObj X n → Fin n ⊕ X
  | 0, x => Sum.inr x
  | n + 1, b => Option.elim (α := maybe.powObj X n) b (Sum.inl 0)
      (fun b' => Sum.map Fin.succ id (flat n b'))

/-- `Fin n ⊕ X → Optionⁿ X`, the inverse of `flat`. -/
def unflat : (n : ℕ) → Fin n ⊕ X → maybe.powObj X n
  | 0, Sum.inr x => x
  | 0, Sum.inl k => k.elim0
  | n + 1, Sum.inl ⟨0, _⟩ => (none : Option (maybe.powObj X n))
  | n + 1, Sum.inl ⟨k + 1, h⟩ =>
      (some (unflat n (Sum.inl ⟨k, Nat.lt_of_succ_lt_succ h⟩)) : Option (maybe.powObj X n))
  | n + 1, Sum.inr x => (some (unflat n (Sum.inr x)) : Option (maybe.powObj X n))

theorem flat_unflat : ∀ (n : ℕ) (p : Fin n ⊕ X), flat X n (unflat X n p) = p
  | 0, Sum.inr _ => rfl
  | 0, Sum.inl k => k.elim0
  | n + 1, Sum.inl ⟨0, _⟩ => rfl
  | n + 1, Sum.inl ⟨k + 1, h⟩ => by
    change Sum.map Fin.succ id (flat X n (unflat X n (Sum.inl ⟨k, _⟩))) = _
    rw [flat_unflat n]
    rfl
  | n + 1, Sum.inr x => by
    change Sum.map Fin.succ id (flat X n (unflat X n (Sum.inr x))) = _
    rw [flat_unflat n]
    rfl

theorem unflat_flat : ∀ (n : ℕ) (b : maybe.powObj X n), unflat X n (flat X n b) = b
  | 0, _ => rfl
  | n + 1, b => by
    match b with
    | (none : Option (maybe.powObj X n)) => rfl
    | some b' =>
      have ih := unflat_flat n b'
      change unflat X (n + 1) (Sum.map Fin.succ id (flat X n b')) = some b'
      rcases hb : flat X n b' with ⟨k, hk⟩ | x
      · rw [hb] at ih
        exact congrArg some ih
      · rw [hb] at ih
        exact congrArg some ih

open Simplicial in
/-- `Optionⁿ⁺¹ X ≅ [n] ⊔ X`. -/
def maybeIso (n : ℕ) : (maybeRes X).obj ⦋n⦌ ≅ maybe.powObj X (n + 1) :=
  Equiv.toIso ⟨unflat X (n + 1), flat X (n + 1), fun p => flat_unflat X (n + 1) p,
    fun b => unflat_flat X (n + 1) b⟩

theorem flat_insertUnit : ∀ (n i : ℕ) (hi : i < n + 1) (b : maybe.powObj X n),
    flat X (n + 1) (maybe.insertUnit X n i b) =
      Sum.map (Fin.succAbove ⟨i, hi⟩) id (flat X n b)
  | n, 0, _, b => by
    rw [Monad.insertUnit.eq_1]
    change Sum.map Fin.succ id (flat X n b) = _
    rw [Fin.zero_eta, Fin.succAbove_zero]
  | 0, _ + 1, hi, _ => absurd hi (by omega)
  | n + 1, i + 1, hi, b => by
    rw [Monad.insertUnit.eq_3]
    match b with
    | (none : Option (maybe.powObj X n)) =>
      change Sum.inl 0 = Sum.inl ((Fin.succ ⟨i, by omega⟩).succAbove 0)
      rw [Fin.succ_succAbove_zero]
    | some b' =>
      change Sum.map Fin.succ id (flat X (n + 1) (maybe.insertUnit X n i b')) =
        Sum.map (Fin.succ ⟨i, by omega⟩).succAbove id (Sum.map Fin.succ id (flat X n b'))
      rw [flat_insertUnit n i (by omega) b']
      rcases flat X n b' with k | x
      · exact congrArg Sum.inl (Fin.succ_succAbove_succ _ k).symm
      · rfl

theorem flat_multiplyAt : ∀ (n i : ℕ) (hi : i < n + 1) (b : maybe.powObj X (n + 2)),
    flat X (n + 1) (maybe.multiplyAt X n i b) =
      Sum.map (Fin.predAbove ⟨i, hi⟩) id (flat X (n + 2) b)
  | n, 0, _, b => by
    rw [Fin.zero_eta, Monad.multiplyAt.eq_1]
    match b with
    | (none : Option (Option (maybe.powObj X n))) =>
      change Sum.inl 0 = Sum.inl ((0 : Fin (n + 1)).predAbove 0)
      rw [Fin.predAbove_right_zero]
    | some (none : Option (maybe.powObj X n)) =>
      change Sum.inl 0 = Sum.inl ((0 : Fin (n + 1)).predAbove (Fin.succ 0))
      rw [Fin.predAbove_zero_succ]
    | some (some c) =>
      change Sum.map Fin.succ id (flat X n c) =
        Sum.map (Fin.predAbove 0) id (Sum.map Fin.succ id (Sum.map Fin.succ id (flat X n c)))
      rcases flat X n c with k | x
      · exact congrArg Sum.inl Fin.predAbove_zero_succ.symm
      · rfl
  | 0, _ + 1, hi, _ => absurd hi (by omega)
  | n + 1, i + 1, hi, b => by
    rw [Monad.multiplyAt.eq_3]
    match b with
    | (none : Option (maybe.powObj X (n + 2))) =>
      change Sum.inl 0 = Sum.inl ((Fin.succ ⟨i, by omega⟩).predAbove 0)
      rw [Fin.predAbove_right_zero]
    | some b' =>
      change Sum.map Fin.succ id (flat X (n + 1) (maybe.multiplyAt X n i b')) =
        Sum.map (Fin.succ ⟨i, by omega⟩).predAbove id (Sum.map Fin.succ id (flat X (n + 2) b'))
      rw [flat_multiplyAt n i (by omega) b']
      rcases flat X (n + 2) b' with k | x
      · exact congrArg Sum.inl (Fin.succ_predAbove_succ _ k).symm
      · rfl

/-- The monad resolution `X → [•] ⊔ X` of `X` for the maybe monad on `Type`. -/
def maybeResolution : maybe.CosimplicialResolution X where
  toAugmented := maybeAug X
  iso := maybeIso X
  isoLeft := Iso.refl X
  δ_eq n i := by
    ext p
    change Sum.map (SimplexCategory.δ i).toOrderHom id (p : Fin (n + 1) ⊕ X) =
      flat X (n + 2) (maybe.insertUnit X (n + 1) i (unflat X (n + 1) p))
    rw [flat_insertUnit X (n + 1) i i.isLt]
    exact (congrArg (Sum.map (Fin.succAbove i) id) (flat_unflat X (n + 1) p)).symm
  σ_eq n i := by
    ext p
    change Sum.map (SimplexCategory.σ i).toOrderHom id (p : Fin (n + 2) ⊕ X) =
      flat X (n + 1) (maybe.multiplyAt X n i (unflat X (n + 2) p))
    rw [flat_multiplyAt X n i i.isLt]
    exact (congrArg (Sum.map (Fin.predAbove i) id) (flat_unflat X (n + 2) p)).symm
  hom_eq := by
    ext x
    change Sum.inr x = flat X 1 (some x)
    rfl

/-- The model: the monad resolution `Bool → Option Bool ⇉ Option² Bool ⋯` of `X = Bool` for the
maybe monad `X ↦ X ⊔ {∗}` on types, in the form `[n] ↦ [n] ⊔ Bool`; the cofaces `Tⁱ η` and
codegeneracies `Tⁱ μ` act on the added points as `δ i` and `σ i` act on vertices.
Original citation: Riehl, Categorical Homotopy Theory, p. 199-200.
See more: Bousfield, Cosimplicial resolutions and homotopy spectral sequences in model categories,
arXiv:math/0312531, §7.1 (the monad resolution); Riehl, Verity, Homotopy coherent adjunctions and
the formal theory of monads, arXiv:1310.8279.
Catalogue: ht-con-cosimplicial-resolution-associated-to-a-monad. -/
def maybeResolutionBool : maybe.CosimplicialResolution Bool :=
  maybeResolution Bool

end HT.Witnesses.AlgebraicTopology.SimplicialSet.BousfieldKanCompletion


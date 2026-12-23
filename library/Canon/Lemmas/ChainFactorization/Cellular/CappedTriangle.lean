/-
The triangle with its outgoing boundary capped.
-/
import Canon.ChainFactorization.CellularGluing
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.CellularUnion.Classes
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells

/-!
# Capping a triangle

The disc that merges the intervals `(a, b)` and `(b, a)` into `(a, a)`, followed by the disc with
one incoming interval, is the pairing, for every power of the determinant and with sign `+1`.

* `ChainFactorization.glueSum_mult_counit`: the computation on chains.
-/

universe w u

namespace ChainFactorization

variable {L : Type u}

/-- The disc with one incoming interval is a surface. -/
theorem isNodal_counit (a : L) :
    CellList.IsNodal ([.disc [(0, some a)], .openIn ⟨0, Nat.one_pos⟩ 0] :
      CellList (openBoundary [(a, a)]) (openBoundary [])) := by
  refine ⟨by simp [CellList.slots, CellItem.word],
    by simp [CellList.slots, CellItem.word, CellItem.ends], List.Perm.refl _, List.Perm.refl _,
    List.Perm.refl _,
    List.Perm.refl _, by simp, by simp, by simp, ?_, by simp, by simp, ?_,
    by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro o x h
    obtain ⟨rfl, rfl⟩ : o = ⟨0, Nat.one_pos⟩ ∧ x = 0 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro x hx h
    simp [CellList.slots, CellItem.word] at hx
    subst hx
    simp [CellList.labelAfter, CellItem.word] at h

/-- The merging disc followed by the disc with one incoming interval is the pairing. -/
theorem glueSum_mult_counit (K : Type w) [CommRing K] (d : ℤ) (a b : L) :
    CellList.glueSum K d (Disc.mult [a, b, a] (by simp)).cell
        ([.disc [(0, some a)], .openIn ⟨0, Nat.one_pos⟩ 0] :
          CellList (openBoundary [(a, a)]) (openBoundary [])) =
      chainClass K d (Disc.pairing a b).cell := by
  let α := openBoundary (Disc.mult [a, b, a] (by simp)).source
  let β := openBoundary ([] : List (L × L))
  let post : CellList α β := [.openIn ⟨0, Nat.two_pos⟩ 0, .openIn ⟨1, Nat.one_lt_two⟩ 2]
  let l₀ : CellList α β :=
    .disc [(1, some a)] :: .disc [(0, some b), (2, some a), (4, some a)] :: .edge 1 4 :: post
  have e : CellList.glueTerms d (Disc.mult [a, b, a] (by simp)).cell
      ([.disc [(0, some a)], .openIn ⟨0, Nat.one_pos⟩ 0] :
        CellList (openBoundary [(a, a)]) (openBoundary [])) = [(0, l₀)] := rfl
  have s₀ : l₀.IsNodal := CellList.isNodal_glueTerms
    (Disc.isNodal_cell (Disc.mult [a, b, a] (by simp))) (isNodal_counit a) d
    (t := ((0 : ℤ), l₀)) (e ▸ List.mem_singleton_self _)
  have r₁ := CellRelation.exchange (d := d) [.disc [(1, some a)]] post
    (.disc [(0, some b), (2, some a), (4, some a)]) (.edge 1 4)
  have s₁ := r₁.isNodal (l := l₀) s₀ (Units.ne_zero _)
  have r₂ := CellRelation.reverse (d := d) [.disc [(1, some a)]]
    (.disc [(0, some b), (2, some a), (4, some a)] :: post) 1 4
  have s₂ := r₂.isNodal (l := _) s₁ (Units.ne_zero _)
  have r₃ := CellRelation.rotate (d := d) (α := α) (β := β) [.disc [(1, some a)], .edge 4 1] post
    (0, some b) [(2, some a), (4, some a)]
  have s₃ := r₃.isNodal (l := _) s₂ (by simp [CellItem.rotationSign])
  have r₄ := CellRelation.rotate (d := d) (α := α) (β := β) [.disc [(1, some a)], .edge 4 1] post
    (2, some a) [(4, some a), (0, some b)]
  have s₄ := r₄.isNodal (l := _) s₃ (by simp [CellItem.rotationSign])
  have r₅ := CellRelation.absorbUnit (d := d) (α := α) (β := β) [] post
    4 1 (some a) (some a) (0, some b) (2, some a) rfl rfl
  have s₅ := r₅.isNodal (l := _) s₄ one_ne_zero
  show signedSum K (chainClass K d) _ = _
  rw [e]
  refine Eq.trans (show _ = chainClass K d l₀ by
    rw [signedSum_cons, signedSum_nil, add_zero]; simp) ?_
  erw [chainClass_eq_smul s₀ (r₁.degree_eq (Units.ne_zero _)) r₁]
  erw [chainClass_eq_smul s₁ (r₂.degree_eq (Units.ne_zero _)) r₂,
    chainClass_eq_smul s₂ (r₃.degree_eq (by simp [CellItem.rotationSign])) r₃,
    chainClass_eq_smul s₃ (r₄.degree_eq (by simp [CellItem.rotationSign])) r₄,
    chainClass_eq_smul s₄ (r₅.degree_eq one_ne_zero) r₅]
  rw [← chainClass_map_mapSlots_of_injOn (g := fun n => n / 2) s₅
    (by intro x hx y hy; simp [post, CellList.slots, CellItem.word] at hx hy; omega)]
  simp only [CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.rotationSign,
    List.length_cons, List.length_nil]
  rcases Int.even_or_odd d with hd | hd <;>
    simp [Int.negOnePow_even, Int.negOnePow_odd, hd, chains_one_smul, post]
  · rfl
  · erw [neg_one_smul K (M := SurfaceChains K d α β), neg_one_smul K (M := SurfaceChains K d α β),
      neg_neg]
    rfl

end ChainFactorization

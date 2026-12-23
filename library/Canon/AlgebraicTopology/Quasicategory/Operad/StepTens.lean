import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut

open CategoryTheory Opposite

noncomputable section

namespace SimplexCategory

/-- `x < #{y | α y < i}` exactly when `α x < i`: the pullback of `{y < i} ∪ {y ≥ i}` along the
monotone `α` is the cut at `#{y | α y < i}`.
See more: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 463.

Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
theorem lt_cutThreshold_iff {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ)
    (x : Fin (m + 1)) : x.val < cutThreshold α i ↔ (α x).val < i := by
  constructor
  · intro hx; by_contra h
    have hle : cutThreshold α i ≤ x.val := by
      rw [cutThreshold, ← Fin.card_Iio x]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_filter] at hy; rw [Finset.mem_Iio]; by_contra hxy
      exact h (lt_of_le_of_lt (Fin.le_def.1 (α.monotone (not_lt.1 hxy))) hy.2)
    omega
  · intro hx
    have hle : x.val + 1 ≤ cutThreshold α i := by
      rw [cutThreshold, ← Fin.card_Iic x]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_Iic] at hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        lt_of_le_of_lt (Fin.le_def.1 (α.monotone hy)) hx⟩
    omega

/-- `φ(α)` sends the point `k + 1` of `⟨n⟩°` to the point `j + 1` of `⟨m⟩°` exactly when
`α(j) < k + 1 ≤ α(j + 1)`.
See more: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 463.

Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
theorem cutMap_eq_some_iff {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin n) (j : Fin m) :
    cutMap α k = some j ↔ (α j.castSucc : ℕ) ≤ k ∧ (k : ℕ) < α j.succ := by
  have h₁ := lt_cutThreshold_iff α (k.val + 1) j.castSucc
  have h₂ := lt_cutThreshold_iff α (k.val + 1) j.succ
  rw [Fin.val_castSucc] at h₁
  rw [Fin.val_succ] at h₂
  have hj := j.isLt
  unfold cutMap
  split_ifs with h
  · rw [Option.some.injEq, Fin.ext_iff]
    show cutThreshold α (k.val + 1) - 1 = j.val ↔ _
    omega
  · simp only [false_iff]
    omega

/-- For `lo ≤ hi ≤ N`, the members of `0, …, N - 1` lying in `[lo, hi)`, in order, are
`lo, …, hi - 1`.
Used for: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 463.

Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
theorem filter_range'_interval (N lo hi : ℕ) (h₁ : lo ≤ hi) (h₂ : hi ≤ N) :
    (List.range' 0 N).filter (fun m => decide (lo ≤ m ∧ m < hi)) = List.range' lo (hi - lo) := by
  obtain ⟨a, rfl⟩ : ∃ a, hi = lo + a := ⟨hi - lo, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, N = lo + a + c := ⟨N - (lo + a), by omega⟩
  rw [Nat.add_sub_cancel_left, ← List.range'_append_1, ← List.range'_append_1,
    List.filter_append, List.filter_append]
  have e₁ : (List.range' 0 lo).filter (fun m => decide (lo ≤ m ∧ m < lo + a)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by
      rw [List.mem_range'_1] at hx; simp only [decide_eq_true_eq]; omega
  have e₂ : (List.range' (0 + lo) a).filter (fun m => decide (lo ≤ m ∧ m < lo + a)) =
      List.range' lo a := by
    rw [Nat.zero_add]
    exact List.filter_eq_self.2 fun x hx => by
      rw [List.mem_range'_1] at hx; simp only [decide_eq_true_eq]; omega
  have e₃ : (List.range' (0 + (lo + a)) c).filter (fun m => decide (lo ≤ m ∧ m < lo + a)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by
      rw [List.mem_range'_1] at hx; simp only [decide_eq_true_eq]; omega
  rw [e₁, e₂, e₃, List.nil_append, List.append_nil]

/-- The fibre of `φ(α) : ⟨n⟩ → ⟨m⟩` over `j + 1`, as a list of values: the consecutive points
`α(j) + 1, …, α(j + 1)` (as `Fin n`: `α(j), …, α(j + 1) - 1`), in increasing order.
See more: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 463.

Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
theorem cutFunctor_fibre_map_val {a b : SimplexCategory} (α : a ⟶ b) (j : Fin a.len) :
    (Ass.Hom.fibre (cutFunctor.map α.op) j).map Fin.val =
      List.range' (α.toOrderHom j.castSucc) (α.toOrderHom j.succ - α.toOrderHom j.castSucc) := by
  have hhi := (α.toOrderHom j.succ).isLt
  have hle : (α.toOrderHom j.castSucc : ℕ) ≤ α.toOrderHom j.succ :=
    α.toOrderHom.monotone (Fin.castSucc_lt_succ (i := j)).le
  show ((List.finRange b.len).filter fun k =>
      decide (cutMap α.toOrderHom k = some j)).map Fin.val = _
  rw [List.filter_congr (q := (fun m : ℕ => decide ((α.toOrderHom j.castSucc : ℕ) ≤ m ∧
      m < α.toOrderHom j.succ)) ∘ Fin.val) (fun k _ => by
    rw [Function.comp_apply, decide_eq_decide]; exact cutMap_eq_some_iff _ k j)]
  rw [← List.filter_map, List.map_coe_finRange_eq_range, List.range_eq_range']
  exact filter_range'_interval _ _ _ hle (Nat.lt_succ_iff.1 hhi)

/-- Following the consecutive pairs `(g(a), g(a + 1)), …, (g(a + d - 1), g(a + d))` from `g(a)`
ends at `g(a + d)`.
See more: Lurie, Higher Algebra, Definition 4.4.1.1, pdf p. 558.

Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
theorem tensChain_range' {K : ℕ} (g : ℕ → Fin (K + 1)) (a d : ℕ) :
    Tens.chain (g a) ((List.range' a d).map fun m => (g m, g (m + 1))) = some (g (a + d)) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [List.range'_succ, List.map_cons]
    simp only [Tens.chain, List.foldlM_cons, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rw [show a + (d + 1) = a + 1 + d by omega]
    exact ih (a + 1)

/-- `Φ(f) = (φ([n]), [k], c₋, c₊)` for `f : [n] → [k]` in `Step`: `c₋(i) = f(i - 1)`,
`c₊(i) = f(i)` for `i ∈ ⟨n⟩°`.
See more: Lurie, Higher Algebra, Definition 4.4.1.12, pdf p. 560.
Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
def Step.toTensObj (f : Step) : Tens where
  n := f.obj.unop.left.len
  k := f.obj.unop.right.len
  lo i := f.obj.unop.hom.toOrderHom i.castSucc
  hi i := f.obj.unop.hom.toOrderHom i.succ
  lo_le_hi i := f.obj.unop.hom.toOrderHom.monotone (Fin.castSucc_lt_succ (i := i)).le
  hi_le_succ i := f.property i

/-- For a square `α : f ⟶ g` of `Step` (`α₀ : [n_g] → [n_f]`, `α₁ : [k_g] → [k_f]`), the chain
condition of `Tens⊗` holds for `(φ(α₀), α₁)` over every `j ∈ ⟨n_g⟩°`: the fibre of `φ(α₀)` over
`j` strings `α₁ c₋(j) = f(α₀(j - 1)) ≤ ⋯ ≤ f(α₀(j)) = α₁ c₊(j)`.
See more: Lurie, Higher Algebra, Definition 4.4.1.12, pdf p. 560.

Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
theorem Step.toTens_chain {f g : Step} (α : f ⟶ g) (j : Fin g.obj.unop.left.len) :
    Tens.chain (α.hom.unop.right.toOrderHom (g.obj.unop.hom.toOrderHom j.castSucc))
      ((Ass.Hom.fibre (cutFunctor.map α.hom.unop.left.op) j).map fun i =>
        (f.obj.unop.hom.toOrderHom i.castSucc, f.obj.unop.hom.toOrderHom i.succ)) =
      some (α.hom.unop.right.toOrderHom (g.obj.unop.hom.toOrderHom j.succ)) := by
  have hw : ∀ x, α.hom.unop.right.toOrderHom (g.obj.unop.hom.toOrderHom x) =
      f.obj.unop.hom.toOrderHom (α.hom.unop.left.toOrderHom x) := fun x =>
    (congrArg (fun h => h.toOrderHom x) α.hom.unop.w).symm
  let G : ℕ → Fin (f.obj.unop.right.len + 1) := fun m =>
    f.obj.unop.hom.toOrderHom ⟨min m f.obj.unop.left.len, by omega⟩
  have hG : ∀ x : Fin (f.obj.unop.left.len + 1), f.obj.unop.hom.toOrderHom x = G x.val :=
    fun x => congrArg _ (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 x.isLt)).symm)
  have hle : (α.hom.unop.left.toOrderHom j.castSucc : ℕ) ≤ α.hom.unop.left.toOrderHom j.succ :=
    α.hom.unop.left.toOrderHom.monotone (Fin.castSucc_lt_succ (i := j)).le
  have hmap : (Ass.Hom.fibre (cutFunctor.map α.hom.unop.left.op) j).map (fun i =>
      (f.obj.unop.hom.toOrderHom i.castSucc, f.obj.unop.hom.toOrderHom i.succ)) =
      ((Ass.Hom.fibre (cutFunctor.map α.hom.unop.left.op) j).map Fin.val).map
        (fun m => (G m, G (m + 1))) := by
    rw [List.map_map]
    exact List.map_congr_left fun (i : Fin f.obj.unop.left.len) _ =>
      Prod.ext (hG i.castSucc) (hG i.succ)
  rw [hmap, cutFunctor_fibre_map_val, hw, hw, hG, hG, tensChain_range',
    Nat.add_sub_cancel' hle]

/-- The functor `Φ : Step → Tens⊗`: `f ↦ (φ([n]), [k], c₋, c₊)` with `c₋(i) = f(i - 1)`,
`c₊(i) = f(i)`; a square `α` (`α₀ : [n] → [n']`, `α₁ : [k] → [k']`) to `(φ(α₀), α₁)`.
See more: Lurie, Higher Algebra, Definition 4.4.1.12, pdf p. 560.
Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
def Step.toTens : Step ⥤ Tens where
  obj := Step.toTensObj
  map α := ⟨cutFunctor.map α.hom.unop.left.op, α.hom.unop.right, Step.toTens_chain α⟩
  map_id f := by
    refine Tens.Hom.ext ?_ rfl
    exact cutFunctor.map_id (op f.obj.unop.left)
  map_comp α β := by
    refine Tens.Hom.ext ?_ rfl
    exact cutFunctor.map_comp α.hom.unop.left.op β.hom.unop.left.op

/-- The square of Definition 4.4.1.12 commutes: `Step → Tens⊗ → Assoc⊗ × Δᵒᵖ` is
`Step → Δᵒᵖ × Δᵒᵖ → Assoc⊗ × Δᵒᵖ` (`f ↦ ([n], [k])`, then `φ × id`).
See more: Lurie, Higher Algebra, Definition 4.4.1.12, pdf p. 560.
Catalogue: ht-def-the-category-step-and-the-functor-step-tens. -/
theorem Step.toTens_comp_prod :
    Step.toTens ⋙ Tens.toAss.prod' Tens.toDeltaOp =
      Step.source.prod' Step.target ⋙ cutFunctor.prod (𝟭 _) :=
  rfl

end SimplexCategory

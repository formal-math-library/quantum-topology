import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.ActionCategory

/-!
# Simplicial abelian groups are Kan complexes

* `surjective_restrictFamilies_horn`: a family on a horn with values in a simplicial abelian group
  extends to the simplex.  The proof corrects a simplex on one face after the other, from both ends
  towards the vertex of the horn.
-/

open CategoryTheory Limits Opposite Simplicial SSet SimplicialObject

namespace ComplementaryLemmas.SegalPrecategory

variable {Z : SimplicialObject AddCommMonCat.{0}} {n : ℕ} {k : Fin (n + 1)}
  (φ : families (horn.{0} n k : SSet.{0}) Z)

/-- The value of a family on a horn at a map of simplices that misses a vertex other than `k`. -/
def hornValue {m : SimplexCategory} (τ : m ⟶ ⦋n⦌)
    (h : ∃ j, j ≠ k ∧ j ∉ Set.range τ.toOrderHom) : Z.obj (op m) :=
  φ.1 (op m) ⟨stdSimplex.objEquiv.symm τ, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hj'⟩ := h
    exact ⟨j, hj, hj'⟩⟩

/-- The values of a family on a horn are natural. -/
theorem hornValue_comp {m m' : SimplexCategory} (θ : m' ⟶ m) (τ : m ⟶ ⦋n⦌)
    (h : ∃ j, j ≠ k ∧ j ∉ Set.range τ.toOrderHom)
    (h' : ∃ j, j ≠ k ∧ j ∉ Set.range (θ ≫ τ).toOrderHom) :
    (Z.map θ.op).hom (hornValue φ τ h) = hornValue φ (θ ≫ τ) h' :=
  (φ.2 θ.op _).symm

/-- A simplex agrees with a family on a horn on the faces that miss a vertex of `S`. -/
def Agrees (y : Z.obj (op ⦋n⦌)) (S : Set (Fin (n + 1))) : Prop :=
  ∀ ⦃m : SimplexCategory⦄ (τ : m ⟶ ⦋n⦌) (h : ∃ j, j ≠ k ∧ j ∉ Set.range τ.toOrderHom),
    ∀ l ∈ S, l ∉ Set.range τ.toOrderHom → (Z.map τ.op).hom y = hornValue φ τ h

variable {φ}

/-- A simplex that agrees with the family on the faces missing a vertex of `S` can be corrected on
the face missing `j`, by the degeneracy that moves `j` to a vertex outside `S`. -/
theorem exists_agrees_insert (hZ : ∀ x : Z.obj (op ⦋n⦌), ∃ y, x + y = 0) {S : Set (Fin (n + 1))}
    {j : Fin (n + 1)} (hj : j ≠ k) (ρ : ⦋n⦌ ⟶ ⦋n⦌) (h1 : ∀ i, i ≠ j → ρ.toOrderHom i = i)
    (h2 : ρ.toOrderHom j ≠ j) (h3 : ρ.toOrderHom j ∉ S) {y : Z.obj (op ⦋n⦌)} (hy : Agrees φ y S) :
    ∃ y', Agrees φ y' (insert j S) := by
  have hρ : ∃ i, i ≠ k ∧ i ∉ Set.range ρ.toOrderHom := by
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    by_cases hij : i = j
    · exact h2 (hij ▸ hi)
    · exact hij ((h1 i hij).symm.trans hi)
  obtain ⟨v, hv⟩ := hZ ((Z.map ρ.op).hom y)
  refine ⟨y + (hornValue φ ρ hρ + v), fun m τ h l hl hlτ ↦ ?_⟩
  have hv' : (Z.map (τ ≫ ρ).op).hom y + (Z.map τ.op).hom v = 0 := by
    have := congrArg (Z.map τ.op).hom hv
    rw [map_add, map_zero] at this
    rw [← this, op_comp, Z.map_comp]
    rfl
  rw [map_add, map_add]
  have hτρ : ∃ i, i ≠ k ∧ i ∉ Set.range (τ ≫ ρ).toOrderHom := by
    obtain ⟨i, hi, hi'⟩ := hρ
    exact ⟨i, hi, fun ⟨a, ha⟩ ↦ hi' ⟨τ.toOrderHom a, ha⟩⟩
  rw [hornValue_comp φ τ ρ hρ hτρ]
  rcases hl with rfl | hl
  · have h4 : τ ≫ ρ = τ := by
      ext i
      exact congrArg Fin.val (h1 _ fun hi ↦ hlτ ⟨i, hi⟩)
    have h5 : hornValue φ (τ ≫ ρ) hτρ = hornValue φ τ h := by simp only [h4]
    rw [h4] at hv'
    rw [h5, add_left_comm, hv', add_zero]
  · have h4 : l ∉ Set.range (τ ≫ ρ).toOrderHom := by
      rintro ⟨i, hi⟩
      change ρ.toOrderHom (τ.toOrderHom i) = l at hi
      by_cases hij : τ.toOrderHom i = j
      · rw [hij] at hi
        exact h3 (hi ▸ hl)
      · exact hlτ ⟨i, (h1 _ hij).symm.trans hi⟩
    rw [← hy (τ ≫ ρ) hτρ l hl h4, hv', add_zero]
    exact hy τ h l hl hlτ

/-- The map that moves the vertex `j` to the next one. -/
def raise (j : Fin (n + 1)) (h : j.val < n) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun i := if i = j then ⟨j.val + 1, by omega⟩ else i
      monotone' a b hab := by
        have : a.val ≤ b.val := hab
        dsimp only
        split_ifs with h1 h2 h2 <;> rw [Fin.le_def] <;> simp only [Fin.ext_iff] at * <;> omega }

/-- The map that moves the vertex `j` to the previous one. -/
def lower (j : Fin (n + 1)) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun i := if i = j then ⟨j.val - 1, by omega⟩ else i
      monotone' a b hab := by
        have : a.val ≤ b.val := hab
        dsimp only
        split_ifs with h1 h2 h2 <;> rw [Fin.le_def] <;> simp only [Fin.ext_iff] at * <;> omega }

/-- There is a simplex that agrees with the family on the faces missing one of the first `a`
vertices. -/
theorem exists_agrees_lt (hZ : ∀ x : Z.obj (op ⦋n⦌), ∃ y, x + y = 0) (a : ℕ) (ha : a ≤ k.val) :
    ∃ y, Agrees φ y {l | l.val < a} := by
  induction a with
  | zero => exact ⟨0, fun _ _ _ l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | succ a ih =>
    obtain ⟨y, hy⟩ := ih (by omega)
    have hk := k.isLt
    let j : Fin (n + 1) := ⟨a, by omega⟩
    obtain ⟨y', hy'⟩ := exists_agrees_insert hZ (j := j)
      (by simp only [j, ne_eq, Fin.ext_iff]; omega)
      (raise j (by simp only [j]; omega)) (fun i hi ↦ if_neg hi)
      (by
        change (if j = j then _ else _) ≠ j
        rw [if_pos rfl]
        simp [Fin.ext_iff])
      (by
        change (if j = j then _ else _) ∉ _
        rw [if_pos rfl]
        simp [j]) hy
    refine ⟨y', fun m τ h l hl hlτ ↦ hy' τ h l ?_ hlτ⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show l.val < a + 1 from hl) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (Fin.ext h1)

/-- There is a simplex that agrees with the family on the faces missing a vertex before `k` or one
of the last `d` vertices. -/
theorem exists_agrees_gt (hZ : ∀ x : Z.obj (op ⦋n⦌), ∃ y, x + y = 0) (d : ℕ)
    (hd : d ≤ n - k.val) : ∃ y, Agrees φ y {l | l.val < k.val ∨ n - d < l.val} := by
  induction d with
  | zero =>
    obtain ⟨y, hy⟩ := exists_agrees_lt (φ := φ) hZ k.val le_rfl
    refine ⟨y, fun m τ h l hl hlτ ↦ hy τ h l ?_ hlτ⟩
    rcases hl with h1 | h1
    · exact h1
    · exact absurd l.isLt (by omega)
  | succ d ih =>
    obtain ⟨y, hy⟩ := ih (by omega)
    have hk := k.isLt
    let j : Fin (n + 1) := ⟨n - d, by omega⟩
    obtain ⟨y', hy'⟩ := exists_agrees_insert hZ (j := j)
      (by simp only [j, ne_eq, Fin.ext_iff]; omega)
      (lower j) (fun i hi ↦ if_neg hi)
      (by
        change (if j = j then _ else _) ≠ j
        rw [if_pos rfl]
        simp only [j, ne_eq, Fin.ext_iff]
        omega)
      (by
        change (if j = j then _ else _) ∉ _
        rw [if_pos rfl]
        simp only [j, Set.mem_ofPred_eq, not_or]
        omega) hy
    refine ⟨y', fun m τ h l hl hlτ ↦ hy' τ h l ?_ hlτ⟩
    rcases hl with h1 | h1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : n - d < l.val
      · exact Or.inr (Or.inr h2)
      · exact Or.inl (Fin.ext (by simp only [j]; omega))

/-- The family on the standard simplex given by a simplex. -/
def simplexFamily (y : Z.obj (op ⦋n⦌)) : families (Δ[n] : SSet.{0}) Z :=
  ⟨fun _ x ↦ (Z.map (stdSimplex.objEquiv x).op).hom y, fun m m' θ x ↦ by
    have h : (stdSimplex.objEquiv ((Δ[n] : SSet.{0}).map θ x)).op =
        (stdSimplex.objEquiv x).op ≫ θ := by
      rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
      rfl
    exact (congrArg (fun g ↦ (Z.map g).hom y) h).trans
      (congrArg (fun g ↦ g.hom y) (Z.map_comp (stdSimplex.objEquiv x).op θ))⟩

/-- Simplicial abelian groups are Kan complexes: a family on a horn with values in a simplicial
abelian group extends to the simplex. -/
theorem surjective_restrictFamilies_horn (hZ : ∀ x : Z.obj (op ⦋n⦌), ∃ y, x + y = 0) :
    Function.Surjective (restrictFamilies Z (horn.{0} n k).ι) := by
  intro φ
  obtain ⟨y, hy⟩ := exists_agrees_gt (φ := φ) hZ (n - k.val) le_rfl
  refine ⟨simplexFamily y, Subtype.ext (funext fun m ↦ funext fun x ↦ ?_)⟩
  have hx := x.2
  rw [mem_horn_iff_notMem_range] at hx
  obtain ⟨j, hj, hj'⟩ := hx
  have hk := k.isLt
  have hjk : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
  refine (hy (stdSimplex.objEquiv x.1) ⟨j, hj, hj'⟩ j (show _ ∨ _ by omega) hj').trans ?_
  exact congrArg (φ.1 m) (Subtype.ext (Equiv.symm_apply_apply _ _))

end ComplementaryLemmas.SegalPrecategory

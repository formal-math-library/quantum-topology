import Canon.Bordism.Higher.StableFold
import Canon.Bordism.Higher.Stable.Sanity
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# Tests for the `n`-fold simplicial space `PBord_n`

The space `HigherBord.PBordFold n` is the colimit of the spaces of `n`-dimensional bordisms
embedded in `ℝ^r × ℝ^n`; its simplices are families of `n`-dimensional bordisms lying in some
`ℝ^r`.  The point is an object of `PBord_0`, at the origin of `ℝ^∞` and away from it, the
interval `(0, 1)` is an object of `PBord_1`, the cup is a `1`-morphism of `PBord_1`, and in
positive dimension a single point is never a bordism.
-/

namespace HigherBord

namespace PBordFoldSanity

open CategoryTheory Opposite Simplicial

variable {n : ℕ} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-! ### The space as a colimit -/

/-- `PBord_n` is the space of `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d` for `d = n`. -/
theorem pBordFold_eq (n : ℕ) : PBordFold n = PBord n n :=
  rfl

/-- `PBord_n` is a colimit of the sequence of the spaces `PBord_n^V`, `V = ℝ^r`, of
`n`-dimensional bordisms embedded in `ℝ^r × ℝ^n`, along the inclusions induced by
`ℝ^r ⊂ ℝ^(r+1)`. -/
theorem exists_isColimit (n : ℕ) :
    ∃ (s : ∀ r, PBordV r n n ⟶ PBordV (r + 1) n n) (c : Limits.Cocone (Functor.ofSequence s)),
      (∀ r K L (σ : ((PBordV r n n).obj K).obj L),
        (((s r).app K).app L σ).I = σ.I ∧
          (((s r).app K).app L σ).M =
            {x | (fun i => x.1 i.castSucc, x.2) ∈ σ.M ∧ x.1 (Fin.last r) = 0}) ∧
      c.pt = PBordFold n ∧ Nonempty (Limits.IsColimit c) :=
  PBordSanity.exists_isColimit n n

/-- Every simplex of `PBord_n` is a family of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^n`
for all sufficiently large `r`, and every such family is a simplex of `PBord_n`. -/
theorem exists_pBordSimplex (p : ((PBordFold n).obj K).obj L) :
    ∃ r₀, ∀ r ≥ r₀, ∃ σ : PBordSimplex r n n (fun i => (K.unop i).len) L.unop.len,
      σ.I = PBordFold.intervals p ∧ Total.toInf '' σ.M = PBordFold.total p :=
  PBordSanity.exists_pBordSimplex p

/-- A family of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^n` is a simplex of `PBord_n`. -/
theorem exists_of_pBordSimplex {r : ℕ}
    (σ : PBordSimplex r n n (fun i => (K.unop i).len) L.unop.len) :
    ∃ p : ((PBordFold n).obj K).obj L,
      PBordFold.intervals p = σ.I ∧ PBordFold.total p = Total.toInf '' σ.M :=
  PBordSanity.exists_of_pBordSimplex σ

/-- A simplex of `PBord_n` is determined by its intervals and its total space. -/
theorem eq_of_total_eq (p q : ((PBordFold n).obj K).obj L)
    (hI : PBordFold.intervals p = PBordFold.intervals q)
    (hM : PBordFold.total p = PBordFold.total q) : p = q :=
  PBord.ext hI hM

/-- The total space of a simplex lies in a finite-dimensional subspace `ℝ^r` of `ℝ^∞`. -/
theorem exists_forall_eq_zero (p : ((PBordFold n).obj K).obj L) :
    ∃ r, ∀ x ∈ PBordFold.total p, ∀ i ≥ r, x.1 i = 0 :=
  PBordSanity.exists_forall_eq_zero p

/-! ### Examples -/

/-- The point at the origin of `ℝ^∞` is an object of `PBord_0`. -/
theorem exists_point (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ∃ p : ((PBordFold 0).obj K).obj (op ⦋0⦌), PBordFold.total p = {x | x.1 = 0} :=
  (PBordSanity.exists_point_iff 0 K).2 rfl

/-- The boxes: for any intervals in `n` directions, the family of open boxes that they span,
placed at the origin of `ℝ^∞`, is a simplex of `PBord_n`. -/
theorem exists_box (I : ∀ i : Fin n, IntSimplex (K.unop i).len L.unop.len) :
    ∃ p : ((PBordFold n).obj K).obj L,
      PBordFold.intervals p = I ∧ PBordFold.total p = {x | x.1 = 0 ∧ x.2 ∈ boxFamily I} :=
  PBordSanity.exists_box I

/-- The boxes need not lie over the origin: for any intervals in `n` directions, the family of
open boxes that they span, placed at the point `(1, 0, 0, …)` of `ℝ^∞`, is a simplex of
`PBord_n`. -/
theorem exists_box_single (I : ∀ i : Fin n, IntSimplex (K.unop i).len L.unop.len) :
    ∃ p : ((PBordFold n).obj K).obj L,
      PBordFold.intervals p = I ∧
        PBordFold.total p = {x | x.1 = Pi.single 0 1 ∧ x.2 ∈ boxFamily I} := by
  refine ⟨⟨(I, Total.toInf '' ((PBordSimplex.box I).shift 1).M), 1, (PBordSimplex.box I).shift 1,
    rfl, rfl⟩, rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    refine ⟨funext fun i => ?_, hy⟩
    show (if h : i < 1 then y.1 ⟨i, h⟩ else 0) = (Pi.single 0 1 : ℕ → ℝ) i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [dif_pos Nat.one_pos, Pi.single_eq_same]
      exact hy0
    · rw [dif_neg (not_lt.2 hi), Pi.single_eq_of_ne hi.ne']
  · rintro ⟨h0, hx⟩
    refine ⟨(fun _ => 1, x.2), ⟨hx, rfl⟩, Prod.ext (funext fun i => ?_) rfl⟩
    show (if h : i < 1 then (1 : ℝ) else 0) = x.1 i
    rw [h0]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [dif_pos Nat.one_pos, Pi.single_eq_same]
    · rw [dif_neg (not_lt.2 hi), Pi.single_eq_of_ne hi.ne']

/-- The point `(1, 0, 0, …)` of `ℝ^∞` is an object of `PBord_0`: the bordisms have room around
them in `ℝ^∞`, however small their dimension. -/
theorem exists_point_single (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ∃ p : ((PBordFold 0).obj K).obj (op ⦋0⦌), PBordFold.total p = {x | x.1 = Pi.single 0 1} := by
  obtain ⟨p, -, hp⟩ := exists_box_single (K := K) (L := op ⦋0⦌) fun i => i.elim0
  refine ⟨p, hp.trans ?_⟩
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩

/-- The open interval `(0, 1)` at the origin of `ℝ^∞` is an object of `PBord_1`. -/
theorem exists_interval :
    ∃ p : ((PBordFold 1).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      PBordFold.total p = {x | x.1 = 0 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1} := by
  obtain ⟨p, -, hp⟩ := PBordSanity.exists_box (K := op fun _ : Fin 1 => ⦋0⦌) (L := op ⦋0⦌)
    fun _ => IntSimplex.const 0 0 0 1 one_pos
  refine ⟨p, hp.trans ?_⟩
  ext x
  constructor
  · rintro ⟨h0, hx⟩
    exact ⟨h0, hx 0⟩
  · rintro ⟨h0, hx⟩
    refine ⟨h0, fun i => ?_⟩
    rw [Fin.fin_one_eq_zero i]
    exact hx

/-- The cup, the arc `t = 1/2 + 2 v^2`, `t < 1` in the plane spanned by the first coordinate of
`ℝ^∞` and the box direction, with the intervals `[0, 1/4] ≤ [3/4, 1]`, is a `1`-morphism of
`PBord_1`; its source is empty and its target is the part of the cup above the level `3/4`. -/
theorem exists_cup :
    ∃ p : ((PBordFold 1).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      PBordFold.total p =
        {x | x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1 ∧ ∀ i ≥ 1, x.1 i = 0} ∧
      PBordFold.total (((PBordFold 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) p) = ∅ ∧
      PBordFold.total (((PBordFold 1).map (Quiver.Hom.op fun _ => SimplexCategory.δ 0 :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ => ⦋0⦌)).app (op ⦋0⦌) p) =
          {x | x ∈ PBordFold.total p ∧ 3 / 4 < x.2.1 0} :=
  PBordSanity.exists_cup

/-! ### Dimension -/

/-- A bordism of positive dimension is not a single point: if the total space of a simplex of
`PBord_n`, `n > 0`, has at most one point, it is empty. -/
theorem total_eq_empty_of_subsingleton (p : ((PBordFold n).obj K).obj L) (hn : 0 < n)
    (h : (PBordFold.total p).Subsingleton) : PBordFold.total p = ∅ :=
  PBordSanity.total_eq_empty_of_subsingleton p hn h

/-- The point at the origin of `ℝ^∞` over the point `1/2` of the box direction is not an
object of `PBord_1`. -/
theorem not_exists_point_one :
    ¬ ∃ p : ((PBordFold 1).obj (op fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      PBordFold.total p = {x | x.1 = 0 ∧ x.2.1 0 = 1 / 2} := by
  rintro ⟨p, hp⟩
  have hS : (PBordFold.total p).Subsingleton := by
    rw [hp]
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    refine Prod.ext (hx.trans hy.symm) (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
    rw [Fin.fin_one_eq_zero i]
    exact hx'.trans hy'.symm
  have hmem : ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : TotalInf 1 0) ∈ PBordFold.total p := by
    rw [hp]
    exact ⟨rfl, rfl⟩
  rw [total_eq_empty_of_subsingleton p one_pos hS] at hmem
  exact hmem

/-- A point of `ℝ^∞` all of whose coordinates are one is not an object of `PBord_0`: it lies in
no finite-dimensional subspace. -/
theorem not_exists_const_one (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ¬ ∃ p : ((PBordFold 0).obj K).obj (op ⦋0⦌), PBordFold.total p = {x | ∀ i, x.1 i = 1} :=
  PBordSanity.not_exists_const_one 0 K

end PBordFoldSanity

end HigherBord

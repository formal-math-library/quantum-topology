import Canon.Lemmas.Bordism.Torus.HandleSlab

/-!
# Thin slabs round the critical value

The slab of `σ · ringFun 1 0` between thin intervals on the two sides of its critical value `σ/16`
is joined to the slab between the levels near `0` and near `±1/4`, so it is invertible and both
its sides are.

## Main definitions

* `HigherBord.IntSimplex.twoIntervals`: two intervals given by their ends.
* `HigherBord.TorusHandle.handleCuts`: the cuts of a handle.
* `HigherBord.TorusHandle.windowCuts`: the thin cuts round the critical value.

## Main results

* `HigherBord.TorusHandle.invVert_cell_window`.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

noncomputable section

namespace HigherBord

/-- Two numbers in increasing order form a monotone family. -/
theorem monotone_pair_of_le {x y : ℝ} (h : x ≤ y) : Monotone ![x, y] :=
  Fin.monotone_iff_le_succ.2 fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact h

/-- Three numbers in increasing order form a monotone family. -/
theorem monotone_triple_of_le {x y z : ℝ} (h : x ≤ y) (h' : y ≤ z) : Monotone ![x, y, z] :=
  Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> assumption

/-- Two intervals given by their ends. -/
def IntSimplex.twoIntervals (a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) (ha : a₀ ≤ a₁)
    (hb : b₀ ≤ b₁) : IntSimplex 1 0 :=
  IntSimplex.ofEnds ![a₀, a₁] ![b₀, b₁] (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (monotone_pair_of_le ha)
    (monotone_pair_of_le hb)

namespace TorusHandle

/-- The strips `[-19/4, -17/4]` and `[-1/4, 1/4]` of the first line of a handle. -/
def handleStrips : IntSimplex 1 0 :=
  IntSimplex.twoIntervals (-(19 / 4)) (-(17 / 4)) (-(1 / 4)) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The cuts of a handle: the strips `[-19/4, -17/4]`, `[-1/4, 1/4]` and the intervals `[-1, -1/2]`,
`[1/2, 1]`. -/
def handleCuts : Cuts 1 1 :=
  Cuts.mk handleStrips
    (IntSimplex.twoIntervals (-1) (-(1 / 2)) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))

/-- The strips `[-19/4, -17/4]`, `[S, S + 1]` of the composite. -/
def outerStrips (S : ℝ) (hS : -4 < S) : IntSimplex 1 0 :=
  IntSimplex.twoIntervals (-(19 / 4)) (-(17 / 4)) S (S + 1) (by norm_num) (by linarith)
    (by linarith) (by linarith)

/-- The thin intervals `c + a² [-1, -1/2]`, `c + a² [1/2, 1]` round a critical value `c`. -/
def windowTimes (c a : ℝ) (ha : 0 < a) : IntSimplex 1 0 :=
  IntSimplex.twoIntervals (c - a ^ 2) (c - a ^ 2 / 2) (c + a ^ 2 / 2) (c + a ^ 2)
    (by linarith [pow_pos ha 2]) (by linarith [pow_pos ha 2]) (by linarith [pow_pos ha 2])
    (by linarith [pow_pos ha 2])

/-- The cuts of a thin slab round the critical value `σ/16`. -/
def windowCuts (σ a S : ℝ) (ha : 0 < a) (hS : -4 < S) : Cuts 1 1 :=
  Cuts.mk (outerStrips S hS) (windowTimes (σ / 16) a ha)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n j l : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}
  {N : StructuredSubset F E n (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))}

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The functions with the constant `0` fit the thin cuts. -/
theorem fits_window (hN : N.carrier = univ) {σ a S : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a)
    (ha' : a ^ 2 ≤ 1 / 16) (hS : 0 < S) :
    N.Fits (fun v => ![0, σ * ringFun 1 0 v]) (windowCuts σ a S ha (by linarith)) := by
  have hq : 0 < a ^ 2 := pow_pos ha 2
  refine fits_ringFun hN hσ ?_ ?_ ?_
  · refine Fin.forall_fin_two.2 ⟨fun h => absurd h.2 (by show ¬(0 : ℝ) ≤ -(17 / 4); norm_num),
      fun h => absurd h.1 (by show ¬S ≤ (0 : ℝ); linarith)⟩
  · refine Fin.forall_fin_two.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    all_goals
      obtain ⟨h₁, h₂⟩ := hv
      change _ ≤ σ * ringFun 1 0 v at h₁
      change σ * ringFun 1 0 v ≤ _ at h₂
    · change σ / 16 - a ^ 2 ≤ _ at h₁
      change _ ≤ σ / 16 - a ^ 2 / 2 at h₂
      rcases hσ with rfl | rfl <;>
        refine fderiv_ringFun_ne_zero_of_ne (by linarith) (by linarith) (fun h => by linarith)
    · change σ / 16 + a ^ 2 / 2 ≤ _ at h₁
      change _ ≤ σ / 16 + a ^ 2 at h₂
      rcases hσ with rfl | rfl <;>
        refine fderiv_ringFun_ne_zero_of_ne (by linarith) (by linarith) (fun h => by linarith)
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hx
    change σ / 16 - a ^ 2 ≤ x at h₁
    change x ≤ σ / 16 + a ^ 2 at h₂
    rcases hσ with rfl | rfl <;> linarith

variable (hC : IsSymmetricMonoidalComplete C) (hn : n = j + l + 1)
  (hP : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ), ∑ i, a i = j + l → Torus.ClosedInvertible Z a)

include hC hn hP

/-- **A thin slab round the critical value is invertible, and so are its two sides.** -/
theorem invVert_cell_window (hN : N.carrier = univ) {σ a S : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (ha' : a ^ 2 ≤ 1 / 16) (hS : 0 < S)
    (h : N.Fits (fun v => ![0, σ * ringFun 1 0 v]) (windowCuts σ a S ha (by linarith))) :
    InvVert C Z (N.cell _
        (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) _ h) ∧
      ∀ i, InvHor C Z ((N.cell _
        (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) _
          h).vertFace i) := by
  let hf := contDiff_pair
    (s := fun _ : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) => (0 : ℝ))
    contDiff_const ((contDiff_const (c := σ)).mul (contDiff_ringFun_apply 1 0))
  have hq : 0 < a ^ 2 := pow_pos ha 2
  obtain ⟨t, k, ht, hk⟩ : ∃ (t : IntSimplex 2 0) (k : Fin 3),
      (σ = 1 ∧ k = 2 ∧ t = IntSimplex.ofEnds ![-(1 / 16384), 3 / 16, 15 / 8]
          ![1 / 16384, 5 / 16, 2] (fun i => by fin_cases i <;> norm_num)
          (monotone_triple_of_le (by norm_num) (by norm_num))
          (monotone_triple_of_le (by norm_num) (by norm_num)) ∨
        σ = -1 ∧ k = 0 ∧ t = IntSimplex.ofEnds ![-2, -(5 / 16), -(1 / 16384)]
          ![-(15 / 8), -(3 / 16), 1 / 16384] (fun i => by fin_cases i <;> norm_num)
          (monotone_triple_of_le (by norm_num) (by norm_num))
          (monotone_triple_of_le (by norm_num) (by norm_num))) ∧ (k = 2 ∨ k = 0) := by
    rcases hσ with rfl | rfl
    · exact ⟨_, 2, Or.inl ⟨rfl, rfl, rfl⟩, Or.inl rfl⟩
    · exact ⟨_, 0, Or.inr ⟨rfl, rfl, rfl⟩, Or.inr rfl⟩
  set J : Cuts 1 2 := Cuts.mk (outerStrips S (by linarith)) t with hJdef
  have hc₀ : J.right 0 0 < 0 := show (-(17 / 4) : ℝ) < 0 by norm_num
  have hc₁ : 0 < J.left 0 1 := hS
  have hs : ∀ {b : ℕ} (g : (⦋b⦌ : SimplexCategory) ⟶ ⦋2⦌) (i : Fin 2),
      (0 : ℝ) ∉ Icc ((J.select (𝟙 _) g).left 0 i) ((J.select (𝟙 _) g).right 0 i) := by
    intro b g i (hi : (0 : ℝ) ∈ Icc (J.left 0 i) (J.right 0 i))
    fin_cases i
    · exact absurd hi.2 (not_le.2 hc₀)
    · exact absurd hi.1 (not_le.2 hc₁)
  have hmid : ∀ x ∈ Icc (J.left 1 1) (J.right 1 1), σ * x ∈ Icc (3 / 16) (5 / 16) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ : t.a 1 (ExtSimplex.vertex 0) ≤ x ∧ x ≤ t.b 1 (ExtSimplex.vertex 0) := hx
    rcases ht with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;>
      (simp [IntSimplex.ofEnds] at h₁ h₂; constructor <;> linarith)
  have hout : ∀ i : Fin 3, i ≠ 1 → ∀ x ∈ Icc (J.left 1 i) (J.right 1 i),
      |σ * x| ≤ 1 / 16384 ∨ 7 / 4 ≤ σ * x := by
    intro i hi x hx
    obtain ⟨h₁, h₂⟩ : t.a i (ExtSimplex.vertex 0) ≤ x ∧ x ≤ t.b i (ExtSimplex.vertex 0) := hx
    rcases ht with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> fin_cases i <;>
      simp [IntSimplex.ofEnds] at h₁ h₂ hi ⊢ <;>
      first
        | exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
        | exact Or.inr (by linarith)
  have hzero : ∃ i : Fin 3, i ≠ 1 ∧ ∀ x ∈ Icc (J.left 1 i) (J.right 1 i), |σ * x| ≤ 1 / 16384 := by
    rcases ht with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · refine ⟨(0 : Fin 3), by decide, fun x hx => ?_⟩
      obtain ⟨h₁, h₂⟩ : (-(1 / 16384) : ℝ) ≤ x ∧ x ≤ 1 / 16384 := hx
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine ⟨(2 : Fin 3), by decide, fun x hx => ?_⟩
      obtain ⟨h₁, h₂⟩ : (-(1 / 16384) : ℝ) ≤ x ∧ x ≤ 1 / 16384 := hx
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbox : ∀ x ∈ Icc (J.left 1 0) (J.right 1 2), -(1 / 8192) ≤ σ * x ∧ σ * x ≤ 3 := by
    intro x hx
    obtain ⟨h₁, h₂⟩ : t.a 0 (ExtSimplex.vertex 0) ≤ x ∧ x ≤ t.b 2 (ExtSimplex.vertex 0) := hx
    rcases ht with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;>
      (simp [IntSimplex.ofEnds] at h₁ h₂; constructor <;> linarith)
  have hJ : N.Fits (fun v => ![0, σ * ringFun 1 0 v]) J := by
    refine fits_ringFun hN hσ (hs (𝟙 _)) (fun i v hv => ?_) fun x hx => (hbox x hx).2
    have hσσ : σ * (σ * ringFun 1 0 v) = ringFun 1 0 v := by
      rcases hσ with rfl | rfl <;> ring
    rcases eq_or_ne (i : Fin 3) 1 with rfl | hi
    · obtain ⟨h₁, h₂⟩ := hσσ ▸ hmid _ hv
      exact fderiv_ringFun_ne_zero_of_ne (by linarith) (by linarith) (fun h => by linarith)
    · rcases hσσ ▸ hout i hi _ hv with h' | h'
      · obtain ⟨h₁, h₂⟩ := abs_le.1 h'
        exact fderiv_ringFun_ne_zero_of_ne (by linarith) (by linarith) (fun h => by linarith)
      · exact fderiv_ringFun_ne_zero_of_top ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
          (Or.inl rfl) h'
  -- the slab between the levels near `0` and near `±1/4`
  set I₀ : Cuts 1 1 := J.select (𝟙 _) (SimplexCategory.δ k) with hI₀
  have hI₀f : N.Fits (fun v => ![0, σ * ringFun 1 0 v]) I₀ := hJ.select _ _
  have hslab : InvVert C Z (N.cell _ hf I₀ hI₀f) := by
    have hJs := invVert_cell_ringSlab hC hn hP hN hσ hc₀ hc₁ hmid hout hzero hbox hJ
    rw [← N.reindex_cell hf hJ]
    rcases hk with rfl | rfl
    exacts [hJs.1, hJs.2]
  have hsides : ∀ i, InvHor C Z ((N.cell _ hf I₀ hI₀f).vertFace i) := by
    intro i
    rw [Cell.vertFace, N.reindex_cell hf hI₀f]
    set m : Fin 3 := k.succAbove (i.succAbove 0) with hm
    rcases eq_or_ne m 1 with h1 | h1
    · refine invHor_cell_quarterLevel hC hn hP hN hσ hc₀ hc₁ (fun x hx => ?_) _
      obtain ⟨h₁, h₂⟩ := hmid x (h1 ▸ (hx : x ∈ Icc (J.left 1 m) (J.right 1 m)))
      exact ⟨lt_of_lt_of_le (by norm_num) h₁, lt_of_le_of_lt h₂ (by norm_num)⟩
    · refine invHor_cell_zeroLevel hC hn hP hN hσ hc₀ hc₁ (fun x hx => ?_) _
      obtain ⟨h₁, h₂⟩ : t.a m (ExtSimplex.vertex 0) ≤ x ∧ x ≤ t.b m (ExtSimplex.vertex 0) := hx
      have : (k = 2 → m = 0) ∧ (k = 0 → m = 2) := by
        constructor <;> rintro rfl <;> fin_cases i <;> first | rfl | exact absurd rfl h1
      rcases ht with ⟨rfl, hk', rfl⟩ | ⟨rfl, hk', rfl⟩ <;>
        [rw [this.1 hk'] at h₁ h₂; rw [this.2 hk'] at h₁ h₂] <;>
        simp [IntSimplex.ofEnds] at h₁ h₂ <;> rw [abs_lt] <;> constructor <;> linarith
  -- the cuts move to the thin ones without meeting the critical value
  have hmove : SSet.π₀.mk (N.cell _ hf I₀ hI₀f) =
      SSet.π₀.mk (N.cell _ hf (windowCuts σ a S ha (by linarith)) h) := by
    refine N.piZero_mk_cell_eq_of_cuts hf hI₀f h (fun p y hy => ?_) fun p => ?_
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · obtain ⟨h₁, h₂⟩ := hy 0
        change (1 - p.1) * (-(19 / 4)) + p.1 * (-(19 / 4)) < y 0 at h₁
        change y 0 < (1 - p.1) * (S + 1) + p.1 * (S + 1) at h₂
        exact ⟨show (-(19 / 4) : ℝ) < y 0 by linarith, show y 0 < S + 1 by linarith⟩
      · obtain ⟨h₁, h₂⟩ := hy 1
        change (1 - p.1) * t.a (k.succAbove 0) (ExtSimplex.vertex 0) +
          p.1 * (σ / 16 - a ^ 2) < y 1 at h₁
        change y 1 < (1 - p.1) * t.b (k.succAbove 1) (ExtSimplex.vertex 0) +
          p.1 * (σ / 16 + a ^ 2) at h₂
        show t.a (k.succAbove 0) (ExtSimplex.vertex 0) < y 1 ∧
          y 1 < t.b (k.succAbove 1) (ExtSimplex.vertex 0)
        rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp [IntSimplex.ofEnds, Fin.succAbove] at h₁ h₂ ⊢;
           constructor <;> nlinarith [p.2.1, p.2.2])
    · refine transversal_ringFun N hN hσ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · intro hi
        obtain ⟨-, h₂⟩ := hi
        change (0 : ℝ) ≤ (1 - p.1) * (-(17 / 4)) + p.1 * (-(17 / 4)) at h₂
        linarith
      · intro hi
        obtain ⟨h₁, -⟩ := hi
        change (1 - p.1) * S + p.1 * S ≤ (0 : ℝ) at h₁
        linarith
      all_goals
        intro v hv
        obtain ⟨h₁, h₂⟩ := hv
      · change (1 - p.1) * t.a (k.succAbove 0) (ExtSimplex.vertex 0) +
          p.1 * (σ / 16 - a ^ 2) ≤ _ at h₁
        change _ ≤ (1 - p.1) * t.b (k.succAbove 0) (ExtSimplex.vertex 0) +
          p.1 * (σ / 16 - a ^ 2 / 2) at h₂
        rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [IntSimplex.ofEnds, Fin.succAbove] at h₁ h₂ <;>
          exact fderiv_ringFun_ne_zero_of_ne (by nlinarith [p.2.1, p.2.2])
            (by nlinarith [p.2.1, p.2.2]) (fun h => by nlinarith [p.2.1, p.2.2])
      · change (1 - p.1) * t.a (k.succAbove 1) (ExtSimplex.vertex 0) +
          p.1 * (σ / 16 + a ^ 2 / 2) ≤ _ at h₁
        change _ ≤ (1 - p.1) * t.b (k.succAbove 1) (ExtSimplex.vertex 0) +
          p.1 * (σ / 16 + a ^ 2) at h₂
        rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [IntSimplex.ofEnds, Fin.succAbove] at h₁ h₂ <;>
          exact fderiv_ringFun_ne_zero_of_ne (by nlinarith [p.2.1, p.2.2])
            (by nlinarith [p.2.1, p.2.2]) (fun h => by nlinarith [p.2.1, p.2.2])
  exact ⟨(invVert_congr hC hmove).1 hslab, fun i => (invHor_congr hC
    (Cell.cls_reindex (𝟙 _) (SimplexCategory.δ i) hmove)).1 (hsides i)⟩

end TorusHandle

end HigherBord

import Canon.Lemmas.BMW.MarkovModel.Graph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Walk graphs of Young diagrams

The vertices are some of the diagrams `f 0 ≥ f 1 ≥ ⋯` with at most `N` rows, the steps add or
remove one box, and the eigenvalue of a step is `q ^ (2 c)` or `r⁻² q ^ (-2 c)` for the content
`c = column - row` of the box.  With `q = exp (π i / l)` the axioms of `BMW.WalkGraph` on the
eigenvalues of two steps become statements on contents modulo `l`.

## Main definitions

* `BMW.addBox f i`, `BMW.size f`, `BMW.boxContent f g`: diagrams as functions on the rows.
* `BMW.DiagramRule N l`: which diagrams and steps occur, with the bounds on the contents.
* `BMW.DiagramRule.walkGraph`: the walk graph, given weights with their generating functions.

## Main results

* `BMW.DiagramRule.isPositive_walkGraph`: this walk graph is positive.
-/

open Finset Filter

namespace BMW

section Diagrams

variable {N : ℕ}

/-- One more box in the row `i`. -/
def addBox (f : Fin N → ℕ) (i : Fin N) : Fin N → ℕ :=
  Function.update f i (f i + 1)

/-- The number of boxes. -/
def size (f : Fin N → ℕ) : ℕ :=
  ∑ i, f i

/-- The content of the boxes in which two diagrams differ, column minus row. -/
def boxContent (f g : Fin N → ℕ) : ℤ :=
  ∑ i, if f i = g i then 0 else (min (f i) (g i) : ℕ) - ((i : ℕ) : ℤ)

/-- The content is symmetric in the two diagrams. -/
theorem boxContent_comm (f g : Fin N → ℕ) : boxContent f g = boxContent g f :=
  sum_congr rfl fun i _ => by rw [min_comm]; by_cases h : f i = g i <;> simp [h, Ne.symm]

/-- The row with a new box. -/
theorem addBox_same (f : Fin N → ℕ) (i : Fin N) : addBox f i i = f i + 1 :=
  Function.update_self ..

/-- The other rows are unchanged. -/
theorem addBox_of_ne (f : Fin N → ℕ) {i j : Fin N} (h : j ≠ i) : addBox f i j = f j :=
  Function.update_of_ne h ..

/-- A new box adds one to the size. -/
theorem size_addBox (f : Fin N → ℕ) (i : Fin N) : size (addBox f i) = size f + 1 := by
  rw [size, size, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ f (mem_univ i),
    addBox_same, sum_congr rfl fun j hj => addBox_of_ne f (ne_of_mem_erase hj)]
  ring

/-- The content of a new box in the row `i` is `f i - i`. -/
theorem boxContent_addBox (f : Fin N → ℕ) (i : Fin N) :
    boxContent f (addBox f i) = (f i : ℤ) - (i : ℕ) := by
  rw [boxContent, sum_eq_single i]
  · rw [addBox_same, if_neg (Nat.ne_of_lt (Nat.lt_succ_self _)), min_eq_left (Nat.le_succ _)]
  · intro j _ hj
    rw [addBox_of_ne f hj, if_pos rfl]
  · exact fun h => absurd (mem_univ i) h

/-- Adding boxes to two rows commutes. -/
theorem addBox_comm (f : Fin N → ℕ) {i j : Fin N} (h : i ≠ j) :
    addBox (addBox f i) j = addBox (addBox f j) i := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · rw [addBox_of_ne _ h, addBox_same, addBox_same, addBox_of_ne _ h]
  rcases eq_or_ne k j with rfl | hkj
  · rw [addBox_same, addBox_of_ne _ hki, addBox_of_ne _ hki, addBox_same]
  · rw [addBox_of_ne _ hkj, addBox_of_ne _ hki, addBox_of_ne _ hki, addBox_of_ne _ hkj]

/-- Adding boxes to different rows gives different diagrams. -/
theorem addBox_injective (f : Fin N → ℕ) : Function.Injective (addBox f) := fun i j h => by
  by_contra hne
  have := congrFun h i
  rw [addBox_same, addBox_of_ne f hne] at this
  omega

/-- In a row that can take a box, the content exceeds the contents of the lower such rows. -/
theorem content_lt_content {f : Fin N → ℕ} (hf : Antitone f) {i j : Fin N} (h : i < j) :
    (f j : ℤ) - (j : ℕ) < (f i : ℤ) - (i : ℕ) := by
  have := hf h.le
  have : (i : ℕ) < j := h
  omega

/-- Two boxes added in turn can be exchanged unless they lie in one row or one column. -/
theorem antitone_addBox_of_two {f : Fin N → ℕ} (hf : Antitone f) {i j : Fin N}
    (hb : Antitone (addBox f i)) (hc : Antitone (addBox (addBox f i) j)) (hij : i ≠ j)
    (hd : ((f j : ℤ) - (j : ℕ)) - ((f i : ℤ) - (i : ℕ)) ≠ -1) : Antitone (addBox f j) := by
  intro u v huv
  obtain rfl | hv' := eq_or_ne j v
  · rcases eq_or_ne u j with rfl | hu
    · exact le_rfl
    · rw [addBox_same, addBox_of_ne f hu]
      have h1 := hc huv
      rw [addBox_same, addBox_of_ne _ hu, addBox_of_ne f hij.symm] at h1
      rcases eq_or_ne u i with rfl | hui
      · rw [addBox_same] at h1
        by_contra hle
        have h2 : f j = f u := by have := hf huv; omega
        have hlt : (u : ℕ) < j := lt_of_le_of_ne huv (fun e => hu (Fin.ext e))
        rcases Nat.lt_or_ge ((u : ℕ) + 1) j with h3 | h3
        · have h4 := hb (show (⟨(u : ℕ) + 1, by omega⟩ : Fin N) ≤ j from h3.le)
          rw [addBox_of_ne f hij.symm, addBox_of_ne f (fun e => by simp [Fin.ext_iff] at e)] at h4
          have h5 := hc (show (⟨(u : ℕ) + 1, by omega⟩ : Fin N) ≤ j from h3.le)
          rw [addBox_same, addBox_of_ne f hij.symm,
            addBox_of_ne _ (fun e => by simp [Fin.ext_iff] at e; omega),
            addBox_of_ne f (fun e => by simp [Fin.ext_iff] at e)] at h5
          have h6 := hf (show u ≤ (⟨(u : ℕ) + 1, by omega⟩ : Fin N) from Nat.le_succ _)
          omega
        · omega
      · rw [addBox_of_ne f hui] at h1
        exact h1
  · have hv := hv'.symm
    rw [addBox_of_ne f hv]
    rcases eq_or_ne u j with rfl | hu
    · rw [addBox_same]
      exact (hf huv).trans (Nat.le_succ _)
    · rw [addBox_of_ne f hu]
      exact hf huv

end Diagrams

/-- Which diagrams with at most `N` rows and which steps between them occur in a walk graph at
`q = exp (π i / l)`, with the properties of the contents that the axioms of the graph ask for. -/
structure DiagramRule (N l : ℕ) where
  /-- The diagrams. -/
  P : (Fin N → ℕ) → Prop
  /-- The steps that add a box, among those between two diagrams. -/
  E : (Fin N → ℕ) → (Fin N → ℕ) → Prop
  /-- The rows decrease. -/
  antitone : ∀ {f}, P f → Antitone f
  /-- The empty diagram occurs. -/
  P_zero : P 0
  /-- A diagram other than the empty one has a step from below. -/
  exists_lower : ∀ {g}, P g → g ≠ 0 → ∃ f i, P f ∧ g = addBox f i ∧ E f g
  /-- Two rows that can take a box have contents at distance less than `l`. -/
  inj_bound : ∀ {f i j}, P f → P (addBox f i) → E f (addBox f i) → P (addBox f j) →
    E f (addBox f j) → i ≠ j → |((f i : ℤ) - (i : ℕ)) - ((f j : ℤ) - (j : ℕ))| < l
  /-- Two successive boxes have contents at distance less than `l`. -/
  step_bound : ∀ {f i j}, P f → P (addBox f i) → E f (addBox f i) →
    P (addBox (addBox f i) j) → E (addBox f i) (addBox (addBox f i) j) →
    |((addBox f i j : ℤ) - (j : ℕ)) - ((f i : ℤ) - (i : ℕ))| < l
  /-- Two boxes that form a diagram in the other order, with contents at distance between `2`
  and `l - 2`, occur in the other order. -/
  swap : ∀ {f i j}, P f → P (addBox f i) → E f (addBox f i) → P (addBox (addBox f i) j) →
    E (addBox f i) (addBox (addBox f i) j) → i ≠ j → Antitone (addBox f j) →
    |((f j : ℤ) - (j : ℕ)) - ((f i : ℤ) - (i : ℕ))| + 2 ≤ l →
    P (addBox f j) ∧ E f (addBox f j) ∧ E (addBox f j) (addBox (addBox f i) j)
  /-- Two steps into one diagram come from a common diagram, with contents at distance at most
  `l - 2`. -/
  diamond : ∀ {f i j}, Antitone f → P (addBox f i) → P (addBox f j) →
    P (addBox (addBox f i) j) → E (addBox f i) (addBox (addBox f i) j) →
    E (addBox f j) (addBox (addBox f i) j) → i < j →
    P f ∧ E f (addBox f i) ∧ E f (addBox f j) ∧
      ((f i : ℤ) - (i : ℕ)) - ((f j : ℤ) - (j : ℕ)) + 2 ≤ l

namespace DiagramRule

variable {N l : ℕ} (R : DiagramRule N l)

/-- The vertices. -/
abbrev Vertex : Type :=
  {f : Fin N → ℕ // R.P f}

/-- A step that adds a box. -/
def Up (a b : R.Vertex) : Prop :=
  ∃ i, b.1 = addBox a.1 i ∧ R.E a.1 b.1

open scoped Classical in
/-- The neighbours of a diagram. -/
noncomputable def nbr (a : R.Vertex) : Finset R.Vertex :=
  ((univ.image fun i => addBox a.1 i) ∪
      (univ.image fun i => Function.update a.1 i (a.1 i - 1))).subtype R.P |>.filter
    fun b => R.Up a b ∨ R.Up b a

/-- The neighbours are the diagrams one step away. -/
theorem mem_nbr {a b : R.Vertex} : b ∈ R.nbr a ↔ R.Up a b ∨ R.Up b a := by
  classical
  simp only [nbr, mem_filter, mem_subtype, mem_union, mem_image, mem_univ, true_and,
    and_iff_right_iff_imp]
  rintro (⟨i, h, -⟩ | ⟨i, h, -⟩)
  · exact Or.inl ⟨i, h.symm⟩
  · refine Or.inr ⟨i, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, h, addBox_same, Nat.add_sub_cancel]
    · rw [Function.update_of_ne hj, h, addBox_of_ne _ hj]

/-- A step up adds one to the size. -/
theorem size_of_up {a b : R.Vertex} (h : R.Up a b) : size b.1 = size a.1 + 1 := by
  obtain ⟨i, h, -⟩ := h
  rw [h, size_addBox]

/-- A neighbour of larger size is a step up. -/
theorem up_of_mem_nbr {a b : R.Vertex} (h : b ∈ R.nbr a) (hs : size b.1 = size a.1 + 1) :
    R.Up a b :=
  (R.mem_nbr.1 h).resolve_right fun h' => by have := R.size_of_up h'; omega

/-- The eigenvalue of the Jucys–Murphy element at a step. -/
noncomputable def val (r q : ℂˣ) (a b : R.Vertex) : ℂ :=
  if size a.1 < size b.1 then (q : ℂ) ^ (2 * boxContent a.1 b.1)
  else ((r : ℂ) ^ 2)⁻¹ * (q : ℂ) ^ (-(2 * boxContent a.1 b.1))

/-- The eigenvalue at a step up. -/
theorem val_of_up (r q : ℂˣ) {a b : R.Vertex} {i : Fin N} (hb : b.1 = addBox a.1 i) :
    R.val r q a b = (q : ℂ) ^ (2 * ((a.1 i : ℤ) - (i : ℕ))) := by
  rw [val, hb, if_pos (by rw [size_addBox]; exact Nat.lt_succ_self _), boxContent_addBox]

/-- The eigenvalue at a step down. -/
theorem val_of_down (r q : ℂˣ) {a b : R.Vertex} {i : Fin N} (ha : a.1 = addBox b.1 i) :
    R.val r q a b = ((r : ℂ) ^ 2)⁻¹ * (q : ℂ) ^ (-(2 * ((b.1 i : ℤ) - (i : ℕ)))) := by
  rw [val, ha, if_neg (by rw [size_addBox]; omega), boxContent_comm, boxContent_addBox]

/-- The diagram with one box less in the row `i`. -/
def removeBox (f : Fin N → ℕ) (i : Fin N) : Fin N → ℕ :=
  Function.update f i (f i - 1)

/-- Adding back a removed box. -/
theorem addBox_removeBox {f : Fin N → ℕ} {i : Fin N} (h : 0 < f i) :
    addBox (removeBox f i) i = f := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [addBox_same, removeBox, Function.update_self]; omega
  · rw [addBox_of_ne _ hj, removeBox, Function.update_of_ne hj]

/-- Removing an added box. -/
theorem removeBox_addBox (f : Fin N → ℕ) (i : Fin N) : removeBox (addBox f i) i = f := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [removeBox, Function.update_self, addBox_same, Nat.add_sub_cancel]
  · rw [removeBox, Function.update_of_ne hj, addBox_of_ne _ hj]

open scoped Classical in
/-- A sum over the neighbours is a sum over the rows in which a box can be added or removed. -/
theorem sum_nbr {M : Type*} [AddCommMonoid M] (a : R.Vertex) (φ : (Fin N → ℕ) → M) :
    ∑ b ∈ R.nbr a, φ b.1 =
      (∑ i, if R.P (addBox a.1 i) ∧ R.E a.1 (addBox a.1 i) then φ (addBox a.1 i) else 0) +
      ∑ i, if 0 < a.1 i ∧ R.P (removeBox a.1 i) ∧ R.E (removeBox a.1 i) a.1 then
        φ (removeBox a.1 i) else 0 := by
  set A := univ.filter fun i => R.P (addBox a.1 i) ∧ R.E a.1 (addBox a.1 i) with hA
  set B := univ.filter fun i => 0 < a.1 i ∧ R.P (removeBox a.1 i) ∧ R.E (removeBox a.1 i) a.1
    with hB
  have himg : (R.nbr a).map (Function.Embedding.subtype _) =
      A.image (addBox a.1) ∪ B.image (removeBox a.1) := by
    ext g
    simp only [Finset.mem_map, mem_union, mem_image, hA, hB, mem_filter, mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases R.mem_nbr.1 hb with ⟨i, hi, hE⟩ | ⟨i, hi, hE⟩
      · exact Or.inl ⟨i, ⟨hi ▸ b.2, hi ▸ hE⟩, hi.symm⟩
      · have h0 : removeBox a.1 i = b.1 := by rw [hi, removeBox_addBox]
        exact Or.inr ⟨i, ⟨by rw [hi, addBox_same]; omega, by rw [h0]; exact b.2,
          by rw [h0]; exact hE⟩, h0⟩
    · rintro (⟨i, ⟨hP, hE⟩, rfl⟩ | ⟨i, ⟨hpos, hP, hE⟩, rfl⟩)
      · exact ⟨⟨_, hP⟩, R.mem_nbr.2 (Or.inl ⟨i, rfl, hE⟩), rfl⟩
      · exact ⟨⟨_, hP⟩, R.mem_nbr.2 (Or.inr ⟨i, (addBox_removeBox hpos).symm, hE⟩), rfl⟩
  have hdisj : Disjoint (A.image (addBox a.1)) (B.image (removeBox a.1)) := by
    rw [disjoint_left]
    rintro g hg hg'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hg
    obtain ⟨j, hj, hj'⟩ := mem_image.1 hg'
    have h1 : size (addBox (removeBox a.1 j) j) = size (addBox (addBox a.1 i) j) := by rw [hj']
    rw [addBox_removeBox (mem_filter.1 hj).2.1, size_addBox, size_addBox] at h1
    omega
  have hB' : Set.InjOn (removeBox a.1) B := fun i hi j hj e => by
    by_contra hne
    have := congrFun e i
    rw [removeBox, removeBox, Function.update_self, Function.update_of_ne hne] at this
    have := (mem_filter.1 hi).2.1
    omega
  calc ∑ b ∈ R.nbr a, φ b.1
      = ∑ g ∈ (R.nbr a).map (Function.Embedding.subtype _), φ g :=
        (Finset.sum_map (R.nbr a) (Function.Embedding.subtype _) φ).symm
    _ = _ := by
      rw [himg, sum_union hdisj, sum_image fun i _ j _ e => addBox_injective a.1 e,
        sum_image hB', hA, hB, sum_filter, sum_filter]

end DiagramRule

section RootOfUnity

variable {l : ℕ} {q : ℂˣ} (hl : 2 ≤ l) (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))

include hq in
/-- The powers of `q = exp (π i / l)` as exponentials. -/
theorem zpow_eq_exp (c : ℤ) :
    (q : ℂ) ^ c = Complex.exp ((Real.pi / l * c : ℝ) * Complex.I) := by
  rw [hq, ← Complex.exp_int_mul]
  push_cast
  ring_nf

include hq in
/-- `q` has modulus one, and so has each of its powers. -/
theorem norm_zpow (c : ℤ) : ‖(q : ℂ) ^ c‖ = 1 := by
  rw [zpow_eq_exp hq, Complex.norm_exp_ofReal_mul_I]

include hq in
/-- The distance from `q ^ (2 c)` to `q ^ (2 d)` is twice the sine of the difference. -/
theorem norm_zpow_sub_zpow (c d : ℤ) :
    ‖(q : ℂ) ^ (2 * c) - (q : ℂ) ^ (2 * d)‖ = 2 * |Real.sin (Real.pi / l * (c - d : ℤ))| := by
  have h : (q : ℂ) ^ (2 * c) - (q : ℂ) ^ (2 * d) =
      (q : ℂ) ^ (c + d) * (2 * Complex.I * (Real.sin (Real.pi / l * (c - d : ℤ)) : ℂ)) := by
    rw [zpow_eq_exp hq, zpow_eq_exp hq, zpow_eq_exp hq, Complex.ofReal_sin, Complex.sin]
    push_cast
    field_simp
    rw [Complex.I_sq, ← sub_eq_zero]
    ring_nf
    simp only [← Complex.exp_add]
    ring_nf
  rw [h, norm_mul, zpow_eq_exp hq, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, mul_one, Real.norm_eq_abs]

include hl in
/-- The sine of `π d / l` is at least that of `π / l` when `l` does not divide `d`, and larger
unless `d` is `± 1` modulo `l`. -/
theorem abs_sin_le_abs_sin {d : ℤ} (hd : d ≠ 0) (hdl : |d| < l) :
    |Real.sin (Real.pi / l)| ≤ |Real.sin (Real.pi / l * d)| ∧
      (|Real.sin (Real.pi / l)| < |Real.sin (Real.pi / l * d)| ↔ 2 ≤ |d| ∧ |d| + 2 ≤ l) := by
  set θ := Real.pi / l with hθ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hθl : θ * l = Real.pi := by rw [hθ, div_mul_cancel₀ _ hl0.ne']
  have hθ0 : 0 < θ := div_pos Real.pi_pos hl0
  have h2l : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have habs : |Real.sin (θ * d)| = Real.sin (θ * |d|) := by
    rcases abs_cases d with ⟨e, he⟩ | ⟨e, he⟩
    · rw [e, abs_of_nonneg]
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [← hθl]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (e ▸ hdl.le)) hθ0.le
    · rw [e, Int.cast_neg, mul_neg, Real.sin_neg, abs_of_nonpos]
      rw [← neg_nonneg, ← Real.sin_neg, ← mul_neg]
      have hd0 : (0 : ℝ) ≤ -(d : ℝ) := by exact_mod_cast (neg_nonneg.2 he.le)
      refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hθ0.le hd0) ?_
      rw [← hθl]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (e ▸ hdl.le)) hθ0.le
  have h1 : |Real.sin θ| = Real.sin θ :=
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by nlinarith))
  rw [habs, h1]
  obtain ⟨e, he⟩ : ∃ e : ℕ, |d| = e := ⟨d.natAbs, (Int.natCast_natAbs d).symm⟩
  rw [he] at hdl ⊢
  have he1 : 1 ≤ e := by have := abs_pos.2 hd; omega
  have hel : e < l := by omega
  have hrefl : ∀ x : ℕ, x ≤ l → Real.sin (θ * (l - x : ℕ)) = Real.sin (θ * x) := fun x hx => by
    rw [Nat.cast_sub hx, mul_sub, hθl, Real.sin_pi_sub]
  have hmono : ∀ x : ℕ, 2 ≤ x → 2 * x ≤ l → Real.sin θ < Real.sin (θ * x) := fun x hx hxl => by
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have hxl' : 2 * (x : ℝ) ≤ l := by exact_mod_cast hxl
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by nlinarith)
      (by nlinarith)
  have hstrict : 2 ≤ e → e + 2 ≤ l → Real.sin θ < Real.sin (θ * e) := fun h2 h3 => by
    rcases Nat.le_total (2 * e) l with h | h
    · exact hmono e h2 h
    · rw [← hrefl e hel.le]
      exact hmono _ (by omega) (by omega)
  have hone : e = 1 ∨ e + 1 = l → Real.sin θ = Real.sin (θ * e) := by
    rintro (rfl | h)
    · rw [Nat.cast_one, mul_one]
    · rw [← hrefl e hel.le, show l - e = 1 by omega, Nat.cast_one, mul_one]
  push_cast
  refine ⟨?_, ⟨fun h => ?_, fun h => hstrict (by omega) (by omega)⟩⟩
  · by_cases h : 2 ≤ e ∧ e + 2 ≤ l
    · exact (hstrict h.1 h.2).le
    · exact (hone (by omega)).le
  · by_contra h'
    exact h.ne (hone (by omega))

include hq hl in
/-- Two eigenvalues `q ^ (2 c)` with contents at distance less than `l` are equal only if the
contents are. -/
theorem eq_of_zpow_two_mul_eq {c d : ℤ} (hcd : |c - d| < l)
    (h : (q : ℂ) ^ (2 * c) = (q : ℂ) ^ (2 * d)) : c = d := by
  by_contra hne
  have h1 := norm_zpow_sub_zpow hq c d
  rw [h, sub_self, norm_zero] at h1
  have h2 := (abs_sin_le_abs_sin hl (sub_ne_zero.2 hne) hcd).1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h2l : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h3 : 0 < Real.sin (Real.pi / l) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos hl0) (by rw [div_lt_iff₀ hl0]; nlinarith [Real.pi_pos])
  rw [abs_of_pos h3] at h2
  linarith

include hq in
/-- The entries of the crossing compare as the sines of `π / l` and of the distance of the
contents. -/
theorem norm_entry (c d : ℤ) :
    ‖((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ (2 * d)‖ = 2 * |Real.sin (Real.pi / l)| ∧
      ‖(q : ℂ) ^ (2 * d) - (q : ℂ) ^ (2 * c)‖ = 2 * |Real.sin (Real.pi / l * (d - c : ℤ))| := by
  refine ⟨?_, norm_zpow_sub_zpow hq d c⟩
  have h : ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ (2 * d) =
      (q : ℂ) ^ (2 * d - 1) * ((q : ℂ) ^ (2 * (1 : ℤ)) - (q : ℂ) ^ (2 * (0 : ℤ))) := by
    rw [sub_mul, mul_sub, ← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero, ← zpow_neg_one,
      ← zpow_add₀ q.ne_zero]
    nth_rewrite 1 [← zpow_one (q : ℂ)]
    rw [← zpow_add₀ q.ne_zero]
    ring_nf
  rw [h, norm_mul, norm_zpow_sub_zpow hq, zpow_eq_exp hq, Complex.norm_exp_ofReal_mul_I]
  norm_num

end RootOfUnity

/-- On the unit circle the weight of two steps is `1` minus the square of the modulus of the
diagonal entry of the crossing. -/
theorem crossWeight_eq_one_sub {q : ℂˣ} {v w : ℂ} (hq : ‖(q : ℂ)‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hvw : v ≠ w) :
    crossWeight q v w =
      ((1 - (‖((q : ℂ) - (q : ℂ)⁻¹) * w‖ / ‖w - v‖) ^ 2 : ℝ) : ℂ) := by
  have hne : w - v ≠ 0 := sub_ne_zero.2 hvw.symm
  have hne' : v - w ≠ 0 := sub_ne_zero.2 hvw
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; exact zero_ne_one hw
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
  rw [← norm_div]
  push_cast [Complex.ofReal_pow]
  rw [← Complex.mul_conj', map_div₀, map_mul, map_sub, map_sub, map_inv₀,
    ← Complex.inv_eq_conj hq, ← Complex.inv_eq_conj hv, ← Complex.inv_eq_conj hw, inv_inv,
    crossWeight]
  field_simp
  ring

/-- The sign of the loop value. -/
noncomputable def loopSign (r q : ℂˣ) : ℂ :=
  BWMAlgebra.loopValue (r : ℂ) q / ‖BWMAlgebra.loopValue (r : ℂ) q‖

/-- For parameters on the unit circle the sign of the loop value is `±1`. -/
theorem loopSign_mul_self {r q : ℂˣ} (hr : ‖(r : ℂ)‖ = 1) (hq : ‖(q : ℂ)‖ = 1)
    (hx : BWMAlgebra.loopValue (r : ℂ) q ≠ 0) : loopSign r q * loopSign r q = 1 := by
  have hs := star_loop (r := r) (q := q) (Complex.inv_eq_conj hr).symm
    (Complex.inv_eq_conj hq).symm
  have hn : (‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) ≠ 0 := by simpa using hx
  have hsq : BWMAlgebra.loopValue (r : ℂ) q * BWMAlgebra.loopValue (r : ℂ) q =
      (‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) ^ 2 := by
    rw [← Complex.mul_conj']
    congr 1
    exact hs.symm
  rw [loopSign, div_mul_div_comm, hsq, ← pow_two, div_self (pow_ne_zero 2 hn)]

namespace DiagramRule

variable {N l : ℕ} (R : DiagramRule N l) {r q : ℂˣ}

/-- Two successive ascending steps have different eigenvalues, and the diagonal entry of the
crossing between them has modulus at most one. -/
theorem val_ne_and_norm_le (hl : 2 ≤ l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) {a b c : R.Vertex}
    (hb : b ∈ R.nbr a) (hc : c ∈ R.nbr b) (db : size b.1 = size a.1 + 1)
    (dc : size c.1 = size b.1 + 1) :
    R.val r q a b ≠ R.val r q b c ∧
      ‖((q : ℂ) - (q : ℂ)⁻¹) * R.val r q b c‖ ≤ ‖R.val r q b c - R.val r q a b‖ := by
  obtain ⟨i, hi, hiE⟩ := R.up_of_mem_nbr hb db
  obtain ⟨j, hj, hjE⟩ := R.up_of_mem_nbr hc dc
  rw [R.val_of_up r q hi, R.val_of_up r q hj]
  rw [hi] at hj hiE hjE ⊢
  rw [hj] at hjE
  have hbd := R.step_bound a.2 (hi ▸ b.2) hiE (hj ▸ c.2) hjE
  have hne : ((addBox a.1 i j : ℤ) - (j : ℕ)) - ((a.1 i : ℤ) - (i : ℕ)) ≠ 0 := by
    rcases eq_or_ne j i with rfl | hji
    · rw [addBox_same]; push_cast; omega
    · rw [addBox_of_ne _ hji]
      rcases lt_or_gt_of_ne hji with hlt | hlt <;>
        · have := content_lt_content (R.antitone a.2) hlt
          omega
  refine ⟨fun h => hne (sub_eq_zero.2 (eq_of_zpow_two_mul_eq hl hq
    (by rw [abs_sub_comm]; exact hbd) h).symm), ?_⟩
  obtain ⟨h1, h2⟩ := norm_entry hq ((a.1 i : ℤ) - (i : ℕ)) ((addBox a.1 i j : ℤ) - (j : ℕ))
  rw [h1, h2]
  linarith [(abs_sin_le_abs_sin hl hne hbd).1]

/-- The eigenvalues of a rule are of modulus one. -/
theorem norm_val_eq_one (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : ‖(r : ℂ)‖ = 1) {a b : R.Vertex} (h : b ∈ R.nbr a) : ‖R.val r q a b‖ = 1 := by
  rcases R.mem_nbr.1 h with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
  · rw [R.val_of_up r q hi, norm_zpow hq]
  · rw [R.val_of_down r q hi, norm_mul, norm_inv, norm_pow, hr, one_pow, inv_one, one_mul,
      norm_zpow hq]

/-- The parameter `exp (π i / l)` has modulus one. -/
theorem norm_q (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) : ‖(q : ℂ)‖ = 1 := by
  rw [hq, Complex.norm_exp_ofReal_mul_I]

/-- The signs of the weights of two neighbours differ by that of the loop value. -/
theorem loopSign_pow_size (hs : loopSign r q * loopSign r q = 1) {a b : R.Vertex}
    (h : b ∈ R.nbr a) : loopSign r q ^ size b.1 = loopSign r q ^ size a.1 * loopSign r q := by
  rcases (R.mem_nbr.1 h).imp (fun h => R.size_of_up h) (fun h => R.size_of_up h) with h' | h'
  · rw [h', pow_succ]
  · rw [h', pow_succ, mul_assoc, hs, mul_one]

/-- The walk graph of a rule, for weights `D` that are positive, form an eigenvector for the
modulus of the loop value and satisfy the recursion of the generating functions: its weights are
these with the signs of the powers of the loop value. -/
noncomputable def walkGraph (hl : 2 ≤ l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) (hr : ‖(r : ℂ)‖ = 1)
    (hx : BWMAlgebra.loopValue (r : ℂ) q ≠ 0)
    (D : R.Vertex → ℝ) (hD : ∀ a, 0 < D a) (hD0 : D ⟨0, R.P_zero⟩ = 1)
    (hsum : ∀ a, ∑ b ∈ R.nbr a, D b = ‖BWMAlgebra.loopValue (r : ℂ) q‖ * D a)
    (hrec : ∀ {a b}, b ∈ R.nbr a → ∀ᶠ u : ℂ in cofinite,
      BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D b) *
          (∑ c ∈ R.nbr b, (D c : ℂ) / (u - R.val r q b c)) + murphyShift r q u =
        (BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D a) *
            (∑ c ∈ R.nbr a, (D c : ℂ) / (u - R.val r q a c)) + murphyShift r q u) *
          murphyFactor r q (R.val r q a b) u) :
    WalkGraph r q where
  V := R.Vertex
  nbr := R.nbr
  root := ⟨0, R.P_zero⟩
  deg a := size a.1
  D a := loopSign r q ^ size a.1 * (D a : ℂ)
  val := R.val r q
  mem_nbr_symm h := R.mem_nbr.2 (R.mem_nbr.1 h).symm
  deg_nbr h := (R.mem_nbr.1 h).imp (fun h => R.size_of_up h) (fun h => R.size_of_up h)
  deg_root := by simp [size]
  eq_root_of_deg h := Subtype.ext (funext fun i => (sum_eq_zero_iff.1 h) i (mem_univ i))
  exists_lower {a} ha := by
    obtain ⟨f, i, hf, hg, hE⟩ := R.exists_lower a.2 fun h => ha (Subtype.ext h)
    exact ⟨⟨f, hf⟩, R.mem_nbr.2 (Or.inr ⟨i, hg, hE⟩), by rw [hg, size_addBox]⟩
  D_ne_zero a := by
    have hs := loopSign_mul_self hr (norm_q hq) hx
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul_eq_one hs))
      (Complex.ofReal_ne_zero.2 (hD a).ne')
  D_root := by simp [size, hD0]
  sum_D a := by
    have hs := loopSign_mul_self hr (norm_q hq) hx
    rw [Finset.sum_congr rfl fun b hb => by rw [R.loopSign_pow_size hs hb], ← Finset.mul_sum,
      ← Complex.ofReal_sum, hsum, Complex.ofReal_mul]
    have hn : (‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) ≠ 0 := by simpa using hx
    simp only [loopSign]
    field_simp
  val_root {a} h := by
    rcases R.mem_nbr.1 h with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
    · rw [R.val_of_up r q hi]
      have hz : (i : ℕ) = 0 := by
        by_contra hne
        have := R.antitone (f := a.1) a.2
          (show (⟨0, by have := i.2; omega⟩ : Fin N) ≤ i from Nat.zero_le _)
        rw [hi, addBox_same, addBox_of_ne _ fun e => hne (by simp [Fin.ext_iff] at e; omega)] at this
        simp at this
      simp [hz]
    · exact absurd (congrFun hi i) (by simp [addBox_same])
  val_mul_val {a b} h := by
    rcases R.mem_nbr.1 h with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
    · rw [R.val_of_up r q hi, R.val_of_down r q hi, mul_left_comm, ← zpow_add₀ q.ne_zero,
        add_neg_cancel, zpow_zero, mul_one]
    · rw [R.val_of_down r q hi, R.val_of_up r q hi, mul_assoc, ← zpow_add₀ q.ne_zero,
        neg_add_cancel, zpow_zero, mul_one]
  val_injOn {a b c} hb hc db dc h := by
    obtain ⟨i, hi, hiE⟩ := R.up_of_mem_nbr hb db
    obtain ⟨j, hj, hjE⟩ := R.up_of_mem_nbr hc dc
    refine Subtype.ext (hi.trans (Eq.trans ?_ hj.symm))
    by_contra hne
    have hij : i ≠ j := fun e => hne (by rw [e])
    rw [R.val_of_up r q hi, R.val_of_up r q hj] at h
    have he := eq_of_zpow_two_mul_eq hl hq
      (R.inj_bound a.2 (hi ▸ b.2) (hi ▸ hiE) (hj ▸ c.2) (hj ▸ hjE) hij) h
    rcases lt_or_gt_of_ne hij with hlt | hlt <;>
      · have := content_lt_content (R.antitone a.2) hlt
        omega
  recursion {a b} h := by
    have hs := loopSign_mul_self hr (norm_q hq) hx
    have hgen : ∀ (a : R.Vertex) (u : ℂ),
        (loopSign r q ^ size a.1 * (D a : ℂ))⁻¹ *
            ∑ c ∈ R.nbr a, loopSign r q ^ size c.1 * (D c : ℂ) / (u - R.val r q a c) =
          BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D a) *
            ∑ c ∈ R.nbr a, (D c : ℂ) / (u - R.val r q a c) := fun a u => by
      rw [Finset.sum_congr rfl fun c hc => by rw [R.loopSign_pow_size hs hc, mul_div_assoc],
        ← Finset.mul_sum, ← mul_assoc]
      congr 1
      have := left_ne_zero_of_mul_eq_one hs
      rw [← div_div, ← loopSign]
      field_simp
    simp only [hgen]
    exact hrec h
  step {a b c} hb hc db dc := (R.val_ne_and_norm_le hl hq hb hc db dc).1
  swap {a b c} hb hc db dc hw := by
    obtain ⟨hvne, hle⟩ := R.val_ne_and_norm_le (r := r) hl hq hb hc db dc
    have h : ‖((q : ℂ) - (q : ℂ)⁻¹) * R.val r q b c‖ < ‖R.val r q b c - R.val r q a b‖ :=
      hle.lt_of_ne fun e => hw (by
        rw [crossWeight_eq_one_sub (norm_q hq) (R.norm_val_eq_one hq hr hb)
          (R.norm_val_eq_one hq hr hc) hvne, e,
          div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hvne.symm))]
        norm_num)
    obtain ⟨i, hi, hiE⟩ := R.up_of_mem_nbr hb db
    obtain ⟨j, hj, hjE⟩ := R.up_of_mem_nbr hc dc
    rw [R.val_of_up r q hi, R.val_of_up r q hj] at h
    rw [hi] at hj hiE hjE h
    rw [hj] at hjE
    have hbd := R.step_bound a.2 (hi ▸ b.2) hiE (hj ▸ c.2) hjE
    obtain ⟨h1, h2⟩ := norm_entry hq ((a.1 i : ℤ) - (i : ℕ)) ((addBox a.1 i j : ℤ) - (j : ℕ))
    rw [h1, h2] at h
    have hne : ((addBox a.1 i j : ℤ) - (j : ℕ)) - ((a.1 i : ℤ) - (i : ℕ)) ≠ 0 := fun e => by
      rw [e, Int.cast_zero, mul_zero, Real.sin_zero, abs_zero, mul_zero] at h
      linarith [abs_nonneg (Real.sin (Real.pi / l))]
    have hd := (abs_sin_le_abs_sin hl hne hbd).2.1 (by linarith)
    have hij : i ≠ j := by
      rintro rfl
      rw [addBox_same] at hd
      push_cast at hd
      ring_nf at hd
      simp at hd
    rw [addBox_of_ne _ hij.symm] at hd
    have hanti := antitone_addBox_of_two (R.antitone a.2) (hi ▸ R.antitone b.2)
      (hj ▸ R.antitone c.2) hij fun e => by rw [e] at hd; norm_num at hd
    obtain ⟨hP, hE1, hE2⟩ := R.swap a.2 (hi ▸ b.2) hiE (hj ▸ c.2) hjE hij hanti hd.2
    have hc' : c.1 = addBox (addBox a.1 j) i := hj.trans (addBox_comm a.1 hij)
    let b' : R.Vertex := ⟨addBox a.1 j, hP⟩
    refine ⟨b', R.mem_nbr.2 (Or.inl ⟨j, rfl, hE1⟩), R.mem_nbr.2 (Or.inl ⟨i, hc', by rw [hj]; exact hE2⟩),
      size_addBox _ _, ?_, ?_⟩
    · rw [R.val_of_up r q (b := b') rfl, R.val_of_up r q (a := b) (hi ▸ hj), hi,
        addBox_of_ne _ hij.symm]
    · rw [R.val_of_up r q (a := b') hc', R.val_of_up r q hi]
      show (q : ℂ) ^ (2 * ((addBox a.1 j i : ℤ) - (i : ℕ))) = _
      rw [addBox_of_ne _ hij]
  diamond {b b' c} hb hb' db db' hne := by
    obtain ⟨i, hi, hiE⟩ := R.up_of_mem_nbr hb db
    obtain ⟨j, hj, hjE⟩ := R.up_of_mem_nbr hb' db'
    have hij : i ≠ j := by
      rintro rfl
      refine hne (Subtype.ext (funext fun k => ?_))
      have := congrFun (hi.symm.trans hj) k
      rcases eq_or_ne k i with rfl | hk
      · rw [addBox_same, addBox_same] at this; omega
      · rwa [addBox_of_ne _ hk, addBox_of_ne _ hk] at this
    let f : Fin N → ℕ := fun k => min (b.1 k) (b'.1 k)
    have hf : Antitone f := (R.antitone b.2).min (R.antitone b'.2)
    have hbf : b.1 = addBox f j := funext fun k => by
      have h1 := congrFun (hi.symm.trans hj) k
      rcases eq_or_ne k j with rfl | hk
      · rw [addBox_same, addBox_of_ne _ hij.symm] at h1
        rw [addBox_same]
        show b.1 k = min (b.1 k) (b'.1 k) + 1
        omega
      · rw [addBox_of_ne _ hk]
        rcases eq_or_ne k i with rfl | hki
        · rw [addBox_same, addBox_of_ne _ hij] at h1
          show b.1 k = min (b.1 k) (b'.1 k)
          omega
        · rw [addBox_of_ne _ hki, addBox_of_ne _ hk] at h1
          show b.1 k = min (b.1 k) (b'.1 k)
          omega
    have hb'f : b'.1 = addBox f i := funext fun k => by
      have h1 := congrFun (hi.symm.trans hj) k
      rcases eq_or_ne k i with rfl | hk
      · rw [addBox_same, addBox_of_ne _ hij] at h1
        rw [addBox_same]
        show b'.1 k = min (b.1 k) (b'.1 k) + 1
        omega
      · rw [addBox_of_ne _ hk]
        rcases eq_or_ne k j with rfl | hkj
        · rw [addBox_same, addBox_of_ne _ hij.symm] at h1
          show b'.1 k = min (b.1 k) (b'.1 k)
          omega
        · rw [addBox_of_ne _ hk, addBox_of_ne _ hkj] at h1
          show b'.1 k = min (b.1 k) (b'.1 k)
          omega
    have hc : c.1 = addBox (addBox f i) j := by rw [← hb'f]; exact hj
    have hres : R.P f ∧ R.E f (addBox f i) ∧ R.E f (addBox f j) ∧
        |((f i : ℤ) - (i : ℕ)) - ((f j : ℤ) - (j : ℕ))| + 2 ≤ l ∧
        2 ≤ |((f i : ℤ) - (i : ℕ)) - ((f j : ℤ) - (j : ℕ))| := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · obtain ⟨h1, h2, h3, h4⟩ := R.diamond hf (hb'f ▸ b'.2) (hbf ▸ b.2) (hc ▸ c.2)
          (by rw [← hc, ← hb'f]; exact hjE) (by rw [← hc, ← hbf]; exact hiE) hlt
        have hd := content_lt_content hf hlt
        have hge : f j < f i ∨ (i : ℕ) + 1 < j := by
          by_contra hcon
          have := R.antitone b.2 hlt.le
          rw [hbf, addBox_same, addBox_of_ne _ hij] at this
          omega
        have := hf hlt.le
        have : (i : ℕ) < j := hlt
        refine ⟨h1, h2, h3, ?_, ?_⟩ <;> rw [abs_of_pos (by omega)] <;> omega
      · have hc2 : c.1 = addBox (addBox f j) i := by rw [← hbf]; exact hi
        obtain ⟨h1, h2, h3, h4⟩ := R.diamond hf (hbf ▸ b.2) (hb'f ▸ b'.2) (hc2 ▸ c.2)
          (by rw [← hc2, ← hbf]; exact hiE) (by rw [← hc2, ← hb'f]; exact hjE) hlt
        have hge : f i < f j ∨ (j : ℕ) + 1 < i := by
          by_contra hcon
          have := R.antitone b'.2 hlt.le
          rw [hb'f, addBox_same, addBox_of_ne _ hij.symm] at this
          omega
        have := hf hlt.le
        have : (j : ℕ) < i := hlt
        refine ⟨h1, h3, h2, ?_, ?_⟩ <;> rw [abs_of_neg (by omega)] <;> omega
    obtain ⟨hP, hE1, hE2, hbound, hge⟩ := hres
    let a : R.Vertex := ⟨f, hP⟩
    have hbi : b.1 i = f i := by rw [hbf, addBox_of_ne _ hij]
    have hbj : b'.1 j = f j := by rw [hb'f, addBox_of_ne _ hij.symm]
    have hmem : b ∈ R.nbr a := R.mem_nbr.2 (Or.inl ⟨j, hbf, by rw [hbf]; exact hE2⟩)
    have hdeg : size b.1 = size a.1 + 1 := (congrArg size hbf).trans (size_addBox _ _)
    refine ⟨a, hmem, R.mem_nbr.2 (Or.inl ⟨i, hb'f, by rw [hb'f]; exact hE1⟩), hdeg, ?_, ?_, ?_⟩
    · rw [R.val_of_up r q (a := a) hb'f, R.val_of_up r q hi, hbi]
    · rw [R.val_of_up r q (a := a) hbf, R.val_of_up r q hj, hbj]
    · suffices h : ‖((q : ℂ) - (q : ℂ)⁻¹) * R.val r q b c‖ <
          ‖R.val r q b c - R.val r q a b‖ by
        have hvne := (R.val_ne_and_norm_le (r := r) hl hq hmem hb hdeg db).1
        rw [crossWeight_eq_one_sub (norm_q hq) (R.norm_val_eq_one hq hr hmem)
          (R.norm_val_eq_one hq hr hb) hvne, Ne, Complex.ofReal_eq_zero]
        have hlt := pow_lt_one₀ (n := 2) (by positivity)
          ((div_lt_one (lt_of_le_of_lt (norm_nonneg _) h)).2 h) two_ne_zero
        linarith
      rw [R.val_of_up r q hi, R.val_of_up r q (a := a) hbf, hbi]
      obtain ⟨h1, h2⟩ := norm_entry hq ((f j : ℤ) - (j : ℕ)) ((f i : ℤ) - (i : ℕ))
      rw [h1, h2]
      have hne0 : ((f i : ℤ) - (i : ℕ)) - ((f j : ℤ) - (j : ℕ)) ≠ 0 := fun e => by
        rw [e] at hge; norm_num at hge
      linarith [(abs_sin_le_abs_sin hl hne0 (by omega)).2.2 ⟨hge, hbound⟩]

/-- The walk graph of a rule is positive. -/
theorem isPositive_walkGraph (hl : 2 ≤ l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) (hr : ‖(r : ℂ)‖ = 1)
    (hx : BWMAlgebra.loopValue (r : ℂ) q ≠ 0)
    (D : R.Vertex → ℝ) (hD : ∀ a, 0 < D a) (hD0 : D ⟨0, R.P_zero⟩ = 1)
    (hsum : ∀ a, ∑ b ∈ R.nbr a, D b = ‖BWMAlgebra.loopValue (r : ℂ) q‖ * D a)
    (hrec : ∀ {a b}, b ∈ R.nbr a → ∀ᶠ u : ℂ in cofinite,
      BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D b) *
          (∑ c ∈ R.nbr b, (D c : ℂ) / (u - R.val r q b c)) + murphyShift r q u =
        (BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D a) *
            (∑ c ∈ R.nbr a, (D c : ℂ) / (u - R.val r q a c)) + murphyShift r q u) *
          murphyFactor r q (R.val r q a b) u) :
    (R.walkGraph hl hq hr hx D hD hD0 hsum hrec).IsPositive where
  exists_pos a := by
    refine ⟨D a / ‖BWMAlgebra.loopValue (r : ℂ) q‖ ^ size a.1,
      div_pos (hD a) (pow_pos (norm_pos_iff.2 hx) _), ?_⟩
    show loopSign r q ^ size a.1 * (D a : ℂ) = _ ^ size a.1 * _
    rw [loopSign, div_pow]
    push_cast
    ring
  norm_val h := R.norm_val_eq_one hq hr h
  crossWeight_nonneg {a b c} hb hc db dc := by
    obtain ⟨hvne, hle⟩ := R.val_ne_and_norm_le (r := r) hl hq hb hc db dc
    refine ⟨_, ?_, crossWeight_eq_one_sub (norm_q hq) (R.norm_val_eq_one hq hr hb)
      (R.norm_val_eq_one hq hr hc) hvne⟩
    exact sub_nonneg.2 (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hle (norm_nonneg _)))

end DiagramRule

end BMW

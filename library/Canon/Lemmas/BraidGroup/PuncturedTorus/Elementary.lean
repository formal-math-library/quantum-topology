/-
Straight motions across one wall and the standard generators.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Paths

/-!
# Elementary straight motions

The straight motions used to generate the braid group of the torus, closed or punctured, run in
four kinds of convex sets of admissible turned coordinates: one of the two coordinates increases
strictly in `(0, 1)` in a given numbering (`xOrdered`, `yOrdered`), or it does so except for one
pair of neighbours, whose other coordinates differ by a number in `(0, 1)` (`xCross`, `yCross`).
The half turn of two neighbouring base points is the straight motion that exchanges their first
coordinates (`exchange_eq_cls`), and a straight motion inside `xCross` from ordered to exchanged
coordinates in the square is the same element (`cls_eq_exchange`).
-/

open Filter Topology unitInterval

namespace PuncturedTorusBraid

variable {hole : Prop} {m : ℕ}

/-- Turned coordinates from their two families of coordinates. -/
def pts (x y : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ × ℝ :=
  fun i => (x i, y i)

/-- The common coordinates of the turned base points. -/
noncomputable def diag (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  (2 * (j : ℕ) + 2 : ℝ) * EllipticBraid.step (m + 1)

/-- The base coordinates are diagonal. -/
theorem pts_diag : pts (diag m) (diag m) = baseCoord m :=
  rfl

/-- The diagonal coordinates lie in the open interval. -/
theorem diag_mem (j : Fin (m + 1)) : 0 < diag m j ∧ diag m j < 1 :=
  baseCoord_mem_Ioo j

/-- The diagonal coordinates increase. -/
theorem strictMono_diag : StrictMono (diag m) :=
  fun _ _ h => baseCoord_lt h

/-- Coordinates moved by integers. -/
def moveBy (k l : Fin (m + 1) → ℤ) (v : Fin (m + 1) → ℝ × ℝ) : Fin (m + 1) → ℝ × ℝ :=
  fun i => ((v i).1 + k i, (v i).2 + l i)

/-- The first coordinate after a move. -/
@[simp] theorem moveBy_fst (k l : Fin (m + 1) → ℤ) (v : Fin (m + 1) → ℝ × ℝ) (i : Fin (m + 1)) :
    (moveBy k l v i).1 = (v i).1 + k i :=
  rfl

/-- The second coordinate after a move. -/
@[simp] theorem moveBy_snd (k l : Fin (m + 1) → ℤ) (v : Fin (m + 1) → ℝ × ℝ) (i : Fin (m + 1)) :
    (moveBy k l v i).2 = (v i).2 + l i :=
  rfl

/-- The trivial move. -/
@[simp] theorem moveBy_zero (v : Fin (m + 1) → ℝ × ℝ) : moveBy 0 0 v = v := by
  funext i; simp [moveBy]

/-- Moves add up. -/
theorem moveBy_moveBy (k l k' l' : Fin (m + 1) → ℤ) (v : Fin (m + 1) → ℝ × ℝ) :
    moveBy k l (moveBy k' l' v) = moveBy (k + k') (l + l') v := by
  funext i; simp only [moveBy, Pi.add_apply]; push_cast; ext <;> simp <;> ring

/-- A straight motion in a convex set of admissible coordinates, renumbered and moved by
integers. -/
theorem cls_moveBy {E : Set (Fin (m + 1) → ℝ × ℝ)} (hE : ∀ v ∈ E, Admissible hole v)
    (hc : Convex ℝ E) {a b : Fin (m + 1) → ℝ × ℝ} (ha : a ∈ E) (hb : b ∈ E)
    (τ : Equiv.Perm (Fin (m + 1))) (k l : Fin (m + 1) → ℤ) :
    cls hole a b = cls hole (moveBy k l a ∘ τ) (moveBy k l b ∘ τ) :=
  cls_eq_of_shift (fun v hv => hE v (hc.segment_subset ha hb hv)) τ (k ∘ τ) (l ∘ τ)
    (fun _ => rfl) (fun _ => rfl)

/-- Numbers whose classes in the circle are distinct and not zero. -/
def Spread (r : Fin (m + 1) → ℝ) : Prop :=
  (∀ i, (r i : UnitAddCircle) ≠ 0) ∧ Function.Injective fun i => (r i : UnitAddCircle)

/-- Distinct numbers in the open interval are spread out. -/
theorem spread_of_mem_Ioo {r : Fin (m + 1) → ℝ} (h : ∀ i, 0 < r i ∧ r i < 1)
    (hi : Function.Injective r) : Spread r :=
  ⟨fun i => EllipticBraid.coe_ne_zero (h i), fun i j e => hi (by
    by_contra hne
    exact EllipticBraid.coe_ne_coe (h i) (h j) hne e)⟩

/-- Coordinates with spread out first coordinates are admissible. -/
theorem Spread.admissible {v : Fin (m + 1) → ℝ × ℝ} (h : Spread fun i => (v i).1) :
    Admissible hole v := by
  refine ⟨fun _ i e => h.1 i ?_, fun i j e => h.2 ?_⟩
  · simpa [EllipticBraid.torusPoint, unturn] using congrArg Prod.snd e
  · simpa [EllipticBraid.torusPoint, unturn] using congrArg Prod.snd e

/-- The two coordinates exchanged. -/
def flipCoord (v : Fin (m + 1) → ℝ × ℝ) : Fin (m + 1) → ℝ × ℝ :=
  fun i => (v i).swap

/-- Exchanging the two coordinates preserves admissibility. -/
theorem Admissible.flip {v : Fin (m + 1) → ℝ × ℝ} (h : Admissible hole (flipCoord v)) :
    Admissible hole v := by
  refine ⟨fun hp i e => h.1 hp i ?_, fun i j e => h.2 ?_⟩
  · simpa [EllipticBraid.torusPoint, unturn, flipCoord, Prod.ext_iff, and_comm] using e
  · simpa [EllipticBraid.torusPoint, unturn, flipCoord, Prod.ext_iff, and_comm] using e

/-- Exchanging the two coordinates preserves convexity. -/
theorem convex_preimage_flip {E : Set (Fin (m + 1) → ℝ × ℝ)} (hc : Convex ℝ E) :
    Convex ℝ (flipCoord ⁻¹' E) :=
  fun _ hv _ hw _ _ ha hb hab => hc hv hw ha hb hab

/-- A combination of smaller numbers is smaller. -/
theorem combo_lt {a b p q r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h1 : p < r)
    (h2 : q < s) : a * p + b * q < a * r + b * s := by
  rcases ha.lt_or_eq with ha' | ha' <;> nlinarith

/-- First coordinates strictly increasing in the open interval in a numbering. -/
def xOrdered (τ : Equiv.Perm (Fin (m + 1))) : Set (Fin (m + 1) → ℝ × ℝ) :=
  {v | (∀ i, 0 < (v i).1 ∧ (v i).1 < 1) ∧ ∀ i j, i < j → (v (τ i)).1 < (v (τ j)).1}

/-- Second coordinates strictly increasing in the open interval in a numbering. -/
def yOrdered (τ : Equiv.Perm (Fin (m + 1))) : Set (Fin (m + 1) → ℝ × ℝ) :=
  flipCoord ⁻¹' xOrdered τ

/-- First coordinates strictly increasing except for the points `i` and `i + 1`, whose second
coordinates differ by a number in `(0, 1)`. -/
def xCross (i : Fin m) : Set (Fin (m + 1) → ℝ × ℝ) :=
  {v | (∀ j, 0 < (v j).1 ∧ (v j).1 < 1) ∧
    ((v i.castSucc).2 < (v i.succ).2 ∧ (v i.succ).2 < (v i.castSucc).2 + 1) ∧
    ∀ j k, j < k → ¬(j = i.castSucc ∧ k = i.succ) → (v j).1 < (v k).1}

/-- Second coordinates strictly increasing except for the points `i` and `i + 1`, whose first
coordinates differ by a number in `(0, 1)`. -/
def yCross (i : Fin m) : Set (Fin (m + 1) → ℝ × ℝ) :=
  flipCoord ⁻¹' xCross i

/-- Ordered coordinates are spread out. -/
theorem spread_of_mem_xOrdered {τ : Equiv.Perm (Fin (m + 1))} {v : Fin (m + 1) → ℝ × ℝ}
    (hv : v ∈ xOrdered τ) : Spread fun i => (v i).1 := by
  have hm : StrictMono fun i => (v (τ i)).1 := hv.2
  refine spread_of_mem_Ioo hv.1 fun i j e => ?_
  have := hm.injective (a₁ := τ.symm i) (a₂ := τ.symm j) (by simpa using e)
  simpa using this

/-- Ordered coordinates are admissible. -/
theorem admissible_xOrdered (τ : Equiv.Perm (Fin (m + 1))) :
    ∀ v ∈ xOrdered τ, Admissible hole v :=
  fun _ hv => (spread_of_mem_xOrdered hv).admissible

/-- Ordered second coordinates are admissible. -/
theorem admissible_yOrdered (τ : Equiv.Perm (Fin (m + 1))) :
    ∀ v ∈ yOrdered τ, Admissible hole v :=
  fun _ hv => (admissible_xOrdered τ _ hv).flip

/-- Crossing coordinates are admissible. -/
theorem admissible_xCross (i : Fin m) : ∀ v ∈ xCross i, Admissible hole v := by
  rintro v ⟨hx, hy, ho⟩
  refine admissible_of (fun _ j => Or.inl ⟨(hx j).1.ne', by linarith [(hx j).1], (hx j).2⟩)
    fun j k hjk => ?_
  by_cases h : j = i.castSucc ∧ k = i.succ
  · obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨hy.1.ne, hy.2, by linarith [hy.1]⟩
  · exact Or.inl ⟨(ho j k hjk h).ne, by linarith [(hx k).2, (hx j).1],
      by linarith [(hx j).2, (hx k).1]⟩

/-- Crossing second coordinates are admissible. -/
theorem admissible_yCross (i : Fin m) : ∀ v ∈ yCross i, Admissible hole v :=
  fun _ hv => (admissible_xCross i _ hv).flip

/-- The ordered first coordinates form a convex set. -/
theorem convex_xOrdered (τ : Equiv.Perm (Fin (m + 1))) : Convex ℝ (xOrdered τ) := by
  intro v hv w hw a b ha hb hab
  refine ⟨fun i => ?_, fun i j hij => ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  · exact ⟨by simpa using combo_lt ha hb hab (hv.1 i).1 (hw.1 i).1,
      by simpa [hab] using combo_lt ha hb hab (hv.1 i).2 (hw.1 i).2⟩
  · exact combo_lt ha hb hab (hv.2 i j hij) (hw.2 i j hij)

/-- The ordered second coordinates form a convex set. -/
theorem convex_yOrdered (τ : Equiv.Perm (Fin (m + 1))) : Convex ℝ (yOrdered τ) :=
  convex_preimage_flip (convex_xOrdered τ)

/-- The crossing coordinates form a convex set. -/
theorem convex_xCross (i : Fin m) : Convex ℝ (xCross i) := by
  intro v hv w hw a b ha hb hab
  refine ⟨fun j => ?_, ⟨?_, ?_⟩, fun j k hjk h => ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
  · exact ⟨by simpa using combo_lt ha hb hab (hv.1 j).1 (hw.1 j).1,
      by simpa [hab] using combo_lt ha hb hab (hv.1 j).2 (hw.1 j).2⟩
  · exact combo_lt ha hb hab hv.2.1.1 hw.2.1.1
  · have := combo_lt ha hb hab hv.2.1.2 hw.2.1.2
    linarith
  · exact combo_lt ha hb hab (hv.2.2 j k hjk h) (hw.2.2 j k hjk h)

/-- The crossing second coordinates form a convex set. -/
theorem convex_yCross (i : Fin m) : Convex ℝ (yCross i) :=
  convex_preimage_flip (convex_xCross i)

/-- Ordered coordinates in the square are sorted after renumbering. -/
theorem comp_mem_sortedSet {τ : Equiv.Perm (Fin (m + 1))} {v : Fin (m + 1) → ℝ × ℝ}
    (hv : v ∈ xOrdered τ) (hy : ∀ i, 0 ≤ (v i).2 ∧ (v i).2 < 1) : v ∘ τ ∈ sortedSet hole m := by
  have hm : StrictMono fun i => (v (τ i)).1 := hv.2
  exact ⟨⟨fun i => ⟨(hv.1 (τ i)).1.le, (hv.1 (τ i)).2⟩, fun i => hy (τ i),
    fun _ i h _ => (hv.1 (τ i)).1.ne' h, fun i j h => hm.injective (congrArg Prod.fst h)⟩,
    fun i j h => Or.inl (hm h)⟩

/-- Straight motions with a fixed order of the first coordinates in which no second coordinate
crosses an integer are trivial. -/
theorem cls_eq_one {τ : Equiv.Perm (Fin (m + 1))} {a b : Fin (m + 1) → ℝ × ℝ}
    (ha : a ∈ xOrdered τ) (hb : b ∈ xOrdered τ) (l : Fin (m + 1) → ℤ)
    (hla : ∀ i, 0 ≤ (a i).2 + l i ∧ (a i).2 + l i < 1)
    (hlb : ∀ i, 0 ≤ (b i).2 + l i ∧ (b i).2 + l i < 1) : cls hole a b = 1 := by
  rw [cls_moveBy (admissible_xOrdered τ) (convex_xOrdered τ) ha hb τ 0 l]
  exact cls_sorted (comp_mem_sortedSet (by simpa [xOrdered] using ha) hla)
    (comp_mem_sortedSet (by simpa [xOrdered] using hb) hlb)

/-- Crossing coordinates with the pair in increasing order are increasing. -/
theorem mem_xOrdered_of_lt {i : Fin m} {v : Fin (m + 1) → ℝ × ℝ} (hv : v ∈ xCross i)
    (h : (v i.castSucc).1 < (v i.succ).1) : v ∈ xOrdered 1 := by
  refine ⟨hv.1, fun j k hjk => ?_⟩
  by_cases h' : j = i.castSucc ∧ k = i.succ
  · obtain ⟨rfl, rfl⟩ := h'
    exact h
  · exact hv.2.2 j k hjk h'

/-- First coordinates that increase apart from the pair of `i` and `i + 1`, which decreases,
increase after the exchange of the pair. -/
theorem mem_xOrdered_swap {i : Fin m} {v : Fin (m + 1) → ℝ × ℝ}
    (hbox : ∀ j, 0 < (v j).1 ∧ (v j).1 < 1)
    (hord : ∀ j k, j < k → ¬(j = i.castSucc ∧ k = i.succ) → (v j).1 < (v k).1)
    (h : (v i.succ).1 < (v i.castSucc).1) :
    v ∈ xOrdered (Equiv.swap i.castSucc i.succ) := by
  refine ⟨hbox, fun j k hjk => ?_⟩
  have hj := Fin.val_castSucc i
  have hk := Fin.val_succ i
  rw [Fin.lt_def] at hjk
  by_cases hpair : j = i.castSucc ∧ k = i.succ
  · obtain ⟨rfl, rfl⟩ := hpair
    simpa using h
  · refine hord _ _ ?_ ?_
    · rw [Fin.lt_def]
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    · rintro ⟨e1, e2⟩
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e1
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e2
      rw [e1, e2, Fin.val_succ, Fin.val_castSucc] at hjk
      omega

/-- Crossing coordinates with the pair in decreasing order increase after the exchange. -/
theorem mem_xOrdered_of_gt {i : Fin m} {v : Fin (m + 1) → ℝ × ℝ} (hv : v ∈ xCross i)
    (h : (v i.succ).1 < (v i.castSucc).1) :
    v ∈ xOrdered (Equiv.swap i.castSucc i.succ) :=
  mem_xOrdered_swap hv.1 hv.2.2 h

/-- A path along admissible coordinates inside a convex set, restricted to an interval, gives
the loop of the straight motion between the ends. -/
theorem conn_subpath_eq_cls {E : Set (Fin (m + 1) → ℝ × ℝ)} (hE : ∀ v ∈ E, Admissible hole v)
    (hc : Convex ℝ E) {x y : Unordered hole m} (p : Path x y) (r s : I)
    (v : I → Fin (m + 1) → ℝ × ℝ) (hv : ContinuousOn v (Set.uIcc r s))
    (hm : ∀ u ∈ Set.uIcc r s, v u ∈ E)
    (hp : ∀ u ∈ Set.uIcc r s, ∀ h : Admissible hole (v u), p u = forget (place (v u) h)) :
    conn (p.subpath r s) = cls hole (v r) (v s) := by
  have hmem : ∀ u, Set.Icc.convexComb r s u ∈ Set.uIcc r s := fun u => by
    rw [← Path.range_subpathAux]; exact Set.mem_range_self u
  have h := conn_eq_cls hE hc (p.subpath r s) (fun u => v (Set.Icc.convexComb r s u))
    (hv.comp_continuous (by fun_prop) hmem) (fun u => hm _ (hmem u))
    (fun u => hp _ (hmem u) _)
  simpa using h

/-- The loops of adjacent subpaths multiply. -/
theorem conn_subpath_trans {x y : Unordered hole m} (p : Path x y) (r s t : I) :
    conn (p.subpath r t) = conn (p.subpath s t) * conn (p.subpath r s) := by
  rw [← conn_trans]
  exact conn_congr (Path.Homotopic.Quotient.eq.2
    ⟨(Path.Homotopy.subpathTransSubpath p r s t).symm⟩)

/-- The whole path as a subpath. -/
theorem conn_subpath_zero_one {x y : Unordered hole m} (p : Path x y) :
    conn (p.subpath 0 1) = conn p :=
  conn_ext fun t => by simp

/-- The turned coordinates of real coordinates near the antidiagonal. -/
def turnCoord (f : Fin (m + 1) → ℝ × ℝ) : Fin (m + 1) → ℝ × ℝ :=
  fun i => ((f i).2, 1 - (f i).1)

/-- Turning the base points gives the base coordinates. -/
theorem turnCoord_basePoints : turnCoord (EllipticBraid.basePoints (m + 1)) = baseCoord m := by
  funext i
  simp [turnCoord, EllipticBraid.basePoints, baseCoord]

/-- The configuration of real coordinates from their turned coordinates. -/
theorem config_eq {f : Fin (m + 1) → ℝ × ℝ} (hf : EllipticBraid.IsAdmissible f)
    (h : Admissible hole (turnCoord f)) :
    EllipticBraid.config hole f hf = forget (place (turnCoord f) h) := by
  refine congrArg (Quot.mk _) (Subtype.ext (funext fun i => Subtype.ext ?_))
  simp [place, EllipticBraid.torusPoint, unturn, turnCoord, AddCircle.coe_period]

/-- A loop given by real coordinates whose turned coordinates stay in a convex set of admissible
coordinates is a straight motion. -/
theorem loopOfFamily_eq_cls {E : Set (Fin (m + 1) → ℝ × ℝ)} (hE : ∀ v ∈ E, Admissible hole v)
    (hc : Convex ℝ E) (f : I → Fin (m + 1) → ℝ × ℝ) (hcont : Continuous f)
    (hf : ∀ t, EllipticBraid.IsAdmissible (f t)) (p : Equiv.Perm (Fin (m + 1)))
    (h₀ : f 0 = EllipticBraid.basePoints (m + 1))
    (h₁ : ∀ i, EllipticBraid.torusPoint (f 1 i) =
      EllipticBraid.torusPoint (EllipticBraid.basePoints (m + 1) (p i)))
    (hm : ∀ t, turnCoord (f t) ∈ E) :
    EllipticBraid.loopOfFamily hole f hcont hf p h₀ h₁ =
      cls hole (turnCoord (f 0)) (turnCoord (f 1)) := by
  unfold EllipticBraid.loopOfFamily
  refine (conn_loop _).symm.trans (conn_eq_cls hE hc _ (fun t => turnCoord (f t)) ?_ hm
    fun t => config_eq (hf t) _)
  unfold turnCoord
  fun_prop

/-- The diagonal coordinates of neighbours differ by two steps. -/
theorem diag_succ (i : Fin m) :
    diag m i.succ = diag m i.castSucc + 2 * EllipticBraid.step (m + 1) := by
  simp [diag]; ring

/-- The two turned points during an exchange and the others. -/
theorem turnCoord_exchange (i : Fin m) (t : ℝ) :
    (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) i.castSucc =
        (diag m i.castSucc + EllipticBraid.step (m + 1) - (EllipticBraid.turn (m + 1) t).2,
          diag m i.castSucc + EllipticBraid.step (m + 1) + (EllipticBraid.turn (m + 1) t).1)) ∧
      (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) i.succ =
        (diag m i.castSucc + EllipticBraid.step (m + 1) + (EllipticBraid.turn (m + 1) t).2,
          diag m i.castSucc + EllipticBraid.step (m + 1) - (EllipticBraid.turn (m + 1) t).1)) ∧
      ∀ j, j ≠ i.castSucc → j ≠ i.succ →
        turnCoord (EllipticBraid.exchangePoints (m + 1) i t) j = (diag m j, diag m j) := by
  refine ⟨?_, ?_, fun j h1 h2 => ?_⟩
  · simp [turnCoord, EllipticBraid.exchangePoints, diag]
    constructor <;> ring
  · simp [turnCoord, EllipticBraid.exchangePoints, diag]
    constructor <;> ring
  · have e1 : (j : ℕ) ≠ i := fun e => h1 (Fin.ext e)
    have e2 : (j : ℕ) ≠ i + 1 := fun e => h2 (Fin.ext e)
    simp [turnCoord, EllipticBraid.exchangePoints, diag, e1, e2, EllipticBraid.basePoints]

/-- The turned points during an exchange, in the open square and ordered apart from the pair. -/
theorem turnCoord_exchange_mem (i : Fin m) (t : ℝ) :
    (∀ j, (0 < (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) j).1 ∧
        (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) j).1 < 1) ∧
      (0 < (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) j).2 ∧
        (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) j).2 < 1)) ∧
    ∀ j k, j < k → ¬(j = i.castSucc ∧ k = i.succ) →
      (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) j).1 <
        (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) k).1 := by
  constructor
  · intro j
    obtain ⟨h1, h2⟩ := EllipticBraid.exchangePoints_mem (n := m + 1) (i := i) (by omega) t j
    exact ⟨h2, by simp only [turnCoord]; linarith [h1.2], by simp only [turnCoord]; linarith [h1.1]⟩
  · intro j k hjk hne
    obtain ⟨e1, e2, e3⟩ := turnCoord_exchange i t
    obtain ⟨-, ha⟩ := EllipticBraid.abs_turn (m + 1) t
    rw [abs_le] at ha
    have hs := EllipticBraid.step_pos (m + 1)
    have hd := diag_succ i
    have below : ∀ l : Fin (m + 1), l < i.castSucc →
        diag m l + 2 * EllipticBraid.step (m + 1) ≤ diag m i.castSucc := by
      intro l hl
      have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by
        exact_mod_cast (show (l : ℕ) + 1 ≤ i from hl)
      simp only [diag, Fin.val_castSucc]
      nlinarith
    have above : ∀ l : Fin (m + 1), i.succ < l →
        diag m i.castSucc + 4 * EllipticBraid.step (m + 1) ≤ diag m l := by
      intro l hl
      have : ((i : ℕ) : ℝ) + 2 ≤ (l : ℕ) := by
        rw [Fin.lt_def, Fin.val_succ] at hl
        exact_mod_cast (show (i : ℕ) + 2 ≤ l by omega)
      simp only [diag, Fin.val_castSucc]
      nlinarith
    by_cases hj1 : j = i.castSucc
    · subst hj1
      have hk : i.succ < k := by
        rw [Fin.lt_def] at hjk ⊢
        rw [Fin.val_castSucc] at hjk
        rw [Fin.val_succ]
        have : (k : ℕ) ≠ i + 1 := fun e => hne ⟨rfl, Fin.ext (by simpa using e)⟩
        omega
      rw [e1, e3 k (Fin.castSucc_lt_succ.trans hk).ne' hk.ne']
      linarith [above k hk]
    · by_cases hj2 : j = i.succ
      · subst hj2
        rw [e2, e3 k (Fin.castSucc_lt_succ.trans hjk).ne' hjk.ne']
        linarith [above k hjk]
      · rw [e3 j hj1 hj2]
        by_cases hk1 : k = i.castSucc
        · subst hk1
          rw [e1]
          linarith [below j hjk]
        · by_cases hk2 : k = i.succ
          · subst hk2
            have hj : j < i.castSucc := lt_of_le_of_ne
              (by rw [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def, Fin.val_succ] at hjk; omega)
              hj1
            rw [e2]
            linarith [below j hj]
          · rw [e3 k hk1 hk2]
            exact strictMono_diag hjk

/-- In the first half of an exchange the pair is crossing. -/
theorem turnCoord_exchange_mem_xCross (i : Fin m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    turnCoord (EllipticBraid.exchangePoints (m + 1) i t) ∈ xCross i := by
  obtain ⟨hbox, hord⟩ := turnCoord_exchange_mem i t
  obtain ⟨e1, e2, -⟩ := turnCoord_exchange i t
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hs : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have hsum : 0 < Real.cos (Real.pi * t) + Real.sin (Real.pi * t) := by
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
  refine ⟨fun j => (hbox j).1, ⟨?_, ?_⟩, hord⟩
  · rw [e1, e2]
    have := mul_pos (EllipticBraid.step_pos (m + 1)) hsum
    simp only [EllipticBraid.turn]
    linarith
  · linarith [(hbox i.succ).2.2, (hbox i.castSucc).2.1]

/-- In the second half of an exchange the pair is in decreasing order. -/
theorem turnCoord_exchange_mem_xOrdered (i : Fin m) {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    turnCoord (EllipticBraid.exchangePoints (m + 1) i t) ∈
      xOrdered (Equiv.swap i.castSucc i.succ) := by
  obtain ⟨hbox, hord⟩ := turnCoord_exchange_mem i t
  obtain ⟨e1, e2, -⟩ := turnCoord_exchange i t
  have hpi := Real.pi_pos
  have hc : Real.cos (Real.pi * t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hs : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have hdiff : 0 < Real.sin (Real.pi * t) - Real.cos (Real.pi * t) := by
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
  have hgt : (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) i.succ).1 <
      (turnCoord (EllipticBraid.exchangePoints (m + 1) i t) i.castSucc).1 := by
    rw [e1, e2]
    have := mul_pos (EllipticBraid.step_pos (m + 1)) hdiff
    simp only [EllipticBraid.turn]
    linarith
  exact mem_xOrdered_swap (fun j => (hbox j).1) hord hgt

/-- The base coordinates with the first coordinates of `i` and `i + 1` exchanged. -/
noncomputable def swappedBase (i : Fin m) : Fin (m + 1) → ℝ × ℝ :=
  pts (diag m ∘ Equiv.swap i.castSucc i.succ) (diag m)

/-- The exchanged base coordinates are crossing. -/
theorem swappedBase_mem (i : Fin m) : swappedBase i ∈ xCross i := by
  refine ⟨fun j => diag_mem _, ⟨strictMono_diag Fin.castSucc_lt_succ, ?_⟩, fun j k hjk h => ?_⟩
  · linarith [(diag_mem i.succ).2, (diag_mem i.castSucc).1,
      show (swappedBase i i.succ).2 = diag m i.succ from rfl,
      show (swappedBase i i.castSucc).2 = diag m i.castSucc from rfl]
  · refine strictMono_diag ?_
    have hj := Fin.val_castSucc i
    have hk := Fin.val_succ i
    rw [Fin.lt_def] at hjk ⊢
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- The base coordinates are crossing. -/
theorem baseCoord_mem_xCross (i : Fin m) : baseCoord m ∈ xCross i :=
  ⟨baseCoord_mem_Ioo, ⟨strictMono_diag Fin.castSucc_lt_succ, by
    linarith [(diag_mem i.succ).2, (diag_mem i.castSucc).1,
      show (baseCoord m i.succ).2 = diag m i.succ from rfl,
      show (baseCoord m i.castSucc).2 = diag m i.castSucc from rfl]⟩,
    fun _ _ h _ => strictMono_diag h⟩

/-- The half turn of two neighbours is the straight exchange of their first coordinates. -/
theorem exchange_eq_cls (i : Fin m) :
    EllipticBraid.exchange hole (n := m + 1) i = cls hole (baseCoord m) (swappedBase i) := by
  let V : I → Fin (m + 1) → ℝ × ℝ :=
    fun t => turnCoord (EllipticBraid.exchangePoints (m + 1) i t)
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hV : Continuous V := by
    have := EllipticBraid.continuous_exchange (m + 1) i
    unfold V turnCoord
    fun_prop
  have hV0 : V 0 = baseCoord m := by
    show turnCoord (EllipticBraid.exchangePoints (m + 1) i ((0 : I) : ℝ)) = _
    rw [Set.Icc.coe_zero, EllipticBraid.exchangePoints_zero, turnCoord_basePoints]
  have hl : ∀ u ∈ Set.uIcc (0 : I) h, V u ∈ xCross i := fun u hu => by
    rw [Set.uIcc_of_le unitInterval.nonneg'] at hu
    exact turnCoord_exchange_mem_xCross i u.2.1 hu.2
  have hr : ∀ u ∈ Set.uIcc h (1 : I), V u ∈ xOrdered (Equiv.swap i.castSucc i.succ) := by
    intro u hu
    rw [Set.uIcc_of_le unitInterval.le_one'] at hu
    exact turnCoord_exchange_mem_xOrdered i hu.1 u.2.2
  unfold EllipticBraid.exchange EllipticBraid.loopOfFamily
  refine (conn_loop _).symm.trans ?_
  rw [← conn_subpath_zero_one, conn_subpath_trans _ 0 h 1,
    conn_subpath_eq_cls (admissible_xCross i) (convex_xCross i) _ 0 h V hV.continuousOn
      hl (fun u _ hu => config_eq (EllipticBraid.isAdmissible_exchange (by omega) _) hu),
    conn_subpath_eq_cls (admissible_xOrdered _) (convex_xOrdered _) _ h 1 V hV.continuousOn
      hr (fun u _ hu => config_eq (EllipticBraid.isAdmissible_exchange (by omega) _) hu)]
  have hh : V h ∈ xCross i := turnCoord_exchange_mem_xCross i (by norm_num) (by norm_num)
  have hh' : V h ∈ xOrdered (Equiv.swap i.castSucc i.succ) :=
    turnCoord_exchange_mem_xOrdered i (by norm_num) (by norm_num)
  have hsq : ∀ t j, 0 ≤ (V t j).2 + ((0 : Fin (m + 1) → ℤ) j : ℤ) ∧
      (V t j).2 + ((0 : Fin (m + 1) → ℤ) j : ℤ) < 1 := fun t j => by
    have := ((turnCoord_exchange_mem i t).1 j).2
    simpa using ⟨this.1.le, this.2⟩
  rw [cls_eq_one hh' (turnCoord_exchange_mem_xOrdered i (by norm_num) (by norm_num)) 0 (hsq h)
    (hsq 1), one_mul, hV0]
  rw [cls_trans (admissible_xCross i) (convex_xCross i) (baseCoord_mem_xCross i) hh
    (swappedBase_mem i), cls_eq_one hh' (mem_xOrdered_of_gt (swappedBase_mem i) ?_) 0 (hsq h)
      (fun j => ?_), one_mul]
  · simpa [swappedBase, pts] using strictMono_diag (Fin.castSucc_lt_succ (i := i))
  · simpa [swappedBase, pts] using ⟨(diag_mem j).1.le, (diag_mem j).2⟩

/-- A straight motion inside `xCross i` from ordered to exchanged coordinates in the square is
the exchange. -/
theorem cls_eq_exchange {i : Fin m} {a b : Fin (m + 1) → ℝ × ℝ} (ha : a ∈ xCross i)
    (hb : b ∈ xCross i) (hya : ∀ j, 0 ≤ (a j).2 ∧ (a j).2 < 1)
    (hyb : ∀ j, 0 ≤ (b j).2 ∧ (b j).2 < 1) (hlt : (a i.castSucc).1 < (a i.succ).1)
    (hgt : (b i.succ).1 < (b i.castSucc).1) :
    cls hole a b = EllipticBraid.exchange hole (n := m + 1) i := by
  have hd : ∀ j, 0 ≤ diag m j + ((0 : Fin (m + 1) → ℤ) j : ℤ) ∧
      diag m j + ((0 : Fin (m + 1) → ℤ) j : ℤ) < 1 := fun j => by
    simpa using ⟨(diag_mem j).1.le, (diag_mem j).2⟩
  rw [exchange_eq_cls,
    cls_trans (admissible_xCross i) (convex_xCross i) ha (baseCoord_mem_xCross i) hb,
    cls_trans (admissible_xCross i) (convex_xCross i) (baseCoord_mem_xCross i)
      (swappedBase_mem i) hb,
    cls_eq_one (mem_xOrdered_of_lt ha hlt)
      (mem_xOrdered_of_lt (baseCoord_mem_xCross i) (strictMono_diag Fin.castSucc_lt_succ)) 0
      (fun j => by simpa using hya j) hd,
    cls_eq_one (mem_xOrdered_of_gt (swappedBase_mem i)
      (by simpa [swappedBase, pts] using strictMono_diag (Fin.castSucc_lt_succ (i := i))))
      (mem_xOrdered_of_gt hb hgt) 0 hd (fun j => by simpa using hyb j), one_mul, mul_one]

end PuncturedTorusBraid

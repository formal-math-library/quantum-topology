/-
The tangle below the cut of a state of a drawn lollipop tree.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeDrawing
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.VertexBox
import Canon.Lemmas.Skein.StripGraph.Cells
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalRows
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.CapLevel
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.TensorTangle

/-!
# States below the cut

A set in a drawn lollipop tree that is, in the box of each vertex, a joining without turnbacks
and, in each strip, the tangle of a diagram is below the cut one tangle into the legs of a row of
petals, whose matching and circles give the product of these tangles: the stable tangle of the
state of the tree.

## Main definitions

* `Canon.BHMVPlanar.cableRow`: the strands of a cable round a point;
* `Canon.BHMVPlanar.HasBodyTangles`, `Canon.BHMVPlanar.HasRootTangle`: the tangles in the cells.

## Main results

* `Canon.BHMVPlanar.exists_low_tangle`
-/

noncomputable section

open Set Function Sum CategoryTheory

namespace Canon.BHMVPlanar

open Canon.PlanarMatching (petalSize petalPlace bentPoint loopCount nestedCup)
open Canon.Skein (IsPlanarTangle stripEnd)
open TemperleyLiebB.Diagram (toMatching)
open _root_.Skein (cableCentre)

/-! ### Rows of points -/

/-- The strands of a cable of width `1 / 10` round a point of a line. -/
def cableRow (n : ℕ) (x : ℝ) (i : Fin n) : ℝ := x + cableCentre n i / 20

theorem cableCentre_rev {n : ℕ} (k : Fin n) : cableCentre n k.rev = -cableCentre n k := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos k).ne'
  have h : ((k.rev : ℕ) : ℝ) + ((k : ℝ) + 1) = n := by
    exact_mod_cast (show (k.rev : ℕ) + ((k : ℕ) + 1) = n by rw [Fin.val_rev]; omega)
  simp only [cableCentre]
  field_simp
  linarith

theorem strictMono_cableRow (n : ℕ) (x : ℝ) : StrictMono (cableRow n x) := fun i j h => by
  have := _root_.Skein.strictMono_cableCentre n h
  simp only [cableRow]
  linarith

theorem cableRow_mem {n : ℕ} (x : ℝ) (i : Fin n) :
    cableRow n x i ∈ Ioo (x - 1 / 20) (x + 1 / 20) := by
  obtain ⟨h1, h2⟩ := _root_.Skein.cableCentre_mem_Ioo i
  simp only [cableRow]
  constructor <;> linarith

theorem strictMono_append {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ} (hu : StrictMono u)
    (hv : StrictMono v) (h : ∀ i j, u i < v j) : StrictMono (Fin.append u v) := by
  intro p q hpq
  induction p using Fin.addCases with
  | left i =>
    induction q using Fin.addCases with
    | left j => simpa using hu (show i < j from hpq)
    | right j => simpa using h i j
  | right i =>
    induction q using Fin.addCases with
    | left j =>
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hpq
      omega
    | right j =>
      simp only [Fin.append_right]
      exact hv (Nat.lt_of_add_lt_add_left hpq)

theorem range_fin_append {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    range (Fin.append u v) = range u ∪ range v := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    induction p using Fin.addCases <;> simp
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨Fin.castAdd n i, by simp⟩, ⟨Fin.natAdd m i, by simp⟩]

/-- The legs at one hole. -/
def legPoints (n : ℕ) (x : ℝ) : Set ℝ :=
  range (cableRow n (x - 9 / 8)) ∪ range (cableRow n (x + 9 / 8))

/-- The legs of a row of petals of the drawing. -/
def petalLegRow {g : ℕ} (a : Fin g → ℕ) (r : Fin (petalSize a)) : ℝ :=
  let z := (Canon.PlanarMatching.petalEquiv a).symm r
  cableRow (a z.1) (petalCentre z.1 + if z.2.1 then 9 / 8 else -(9 / 8)) z.2.2

theorem petalLegRow_place {g : ℕ} (a : Fin g → ℕ) (j : Fin g) (s : Bool) (i : Fin (a j)) :
    petalLegRow a (petalPlace a j s i) =
      cableRow (a j) (petalCentre j + if s then 9 / 8 else -(9 / 8)) i := by
  rw [petalLegRow, ← Canon.PlanarMatching.petalEquiv_apply a ⟨j, s, i⟩, Equiv.symm_apply_apply]

theorem strictMono_petalLegRow {g : ℕ} (a : Fin g → ℕ) : StrictMono (petalLegRow a) := by
  intro r r' hr
  obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
  obtain ⟨j', s', i', rfl⟩ := PlanarMatching.exists_petalPlace a r'
  rw [petalLegRow_place, petalLegRow_place]
  have h1 := cableRow_mem (n := a j) (petalCentre j + if s then 9 / 8 else -(9 / 8)) i
  have h2 := cableRow_mem (n := a j') (petalCentre j' + if s' then 9 / 8 else -(9 / 8)) i'
  simp only [mem_Ioo] at h1 h2
  rcases lt_trichotomy j j' with hj | rfl | hj
  · have := petalCentre_add_three_le hj
    split_ifs at h1 h2 ⊢ <;> linarith
  · cases s <;> cases s'
    · rcases lt_trichotomy i i' with hi | rfl | hi
      · exact strictMono_cableRow _ _ hi
      · exact absurd hr (lt_irrefl _)
      · exact absurd hr (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)).not_gt
    · simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢
      linarith
    · exact absurd hr (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inl rfl⟩)).not_gt
    · rcases lt_trichotomy i i' with hi | rfl | hi
      · exact strictMono_cableRow _ _ hi
      · exact absurd hr (lt_irrefl _)
      · exact absurd hr (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)).not_gt
  · exact absurd hr (PlanarMatching.petalPlace_lt a (.inl hj)).not_gt

theorem range_petalLegRow {g : ℕ} (a : Fin g → ℕ) :
    range (petalLegRow a) = ⋃ j, legPoints (a j) (petalCentre j) := by
  ext q
  simp only [mem_iUnion, legPoints, mem_union, mem_range]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
    refine ⟨j, ?_⟩
    rw [petalLegRow_place]
    cases s
    · exact .inl ⟨i, by simp [sub_eq_add_neg]⟩
    · exact .inr ⟨i, by simp⟩
  · rintro ⟨j, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [⟨petalPlace a j false i, by simp [petalLegRow_place, sub_eq_add_neg]⟩,
      ⟨petalPlace a j true i, by simp [petalLegRow_place]⟩]

variable {g nV nE : ℕ} (ends : Fin nE → Bool → Fin nV) (loop : Fin g → Fin nE)
  (σ : Fin nE → ℕ)

/-- The number of legs of a tree. -/
def legCount : EdgeTree nE g → ℕ
  | .leaf _ i => σ (loop i) + σ (loop i)
  | .node _ l r => legCount l + legCount r

/-- The legs of a tree over the holes after the first `k`. -/
def legRow : ∀ T : EdgeTree nE g, ℕ → Fin (legCount loop σ T) → ℝ
  | .leaf _ i, k => Fin.append (cableRow (σ (loop i)) (3 * ((k : ℝ) + 1) - 9 / 8))
      (cableRow (σ (loop i)) (3 * ((k : ℝ) + 1) + 9 / 8))
  | .node _ l r, k => Fin.append (legRow l k) (legRow r (k + l.leaves.length))

theorem legRow_mem : ∀ (T : EdgeTree nE g) (k : ℕ) (p : Fin (legCount loop σ T)),
    3 * (k : ℝ) + 8 / 5 < legRow loop σ T k p ∧
      legRow loop σ T k p < 3 * (k : ℝ) + 3 * T.leaves.length + 7 / 5
  | .leaf h i, k, p => by
    simp only [legCount] at p
    simp only [legRow, EdgeTree.leaves, List.length_singleton, Nat.cast_one]
    induction p using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      obtain ⟨h1, h2⟩ := cableRow_mem (3 * ((k : ℝ) + 1) - 9 / 8) j
      constructor <;> linarith
    | right j =>
      simp only [Fin.append_right]
      obtain ⟨h1, h2⟩ := cableRow_mem (3 * ((k : ℝ) + 1) + 9 / 8) j
      constructor <;> linarith
  | .node h l r, k, p => by
    have hl : (0 : ℝ) ≤ l.leaves.length := Nat.cast_nonneg _
    have hr : (0 : ℝ) ≤ r.leaves.length := Nat.cast_nonneg _
    simp only [legCount] at p
    simp only [legRow, EdgeTree.leaves, List.length_append, Nat.cast_add]
    induction p using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      obtain ⟨h1, h2⟩ := legRow_mem l k j
      constructor <;> linarith
    | right j =>
      simp only [Fin.append_right]
      obtain ⟨h1, h2⟩ := legRow_mem r (k + l.leaves.length) j
      push_cast at h1 h2
      constructor <;> linarith

theorem strictMono_legRow : ∀ (T : EdgeTree nE g) (k : ℕ), StrictMono (legRow loop σ T k)
  | .leaf _ i, k => strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _)
      fun p q => by
        obtain ⟨-, h1⟩ := cableRow_mem (3 * ((k : ℝ) + 1) - 9 / 8) p
        obtain ⟨h2, -⟩ := cableRow_mem (3 * ((k : ℝ) + 1) + 9 / 8) q
        linarith
  | .node _ l r, k => strictMono_append (strictMono_legRow l k) (strictMono_legRow r _)
      fun p q => by
        obtain ⟨-, h1⟩ := legRow_mem loop σ l k p
        obtain ⟨h2, -⟩ := legRow_mem loop σ r (k + l.leaves.length) q
        push_cast at h2
        linarith

/-- The legs over the leaves of a list. -/
def listLegs (l : List (Fin g)) (k : ℕ) : Set ℝ :=
  {q | ∃ t i, l[t]? = some i ∧ q ∈ legPoints (σ (loop i)) (3 * ((k + t : ℕ) + 1 : ℝ))}

theorem listLegs_append (l l' : List (Fin g)) (k : ℕ) :
    listLegs loop σ (l ++ l') k = listLegs loop σ l k ∪ listLegs loop σ l' (k + l.length) := by
  ext q
  constructor
  · rintro ⟨t, i, ht, hq⟩
    rcases lt_or_ge t l.length with h | h
    · exact .inl ⟨t, i, by rwa [List.getElem?_append_left h] at ht, hq⟩
    · refine .inr ⟨t - l.length, i, by rwa [List.getElem?_append_right h] at ht, ?_⟩
      rwa [show k + l.length + (t - l.length) = k + t by omega]
  · rintro (⟨t, i, ht, hq⟩ | ⟨t, i, ht, hq⟩)
    · exact ⟨t, i, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ht).1], hq⟩
    · refine ⟨l.length + t, i, ?_, by rwa [← add_assoc]⟩
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem range_legRow : ∀ (T : EdgeTree nE g) (k : ℕ),
    range (legRow loop σ T k) = listLegs loop σ T.leaves k
  | .leaf _ i, k => by
    show range (Fin.append _ _) = _
    rw [range_fin_append]
    ext q
    constructor
    · exact fun h => ⟨0, i, rfl, h⟩
    · rintro ⟨t, j, ht, hq⟩
      cases t with
      | zero =>
        obtain rfl : i = j := by simpa [EdgeTree.leaves] using ht
        exact hq
      | succ t => simp [EdgeTree.leaves] at ht
  | .node _ l r, k => by
    show range (Fin.append _ _) = _
    rw [range_fin_append, range_legRow l, range_legRow r, EdgeTree.leaves, listLegs_append]

/-- The legs of the two trees are those of the row of petals. -/
theorem range_append_legRow {L R : EdgeTree nE g} {π : Fin g → Fin g}
    (hπ : L.leaves ++ R.leaves = List.ofFn π) {a : Fin g → ℕ} (ha : ∀ t, a t = σ (loop (π t))) :
    range (Fin.append (legRow loop σ L 0) (legRow loop σ R L.leaves.length)) =
      range (petalLegRow a) := by
  rw [range_fin_append, range_legRow, range_legRow, range_petalLegRow]
  have h := listLegs_append loop σ L.leaves R.leaves 0
  rw [hπ, zero_add] at h
  rw [← h]
  ext q
  simp only [listLegs, mem_iUnion, mem_ofPred_eq, zero_add]
  constructor
  · rintro ⟨t, i, ht, hq⟩
    obtain ⟨ht', rfl⟩ := List.getElem?_eq_some_iff.1 ht
    rw [List.length_ofFn] at ht'
    refine ⟨⟨t, ht'⟩, ?_⟩
    simpa [ha, petalCentre] using hq
  · rintro ⟨j, hq⟩
    exact ⟨j, π j, by simp, by simpa [ha, petalCentre] using hq⟩

/-! ### The cells below the cut -/

variable (X Y : Fin nV → ℝ) (η τ : ℝ) (strip : Fin nE → ℝ × ℝ → ℝ × ℝ)
  (disc : Fin nV → Set (ℝ × ℝ))

/-- The leg of a loop from the left window to the cut. -/
def leftLegCell (e : Fin nE) : Set (ℝ × ℝ) := strip e '' (Icc 0 τ ×ˢ Icc (-1 : ℝ) 1)

/-- The leg of a loop from the cut to the right window. -/
def rightLegCell (e : Fin nE) : Set (ℝ × ℝ) := strip e '' (Icc (1 - τ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The cells of a tree above its root edge and below the cut. -/
def bodyCells : EdgeTree nE g → Set (ℝ × ℝ)
  | .leaf h i => disc (ends h.1 h.2) ∪ (leftLegCell τ strip (loop i) ∪
      rightLegCell τ strip (loop i))
  | .node h l r => disc (ends h.1 h.2) ∪ (strip l.label.1 '' stripSquare ∪ bodyCells l ∪
      (strip r.label.1 '' stripSquare ∪ bodyCells r))

variable (D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) (C : Set (ℝ × ℝ))

/-- In the box of the vertex the set is a joining of bundles of `a` and `b` above and `c` below
without turnbacks. -/
def HasVertexTangle (v : Fin nV) (a b c : ℕ) : Prop :=
  ∃ M : PlanarMatching c (a + b),
    IsPlanarTangle (cableRow c (X v))
      (Fin.append (cableRow a (X v - 9 / 8)) (cableRow b (X v + 9 / 8))) (Y v - η) (Y v + η)
      (C ∩ disc v) M 0 ∧
    (∀ i i', M.partner (inl i) ≠ inl i') ∧
    ∀ t t', M.partner (inr t) = inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a)

/-- In the cells of a tree the set has the tangles of the diagrams. -/
def HasBodyTangles : EdgeTree nE g → Prop
  | .leaf h i =>
    HasVertexTangle X Y η disc C (ends h.1 h.2) (σ (loop i)) (σ (loop i)) (σ h.1) ∧
      IsPlanarTangle (cableRow (σ (loop i)) (X (ends h.1 h.2) - 9 / 8))
        (cableRow (σ (loop i)) (X (ends h.1 h.2) - 9 / 8)) (Y (ends h.1 h.2) + η) (-(101 / 100))
        (C ∩ leftLegCell τ strip (loop i)) (toMatching (D (loop i))) 0 ∧
      IsPlanarTangle (cableRow (σ (loop i)) (X (ends h.1 h.2) + 9 / 8))
        (cableRow (σ (loop i)) (X (ends h.1 h.2) + 9 / 8)) (Y (ends h.1 h.2) + η) (-(101 / 100))
        (C ∩ rightLegCell τ strip (loop i)) (PlanarMatching.id _) 0
  | .node h l r =>
    HasVertexTangle X Y η disc C (ends h.1 h.2) (σ l.label.1) (σ r.label.1) (σ h.1) ∧
      IsPlanarTangle (cableRow (σ l.label.1) (X (ends h.1 h.2) - 9 / 8))
        (cableRow (σ l.label.1) (X (ends l.label.1 l.label.2))) (Y (ends h.1 h.2) + η)
        (Y (ends l.label.1 l.label.2) - η) (C ∩ strip l.label.1 '' stripSquare)
        (toMatching (D l.label.1)) 0 ∧
      IsPlanarTangle (cableRow (σ r.label.1) (X (ends h.1 h.2) + 9 / 8))
        (cableRow (σ r.label.1) (X (ends r.label.1 r.label.2))) (Y (ends h.1 h.2) + η)
        (Y (ends r.label.1 r.label.2) - η) (C ∩ strip r.label.1 '' stripSquare)
        (toMatching (D r.label.1)) 0 ∧
      HasBodyTangles l ∧ HasBodyTangles r

/-- In the strip of the edge of the roots the set is the diagram bent into a cup. -/
def HasRootTangle (L R : EdgeTree nE g) : Prop :=
  ∃ M : PlanarMatching 0 (σ L.label.1 + σ L.label.1),
    IsPlanarTangle Fin.elim0
      (Fin.append (cableRow (σ L.label.1) (X (ends L.label.1 L.label.2)))
        (cableRow (σ L.label.1) (X (ends R.label.1 R.label.2))))
      (-(19 / 10)) (Y (ends L.label.1 L.label.2) - η)
      (C ∩ strip L.label.1 '' stripSquare) M 0 ∧
    ∀ z, M.partner (inr (bentPoint z)) = inr (bentPoint ((D L.label.1).1 z))

variable {K : Type*} [Field K] (δ : K)

/-- A stack as a product, the upper tangle on the left. -/
theorem stableOf_comp_diagram {n m k : ℕ} (M : PlanarMatching n m) (N : PlanarMatching m k)
    (c₁ c₂ : ℕ) :
    δ ^ (c₁ + c₂ + loopCount M N) • TL.stableOf (TL.diagram δ (M.comp N)) =
      (δ ^ c₂ • TL.stableOf (TL.diagram δ N)) * (δ ^ c₁ • TL.stableOf (TL.diagram δ M)) := by
  rw [smul_mul_smul_comm, TL.stableOf_mul, TL.diagram_comp, map_smul, smul_smul, ← pow_add,
    ← pow_add, add_comm c₁ c₂]

/-- Tangles side by side as a product. -/
theorem stableOf_tensor_diagram {a n b k : ℕ} (M : PlanarMatching a n) (N : PlanarMatching b k) :
    TL.stableOf (TL.diagram δ (M.tensor N)) =
      TL.stableOf (TL.diagram δ M) * (TL.stableStrands δ).sh a (TL.stableOf (TL.diagram δ N)) := by
  have h : TL.stableOf (TL.tensorHom δ (TL.diagram δ M) (𝟙 (TLCat.of δ k))) =
      TL.stableOf (TL.diagram δ M) := by
    rw [← TL.stableOf_padRight (k := k) rfl rfl (TL.diagram δ M), TL.padRight_apply,
      TL.castHom_rfl]
  rw [TL.sh_stableOf, ← h, TL.stableOf_mul, TL.tensorHom_comp, Category.id_comp, Category.comp_id,
    TL.tensorHom_diagram]

variable {ends loop σ X Y η τ strip disc D C}

theorem root_mem_column : ∀ {T : EdgeTree nE g} {k : ℕ},
    DrawnTree ends loop X Y η τ strip T k → 1 ≤ T.leaves.length ∧
      3 * (k : ℝ) + 3 ≤ X (ends T.label.1 T.label.2) ∧
        X (ends T.label.1 T.label.2) ≤ 3 * (k : ℝ) + 3 * T.leaves.length
  | .leaf h i, k, hT => by
    simp only [EdgeTree.label, EdgeTree.leaves, List.length_singleton, Nat.cast_one, hT.1]
    exact ⟨le_rfl, by linarith, by linarith⟩
  | .node h l r, k, hT => by
    obtain ⟨hX, -, -, hl, hr⟩ := hT
    have h1 : (1 : ℝ) ≤ l.leaves.length := by exact_mod_cast (root_mem_column hl).1
    have h2 : (1 : ℝ) ≤ r.leaves.length := by exact_mod_cast (root_mem_column hr).1
    simp only [EdgeTree.label, EdgeTree.leaves, List.length_append, Nat.cast_add, hX]
    exact ⟨by have := (root_mem_column hl).1; omega, by linarith, by linarith⟩

theorem bodyCells_subset (hη : 0 < η) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (hdisc : ∀ v, ∀ q ∈ disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η)) :
    ∀ {T : EdgeTree nE g} {k : ℕ}, DrawnTree ends loop X Y η τ strip T k →
      Y (ends T.label.1 T.label.2) + η < -(101 / 100) ∧
      ∀ q ∈ bodyCells ends loop τ strip disc T, q ∈ treeColumn k T.leaves.length ∧
        q.2 ∈ Icc (Y (ends T.label.1 T.label.2) - η) (-(101 / 100))
  | .leaf h i, k, hT => by
    obtain ⟨hX, hY, -, hlegs, -⟩ := hT
    simp only [EdgeTree.label, EdgeTree.leaves, List.length_singleton]
    refine ⟨hY, fun q hq => ?_⟩
    rcases hq with hq | hq
    · obtain ⟨h1, h2, h3⟩ := hdisc _ q hq
      rw [hX, abs_le] at h1
      refine ⟨?_, h2, by linarith⟩
      simp only [treeColumn, mem_ofPred_eq, Nat.cast_one]
      constructor <;> linarith [h1.1, h1.2]
    · obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ : ∃ p, (p ∈ stripSquare ∧ (p.1 ≤ τ ∨ 1 - τ ≤ p.1)) ∧
          strip (loop i) p = q := by
        rcases hq with ⟨p, ⟨⟨h0, h1⟩, hs⟩, rfl⟩ | ⟨p, ⟨⟨h0, h1⟩, hs⟩, rfl⟩
        · exact ⟨p, ⟨⟨⟨h0, by linarith [hτ.2]⟩, hs⟩, .inl h1⟩, rfl⟩
        · exact ⟨p, ⟨⟨⟨by linarith [hτ.2], h1⟩, hs⟩, .inr h0⟩, rfl⟩
      obtain ⟨hc, ⟨h1, h2⟩, -⟩ := hlegs p hp hp'
      exact ⟨hc, by linarith, h2⟩
  | .node h l r, k, hT => by
    obtain ⟨hX, ⟨hyl, -, hsl⟩, ⟨hyr, -, hsr⟩, hl, hr⟩ := hT
    obtain ⟨hl1, hl2⟩ := bodyCells_subset hη hτ hdisc hl
    obtain ⟨hr1, hr2⟩ := bodyCells_subset hη hτ hdisc hr
    have hn : (1 : ℝ) ≤ l.leaves.length ∧ (1 : ℝ) ≤ r.leaves.length :=
      ⟨by exact_mod_cast (root_mem_column hl).1, by exact_mod_cast (root_mem_column hr).1⟩
    simp only [EdgeTree.label, EdgeTree.leaves, List.length_append]
    refine ⟨by linarith, fun q hq => ?_⟩
    have key : ∀ {k' n : ℕ}, q ∈ treeColumn k' n → k ≤ k' →
        k' + n ≤ k + (l.leaves.length + r.leaves.length) →
        q ∈ treeColumn k (l.leaves.length + r.leaves.length) := by
      intro k' n ⟨h1, h2⟩ h3 h4
      have h3' : (k : ℝ) ≤ k' := by exact_mod_cast h3
      have h4' : (k' : ℝ) + n ≤ k + ((l.leaves.length + r.leaves.length : ℕ) : ℝ) := by
        exact_mod_cast h4
      exact ⟨by linarith, by linarith⟩
    rcases hq with hq | (hq | hq) | (hq | hq)
    · obtain ⟨h1, h2, h3⟩ := hdisc _ q hq
      rw [hX, abs_le] at h1
      refine ⟨?_, h2, by linarith⟩
      simp only [treeColumn, mem_ofPred_eq, Nat.cast_add]
      constructor <;> linarith [h1.1, h1.2]
    · obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨h1, ⟨h2, h3⟩, -⟩ := hsl p hp
      exact ⟨key h1 le_rfl (by omega), by linarith, by linarith⟩
    · obtain ⟨h1, h2, h3⟩ := hl2 q hq
      exact ⟨key h1 le_rfl (by omega), by linarith, h3⟩
    · obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨h1, ⟨h2, h3⟩, -⟩ := hsr p hp
      exact ⟨key h1 (by omega) (by omega), by linarith, by linarith⟩
    · obtain ⟨h1, h2, h3⟩ := hr2 q hq
      exact ⟨key h1 (by omega) (by omega), by linarith, h3⟩

/-- **The part of a tree.**  Above the lower window of its root vertex and below the cut the set is
a tangle into the legs that gives the stable tangle of the part of the tree above its root
edge. -/
theorem exists_body_tangle (hη : 0 < η) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
    (hdisc : ∀ v, ∀ q ∈ disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η)) :
    ∀ {T : EdgeTree nE g} {k : ℕ}, DrawnTree ends loop X Y η τ strip T k →
      HasBodyTangles ends loop σ X Y η τ strip disc D C T →
      ∃ (M : PlanarMatching (σ T.label.1) (legCount loop σ T)) (c : ℕ),
        IsPlanarTangle (cableRow (σ T.label.1) (X (ends T.label.1 T.label.2))) (legRow loop σ T k)
          (Y (ends T.label.1 T.label.2) - η) (-(101 / 100))
          (C ∩ bodyCells ends loop τ strip disc T) M c ∧
        δ ^ c • TL.stableOf (TL.diagram δ M) = EdgeTree.body δ loop σ D T
  | .leaf h i, k, hT, ht => by
    obtain ⟨hX, hY, -, hlegs, -⟩ := hT
    obtain ⟨⟨M, hM, hlow, htop⟩, hl, hr⟩ := ht
    set v := ends h.1 h.2
    have hdis : Disjoint (C ∩ leftLegCell τ strip (loop i))
        (C ∩ rightLegCell τ strip (loop i)) := by
      refine Disjoint.mono inter_subset_right inter_subset_right (Set.disjoint_left.2 ?_)
      rintro q ⟨p, ⟨⟨h0, h1⟩, hs⟩, rfl⟩ ⟨p', ⟨⟨h0', h1'⟩, hs'⟩, e⟩
      have hp := (hlegs p ⟨⟨h0, by linarith [hτ.2]⟩, hs⟩ (.inl h1)).2.2.1 h1
      have hp' := (hlegs p' ⟨⟨by linarith [hτ.2], h1'⟩, hs'⟩ (.inr h0')).2.2.2.1 h0'
      rw [e] at hp'
      exact lt_irrefl _ (hp.trans hp')
    have hup := hl.tensor hr hdis
    have hinj : Function.Injective (Fin.append (cableRow (σ (loop i)) (X v - 9 / 8))
        (cableRow (σ (loop i)) (X v + 9 / 8))) :=
      (strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _) fun p q => by
        obtain ⟨-, h1⟩ := cableRow_mem (X v - 9 / 8) p
        obtain ⟨h2, -⟩ := cableRow_mem (X v + 9 / 8) q
        linarith).injective
    have hall := hM.stack (by linarith) hY hinj hup
    refine ⟨M.comp ((toMatching (D (loop i))).tensor (PlanarMatching.id _)),
      0 + (0 + 0) + loopCount M ((toMatching (D (loop i))).tensor (PlanarMatching.id _)),
      ?_, ?_⟩
    · rw [show C ∩ bodyCells ends loop τ strip disc (.leaf h i) = C ∩ disc v ∪
          (C ∩ leftLegCell τ strip (loop i) ∪ C ∩ rightLegCell τ strip (loop i)) by
        simp only [bodyCells, inter_union_distrib_left]; rfl]
      simp only [EdgeTree.label, legRow]
      rw [← hX]
      exact hall
    · refine (stableOf_comp_diagram δ M _ 0 (0 + 0)).trans ?_
      simp only [Nat.add_zero, pow_zero, one_smul, stableOf_tensor_diagram,
        EdgeTree.stableOf_diagram_eq_forkState M hlow htop, TL.diagram_id, TL.stableOf_id,
        map_one, mul_one, EdgeTree.body, EdgeTree.edgeState]
  | .node h l r, k, hT, ht => by
    obtain ⟨⟨M, hM, hlow, htop⟩, hsl, hsr, htl, htr⟩ := ht
    obtain ⟨hX, ⟨hyl, -, hbl⟩, ⟨hyr, -, hbr⟩, hdl, hdr⟩ := hT
    set v := ends h.1 h.2
    obtain ⟨Ml, cl, hl, el⟩ := exists_body_tangle hη hτ hdisc hdl htl
    obtain ⟨Mr, cr, hr, er⟩ := exists_body_tangle hη hτ hdisc hdr htr
    obtain ⟨hl1, hl2⟩ := bodyCells_subset hη hτ hdisc hdl
    obtain ⟨hr1, hr2⟩ := bodyCells_subset hη hτ hdisc hdr
    have hL := hsl.stack hyl (by linarith) (strictMono_cableRow _ _).injective hl
    have hR := hsr.stack hyr (by linarith) (strictMono_cableRow _ _).injective hr
    have hdis : Disjoint
        (C ∩ strip l.label.1 '' stripSquare ∪ C ∩ bodyCells ends loop τ strip disc l)
        (C ∩ strip r.label.1 '' stripSquare ∪ C ∩ bodyCells ends loop τ strip disc r) := by
      refine Set.disjoint_left.2 fun q hq hq' => ?_
      have h1 : q ∈ treeColumn k l.leaves.length := by
        rcases hq with ⟨-, p, hp, rfl⟩ | ⟨-, hq⟩
        exacts [(hbl p hp).1, (hl2 q hq).1]
      have h2 : q ∈ treeColumn (k + l.leaves.length) r.leaves.length := by
        rcases hq' with ⟨-, p, hp, rfl⟩ | ⟨-, hq'⟩
        exacts [(hbr p hp).1, (hr2 q hq').1]
      have h1' := h1.2
      have h2' := h2.1
      push_cast at h2'
      linarith
    have hup := hL.tensor hR hdis
    have hinj : Function.Injective (Fin.append (cableRow (σ l.label.1) (X v - 9 / 8))
        (cableRow (σ r.label.1) (X v + 9 / 8))) :=
      (strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _) fun p q => by
        obtain ⟨-, h1⟩ := cableRow_mem (X v - 9 / 8) p
        obtain ⟨h2, -⟩ := cableRow_mem (X v + 9 / 8) q
        linarith).injective
    have hall := hM.stack (by linarith) (by linarith) hinj hup
    refine ⟨M.comp (((toMatching (D l.label.1)).comp Ml).tensor
        ((toMatching (D r.label.1)).comp Mr)),
      0 + ((0 + cl + loopCount (toMatching (D l.label.1)) Ml) +
          (0 + cr + loopCount (toMatching (D r.label.1)) Mr)) +
        loopCount M (((toMatching (D l.label.1)).comp Ml).tensor
          ((toMatching (D r.label.1)).comp Mr)), ?_, ?_⟩
    · rw [show C ∩ bodyCells ends loop τ strip disc (.node h l r) = C ∩ disc v ∪
          (C ∩ strip l.label.1 '' stripSquare ∪ C ∩ bodyCells ends loop τ strip disc l ∪
            (C ∩ strip r.label.1 '' stripSquare ∪ C ∩ bodyCells ends loop τ strip disc r)) by
        simp only [bodyCells, inter_union_distrib_left]; rfl]
      exact hall
    · refine (stableOf_comp_diagram δ M _ 0 _).trans ?_
      rw [stableOf_tensor_diagram, pow_zero, one_smul,
        EdgeTree.stableOf_diagram_eq_forkState M hlow htop, pow_add, ← smul_mul_smul_comm,
        ← map_smul ((TL.stableStrands δ).sh (σ l.label.1)), stableOf_comp_diagram, stableOf_comp_diagram, el, er]
      simp only [pow_zero, one_smul]
      rfl

/-- The bent diagram as a product. -/
theorem stableOf_bend_reflect {n : ℕ} (E : PlanarMatching n n) :
    TL.stableOf (TL.diagram δ E.bend.reflect) =
      TL.stableOf (TL.diagram δ E.reflect) * (TL.stableStrands δ).arcCup n := by
  have h0 : loopCount (nestedCup n) ((E.tensor (PlanarMatching.id n)).reflect) = 0 := by
    have h := PlanarMatching.loopCount_tensor_id_nestedCap E
    rw [← PlanarMatching.loopCount_reflect, PlanarMatching.nestedCap,
      PlanarMatching.reflect_reflect] at h
    exact h
  rw [PlanarMatching.bend, PlanarMatching.reflect_comp, PlanarMatching.nestedCap,
    PlanarMatching.reflect_reflect, PlanarMatching.reflect_tensor, PlanarMatching.reflect_id,
    TL.arcCup_stableStrands]
  rw [PlanarMatching.reflect_tensor, PlanarMatching.reflect_id] at h0
  have h := stableOf_comp_diagram δ (nestedCup n) (E.reflect.tensor (PlanarMatching.id n)) 0 0
  simp only [zero_add, h0, pow_zero, one_smul] at h
  rw [h, stableOf_tensor_diagram, TL.diagram_id, TL.stableOf_id, map_one, mul_one]

/-- **The tangle below the cut** of a set with the tangles of the diagrams in the cells of a drawn
tree: its matching and circles give the state of the tree. -/
theorem exists_low_tangle {L R : EdgeTree nE g}
    (h : IsTreeDrawing ends loop X Y η τ strip disc L R) (hLR : R.label.1 = L.label.1)
    {π : Fin g → Fin g} (hπ : L.leaves ++ R.leaves = List.ofFn π) {a : Fin g → ℕ}
    (ha : ∀ t, a t = σ (loop (π t)))
    (hL : HasBodyTangles ends loop σ X Y η τ strip disc D C L)
    (hR : HasBodyTangles ends loop σ X Y η τ strip disc D C R)
    (hroot : HasRootTangle ends σ X Y η strip D C L R) :
    ∃ (M : PlanarMatching 0 (petalSize a)) (c : ℕ),
      IsPlanarTangle Fin.elim0 (petalLegRow a) (-(19 / 10)) (-(101 / 100))
        (C ∩ (strip L.label.1 '' stripSquare ∪ (bodyCells ends loop τ strip disc L ∪
          bodyCells ends loop τ strip disc R))) M c ∧
      δ ^ c • TL.stableOf (TL.diagram δ M) = EdgeTree.rootState δ loop σ D L R := by
  have hη := h.height_pos
  have hdisc : ∀ v, ∀ q ∈ disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η) :=
    fun v q hq => ⟨(h.disc_mem v q hq).1, (h.disc_mem v q hq).2.1⟩
  obtain ⟨hL1, hL2⟩ := bodyCells_subset hη h.part_mem hdisc h.left
  obtain ⟨hR1, hR2⟩ := bodyCells_subset hη h.part_mem hdisc h.right
  obtain ⟨ML, cL, hbL, eL⟩ := exists_body_tangle δ hη h.part_mem hdisc h.left hL
  have hbody := exists_body_tangle δ hη h.part_mem hdisc h.right hR
  rw [← h.root_level] at hbody
  rw [hLR] at hbody
  obtain ⟨MR, cR, hbR, eR⟩ := hbody
  unfold HasRootTangle at hroot
  rw [hLR] at hroot
  obtain ⟨M₀, h₀, e₀⟩ := hroot
  have hY₀ : -(19 / 10) < Y (ends L.label.1 L.label.2) - η := by
    obtain ⟨-, h1, h2, -⟩ := h.root_mem (0, 0)
      ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    linarith
  have hdis : Disjoint (C ∩ bodyCells ends loop τ strip disc L)
      (C ∩ bodyCells ends loop τ strip disc R) := by
    refine Disjoint.mono inter_subset_right inter_subset_right (Set.disjoint_left.2 ?_)
    intro q hq hq'
    have h1 := (hL2 q hq).1.2
    have h2 := (hR2 q hq').1.1
    push_cast at h1
    linarith
  have hup := hbL.tensor hbR hdis
  have hinj : Function.Injective (Fin.append
      (cableRow (σ L.label.1) (X (ends L.label.1 L.label.2)))
      (cableRow (σ L.label.1) (X (ends L.label.1 R.label.2)))) := by
    refine (strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _)
      fun p q => ?_).injective
    have h1 := (root_mem_column h.left).2.2
    have h2 := (root_mem_column h.right).2.1
    rw [hLR] at h2
    obtain ⟨-, h3⟩ := cableRow_mem (X (ends L.label.1 L.label.2)) p
    obtain ⟨h4, -⟩ := cableRow_mem (X (ends L.label.1 R.label.2)) q
    simp only [Nat.cast_zero, mul_zero, zero_add] at h1
    linarith
  have hall := h₀.stack hY₀ (by linarith) hinj hup
  have hM₀ : M₀ = (toMatching (D L.label.1)).bend.reflect := by
    refine PlanarMatching.ext (funext fun z => ?_)
    rcases z with i | r
    · exact i.elim0
    obtain ⟨z, rfl⟩ := PlanarMatching.bentPoint_surjective r
    rw [e₀, PlanarMatching.reflect_partner, Sum.swap_inr, PlanarMatching.bend_partner,
      TemperleyLiebB.Diagram.toMatching_partner, Sum.swap_inl]
  -- the rows agree
  have hrow : StrictMono (Fin.append (legRow loop σ L 0) (legRow loop σ R L.leaves.length)) :=
    strictMono_append (strictMono_legRow _ _ _ _) (strictMono_legRow _ _ _ _) fun p q => by
      obtain ⟨-, h1⟩ := legRow_mem loop σ L 0 p
      obtain ⟨h2, -⟩ := legRow_mem loop σ R L.leaves.length q
      push_cast at h1
      linarith
  have hrange := range_append_legRow loop σ hπ ha
  have hN : legCount loop σ L + legCount loop σ R = petalSize a := by
    have := congrArg Nat.card (congrArg (fun s : Set ℝ => (s : Type)) hrange)
    rwa [Nat.card_range_of_injective hrow.injective,
      Nat.card_range_of_injective (strictMono_petalLegRow a).injective, Nat.card_fin,
      Nat.card_fin] at this
  have heq : (fun r => Fin.append (legRow loop σ L 0) (legRow loop σ R L.leaves.length)
      (Fin.cast hN.symm r)) = petalLegRow a := by
    refine (StrictMono.range_inj (show StrictMono fun r => _ from fun p q hpq =>
      hrow (show Fin.cast hN.symm p < Fin.cast hN.symm q from hpq))
      (strictMono_petalLegRow a)).1 ?_
    rw [← hrange]
    exact (finCongr hN.symm).surjective.range_comp _
  refine ⟨(M₀.comp (ML.tensor MR)).cast rfl hN, 0 + (cL + cR) + loopCount M₀ (ML.tensor MR),
    ?_, ?_⟩
  · have := hall.cast rfl hN
    simp only [comp_def, heq] at this
    rwa [inter_union_distrib_left, inter_union_distrib_left]
  · rw [← TL.castHom_diagram, TL.stableOf_castHom, stableOf_comp_diagram, pow_zero, one_smul,
      stableOf_tensor_diagram, pow_add, ← smul_mul_smul_comm,
      ← map_smul ((TL.stableStrands δ).sh (σ L.label.1)), eL, eR, hM₀,
      stableOf_bend_reflect, EdgeTree.rootState, mul_assoc, mul_assoc]
    simp only [mul_assoc]

end Canon.BHMVPlanar

end

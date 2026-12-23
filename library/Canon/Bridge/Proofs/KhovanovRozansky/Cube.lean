import Canon.Bridge.Proofs.KhovanovRozansky.KoszulCoordinates
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeCoordinates

/-!
# The cube of two-term complexes in Koszul coordinates

The tensor product of `c` complexes of two terms, each term a Koszul factorization of two rows,
and of Koszul factorizations of one row in degree zero is split over the vertices of the cube
`Fin c → Bool`. The summand of a vertex has the rows of the chosen terms, two for each complex in
the order of the complexes, followed by the rows of the other factors; on an edge the matrix of
the differential acts on the two rows of the complex of that direction and carries the sign of
the degrees before it.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open _root_.KhovanovRozansky.complex (Piece)
open scoped TensorProduct
open Canon.LinkHomology.KhovanovRozansky (koszulDifferential)

namespace Canon.Bridge.KhovanovRozansky

/-! ### Rows in blocks of two -/

section Rows

variable {c m : ℕ}

/-- The row `t` of the block `i`. -/
def blockRow (i : Fin c) (t : Fin 2) : Fin (c * 2 + m) :=
  Fin.castAdd m (finProdFinEquiv (i, t))

/-- A family on the rows from one on each block and one on the last rows. -/
def blockVec {α : Type*} (A : Fin c → Fin 2 → α) (a₀ : Fin m → α) : Fin (c * 2 + m) → α :=
  Fin.append (fun r => A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) a₀

/-- The rows of the block `i` in a set. -/
def blockPart (i : Fin c) (S : Finset (Fin (c * 2 + m))) : Finset (Fin 2) :=
  Finset.univ.filter fun t => blockRow i t ∈ S

/-- A set of rows with its rows of the block `i` replaced by `T`. -/
def blockReplace (i : Fin c) (S : Finset (Fin (c * 2 + m))) (T : Finset (Fin 2)) :
    Finset (Fin (c * 2 + m)) :=
  (S \ Finset.univ.image (blockRow i)) ∪ T.image (blockRow i)

@[simp]
theorem blockVec_blockRow {α : Type*} (A : Fin c → Fin 2 → α) (a₀ : Fin m → α) (i : Fin c)
    (t : Fin 2) : blockVec A a₀ (blockRow i t) = A i t := by
  rw [blockVec, blockRow, Fin.append_left, Equiv.symm_apply_apply]

@[simp]
theorem blockVec_natAdd {α : Type*} (A : Fin c → Fin 2 → α) (a₀ : Fin m → α) (q : Fin m) :
    blockVec A a₀ (Fin.natAdd (c * 2) q) = a₀ q := by
  simp [blockVec]

@[simp]
theorem blockRow_inj {i j : Fin c} {t u : Fin 2} :
    (blockRow i t : Fin (c * 2 + m)) = blockRow j u ↔ i = j ∧ t = u := by
  simp [blockRow]

/-- A function of the values of a family on the rows. -/
theorem apply_blockVec {α β : Type*} (φ : α → β) {A : Fin c → Fin 2 → α} {a₀ : Fin m → α}
    {A' : Fin c → Fin 2 → β} {a₀' : Fin m → β} (h : ∀ i t, φ (A i t) = A' i t)
    (h₀ : ∀ q, φ (a₀ q) = a₀' q) (r : Fin (c * 2 + m)) :
    φ (blockVec A a₀ r) = blockVec A' a₀' r := by
  induction r using Fin.addCases <;> simp [blockVec, h, h₀]

theorem natAdd_ne_blockRow (q : Fin m) (i : Fin c) (t : Fin 2) :
    Fin.natAdd (c * 2) q ≠ blockRow i t := fun h => by
  have := (finProdFinEquiv (i, t)).isLt
  simp [blockRow, Fin.ext_iff] at h
  omega

/-- Every row is in a block or one of the last. -/
theorem row_cases (r : Fin (c * 2 + m)) :
    (∃ i t, r = blockRow i t) ∨ ∃ q, r = Fin.natAdd (c * 2) q := by
  induction r using Fin.addCases with
  | left x =>
    exact Or.inl ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2,
      (congrArg (Fin.castAdd m) (finProdFinEquiv.apply_symm_apply x)).symm⟩
  | right q => exact Or.inr ⟨q, rfl⟩

theorem mem_blockPart {i : Fin c} {S : Finset (Fin (c * 2 + m))} {t : Fin 2} :
    t ∈ blockPart i S ↔ blockRow i t ∈ S := by
  simp [blockPart]

@[simp]
theorem blockRow_mem_blockReplace {i j : Fin c} {S : Finset (Fin (c * 2 + m))}
    {T : Finset (Fin 2)} {t : Fin 2} :
    blockRow j t ∈ blockReplace i S T ↔ if j = i then t ∈ T else blockRow j t ∈ S := by
  by_cases h : j = i
  · subst h
    simp [blockReplace]
  · simp [blockReplace, h, Ne.symm h]

@[simp]
theorem natAdd_mem_blockReplace {i : Fin c} {S : Finset (Fin (c * 2 + m))} {T : Finset (Fin 2)}
    {q : Fin m} : Fin.natAdd (c * 2) q ∈ blockReplace i S T ↔ Fin.natAdd (c * 2) q ∈ S := by
  simp [blockReplace, (natAdd_ne_blockRow _ _ _).symm]

/-- Replacing the rows of a block by a set of the same parity keeps the parity. -/
theorem card_blockReplace {i : Fin c} {S : Finset (Fin (c * 2 + m))} {T : Finset (Fin 2)}
    (h : (T.card : ZMod 2) = (blockPart i S).card) :
    ((blockReplace i S T).card : ZMod 2) = S.card := by
  have hd : ∀ U : Finset (Fin 2),
      Disjoint (S \ Finset.univ.image (blockRow i)) (U.image (blockRow i)) := fun U =>
    Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx'
      simp at hx
  have hS : S = blockReplace i S (blockPart i S) := by
    ext r
    obtain ⟨j, t, rfl⟩ | ⟨q, rfl⟩ := row_cases r
    · by_cases e : j = i
      · subst e
        simp [mem_blockPart]
      · simp [e]
    · simp
  have hinj : Function.Injective (blockRow i : Fin 2 → Fin (c * 2 + m)) :=
    fun t u e => (blockRow_inj.1 e).2
  conv_rhs => rw [hS]
  rw [blockReplace, blockReplace, Finset.card_union_of_disjoint (hd T),
    Finset.card_union_of_disjoint (hd _), Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj, Nat.cast_add, Nat.cast_add, h]

theorem succ_rows (c m : ℕ) : (c + 1) * 2 + m = 2 + (c * 2 + m) := by
  omega

/-- A set of rows of `c + 1` blocks as one of the first block and the others. -/
abbrev splitRows (S : Finset (Fin ((c + 1) * 2 + m))) : Finset (Fin (2 + (c * 2 + m))) :=
  S.map (Fin.castOrderIso (succ_rows c m)).toEquiv.toEmbedding

theorem cast_blockRow_zero (t : Fin 2) :
    Fin.cast (succ_rows c m) (blockRow 0 t) = Fin.castAdd (c * 2 + m) t :=
  Fin.ext (by simp [blockRow])

theorem cast_blockRow_succ (j : Fin c) (t : Fin 2) :
    Fin.cast (succ_rows c m) (blockRow j.succ t) = Fin.natAdd 2 (blockRow j t) :=
  Fin.ext (by
    simp [blockRow]
    ring)

theorem cast_natAdd_rows (q : Fin m) :
    Fin.cast (succ_rows c m) (Fin.natAdd ((c + 1) * 2) q) =
      Fin.natAdd 2 (Fin.natAdd (c * 2) q) :=
  Fin.ext (by
    simp
    ring)

theorem cast_mem_splitRows {S : Finset (Fin ((c + 1) * 2 + m))} {r : Fin ((c + 1) * 2 + m)} :
    Fin.cast (succ_rows c m) r ∈ splitRows S ↔ r ∈ S :=
  Finset.mem_map' _

theorem append_blockVec {α : Type*} (A : Fin (c + 1) → Fin 2 → α) (a₀ : Fin m → α) :
    Fin.append (A 0) (blockVec (fun i => A i.succ) a₀) ∘ Fin.cast (succ_rows c m) =
      blockVec A a₀ := by
  funext r
  obtain ⟨j, t, rfl⟩ | ⟨q, rfl⟩ := row_cases r
  · induction j using Fin.cases with
    | zero => simp [cast_blockRow_zero]
    | succ j => simp [cast_blockRow_succ]
  · simp [cast_natAdd_rows]

theorem leftPart_splitRows (S : Finset (Fin ((c + 1) * 2 + m))) :
    leftPart (splitRows S) = blockPart 0 S := by
  ext t
  rw [mem_blockPart, ← cast_mem_splitRows (r := blockRow 0 t), cast_blockRow_zero]
  simp [leftPart]

theorem blockPart_rightPart_splitRows (S : Finset (Fin ((c + 1) * 2 + m))) (j : Fin c) :
    blockPart j (rightPart (splitRows S)) = blockPart j.succ S := by
  ext t
  rw [mem_blockPart, mem_blockPart, ← cast_mem_splitRows (r := blockRow j.succ t),
    cast_blockRow_succ]
  simp [rightPart]

theorem splitRows_blockReplace_zero (S : Finset (Fin ((c + 1) * 2 + m))) (T : Finset (Fin 2)) :
    splitRows (blockReplace 0 S T) = joinParts T (rightPart (splitRows S)) := by
  ext r
  obtain ⟨r, rfl⟩ : ∃ r', r = Fin.cast (succ_rows c m) r' :=
    ⟨Fin.cast (succ_rows c m).symm r, Fin.ext rfl⟩
  obtain ⟨j, t, rfl⟩ | ⟨q, rfl⟩ := row_cases r
  · rw [cast_mem_splitRows]
    induction j using Fin.cases with
    | zero => simp [cast_blockRow_zero, castAdd_mem_joinParts]
    | succ j =>
      rw [cast_blockRow_succ, natAdd_mem_joinParts, blockRow_mem_blockReplace,
        if_neg (Fin.succ_ne_zero j), ← cast_mem_splitRows (r := blockRow j.succ t),
        cast_blockRow_succ]
      simp [rightPart]
  · rw [cast_mem_splitRows, natAdd_mem_blockReplace, cast_natAdd_rows, natAdd_mem_joinParts,
      ← cast_mem_splitRows (r := Fin.natAdd _ q), cast_natAdd_rows]
    simp [rightPart]

theorem splitRows_blockReplace_succ (S : Finset (Fin ((c + 1) * 2 + m))) (j : Fin c)
    (T : Finset (Fin 2)) :
    splitRows (blockReplace j.succ S T) =
      joinParts (blockPart 0 S) (blockReplace j (rightPart (splitRows S)) T) := by
  ext r
  obtain ⟨r, rfl⟩ : ∃ r', r = Fin.cast (succ_rows c m) r' :=
    ⟨Fin.cast (succ_rows c m).symm r, Fin.ext rfl⟩
  obtain ⟨i, t, rfl⟩ | ⟨q, rfl⟩ := row_cases r
  · rw [cast_mem_splitRows]
    induction i using Fin.cases with
    | zero =>
      rw [cast_blockRow_zero, castAdd_mem_joinParts, blockRow_mem_blockReplace,
        if_neg (Fin.succ_ne_zero j).symm, mem_blockPart]
    | succ i =>
      rw [cast_blockRow_succ, natAdd_mem_joinParts, blockRow_mem_blockReplace,
        blockRow_mem_blockReplace, ← cast_mem_splitRows (r := blockRow i.succ t),
        cast_blockRow_succ]
      simp [rightPart]
  · rw [cast_mem_splitRows, natAdd_mem_blockReplace, cast_natAdd_rows, natAdd_mem_joinParts,
      natAdd_mem_blockReplace, ← cast_mem_splitRows (r := Fin.natAdd _ q), cast_natAdd_rows]
    simp [rightPart]

end Rows

/-! ### The cube -/

variable {ι : Type} {n : ℕ}

namespace KoszulCoord

variable {p : MvPolynomial ι ℚ} {M : GradedFactorization ι n p} {N : ℕ}
  {a b a' b' : Fin N → MvPolynomial ι ℚ} {c c' : Fin N → ℤ} {s s' : ℤ}

/-- Coordinates for rows and a shift equal to the given ones. -/
def congr (C : KoszulCoord M a b c s) (ha : a = a') (hb : b = b') (hc : c = c') (hs : s = s') :
    KoszulCoord M a' b' c' s' := by
  subst ha hb hc hs
  exact C

@[simp]
theorem toLin_congr (C : KoszulCoord M a b c s) (ha : a = a') (hb : b = b') (hc : c = c')
    (hs : s = s') (x : M.carrier) : (C.congr ha hb hc hs).toLin x = C.toLin x := by
  subst ha hb hc hs
  rfl

/-- Coordinates on the polynomial ring in even parity and degree zero: no row. -/
def unit (a b : Fin 0 → MvPolynomial ι ℚ) (c : Fin 0 → ℤ) :
    KoszulCoord (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0) a b c
      0 where
  gen := ⟨fun _ => ∅, fun _ => (), fun _ => rfl, fun S => by
    ext i
    exact i.elim0⟩
  twist _ := 0
  parity_eq _ := rfl
  deg_eq _ := rfl
  d_eq x := by
    funext S
    refine (congrFun (map_zero _) S).trans ?_
    obtain rfl : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [koszulDifferential]

end KoszulCoord

/-- The tensor product of factorizations of one row in degree zero has their rows. -/
theorem exists_splitting_singles :
    ∀ (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
      (a₀ b₀ : Fin T₀.length → MvPolynomial ι ℚ) (c₀ : Fin T₀.length → ℤ),
      (∀ q, Nonempty (KoszulCoord (T₀.get q).2 (fun _ : Fin 1 => a₀ q) (fun _ => b₀ q)
        (fun _ => c₀ q) 0)) →
      ∃ S : Splitting (Piece.tensorList (T₀.map fun q => Piece.ofFactorization q.2)).2
          (Fin 0 → Bool),
        (∀ t, S.deg t = 0) ∧ ∀ t, Nonempty (KoszulCoord (S.obj t) a₀ b₀ c₀ 0)
  | [], a₀, b₀, c₀, _ =>
    ⟨(Splitting.single _ 0).reindex zeroEquiv, fun _ => rfl,
      fun _ => ⟨KoszulCoord.unit a₀ b₀ c₀⟩⟩
  | [q], a₀, b₀, c₀, h => by
    refine ⟨(Splitting.single q.2 0).reindex zeroEquiv, fun _ => rfl, fun _ => ?_⟩
    obtain ⟨R⟩ := h 0
    exact ⟨R.congr (funext fun r => congrArg a₀ (Subsingleton.elim (α := Fin 1) _ r))
      (funext fun r => congrArg b₀ (Subsingleton.elim (α := Fin 1) _ r))
      (funext fun r => congrArg c₀ (Subsingleton.elim (α := Fin 1) _ r)) rfl⟩
  | q :: q' :: T, a₀, b₀, c₀, h => by
    obtain ⟨S', hdeg, hobj⟩ := exists_splitting_singles (q' :: T) (Fin.tail a₀) (Fin.tail b₀)
      (Fin.tail c₀) fun i => h i.succ
    refine ⟨((Splitting.single q.2 0).tensor S').reindex unitConsEquiv, fun t => ?_,
      fun t => ?_⟩
    · show (0 : ℤ) + S'.deg t = 0
      rw [hdeg, add_zero]
    · obtain ⟨R⟩ := h 0
      obtain ⟨C⟩ := hobj t
      have hk : T.length + 2 = 1 + (T.length + 1) := by omega
      have key : ∀ {α : Type} (v : Fin (T.length + 2) → α),
          Fin.append (fun _ : Fin 1 => v 0) (Fin.tail v) ∘ Fin.cast hk = v := by
        intro α v
        funext r
        induction r using Fin.cases with
        | zero =>
          rw [Function.comp_apply,
            show Fin.cast hk 0 = Fin.castAdd (T.length + 1) 0 from Fin.ext rfl, Fin.append_left]
        | succ r =>
          rw [Function.comp_apply,
            show Fin.cast hk r.succ = Fin.natAdd 1 r from Fin.ext (by simp; omega),
            Fin.append_right]
          rfl
      exact ⟨((R.tensor C).cast hk).congr (key a₀) (key b₀) (key c₀) (zero_add 0)⟩

/-- The tensor product of `c` complexes of two terms of two rows and of factorizations of one row
is split over the cube, in the coordinates of the rows in blocks. -/
theorem exists_splitting_cube_of_list (T₀ : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
    (a₀ b₀ : Fin T₀.length → MvPolynomial ι ℚ) (c₀ : Fin T₀.length → ℤ)
    (h₀ : ∀ q, Nonempty (KoszulCoord (T₀.get q).2 (fun _ : Fin 1 => a₀ q) (fun _ => b₀ q)
      (fun _ => c₀ q) 0)) :
    ∀ (c : ℕ) (f : Fin c → Σ P : Piece ι n, Splitting P.2 Bool)
      (A B : Fin c → Bool → Fin 2 → MvPolynomial ι ℚ) (K : Fin c → Bool → Fin 2 → ℤ)
      (Sh : Fin c → Bool → ℤ)
      (R : ∀ i b, KoszulCoord ((f i).2.obj b) (A i b) (B i b) (K i b) (Sh i b))
      (G : Fin c → Finset (Fin 2) → Finset (Fin 2) → MvPolynomial ι ℚ),
      (∀ i, ∀ b b' : Bool, ¬(b = false ∧ b' = true) → (f i).2.mat b b' = 0) →
      (∀ i L T, G i L T ≠ 0 → (T.card : ZMod 2) = L.card) →
      (∀ i x L, (R i true).toLin (((f i).2.mat false true).1 x) L =
        ∑ T, G i L T * (R i false).toLin x T) →
      ∀ L : List (Piece ι n),
        L = List.ofFn (fun i => (f i).1) ++ T₀.map (fun q => Piece.ofFactorization q.2) →
        ∃ (S : Splitting (Piece.tensorList L).2 (Fin c → Bool))
          (C : ∀ t, KoszulCoord (S.obj t) (blockVec (fun i => A i (t i)) a₀)
            (blockVec (fun i => B i (t i)) b₀) (blockVec (fun i => K i (t i)) c₀)
            (∑ i, Sh i (t i))),
          (∀ t, S.deg t = ∑ i, (f i).2.deg (t i)) ∧
          (∀ t t', (∀ i, t i = false → t' ≠ Function.update t i true) → S.mat t t' = 0) ∧
          ∀ t i, t i = false → ∀ x U,
            (C (Function.update t i true)).toLin ((S.mat t (Function.update t i true)).1 x) U =
              (((∑ l ∈ Finset.univ.filter (· < i), (f l).2.deg (t l)).negOnePow : ℤ) :
                  MvPolynomial ι ℚ) *
                ∑ T, G i (blockPart i U) T * (C t).toLin x (blockReplace i U T) := by
  intro c
  induction c with
  | zero =>
    intro f A B K Sh R G _ _ _ L hL
    rw [List.ofFn_zero, List.nil_append] at hL
    subst hL
    obtain ⟨S₀, hdeg₀, hobj₀⟩ := exists_splitting_singles T₀ a₀ b₀ c₀ h₀
    have key : ∀ {α : Type} (X : Fin 0 → Fin 2 → α) (v : Fin T₀.length → α),
        v ∘ Fin.cast (by omega : 0 * 2 + T₀.length = T₀.length) = blockVec X v := by
      intro α X v
      funext r
      obtain ⟨i, -, -⟩ | ⟨q, rfl⟩ := row_cases r
      · exact i.elim0
      · rw [Function.comp_apply, blockVec_natAdd]
        exact congrArg v (Fin.ext (by simp))
    refine ⟨S₀, fun t => ((hobj₀ t).some.cast (by omega)).congr (key _ a₀) (key _ b₀) (key _ c₀)
      (Fin.sum_univ_zero _).symm, fun t => ?_, fun t t' _ => ?_, fun t i => i.elim0⟩
    · rw [hdeg₀]
      rfl
    · exact S₀.mat_eq_zero (by rw [hdeg₀, hdeg₀]; norm_num)
  | succ c ih =>
    intro f A B K Sh R G hf hG hE L hL
    obtain ⟨L', hL'⟩ : ∃ L', L' = List.ofFn (fun i : Fin c => (f i.succ).1) ++
        T₀.map (fun q => Piece.ofFactorization q.2) := ⟨_, rfl⟩
    have hL2 : L = (f 0).1 :: L' := by rw [hL, hL', List.ofFn_succ]; rfl
    subst hL2
    rcases L' with _ | ⟨P, L''⟩
    · obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hL'.symm
      obtain rfl : c = 0 := List.ofFn_eq_nil_iff.1 h1
      obtain rfl : T₀ = [] := List.map_eq_nil_iff.1 h2
      have hk : (0 + 1) * 2 + ([] : List (Σ w : MvPolynomial ι ℚ,
          GradedFactorization ι n w)).length = 2 := rfl
      have key : ∀ {α : Type} (X : Fin 1 → Fin 2 → α) (v : Fin 0 → α),
          X 0 ∘ Fin.cast hk = blockVec X v := by
        intro α X v
        funext r
        obtain ⟨i, t, rfl⟩ | ⟨q, -⟩ := row_cases r
        · rw [Fin.fin_one_eq_zero i, Function.comp_apply, blockVec_blockRow]
          exact congrArg (X 0) (Fin.ext rfl)
        · exact q.elim0
      refine ⟨(f 0).2.reindex (Equiv.funUnique (Fin 1) Bool).symm,
        fun t => ((R 0 (t 0)).cast hk).congr (key (fun i => A i (t i)) a₀)
          (key (fun i => B i (t i)) b₀) (key (fun i => K i (t i)) c₀)
          (Fin.sum_univ_one fun i => Sh i (t i)).symm,
        fun t => (Fin.sum_univ_one fun i : Fin 1 => (f i).2.deg (t i)).symm, fun t t' H => ?_,
        fun t i hti x U => ?_⟩
      · refine hf 0 (t 0) (t' 0) fun ⟨h1, h2⟩ => H 0 h1 ?_
        funext i
        rw [Fin.fin_one_eq_zero i, Function.update_self, h2]
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        have hcast : ∀ (b : Bool) (y : ((f 0).2.obj b).carrier) (V : Finset (Fin ((0 + 1) * 2 + 0))),
            ((R 0 b).cast hk).toLin y V = (R 0 b).toLin y (blockPart 0 V) := by
          intro b y V
          refine (KoszulCoord.toLin_cast _ hk y V).trans (congrArg _ ?_)
          ext t
          rw [mem_blockPart, ← Finset.mem_map' (Fin.castOrderIso hk).toEquiv.toEmbedding
            (a := blockRow 0 t)]
          exact Iff.of_eq (congrArg (· ∈ _) (Fin.ext rfl))
        have e0 : ∀ T : Finset (Fin 2), blockPart 0 (blockReplace 0 U T) = T := fun T => by
          ext t
          rw [mem_blockPart, blockRow_mem_blockReplace, if_pos rfl]
        have hC : ∀ (t : Fin 1 → Bool) (y : ((f 0).2.obj (t 0)).carrier)
            (V : Finset (Fin ((0 + 1) * 2 + 0))),
            (((R 0 (t 0)).cast hk).congr (key (fun i => A i (t i)) a₀)
              (key (fun i => B i (t i)) b₀) (key (fun i => K i (t i)) c₀)
              (Fin.sum_univ_one fun i => Sh i (t i)).symm).toLin y V =
              (R 0 (t 0)).toLin y (blockPart 0 V) := fun t y V =>
          (congrFun (KoszulCoord.toLin_congr _ _ _ _ _ _) V).trans (hcast _ y V)
        have key2 : ∀ b b', b = false → b' = true → ∀ x,
            (R 0 b').toLin (((f 0).2.mat b b').1 x) (blockPart 0 U) =
              ∑ T, G 0 (blockPart 0 U) T * (R 0 b).toLin x T := by
          rintro _ _ rfl rfl y
          exact hE 0 y (blockPart 0 U)
        rw [show (Finset.univ.filter fun l : Fin 1 => l < 0) = ∅ from
          Finset.filter_false_of_mem fun l _ => Fin.not_lt_zero l, Finset.sum_empty,
          Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]
        refine (hC (Function.update t 0 true) _ U).trans
          ((key2 _ _ hti (Function.update_self 0 true t) x).trans
            (Finset.sum_congr rfl fun T _ => congrArg (_ * ·) ?_))
        exact ((hC t x _).trans (congrArg _ (e0 T))).symm
    · obtain ⟨S', C', hdeg, hzero, hedge⟩ := ih (fun i => f i.succ) (fun i => A i.succ)
        (fun i => B i.succ) (fun i => K i.succ) (fun i => Sh i.succ) (fun i b => R i.succ b)
        (fun i => G i.succ) (fun i => hf i.succ) (fun i => hG i.succ) (fun i => hE i.succ)
        (P :: L'') hL'
      have hp : ∀ b b' : Bool, ¬(b = false ∧ b' = true) → (f 0).2.mat b b' = 0 := hf 0
      have hcons : ∀ t : Fin (c + 1) → Bool, ∃ b t₁, t = Fin.cons b t₁ :=
        fun t => ⟨t 0, Fin.tail t, (Fin.cons_self_tail t).symm⟩
      let C : ∀ t : Fin (c + 1) → Bool, KoszulCoord (((f 0).2.cons S').obj t)
          (blockVec (fun i => A i (t i)) a₀) (blockVec (fun i => B i (t i)) b₀)
          (blockVec (fun i => K i (t i)) c₀) (∑ i, Sh i (t i)) := fun t =>
        (((R 0 (t 0)).tensor (C' (Fin.tail t))).cast (succ_rows c T₀.length)).congr
          (append_blockVec (fun i => A i (t i)) a₀) (append_blockVec (fun i => B i (t i)) b₀)
          (append_blockVec (fun i => K i (t i)) c₀) (Fin.sum_univ_succ fun i => Sh i (t i)).symm
      have hC : ∀ b t₁ (z : ((f 0).2.obj b).carrier ⊗[MvPolynomial ι ℚ] (S'.obj t₁).carrier) U,
          (C (Fin.cons b t₁)).toLin z U = ((R 0 b).tensor (C' t₁)).toLin z (splitRows U) :=
        fun b t₁ z U => (congrFun (KoszulCoord.toLin_congr _ _ _ _ _ _) U).trans
          (KoszulCoord.toLin_cast _ _ _ _)
      refine ⟨(f 0).2.cons S', C, fun t => ?_, fun t t' H => ?_, fun t i hti x U => ?_⟩
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        show (f 0).2.deg b + S'.deg t₁ = _
        rw [hdeg]
        exact (Fin.sum_univ_succ (fun i : Fin (c + 1) =>
          (f i).2.deg (Fin.cons (α := fun _ => Bool) b t₁ i))).symm
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        obtain ⟨b', t₁', rfl⟩ := hcons t'
        refine (Splitting.cons_mat (f 0).2 S' b b' t₁ t₁').trans ?_
        have h1 : GradedFactorization.tensorMap ((f 0).2.mat b b') (S'.delta t₁ t₁') = 0 := by
          by_cases hb : b = false ∧ b' = true
          · obtain ⟨rfl, rfl⟩ := hb
            have hne' : t₁ ≠ t₁' := by
              rintro rfl
              exact H 0 rfl (by rw [Fin.update_cons_zero])
            rw [S'.delta_of_ne hne', GradedFactorization.tensorMap_zero_right]
          · rw [hp b b' hb, GradedFactorization.tensorMap_zero_left]
        have h2 : GradedFactorization.tensorMap ((f 0).2.delta b b') (S'.mat t₁ t₁') = 0 := by
          by_cases hb : b = b'
          · subst hb
            rw [hzero t₁ t₁' ?_, GradedFactorization.tensorMap_zero_right]
            intro j hj e
            exact H j.succ hj (by rw [e, ← Fin.cons_update])
          · rw [(f 0).2.delta_of_ne hb, GradedFactorization.tensorMap_zero_left]
        rw [h1, h2, smul_zero, add_zero]
        rfl
      · obtain ⟨b, t₁, rfl⟩ := hcons t
        induction i using Fin.cases with
        | zero =>
          obtain rfl : b = false := hti
          rw [Fin.update_cons_zero]
          have e : (((f 0).2.cons S').mat (Fin.cons false t₁) (Fin.cons true t₁)).1
              = TensorProduct.map ((f 0).2.mat false true).1 LinearMap.id := by
            rw [Splitting.cons_mat_of_ne (f 0).2 S' Bool.false_ne_true t₁]
            rfl
          refine ((congrFun (congrArg (C (Fin.cons true t₁)).toLin (LinearMap.congr_fun e x))
            U).trans (hC _ _ _ U)).trans ?_
          refine (KoszulCoord.tensor_toLin_map_left (R 0 false) (R 0 true) (C' t₁)
            ((f 0).2.mat false true).1 (G 0) (hG 0) (hE 0) x (splitRows U)).trans ?_
          rw [show (Finset.univ.filter fun l : Fin (c + 1) => l < 0) = ∅ from
            Finset.filter_false_of_mem fun l _ => Fin.not_lt_zero l, Finset.sum_empty,
            Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [leftPart_splitRows, ← splitRows_blockReplace_zero]
          exact congrArg (_ * ·) (hC false t₁ x _).symm
        | succ j =>
          have htj : t₁ j = false := hti
          have hm : (f 0).2.mat b b = 0 :=
            hp b b fun h => Bool.false_ne_true (h.1.symm.trans h.2)
          rw [← Fin.cons_update]
          have e : (((f 0).2.cons S').mat (Fin.cons b t₁)
                (Fin.cons b (Function.update t₁ j true))).1
              = (((f 0).2.deg b).negOnePow : ℤ) • TensorProduct.map LinearMap.id
                  (S'.mat t₁ (Function.update t₁ j true)).1 := by
            rw [Splitting.cons_mat_of_eq (f 0).2 S' hm]
            rfl
          refine ((congrFun (congrArg (C (Fin.cons b (Function.update t₁ j true))).toLin
            (LinearMap.congr_fun e x)) U).trans (congrFun (map_zsmul
              (C (Fin.cons b (Function.update t₁ j true))).toLin
              (((f 0).2.deg b).negOnePow : ℤ) _) U)).trans ?_
          refine (zsmul_eq_mul _ _).trans ?_
          refine (congrArg (_ * ·) ((hC b _ _ U).trans (KoszulCoord.tensor_toLin_map_right
            (R 0 b) (C' t₁) (C' (Function.update t₁ j true))
            (S'.mat t₁ (Function.update t₁ j true)).1
            (fun V T => (((∑ l ∈ Finset.univ.filter (· < j),
                (f l.succ).2.deg (t₁ l)).negOnePow : ℤ) : MvPolynomial ι ℚ) *
              G j.succ (blockPart j V) T)
            (fun V T => blockReplace j V T)
            (fun V T h => card_blockReplace (hG j.succ _ _ fun e => h (by rw [e, mul_zero])))
            (fun y V => ((hedge t₁ j htj y V).trans (Finset.mul_sum _ _ _)).trans
              (Finset.sum_congr rfl fun T _ => (mul_assoc _ _ _).symm))
            x (splitRows U)))).trans ?_
          rw [_root_.KhovanovRozansky.complex.sum_filter_lt_succ
            (fun l => (f l).2.deg ((Fin.cons b t₁ : Fin (c + 1) → Bool) l)),
            Int.negOnePow_add, Units.val_mul, Int.cast_mul, Finset.mul_sum, Finset.mul_sum]
          simp only [Fin.cons_zero, Fin.cons_succ]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [leftPart_splitRows, blockPart_rightPart_splitRows]
          refine Eq.trans ?_ (congrArg (fun y => _ * (_ * y))
            ((hC b t₁ x (blockReplace j.succ U T)).trans
              (congrArg _ (splitRows_blockReplace_succ U j T))).symm)
          ring

/-- The tensor product of `c` complexes of two terms of two rows and of a family of `m`
factorizations of one row is split over the cube, in the coordinates of the rows in blocks. -/
theorem exists_splitting_cube {m : ℕ} (F : Fin m → Σ w : MvPolynomial ι ℚ,
      GradedFactorization ι n w) (a₀ b₀ : Fin m → MvPolynomial ι ℚ) (c₀ : Fin m → ℤ)
    (h₀ : ∀ q, Nonempty (KoszulCoord (F q).2 (fun _ : Fin 1 => a₀ q) (fun _ => b₀ q)
      (fun _ => c₀ q) 0))
    {c : ℕ} (f : Fin c → Σ P : Piece ι n, Splitting P.2 Bool)
    (A B : Fin c → Bool → Fin 2 → MvPolynomial ι ℚ) (K : Fin c → Bool → Fin 2 → ℤ)
    (Sh : Fin c → Bool → ℤ)
    (R : ∀ i b, KoszulCoord ((f i).2.obj b) (A i b) (B i b) (K i b) (Sh i b))
    (G : Fin c → Finset (Fin 2) → Finset (Fin 2) → MvPolynomial ι ℚ)
    (hf : ∀ i, ∀ b b' : Bool, ¬(b = false ∧ b' = true) → (f i).2.mat b b' = 0)
    (hG : ∀ i L T, G i L T ≠ 0 → (T.card : ZMod 2) = L.card)
    (hE : ∀ i x L, (R i true).toLin (((f i).2.mat false true).1 x) L =
      ∑ T, G i L T * (R i false).toLin x T)
    (L : List (Piece ι n))
    (hL : L = List.ofFn (fun i => (f i).1) ++
      List.ofFn fun q => Piece.ofFactorization (F q).2) :
    ∃ (S : Splitting (Piece.tensorList L).2 (Fin c → Bool))
      (C : ∀ t, KoszulCoord (S.obj t) (blockVec (fun i => A i (t i)) a₀)
        (blockVec (fun i => B i (t i)) b₀) (blockVec (fun i => K i (t i)) c₀)
        (∑ i, Sh i (t i))),
      (∀ t, S.deg t = ∑ i, (f i).2.deg (t i)) ∧
      (∀ t t', (∀ i, t i = false → t' ≠ Function.update t i true) → S.mat t t' = 0) ∧
      ∀ t i, t i = false → ∀ x U,
        (C (Function.update t i true)).toLin ((S.mat t (Function.update t i true)).1 x) U =
          (((∑ l ∈ Finset.univ.filter (· < i), (f l).2.deg (t l)).negOnePow : ℤ) :
              MvPolynomial ι ℚ) *
            ∑ T, G i (blockPart i U) T * (C t).toLin x (blockReplace i U T) := by
  obtain ⟨T₀, hm, hget, hmap⟩ : ∃ (T₀ : List (Σ w : MvPolynomial ι ℚ,
      GradedFactorization ι n w)) (hm : T₀.length = m), (∀ q, T₀.get q = F (Fin.cast hm q)) ∧
      T₀.map (fun q => Piece.ofFactorization q.2) =
        List.ofFn fun q => Piece.ofFactorization (F q).2 :=
    ⟨List.ofFn F, List.length_ofFn, fun q => List.get_ofFn F q, List.map_ofFn⟩
  subst hm
  exact exists_splitting_cube_of_list T₀ a₀ b₀ c₀ (fun q => by rw [hget]; exact h₀ q) c f A B K
    Sh R G hf hG hE L (hmap ▸ hL)

end Canon.Bridge.KhovanovRozansky

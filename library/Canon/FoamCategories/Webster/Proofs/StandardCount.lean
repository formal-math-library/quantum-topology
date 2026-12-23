/-
The graded dimensions of the tensor product algebra, counted along its standard layers.
-/
import Canon.Lemmas.FloerLinks.Webster.StandardSplit
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedDimension

/-!
# Graded dimensions through the standard layers

The graded dimension of the diagrams of `T^lam` between two triples is the sum, over the
splittings of the black strands of both triples into blocks behind the red strands, of `q` to the
power of the two degrees times the product of the graded dimensions of the algebras of one red
strand on the blocks. Both sides satisfy the recursion at the last strand of the first triple.

## Main statements

* `FloerLinks.Webster.gdim_eq_layerCount`: the count.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (gdim)
open Canon.QuantumGroup.HighestWeightTensor (strandWeight redStrands factorValue
  exists_eq_append_none)
open LaurentPolynomial (T)
open scoped Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)

/-- The symmetriser with integral values. -/
abbrev symmetriser (D : CartanDatum I) (i : I) : ℤ := D.d i

variable {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

/-- The weight right of a part of a triple, with the red labels continued by any sequence. -/
lemma strandWeight_eq_wordWeight {L : ℕ → I → ℕ} (hL : ∀ m : Fin ℓ, L m = lam m)
    {l : List (Option I)} (hl : redStrands l ≤ ℓ) (j : I) :
    strandWeight D lam l j = wordWeight D.a (fun m i => (L m i : ℤ)) l j := by
  refine congrArg (· - _) (Finset.sum_congr rfl fun m hm => ?_)
  have hm' : m < ℓ := lt_of_lt_of_le (Finset.mem_range.1 hm) hl
  show _ = (L m j : ℤ)
  rw [factorValue, dif_pos hm', show L m = lam ⟨m, hm'⟩ from hL ⟨m, hm'⟩]

/-- The recursion at a last black strand, as a sum over the positions of strands of its label. -/
lemma one_sub_mul_gdim_append_black (lam : Fin ℓ → I → ℕ) {L : ℕ → I → ℕ}
    (hL : ∀ m : Fin ℓ, L m = lam m) (j : I) (w : Triple ν ℓ)
    (z : Triple (ν + Finsupp.single j 1) ℓ) (G : List (Option I) → LaurentPolynomial ℤ)
    (hG : ∀ v : Triple ν ℓ, gdim P lam w v = G v.1) :
    (1 - T (2 * (D.d j : ℤ))) * gdim P lam ((addsLastStrandLeft lam ν j).extend w) z =
      ∑ p ∈ Finset.range z.1.length, if z.1[p]? = some (some j) then
        (T ((D.d j : ℤ) * (wordWeight D.a (fun m i => (L m i : ℤ)) (z.1.eraseIdx p) j -
            wordWeight D.a (fun m i => (L m i : ℤ)) (z.1.take p) j)) -
          T ((D.d j : ℤ) * (wordWeight D.a (fun m i => (L m i : ℤ)) (z.1.eraseIdx p) j +
            wordWeight D.a (fun m i => (L m i : ℤ)) (z.1.take p) j))) * G (z.1.eraseIdx p)
      else 0 := by
  set h := addsLastStrandLeft lam ν j
  set g := h.blackDegrees (P := P) rfl z
  have hd : (0 : ℤ) < 2 * D.d j := by have := D.d_pos j; omega
  rw [← Finset.sum_filter]
  refine (h.one_sub_mul_gdim_extend g w (by simp) fun _ => hd).trans (Finset.sum_bij'
    (fun (d : h.lengths z) _ => KLR.size ν + ℓ - d)
    (fun a ha => ⟨KLR.size ν + ℓ - a,
      (h.sub_mem_lengths (by simp) z (Finset.mem_filter.1 ha).2).2⟩)
    (fun d _ => ?_) (fun _ _ => Finset.mem_univ _) (fun d _ => ?_) (fun a ha => ?_)
    fun d _ => ?_)
  · obtain ⟨hget, -⟩ := h.getElem?_position z d
    exact Finset.mem_filter.2
      ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hget).1, hget⟩
  · have := h.le_of_mem_lengths d
    exact Subtype.ext (by simp; omega)
  · have := (h.sub_mem_lengths (by simp) z (Finset.mem_filter.1 ha).2).1
    simp
    omega
  · obtain ⟨-, hin⟩ := h.getElem?_position z d
    have hred : redStrands z.1 = ℓ := by rw [← redCount_eq_redStrands, z.redCount_eq]
    have h1 : redStrands (z.1.eraseIdx (KLR.size ν + ℓ - d)) ≤ ℓ :=
      le_of_le_of_eq ((List.eraseIdx_sublist _ _).countP_le) hred
    have h2 : redStrands (z.1.take (KLR.size ν + ℓ - d)) ≤ ℓ :=
      le_of_le_of_eq ((List.take_sublist _ _).countP_le) hred
    change _ * gdim P lam w (h.inner z d) = _
    rw [hG, hin]
    simp only [g, AddsLastStrand.blackDegrees, strandWeight_eq_wordWeight hL h1,
      strandWeight_eq_wordWeight hL h2]

/-- The recursion at a last red strand: the black strands right of the last red strand of the
other triple cross it. -/
lemma exists_gdim_append_red {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ) (ν : I →₀ ℕ)
    (w : Triple ν ℓ) (z : Triple ν (ℓ + 1)) :
    ∃ (z₁ : List (Option I)) (bs : List I) (v : Triple ν ℓ),
      z.1 = z₁ ++ none :: bs.map some ∧ v.1 = z₁ ++ bs.map some ∧ redStrands z₁ = ℓ ∧
        gdim P lam ((addsLastStrandLastRed lam ν).extend w) z =
          T (bs.map fun b => (D.d b : ℤ) * lam (Fin.last ℓ) b).sum *
            gdim P (Fin.init lam) w v := by
  set h := addsLastStrandLastRed lam ν
  have hcount : redCount z.1 = ℓ + 1 := z.redCount_eq
  obtain ⟨z₁, bs, hz⟩ := exists_eq_append_none (z := z.1)
    (by rw [← redCount_eq_redStrands, hcount]; omega)
  have hbs : redCount (bs.map some) = 0 := by
    rw [redCount_eq_redStrands, redStrands, List.countP_map]
    simp
  have hz₁ : redCount z₁ = ℓ := by
    rw [hz, redCount_append] at hcount
    simp only [redCount, hbs] at hcount
    omega
  have hn : z₁.length + bs.length = KLR.size ν + ℓ := by
    have := z.length_eq
    rw [hz] at this
    simp at this
    omega
  obtain ⟨A, B, s, hz', hA, hB, hc, hx⟩ :=
    exists_split_cycleTriple h.size_eq (show bs.length ≤ KLR.size ν + ℓ by omega) z
  obtain ⟨rfl, hsB⟩ := List.append_inj (hz'.symm.trans hz) (by omega)
  obtain ⟨rfl, rfl⟩ := List.cons.inj hsB
  have hmem : bs.length ∈ h.lengths z := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    fun hc' => by simpa using (hx.1 hc').2, by rw [hc, List.getLast?_append]; rfl⟩
  have huniq : ∀ d : h.lengths z, (d : ℕ) = bs.length ∧ (h.inner z d).1 = A ++ bs.map some := by
    intro d
    obtain ⟨A', B', hz'', -, hB', hin, hno⟩ := h.exists_split z d
    obtain ⟨rfl, rfl⟩ : A' = A ∧ B' = bs.map some := by
      have e := hz''.symm.trans hz
      rcases List.append_eq_append_iff.1 e with ⟨as, h1, h2⟩ | ⟨as, h1, h2⟩
      · rcases as with _ | ⟨c, as⟩
        · simp at h1 h2
          exact ⟨h1.symm, h2⟩
        · simp at h2
          exact absurd (by rw [h2.2]; simp) (hno rfl)
      · rcases as with _ | ⟨c, as⟩
        · simp at h1 h2
          exact ⟨h1, h2.symm⟩
        · simp only [List.cons_append, List.cons.injEq] at h2
          have : none ∈ List.map some bs := by rw [h2.2]; simp
          simp at this
    exact ⟨by rw [← hB', List.length_map], hin⟩
  have hcyc := cycleProd_red_mul_e_mem_degreePiece (P := P) (lam := lam) bs A [] z (by simp [hz])
  rw [show (bs.map fun b => (D.d b : ℤ) * redValue lam (redCount A) b).sum =
    (bs.map fun b => (D.d b : ℤ) * lam (Fin.last ℓ) b).sum by
      simp [hz₁, redValue, Fin.last], hn] at hcyc
  set g := h.redDegrees (P := P) rfl z _ fun d => by rw [(huniq d).1]; exact hcyc
  refine ⟨A, bs, h.inner z ⟨bs.length, hmem⟩, hz, (huniq _).2,
    (redCount_eq_redStrands A).symm.trans hz₁, ?_⟩
  rw [h.gdim_extend_of_none g w rfl, Fintype.sum_eq_single (⟨bs.length, hmem⟩ : h.lengths z)
    fun d hd => absurd (Subtype.ext (huniq d).1) hd]
  rfl

/-- Nothing but zero runs from or to a violated triple. -/
lemma gdim_eq_zero_of_isViolated (lam : Fin ℓ → I → ℕ) (w v : Triple ν ℓ) (hv : v.IsViolated) :
    gdim P lam w v = 0 := by
  refine LaurentPolynomial.ext fun n => ?_
  rw [TensorProductAlgebra.coeff_gdim,
    show TensorProductAlgebra.corner P lam w v n = ⊥ from eq_bot_iff.2 fun x hx => by
      rw [Submodule.mem_bot, ← hx.2.2, TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv,
        mul_zero],
    finrank_bot]
  rfl

/-- The triple of one red strand and a block behind it. -/
def blockTriple (B : List I) (ν : I →₀ ℕ)
    (h : (B : Multiset I) = Finsupp.toMultiset ν) : Triple ν 1 :=
  ⟨none :: B.map some, by
    rw [← h, Multiset.replicate_one, add_comm, Multiset.singleton_add, Multiset.map_coe,
      Multiset.cons_coe]⟩

/-- The graded dimension of the diagrams between two blocks behind a red strand with label `μ`,
zero for blocks of different content. -/
def blockDim (μ : I → ℕ) (B B' : List I) : LaurentPolynomial ℤ :=
  if h : (B' : Multiset I) = B then
    gdim P (fun _ : Fin 1 => μ)
      (blockTriple B (Multiset.toFinsupp (B : Multiset I)) (Multiset.toFinsupp_toMultiset _).symm)
      (blockTriple B' _ (h.trans (Multiset.toFinsupp_toMultiset _).symm))
  else 0

/-- The product over the blocks of two splittings of the dimensions between them. -/
def blocksDim (L : ℕ → I → ℕ) : List (List I) → List (List I) → LaurentPolynomial ℤ
  | [], [] => 1
  | B :: r, B' :: r' => blockDim P (L r.length) B B' * blocksDim L r r'
  | _, _ => 0

variable {P}

/-- Blocks of different content have dimension zero. -/
lemma blockDim_eq_zero {μ : I → ℕ} {B B' : List I} (h : (B' : Multiset I) ≠ B) :
    blockDim P μ B B' = 0 :=
  dif_neg h

/-- The dimension between two blocks in the algebra of their content. -/
lemma blockDim_eq {μ : I → ℕ} {B B' : List I} {ν : I →₀ ℕ} (t z : Triple ν 1)
    (ht : t.1 = none :: B.map some) (hz : z.1 = none :: B'.map some) :
    blockDim P μ B B' = gdim P (fun _ : Fin 1 => μ) t z := by
  have key : ∀ (C : List I) (t : Triple ν 1), t.1 = none :: C.map some →
      (C : Multiset I) = Finsupp.toMultiset ν := fun C t ht => by
    have h := t.2
    rw [ht, Multiset.replicate_one, add_comm, Multiset.singleton_add, ← Multiset.cons_coe,
      Multiset.cons_inj_right, ← Multiset.map_coe] at h
    exact Multiset.map_injective (Option.some_injective I) h
  obtain rfl : ν = Multiset.toFinsupp (B : Multiset I) := by
    rw [key B t ht, Finsupp.toMultiset_toFinsupp]
  rw [blockDim, dif_pos ((key B' z hz).trans (key B t ht).symm)]
  congr 1 <;> exact Triple.ext (by simp [blockTriple, ht, hz])

/-- Two empty blocks have dimension one. -/
lemma blockDim_nil (μ : I → ℕ) : blockDim P μ [] [] = 1 := by
  let w : Triple (0 : I →₀ ℕ) 0 := ⟨[], by simp⟩
  let lam : Fin (0 + 1) → I → ℕ := fun _ => μ
  obtain ⟨z₁, bs, v, hz, hv, -, hg⟩ := exists_gdim_append_red P lam 0 w
    ((addsLastStrandLastRed lam 0).extend w)
  have he : ((addsLastStrandLastRed lam (0 : I →₀ ℕ)).extend w).1 = [none] := by
    rw [AddsLastStrand.extend_val]; rfl
  rw [he] at hz
  obtain rfl : bs = [] := by
    have := congrArg List.length hz
    simp at this
    exact List.length_eq_zero_iff.1 (by omega)
  rw [blockDim_eq (B := []) (B' := []) ((addsLastStrandLastRed lam (0 : I →₀ ℕ)).extend w) _
      he he, hg,
    TensorProductAlgebra.gdim_eq_one P (by simp [KLR.size])]
  simp

/-- The recursion at the last strand of a block. -/
lemma one_sub_mul_blockDim (μ : I → ℕ) (j : I) (B B' : List I) :
    (1 - T (2 * (D.d j : ℤ))) * blockDim P μ (B ++ [j]) B' =
      removeFromBlock (symmetriser D) D.a (fun i => (μ i : ℤ)) j B' (blockDim P μ B) := by
  by_cases hperm : (B' : Multiset I) = ((B ++ [j] : List I) : Multiset I)
  swap
  · rw [blockDim_eq_zero hperm, mul_zero, removeFromBlock,
      Finset.sum_eq_zero fun p hp => ?_]
    split_ifs with hpj
    · rw [blockDim_eq_zero fun h => hperm ?_, mul_zero]
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hpj
      rw [← Multiset.coe_add, ← h, Multiset.coe_add, Multiset.coe_eq_coe, ← he]
      exact ((List.getElem_cons_eraseIdx_perm hlt).symm).trans (List.perm_append_singleton _ _).symm
    · rfl
  let ν := Multiset.toFinsupp (B : Multiset I)
  let w : Triple ν 1 := blockTriple B ν (Multiset.toFinsupp_toMultiset _).symm
  let z : Triple (ν + Finsupp.single j 1) 1 := blockTriple B' _ (by
    rw [hperm, ← Multiset.coe_add, map_add, Finsupp.toMultiset_single, one_nsmul,
      Multiset.toFinsupp_toMultiset, Multiset.coe_singleton])
  have hval : ((addsLastStrandLeft (fun _ : Fin 1 => μ) ν j).extend w).1 =
      none :: (B ++ [j]).map some := by
    simp [AddsLastStrand.extend_val, w, blockTriple]
  rw [blockDim_eq _ z hval rfl,
    one_sub_mul_gdim_append_black P (fun _ : Fin 1 => μ) (L := fun _ => μ) (fun _ => rfl) j w z
      (fun l => blockDim P μ B (l.tail.filterMap id)) ?_]
  · rw [show z.1 = none :: B'.map some from rfl, List.length_cons, Finset.sum_range_succ',
      if_neg (by simp), add_zero, List.length_map, removeFromBlock]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [List.getElem?_cons_succ, List.getElem?_map]
    by_cases hpj : B'[p]? = some j
    · rw [if_pos (by simp [hpj]), if_pos hpj, List.eraseIdx_cons_succ, List.take_succ_cons,
        List.eraseIdx_map]
      have hcount : ∀ C : List I, (C.map some).countP Option.isNone = 0 := fun C => by
        simp [List.countP_map]
      have hW : ∀ C : List I, wordWeight D.a (fun (_ : ℕ) i => (μ i : ℤ))
          (none :: C.map some) j = μ j - (C.map (D.a j)).sum := fun C => by
        simp [wordWeight, hcount, Function.comp_def]
      rw [← List.map_take, hW, hW, List.tail_cons, List.filterMap_map]
      simp only [Function.id_comp, List.filterMap_some]
      rw [List.eraseIdx_eq_take_drop_succ B' p, List.map_append, List.sum_append]
      congr 2 <;>
      · congr 1
        simp only [symmetriser]
        ring
    · rw [if_neg fun h => hpj ?_, if_neg hpj]
      cases hB : B'[p]? with
      | none => simp [hB] at h
      | some c => simpa [hB] using h
  · intro v
    obtain ⟨v₁, hv⟩ : ∃ l : List (Option I), v.1 = none :: l ∨ (∃ c, v.1 = some c :: l) := by
      rcases hv : v.1 with _ | ⟨_ | c, l⟩
      · have := v.length_eq
        simp [hv] at this
      · exact ⟨l, .inl rfl⟩
      · exact ⟨l, .inr ⟨c, rfl⟩⟩
    rcases hv with hv | ⟨c, hv⟩
    · have h0 := v.redCount_eq
      rw [hv] at h0
      simp only [redCount] at h0
      have hl : v₁ = (v₁.filterMap id).map some := by
        clear hv
        induction v₁ with
        | nil => rfl
        | cons s v₁ ih =>
          cases s with
          | none => simp [redCount] at h0
          | some c => simpa [redCount] using ih (by simpa [redCount] using h0)
      rw [hv, List.tail_cons, blockDim_eq w v rfl (by rw [hv, ← hl])]
    · rw [gdim_eq_zero_of_isViolated P _ _ v ⟨c, v₁, hv⟩, hv,
        List.tail_cons, blockDim_eq_zero]
      intro h
      have h' := congrArg Multiset.card v.2
      have h1 := congrArg Multiset.card h
      have h2 : (v₁.filterMap id).length + v₁.countP Option.isNone = v₁.length := by
        clear h h' h1 hv
        induction v₁ with
        | nil => rfl
        | cons s v₁ ih =>
          cases s <;>
            simp only [id_eq, List.filterMap_cons, List.countP_cons, List.length_cons,
              Option.isNone, Bool.false_eq_true, if_true, if_false] at ih ⊢ <;> omega
      have h3 := v.redCount_eq
      rw [redCount_eq_redStrands, hv, redStrands, List.countP_cons_of_neg (by simp)] at h3
      simp [hv, ν, Multiset.toFinsupp_toMultiset] at h' h1 h2
      omega

/-- Splittings into different numbers of blocks have dimension zero. -/
lemma blocksDim_eq_zero (L : ℕ → I → ℕ) : ∀ r r' : List (List I), r.length ≠ r'.length →
    blocksDim P L r r' = 0
  | [], [], h => (h rfl).elim
  | [], _ :: _, _ => by simp [blocksDim]
  | _ :: _, [], _ => by simp [blocksDim]
  | B :: r, B' :: r', h => by
    rw [blocksDim, blocksDim_eq_zero L r r' (by simpa using h), mul_zero]

/-- Adding a strand on one side is deleting one on the other. -/
lemma one_sub_mul_addBlack_blocksDim (L : ℕ → I → ℕ) (j : I) : ∀ r r' : List (List I),
    (1 - T (2 * (D.d j : ℤ))) * addBlack (symmetriser D) D.a (fun m i => (L m i : ℤ)) j
        (fun X => blocksDim P L X r') r =
      removeBlack (symmetriser D) D.a (fun m i => (L m i : ℤ)) j (blocksDim P L r) r'
  | [], [] => by simp
  | [], B' :: r' => by
    rw [addBlack_nil, mul_zero, removeBlack_cons,
      show (fun Y => blocksDim P L [] (Y :: r')) =
        ((0 : LaurentPolynomial ℤ) • fun _ : List I => (0 : LaurentPolynomial ℤ)) from
          funext fun Y => by simp [blocksDim],
      removeFromBlock_smul, zero_mul, zero_add,
      show (fun X => blocksDim P L [] (B' :: X)) = 0 from funext fun X => by simp [blocksDim],
      map_zero, Pi.zero_apply, mul_zero]
  | B :: r, [] => by
    rw [removeBlack_nil, addBlack_cons,
      show (fun X => blocksDim P L (B :: X) []) = 0 from funext fun X => by simp [blocksDim],
      map_zero]
    simp [blocksDim]
  | B :: r, B' :: r' => by
    set d := symmetriser D
    set L' := fun m i => (L m i : ℤ)
    have h1 : addBlack d D.a L' j (fun X => blocksDim P L (B :: X) (B' :: r')) r =
        blockDim P (L r.length) B B' *
          addBlack d D.a L' j (fun X => blocksDim P L X r') r := by
      show addBlackAux d D.a L' j _ r = _
      rw [addBlackAux_congr j r (G := blockDim P (L r.length) B B' •
        fun X => blocksDim P L X r') fun X hX => by simp [blocksDim, hX], addBlackAux_smul]
      rfl
    have h2 : removeBlack d D.a L' j (fun X => blocksDim P L (B :: r) (B' :: X)) r' =
        blockDim P (L r.length) B B' * removeBlack d D.a L' j (blocksDim P L r) r' := by
      rw [show (fun X => blocksDim P L (B :: r) (B' :: X)) =
        blockDim P (L r.length) B B' • blocksDim P L r from funext fun X => by simp [blocksDim],
        map_smul]
      rfl
    have h3 : removeFromBlock d D.a (L' r'.length) j B'
          (fun Y => blocksDim P L (B :: r) (Y :: r')) =
        blocksDim P L r r' *
          removeFromBlock d D.a (L' r'.length) j B' (blockDim P (L r.length) B) := by
      rw [show (fun Y => blocksDim P L (B :: r) (Y :: r')) =
        blocksDim P L r r' • blockDim P (L r.length) B from
          funext fun Y => by simp [blocksDim, mul_comm], removeFromBlock_smul]
    have ih := one_sub_mul_addBlack_blocksDim L j r r'
    have hw : ∀ {c : LaurentPolynomial ℤ}, (B' : Multiset I) = B ∨ c = 0 →
        T (d j * blockWeight D.a (L' r.length) B j) * c =
          T (d j * blockWeight D.a (L' r.length) B' j) * c := by
      rintro c (h | rfl)
      · simp [blockWeight, ((Multiset.coe_eq_coe.1 h).map (D.a j)).sum_eq]
      · simp
    have hbd : (B' : Multiset I) = B ∨ blockDim P (L r.length) B B' = 0 :=
      (em _).imp_right blockDim_eq_zero
    rw [addBlack_cons, removeBlack_cons, h1, h2, h3, mul_add, blocksDim, ← mul_assoc,
      one_sub_mul_blockDim, mul_left_comm, mul_left_comm (1 - _) (blockDim _ _ _ _), ih,
      ← mul_assoc (T _) (blockDim _ _ _ _), hw hbd, mul_assoc, mul_comm (blocksDim P L r r')]
    rcases eq_or_ne r.length r'.length with he | he
    · rw [he]
    · have h0 : removeBlack (symmetriser D) D.a (fun m i => (L m i : ℤ)) j
          (blocksDim P L r) r' = 0 := by
        show removeBlackAux d D.a L' j _ r' = _
        rw [removeBlackAux_congr j r' (G := (0 : LaurentPolynomial ℤ) • blocksDim P L r)
          fun X hX => by simp [blocksDim_eq_zero L r X (hX ▸ he)], removeBlackAux_smul, zero_mul]
      rw [h0]
      simp [blocksDim_eq_zero L r r' he]

/-- Adding a strand commutes with linear functions of a further variable. -/
lemma addBlack_comp_linear {d : I → ℤ} {a : I → I → ℤ} {L : ℕ → I → ℤ} (j : I)
    {ι : Type*} (φ : (ι → LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ) :
    ∀ (r : List (List I)) (G : List (List I) → ι → LaurentPolynomial ℤ),
      addBlack d a L j (fun X => φ (G X)) r =
        φ fun c => addBlack d a L j (fun X => G X c) r
  | [], G => by
    rw [show (fun c => addBlack d a L j (fun X => G X c) []) = 0 from rfl, map_zero]
    rfl
  | B :: r, G => by
    rw [addBlack_cons, addBlack_comp_linear j φ r fun X => G (B :: X), ← smul_eq_mul, ← map_smul,
      ← map_add]
    exact congrArg φ (funext fun c => by simp [addBlack_cons])

variable (P) in
/-- The sum over the splittings of two words of the dimensions between their blocks. -/
def layerCount (L : ℕ → I → ℕ) (t z : List (Option I)) : LaurentPolynomial ℤ :=
  splitSum (symmetriser D) D.a (fun m i => (L m i : ℤ)) t fun Y =>
    splitSum (symmetriser D) D.a (fun m i => (L m i : ℤ)) z (blocksDim P L Y)

/-- The graded dimension between two triples is the count over their standard layers. -/
theorem gdim_eq_layerCount : ∀ (l : List (Option I)) (ℓ : ℕ) (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)
    (w z : Triple ν ℓ), w.1 = l → ∀ L : ℕ → I → ℕ, (∀ m : Fin ℓ, L m = lam m) →
      gdim P lam w z = layerCount P L w.1 z.1 := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro ℓ lam ν w z hw L _
    have h0 : KLR.size ν + ℓ = 0 := by rw [← w.length_eq, hw]; rfl
    have hz : z.1 = [] := List.length_eq_zero_iff.1 (by rw [z.length_eq, h0])
    rw [TensorProductAlgebra.gdim_eq_one P h0, layerCount, hw, hz, splitSum_nil, splitSum_nil,
      blocksDim]
  | append_singleton l s ih =>
    intro ℓ lam ν w z hw L hL
    cases s with
    | some j =>
      have hj : ν j ≠ 0 := by
        have hm : (some j : Option I) ∈ (w.1 : Multiset (Option I)) := by simp [hw]
        rw [w.2] at hm
        simpa [Multiset.mem_replicate] using hm
      obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single j 1 :=
        ⟨ν - Finsupp.single j 1, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))).symm⟩
      obtain ⟨w', rfl⟩ := (addsLastStrandLeft lam ν j).exists_extend
        (z := w) (by rw [hw, List.getLast?_append]; rfl)
      have hl : w'.1 = l := by
        rw [AddsLastStrand.extend_val] at hw
        exact List.append_left_injective _ hw
      have hne : (1 : LaurentPolynomial ℤ) - T (2 * (D.d j : ℤ)) ≠ 0 := fun h0 => by
        have h := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 0) h0
        have := D.d_pos j
        simp [LaurentPolynomial.T_apply, ← LaurentPolynomial.T_zero] at h
        omega
      refine mul_left_cancel₀ hne ?_
      rw [one_sub_mul_gdim_append_black P lam hL j w' z (fun z' => layerCount P L w'.1 z')
          (fun v => ih ℓ lam ν w' v hl L hL),
        layerCount, AddsLastStrand.extend_val, splitSum_append_singleton, ← smul_eq_mul,
        ← map_smul]
      set d := symmetriser D
      set L' := fun m i => (L m i : ℤ)
      let coef : ℕ → LaurentPolynomial ℤ := fun p => if z.1[p]? = some (some j) then
          T (d j * (wordWeight D.a L' (z.1.eraseIdx p) j - wordWeight D.a L' (z.1.take p) j)) -
            T (d j * (wordWeight D.a L' (z.1.eraseIdx p) j + wordWeight D.a L' (z.1.take p) j))
        else 0
      have hstep : ((1 - T (2 * (D.d j : ℤ)) : LaurentPolynomial ℤ) •
            splitStep d D.a L' (some j) fun Y => splitSum d D.a L' z.1 (blocksDim P L Y)) =
          ∑ p ∈ Finset.range z.1.length, coef p •
            fun Y => splitSum d D.a L' (z.1.eraseIdx p) (blocksDim P L Y) := by
        funext Y
        show (1 - T (2 * (D.d j : ℤ))) * addBlack d D.a L' j _ Y = _
        rw [addBlack_comp_linear j (splitSum d D.a L' z.1) Y (blocksDim P L), ← smul_eq_mul,
          ← map_smul, show ((1 - T (2 * (D.d j : ℤ)) : LaurentPolynomial ℤ) •
              fun c => addBlack d D.a L' j (fun X => blocksDim P L X c) Y) =
            removeBlack d D.a L' j (blocksDim P L Y) from
              funext fun c => one_sub_mul_addBlack_blocksDim L j Y c,
          splitSum_removeBlack D.symmetrizable, Finset.sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        simp only [coef]
        split_ifs <;> simp [d]
      rw [hstep, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul]
      simp only [coef]
      split_ifs <;> simp [layerCount, d, L']
    | none =>
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := by
        have hm : (none : Option I) ∈ (w.1 : Multiset (Option I)) := by simp [hw]
        rw [w.2] at hm
        simp [Multiset.mem_replicate] at hm
        exact ⟨ℓ - 1, by omega⟩
      obtain ⟨w', rfl⟩ := (addsLastStrandLastRed lam ν).exists_extend
        (z := w) (by rw [hw, List.getLast?_append]; rfl)
      have hl : w'.1 = l := by
        rw [AddsLastStrand.extend_val] at hw
        exact List.append_left_injective _ hw
      obtain ⟨z₁, bs, v, hz, hv, hz₁, hg⟩ := exists_gdim_append_red P lam ν w' z
      rw [hg, ih ℓ (Fin.init lam) ν w' v hl L (fun m => hL m.castSucc), layerCount, layerCount,
        AddsLastStrand.extend_val, splitSum_append_singleton, hz, hv, ← smul_eq_mul, ← map_smul]
      refine congrArg _ (funext fun Y => ?_)
      show _ * _ = splitSum _ _ _ _ (blocksDim P L ([] :: Y))
      rw [splitSum_append_none_append z₁ bs (blocksDim P L ([] :: Y)) fun B r hB => by
          rw [blocksDim, blockDim_eq_zero (by simpa using hB), zero_mul],
        show z₁.countP Option.isNone = ℓ from hz₁]
      refine congrArg₂ (fun x y => T x * y) ?_ (congrArg _ (funext fun r => ?_))
      · refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
        rw [show L ℓ = lam (Fin.last ℓ) from hL (Fin.last ℓ)]
      · show blocksDim P L Y r = blocksDim P L ([] :: Y) ([] :: r)
        rw [blocksDim, blockDim_nil, one_mul]

end FloerLinks.Webster

end

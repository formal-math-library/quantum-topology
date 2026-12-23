import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.TwistedComposites
import Canon.Models.MatVec
import Mathlib.Data.List.Cycle

/-!
# Matrices separate products of loops of colours

For a map `τ` of a finite set of colours, each colour acts on the free module on the colours and
two further basis vectors by the elementary matrix that takes it to its image under `τ`. The
trace of a word of colours is one if `τ` carries each colour of it to the next one cyclically and
zero otherwise, and that of the empty word is the rank. So products of traces, for all `τ`,
determine the cyclic words in products of words which use each colour once.

## Main definitions

* `CobordismLow.CycleValues.colourPoint`, `pairEv`, `pairCoev`, `insertColour`, `colourTwist`,
  `colourWord`: the values of a point, of the elbows, of the insertions, twists and words.

## Main results

* `CobordismLow.CycleValues.isZigzag_pair`: the zigzag equations.
* `CobordismLow.CycleValues.cycles_eq_of_loops_eq`: products of loops determine the cyclic words.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon.Models.MatVec

namespace CobordismLow.CycleValues

/-- The entries of the exchange of two factors. -/
theorem mat_swap (X Y : Obj) (i : (X ⊗ Y).I) (j : (Y ⊗ X).I) :
    mat (permIso (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.prodComm X.I Y.I)).hom i j =
      if i.2 = j.1 ∧ i.1 = j.2 then 1 else 0 :=
  if_congr Prod.ext_iff rfl rfl

/-- Matrices form a symmetric monoidal category. -/
@[reducible]
def symmetric : SymmetricCategory Obj where
  braiding X Y := permIso (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.prodComm X.I Y.I)
  braiding_naturality_right X Y Z f := hom_ext fun i j => by
    simp [-mat_permIso_hom, mat_swap, sum_tensor, ite_and]
  braiding_naturality_left f Z := hom_ext fun i j => by
    simp [-mat_permIso_hom, mat_swap, sum_tensor, ite_and]
  hexagon_forward X Y Z := hom_ext fun i j => by
    simp [-mat_permIso_hom, mat_swap, sum_tensor, Prod.ext_iff, ite_and]; split_ifs <;> rfl
  hexagon_reverse X Y Z := hom_ext fun i j => by
    simp [-mat_permIso_hom, mat_swap, sum_tensor, Prod.ext_iff, ite_and]; split_ifs <;> rfl
  symmetry X Y := hom_ext fun i j => by
    simp [-mat_permIso_hom, mat_swap, sum_tensor, tensor_eq_iff, ite_and]; split_ifs <;> rfl

attribute [local instance] symmetric

/-- The entries of the braiding. -/
theorem mat_braiding (X Y : Obj) (i : (X ⊗ Y).I) (j : (Y ⊗ X).I) :
    mat (β_ X Y).hom i j = if i.2 = j.1 ∧ i.1 = j.2 then 1 else 0 :=
  mat_swap X Y i j

open Canon.MonoidalElbows TwistedComposites

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The value of both points: a basis vector for each colour and two more. -/
abbrev colourPoint : Obj := ⟨ι ⊕ Bool⟩

/-- The value of the evaluation. -/
abbrev pairEv : colourPoint ι ⊗ colourPoint ι ⟶ 𝟙_ Obj := ev (colourPoint ι)

/-- The value of the coevaluation. -/
abbrev pairCoev : 𝟙_ Obj ⟶ colourPoint ι ⊗ colourPoint ι := coev (colourPoint ι)

/-- The values of the elbows satisfy the zigzag equations. -/
theorem isZigzag_pair : IsZigzag (pairEv ι) (pairCoev ι) := by
  constructor <;> refine hom_ext fun i j ↦ ?_ <;>
    simp [mat_braiding, sum_tensor, sum_unit, Prod.ext_iff, ite_and, card_ite]

variable {ι} (τ : ι → ι)

/-- The value of the twist of a colour. -/
def colourTwist (i : ι) : colourPoint ι ⟶ colourPoint ι := elem (Sum.inl i) (Sum.inl (τ i))

/-- The value of the insertion of a colour: the coevaluation turned by its twist. -/
def insertColour (i : ι) : 𝟙_ Obj ⟶ colourPoint ι ⊗ colourPoint ι :=
  pairCoev ι ≫ colourTwist τ i ▷ colourPoint ι

/-- The value of a word of colours. -/
def colourWord (w : List ι) : colourPoint ι ⟶ colourPoint ι :=
  w.foldr (fun i f ↦ colourTwist τ i ≫ f) (𝟙 _)

/-- The number of an endomorphism of the unit. -/
def scalar (f : 𝟙_ Obj ⟶ 𝟙_ Obj) : ℚ := mat f PUnit.unit PUnit.unit

/-- Numbers multiply under composition. -/
theorem scalar_comp (f g : 𝟙_ Obj ⟶ 𝟙_ Obj) : scalar (f ≫ g) = scalar f * scalar g := by
  simp only [scalar, mat_comp, sum_unit]

/-- The number of a loop is the trace. -/
theorem scalar_loop (f : colourPoint ι ⟶ colourPoint ι) :
    scalar (loop (a := ()) (b := ()) (fun _ ↦ colourPoint ι) (pairEv ι) (pairCoev ι) f) =
      ∑ x, mat f x x := by
  simp [scalar, loop, mat_comp, sum_tensor]

/-- The entry of a word of colours between two colours. -/
theorem mat_colourWord (a b : ι) : ∀ w : List ι,
    mat (colourWord τ w) (Sum.inl a) (Sum.inl b) =
      if a :: w.map τ = w ++ [b] then 1 else 0
  | [] => by simp [colourWord]
  | i :: w => by
    have ih := fun c ↦ mat_colourWord c b w
    change mat (colourTwist τ i ≫ colourWord τ w) _ _ = _
    simp [colourTwist, ite_and, ih]

/-- The trace of a word of colours. -/
theorem trace_colourWord : ∀ w : List ι,
    ∑ x, mat (colourWord τ w) x x =
      if w = [] then (Fintype.card ι + 2 : ℚ) else if w.map τ = w.rotate 1 then 1 else 0
  | [] => by simp [colourWord]
  | i :: w => by
    change ∑ x, mat (colourTwist τ i ≫ colourWord τ w) x x = _
    simp [colourTwist, ite_and, mat_colourWord]

variable (W : List (List ι))

/-- The number of a product of loops. -/
theorem scalar_loops :
    scalar (loops (a := ()) (b := ()) (fun _ ↦ colourPoint ι) (pairEv ι) (pairCoev ι)
      (W.map (colourWord τ))) =
      if (∀ w ∈ W, w.map τ = w.rotate 1) then (Fintype.card ι + 2 : ℚ) ^ W.count [] else 0 := by
  induction W with
  | nil => simp [loops, scalar]
  | cons w W ih =>
    simp only [loops] at ih ⊢
    rw [List.map_cons, List.foldr_cons]
    rw [scalar_comp, ih, scalar_loop, trace_colourWord]
    simp only [List.forall_mem_cons]
    by_cases hw : w = []
    · subst hw
      by_cases hW : ∀ w ∈ W, w.map τ = w.rotate 1
      · rw [if_pos rfl, if_pos hW, if_pos ⟨by simp, hW⟩, List.count_cons_self, pow_succ']
      · rw [if_pos rfl, if_neg hW, mul_zero]
        exact (if_neg fun h ↦ hW h.2).symm
    · rw [if_neg hw, List.count_cons_of_ne hw]
      split_ifs <;> simp_all

section Cycles

omit [Fintype ι] [DecidableEq ι]

/-- Words without repetition carried cyclically to themselves by one map are rotations of each
other if they share a letter. -/
theorem isRotated_of_mem {w v : List ι} (hw : w.Nodup) (hv : v.Nodup)
    (hwc : w.map τ = w.rotate 1) (hvc : v.map τ = v.rotate 1) {x : ι} (hxw : x ∈ w)
    (hxv : x ∈ v) : w ~r v := by
  have key : ∀ l : List ι, l.map τ = l.rotate 1 → x ∈ l → l.Nodup →
      ∃ m, m ~r l ∧ m.Nodup ∧ ∃ h : 0 < m.length, (∀ j (hj : j < m.length), m[j] = τ^[j] x) ∧
        τ^[m.length] x = x := by
    intro l hl hx hn
    obtain ⟨n, hn', rfl⟩ := List.getElem_of_mem hx
    set m := l.rotate n with hm
    have hlen : m.length = l.length := List.length_rotate ..
    have hpos : 0 < m.length := hlen ▸ (n.zero_le.trans_lt hn')
    have hstep : ∀ j (hj : j < m.length),
        τ m[j] = m[(j + 1) % m.length]'(Nat.mod_lt _ hpos) := by
      intro j hj
      have h : m.map τ = m.rotate 1 := by
        rw [hm, List.map_rotate, hl, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
      have := congrArg (fun k ↦ k[j]?) h
      simpa [List.getElem?_eq_getElem, hj, List.getElem_rotate] using this
    have h0 : m[0] = l[n] := by simp [hm, List.getElem_rotate, Nat.mod_eq_of_lt hn']
    have hit : ∀ j (hj : j < m.length), m[j] = τ^[j] l[n] := by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ← ih (by omega), hstep]
        simp [Nat.mod_eq_of_lt hj]
    refine ⟨m, (List.IsRotated.forall l n).trans (.refl _), List.nodup_rotate.2 hn, hpos, hit, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, m.length = k + 1 := ⟨m.length - 1, by omega⟩
    rw [hk, Function.iterate_succ_apply', ← hit k (by omega), hstep k (by omega)]
    simp [← hk, h0]
  obtain ⟨m, hm, hmn, hmp, hmx, hml⟩ := key w hwc hxw hw
  obtain ⟨m', hm', hmn', hmp', hmx', hml'⟩ := key v hvc hxv hv
  have hlen : ∀ {a b : List ι}, a.Nodup → (∀ j (hj : j < a.length), a[j] = τ^[j] x) →
      0 < b.length → τ^[b.length] x = x → a.length ≤ b.length := by
    intro a b ha hax hb hbx
    by_contra hlt
    have := (hax b.length (by omega)).trans (hbx.trans (hax 0 (by omega)).symm)
    exact hb.ne' (ha.getElem_inj_iff.1 this)
  have heq : m = m' := List.ext_getElem
    (le_antisymm (hlen hmn hmx hmp' hml') (hlen hmn' hmx' hmp hml))
    fun j h₁ h₂ ↦ (hmx j h₁).trans (hmx' j h₂).symm
  exact hm.symm.trans (heq ▸ hm')

/-- Words with no common letters are carried cyclically to themselves by a common map. -/
theorem exists_cyclic (hW : W.flatten.Nodup) :
    ∃ σ : ι → ι, ∀ w ∈ W, w.map σ = w.rotate 1 := by
  classical
  refine ⟨fun x ↦ if h : ∃ w ∈ W, x ∈ w then h.choose.next x h.choose_spec.2 else x,
    fun w hw ↦ ?_⟩
  have hn : w.Nodup := (List.nodup_flatten.1 hW).1 w hw
  have : Std.Symm (List.Disjoint (α := ι)) := ⟨fun _ _ h ↦ h.symm⟩
  refine List.ext_getElem (by simp) fun j hj hj' ↦ ?_
  have hj₀ : j < w.length := by simpa using hj
  have hmem : ∃ v ∈ W, w[j] ∈ v := ⟨w, hw, List.getElem_mem _⟩
  have hv : hmem.choose = w := by
    by_contra hne
    exact List.disjoint_left.1
      ((List.nodup_flatten.1 hW).2.forall hmem.choose_spec.1 hw hne)
      hmem.choose_spec.2 (List.getElem_mem _)
  have key : ∀ v (hv : v = w) (h : w[j] ∈ v),
      v.next w[j] h = (w.rotate 1)[j] := by
    rintro v rfl h
    rw [List.next_getElem _ hn j hj₀, List.getElem_rotate]
  simp only [List.getElem_map, dif_pos hmem]
  exact key _ hv _

end Cycles

/-- Two products of loops of words using each of their colours once, with the same value for
every map of the colours, have the same cyclic words. -/
theorem cycles_eq_of_loops_eq {W W' : List (List ι)} (hW : W.flatten.Nodup)
    (hperm : W'.flatten.Perm W.flatten)
    (h : ∀ τ : ι → ι, scalar (loops (a := ()) (b := ()) (fun _ ↦ colourPoint ι) (pairEv ι)
        (pairCoev ι) (W.map (colourWord τ))) =
      scalar (loops (a := ()) (b := ()) (fun _ ↦ colourPoint ι) (pairEv ι) (pairCoev ι)
        (W'.map (colourWord τ)))) :
    (W.map Cycle.ofList).Perm (W'.map Cycle.ofList) := by
  have hW' : W'.flatten.Nodup := hperm.nodup_iff.2 hW
  obtain ⟨τ, hτ⟩ := exists_cyclic W hW
  have hτ' := h τ
  rw [scalar_loops, scalar_loops, if_pos hτ] at hτ'
  have hpos : (1 : ℚ) < (Fintype.card ι + 2 : ℚ) := by
    have : (0 : ℚ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  by_cases hτW' : ∀ w ∈ W', w.map τ = w.rotate 1
  swap
  · rw [if_neg hτW'] at hτ'
    exact absurd hτ' (pow_ne_zero _ (by linarith))
  rw [if_pos hτW'] at hτ'
  have hnil : W.count [] = W'.count [] := pow_right_injective₀ (by linarith) hpos.ne' hτ'
  -- each nonempty word of either product is a rotation of one of the other
  have hsub : ∀ {U U' : List (List ι)}, U.flatten.Nodup → U'.flatten.Nodup →
      (∀ x, x ∈ U.flatten → x ∈ U'.flatten) → (∀ w ∈ U, w.map τ = w.rotate 1) →
      (∀ w ∈ U', w.map τ = w.rotate 1) → ∀ w ∈ U, w ≠ [] →
      (w : Cycle ι) ∈ U'.map Cycle.ofList := by
    intro U U' hU hU' hx hc hc' w hw hne
    obtain ⟨x, hxw⟩ := List.exists_mem_of_ne_nil w hne
    obtain ⟨v, hv, hxv⟩ := List.mem_flatten.1 (hx x (List.mem_flatten.2 ⟨w, hw, hxw⟩))
    exact List.mem_map.2 ⟨v, hv, (Cycle.coe_eq_coe.2 (isRotated_of_mem τ
      ((List.nodup_flatten.1 hU).1 w hw) ((List.nodup_flatten.1 hU').1 v hv) (hc w hw)
      (hc' v hv) hxw hxv)).symm⟩
  -- so a nonempty cycle occurs at most once in either, and in both if in one
  have hone : ∀ {U : List (List ι)}, U.flatten.Nodup → ∀ {c : Cycle ι}, c ≠ Cycle.nil →
      (U.map Cycle.ofList).count c ≤ 1 := by
    intro U
    induction U with
    | nil => simp
    | cons w U ih =>
      intro hU c hc
      rw [List.flatten_cons, List.nodup_append'] at hU
      rw [List.map_cons, List.count_cons]
      split_ifs with hwc
      · rw [List.count_eq_zero.2 fun hmem ↦ ?_]
        rw [beq_iff_eq] at hwc
        subst hwc
        obtain ⟨v, hv, hvw⟩ := List.mem_map.1 hmem
        obtain ⟨x, hxw⟩ := List.exists_mem_of_ne_nil w fun h ↦ hc (by rw [h, Cycle.coe_nil])
        exact hU.2.2 hxw (List.mem_flatten.2
          ⟨v, hv, (Cycle.coe_eq_coe.1 hvw).mem_iff.2 hxw⟩)
      · exact ih hU.2.1 hc
  have hnilc : ∀ U : List (List ι),
      (U.map Cycle.ofList).count Cycle.nil = U.count [] := by
    intro U
    induction U with
    | nil => rfl
    | cons w U ih =>
      simp only [List.map_cons, List.count_cons, ih, beq_iff_eq]
      refine congrArg _ (if_congr ?_ rfl rfl)
      rw [← Cycle.coe_nil, Cycle.coe_eq_coe, List.isRotated_nil_iff]
  refine List.perm_iff_count.2 fun c ↦ ?_
  by_cases hc : c = Cycle.nil
  · rw [hc, hnilc, hnilc, hnil]
  have hle : ∀ {U U' : List (List ι)}, U.flatten.Nodup → U'.flatten.Nodup →
      (∀ x, x ∈ U.flatten → x ∈ U'.flatten) → (∀ w ∈ U, w.map τ = w.rotate 1) →
      (∀ w ∈ U', w.map τ = w.rotate 1) →
      (U.map Cycle.ofList).count c ≤ (U'.map Cycle.ofList).count c := by
    intro U U' hU hU' hx h₁ h₂
    by_cases hmem : c ∈ U.map Cycle.ofList
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hmem
      exact (hone hU hc).trans (List.one_le_count_iff.2 (hsub hU hU' hx h₁ h₂ w hw
        fun h ↦ hc (by rw [h, Cycle.coe_nil])))
    · rw [List.count_eq_zero.2 hmem]
      exact Nat.zero_le _
  exact le_antisymm (hle hW hW' (fun x ↦ hperm.mem_iff.2) hτ hτW')
    (hle hW' hW (fun x ↦ hperm.mem_iff.1) hτW' hτ)

end CobordismLow.CycleValues

/-
The deframing operator written through the coproduct, and its values on group-like series.
-/
import Canon.Lemmas.ChordDiagram.IsolateSum
import Canon.Lemmas.ChordDiagram.Completion

/-!
# The deframing of a group-like series

A series `G` of chord diagrams on `k` circles is group-like when its coproduct is `G ⊗ G`. Its
deframing is then the connected sum of `G` with `exp (-x_c Θ)` on every circle `c`, where `x_c` is
the number with which the chord with both feet on `c` occurs in the term of degree one.

The proof writes the deframing as the composite of the coproduct, of a map that only sees the
diagrams all of whose chords lie on one circle, and of the connected sum.

## Main results

* `ChordDiagram.deframe_eq_deframeOn`: the deframing through the coproduct.
* `ChordDiagram.deframe_apply_of_comul`: the deframing of a group-like series.
-/

noncomputable section

open scoped TensorProduct
open Finset

namespace ChordDiagram

variable {k : ℕ} (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- For a Gauss code all of whose feet lie on the circle `c`, the value of `g` at half their
number; `0` for the other codes. -/
def onlyWords (c : Fin k) (g : ℕ → V) (w : Fin k → List ℕ) : V :=
  if ∀ d, d ≠ c → w d = [] then g ((w c).length / 2) else 0

/-- The linear map that sends a diagram with all its `j` chords on the circle `c` to `g j` and
the other diagrams to `0`. -/
def onlyOn (c : Fin k) (g : ℕ → V) : Space R k →ₗ[R] V :=
  LinearMap.liftQOrZero (fourTerm R k)
    (Finsupp.linearCombination R fun D : OnCircles k => D.lift (onlyWords c g))

/-- The value of `onlyWords` does not depend on the code of a diagram. -/
theorem onlyWords_mk (c : Fin k) (g : ℕ → V) {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).lift (onlyWords c g) = onlyWords c g w := by
  refine OnCircles.lift_mk _ (fun v r _ => ?_) (fun v f _ _ => ?_) hw
  · unfold onlyWords
    simp only [List.rotate_eq_nil_iff, List.length_rotate]
  · unfold onlyWords
    simp only [List.map_eq_nil_iff, List.length_map]

/-- Putting the foot of a chord just before or just after another foot gives the same value of
`onlyWords`. -/
theorem onlyWords_insertAt_succ (c : Fin k) (g : ℕ → V) (w : Fin k → List ℕ) (d : Fin k) {i : ℕ}
    (hi : i < (w d).length) (b : ℕ) :
    onlyWords c g (insertAt w d (i + 1) b) = onlyWords c g (insertAt w d i b) := by
  have h : ∀ e, (insertAt w d (i + 1) b e).length = (insertAt w d i b e).length := by
    intro e
    unfold insertAt
    by_cases he : e = d
    · subst he
      rw [Function.update_self, Function.update_self,
        List.length_insertIdx_of_le_length (Nat.succ_le_of_lt hi),
        List.length_insertIdx_of_le_length hi.le]
    · rw [Function.update_of_ne he, Function.update_of_ne he]
  unfold onlyWords
  simp only [← List.length_eq_zero_iff, h]

/-- The value of `onlyOn` at the class of a Gauss code. -/
theorem onlyOn_ofWords (c : Fin k) (g : ℕ → V) {w : Fin k → List ℕ} (hw : IsCode w) :
    onlyOn R c g (Space.ofWords R w) = onlyWords c g w := by
  have hker : fourTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R fun D : OnCircles k => D.lift (onlyWords c g)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨v, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    rw [onlyWords_mk, onlyWords_mk, onlyWords_mk, onlyWords_mk]
    unfold insertAfter
    rw [onlyWords_insertAt_succ c g v c₁ (List.getElem?_eq_some_iff.mp h₁).1,
      onlyWords_insertAt_succ c g v c₂ (List.getElem?_eq_some_iff.mp h₂).1]
    abel
  rw [Space.ofWords_of_isCode R hw]
  have h : onlyOn R c g (Space.of R (OnCircles.mk w hw))
      = Finsupp.linearCombination R (fun D : OnCircles k => D.lift (onlyWords c g))
          (Finsupp.single (OnCircles.mk w hw) (1 : R)) :=
    LinearMap.liftQOrZero_mk hker _
  rw [h, Finsupp.linearCombination_single, one_smul, onlyWords_mk]

/-- The chords of a Gauss code with both feet on the circle `c`. -/
def selfOn (c : Fin k) (w : Fin k → List ℕ) : Finset ℕ :=
  (w c).toFinset.filter fun a => (w c).count a = 2

/-- Membership in the set of the chords with both feet on a circle. -/
theorem mem_selfOn {c : Fin k} {w : Fin k → List ℕ} {a : ℕ} :
    a ∈ selfOn c w ↔ (w c).count a = 2 := by
  rw [selfOn, mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨List.count_pos_iff.mp (by omega), h⟩⟩

/-- A chord with both feet on a circle occurs on no other circle. -/
theorem notMem_of_count_eq_two {w : Fin k → List ℕ} (hw : IsCode w) {c d : Fin k} (hd : d ≠ c)
    {a : ℕ} (ha : (w c).count a = 2) : a ∉ w d := by
  intro hmem
  have h1 := hw.count_flat_le a
  rw [count_flat] at h1
  have h2 : ∑ e ∈ ({d, c} : Finset (Fin k)), (w e).count a ≤ ∑ e, (w e).count a :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hd, ha] at h2
  have := List.count_pos_iff.mpr hmem
  omega

/-- The value of `onlyOn` at the code that keeps a set `J` of chords: `g |J|` when all of them
have both feet on the circle, and `0` otherwise. -/
theorem onlyOn_restrict (c : Fin k) (g : ℕ → V) {w : Fin k → List ℕ} (hw : IsCode w)
    {J : Finset ℕ} (hJ : J ⊆ (flat w).toFinset) :
    onlyOn R c g (Space.ofWords R (restrict w J)) = if J ⊆ selfOn c w then g J.card else 0 := by
  rw [onlyOn_ofWords R c g (hw.restrict J), onlyWords]
  have hlen : (flat (restrict w J)).length = 2 * J.card := length_flat_restrict hw hJ
  by_cases hsub : J ⊆ selfOn c w
  · have hnil : ∀ d, d ≠ c → restrict w J d = [] := fun d hd =>
      List.filter_eq_nil_iff.mpr fun x hx hxJ =>
        notMem_of_count_eq_two hw hd (mem_selfOn.mp (hsub (of_decide_eq_true hxJ))) hx
    rw [if_pos hnil, if_pos hsub]
    have : (flat (restrict w J)).length = (restrict w J c).length := by
      unfold flat
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn,
        Finset.sum_eq_single c (fun d _ hd => by simp [hnil d hd]) (fun h => absurd (mem_univ c) h)]
      rfl
    rw [← this, hlen, Nat.mul_div_cancel_left _ two_pos]
  · rw [if_neg hsub, if_neg]
    intro hnil
    refine hsub fun a ha => mem_selfOn.mpr ?_
    obtain ⟨d, hd⟩ := mem_flat.mp (List.mem_toFinset.mp (hJ ha))
    have hdc : ∀ e, a ∈ w e → e = c := fun e he => by
      by_contra hne
      have := hnil e hne
      rw [restrict, List.filter_eq_nil_iff] at this
      exact this a he (decide_eq_true ha)
    have h := hw d a hd
    rwa [Finset.sum_eq_single c
      (fun e _ he => List.count_eq_zero.mpr fun hm => he (hdc e hm))
      (fun h => absurd (mem_univ c) h)] at h

/-- Counting with multiplicity one: the map that sees one chord, times the map that sees all
chords, is the map that sees all chords weighted by their number. -/
theorem mul'_map_onlyOn_comul {A : Type*} [CommRing A] [Algebra R A] (c : Fin k) (t : A)
    (x : Space R k) :
    LinearMap.mul' R A (TensorProduct.map (onlyOn R c fun j => if j = 1 then t else 0)
        (onlyOn R c fun j => t ^ j) (comul R k x))
      = onlyOn R c (fun j => (j : R) • t ^ j) x := by
  have h : (LinearMap.mul' R A).comp ((TensorProduct.map
      (onlyOn R c fun j => if j = 1 then t else 0) (onlyOn R c fun j => t ^ j)).comp (comul R k))
        = onlyOn R c (fun j => (j : R) • t ^ j) := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [← Space.ofWords_of_isCode R hw, LinearMap.comp_apply, LinearMap.comp_apply,
      comul_ofWords R hw, comulWords, map_sum, map_sum]
    set L := (flat w).toFinset with hL
    have hterm : ∀ J ∈ L.powerset,
        LinearMap.mul' R A (TensorProduct.map (onlyOn R c fun j => if j = 1 then t else 0)
          (onlyOn R c fun j => t ^ j) (Space.ofWords R (restrict w J)
            ⊗ₜ[R] Space.ofWords R (restrict w (L \ J))))
          = if L ⊆ selfOn c w ∧ J.card = 1 then t ^ L.card else 0 := by
      intro J hJ
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply, onlyOn_restrict R c _ hw (mem_powerset.mp hJ),
        onlyOn_restrict R c _ hw Finset.sdiff_subset]
      by_cases hall : L ⊆ selfOn c w
      · rw [if_pos ((mem_powerset.mp hJ).trans hall), if_pos (Finset.sdiff_subset.trans hall)]
        by_cases h1 : J.card = 1
        · rw [if_pos h1, if_pos ⟨hall, h1⟩, card_sdiff_of_subset (mem_powerset.mp hJ), h1,
            ← pow_succ']
          congr 1
          have := card_le_card (mem_powerset.mp hJ)
          omega
        · rw [if_neg h1, if_neg fun h => h1 h.2, zero_mul]
      · rw [if_neg (c := L ⊆ selfOn c w ∧ _) fun h => hall h.1]
        by_cases hA : J ⊆ selfOn c w
        · rw [if_neg (c := L \ J ⊆ selfOn c w) fun hB => hall (by
            rw [← union_sdiff_of_subset (mem_powerset.mp hJ)]
            exact union_subset hA hB), mul_zero]
        · rw [if_neg hA, zero_mul]
    rw [sum_congr rfl hterm, ← Finset.sum_filter]
    by_cases hall : L ⊆ selfOn c w
    · rw [show L.powerset.filter (fun J => L ⊆ selfOn c w ∧ J.card = 1) = L.powersetCard 1 from by
        ext J; simp [Finset.mem_powersetCard, hall],
        sum_const, card_powersetCard, Nat.choose_one_right]
      have := onlyOn_restrict R c (fun j => (j : R) • t ^ j) hw (J := L) subset_rfl
      rw [restrict_toFinset_flat, if_pos hall] at this
      rw [this, ← Nat.cast_smul_eq_nsmul R]
    · have := onlyOn_restrict R c (fun j => (j : R) • t ^ j) hw (J := L) subset_rfl
      rw [restrict_toFinset_flat, if_neg hall] at this
      rw [this, show L.powerset.filter (fun J => L ⊆ selfOn c w ∧ J.card = 1) = ∅ from
        filter_eq_empty_iff.mpr fun J _ h => hall h.1, sum_empty]
  exact LinearMap.congr_fun h x

/-- On the part of degree `n` the map `onlyOn` only depends on the value of `g` at `n`. -/
theorem onlyOn_congr_of_mem_degree (c : Fin k) {g g' : ℕ → V} {n : ℕ} (h : g n = g' n)
    {x : Space R k} (hx : x ∈ Space.degree R k n) : onlyOn R c g x = onlyOn R c g' x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hn : (flat w).toFinset.card = n := by
      rw [← OnCircles.order_mk_eq_card hw]
      exact hD
    have h1 := onlyOn_restrict R c g hw (J := (flat w).toFinset) subset_rfl
    have h2 := onlyOn_restrict R c g' hw (J := (flat w).toFinset) subset_rfl
    rw [restrict_toFinset_flat, Space.ofWords_of_isCode R hw] at h1 h2
    rw [h1, h2, hn, h]
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, map_smul, ha]

/-- The map `onlyOn` of a family that vanishes at `n` vanishes on the part of degree `n`. -/
theorem onlyOn_eq_zero_of_mem_degree (c : Fin k) {g : ℕ → V} {n : ℕ} (h : g n = 0)
    {x : Space R k} (hx : x ∈ Space.degree R k n) : onlyOn R c g x = 0 := by
  rw [onlyOn_congr_of_mem_degree R c (g' := fun _ => 0) h hx]
  have h0 : onlyOn R c (fun _ => (0 : V)) = (0 : Space R k →ₗ[R] V) := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [← Space.ofWords_of_isCode R hw, onlyOn_ofWords R c _ hw, onlyWords, ite_self]
    rfl
  rw [h0]
  rfl

/-- The partial deframing along the circles of a list: the chords with both feet on one of them
are split off by the coproduct and replaced by powers of `-Θ`. -/
def deframeOn : List (Fin k) → Space R k →ₗ[R] Space R k
  | [] => LinearMap.id
  | c :: l => (TensorProduct.lift (Space.connectedSum c)).comp
      ((TensorProduct.map
          (onlyOn R c fun j => (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ j)
          (deframeOn l)).comp (comul R k))

/-- The partial deframing at a Gauss code is the alternating sum over the sets of chords with both
feet on one of the circles of the list of the codes with these chords made isolated. -/
theorem deframeOn_ofWords {l : List (Fin k)} (hl : l.Nodup) {w : Fin k → List ℕ}
    (hw : IsCode w) :
    deframeOn R l (Space.ofWords R w) = ∑ S ∈ (l.toFinset.biUnion fun c => selfOn c w).powerset,
      (-1 : R) ^ S.card • Space.ofWords R (isolate w S) := by
  induction l generalizing w with
  | nil => simp [deframeOn, isolate_empty]
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    set L := (flat w).toFinset with hL
    set A := selfOn c w with hA
    set B := l.toFinset.biUnion fun d => selfOn d w with hB
    have hAL : A ⊆ L := fun a ha => List.mem_toFinset.mpr
      (mem_flat.mpr ⟨c, List.count_pos_iff.mp (by rw [mem_selfOn.mp ha]; omega)⟩)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨d, hd, had⟩ := mem_biUnion.mp hb
      exact notMem_of_count_eq_two hw (fun h : d = c => hl.1 (h ▸ List.mem_toFinset.mp hd))
        (mem_selfOn.mp ha) (List.count_pos_iff.mp (by rw [mem_selfOn.mp had]; omega))
    have hBself : ∀ S ⊆ B, S ⊆ selfLetters w := fun S hS a ha => by
      obtain ⟨d, -, had⟩ := mem_biUnion.mp (hS ha)
      exact mem_selfLetters.mpr ⟨d, mem_selfOn.mp had⟩
    rw [deframeOn, LinearMap.comp_apply, LinearMap.comp_apply, comul_ofWords R hw, comulWords,
      map_sum, map_sum,
      ← Finset.sum_subset (powerset_mono.mpr hAL) (fun J hJ hJA => by
        rw [TensorProduct.map_tmul, TensorProduct.lift.tmul,
          onlyOn_restrict R c _ hw (mem_powerset.mp hJ),
          if_neg fun h => hJA (mem_powerset.mpr h), LinearMap.map_zero₂])]
    rw [List.toFinset_cons, Finset.biUnion_insert, ← hA, ← hB]
    have hstep : ∀ J ∈ A.powerset,
        TensorProduct.lift (Space.connectedSum c) (TensorProduct.map
          (onlyOn R c fun j => (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ j)
          (deframeOn R l) (Space.ofWords R (restrict w J)
            ⊗ₜ[R] Space.ofWords R (restrict w (L \ J))))
          = ∑ S ∈ B.powerset, (-1 : R) ^ (J ∪ S).card • Space.ofWords R (isolate w (J ∪ S)) := by
      intro J hJ
      have hJA := mem_powerset.mp hJ
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul,
        onlyOn_restrict R c _ hw (hJA.trans hAL), if_pos hJA, ih hl.2 (hw.restrict _)]
      have hrest : restrict w (L \ J) = fun d => (w d).filter (· ∉ J) := by
        funext d
        refine List.filter_congr fun x hx => ?_
        have : x ∈ L := List.mem_toFinset.mpr (mem_flat.mpr ⟨d, hx⟩)
        simp [mem_sdiff, this]
      have hB' : (l.toFinset.biUnion fun d => selfOn d (restrict w (L \ J))) = B := by
        refine biUnion_congr rfl fun d hd => ?_
        ext a
        rw [mem_selfOn, mem_selfOn, hrest]
        by_cases haJ : a ∈ J
        · have h0 : (w d).count a = 0 := List.count_eq_zero.mpr (notMem_of_count_eq_two hw
            (fun h : d = c => hl.1 (h ▸ List.mem_toFinset.mp hd)) (mem_selfOn.mp (hJA haJ)))
          rw [h0, List.count_eq_zero.mpr fun h => by simpa [haJ] using List.of_mem_filter h]
        · rw [List.count_filter (by simpa using haJ)]
      rw [hB', map_sum]
      refine sum_congr rfl fun S hS => ?_
      have hpow : (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ J.card
          = (-1 : R) ^ J.card • Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ J.card := by
        rw [← neg_one_smul R (Space.of R (OnCircles.mk ![[0, 0]] (by decide))), smul_pow]
      rw [hrest, map_smul, hpow, map_smul, LinearMap.smul_apply,
        Space.ofWords_isolate_union R hw (fun a ha => mem_selfOn.mp (hJA ha))
          (hBself S (mem_powerset.mp hS)) (hAB.mono hJA (mem_powerset.mp hS)),
        card_union_of_disjoint (hAB.mono hJA (mem_powerset.mp hS)), smul_smul, ← pow_add,
        Nat.add_comm]
    rw [sum_congr rfl hstep, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun T => (T ∩ A, T ∩ B)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      exact mem_powerset.mpr (union_subset_union hp.1 hp.2)
    · intro T _
      exact mem_product.mpr
        ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      refine Prod.ext ?_ ?_
      · show (p.1 ∪ p.2) ∩ A = p.1
        rw [union_inter_distrib_right, inter_eq_left.mpr hp.1,
          disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hp.2), union_empty]
      · show (p.1 ∪ p.2) ∩ B = p.2
        rw [union_inter_distrib_right, inter_eq_left.mpr hp.2,
          disjoint_iff_inter_eq_empty.mp (hAB.mono_left hp.1), empty_union]
    · intro T hT
      show T ∩ A ∪ T ∩ B = T
      rw [← inter_union_distrib_left]
      exact inter_eq_left.mpr (mem_powerset.mp hT)
    · intro p _
      rfl

/-- The deframing operator through the coproduct. -/
theorem deframe_eq_deframeOn : deframe R k = deframeOn R (List.finRange k) := by
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [deframe_of, OnCircles.isolateSum_mk _ hw, ← Space.ofWords_of_isCode R hw,
    deframeOn_ofWords R (List.nodup_finRange k) hw]
  congr 2
  ext a
  rw [mem_selfLetters, mem_biUnion]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_toFinset.mpr (List.mem_finRange c), mem_selfOn.mpr hc⟩,
    fun ⟨c, _, hc⟩ => ⟨c, mem_selfOn.mp hc⟩⟩

/-- Scalar multiples of `onlyOn`, for families of scalars times one family. -/
theorem onlyOn_smul (c : Fin k) (r : R) (g : ℕ → V) :
    onlyOn R c (fun j => r • g j) = r • onlyOn R c g := by
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [← Space.ofWords_of_isCode R hw, LinearMap.smul_apply, onlyOn_ofWords R c _ hw,
    onlyOn_ofWords R c _ hw, onlyWords, onlyWords]
  split_ifs <;> simp

/-- The coefficient of one chord, as a multiple of a vector. -/
theorem onlyOn_const (c : Fin k) (v : V) :
    onlyOn R c (fun _ => v) = (LinearMap.id.smulRight v).comp (onlyOn R c fun _ => (1 : R)) := by
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [← Space.ofWords_of_isCode R hw, LinearMap.comp_apply, onlyOn_ofWords R c _ hw,
    onlyOn_ofWords R c _ hw, onlyWords, onlyWords]
  split_ifs <;> simp

/-- On the term of degree `m` of a group-like series the map that sees only the chords on the
circle `c` takes the value `x ^ m / m!` times `t ^ m`, where `x` is the coefficient of the chord
on `c` in degree one. -/
theorem onlyOn_pow_apply_of_comul {K : Type*} [Field K] [CharZero K] {A : Type*} [CommRing A]
    [Algebra K A] (G : Space.Completed K k)
    (h0 : (G 0 : Space K k) = Space.ofWords K fun _ => [])
    (hG : ∀ n, comul K k (G n : Space K k)
      = ∑ p ∈ antidiagonal n, (G p.1 : Space K k) ⊗ₜ[K] (G p.2 : Space K k))
    (c : Fin k) {x : K} (hx : onlyOn K c (fun _ => (1 : K)) (G 1 : Space K k) = x) (t : A)
    (m : ℕ) :
    onlyOn K c (fun j => t ^ j) (G m : Space K k) = (x ^ m / (m.factorial : K)) • t ^ m := by
  induction m with
  | zero =>
    rw [h0, onlyOn_ofWords K c _ (fun d a ha => absurd ha List.not_mem_nil), onlyWords,
      if_pos fun d _ => rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_smul]
    exact pow_zero t
  | succ m ih =>
    have h := mul'_map_onlyOn_comul K c t (G (m + 1) : Space K k)
    rw [hG, map_sum, map_sum, Finset.sum_eq_single (1, m)] at h
    · rw [TensorProduct.map_tmul, LinearMap.mul'_apply, ih,
        onlyOn_congr_of_mem_degree K c (g' := fun _ => t) (if_pos rfl) (G 1).2, onlyOn_const,
        LinearMap.comp_apply, hx, LinearMap.smulRight_apply, LinearMap.id_apply,
        onlyOn_congr_of_mem_degree K c (g := fun j => (j : K) • t ^ j)
          (g' := fun j => ((m + 1 : ℕ) : K) • t ^ j) rfl (G (m + 1)).2,
        onlyOn_smul, LinearMap.smul_apply, smul_mul_smul_comm, ← pow_succ'] at h
      have hne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr m.succ_ne_zero
      rw [← inv_smul_smul₀ hne (onlyOn K c (fun j => t ^ j) (G (m + 1) : Space K k)), ← h,
        smul_smul, Nat.factorial_succ]
      congr 1
      have hf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      push_cast at hne ⊢
      field_simp
      ring
    · rintro ⟨p, q⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p ≠ 1 := fun h1 => hne (Prod.ext h1 (by simp only at hp ⊢; omega))
      have h0' : onlyOn K c (fun j => if j = 1 then t else 0) (G p : Space K k) = 0 :=
        onlyOn_eq_zero_of_mem_degree K c (g := fun j => if j = 1 then t else 0)
          (by exact if_neg hp1) (G p).2
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply, h0', zero_mul]
    · intro hh
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm 1 m)) hh

/-- **The deframing of a group-like series.** If the coproduct of `G` is `G ⊗ G`, the term of
degree zero of `G` is the diagram without chords and `x c` is the coefficient in the term of
degree one of the chord with both feet on the circle `c`, then the deframing of `G` is the
connected sum of `G` with `exp (-x c Θ)` along every circle `c`. -/
theorem deframe_apply_of_comul {K : Type*} [Field K] [CharZero K] (G : Space.Completed K k)
    (h0 : (G 0 : Space K k) = Space.ofWords K fun _ => [])
    (hG : ∀ n, comul K k (G n : Space K k)
      = ∑ p ∈ antidiagonal n, (G p.1 : Space K k) ⊗ₜ[K] (G p.2 : Space K k))
    (x : Fin k → K) (hx : ∀ c, onlyOn K c (fun _ => (1 : K)) (G 1 : Space K k) = x c)
    (e : Fin k → Space.Completed K 1)
    (he : ∀ c n, (e c n : Space K 1) = (x c ^ n / (n.factorial : K)) •
      (-Space.of K (OnCircles.mk ![[0, 0]] (by decide))) ^ n) (n : ℕ) :
    deframe K k (G n) = ((List.finRange k).foldr
      (fun c y => Space.Completed.connectedSum c (e c) y) G n : Space K k) := by
  set t : Space K 1 := -Space.of K (OnCircles.mk ![[0, 0]] (by decide)) with ht
  have hval : ∀ c m, onlyOn K c (fun j => t ^ j) (G m : Space K k) = (e c m : Space K 1) :=
    fun c m => (onlyOn_pow_apply_of_comul G h0 hG c (hx c) t m).trans (he c m).symm
  have key : ∀ (l : List (Fin k)) (m : ℕ), deframeOn K l (G m : Space K k)
      = (l.foldr (fun c y => Space.Completed.connectedSum c (e c) y) G m : Space K k) := by
    intro l
    induction l with
    | nil => exact fun m => rfl
    | cons c l ih =>
      intro m
      rw [List.foldr_cons, Space.Completed.connectedSum_apply, deframeOn, LinearMap.comp_apply,
        LinearMap.comp_apply, hG, map_sum, map_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, hval, ih]
  rw [deframe_eq_deframeOn, key]

end ChordDiagram

end

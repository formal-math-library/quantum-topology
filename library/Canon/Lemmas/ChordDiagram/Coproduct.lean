/-
Part of the Canon library: the coproduct of chord diagrams.
-/
import Canon.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.Splice
import Canon.Lemmas.ChordDiagram.Deframe
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.UnitCounit

/-!
# The coproduct of chord diagrams

The facts about `ChordDiagram.comul` that are used to build on it.

* `ChordDiagram.Space.fourTerm_relation_filter`: forgetting chords turns a four-term relation
  into a four-term relation or into zero.
* `ChordDiagram.OnCircles.comulSum_mk`: the sum of the tensors of a diagram is read from any of
  its Gauss codes.
* `ChordDiagram.OnCircles.fourTerm_le_ker_comulSum`: the sums respect the four-term relations.
* `ChordDiagram.comul_of`, `ChordDiagram.comul_of_mk`: the values of the coproduct at the classes
  of the chord diagrams.
* `ChordDiagram.comm_comul`: the coproduct is cocommutative.
* `ChordDiagram.comul_mem_iSup_range_map`: the coproduct respects the grading.
* `ChordDiagram.lid_rTensor_counit_comul`: the counit law on one circle.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-! ### Words -/

/-- Inserting a letter at the place `i` of a word puts it between the first `i` letters and the
other letters. -/
theorem insertIdx_eq_take_append_cons_drop (l : List ℕ) {i : ℕ} (hi : i ≤ l.length) (b : ℕ) :
    l.insertIdx i b = l.take i ++ b :: l.drop i := by
  induction l generalizing i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    rfl
  | cons x t ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.insertIdx_succ_cons, ih (by simpa using hi)]
      rfl

/-- Keeping the letters that satisfy `p` in a word with a letter inserted: the letter is inserted
into the kept word, after the kept letters among those before it, if it satisfies `p`, and is
lost otherwise. -/
theorem filter_insertIdx (p : ℕ → Bool) (l : List ℕ) {i : ℕ} (hi : i ≤ l.length) (b : ℕ) :
    (l.insertIdx i b).filter p =
      if p b then (l.filter p).insertIdx ((l.take i).filter p).length b else l.filter p := by
  have h2 : l.filter p = (l.take i).filter p ++ (l.drop i).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  rw [insertIdx_eq_take_append_cons_drop l hi, List.filter_append, List.filter_cons]
  split_ifs with hb
  · rw [h2, insertIdx_eq_take_append_cons_drop _ (by rw [List.length_append]; omega),
      List.take_left' rfl, List.drop_left' rfl]
  · exact h2.symm

/-- The number of kept letters among the first `i + 1` letters of a word. -/
theorem length_filter_take_succ (p : ℕ → Bool) {l : List ℕ} {i a : ℕ} (h : l[i]? = some a) :
    ((l.take (i + 1)).filter p).length
      = ((l.take i).filter p).length + if p a then 1 else 0 := by
  rw [List.take_add_one, h, List.filter_append, List.length_append]
  by_cases ha : p a
  · simp [ha]
  · simp [ha]

/-- The number of kept letters among the first letters of a word grows with the number of
letters. -/
theorem length_filter_take_mono (p : ℕ → Bool) (l : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    ((l.take i).filter p).length ≤ ((l.take j).filter p).length :=
  ((List.take_prefix_take_left hij).filter p).length_le

/-- A kept letter stands in the kept word after the kept letters among those before it. -/
theorem getElem?_filter_of_getElem? (p : ℕ → Bool) {l : List ℕ} {i a : ℕ} (h : l[i]? = some a)
    (ha : p a) : (l.filter p)[((l.take i).filter p).length]? = some a := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  have h1 : l = l.take i ++ a :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons hi, (List.getElem?_eq_some_iff.mp h).2]
  have h2 : l.filter p = (l.take i).filter p ++ a :: (l.drop (i + 1)).filter p := by
    conv_lhs => rw [h1]
    rw [List.filter_append, List.filter_cons, if_pos ha]
  rw [h2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Keeping the letters that satisfy `p` turns a rotation of a word into a rotation of the kept
word. -/
theorem isRotated_filter (p : ℕ → Bool) {l l' : List ℕ} (h : l ~r l') :
    l.filter p ~r l'.filter p := by
  obtain ⟨n, rfl⟩ := h
  have h1 : l.filter p
      = (l.take (n % l.length)).filter p ++ (l.drop (n % l.length)).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append, h1]
  exact ⟨_, List.rotate_append_length_eq _ _⟩

/-! ### Families of words -/

/-- The concatenation of a family of words in which only the letters that satisfy `p` are
kept. -/
theorem flat_filter (p : ℕ → Bool) (w : Fin k → List ℕ) :
    flat (fun c => (w c).filter p) = (flat w).filter p := by
  unfold flat
  rw [List.filter_flatten, List.map_ofFn]
  rfl

/-- The number of occurrences of a letter in a family of words in which only the letters that
satisfy `p` are kept. -/
theorem count_flat_filter (p : ℕ → Bool) (w : Fin k → List ℕ) (a : ℕ) :
    (flat (fun c => (w c).filter p)).count a = if p a then (flat w).count a else 0 := by
  rw [flat_filter]
  split_ifs with h
  · exact List.count_filter h
  · exact List.count_eq_zero.mpr fun hmem => h (List.mem_filter.mp hmem).2

/-- Keeping the letters that satisfy `p` in a Gauss code gives a Gauss code. -/
theorem IsCode.filterWords {w : Fin k → List ℕ} (hw : IsCode w) (p : ℕ → Bool) :
    IsCode (fun c => (w c).filter p) := by
  rw [isCode_iff_flat] at hw ⊢
  intro a ha
  rw [flat_filter] at ha
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  rw [count_flat_filter, if_pos ha2]
  exact hw a ha1

/-- Keeping the chords of a set in a Gauss code gives a Gauss code. -/
theorem IsCode.restrict {w : Fin k → List ℕ} (hw : IsCode w) (J : Finset ℕ) :
    IsCode (restrict w J) :=
  hw.filterWords _

/-- Keeping the letters that satisfy `p`, among them `b`, in a Gauss code with one foot of `b`
missing gives a Gauss code with one foot of `b` missing. -/
theorem IsCodeMissing.filterWords {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b)
    {p : ℕ → Bool} (hb : p b) : IsCodeMissing (fun c => (w c).filter p) b := by
  refine ⟨?_, fun a ha hab => ?_⟩
  · rw [count_flat_filter, if_pos hb]
    exact hw.1
  · rw [flat_filter] at ha
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    rw [count_flat_filter, if_pos ha2]
    exact hw.2 a ha1 hab

/-- Keeping the letters that satisfy `p` in a family of words with a letter `b` inserted: if `b`
satisfies `p` it is inserted into the kept family, and otherwise it is lost. -/
theorem filter_insertAt (p : ℕ → Bool) (w : Fin k → List ℕ) (c : Fin k) {i : ℕ}
    (hi : i ≤ (w c).length) (b : ℕ) :
    (fun c' => (insertAt w c i b c').filter p) =
      if p b then insertAt (fun c' => (w c').filter p) c (((w c).take i).filter p).length b
      else fun c' => (w c').filter p := by
  split_ifs with hb
  · funext c'
    unfold insertAt
    by_cases hc : c' = c
    · subst hc
      rw [Function.update_self, Function.update_self, filter_insertIdx p _ hi, if_pos hb]
    · rw [Function.update_of_ne hc, Function.update_of_ne hc]
  · funext c'
    unfold insertAt
    by_cases hc : c' = c
    · subst hc
      rw [Function.update_self, filter_insertIdx p _ hi, if_neg hb]
    · rw [Function.update_of_ne hc]

variable (R : Type*) [CommRing R]

/-- The four-term relation after keeping the letters that satisfy `p`: in a Gauss code with one
foot of `b` missing, let `a` have feet at two different places. The four codes with the foot of
`b` put just before and just after each foot of `a`, in all of which only the letters that
satisfy `p` are then kept, have classes with alternating sum zero. -/
theorem Space.fourTerm_relation_filter (p : ℕ → Bool) {w : Fin k → List ℕ} {b : ℕ}
    (hw : IsCodeMissing w b) {a : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (h₁ : (w c₁)[i₁]? = some a)
    (h₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    Space.ofWords R (fun c => (insertAt w c₁ i₁ b c).filter p)
      - Space.ofWords R (fun c => (insertAt w c₁ (i₁ + 1) b c).filter p)
      + Space.ofWords R (fun c => (insertAt w c₂ i₂ b c).filter p)
      - Space.ofWords R (fun c => (insertAt w c₂ (i₂ + 1) b c).filter p) = 0 := by
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  rw [filter_insertAt p w c₁ hi₁.le, filter_insertAt p w c₁ (Nat.succ_le_of_lt hi₁),
    filter_insertAt p w c₂ hi₂.le, filter_insertAt p w c₂ (Nat.succ_le_of_lt hi₂)]
  by_cases hb : p b
  · rw [if_pos hb, if_pos hb, if_pos hb, if_pos hb, length_filter_take_succ p h₁,
      length_filter_take_succ p h₂]
    by_cases ha : p a
    · rw [if_pos ha]
      refine Space.fourTerm_relation R (hw.filterWords hb) (getElem?_filter_of_getElem? p h₁ ha)
        (getElem?_filter_of_getElem? p h₂ ha) ?_
      intro hcon
      obtain ⟨rfl, hj⟩ := Prod.mk.inj hcon
      have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
      rcases Nat.lt_or_gt_of_ne hi with hlt | hlt
      · have h3 := length_filter_take_mono p (w c₁) (Nat.succ_le_of_lt hlt)
        rw [length_filter_take_succ p h₁, if_pos ha] at h3
        omega
      · have h3 := length_filter_take_mono p (w c₁) (Nat.succ_le_of_lt hlt)
        rw [length_filter_take_succ p h₂, if_pos ha] at h3
        omega
    · rw [if_neg ha, add_zero, add_zero]
      abel
  · rw [if_neg hb, if_neg hb, if_neg hb, if_neg hb]
    abel

/-! ### The sum of the tensors -/

/-- In a family of words whose letters lie in `L`, keeping the letters of `L` that are not in `J`
is keeping the letters that are not in `J`. -/
theorem restrict_sdiff_of_forall_mem {w : Fin k → List ℕ} {L : Finset ℕ}
    (hL : ∀ x ∈ flat w, x ∈ L) (J : Finset ℕ) :
    restrict w (L \ J) = fun c => (w c).filter (· ∉ J) := by
  funext c
  unfold restrict
  refine List.filter_congr fun x hx => ?_
  have hx' : x ∈ L := hL x (mem_flat.mpr ⟨c, hx⟩)
  simp [hx']

/-- The sum of the tensors does not change when the words are rotated. -/
theorem comulWords_rotate (w : Fin k → List ℕ) (r : Fin k → ℕ) :
    comulWords R (fun c => (w c).rotate (r c)) = comulWords R w := by
  have hL : (flat fun c => (w c).rotate (r c)).toFinset = (flat w).toFinset := by
    ext x
    rw [List.mem_toFinset, List.mem_toFinset]
    exact mem_flat_of_isRotated fun c => ⟨r c, rfl⟩
  unfold comulWords
  rw [hL]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1 <;> exact Space.ofWords_of_isRotated R fun c => isRotated_filter _ ⟨r c, rfl⟩

/-- The sum of the tensors does not change when the letters are renamed injectively. -/
theorem comulWords_map (w : Fin k → List ℕ) (g : ℕ → ℕ)
    (hg : ∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) :
    comulWords R (fun c => (w c).map g) = comulWords R w := by
  classical
  have hL : (flat fun c => (w c).map g).toFinset = (flat w).toFinset.image g := by
    ext x
    rw [flat_map, List.mem_toFinset, List.mem_map, Finset.mem_image]
    simp only [List.mem_toFinset]
  have hinj : Set.InjOn g ((flat w).toFinset : Set ℕ) := fun a ha b hb h =>
    hg a (List.mem_toFinset.mp (Finset.mem_coe.mp ha)) b
      (List.mem_toFinset.mp (Finset.mem_coe.mp hb)) h
  -- the class of a renamed family in which the letters with names in the image of `J` are kept
  have key : ∀ J ⊆ (flat w).toFinset,
      Space.ofWords R (restrict (fun c => (w c).map g) (J.image g))
        = Space.ofWords R (restrict w J) := by
    intro J hJ
    have h1 : restrict (fun c => (w c).map g) (J.image g)
        = fun c => ((restrict w J) c).map g := by
      funext c
      unfold restrict
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun x hx => ?_
      have hx' : x ∈ (flat w).toFinset := List.mem_toFinset.mpr (mem_flat.mpr ⟨c, hx⟩)
      simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ => hinj (hJ hy) hx' hyx ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    rw [h1]
    refine Space.ofWords_map R _ g fun a ha b hb h => hg a ?_ b ?_ h
    · obtain ⟨c, hc⟩ := mem_flat.mp ha
      exact mem_flat.mpr ⟨c, (List.mem_filter.mp hc).1⟩
    · obtain ⟨c, hc⟩ := mem_flat.mp hb
      exact mem_flat.mpr ⟨c, (List.mem_filter.mp hc).1⟩
  unfold comulWords
  rw [hL, Finset.powerset_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun J hJ => ?_
    have hJ' := Finset.mem_powerset.mp hJ
    rw [← Finset.image_sdiff_of_injOn hinj hJ', key J hJ', key _ Finset.sdiff_subset]
  · intro J hJ J' hJ' h
    have hJs := Finset.mem_powerset.mp (Finset.mem_coe.mp hJ)
    have hJs' := Finset.mem_powerset.mp (Finset.mem_coe.mp hJ')
    have h' : J.image g = J'.image g := h
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h' ▸ Finset.mem_image_of_mem g hx)
      exact hinj (hJs' hy) (hJs hx) hyx ▸ hy
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h'.symm ▸ Finset.mem_image_of_mem g hx)
      exact hinj (hJs hy) (hJs' hx) hyx ▸ hy

/-- The sum of the tensors of a chord diagram is the sum of the tensors of any of its Gauss
codes. -/
theorem OnCircles.comulSum_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).comulSum = comulWords R w :=
  OnCircles.lift_mk (comulWords R) (fun w r _ => comulWords_rotate R w r)
    (fun w g _ hg => comulWords_map R w g hg) hw

/-- The sums of the tensors respect the four-term relations: in a Gauss code with one foot of `b`
missing, let `a` have feet at two different places. The sums of the four codes with the foot of
`b` put just before and just after each foot of `a` have alternating sum zero. -/
theorem comulWords_fourTerm {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) {a : ℕ}
    {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (h₁ : (w c₁)[i₁]? = some a) (h₂ : (w c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    comulWords R (insertAt w c₁ i₁ b) - comulWords R (insertAt w c₁ (i₁ + 1) b)
      + comulWords R (insertAt w c₂ i₂ b) - comulWords R (insertAt w c₂ (i₂ + 1) b) = 0 := by
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  have hbw : b ∈ flat w := List.count_pos_iff.mp (by rw [hw.1]; exact Nat.one_pos)
  have hL : ∀ (c : Fin k) (i : ℕ), i ≤ (w c).length →
      (flat (insertAt w c i b)).toFinset = (flat w).toFinset := by
    intro c i hi
    ext x
    rw [List.mem_toFinset, List.mem_toFinset, mem_flat_insertAt w c hi]
    exact ⟨fun h => h.elim (fun h => h ▸ hbw) id, Or.inr⟩
  have hmem : ∀ (c : Fin k) (i : ℕ), i ≤ (w c).length →
      ∀ x ∈ flat (insertAt w c i b), x ∈ (flat w).toFinset := by
    intro c i hi x hx
    rw [← hL c i hi]
    exact List.mem_toFinset.mpr hx
  unfold comulWords
  rw [hL c₁ i₁ hi₁.le, hL c₁ (i₁ + 1) (Nat.succ_le_of_lt hi₁), hL c₂ i₂ hi₂.le,
    hL c₂ (i₂ + 1) (Nat.succ_le_of_lt hi₂), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [restrict_sdiff_of_forall_mem (hmem c₁ i₁ hi₁.le),
    restrict_sdiff_of_forall_mem (hmem c₁ (i₁ + 1) (Nat.succ_le_of_lt hi₁)),
    restrict_sdiff_of_forall_mem (hmem c₂ i₂ hi₂.le),
    restrict_sdiff_of_forall_mem (hmem c₂ (i₂ + 1) (Nat.succ_le_of_lt hi₂))]
  by_cases hb : b ∈ J
  · have e : ∀ (c : Fin k) (i : ℕ), i ≤ (w c).length →
        (fun c' => (insertAt w c i b c').filter (· ∉ J)) = fun c' => (w c').filter (· ∉ J) := by
      intro c i hi
      rw [filter_insertAt _ w c hi, if_neg (by simpa using hb)]
    rw [e c₁ i₁ hi₁.le, e c₁ (i₁ + 1) (Nat.succ_le_of_lt hi₁), e c₂ i₂ hi₂.le,
      e c₂ (i₂ + 1) (Nat.succ_le_of_lt hi₂), ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul,
      ← TensorProduct.sub_tmul]
    have h := Space.fourTerm_relation_filter R (fun x => decide (x ∈ J)) hw h₁ h₂ hne
    unfold restrict
    rw [h, TensorProduct.zero_tmul]
  · have e : ∀ (c : Fin k) (i : ℕ), i ≤ (w c).length →
        restrict (insertAt w c i b) J = restrict w J := by
      intro c i hi
      unfold restrict
      rw [filter_insertAt _ w c hi, if_neg (by simpa using hb)]
    rw [e c₁ i₁ hi₁.le, e c₁ (i₁ + 1) (Nat.succ_le_of_lt hi₁), e c₂ i₂ hi₂.le,
      e c₂ (i₂ + 1) (Nat.succ_le_of_lt hi₂), ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add,
      ← TensorProduct.tmul_sub,
      Space.fourTerm_relation_filter R (fun x => decide (x ∉ J)) hw h₁ h₂ hne,
      TensorProduct.tmul_zero]

/-! ### The coproduct -/

/-- The sums of the tensors, extended linearly to the free module on the diagrams, vanish on the
four-term relations. -/
theorem OnCircles.fourTerm_le_ker_comulSum :
    fourTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R
        (OnCircles.comulSum : OnCircles k → Space R k ⊗[R] Space R k)) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  rw [OnCircles.comulSum_mk, OnCircles.comulSum_mk, OnCircles.comulSum_mk,
    OnCircles.comulSum_mk]
  exact comulWords_fourTerm R (IsCodeMissing.of_isCode_insertAt hi₁.le k₁) h₁ h₂ hne

/-- The coproduct sends the class of a diagram to the sum of the tensors of the diagram. -/
theorem comul_of (D : OnCircles k) : comul R k (Space.of R D) = D.comulSum := by
  have h : comul R k (Space.of R D)
      = Finsupp.linearCombination R OnCircles.comulSum (single D (1 : R)) :=
    LinearMap.liftQOrZero_mk (OnCircles.fourTerm_le_ker_comulSum R) _
  rw [h, Finsupp.linearCombination_single, one_smul]

/-- The formula for the coproduct: the class of the diagram with the Gauss code `w` is sent to
the sum, over all sets `J` of letters of `w`, of the tensors of the class of the diagram in which
the chords of `J` are kept and the class of the diagram in which the other chords are kept. -/
theorem comul_of_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    comul R k (Space.of R (OnCircles.mk w hw))
      = ∑ J ∈ (flat w).toFinset.powerset,
          Space.of R (OnCircles.mk (restrict w J) (hw.restrict J))
            ⊗ₜ[R] Space.of R
              (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _)) := by
  rw [comul_of, OnCircles.comulSum_mk R hw]
  unfold comulWords
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Space.ofWords_of_isCode R (hw.restrict J), Space.ofWords_of_isCode R (hw.restrict _)]

/-- The coproduct is cocommutative: exchanging the two factors does not change it. -/
theorem comm_comul (x : Space R k) :
    TensorProduct.comm R (Space R k) (Space R k) (comul R k x) = comul R k x := by
  have h : (TensorProduct.comm R (Space R k) (Space R k)).toLinearMap ∘ₗ comul R k
      = comul R k := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, comul_of, OnCircles.comulSum_mk R hw]
    unfold comulWords
    rw [map_sum]
    refine Finset.sum_nbij' (fun J => (flat w).toFinset \ J) (fun J => (flat w).toFinset \ J)
      (fun J _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun J _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ))
      (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)) fun J hJ => ?_
    rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)]
  exact LinearMap.congr_fun h x

/-- In a Gauss code, the kept word of a set `J` of its chords has two letters for each chord of
`J`. -/
theorem length_flat_restrict {w : Fin k → List ℕ} (hw : IsCode w) {J : Finset ℕ}
    (hJ : J ⊆ (flat w).toFinset) : (flat (restrict w J)).length = 2 * J.card := by
  have h1 : flat (restrict w J) = (flat w).filter (· ∈ J) := flat_filter _ w
  have h2 : ((flat w).filter (· ∈ J)).toFinset = J := by
    ext x
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hJ h), h⟩⟩
  rw [h1, ← List.sum_toFinset_count_eq_length, h2, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [List.count_filter (by simpa using ha)]
  exact isCode_iff_flat.mp hw a (List.mem_toFinset.mp (hJ ha))

/-- The diagram that keeps the set `J` of chords of a diagram has `|J|` chords. -/
theorem OnCircles.order_mk_restrict {w : Fin k → List ℕ} (hw : IsCode w) {J : Finset ℕ}
    (hJ : J ⊆ (flat w).toFinset) :
    (OnCircles.mk (restrict w J) (hw.restrict J)).order = J.card := by
  rw [OnCircles.order_mk, ← length_flat, length_flat_restrict hw hJ,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Keeping all the chords of a Gauss code does not change it. -/
theorem restrict_toFinset_flat (w : Fin k → List ℕ) : restrict w (flat w).toFinset = w := by
  funext c
  unfold restrict
  refine List.filter_eq_self.mpr fun x hx => ?_
  simpa using mem_flat.mpr ⟨c, hx⟩

/-- The number of chords of a diagram is the number of letters of any of its Gauss codes. -/
theorem OnCircles.order_mk_eq_card {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).order = (flat w).toFinset.card := by
  have h := OnCircles.order_mk_restrict hw (Finset.Subset.refl (flat w).toFinset)
  simp only [restrict_toFinset_flat] at h
  exact h

/-- The coproduct respects the grading: it sends the part of degree `n` into the sum of the
tensor products of the parts of degrees `p` and `n - p`. -/
theorem comul_mem_iSup_range_map {n : ℕ} {x : Space R k} (hx : x ∈ Space.degree R k n) :
    comul R k x ∈ ⨆ p : Fin (n + 1), LinearMap.range
      (TensorProduct.map (Space.degree R k p).subtype (Space.degree R k (n - p)).subtype) := by
  refine Submodule.span_induction (p := fun x _ => comul R k x ∈ ⨆ p : Fin (n + 1),
    LinearMap.range (TensorProduct.map (Space.degree R k p).subtype
      (Space.degree R k (n - p)).subtype)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hn : (flat w).toFinset.card = n := by
      rw [← OnCircles.order_mk_eq_card hw]
      exact hD
    rw [comul_of_mk R hw]
    refine Submodule.sum_mem _ fun J hJ => ?_
    have hJ' := Finset.mem_powerset.mp hJ
    have hcard : J.card ≤ n := hn ▸ Finset.card_le_card hJ'
    refine Submodule.mem_iSup_of_mem ⟨J.card, Nat.lt_succ_of_le hcard⟩ ?_
    have h1 : Space.of R (OnCircles.mk (restrict w J) (hw.restrict J))
        ∈ Space.degree R k J.card := by
      have h := Space.of_mem_degree R (OnCircles.mk (restrict w J) (hw.restrict J))
      rwa [OnCircles.order_mk_restrict hw hJ'] at h
    have h2 : Space.of R (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _))
        ∈ Space.degree R k (n - J.card) := by
      have h := Space.of_mem_degree R
        (OnCircles.mk (restrict w ((flat w).toFinset \ J)) (hw.restrict _))
      rwa [OnCircles.order_mk_restrict hw Finset.sdiff_subset, Finset.card_sdiff_of_subset hJ',
        hn] at h
    exact ⟨⟨_, h1⟩ ⊗ₜ[R] ⟨_, h2⟩, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- The counit law on one circle: applying the counit to the first factor of the coproduct gives
the element back. -/
theorem lid_rTensor_counit_comul (x : Space R 1) :
    TensorProduct.lid R (Space R 1)
      (LinearMap.rTensor (Space R 1) (Space.unitCounit R).2 (comul R 1 x)) = x := by
  have h : (TensorProduct.lid R (Space R 1)).toLinearMap
      ∘ₗ LinearMap.rTensor (Space R 1) (Space.unitCounit R).2 ∘ₗ comul R 1 = LinearMap.id := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_of_mk R hw, map_sum, map_sum,
      LinearMap.id_apply, Finset.sum_eq_single ∅]
    · rw [LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        Space.unitCounit_snd_of, OnCircles.order_mk_restrict hw (Finset.empty_subset _),
        Finset.card_empty, if_pos rfl, one_smul]
      congr 2
      rw [Finset.sdiff_empty, restrict_toFinset_flat]
    · intro J hJ hne
      rw [LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        Space.unitCounit_snd_of, OnCircles.order_mk_restrict hw (Finset.mem_powerset.mp hJ),
        if_neg (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)), zero_smul]
    · intro h
      exact absurd (Finset.empty_mem_powerset _) h
  exact LinearMap.congr_fun h x

end ChordDiagram

end

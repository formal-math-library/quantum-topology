/-
The chord diagram of a configuration of chords depends only on the cyclic order of the feet.
-/
import Canon.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.Endpoints
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The chord diagram of a configuration of chords and the order of the feet

General facts about `ChordDiagram.ofEndpoints`, for use in proofs.

* `ChordDiagram.ofEndpoints_congr`: two configurations whose feet lie on the same circles and
  come in the same order along each circle have the same chord diagram;
  `ChordDiagram.ofEndpoints_strictMono`: invariance under increasing changes of coordinate.
* `ChordDiagram.ofEndpoints_toIcoMod`: the base point of each circle is irrelevant.
* `ChordDiagram.ofEndpoints_relabel`: for pairwise distinct feet, the numbering of the chords
  and the order of the two feet of a chord are irrelevant.
-/

namespace ChordDiagram

variable {k m : ℕ}

/-! ### Insertion sort -/

/-- Insertion sort only looks at the truth values of the relation on the members of the list. -/
theorem insertionSort_congr {α : Type*} {r s : α → α → Prop} [DecidableRel r]
    [DecidableRel s] (l : List α) (h : ∀ a ∈ l, ∀ b ∈ l, r a b ↔ s a b) :
    l.insertionSort r = l.insertionSort s := by
  have h1 := List.map_insertionSort r s id l h
  simpa using h1

/-- Inserting an element that comes after all the members of a first block. -/
theorem orderedInsert_append_left {α : Type*} (r : α → α → Prop) [DecidableRel r] (a : α)
    (A B : List α) (h : ∀ x ∈ A, ¬ r a x) :
    (A ++ B).orderedInsert r a = A ++ B.orderedInsert r a := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.cons_append, List.orderedInsert_of_not_le _ _ (h x List.mem_cons_self),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.cons_append]

/-- Inserting an element that comes before all the members of a second block. -/
theorem orderedInsert_append_right {α : Type*} (r : α → α → Prop) [DecidableRel r] (a : α)
    (A B : List α) (h : ∀ b ∈ B, r a b) :
    (A ++ B).orderedInsert r a = A.orderedInsert r a ++ B := by
  induction A with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B =>
      rw [List.nil_append, List.orderedInsert_cons_of_le _ _ (h b List.mem_cons_self)]
      rfl
  | cons x A ih =>
    by_cases hx : r a x
    · rw [List.cons_append, List.orderedInsert_cons_of_le _ _ hx,
        List.orderedInsert_cons_of_le _ _ hx]
      rfl
    · rw [List.cons_append, List.orderedInsert_of_not_le _ _ hx,
        List.orderedInsert_of_not_le _ _ hx, ih, List.cons_append]

/-- If every member of a list on which `p` fails comes strictly before every member on which `p`
holds, then sorting the list amounts to sorting the two kinds of members separately. -/
theorem insertionSort_eq_append {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a = false → p b = true → r a b ∧ ¬ r b a) :
    l.insertionSort r =
      (l.filter fun x => !p x).insertionSort r ++ (l.filter p).insertionSort r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.insertionSort_cons, ih']
    cases hpa : p a
    · rw [List.filter_cons_of_pos (by simp [hpa]), List.filter_cons_of_neg (by simp [hpa]),
        List.insertionSort_cons]
      refine orderedInsert_append_right r a _ _ fun b hb => ?_
      rw [List.mem_insertionSort, List.mem_filter] at hb
      exact (h a List.mem_cons_self b (List.mem_cons_of_mem _ hb.1) hpa hb.2).1
    · rw [List.filter_cons_of_neg (by simp [hpa]), List.filter_cons_of_pos (by simp [hpa]),
        List.insertionSort_cons]
      refine orderedInsert_append_left r a _ _ fun x hx => ?_
      rw [List.mem_insertionSort, List.mem_filter] at hx
      exact (h x (List.mem_cons_of_mem _ hx.1) a List.mem_cons_self (by simpa using hx.2) hpa).2

/-! ### The diagram depends only on the order of the feet along each circle -/

/-- Two configurations whose feet lie on the same circles and come in the same order along each
circle have the same words. -/
theorem endpointWords_congr {e e' : Fin m → Bool → Fin k × ℝ}
    (h1 : ∀ j s, (e j s).1 = (e' j s).1)
    (h2 : ∀ j s j' s', (e j s).1 = (e j' s').1 →
      ((e j s).2 ≤ (e j' s').2 ↔ (e' j s).2 ≤ (e' j' s').2)) (c : Fin k) :
    endpointWords e c = endpointWords e' c := by
  unfold endpointWords
  have hf : (fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c)) =
      fun x => decide ((e' x.1 x.2).1 = c) := by
    funext x
    rw [h1]
  rw [hf]
  congr 1
  refine insertionSort_congr _ fun a ha b hb => ?_
  rw [List.mem_filter] at ha hb
  have ha' : (e' a.1 a.2).1 = c := by simpa using ha.2
  have hb' : (e' b.1 b.2).1 = c := by simpa using hb.2
  exact h2 a.1 a.2 b.1 b.2 (by rw [h1, h1, ha', hb'])

/-- The diagram of a configuration whose words are known. -/
theorem ofEndpoints_eq_mk {e : Fin m → Bool → Fin k × ℝ} {w : Fin k → List ℕ}
    (hw : IsCode w) (h : ∀ c, endpointWords e c = w c) : ofEndpoints e = OnCircles.mk w hw :=
  Subtype.ext (congrArg codes (funext h))

/-- Two configurations whose feet lie on the same circles and come in the same order along each
circle have the same chord diagram. -/
theorem ofEndpoints_congr {e e' : Fin m → Bool → Fin k × ℝ}
    (h1 : ∀ j s, (e j s).1 = (e' j s).1)
    (h2 : ∀ j s j' s', (e j s).1 = (e j' s').1 →
      ((e j s).2 ≤ (e j' s').2 ↔ (e' j s).2 ≤ (e' j' s').2)) :
    ofEndpoints e = ofEndpoints e' :=
  ofEndpoints_eq_mk _ fun c => endpointWords_congr h1 h2 c

/-- The chord diagram does not change when each circle is reparametrized by a strictly increasing
function: it is invariant under the orientation preserving changes of coordinate. -/
theorem ofEndpoints_strictMono (e : Fin m → Bool → Fin k × ℝ) (φ : Fin k → ℝ → ℝ)
    (hφ : ∀ c, StrictMono (φ c)) :
    ofEndpoints (fun j s => ((e j s).1, φ (e j s).1 (e j s).2)) = ofEndpoints e := by
  refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' h => ?_
  have h' : (e j s).1 = (e j' s').1 := h
  show φ (e j s).1 (e j s).2 ≤ φ (e j' s').1 (e j' s').2 ↔ _
  rw [← h']
  exact (hφ _).le_iff_le

/-! ### The base point of a circle -/

/-- Cutting a circle of length `T` at another point: if the feet of `e` on the circle `c` have
coordinates in `[0, T)`, and `e'` has the same feet with the coordinates below `σ` increased by
`T` (and all coordinates shifted by a constant `d`), then the word of `e'` on `c` is a rotation of
the word of `e`. -/
theorem isRotated_endpointWords {e e' : Fin m → Bool → Fin k × ℝ}
    (h1 : ∀ j s, (e j s).1 = (e' j s).1) (c : Fin k) {σ T d : ℝ}
    (hlo : ∀ j s, (e j s).1 = c → 0 ≤ (e j s).2)
    (hhi : ∀ j s, (e j s).1 = c → (e j s).2 < T)
    (h2 : ∀ j s, (e j s).1 = c →
      (e' j s).2 = (if (e j s).2 < σ then (e j s).2 + T else (e j s).2) + d) :
    endpointWords e c ~r endpointWords e' c := by
  unfold endpointWords
  have hf : (fun x : Fin m × Bool => decide ((e' x.1 x.2).1 = c)) =
      fun x => decide ((e x.1 x.2).1 = c) := by
    funext x
    rw [h1]
  rw [hf]
  set L := ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
    fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c) with hL
  have hmem : ∀ x ∈ L, (e x.1 x.2).1 = c := by
    intro x hx
    rw [hL, List.mem_filter] at hx
    simpa using hx.2
  set p : Fin m × Bool → Bool := fun x => decide ((e x.1 x.2).2 < σ) with hp
  have hpt : ∀ x, p x = true ↔ (e x.1 x.2).2 < σ := fun x => by simp [hp]
  have hpf : ∀ x, p x = false ↔ σ ≤ (e x.1 x.2).2 := fun x => by simp [hp]
  -- the word of `e`: the feet before the cut, then the others
  have hr : L.insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) =
      (L.filter p).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) ++
        (L.filter fun x => !p x).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) := by
    have h := insertionSort_eq_append (fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2)
      (fun x => !p x) L (fun a _ b _ ha hb => by
        have ha' : (e a.1 a.2).2 < σ := (hpt a).1 (by simpa using ha)
        have hb' : σ ≤ (e b.1 b.2).2 := (hpf b).1 (by simpa using hb)
        exact ⟨by linarith, by linarith⟩)
    simpa using h
  -- the word of `e'`: the others first, then the feet before the cut
  have hs : L.insertionSort (fun x y => (e' x.1 x.2).2 ≤ (e' y.1 y.2).2) =
      (L.filter fun x => !p x).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) ++
        (L.filter p).insertionSort (fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2) := by
    have h := insertionSort_eq_append (fun x y : Fin m × Bool => (e' x.1 x.2).2 ≤ (e' y.1 y.2).2)
      p L (fun a ha b hb hpa hpb => by
        have ha' : σ ≤ (e a.1 a.2).2 := (hpf a).1 hpa
        have hb' : (e b.1 b.2).2 < σ := (hpt b).1 hpb
        have e1 := h2 a.1 a.2 (hmem a ha)
        have e2 := h2 b.1 b.2 (hmem b hb)
        rw [if_neg (not_lt.2 ha')] at e1
        rw [if_pos hb'] at e2
        have h3 := hhi a.1 a.2 (hmem a ha)
        have h4 := hlo b.1 b.2 (hmem b hb)
        exact ⟨by linarith, by linarith⟩)
    rw [h]
    congr 1
    · refine insertionSort_congr _ fun a ha b hb => ?_
      rw [List.mem_filter] at ha hb
      have e1 := h2 a.1 a.2 (hmem a ha.1)
      have e2 := h2 b.1 b.2 (hmem b hb.1)
      rw [if_neg (not_lt.2 ((hpf a).1 (by simpa using ha.2)))] at e1
      rw [if_neg (not_lt.2 ((hpf b).1 (by simpa using hb.2)))] at e2
      rw [e1, e2]
      exact add_le_add_iff_right d
    · refine insertionSort_congr _ fun a ha b hb => ?_
      rw [List.mem_filter] at ha hb
      have e1 := h2 a.1 a.2 (hmem a ha.1)
      have e2 := h2 b.1 b.2 (hmem b hb.1)
      rw [if_pos ((hpt a).1 ha.2)] at e1
      rw [if_pos ((hpt b).1 hb.2)] at e2
      rw [e1, e2]
      constructor <;> intro h5 <;> linarith
  rw [hr, hs]
  exact List.isRotated_append.map _

/-- The representative of a real number modulo `T` in the window of length `T` that starts at a
point `σ` of `[0, T)`, in terms of its representative in `[0, T)`. -/
theorem toIcoMod_eq_ite {T : ℝ} (hT : 0 < T) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < T) (y : ℝ) :
    toIcoMod hT σ y =
      if toIcoMod hT 0 y < σ then toIcoMod hT 0 y + T else toIcoMod hT 0 y := by
  have hm := toIcoMod_mem_Ico' hT y
  have hy := toIcoMod_add_toIcoDiv_zsmul hT 0 y
  rw [toIcoMod_eq_iff]
  split_ifs with h
  · refine ⟨⟨by linarith [hm.1], by linarith⟩, toIcoDiv hT 0 y - 1, ?_⟩
    rw [sub_smul, one_smul]
    linarith
  · exact ⟨⟨not_lt.1 h, by linarith [hm.2]⟩, toIcoDiv hT 0 y, hy.symm⟩

/-- **The base point of each circle is irrelevant.** Let the circles have length `T` and let the
feet be given by arbitrary real coordinates, read modulo `T`. Choosing on every circle `c` the
representatives of the coordinates in the window `[s c, s c + T)` gives the same chord diagram
for every choice of the starting points `s c`: the diagram depends only on the cyclic order of
the feet. -/
theorem ofEndpoints_toIcoMod {T : ℝ} (hT : 0 < T) (e : Fin m → Bool → Fin k × ℝ)
    (s : Fin k → ℝ) :
    ofEndpoints (fun j b => ((e j b).1, toIcoMod hT (s (e j b).1) (e j b).2)) =
      ofEndpoints (fun j b => ((e j b).1, toIcoMod hT 0 (e j b).2)) := by
  unfold ofEndpoints
  refine OnCircles.mk_eq_of_isRotated _ _ fun c => ?_
  refine isRotated_endpointWords (e := fun j b => ((e j b).1, toIcoMod hT 0 (e j b).2))
    (e' := fun j b => ((e j b).1, toIcoMod hT (s (e j b).1) (e j b).2)) (fun _ _ => rfl) c
    (σ := toIcoMod hT 0 (s c)) (T := T) (d := toIcoDiv hT 0 (s c) • T)
    (fun j b _ => (toIcoMod_mem_Ico' hT _).1) (fun j b _ => (toIcoMod_mem_Ico' hT _).2)
    fun j b hjb => ?_
  have hjb' : (e j b).1 = c := hjb
  show toIcoMod hT (s (e j b).1) (e j b).2 = _
  rw [hjb', ← toIcoMod_eq_ite hT (toIcoMod_mem_Ico' hT (s c)).1 (toIcoMod_mem_Ico' hT (s c)).2,
    ← toIcoMod_add_zsmul', toIcoMod_add_toIcoDiv_zsmul]

/-! ### The numbering of the chords and the order of the two feet of a chord -/

/-- Renaming the chords by a permutation `σ` and exchanging the two feet of some chords changes
the words of a configuration with pairwise distinct feet only by the renaming of the letters. -/
theorem endpointWords_relabel (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s')
    (σ : Equiv.Perm (Fin m)) (f : Fin m → Bool) (c : Fin k) :
    endpointWords e c =
      (endpointWords (fun j s => e (σ j) (xor (f j) s)) c).map
        fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n := by
  set Φ : Fin m × Bool → Fin m × Bool := fun x => (σ x.1, xor (f x.1) x.2) with hΦ
  have hΦinj : Function.Injective Φ := by
    rintro ⟨j, s⟩ ⟨j', s'⟩ h
    have h1 : σ j = σ j' := congrArg Prod.fst h
    have h2 : xor (f j) s = xor (f j') s' := congrArg Prod.snd h
    have h3 : j = j' := σ.injective h1
    subst h3
    have h4 : s = s' := by
      revert h2
      cases f j <;> cases s <;> cases s' <;> simp
    rw [h4]
  have hΦsurj : Function.Surjective Φ := by
    rintro ⟨j, s⟩
    refine ⟨(σ.symm j, xor (f (σ.symm j)) s), ?_⟩
    simp only [hΦ, Equiv.apply_symm_apply]
    congr 1
    cases f (σ.symm j) <;> cases s <;> rfl
  set F := (List.finRange m).flatMap fun j : Fin m => [(j, false), (j, true)] with hF
  have hperm : List.Perm (F.map Φ) F := by
    rw [List.perm_ext_iff_of_nodup ((nodup_allFeet).map hΦinj) nodup_allFeet]
    intro x
    refine ⟨fun _ => mem_allFeet x, fun _ => ?_⟩
    obtain ⟨y, rfl⟩ := hΦsurj x
    exact List.mem_map_of_mem (mem_allFeet y)
  unfold endpointWords
  rw [List.map_map]
  set r : Fin m × Bool → Fin m × Bool → Prop := fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2
    with hr
  have htot : Std.Total r := ⟨fun a b => le_total _ _⟩
  have htrans : IsTrans (Fin m × Bool) r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  set L' := F.filter fun x : Fin m × Bool => decide ((e (σ x.1) (xor (f x.1) x.2)).1 = c)
    with hL'
  have H1 : (L'.insertionSort fun x y : Fin m × Bool =>
      (e (σ x.1) (xor (f x.1) x.2)).2 ≤ (e (σ y.1) (xor (f y.1) y.2)).2).map Φ =
      (L'.map Φ).insertionSort r :=
    List.map_insertionSort _ r Φ L' fun _ _ _ _ => Iff.rfl
  have H2 : List.Perm (L'.map Φ)
      (F.filter fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c)) := by
    have h1 : L'.map Φ =
        (F.map Φ).filter fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c) := by
      rw [List.filter_map]
      rfl
    rw [h1]
    exact hperm.filter _
  have H3 : (L'.map Φ).insertionSort r =
      (F.filter fun x : Fin m × Bool => decide ((e x.1 x.2).1 = c)).insertionSort r := by
    refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_)
      (List.pairwise_insertionSort r _) (List.pairwise_insertionSort r _)
      (((List.perm_insertionSort r _).trans H2).trans (List.perm_insertionSort r _).symm)
    rw [List.mem_insertionSort] at ha hb
    have ha' : (e a.1 a.2).1 = c := by
      have := (H2.mem_iff.1 ha)
      rw [List.mem_filter] at this
      simpa using this.2
    have hb' : (e b.1 b.2).1 = c := by
      rw [List.mem_filter] at hb
      simpa using hb.2
    have hkey : (e a.1 a.2).2 = (e b.1 b.2).2 := le_antisymm hab hba
    have := hinj a.1 a.2 b.1 b.2 (Prod.ext (ha'.trans hb'.symm) hkey)
    exact Prod.ext this.1 this.2
  have H4 : ((fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n) ∘ fun x : Fin m × Bool =>
      (x.1 : ℕ)) = (fun x : Fin m × Bool => (x.1 : ℕ)) ∘ Φ := by
    funext x
    simp [hΦ]
  rw [H4, ← List.map_map, H1, H3]

/-- **The numbering of the chords and the order of the two feet of a chord are irrelevant.** For
a configuration with pairwise distinct feet, renaming the chords by a permutation and exchanging
the two feet of some chords does not change the chord diagram. -/
theorem ofEndpoints_relabel (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s')
    (σ : Equiv.Perm (Fin m)) (f : Fin m → Bool) :
    ofEndpoints (fun j s => e (σ j) (xor (f j) s)) = ofEndpoints e := by
  have hw' := isCode_endpointWords fun j s => e (σ j) (xor (f j) s)
  have hlt : ∀ x ∈ flat (endpointWords fun j s => e (σ j) (xor (f j) s)), x < m := by
    intro x hx
    obtain ⟨c, hc⟩ := mem_flat.1 hx
    unfold endpointWords at hc
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
    exact y.1.2
  have hginj : ∀ a ∈ flat (endpointWords fun j s => e (σ j) (xor (f j) s)),
      ∀ b ∈ flat (endpointWords fun j s => e (σ j) (xor (f j) s)),
      (fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n) a =
        (fun n => if h : n < m then (σ ⟨n, h⟩ : ℕ) else n) b → a = b := by
    intro a ha b hb hab
    have ha' := hlt a ha
    have hb' := hlt b hb
    simp only [dif_pos ha', dif_pos hb'] at hab
    exact congrArg Fin.val (σ.injective (Fin.ext hab))
  have h1 := OnCircles.mk_map hw' _ hginj
  have h2 : ofEndpoints e = OnCircles.mk _ (hw'.map _ hginj) :=
    ofEndpoints_eq_mk _ fun c => endpointWords_relabel e hinj σ f c
  rw [h2, h1]
  rfl

/-- Exchanging the two feet of every chord of a configuration with pairwise distinct feet does
not change the chord diagram: a chord is an unordered pair of points. -/
theorem ofEndpoints_swap_feet (e : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s') :
    ofEndpoints (fun j s => e j (!s)) = ofEndpoints e := by
  have h := ofEndpoints_relabel e hinj 1 fun _ => true
  simpa using h


end ChordDiagram

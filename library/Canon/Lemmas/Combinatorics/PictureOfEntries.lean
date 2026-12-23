import Canon.Lemmas.Combinatorics.CayleyFlow
import Canon.Lemmas.Combinatorics.PictureCurvature

/-!
# Flows of cells without a spherical picture

An entry is a path from the identity to a cell, a loop in the cell and the path back. A freely
trivial product of entries gives a picture: the one vertex of its planar map is cut into the loops,
which are the cell vertices, and tails. Hence the flows of such a product vanish cell by cell, and
so do those of any entries with total flow zero when the entries generate the kernel.

* `PictureCurvature.Entry`, `PictureCurvature.cellSum`: entries and their flows.
* `PictureCurvature.cellSum_eq_zero_of_mk_eq_one`: freely trivial products.
* `PictureCurvature.revEntries`, `PictureCurvature.revEntries_spec`: entries read backwards.
* `PictureCurvature.cellSum_eq_zero`: total flow zero.
-/

open Equiv CombinatorialMapB CayleyFlow

namespace PictureCurvature

variable {β G C : Type*} [Group G] {ν : β → G} (𝒢 : Geometry ν C)

/-- A path to a cell, the cell, and a loop in it. -/
abbrev Entry (β C : Type*) : Type _ := List (β × Bool) × C × List (β × Bool)

/-- The path ends in the cell and the loop is a relation in its generators. -/
def IsEntry (e : Entry β C) : Prop :=
  (∀ x ∈ e.2.2, x.1 ∈ 𝒢.gens e.2.1) ∧ wordValue ν e.2.2 = 1 ∧
    wordValue ν e.1 ∈ 𝒢.verts e.2.1

/-- The word of an entry: there, around, back. -/
def entryWord (e : Entry β C) : List (β × Bool) := e.1 ++ e.2.2 ++ FreeGroup.invRev e.1

open Classical in
/-- The flow of the loops of entries in one cell. -/
noncomputable def cellSum (ν : β → G) (c : C) (L : List (Entry β C)) : G × β →₀ ℤ :=
  (L.map fun e => if e.2.1 = c then wordFlow ν (wordValue ν e.1) e.2.2 else 0).sum

/-- The positions along a list read from `g`. -/
def Follows (ν : β → G) {D : Type*} (lab : D → β × Bool) (pos : D → G) : G → List D → Prop
  | _, [] => True
  | g, x :: l => pos x = g ∧ Follows ν lab pos (g * letterValue ν (lab x)) l

/-- Positions along a concatenation. -/
theorem follows_append {D : Type*} {lab : D → β × Bool} {pos : D → G} {g : G} {A B : List D} :
    Follows ν lab pos g (A ++ B) ↔
      Follows ν lab pos g A ∧ Follows ν lab pos (g * wordValue ν (A.map lab)) B := by
  induction A generalizing g with
  | nil => simp [Follows]
  | cons x A ih => simp [Follows, ih, mul_assoc, and_assoc]

/-- The position of a point of a list. -/
theorem Follows.pos_getElem {D : Type*} {lab : D → β × Bool} {pos : D → G} {g : G} {l : List D}
    (h : Follows ν lab pos g l) (i : ℕ) (hi : i < l.length) :
    pos l[i] = g * wordValue ν ((l.take i).map lab) := by
  induction l generalizing g i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simpa using h.1
    | succ i => simp [ih h.2 i (by simpa using hi), mul_assoc]

/-- Around a list of value one the positions agree with its cycle. -/
theorem Follows.pos_formPerm {D : Type*} [DecidableEq D] {lab : D → β × Bool} {pos : D → G}
    {g : G} {l : List D} (h : Follows ν lab pos g l) (hl : l.Nodup)
    (h1 : wordValue ν (l.map lab) = 1) {x : D} (hx : x ∈ l) :
    pos (l.formPerm x) = pos x * letterValue ν (lab x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hnext : g * wordValue ν ((l.take (i + 1)).map lab) =
      pos l[i] * letterValue ν (lab l[i]) := by
    rw [h.pos_getElem i hi, List.take_add_one, List.map_append, wordValue_append,
      List.getElem?_eq_getElem hi]
    simp [mul_assoc]
  rw [List.formPerm_apply_getElem _ hl, ← hnext]
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ l.length from hi) with h' | h'
  · simp only [Nat.mod_eq_of_lt h']
    exact h.pos_getElem (i + 1) h'
  · simp only [h', Nat.mod_self]
    rw [h.pos_getElem 0 (by omega), List.take_length, h1]
    simp

open Classical in
/-- The flow of a dart in the cell `c`. -/
noncomputable def dartFlow (ν : β → G) {D : Type*} (lab : D → β × Bool) (pos : D → G)
    (cell : D → Option C) (c : C) (x : D) : G × β →₀ ℤ :=
  if cell x = some c then wordFlow ν (pos x) [lab x] else 0

/-- The properties of a picture on the darts of a list, and their flows. -/
def IsResolved {D : Type*} (lab : D → β × Bool) (pos : D → G) (σ : Perm D) (cell : D → Option C)
    (l : List D) : Prop :=
  ∀ x ∈ l, σ x ∈ l ∧ pos (σ x) = pos x * letterValue ν (lab x) ∧ cell (σ x) = cell x ∧
    (cell x = none → σ (σ x) = x ∧ σ x ≠ x ∧ lab (σ x) = ((lab x).1, !(lab x).2)) ∧
    ∀ c, cell x = some c → (lab x).1 ∈ 𝒢.gens c ∧ pos x ∈ 𝒢.verts c

variable {D : Type*} [DecidableEq D] [Finite D] {lab : D → β × Bool} {pos : D → G} {α : Perm D}

/-- The darts of one entry. -/
theorem exists_resolve_entry (hα : ∀ d, α (α d) = d)
    (hverts : ∀ c g a, a ∈ 𝒢.gens c → (g * ν a ∈ 𝒢.verts c ↔ g ∈ 𝒢.verts c)) (c : C)
    (w : List (β × Bool)) (hw : ∀ x ∈ w, x.1 ∈ 𝒢.gens c) (hw1 : wordValue ν w = 1)
    (u : List (β × Bool)) :
    ∀ (g : G) (l : List D) (σ : Perm D), l.Nodup →
      l.map lab = u ++ w ++ FreeGroup.invRev u → Follows ν lab pos g l →
      g * wordValue ν u ∈ 𝒢.verts c → IsGenusZero σ α → (∀ z ∈ l, σ z = l.formPerm z) →
      ∃ (σ' : Perm D) (cell : D → Option C), IsGenusZero σ' α ∧ (∀ z, z ∉ l → σ' z = σ z) ∧
        IsResolved 𝒢 lab pos σ' cell l ∧
        ∀ d, [Decidable (c = d)] → (l.map (dartFlow ν lab pos cell d)).sum =
          if c = d then wordFlow ν (g * wordValue ν u) w else 0 := by
  classical
  induction u with
  | nil =>
    intro g l σ hl hmap hfol hvert hg hσ
    simp only [List.nil_append, FreeGroup.invRev_empty, List.append_nil] at hmap
    simp only [wordValue_nil, mul_one] at hvert
    refine ⟨σ, fun _ => some c, hg, fun _ _ => rfl, fun x hx => ⟨?_, ?_, rfl, by simp, ?_⟩,
      fun d => ?_⟩
    · rw [hσ x hx]; exact List.formPerm_apply_mem_of_mem hx
    · rw [hσ x hx]; exact hfol.pos_formPerm hl (by rw [hmap, hw1]) hx
    · rintro _ ⟨⟩
      refine ⟨hw _ (hmap ▸ List.mem_map_of_mem hx), ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [hfol.pos_getElem i hi]
      have : ∀ (L : List (β × Bool)) (g : G), (∀ x ∈ L, x.1 ∈ 𝒢.gens c) → g ∈ 𝒢.verts c →
          g * wordValue ν L ∈ 𝒢.verts c := by
        intro L
        induction L with
        | nil => simp
        | cons y L ih =>
          intro g hL hg
          rw [wordValue_cons, ← mul_assoc]
          refine ih _ (fun x hx => hL x (List.mem_cons_of_mem _ hx)) ?_
          obtain ⟨a, _ | _⟩ := y
          · exact (hverts c _ a (hL _ (List.mem_cons_self ..))).1 (by simpa [letterValue] using hg)
          · exact (hverts c g a (hL _ (List.mem_cons_self ..))).2 hg
      refine this _ g (fun z hz => hw z ?_) hvert
      rw [← hmap]
      exact List.map_subset lab (List.take_subset i l) hz
    · by_cases hd : c = d
      · subst hd
        simp only [wordValue_nil, mul_one, if_true]
        rw [← hmap]
        clear hl hmap hσ hvert
        induction l generalizing g with
        | nil => simp [wordFlow]
        | cons x l ih =>
          rw [List.map_cons, List.sum_cons, ih _ hfol.2, List.map_cons,
            show lab x :: l.map lab = [lab x] ++ l.map lab from rfl, wordFlow_append]
          simp [dartFlow, hfol.1]
      · simp only [if_neg hd]
        exact List.sum_eq_zero fun z hz => by
          obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
          simp [dartFlow, hd]
  | cons a u ih =>
    intro g l σ hl hmap hfol hvert hg hσ
    rw [FreeGroup.invRev, List.map_cons, List.reverse_cons, ← FreeGroup.invRev] at hmap
    obtain ⟨x, l₁, rfl, hx, hl₁⟩ := List.map_eq_cons_iff.1
      (show l.map lab = a :: (u ++ w ++ FreeGroup.invRev u ++ [(a.1, !a.2)]) by
        rw [hmap]; simp [FreeGroup.invRev])
    obtain ⟨S, l₂, rfl, hS, hl₂⟩ := List.map_eq_append_iff.1 hl₁
    obtain ⟨y, l₃, rfl, hy, hl₃⟩ := List.map_eq_cons_iff.1 hl₂
    obtain rfl := List.map_eq_nil_iff.1 hl₃
    have hrot : (x :: (S ++ [y])).rotate 1 = S ++ [y, x] := by simp
    have hnd : (S ++ [y, x]).Nodup := hrot ▸ List.nodup_rotate.2 hl
    have hmem : ∀ z, z ∈ x :: (S ++ [y]) ↔ z ∈ S ++ [y, x] := fun z => by
      rw [← hrot, List.mem_rotate]
    have hperm : (x :: (S ++ [y])).formPerm = (S ++ [y, x]).formPerm := by
      rw [← hrot, List.formPerm_rotate _ hl]
    obtain ⟨σ₁, hg₁, hout₁, hA, hB⟩ := hg.exists_split_append hα hnd fun z hz => by
      rw [← hperm]; exact hσ z ((hmem z).2 hz)
    obtain ⟨hpx, hfS⟩ := hfol
    rw [follows_append] at hfS
    obtain ⟨hfS, hpy, -⟩ := hfS
    rw [hx] at hfS hpy
    rw [wordValue_cons, ← mul_assoc] at hvert
    obtain ⟨σ₂, cell, hg₂, hout₂, hres, hflow⟩ :=
      ih _ S σ₁ (List.nodup_append.1 hnd).1 hS hfS hvert hg₁ hA
    have hd := (List.nodup_append.1 hnd).2.2
    have hxS : x ∉ S := fun h => hd x h x (by simp) rfl
    have hyS : y ∉ S := fun h => hd y h y (by simp) rfl
    have hxy : x ≠ y := fun h => by simpa [h] using (List.nodup_append.1 hnd).2.1
    have hσx : σ₂ x = y := by rw [hout₂ x hxS, hB x (by simp)]; simp
    have hσy : σ₂ y = x := by rw [hout₂ y hyS, hB y (by simp)]; simp
    have hval : wordValue ν (S.map lab) = 1 := by
      rw [hS, wordValue_append, wordValue_append, hw1, mul_one, ← lift_mk_eq, ← lift_mk_eq,
        ← FreeGroup.inv_mk, map_inv, mul_inv_cancel]
    rw [hval, mul_one] at hpy
    refine ⟨σ₂, fun z => if z ∈ S then cell z else none, hg₂, fun z hz => ?_, fun z hz => ?_,
      fun d => ?_⟩
    · rw [hmem] at hz
      rw [hout₂ z (fun h => hz (List.mem_append_left _ h)), hout₁ z hz]
    · by_cases hzS : z ∈ S
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hres z hzS
        simp only [if_pos hzS, if_pos h1]
        exact ⟨(hmem _).2 (List.mem_append_left _ h1), h2, h3, h4, h5⟩
      · have hz' : z = x ∨ z = y := by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
          tauto
        simp only [if_neg hzS]
        rcases hz' with rfl | rfl
        · rw [hσx, hσy, if_neg hyS, hpy, hpx, hx, hy]
          exact ⟨by simp, rfl, rfl, fun _ => ⟨rfl, hxy.symm, rfl⟩, by simp⟩
        · rw [hσy, hσx, if_neg hxS, hpy, hpx, hx, hy]
          refine ⟨by simp, ?_, rfl, fun _ => ⟨rfl, hxy, by simp⟩, by simp⟩
          rw [mul_assoc, letterValue_mul_not, mul_one]
    · rw [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        List.map_congr_left (l := S) (g := dartFlow ν lab pos cell d)
          (fun z hz => by simp [dartFlow, hz]), hflow d, wordValue_cons, ← mul_assoc]
      simp [dartFlow, hxS, hyS]

/-- The darts of a list of entries. -/
theorem exists_resolve (hα : ∀ d, α (α d) = d)
    (hverts : ∀ c g a, a ∈ 𝒢.gens c → (g * ν a ∈ 𝒢.verts c ↔ g ∈ 𝒢.verts c))
    (L : List (Entry β C)) (hL : ∀ e ∈ L, IsEntry 𝒢 e) :
    ∀ (l : List D) (σ : Perm D), l.Nodup → l.map lab = L.flatMap entryWord →
      Follows ν lab pos 1 l → IsGenusZero σ α → (∀ z ∈ l, σ z = l.formPerm z) →
      ∃ (σ' : Perm D) (cell : D → Option C), IsGenusZero σ' α ∧ (∀ z, z ∉ l → σ' z = σ z) ∧
        IsResolved 𝒢 lab pos σ' cell l ∧
        ∀ d, (l.map (dartFlow ν lab pos cell d)).sum = cellSum ν d L := by
  classical
  induction L with
  | nil =>
    intro l σ _ hmap _ hg _
    obtain rfl : l = [] := by simpa using hmap
    exact ⟨σ, fun _ => none, hg, fun _ _ => rfl, by simp [IsResolved],
      fun d => by simp [cellSum]⟩
  | cons e L ih =>
    intro l σ hl hmap hfol hg hσ
    rw [List.flatMap_cons] at hmap
    obtain ⟨A, B, rfl, hA, hB⟩ := List.map_eq_append_iff.1 hmap
    obtain ⟨σ₁, hg₁, hout₁, hσA, hσB⟩ := hg.exists_split_append hα hl hσ
    obtain ⟨⟨hw, hw1, hu⟩, hLr⟩ := List.forall_mem_cons.1 hL
    obtain ⟨hfA, hfB⟩ := follows_append.1 hfol
    have hval : wordValue ν (A.map lab) = 1 := by
      rw [hA, entryWord, wordValue_append, wordValue_append, hw1, mul_one, ← lift_mk_eq,
        ← lift_mk_eq, ← FreeGroup.inv_mk, map_inv, mul_inv_cancel]
    rw [one_mul, hval] at hfB
    obtain ⟨σ₂, cA, hg₂, hout₂, hresA, hflA⟩ :=
      exists_resolve_entry 𝒢 hα hverts e.2.1 e.2.2 hw hw1 e.1 1 A σ₁ (List.nodup_append.1 hl).1
        hA hfA (by rwa [one_mul]) hg₁ hσA
    have hd := (List.nodup_append.1 hl).2.2
    obtain ⟨σ₃, cB, hg₃, hout₃, hresB, hflB⟩ := ih hLr B σ₂ (List.nodup_append.1 hl).2.1 hB hfB
      hg₂ fun z hz => by rw [hout₂ z fun h => hd z h z hz rfl, hσB z hz]
    have hAB : ∀ z ∈ A, z ∉ B := fun z hz hz' => hd z hz z hz' rfl
    refine ⟨σ₃, fun z => if z ∈ A then cA z else cB z, hg₃, fun z hz => ?_, fun z hz => ?_,
      fun d => ?_⟩
    · rw [hout₃ z fun h => hz (List.mem_append_right _ h),
        hout₂ z fun h => hz (List.mem_append_left _ h), hout₁ z hz]
    · by_cases hzA : z ∈ A
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hresA z hzA
        rw [hout₃ z (hAB z hzA), hout₃ (σ₂ z) (hAB _ h1)]
        simp only [if_pos hzA, if_pos h1]
        exact ⟨List.mem_append_left _ h1, h2, h3, h4, h5⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hresB z ((List.mem_append.1 hz).resolve_left hzA)
        have : σ₃ z ∉ A := fun h => hAB _ h h1
        simp only [if_neg hzA, if_neg this]
        exact ⟨List.mem_append_right _ h1, h2, h3, h4, h5⟩
    · rw [List.map_append, List.sum_append,
        List.map_congr_left (l := A) (g := dartFlow ν lab pos cA d)
          (fun z hz => by simp [dartFlow, hz]),
        List.map_congr_left (l := B) (g := dartFlow ν lab pos cB d)
          (fun z hz => by simp [dartFlow, show z ∉ A from fun h => hAB z h hz]), hflB]
      rw [hflA d]
      simp [cellSum]

omit [DecidableEq D] [Finite D] in
/-- **A freely trivial product of entries** has vanishing flow in every cell. -/
theorem cellSum_eq_zero_of_mk_eq_one
    (hverts : ∀ c g a, a ∈ 𝒢.gens c → (g * ν a ∈ 𝒢.verts c ↔ g ∈ 𝒢.verts c))
    (L : List (Entry β C)) (hL : ∀ e ∈ L, IsEntry 𝒢 e)
    (h1 : FreeGroup.mk (L.flatMap entryWord) = 1) (c : C) : cellSum ν c L = 0 := by
  classical
  set W := L.flatMap entryWord
  let lab : Fin W.length → β × Bool := fun i => W[i]
  let pos : Fin W.length → G := fun i => wordValue ν (W.take i)
  set l := List.finRange W.length
  have hmap : l.map lab = W := List.map_get_finRange W
  have hnd : l.Nodup := List.nodup_finRange _
  have hfol : Follows ν lab pos 1 l := by
    have : ∀ (m : List (Fin W.length)) (k : ℕ), m.map Fin.val = List.range' k m.length →
        Follows ν lab pos (wordValue ν (W.take k)) m := by
      intro m
      induction m with
      | nil => intros; trivial
      | cons i m ih =>
        intro k hk
        rw [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hk
        obtain ⟨rfl, hk⟩ := hk
        refine ⟨rfl, ?_⟩
        convert ih _ hk using 1
        rw [List.take_add_one, List.getElem?_eq_getElem i.2, wordValue_append]
        simp [lab]
    simpa [pos] using this l 0 (by simp [l, List.range_eq_range'])
  have hval : wordValue ν (l.map lab) = 1 := by rw [hmap, ← lift_mk_eq, h1, map_one]
  obtain ⟨α, hα, -, hin, hgen⟩ := exists_genusZero_matching ν lab pos l hnd (by rw [hmap, h1])
    fun x hx => hfol.pos_formPerm hnd hval hx
  obtain ⟨σ, cell, hg, -, hres, hflow⟩ :=
    exists_resolve 𝒢 hα hverts L hL l l.formPerm hnd hmap hfol hgen fun _ _ => rfl
  have hall : ∀ x, x ∈ l := fun x => List.mem_finRange x
  let P : Picture 𝒢 (Fin W.length) :=
    { rot := σ
      edge := α
      lab := lab
      pos := pos
      cell := cell
      edge_edge := hα
      edge_ne := fun x => (hin x (hall x)).1
      lab_edge := fun x => (hin x (hall x)).2.2.1
      pos_edge := fun x => (hin x (hall x)).2.2.2
      genus := hg
      pos_rot := fun x => (hres x (hall x)).2.1.trans (hin x (hall x)).2.2.2.symm
      cell_rot := fun x => (hres x (hall x)).2.2.1
      tail := fun x => (hres x (hall x)).2.2.2.1
      mem_cell := fun x => (hres x (hall x)).2.2.2.2 }
  rw [← hflow c]
  ext e
  have h2 := P.flow_eq_zero c e
  rw [Picture.flow, Fin.sum_univ_def] at h2
  rw [← Finsupp.applyAddHom_apply, map_list_sum, List.map_map, Finsupp.zero_apply]
  refine (congrArg List.sum (List.map_congr_left fun x _ => ?_)).trans h2
  simp only [Function.comp_apply, Finsupp.applyAddHom_apply, dartFlow, Picture.contribution, P]
  simp only [show pos (α x) = pos x * letterValue ν (lab x) from (hin x (hall x)).2.2.2]
  by_cases hc : cell x = some c
  · obtain ⟨⟨a, _ | _⟩, hb⟩ : ∃ p, lab x = p := ⟨_, rfl⟩ <;>
      simp [hb, hc, wordFlow, letterValue, Finsupp.single_apply]
  · simp [hc]

omit [DecidableEq D] [Finite D] in
/-- A word read backwards has the inverse value. -/
theorem wordValue_invRev (w : List (β × Bool)) :
    wordValue ν (FreeGroup.invRev w) = (wordValue ν w)⁻¹ := by
  rw [← lift_mk_eq, ← FreeGroup.inv_mk, map_inv, lift_mk_eq]

omit [DecidableEq D] [Finite D] in
/-- The value and the flow of a product of entries. -/
theorem flow_mk_flatMap (L : List (Entry β C)) (hL : ∀ e ∈ L, IsEntry 𝒢 e) :
    FreeGroup.lift ν (FreeGroup.mk (L.flatMap entryWord)) = 1 ∧
      flow ν 1 (FreeGroup.mk (L.flatMap entryWord)) =
        (L.map fun e => wordFlow ν (wordValue ν e.1) e.2.2).sum := by
  have hword : ∀ e, IsEntry 𝒢 e → wordValue ν (entryWord e) = 1 ∧
      wordFlow ν 1 (entryWord e) = wordFlow ν (wordValue ν e.1) e.2.2 := fun e he => by
    refine ⟨?_, ?_⟩
    · rw [entryWord, wordValue_append, wordValue_append, he.2.1, mul_one, ← lift_mk_eq,
        ← lift_mk_eq, ← FreeGroup.inv_mk, map_inv, mul_inv_cancel]
    · rw [entryWord, wordFlow_append, wordFlow_append, one_mul, one_mul, wordValue_append,
        he.2.1, mul_one, ← flow_mk ν _ (FreeGroup.invRev _), ← FreeGroup.inv_mk, flow_inv,
        lift_mk_eq, flow_mk]
      simp [add_comm]
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons e L ih =>
    obtain ⟨he, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨h1, h2⟩ := hword e he
    obtain ⟨h3, h4⟩ := ih hL
    rw [List.flatMap_cons, ← FreeGroup.mul_mk]
    exact ⟨by rw [map_mul, lift_mk_eq, h1, h3, one_mul],
      by rw [flow_mul, flow_mk, lift_mk_eq, h1, h2, one_mul, h4]; simp⟩

/-- The entries read backwards. -/
def revEntries (L : List (Entry β C)) : List (Entry β C) :=
  (L.map fun e => (e.1, e.2.1, FreeGroup.invRev e.2.2)).reverse

omit [DecidableEq D] [Finite D] in
/-- The entries read backwards give the inverse product and the opposite flows. -/
theorem revEntries_spec (L : List (Entry β C)) (hL : ∀ e ∈ L, IsEntry 𝒢 e) :
    (∀ e ∈ revEntries L, IsEntry 𝒢 e) ∧
      FreeGroup.mk ((revEntries L).flatMap entryWord) =
        (FreeGroup.mk (L.flatMap entryWord))⁻¹ ∧
      ∀ d, cellSum ν d (revEntries L) = -cellSum ν d L := by
  induction L with
  | nil => simp [revEntries, cellSum, FreeGroup.one_eq_mk.symm]
  | cons e L ih =>
    obtain ⟨⟨hg, h1, hu⟩, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨i1, i2, i3⟩ := ih hL
    have hrevc : revEntries (e :: L) = revEntries L ++ [(e.1, e.2.1, FreeGroup.invRev e.2.2)] := by
      simp [revEntries]
    refine ⟨?_, ?_, fun d => ?_⟩
    · rw [hrevc, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨i1, fun x hx => by
        simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hg z hz, by rw [wordValue_invRev, h1, inv_one], hu⟩
    · rw [hrevc, List.flatMap_append, List.flatMap_singleton, List.flatMap_cons,
        ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, i2, mul_inv_rev]
      simp [entryWord, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]
    · have i3' := i3 d
      rw [hrevc]
      simp only [cellSum, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at i3' ⊢
      rw [i3', ← flow_mk ν _ (FreeGroup.invRev _), ← FreeGroup.inv_mk, flow_inv, lift_mk_eq,
        h1, inv_one, mul_one, flow_mk]
      split_ifs <;> simp [add_comm]

omit [DecidableEq D] [Finite D] in
/-- The flows of concatenated entries. -/
theorem cellSum_append (d : C) (L L' : List (Entry β C)) :
    cellSum ν d (L ++ L') = cellSum ν d L + cellSum ν d L' := by
  simp [cellSum]

omit [DecidableEq D] [Finite D] in
/-- **Entries with total flow zero** have flow zero in every cell, when every element of the
kernel is a product of entries. -/
theorem cellSum_eq_zero
    (hverts : ∀ c g a, a ∈ 𝒢.gens c → (g * ν a ∈ 𝒢.verts c ↔ g ∈ 𝒢.verts c))
    (hsurj : Function.Surjective (FreeGroup.lift ν))
    (hgen : ∀ w, FreeGroup.lift ν w = 1 →
      ∃ L : List (Entry β C), (∀ e ∈ L, IsEntry 𝒢 e) ∧ FreeGroup.mk (L.flatMap entryWord) = w)
    (L : List (Entry β C)) (hL : ∀ e ∈ L, IsEntry 𝒢 e)
    (h : (L.map fun e => wordFlow ν (wordValue ν e.1) e.2.2).sum = 0) (c : C) :
    cellSum ν c L = 0 := by
  classical
  -- the elements that are products of entries with flow zero in each cell
  let S : Set (FreeGroup β) := {x | ∃ L : List (Entry β C), (∀ e ∈ L, IsEntry 𝒢 e) ∧
    FreeGroup.mk (L.flatMap entryWord) = x ∧ ∀ d, cellSum ν d L = 0}
  let H : Subgroup (FreeGroup β) :=
    { carrier := S
      one_mem' := ⟨[], by simp, rfl, fun _ => rfl⟩
      mul_mem' := fun {x y} ⟨A, hA, hA', hA0⟩ ⟨B, hB, hB', hB0⟩ =>
        ⟨A ++ B, List.forall_mem_append.2 ⟨hA, hB⟩,
          by rw [List.flatMap_append, ← FreeGroup.mul_mk, hA', hB'],
          fun d => by rw [cellSum_append, hA0, hB0, add_zero]⟩
      inv_mem' := fun {x} ⟨A, hA, hA', hA0⟩ =>
        ⟨revEntries A, (revEntries_spec 𝒢 A hA).1, by rw [(revEntries_spec 𝒢 A hA).2.1, hA'],
          fun d => by rw [(revEntries_spec 𝒢 A hA).2.2, hA0, neg_zero]⟩ }
  obtain ⟨h1, h2⟩ := flow_mk_flatMap 𝒢 L hL
  have hmem := mem_commutator_of_flow_eq_zero hsurj (MonoidHom.mem_ker.2 h1) (h2.trans h)
  have hle : ⁅(FreeGroup.lift ν).ker, (FreeGroup.lift ν).ker⁆ ≤ H :=
    Subgroup.commutator_le.2 fun x hx y hy => by
      obtain ⟨A, hA, hA'⟩ := hgen x hx
      obtain ⟨B, hB, hB'⟩ := hgen y hy
      refine ⟨A ++ B ++ revEntries A ++ revEntries B, ?_, ?_, fun d => ?_⟩
      · simp only [List.forall_mem_append]
        exact ⟨⟨⟨hA, hB⟩, (revEntries_spec 𝒢 A hA).1⟩, (revEntries_spec 𝒢 B hB).1⟩
      · simp only [List.flatMap_append, ← FreeGroup.mul_mk, hA', hB', (revEntries_spec 𝒢 A hA).2.1,
          (revEntries_spec 𝒢 B hB).2.1, commutatorElement_def]
      · simp only [cellSum_append, (revEntries_spec 𝒢 A hA).2.2, (revEntries_spec 𝒢 B hB).2.2]
        abel
  obtain ⟨L', hL', hmk, hzero⟩ := hle hmem
  have h3 := cellSum_eq_zero_of_mk_eq_one 𝒢 hverts (L ++ revEntries L')
    (List.forall_mem_append.2 ⟨hL, (revEntries_spec 𝒢 L' hL').1⟩)
    (by rw [List.flatMap_append, ← FreeGroup.mul_mk, (revEntries_spec 𝒢 L' hL').2.1, hmk, mul_inv_cancel]) c
  rwa [cellSum_append, (revEntries_spec 𝒢 L' hL').2.2, hzero, neg_zero, add_zero] at h3

end PictureCurvature

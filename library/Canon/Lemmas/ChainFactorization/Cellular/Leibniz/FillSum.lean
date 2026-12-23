/-
Sums over the fillings of places.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.SplitSum
import Canon.Lemmas.ChainFactorization.Cellular.Fillings

/-!
# Sums over fillings

`fillSum room C r G` is the sum of `G` over the fillings of the places `C` with the list `r`.  A
place followed by a new one is a place whose block is cut in two, and a new entry put somewhere in
the list stands in the block of one place.

* `ChainFactorization.fillSum_append`: two runs of places.
* `ChainFactorization.fillSum_refineAfter`: a new place after an old one.
* `ChainFactorization.cutSum_fillSum_mark`: a marked entry inside the filled list.
-/

universe w

namespace ChainFactorization

variable {A E : Type*} {M : Type w} [AddCommMonoid M]

/-- The sum of `G` over the fillings of the places `C` with `r`. -/
def fillSum (room : A → Bool) (C : List A) (r : List E) (G : List (A × List E) → M) : M :=
  ((fillings room C r).map G).sum

theorem fillSum_congr {room : A → Bool} {C : List A} {r : List E}
    {G H : List (A × List E) → M} (h : ∀ P ∈ fillings room C r, G P = H P) :
    fillSum room C r G = fillSum room C r H :=
  congrArg List.sum (List.map_congr_left h)

theorem fillSum_room_congr {room room' : A → Bool} {C : List A}
    (h : ∀ x ∈ C, room x = room' x) (r : List E) (G : List (A × List E) → M) :
    fillSum room C r G = fillSum room' C r G := by
  rw [fillSum, fillSum, fillings_congr h]

theorem fillSum_eq_zero {room : A → Bool} {C : List A} {r : List E}
    {G : List (A × List E) → M} (h : ∀ P ∈ fillings room C r, G P = 0) :
    fillSum room C r G = 0 := by
  rw [fillSum, List.sum_eq_zero fun x hx => ?_]
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
  exact h P hP

theorem fillSum_nil (room : A → Bool) (r : List E) (G : List (A × List E) → M) :
    fillSum room [] r G = if r.isEmpty then G [] else 0 := by
  cases r <;> simp [fillSum, fillings, distributions]

theorem fillSum_cons (room : A → Bool) (k : A) (C : List A) (r : List E)
    (G : List (A × List E) → M) :
    fillSum room (k :: C) r G =
      if room k then wordSum (fun a b => fillSum room C b fun P => G ((k, a) :: P)) r
      else fillSum room C r fun P => G ((k, []) :: P) := by
  cases hk : room k
  · simp [fillSum, fillings, hk, distributions, List.map_map, Function.comp_def]
  · rw [if_pos rfl, wordSum_eq_sum_range, fillSum, fillings, List.map_cons, hk, distributions,
      List.map_flatMap, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp [fillSum, fillings, List.map_map, Function.comp_def]

/-- Fillings of two runs of places. -/
theorem fillSum_append (room : A → Bool) (C C' : List A) (r : List E)
    (G : List (A × List E) → M) :
    fillSum room (C ++ C') r G =
      wordSum (fun u v => fillSum room C u fun P => fillSum room C' v fun Q => G (P ++ Q)) r := by
  induction C generalizing r G with
  | nil =>
    rw [List.nil_append, wordSum_congr (G := fun u v => if u = [] then
      fillSum room C' v (fun Q => G Q) else 0) fun u v _ => by
        rw [fillSum_nil]; cases u <;> simp]
    · exact (wordSum_ite_nil (fun v => fillSum room C' v fun Q => G Q) r).symm
  | cons k C ih =>
    rw [List.cons_append, fillSum_cons]
    cases hk : room k
    · rw [if_neg (by simp), ih]
      exact wordSum_congr fun u v _ => by rw [fillSum_cons, hk, if_neg (by simp)]; rfl
    · rw [if_pos rfl, wordSum_congr fun a b _ => ih b fun P => G ((k, a) :: P),
        ← wordSum_assoc]
      exact wordSum_congr fun u v _ => by rw [fillSum_cons, hk, if_pos rfl]; rfl

/-- Changing the names of the places. -/
theorem fillSum_map {B : Type*} (f : A → B) (room : B → Bool) (C : List A) (r : List E)
    (G : List (B × List E) → M) :
    fillSum room (C.map f) r G = fillSum (room ∘ f) C r fun P => G (P.map (Prod.map f id)) := by
  simp only [fillSum, fillings, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => by
    simp [List.zip_map_left])

/-- Sums over fillings pass through sums over the ways to cut a list. -/
theorem wordSum_fillSum (room : A → Bool) (C : List A) (r u : List E)
    (G : List E → List E → List (A × List E) → M) :
    wordSum (fun a b => fillSum room C r (G a b)) u =
      fillSum room C r fun P => wordSum (fun a b => G a b P) u := by
  simp only [fillSum]
  induction fillings room C r with
  | nil => simp [wordSum_zero]
  | cons P L ih => simp only [List.map_cons, List.sum_cons, wordSum_add, ih]

section Refine

variable [DecidableEq A]

/-- The places with `n` put after each `k`. -/
def refineAfter (k n : A) (C : List A) : List A :=
  C.flatMap fun y => if y = k then [y, n] else [y]

/-- The places with the block at `k` cut into `a`, and `b` at the new place `n`. -/
def openBlocks (k n : A) (a b : List E) (P : List (A × List E)) : List (A × List E) :=
  P.flatMap fun p => if p.1 = k then [(k, a), (n, b)] else [p]

/-- The sum over the ways to cut the block at `k`, the second part going to the new place `n`. -/
def openSum (k n : A) (G : List (A × List E) → M) (P : List (A × List E)) : M :=
  wordSum (fun a b => G (openBlocks k n a b P)) (blockOf P k)

theorem refineAfter_of_notMem {k n : A} {C : List A} (h : k ∉ C) : refineAfter k n C = C := by
  refine Eq.trans ?_ (List.flatMap_singleton' C)
  rw [refineAfter, List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun y hy => if_neg fun e => h (by rwa [← e]))

theorem refineAfter_split {k n : A} {X Y : List A} (h : (X ++ k :: Y).Nodup) :
    refineAfter k n (X ++ k :: Y) = X ++ k :: n :: Y := by
  rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at h
  rw [refineAfter, List.flatMap_append, List.flatMap_cons, if_pos rfl,
    ← refineAfter, ← refineAfter, refineAfter_of_notMem h.1.1, refineAfter_of_notMem h.1.2]
  rfl

theorem openBlocks_of_notMem {k n : A} {a b : List E} {P : List (A × List E)}
    (h : k ∉ P.map Prod.fst) : openBlocks k n a b P = P := by
  refine Eq.trans ?_ (List.flatMap_singleton' P)
  rw [openBlocks, List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun p hp =>
    if_neg fun e => h (by rw [← e]; exact List.mem_map_of_mem hp))

theorem mem_refineAfter {k n : A} {C : List A} {x : A} :
    x ∈ refineAfter k n C ↔ x ∈ C ∨ (x = n ∧ k ∈ C) := by
  induction C with
  | nil => simp [refineAfter]
  | cons y C ih =>
    simp only [refineAfter, List.flatMap_cons, List.mem_append, List.mem_cons] at ih ⊢
    rw [ih]
    by_cases hy : y = k
    · subst hy; simp; tauto
    · simp [hy, Ne.symm hy]; tauto

theorem nodup_refineAfter {k n : A} {C : List A} (hC : C.Nodup) (hn : n ∉ C) :
    (refineAfter k n C).Nodup := by
  by_cases hk : k ∈ C
  · obtain ⟨X, Y, rfl⟩ := List.append_of_mem hk
    rw [refineAfter_split hC]
    have hp : (X ++ k :: n :: Y).Perm (n :: (X ++ k :: Y)) := by
      have := List.perm_middle (l₁ := X ++ [k]) (l₂ := Y) (a := n)
      simpa using this
    exact hp.nodup_iff.2 (List.nodup_cons.2 ⟨hn, hC⟩)
  · rwa [refineAfter_of_notMem hk]

/-- Opening a block puts the new place after the old one. -/
theorem map_fst_openBlocks (k n : A) (a b : List E) (P : List (A × List E)) :
    (openBlocks k n a b P).map Prod.fst = refineAfter k n (P.map Prod.fst) := by
  rw [openBlocks, refineAfter, List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun p _ => by by_cases h : p.1 = k <;> simp [h]

/-- Sums of openings that agree at the opened fillings. -/
theorem openSum_congr {k n : A} {G H : List (A × List E) → M} {P : List (A × List E)}
    (h : ∀ a b, a ++ b = blockOf P k →
      G (openBlocks k n a b P) = H (openBlocks k n a b P)) :
    openSum k n G P = openSum k n H P :=
  wordSum_congr h

theorem openBlocks_split {k n : A} {a b B : List E} {P Q : List (A × List E)}
    (hP : k ∉ P.map Prod.fst) (hQ : k ∉ Q.map Prod.fst) :
    openBlocks k n a b (P ++ (k, B) :: Q) = P ++ (k, a) :: (n, b) :: Q := by
  rw [openBlocks, List.flatMap_append, List.flatMap_cons, if_pos rfl,
    ← openBlocks, ← openBlocks, openBlocks_of_notMem hP, openBlocks_of_notMem hQ]
  rfl

/-- **A new place after an old one** cuts the block there in two. -/
theorem fillSum_refineAfter {room : A → Bool} {k n : A} {C : List A} (hC : C.Nodup)
    (hk : k ∈ C → room k = true) (hn : room n = true) (r : List E)
    (G : List (A × List E) → M) :
    fillSum room (refineAfter k n C) r G = fillSum room C r (openSum k n G) := by
  by_cases hkC : k ∈ C
  · replace hk := hk hkC
    obtain ⟨X, Y, rfl⟩ := List.append_of_mem hkC
    rw [refineAfter_split hC, fillSum_append, fillSum_append]
    refine wordSum_congr fun u v _ => fillSum_congr fun P hP => ?_
    have hPk : k ∉ P.map Prod.fst := by
      rw [(mem_fillings.1 hP).1]
      exact fun hm => (List.nodup_append.1 hC).2.2 k hm k List.mem_cons_self rfl
    rw [fillSum_cons, if_pos hk, fillSum_cons, if_pos hk,
      wordSum_congr fun a b _ => (fillSum_cons room n Y b _).trans (if_pos hn), ← wordSum_assoc]
    refine wordSum_congr fun B w _ => ?_
    rw [wordSum_fillSum]
    refine fillSum_congr fun Q hQ => ?_
    have hQk : k ∉ Q.map Prod.fst := by
      rw [(mem_fillings.1 hQ).1]
      exact (List.nodup_cons.1 (List.nodup_append.1 hC).2.1).1
    have hb : blockOf (P ++ (k, B) :: Q) k = B := by
      rw [blockOf, List.lookup_append, List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
        fun e => hPk (by rw [e]; exact List.mem_map_of_mem hp)]
      simp
    rw [openSum, hb]
    exact wordSum_congr fun a b _ => by rw [openBlocks_split hPk hQk]
  · rw [refineAfter_of_notMem hkC]
    refine fillSum_congr fun P hP => ?_
    have hPk : k ∉ P.map Prod.fst := by rwa [(mem_fillings.1 hP).1]
    rw [openSum, blockOf_eq_nil hPk]
    exact congrArg G (openBlocks_of_notMem hPk).symm

/-- Opening leaves the other blocks. -/
theorem blockOf_openBlocks_of_ne {k n x : A} (hk : x ≠ k) (hn : x ≠ n) (a b : List E)
    (P : List (A × List E)) : blockOf (openBlocks k n a b P) x = blockOf P x := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨y, B⟩ := p
    simp only [openBlocks, blockOf, List.flatMap_cons] at ih ⊢
    by_cases hy : y = k
    · simp [hy, List.lookup_cons, beq_eq_false_iff_ne.2 hk, beq_eq_false_iff_ne.2 hn, ih]
    · by_cases hx : x = y
      · simp [hy, hx]
      · simp [hy, List.lookup_cons, beq_false_of_ne hx, ih]

/-- Openings at different places commute. -/
theorem openSum_comm {k n k' n' : A} (hk : k ≠ k') (hn : k ≠ n') (hn' : k' ≠ n)
    (G : List (A × List E) → M) (P : List (A × List E)) :
    openSum k n (openSum k' n' G) P = openSum k' n' (openSum k n G) P := by
  simp only [openSum, blockOf_openBlocks_of_ne hk.symm hn', blockOf_openBlocks_of_ne hk hn]
  rw [wordSum_comm]
  refine wordSum_congr fun a b _ => wordSum_congr fun u v _ => congrArg G ?_
  simp only [openBlocks, List.flatMap_assoc]
  refine List.flatMap_congr fun p _ => ?_
  by_cases h : p.1 = k
  · simp [h, hk, hn'.symm]
  · by_cases h' : p.1 = k' <;> simp [h, h', hk.symm, hn.symm]

/-- Openings of renamed places. -/
theorem openSum_map {f : A → A} (hf : Function.Injective f) (k n : A)
    (G : List (A × List E) → M) (P : List (A × List E)) :
    openSum k n (fun Q => G (Q.map (Prod.map f id))) P =
      openSum (f k) (f n) G (P.map (Prod.map f id)) := by
  have e : blockOf (P.map (Prod.map f id)) (f k) = blockOf P k := by
    induction P with
    | nil => rfl
    | cons p P ih =>
      obtain ⟨y, B⟩ := p
      simp only [blockOf, List.map_cons, Prod.map_apply, id_eq] at ih ⊢
      by_cases h : k = y
      · simp [h]
      · simp [List.lookup_cons, beq_false_of_ne h, beq_false_of_ne (hf.ne h), ih]
  rw [openSum, openSum, e]
  refine wordSum_congr fun a b _ => congrArg G ?_
  simp only [openBlocks, List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun p _ => by by_cases h : p.1 = k <;> simp [h, hf.eq_iff]

/-- The places with another block at `k`. -/
def putBlock (k : A) (B : List E) (P : List (A × List E)) : List (A × List E) :=
  P.map fun p => if p.1 = k then (k, B) else p

theorem putBlock_of_notMem {k : A} {B : List E} {P : List (A × List E)}
    (h : k ∉ P.map Prod.fst) : putBlock k B P = P :=
  (List.map_congr_left fun p hp => if_neg fun e =>
    h (by rw [← e]; exact List.mem_map_of_mem hp)).trans (List.map_id P)

omit [DecidableEq A] in
/-- A sum of sums over fillings. -/
theorem sum_map_fillSum {ι : Type*} (I : List ι) (room : A → Bool) (C : List A) (r : List E)
    (G : ι → List (A × List E) → M) :
    (I.map fun i => fillSum room C r (G i)).sum =
      fillSum room C r fun P => (I.map fun i => G i P).sum := by
  simp only [fillSum]
  induction fillings room C r with
  | nil => simp
  | cons P L ih => simp only [List.map_cons, List.sum_cons, ← ih, List.sum_map_add]

/-- **A marked entry** put anywhere in the filled list, with the entries it replaces, stands in the
block of one place with room. -/
theorem cutSum_fillSum_mark {room : A → Bool} {C : List A} (hC : C.Nodup) (r : List E)
    (m : List E → E) (G : List E → List (A × List E) → M) :
    cutSum (fun P B R => fillSum room C (P ++ m B :: R) (G B)) r =
      fillSum room C r fun bl => (C.map fun k => if room k then
        cutSum (fun a B b => G B (putBlock k (a ++ m B :: b) bl)) (blockOf bl k) else 0).sum := by
  induction C generalizing r G with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [fillSum_eq_zero fun _ _ => rfl, cutSum, ← wordSum_zero r]
    refine wordSum_congr fun P x _ => ?_
    rw [← wordSum_zero x]
    exact wordSum_congr fun B R _ => by cases P <;> simp [fillSum_nil]
  | cons k C ih =>
    obtain ⟨hk, hC⟩ := List.nodup_cons.1 hC
    have hne : ∀ j ∈ C, j ≠ k := fun j hj e => hk (e ▸ hj)
    have hblock : ∀ (a : List E) (P : List (A × List E)), ∀ j ∈ C,
        blockOf ((k, a) :: P) j = blockOf P j := fun a P j hj => by
      simp [blockOf, List.lookup_cons, beq_eq_false_iff_ne.2 (hne j hj)]
    have hput : ∀ (a B : List E) (P : List (A × List E)), ∀ j ∈ C,
        putBlock j B ((k, a) :: P) = (k, a) :: putBlock j B P := fun a B P j hj => by
      simp [putBlock, (hne j hj).symm]
    have htail : ∀ (a : List E) (G : List E → List (A × List E) → M) (P : List (A × List E)),
        (C.map fun j => if room j then cutSum (fun u B v =>
          G B (putBlock j (u ++ m B :: v) ((k, a) :: P))) (blockOf ((k, a) :: P) j) else 0).sum =
        (C.map fun j => if room j then cutSum (fun u B v =>
          G B ((k, a) :: putBlock j (u ++ m B :: v) P)) (blockOf P j) else 0).sum :=
      fun a G P => congrArg List.sum (List.map_congr_left fun j hj => by
        simp only [hput a _ P j hj, hblock a P j hj])
    cases hr : room k
    · rw [fillSum_cons, if_neg (by simp [hr]),
        cutSum_congr fun P B R _ => (fillSum_cons room k C _ _).trans (if_neg (by simp [hr]))]
      refine (ih hC r fun B P => G B ((k, []) :: P)).trans (fillSum_congr fun P _ => ?_)
      rw [List.map_cons, List.sum_cons, if_neg (by simp [hr]), zero_add, htail]
    · rw [fillSum_cons, if_pos hr,
        cutSum_congr fun P B R _ => (fillSum_cons room k C _ _).trans (if_pos hr)]
      simp only [wordSum_cons_middle, cutSum_add]
      have e₁ : cutSum (fun P B R => wordSum (fun a b => fillSum room C (b ++ m B :: R)
          fun Q => G B ((k, a) :: Q)) P) r =
          wordSum (fun a b => fillSum room C b fun P => (C.map fun j => if room j then
            cutSum (fun u B v => G B (putBlock j (u ++ m B :: v) ((k, a) :: P)))
              (blockOf ((k, a) :: P) j) else 0).sum) r := by
        rw [cutSum]
        simp only [← wordSum_comm (fun a b B R => fillSum room C (b ++ m B :: R)
          fun Q => G B ((k, a) :: Q))]
        rw [wordSum_assoc]
        refine wordSum_congr fun a v _ => ?_
        refine (ih hC v fun B P => G B ((k, a) :: P)).trans (fillSum_congr fun P _ => ?_)
        rw [htail]
      have e₂ : cutSum (fun P B R => wordSum (fun a b => fillSum room C b
          fun Q => G B ((k, P ++ m B :: a) :: Q)) R) r =
          wordSum (fun a b => fillSum room C b fun P => cutSum (fun u B v =>
            G B (putBlock k (u ++ m B :: v) ((k, a) :: P)))
              (blockOf ((k, a) :: P) k)) r := by
        rw [cutSum]
        simp only [← wordSum_assoc (fun B a b => fillSum room C b
          fun Q => G B ((k, _ ++ m B :: a) :: Q))]
        rw [← wordSum_assoc]
        refine wordSum_congr fun a b _ => ?_
        have hP : ∀ P ∈ fillings room C b, k ∉ P.map Prod.fst := fun P hP => by
          rwa [(mem_fillings.1 hP).1]
        simp only [cutSum, wordSum_fillSum]
        refine fillSum_congr fun P hP' => ?_
        have hB : blockOf ((k, a) :: P) k = a := by simp [blockOf]
        have hp : ∀ X : List E, putBlock k X ((k, a) :: P) = (k, X) :: P := fun X => by
          conv_rhs => rw [← putBlock_of_notMem (B := X) (hP P hP')]
          simp [putBlock]
        simp only [hB, hp]
      rw [e₁, e₂, add_comm, ← wordSum_add]
      refine wordSum_congr fun a b _ => ?_
      simp only [fillSum, ← List.sum_map_add, List.map_cons, List.sum_cons, hr, if_true]

end Refine

end ChainFactorization

/-
Shaded planar algebras as algebras over the operad of shaded planar tangles.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsWord

/-!
# Gluing tangles one at a time

The planar tangles form an operad, and Jones defines planar algebras as its algebras: every tangle
acts by a multilinear map, and the tangle `T ∘ᵢ S`, in which the single disc `i` of `T` is filled
with `S`, acts by the map of `T` with the map of `S` in its argument `i`. The definition
`ShadedPlanar.IsPlanarAlgebra` asks for the filling of all discs at once. The two agree.

## Main definitions

* `Checks.ShadedAlgebra.insertAt`: the tangle `T ∘ᵢ S`.

## Main statements

* `Checks.ShadedAlgebra.isPlanarAlgebra_iff`: a shaded planar algebra is an algebra over the operad
  of tangles with the insertions `T ∘ᵢ S`.
-/

noncomputable section

open ShadedPlanar PlanarEmbedding

universe u

namespace Checks.ShadedAlgebra

variable {ι κ J : Type}

/-! ### Filling the discs of a list of slices -/

/-- The list of slices obtained from `w` when every disc `k` is replaced by the list `z k`, moved to
the position of the disc. -/
def fillDiscs (z : κ → List (Slice ι)) (w : List (Slice κ)) : List (Slice ι) :=
  w.flatMap fun
    | Slice.min p => [Slice.min p]
    | Slice.max p => [Slice.max p]
    | Slice.disc p k => (z k).map (Slice.shift p)

/-- Filling is compatible with putting lists one above the other. -/
theorem fillDiscs_append (z : κ → List (Slice ι)) (w w' : List (Slice κ)) :
    fillDiscs z (w ++ w') = fillDiscs z w ++ fillDiscs z w' :=
  List.flatMap_append

/-- The discs of a list are filled separately in its first slice and in the rest. -/
theorem fillDiscs_cons (z : κ → List (Slice ι)) (g : Slice κ) (w : List (Slice κ)) :
    fillDiscs z (g :: w) = fillDiscs z [g] ++ fillDiscs z w :=
  fillDiscs_append z [g] w

/-- A disc alone is replaced by its list, moved to the position of the disc. -/
theorem fillDiscs_disc (z : κ → List (Slice ι)) (p : ℕ) (k : κ) :
    fillDiscs z [Slice.disc p k] = (z k).map (Slice.shift p) := by
  simp [fillDiscs]

/-- Filling commutes with moving a list of slices to the right. -/
theorem fillDiscs_map_shift (z : κ → List (Slice ι)) (p : ℕ) (w : List (Slice κ)) :
    fillDiscs z (w.map (Slice.shift p)) = (fillDiscs z w).map (Slice.shift p) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, fillDiscs_cons, fillDiscs_cons z g, ih, List.map_append]
    congr 1
    cases g with
    | min q => rfl
    | max q => rfl
    | disc q k =>
      rw [fillDiscs_disc, List.map_map]
      show fillDiscs z [Slice.disc (p + q) k] = _
      rw [fillDiscs_disc]
      refine List.map_congr_left fun g _ => ?_
      cases g <;> simp [Slice.shift, Slice.setPos, Slice.pos, Nat.add_assoc]

/-- Filling is associative. -/
theorem fillDiscs_fillDiscs (z : κ → List (Slice ι)) (y : J → List (Slice κ)) (w : List (Slice J)) :
    fillDiscs z (fillDiscs y w) = fillDiscs (fun j => fillDiscs z (y j)) w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [fillDiscs_cons, fillDiscs_append, ih, fillDiscs_cons (fun j => fillDiscs z (y j))]
    congr 1
    cases g with
    | min q => rfl
    | max q => rfl
    | disc q k => rw [fillDiscs_disc, fillDiscs_disc, fillDiscs_map_shift]

/-- Replacing every disc by a disc renames the discs. -/
theorem fillDiscs_eq_map (f : κ → ι) (w : List (Slice κ)) :
    fillDiscs (fun k => [Slice.disc 0 (f k)]) w = w.map (Slice.map f) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [fillDiscs_cons, ih, List.map_cons]
    cases g <;> rfl

/-- To rename the discs and then to fill them is to fill every disc according to its new name. -/
theorem fillDiscs_map (z : κ → List (Slice ι)) (f : J → κ) (w : List (Slice J)) :
    fillDiscs z (w.map (Slice.map f)) = fillDiscs (fun j => z (f j)) w := by
  rw [← fillDiscs_eq_map, fillDiscs_fillDiscs]
  refine congrArg (fillDiscs · w) (funext fun j => ?_)
  rw [fillDiscs_disc]
  refine (List.map_congr_left fun g _ => ?_).trans (List.map_id _)
  cases g <;> simp [Slice.shift, Slice.setPos, Slice.pos]

/-- The discs of a filled list may be renamed in the lists that are filled in. -/
theorem map_fillDiscs (z : κ → List (Slice ι)) (f : ι → J) (w : List (Slice κ)) :
    (fillDiscs z w).map (Slice.map f) = fillDiscs (fun k => (z k).map (Slice.map f)) w := by
  rw [← fillDiscs_eq_map, fillDiscs_fillDiscs]
  exact congrArg (fillDiscs · w) (funext fun k => fillDiscs_eq_map f (z k))

/-- The gluing of lists of slices is a filling: the disc `i` of the list put into the disc `j` gets
the name `(j, i)`. -/
theorem glueWord_eq_fillDiscs {I : J → Type} (z : ∀ j, List (Slice (I j))) (w : List (Slice J)) :
    glueWord z w = fillDiscs (fun j => (z j).map (Slice.map (Sigma.mk j))) w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [fillDiscs_cons, ← ih]
    cases g with
    | min q => rfl
    | max q => rfl
    | disc q j => rw [fillDiscs_disc, List.map_map]; simp [glueWord, Function.comp_def]

/-- The discs of a filled list are those of the lists put into its discs, one after the other. -/
theorem discs_fillDiscs (z : κ → List (Slice ι)) (w : List (Slice κ)) :
    discs (fillDiscs z w) = (discs w).flatMap fun k => discs (z k) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [fillDiscs_cons, discs_append, ih]
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p j =>
      have h := discs_map_shift id p (z j)
      rw [List.map_id] at h
      have e : (z j).map (Slice.shift p) = (z j).map fun g => (g.map id).shift p :=
        List.map_congr_left fun g _ => by cases g <;> rfl
      rw [fillDiscs_disc, e, h]
      show _ = (j :: discs w).flatMap _
      rw [List.flatMap_cons]

/-- Filling the discs of a valid list of slices with valid lists of slices gives a valid one. -/
theorem valid_fillDiscs {X : ι → Colour} {Y : κ → Colour} {z : κ → List (Slice ι)}
    (hz : ∀ k, Valid X (Y k).1 0 (z k) (2 * (Y k).2)) {s : Bool} {a b : ℕ} {w : List (Slice κ)}
    (h : Valid Y s a w b) : Valid X s a (fillDiscs z w) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [fillDiscs_cons]
    cases g with
    | min p => exact ⟨hg, ih hw⟩
    | max p => exact ⟨hg, ih hw⟩
    | disc p j =>
      have hp : p ≤ a ∧ ShadedPlanar.shade s p = (Y j).1 := hg
      have h₁ := (hz j).map_shift (X' := X) (f := id) (fun _ => rfl) p (a - p) hp.2
      have e : (z j).map (fun g => (g.map id).shift p) = (z j).map (Slice.shift p) :=
        List.map_congr_left fun g _ => by cases g <;> rfl
      rw [e, show p + 0 + (a - p) = a by omega] at h₁
      have hw' : Valid Y s (a + 2 * (Y j).2) w b := hw
      rw [show a + 2 * (Y j).2 = p + 2 * (Y j).2 + (a - p) by omega] at hw'
      rw [fillDiscs_disc]
      exact h₁.append (ih hw')

/-! ### Filling one disc -/

open Classical in
/-- The lists of slices put into the discs when only the disc `i` is filled. -/
def single (i : κ) (w : List (Slice ι)) (j : κ) : List (Slice ({j // j ≠ i} ⊕ ι)) :=
  if h : j = i then w.map (Slice.map Sum.inr) else [Slice.disc 0 (Sum.inl ⟨j, h⟩)]

/-- Into the disc `i` goes the given list. -/
theorem single_self (i : κ) (w : List (Slice ι)) :
    single i w i = w.map (Slice.map Sum.inr) :=
  dif_pos rfl

/-- Into a disc other than `i` goes this disc itself. -/
theorem single_of_ne {i j : κ} (h : j ≠ i) (w : List (Slice ι)) :
    single i w j = [Slice.disc 0 (Sum.inl ⟨j, h⟩)] :=
  dif_neg h

/-- A disc of the list put into the disc `j` comes from the disc `j`. -/
theorem eq_of_mem_discs_single {i j : κ} {w : List (Slice ι)} {a : {j // j ≠ i} ⊕ ι}
    (h : a ∈ discs (single i w j)) : Sum.elim Subtype.val (fun _ => i) a = j := by
  rcases eq_or_ne j i with rfl | hj
  · rw [single_self, discs_map] at h
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 h
    rfl
  · rw [single_of_ne hj] at h
    obtain rfl := List.mem_singleton.1 h
    rfl

/-- The tangle `T ∘ᵢ S`: the disc `i` of `T` is replaced by the tangle `S`, and the other discs of
`T` are kept. -/
def insertAt {X : ι → Colour} {Y : κ → Colour} {Z : Colour} (T : Picture Y Z) (i : κ)
    (S : Picture X (Y i)) : Picture (Sum.elim (fun j : {j // j ≠ i} => Y j) X) Z where
  word := fillDiscs (single i S.word) T.word
  valid := by
    refine valid_fillDiscs (fun j => ?_) T.valid
    rcases eq_or_ne j i with rfl | h
    · rw [single_self]
      exact valid_map_iff.2 S.valid
    · rw [single_of_ne h]
      exact ⟨⟨Nat.le_refl 0, by simp [ShadedPlanar.shade]⟩, by simp [Valid, Slice.inp, Slice.out]⟩
  nodup := by
    rw [discs_fillDiscs, List.nodup_flatMap]
    refine ⟨fun j _ => ?_, T.nodup.imp fun hne a h h' =>
      hne ((eq_of_mem_discs_single h).symm.trans (eq_of_mem_discs_single h'))⟩
    rcases eq_or_ne j i with rfl | h
    · rw [single_self, discs_map]
      exact S.nodup.map Sum.inr_injective
    · rw [single_of_ne h]
      exact List.nodup_singleton _
  mem a := by
    rw [discs_fillDiscs, List.mem_flatMap]
    rcases a with j | a
    · exact ⟨j, T.mem _, by rw [single_of_ne j.2]; exact List.mem_singleton_self _⟩
    · exact ⟨i, T.mem _, by rw [single_self, discs_map]; exact List.mem_map_of_mem (S.mem a)⟩

/-! ### Algebras over the operad of tangles -/

variable {P : Colour → Type u}

/-- The operations do not depend on the names of the discs. -/
theorem act_eq_of_word {O : Operations P}
    (hO : ∀ {ι κ : Type} {X : κ → Colour} {Y : Colour} (T : Picture X Y) (e : ι ≃ κ)
      (x : ∀ i, P (X i)), O.act (T.relabel e) (fun i => x (e i)) = O.act T x)
    {X : ι → Colour} {X' : κ → Colour} {Y : Colour} {T : Picture X Y} {T' : Picture X' Y}
    {f : κ → ι} (hw : T.word = T'.word.map (Slice.map f)) (hX : ∀ k, X (f k) = X' k)
    {x : ∀ i, P (X i)} {x' : ∀ k, P (X' k)} (hx : ∀ k, x (f k) ≍ x' k) :
    O.act T x = O.act T' x' := by
  obtain rfl : X' = fun k => X (f k) := funext fun k => (hX k).symm
  obtain rfl : x' = fun k => x (f k) := funext fun k => (eq_of_heq (hx k)).symm
  have hd : discs T.word = (discs T'.word).map f := by rw [hw, discs_map]
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun i => ?_⟩
    · have h := T.nodup
      rw [hd] at h
      exact List.inj_on_of_nodup_map h (T'.mem a) (T'.mem b) hab
    · have h := T.mem i
      rw [hd] at h
      obtain ⟨k, -, hk⟩ := List.mem_map.1 h
      exact ⟨k, hk⟩
  rw [← hO T (Equiv.ofBijective f hf) x]
  refine congrArg (fun R : Picture (fun k => X (f k)) Y => O.act R fun k => x (f k))
    (picture_eq_of_word ?_)
  show T.word.map (fun g => (g.map (Equiv.ofBijective f hf).symm).shift 0) = T'.word
  rw [hw, List.map_map]
  refine (List.map_congr_left fun g _ => ?_).trans (List.map_id _)
  cases g <;> simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos]

/-- A tangle which is a single disc acts as the identity. -/
theorem act_of_word_eq_disc {O : Operations P}
    (h₁ : ∀ {c : Colour} (x : Unit → P c), O.act (Picture.one c) x = x ())
    (h₂ : ∀ {ι κ : Type} {X : κ → Colour} {Y : Colour} (T : Picture X Y) (e : ι ≃ κ)
      (x : ∀ i, P (X i)), O.act (T.relabel e) (fun i => x (e i)) = O.act T x)
    {X : ι → Colour} {i : ι} {S : Picture X (X i)} (hS : S.word = [Slice.disc 0 i])
    (x : ∀ i, P (X i)) : O.act S x = x i :=
  (act_eq_of_word h₂ (T' := Picture.one (X i)) (f := fun _ => i) hS (fun _ => rfl)
    fun _ => HEq.rfl).trans (h₁ fun _ => x i)

variable [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- An algebra over the operad of shaded planar tangles: a multilinear map for every tangle, which
depends only on its isotopy class, such that the identity tangles act as identities, renaming the
discs renames the arguments and the tangle `T ∘ᵢ S` acts by the map of `T` with the map of `S` in
its argument `i`. -/
structure IsOperadAlgebra (O : Operations P) : Prop where
  multilinear : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y),
    ∃ f : MultilinearMap ℂ (fun i => P (X i)) (P Y), ∀ x, f x = O.act T x
  isotopic : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y},
    Isotopic T T' → ∀ x, O.act T x = O.act T' x
  act_one : ∀ {c : Colour} (x : Unit → P c), O.act (Picture.one c) x = x ()
  act_relabel : ∀ {ι κ : Type} {X : κ → Colour} {Y : Colour} (T : Picture X Y) (e : ι ≃ κ)
    (x : ∀ i, P (X i)), O.act (T.relabel e) (fun i => x (e i)) = O.act T x
  act_insertAt : ∀ {ι κ : Type} [DecidableEq κ] {X : ι → Colour} {Y : κ → Colour} {Z : Colour}
    (T : Picture Y Z) (i : κ) (S : Picture X (Y i)) (y : ∀ j, P (Y j)) (x : ∀ a, P (X a)),
    O.act (insertAt T i S) (fun | Sum.inl j => y j | Sum.inr a => x a) =
      O.act T (Function.update y i (O.act S x))

variable {O : Operations P}

/-- In an algebra over the operad of tangles several discs may be filled at once. -/
theorem IsOperadAlgebra.act_fillDiscs (h : IsOperadAlgebra O) (n : ℕ) {ι κ : Type} {X : ι → Colour}
    {Y : κ → Colour} {Z : Colour} {T : Picture Y Z} {I : κ → Type} {f : ∀ k, I k → ι}
    {S : ∀ k, Picture (fun i => X (f k i)) (Y k)} {R : Picture X Z}
    (hR : R.word = fillDiscs (fun k => (S k).word.map (Slice.map (f k))) T.word) (l : List κ)
    (hl : l.length ≤ n) (hS : ∀ k ∉ l, ∃ i, (S k).word = [Slice.disc 0 i]) (x : ∀ i, P (X i)) :
    O.act R x = O.act T fun k => O.act (S k) fun i => x (f k i) := by
  classical
  induction n generalizing κ with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    choose i hi using fun k => hS k List.not_mem_nil
    have hY : Y = fun k => X (f k (i k)) := funext fun k => by
      have hv := (S k).valid
      rw [hi k] at hv
      refine Prod.ext ?_ ?_
      · simpa [Valid, Slice.Fits, ShadedPlanar.shade] using hv.1.2
      · have := hv.2
        simp only [Valid, Slice.inp, Slice.out] at this
        omega
    subst hY
    refine act_eq_of_word h.act_relabel (f := fun k => f k (i k)) ?_ (fun _ => rfl) fun k =>
      heq_of_eq (act_of_word_eq_disc (X := fun i => X (f k i)) h.act_one h.act_relabel (hi k)
        fun i => x (f k i)).symm
    rw [hR, ← fillDiscs_eq_map]
    exact congrArg (fillDiscs · T.word) (funext fun k => by rw [hi k]; rfl)
  | succ n ih =>
    rcases l with - | ⟨k₀, l⟩
    · exact ih hR [] (Nat.zero_le n) hS
    let I₁ : {j // j ≠ k₀} ⊕ I k₀ → Type := Sum.elim (fun j => I j) fun _ => Unit
    let f₁ : ∀ a, I₁ a → ι := fun
      | Sum.inl j => f j
      | Sum.inr i => fun _ => f k₀ i
    let S₁ : ∀ a, Picture (fun i => X (f₁ a i))
        (Sum.elim (fun j : {j // j ≠ k₀} => Y j) (fun i => X (f k₀ i)) a) := fun
      | Sum.inl j => S j
      | Sum.inr i => Picture.one (X (f k₀ i))
    have e := ih (T := insertAt T k₀ (S k₀)) (I := I₁) (f := f₁) (S := S₁) ?_
      (l.filterMap fun j => if hj : j = k₀ then none else some (Sum.inl ⟨j, hj⟩))
      ((List.length_filterMap_le _ _).trans (Nat.le_of_succ_le_succ hl)) ?_
    · rw [e]
      have e₂ := h.act_insertAt T k₀ (S k₀) (fun k => O.act (S k) fun i => x (f k i))
        fun i => x (f k₀ i)
      rw [Function.update_eq_self] at e₂
      rw [← e₂]
      refine congrArg (O.act (insertAt T k₀ (S k₀))) (funext fun a => ?_)
      rcases a with j | i
      · rfl
      · exact h.act_one _
    · rw [hR]
      show _ = fillDiscs _ (fillDiscs (single k₀ (S k₀).word) T.word)
      rw [fillDiscs_fillDiscs]
      refine congrArg (fillDiscs · T.word) (funext fun k => ?_)
      rcases eq_or_ne k k₀ with rfl | hk
      · rw [single_self, fillDiscs_map]
        exact (fillDiscs_eq_map (f k) (S k).word).symm
      · rw [single_of_ne hk, fillDiscs_disc]
        refine (List.map_id _).symm.trans (List.map_congr_left fun g _ => ?_)
        cases g <;> simp [Slice.shift, Slice.setPos, Slice.pos]
    · rintro (j | i) ha
      · refine hS j fun hj => ha (List.mem_filterMap.2 ⟨j, ?_, dif_neg j.2⟩)
        exact (List.mem_cons.1 hj).resolve_left j.2
      · exact ⟨(), rfl⟩

/-- In a shaded planar algebra the tangle `T ∘ᵢ S` acts by the map of `T` with the map of `S` in its
argument `i`. -/
theorem act_insertAt [DecidableEq κ] (h : IsPlanarAlgebra O) {X : ι → Colour} {Y : κ → Colour}
    {Z : Colour} (T : Picture Y Z) (i : κ) (S : Picture X (Y i)) (y : ∀ j, P (Y j))
    (x : ∀ a, P (X a)) :
    O.act (insertAt T i S) (fun | Sum.inl j => y j | Sum.inr a => x a) =
      O.act T (Function.update y i (O.act S x)) := by
  let e : Option {j // j ≠ i} ≃ κ :=
    { toFun := fun o => o.elim i Subtype.val
      invFun := fun j => if hj : j = i then none else some ⟨j, hj⟩
      left_inv := by
        rintro (- | j)
        · simp
        · simp [j.2]
      right_inv := fun j => by by_cases hj : j = i <;> simp [hj] }
  let I : Option {j // j ≠ i} → Type := fun o => o.elim ι fun _ => Unit
  let X' : ∀ o, I o → Colour := fun
    | none => X
    | some j => fun _ => Y j
  let S' : ∀ o, Picture (X' o) (Y (e o)) := fun
    | none => S
    | some j => Picture.one (Y j)
  let f : (Σ o, I o) → {j // j ≠ i} ⊕ ι := fun
    | ⟨none, a⟩ => Sum.inr a
    | ⟨some j, _⟩ => Sum.inl j
  let x' : ∀ q : Σ o, I o, P (X' q.1 q.2) := fun
    | ⟨none, a⟩ => x a
    | ⟨some j, _⟩ => y j
  have h₁ : O.act (insertAt T i S) (fun | Sum.inl j => y j | Sum.inr a => x a) =
      O.act ((T.relabel e).glue S') x' := by
    refine act_eq_of_word h.act_relabel (f := f) ?_ ?_ ?_
    · let F : Option {j // j ≠ i} → List (Slice ({j // j ≠ i} ⊕ ι)) := fun o =>
        ((S' o).word.map (Slice.map (Sigma.mk o))).map (Slice.map f)
      have hT : (T.relabel e).word = T.word.map (Slice.map e.symm) :=
        List.map_congr_left fun g _ => by
          cases g <;> simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos]
      show fillDiscs (single i S.word) T.word =
        (glueWord (fun o => (S' o).word) (T.relabel e).word).map (Slice.map f)
      rw [glueWord_eq_fillDiscs, hT, fillDiscs_map, map_fillDiscs]
      refine congrArg (fillDiscs · T.word) (funext fun k => ?_)
      show single i S.word k = F (e.symm k)
      rcases eq_or_ne k i with rfl | hk
      · rw [single_self, show e.symm k = none from dif_pos rfl]
        simp only [F, List.map_map]
        exact List.map_congr_left fun g _ => by cases g <;> rfl
      · rw [single_of_ne hk, show e.symm k = some ⟨k, hk⟩ from dif_neg hk]
        rfl
    · rintro ⟨- | j, a⟩ <;> rfl
    · rintro ⟨- | j, a⟩ <;> rfl
  rw [h₁, h.act_glue, ← h.act_relabel T e]
  refine congrArg (O.act (T.relabel e)) (funext fun o => ?_)
  rcases o with - | j
  · exact (Function.update_self i _ y).symm
  · exact (h.act_one _).trans (Function.update_of_ne j.2 _ y).symm

/-- **Gluing one at a time.** A shaded planar algebra is an algebra over the operad of shaded planar
tangles. -/
theorem isPlanarAlgebra_iff : IsPlanarAlgebra O ↔ IsOperadAlgebra O := by
  refine ⟨fun h => ⟨h.multilinear, h.isotopic, h.act_one, h.act_relabel, act_insertAt h⟩,
    fun h => ⟨h.multilinear, h.isotopic, h.act_one, h.act_relabel, @fun J I X Y Z T S x => ?_⟩⟩
  exact h.act_fillDiscs (discs T.word).length (X := fun q => X q.1 q.2) (f := Sigma.mk) (S := S)
    (R := T.glue S) (glueWord_eq_fillDiscs (fun j => (S j).word) T.word) (discs T.word) le_rfl
    (fun k hk => (hk (T.mem k)).elim) x

end Checks.ShadedAlgebra

import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.FiniteTypeFoundations.QTangle.KnotSlide
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# The value of a stack of two q-tangle diagrams

A diagram that is one diagram above another has as value the values of the two parts, side by
side, with the pieces joined. A circle made of pieces may begin at any of them. Powers of `ν` on the
pieces become their product on the component.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.IsStack`: one diagram above another.
* `FiniteTypeFoundations.QTangleDecomposition.IsStack.completedChordsToJacobi_withNu`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue)

namespace QTangleDecomposition

variable {X Y Z W : Type} {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c : X → List (Y ⊕ Z)}

/-- The points of a piece of a stack of `A` on `B`, the cuts counted in the stack: those of `A`
above its bottom line, and those of `B`. -/
def stackPoints (A : QTangleDecomposition Y) (B : QTangleDecomposition Z) : Y ⊕ Z → List (ℕ × ℕ) :=
  Sum.elim (fun y => (A.walk y).filter fun s => decide (s.1 < A.levels.length))
    fun z => (B.walk z).map fun s => (A.levels.length + s.1, s.2)

/-- The diagram `D` is the diagram `A` above the diagram `B`, its component `x` consisting of the
components of the two named by `c x`, in this order along it. -/
structure IsStack (D : QTangleDecomposition X) (A : QTangleDecomposition Y) (B : QTangleDecomposition Z)
    (c : X → List (Y ⊕ Z)) : Prop where
  /-- The levels are those of the upper diagram followed by those of the lower one. -/
  levels : D.levels = A.levels ++ B.levels
  /-- The top word is that of the upper diagram. -/
  top : D.top = A.top
  /-- The two diagrams share a word. -/
  middle : A.bottom = B.top
  /-- The bottom word is that of the lower diagram. -/
  bottom : D.bottom = B.bottom
  /-- The lists say how the components are joined. -/
  joining : IsJoining (skeletonKinds (Sum.elim A.closed B.closed)) (skeletonKinds D.closed) c
  /-- A component runs through the points of its pieces. -/
  walk : ∀ x, (skeletonKinds D.closed x).SameLegs (D.walk x) ((c x).flatMap (stackPoints A B))

/-- Membership in the points of a stack of levels. -/
theorem mem_points_iff {t : NonAssocWord Bool} {ls : List Kontsevich.Level} {s : ℕ × ℕ} :
    s ∈ QTangle.points t ls ↔
      s.1 ≤ ls.length ∧ s.2 < ((QTangle.dirs t ls).getD s.1 []).length := by
  obtain ⟨j, i⟩ := s
  simp [QTangle.points, Kontsevich.Level.cutPoints, List.mem_flatMap]

theorem IsStack.length_levels (h : D.IsStack A B c) :
    D.levels.length = A.levels.length + B.levels.length := by
  rw [h.levels, List.length_append]

/-- The directions on the cuts of the upper part. -/
theorem IsStack.dirs_left (h : D.IsStack A B c) {j : ℕ} (hj : j ≤ A.levels.length) :
    (QTangle.dirs D.top D.levels).getD j [] = (QTangle.dirs A.top A.levels).getD j [] := by
  unfold QTangle.dirs
  rw [h.levels, h.top, List.map_append, ← List.cons_append, List.map_append,
    List.getD_append _ _ _ _ (by simpa using Nat.lt_succ_of_le hj)]

/-- The directions on the cuts of the lower part. -/
theorem IsStack.dirs_right (h : D.IsStack A B c) (j : ℕ) :
    (QTangle.dirs D.top D.levels).getD (A.levels.length + j) [] =
      (QTangle.dirs B.top B.levels).getD j [] := by
  have e : (D.top :: D.levels.map Kontsevich.Level.bottom)[A.levels.length + j]? =
      (B.top :: B.levels.map Kontsevich.Level.bottom)[j]? := by
    rw [h.levels, h.top, List.map_append, ← List.cons_append]
    rcases j with _ | j
    · rw [List.getElem?_append_left (by simp), ← A.joins,
        List.getElem?_append_right (by simp)]
      simp [h.middle]
    · rw [List.getElem?_append_right (by simp), List.getElem?_cons_succ]
      congr 1
      simp
      omega
  simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, e]

theorem IsStack.mem_points_left (h : D.IsStack A B c) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points A.top A.levels) : s ∈ QTangle.points D.top D.levels := by
  rw [mem_points_iff] at hs ⊢
  rw [h.length_levels, h.dirs_left hs.1]
  exact ⟨by omega, hs.2⟩

theorem IsStack.mem_points_right (h : D.IsStack A B c) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points B.top B.levels) :
    (A.levels.length + s.1, s.2) ∈ QTangle.points D.top D.levels := by
  rw [mem_points_iff] at hs ⊢
  rw [h.length_levels]
  exact ⟨by omega, by rw [h.dirs_right]; exact hs.2⟩

theorem IsStack.mem_points_of_le (h : D.IsStack A B c) (s : D.Strand)
    (hs : s.1.1 ≤ A.levels.length) : s.1 ∈ QTangle.points A.top A.levels := by
  have := mem_points_iff.mp s.2
  rw [mem_points_iff]
  exact ⟨hs, h.dirs_left hs ▸ this.2⟩

theorem IsStack.mem_points_of_ge (h : D.IsStack A B c) (s : D.Strand)
    (hs : A.levels.length ≤ s.1.1) :
    (s.1.1 - A.levels.length, s.1.2) ∈ QTangle.points B.top B.levels := by
  have hD := mem_points_iff.mp s.2
  rw [h.length_levels] at hD
  rw [mem_points_iff]
  refine ⟨by omega, ?_⟩
  rw [← h.dirs_right, Nat.add_sub_cancel' hs]
  exact hD.2

theorem IsStack.isUp_left (h : D.IsStack A B c) {s : ℕ × ℕ} (hs : s.1 ≤ A.levels.length) :
    D.isUp s = A.isUp s := by
  unfold QTangleDecomposition.isUp QTangle.isUp
  rw [h.dirs_left hs]

theorem IsStack.isUp_right (h : D.IsStack A B c) (s : ℕ × ℕ) :
    D.isUp (A.levels.length + s.1, s.2) = B.isUp s := by
  unfold QTangleDecomposition.isUp QTangle.isUp
  rw [h.dirs_right]

/-- The pieces of a stack joined as intervals. -/
theorem IsStack.isJoining (h : D.IsStack A B c) :
    IsJoining (skeletonKinds fun _ : Y ⊕ Z => false) (skeletonKinds D.closed) c :=
  ⟨h.joining.toIsCutting, fun s => Or.inr ⟨fun _ _ => rfl,
    skeletonKinds_interval_or_circle D.closed s⟩⟩

variable {R : Type*} [CommRing R] [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))

/-- A level of a part of a diagram, seen in the diagram. -/
theorem pull_levelValue_eq {m : ℕ} {f : D.Strand → Option A.Strand}
    (hf : ∀ k i, f k = some i → k.1 = (m + i.1.1, i.1.2))
    (hf' : ∀ k, m ≤ k.1.1 → k.1.1 < m + A.levels.length → f k ≠ none)
    (j : Fin A.levels.length) (hj : m + j < D.levels.length)
    (hl : D.levels[m + j.1] = A.levels[j.1]) :
    pull R f (A.levelValue Φ j) = D.levelValue Φ ⟨m + j, hj⟩ := by
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.pull_pull]
  have key : ∀ lA lD : Kontsevich.Level, lD = lA →
      pull R (fun k => (f k).bind fun s : A.Strand =>
          if h : s.1.1 = (j : ℕ) ∧ s.1.2 < lA.shape.width then some ⟨s.1.2, h.2⟩ else none)
          (Kontsevich.Level.Shape.value Φ lA.shape) =
        pull R (fun s : D.Strand =>
          if h : s.1.1 = (⟨m + j, hj⟩ : Fin D.levels.length).1 ∧ s.1.2 < lD.shape.width then
            some ⟨s.1.2, h.2⟩ else none)
          (Kontsevich.Level.Shape.value Φ lD.shape) := by
    rintro lA _ rfl
    refine DFunLike.congr_fun (congrArg (fun F => pull R F) (funext fun k => ?_)) _
    cases hk : f k with
    | none =>
      rw [Option.bind_none, dif_neg]
      rintro ⟨h1, -⟩
      dsimp only at h1
      exact hf' k (by omega) (by omega) hk
    | some i =>
      have := hf k i hk
      rw [Option.bind_some]
      have h1 : k.1.1 = m + i.1.1 := by rw [this]
      have h2 : k.1.2 = i.1.2 := by rw [this]
      dsimp only
      split_ifs with ha hb hb
      · simp [h2]
      · exact absurd ⟨by omega, by omega⟩ hb
      · exact absurd ⟨by omega, by omega⟩ ha
      · rfl
  exact key A.levels[j] D.levels[(⟨m + j, hj⟩ : Fin D.levels.length)] hl

variable [DecidableEq Y] [DecidableEq W] [Fintype W]

/-- The levels of a part glue to the value of the part. -/
theorem glue_pull_levelValues {f f' : D.Strand → Option A.Strand}
    (hff : pull R f (List.ofFn (A.levelValue Φ)).prod =
      pull R f' (List.ofFn (A.levelValue Φ)).prod)
    {e : A.Strand → D.Strand} (he : ∀ k i, f' k = some i ↔ e i = k)
    (hsub : ∀ k, f k ≠ none → f' k = f k)
    (hup : ∀ i, D.isUp (e i).1 = A.isUp i.1) {p : D.Strand → W × ℕ} (hp : Function.Injective p)
    {ι : Y → W} {ι' : W → Option Y} (hι : ∀ w y, ι' w = some y ↔ ι y = w)
    (hpe : ∀ k i, f k = some i → p k = (ι (A.piece i).1, (A.piece i).2)) :
    glue R p (fun s => !D.isUp s.1) (pull R f (List.ofFn (A.levelValue Φ)).prod) =
      pull R ι' (A.compositeValue Φ) := by
  have hinj : Function.Injective ι := fun a b hab =>
    Option.some_injective _ (((hι _ a).mpr hab).symm.trans ((hι _ b).mpr rfl))
  let p' : D.Strand → W × ℕ := fun k => match f' k with
    | some i => (ι (A.piece i).1, 2 * (A.piece i).2)
    | none => ((p k).1, 2 * (p k).2 + 1)
  have hp' : Function.Injective p' := by
    intro a b hab
    simp only [p'] at hab
    split at hab <;> split at hab
    · rename_i i hi _ j hj
      rw [Prod.mk.injEq] at hab
      have : A.piece i = A.piece j := Prod.ext (hinj hab.1) (by omega)
      rw [← (he a i).mp hi, ← (he b j).mp hj, piece_injective A this]
    · rw [Prod.mk.injEq] at hab; omega
    · rw [Prod.mk.injEq] at hab; omega
    · rw [Prod.mk.injEq] at hab
      exact hp (Prod.ext hab.1 (by omega))
  have hp'e : ∀ i, p' (e i) = (ι (A.piece i).1, 2 * (A.piece i).2) := fun i => by
    simp [p', (he (e i) i).mpr rfl]
  have h1 : glue R p (fun s => !D.isUp s.1) (pull R f (List.ofFn (A.levelValue Φ)).prod) =
      glue R p' (fun s => !D.isUp s.1) (pull R f (List.ofFn (A.levelValue Φ)).prod) := by
    refine CompletedChordAlgebra.glue_congr_of_supportedOn hp' hp (S := {a | f a ≠ none})
      ?_ ?_ (fun _ _ => rfl) (CompletedChordAlgebra.supportedOn_pull _ _)
    · intro a ha
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp ha
      rw [hpe a i hi, ← (he a i).mp ((hsub a ha).trans hi), hp'e]
    · intro a ha b hb _ hlt
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp ha
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hb
      rw [← (he a i).mp ((hsub a ha).trans hi), ← (he b j).mp ((hsub b hb).trans hj), hp'e,
        hp'e] at hlt
      rw [hpe a i hi, hpe b j hj]
      omega
  have hpι : Function.Injective fun i : A.Strand => (ι (A.piece i).1, (A.piece i).2) :=
    fun a b hab => by
      rw [Prod.mk.injEq] at hab
      exact piece_injective A (Prod.ext (hinj hab.1) hab.2)
  rw [h1, hff, CompletedChordAlgebra.glue_pull_of_injective he hp',
    show A.compositeValue Φ = glue R A.piece (fun s => !A.isUp s.1)
      (List.ofFn (A.levelValue Φ)).prod from rfl,
    CompletedChordAlgebra.pull_glue_of_injective hι (piece_injective A)]
  refine CompletedChordAlgebra.glue_congr_of_supportedOn hpι ?_ (S := Set.univ) ?_ ?_ ?_
    (fun _ => ChordAlgebra.mem_supportedOn_univ _)
  · intro a b hab
    simp only [hp'e, Prod.mk.injEq] at hab
    exact piece_injective A (Prod.ext (hinj hab.1) (by omega))
  · intro a _
    rw [hp'e]
  · intro a _ b _ _ hlt
    simp only [hp'e]
    omega
  · intro a _
    rw [hup]

variable [DecidableEq X]

omit [DecidableEq Y] [DecidableEq W] [Fintype W] [Algebra ℚ R] in
/-- The value is the joining of the short strands, each turned in its place. -/
theorem completedChordsToJacobi_glue_congr {p q : D.Strand → X × ℕ} (hp : Function.Injective p)
    (hq : Function.Injective q) (l : X → List D.Strand)
    (hl : IsJoining (skeletonKinds fun _ : D.Strand => false) (skeletonKinds D.closed) l)
    (hsp : ∀ x, ∀ y ∈ l x, (p y).1 = x) (hsq : ∀ x, ∀ y ∈ l x, (q y).1 = x)
    (hop : ∀ x, ∃ l' : List D.Strand, (skeletonKinds D.closed x).SameLegs (l x) l' ∧
      l'.Pairwise fun a b => (p a).2 < (p b).2)
    (hoq : ∀ x, ∃ l' : List D.Strand, (skeletonKinds D.closed x).SameLegs (l x) l' ∧
      l'.Pairwise fun a b => (q a).2 < (q b).2)
    (r : D.Strand → Bool) (u : CompletedChordAlgebra R D.Strand) (d : ℕ) :
    (completedChordsToJacobi R D.closed (glue R p r u)).1 d =
      (completedChordsToJacobi R D.closed (glue R q r u)).1 d := by
  have hid : Function.Injective fun s : D.Strand => (s, 0) := fun a b hab => (Prod.mk.inj hab).1
  have key : ∀ {p : D.Strand → X × ℕ}, Function.Injective p →
      glue R p r u = glue R p (fun _ => false) (glue R (fun s => (s, 0)) r u) := fun {p} hp =>
    (CompletedChordAlgebra.glue_glue R hid hp r (fun _ => false) hp (fun _ => rfl)
      (fun _ _ _ hlt => Or.inl hlt) (fun a => (Bool.xor_false _).symm) u).symm
  rw [key hp, key hq, completedChordsToJacobi_glue hp hl hsp hop,
    completedChordsToJacobi_glue hq hl hsq hoq]

variable [DecidableEq Z] [Fintype Y] [Fintype Z]

omit [Algebra ℚ R] in
/-- A series on one strand commutes with every series. -/
theorem commute_completed_pull_single {ι : Type} [DecidableEq ι] [Fintype ι] (t : ι)
    (x : CompletedChordAlgebra R (Fin 1)) (u : CompletedChordAlgebra R ι) :
    Commute (pull R (singleStrand t) x) u :=
  GradedCompletion.commute_of_forall_component fun i k => by
    rw [CompletedChordAlgebra.component_pull]
    exact commute_pull_single t _ _

omit [Algebra ℚ R] in
/-- Products of series on single pieces slide to the top of their components. -/
theorem glue_prod_single_mul {ι κ T : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {p : ι → κ × ℕ} (hp : Function.Injective p) (L : List T) (e : T → ι)
    (a : T → CompletedChordAlgebra R (Fin 1)) (u : CompletedChordAlgebra R ι) :
    glue R p (fun _ => false) ((L.map fun t => pull R (singleStrand (e t)) (a t)).prod * u) =
      (L.map fun t => pull R (singleStrand (p (e t)).1) (a t)).prod *
        glue R p (fun _ => false) u := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
      completed_glue_pull_single_mul hp, ih, mul_assoc]

omit [DecidableEq Y] [DecidableEq W] [Fintype W] in
/-- The powers of `ν` on the pieces of one component are their sum. -/
theorem prod_single_pow [Fintype X] {T : Type} (x : X) (n : T → ℕ) (L : List T) :
    (L.map fun t => pull R (singleStrand x) (nu Φ ^ n t)).prod =
      pull R (singleStrand x) (nu Φ ^ (L.map n).sum) := by
  induction L with
  | nil => simp
  | cons t L ih => rw [List.map_cons, List.prod_cons, ih, ← map_mul, ← pow_add, List.map_cons,
      List.sum_cons]

omit [DecidableEq W] [Fintype W] in
/-- **The value of a stack is the values of its parts, side by side, with the pieces joined**, the
powers of `ν` adding up along each component. -/
theorem IsStack.completedChordsToJacobi_withNu [Fintype X] (h : D.IsStack A B c) (nA : Y → ℕ)
    (nB : Z → ℕ) (nD : X → ℕ) (hnD : ∀ x, nD x = ((c x).map (Sum.elim nA nB)).sum) (d : ℕ) :
    (completedChordsToJacobi R D.closed (D.withNu Φ nD)).1 d =
      joinSpace R h.isJoining
        ((completedChordsToJacobi R (fun _ => false)
          (pull R (Sum.elim some fun _ => none) (A.withNu Φ nA) *
            pull R (Sum.elim (fun _ => none) some) (B.withNu Φ nB))).1 d) := by
  classical
  let : BEq (Y ⊕ Z) := instBEqOfDecidableEq
  set n := A.levels.length with hn
  set r : D.Strand → Bool := fun s => !D.isUp s.1 with hr
  let toA : D.Strand → Option A.Strand := fun s =>
    if hs : s.1.1 < n then some ⟨s.1, h.mem_points_of_le s hs.le⟩ else none
  let toA' : D.Strand → Option A.Strand := fun s =>
    if hs : s.1.1 ≤ n then some ⟨s.1, h.mem_points_of_le s hs⟩ else none
  let toB : D.Strand → Option B.Strand := fun s =>
    if hs : n ≤ s.1.1 then some ⟨_, h.mem_points_of_ge s hs⟩ else none
  let eA : A.Strand → D.Strand := fun i => ⟨i.1, h.mem_points_left i.2⟩
  let eB : B.Strand → D.Strand := fun i => ⟨_, h.mem_points_right i.2⟩
  let p : D.Strand → (Y ⊕ Z) × ℕ := fun s =>
    if hs : s.1.1 < n then
      (Sum.inl (A.piece ⟨s.1, h.mem_points_of_le s hs.le⟩).1,
        (A.piece ⟨s.1, h.mem_points_of_le s hs.le⟩).2)
    else (Sum.inr (B.piece ⟨_, h.mem_points_of_ge s (not_lt.mp hs)⟩).1,
      (B.piece ⟨_, h.mem_points_of_ge s (not_lt.mp hs)⟩).2)
  have hp : Function.Injective p := by
    intro a b hab
    simp only [p] at hab
    split_ifs at hab with ha hb hb <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and,
      Sum.inl.injEq, Sum.inr.injEq] at hab
    · have e := congrArg Subtype.val (piece_injective A (Prod.ext hab.1 hab.2))
      exact Subtype.ext e
    · have e := congrArg Subtype.val (piece_injective B (Prod.ext hab.1 hab.2))
      simp only [Prod.mk.injEq] at e
      exact Subtype.ext (Prod.ext (by omega) e.2)
  have heA : ∀ k i, toA' k = some i ↔ eA i = k := by
    intro k i
    constructor
    · intro hk
      simp only [toA'] at hk
      split_ifs at hk
      cases hk
      rfl
    · rintro rfl
      exact dif_pos (mem_points_iff.mp i.2).1
  have heB : ∀ k i, toB k = some i ↔ eB i = k := by
    intro k i
    constructor
    · intro hk
      simp only [toB] at hk
      split_ifs at hk with hs
      cases hk
      exact Subtype.ext (Prod.ext (Nat.add_sub_cancel' hs) rfl)
    · rintro rfl
      simp only [toB, eB]
      rw [dif_pos (Nat.le_add_right n _)]
      exact congrArg some (Subtype.ext (Prod.ext (Nat.add_sub_cancel_left n _) rfl))
  have hlA : ∀ {f : D.Strand → Option A.Strand}, (∀ k i, f k = some i → eA i = k) →
      (∀ k, k.1.1 < n → f k ≠ none) →
      pull R f (List.ofFn (A.levelValue Φ)).prod =
        (List.ofFn fun j : Fin n => D.levelValue Φ ⟨j, by rw [h.length_levels]; omega⟩).prod := by
    intro f hf hf'
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    refine (pull_levelValue_eq Φ (m := 0) (fun k i hk => ?_) (fun k _ hk => hf' k (by omega)) j
      (by rw [h.length_levels]; omega) ?_).trans (congrArg _ (Fin.ext (Nat.zero_add _)))
    · rw [← hf k i hk, Nat.zero_add]
    · simp only [h.levels, Nat.zero_add]
      exact List.getElem_append_left j.2
  have hlB : pull R toB (List.ofFn (B.levelValue Φ)).prod =
      (List.ofFn fun j : Fin B.levels.length =>
        D.levelValue Φ ⟨n + j, by rw [h.length_levels]; omega⟩).prod := by
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    refine pull_levelValue_eq Φ (m := n) (fun k i hk => ?_) (fun k hk _ => ?_) j
      (by rw [h.length_levels]; omega) ?_
    · rw [← (heB k i).mp hk]
    · simp [toB, hk]
    · simp only [h.levels]
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
  have hAA : ∀ k i, toA k = some i → eA i = k := fun k i hk => by
    simp only [toA] at hk
    split_ifs at hk
    cases hk
    rfl
  have hsplit : (List.ofFn (D.levelValue Φ)).prod =
      pull R toA (List.ofFn (A.levelValue Φ)).prod *
        pull R toB (List.ofFn (B.levelValue Φ)).prod := by
    rw [hlA hAA (fun k hk => by simp [toA, hk]), hlB, ← List.prod_append, ← List.ofFn_fin_append]
    refine congrArg List.prod ?_
    rw [List.ofFn_congr h.length_levels]
    refine congrArg List.ofFn (funext fun j => ?_)
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; rfl
    | right j => rw [Fin.append_right]; rfl
  have hglue : glue R p r (List.ofFn (D.levelValue Φ)).prod =
      pull R (Sum.elim some fun _ => none) (A.compositeValue Φ) *
        pull R (Sum.elim (fun _ => none) some) (B.compositeValue Φ) := by
    rw [hsplit, CompletedChordAlgebra.glue_mul_of_supportedOn hp (S := {a | a.1.1 < n})
      (S' := {a | n ≤ a.1.1}) ?_ ?_ ?_]
    · congr 1
      · refine glue_pull_levelValues Φ (ι := Sum.inl) ((hlA hAA fun k hk => by simp [toA, hk]).trans
          (hlA (fun k i hk => (heA k i).mp hk) fun k hk => by simp [toA', hk.le]).symm)
          heA ?_
          (fun i => h.isUp_left (mem_points_iff.mp i.2).1) hp ?_ fun k i hk => ?_
        · intro k hk
          simp only [toA, toA'] at hk ⊢
          split_ifs at hk with hs
          · rw [dif_pos hs.le, dif_pos hs]
          · exact absurd rfl hk
        · rintro (y | z) y' <;> simp [eq_comm]
        · simp only [toA] at hk
          split_ifs at hk with hs
          cases hk
          exact dif_pos hs
      · refine glue_pull_levelValues Φ (ι := Sum.inr) rfl heB (fun k _ => rfl)
          (fun i => h.isUp_right i.1) hp ?_ fun k i hk => ?_
        · rintro (y | z) y' <;> simp [eq_comm]
        · simp only [toB] at hk
          split_ifs at hk with hs
          cases hk
          exact dif_neg (not_lt.mpr hs)
    · intro a ha b hb hab
      simp only [Set.mem_ofPred_eq] at ha hb
      simp only [p, dif_pos ha, dif_neg (not_lt.mpr hb), reduceCtorEq] at hab
    · exact (CompletedChordAlgebra.supportedOn_pull _ _).mono fun a ha => by
        simp only [Set.mem_ofPred_eq, toA] at ha ⊢
        by_contra hne
        exact ha (dif_neg hne)
    · exact (CompletedChordAlgebra.supportedOn_pull _ _).mono fun a ha => by
        simp only [Set.mem_ofPred_eq, toB] at ha ⊢
        by_contra hne
        exact ha (dif_neg hne)

  choose site hsite using h.joining.toIsCutting.cover
  have hsite' : ∀ {x t}, t ∈ c x → site t = x := fun {x t} ht => by
    by_contra hne
    exact h.joining.toIsCutting.disjoint _ _ hne (hsite t) ht
  let p' : Y ⊕ Z → X × ℕ := fun t => (site t, (c (site t)).idxOf t)
  have hp' : Function.Injective p' := by
    intro a b hab
    simp only [p', Prod.mk.injEq] at hab
    rw [← hab.1] at hab
    exact (List.idxOf_inj (hsite a)).mp hab.2
  have hmemp : ∀ (s : D.Strand) (t : Y ⊕ Z), s.1 ∈ stackPoints A B t → (p s).1 = t := by
    rintro s (y | z) hs
    · simp only [stackPoints, Sum.elim_inl, List.mem_filter, decide_eq_true_eq] at hs
      have hs2 : s.1.1 < n := hs.2
      simp only [p, dif_pos hs2]
      exact congrArg Sum.inl
        ((A.componentOf_eq_iff ⟨s.1, h.mem_points_of_le s hs.2.le⟩ y).mpr hs.1)
    · simp only [stackPoints, Sum.elim_inr, List.mem_map] at hs
      obtain ⟨i, hi, hsi⟩ := hs
      have hs1 : s.1.1 = n + i.1 := (congrArg Prod.fst hsi).symm
      have hs2 : s.1.2 = i.2 := (congrArg Prod.snd hsi).symm
      simp only [p, dif_neg (show ¬ s.1.1 < n by omega)]
      have e : (s.1.1 - n, s.1.2) = i := Prod.ext (by omega) hs2
      exact congrArg Sum.inr ((B.componentOf_eq_iff
        ⟨_, h.mem_points_of_ge s (by omega)⟩ z).mpr (e.symm ▸ hi))
  have hcomp : ∀ s : D.Strand, D.componentOf s = site (p s).1 := fun s => by
    have hs := (D.componentOf_eq_iff s _).mp rfl
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.mp ((h.walk _).perm.mem_iff.mp hs)
    rw [hmemp s t hst, hsite' ht]
  set flat : X → List (ℕ × ℕ) := fun x => (c x).flatMap (stackPoints A B) with hflat
  let q : D.Strand → X × ℕ := fun s => (D.componentOf s, (flat (D.componentOf s)).idxOf s.1)
  have hmemflat : ∀ s : D.Strand, s.1 ∈ flat (D.componentOf s) := fun s =>
    (h.walk _).perm.mem_iff.mp ((D.componentOf_eq_iff s _).mp rfl)
  have hq : Function.Injective q := by
    intro a b hab
    simp only [q, Prod.mk.injEq] at hab
    rw [← hab.1] at hab
    exact Subtype.ext ((List.idxOf_inj (hmemflat a)).mp hab.2)
  have hpw : ∀ x, (flat x).Pairwise fun u v => ∀ a b : D.Strand, a.1 = u → b.1 = v →
      (p' (p a).1).2 < (p' (p b).1).2 ∨ ((p a).1 = (p b).1 ∧ (p a).2 < (p b).2) := by
    intro x
    refine List.pairwise_flatMap.mpr ⟨fun t _ => ?_, ?_⟩
    · have hidx : ∀ {l : List (ℕ × ℕ)}, l.Nodup →
          l.Pairwise fun u v => l.idxOf u < l.idxOf v := fun {l} hl => by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rwa [hl.idxOf_getElem i hi, hl.idxOf_getElem j hj]
      rcases t with y | z
      · refine ((hidx (A.walk_nodup y).1).filter _).imp_of_mem fun {u v} hu hv hlt a b ha hb =>
          Or.inr ?_
        subst ha hb
        have h1 := List.mem_filter.mp hu
        have h2 := List.mem_filter.mp hv
        simp only [decide_eq_true_eq] at h1 h2
        have ha1 : a.1.1 < n := h1.2
        have hb1 : b.1.1 < n := h2.2
        simp only [p, dif_pos ha1, dif_pos hb1, QTangleDecomposition.piece]
        rw [(A.componentOf_eq_iff _ y).mpr h1.1, (A.componentOf_eq_iff _ y).mpr h2.1]
        exact ⟨rfl, hlt⟩
      · refine List.pairwise_map.mpr ((hidx (B.walk_nodup z).1).imp_of_mem
          fun {u v} hu hv hlt a b ha hb => Or.inr ?_)
        have ha1 : ¬ a.1.1 < n := by rw [ha]; exact (Nat.le_add_right n _).not_gt
        have hb1 : ¬ b.1.1 < n := by rw [hb]; exact (Nat.le_add_right n _).not_gt
        have hau : (a.1.1 - n, a.1.2) = u := by rw [ha]; simp [n]
        have hbv : (b.1.1 - n, b.1.2) = v := by rw [hb]; simp [n]
        simp only [p, dif_neg ha1, dif_neg hb1, QTangleDecomposition.piece]
        have hu' : (a.1.1 - n, a.1.2) ∈ B.walk z := hau.symm ▸ hu
        have hv' : (b.1.1 - n, b.1.2) ∈ B.walk z := hbv.symm ▸ hv
        rw [(B.componentOf_eq_iff _ z).mpr hu', (B.componentOf_eq_iff _ z).mpr hv']
        exact ⟨rfl, by rw [hau, hbv]; exact hlt⟩
    · refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_)
      intro u hu v hv a b ha hb
      subst ha hb
      refine Or.inl ?_
      rw [hmemp a _ hu, hmemp b _ hv]
      have e1 := hsite' (List.getElem_mem hi)
      have e2 := hsite' (List.getElem_mem hj)
      simp only [p', e1, e2, (h.joining.toIsCutting.nodup x).idxOf_getElem]
      exact hij
  have hglue2 : glue R p' (fun _ => false) (glue R p r (List.ofFn (D.levelValue Φ)).prod) =
      glue R q r (List.ofFn (D.levelValue Φ)).prod := by
    refine CompletedChordAlgebra.glue_glue R hp hp' r (fun _ => false) hq (fun a => hcomp a) ?_
      (fun a => (Bool.xor_false _).symm) _
    intro a b hab hlt
    simp only [q] at hab hlt
    rw [← hab] at hlt
    have hia := List.idxOf_lt_length_of_mem (hmemflat a)
    have hib := List.idxOf_lt_length_of_mem (hab ▸ hmemflat b)
    have := List.pairwise_iff_getElem.mp (hpw _) _ _ hia hib hlt a b
      (List.getElem_idxOf hia).symm (List.getElem_idxOf hib).symm
    simpa using this
  let l : X → List D.Strand := fun x => (D.walk x).pmap Subtype.mk (D.walk_nodup x).2
  have hmeml : ∀ {x} {s : D.Strand}, s ∈ l x ↔ D.componentOf s = x := fun {x s} => by
    rw [D.componentOf_eq_iff]
    simp only [l, List.mem_pmap]
    exact ⟨fun ⟨_, ha, e⟩ => e ▸ ha, fun hs => ⟨s.1, hs, rfl⟩⟩
  have hl : IsJoining (skeletonKinds fun _ : D.Strand => false) (skeletonKinds D.closed) l :=
    ⟨⟨fun x => (D.walk_nodup x).1.pmap fun _ _ _ _ e => congrArg Subtype.val e,
      fun x x' hne s hs hs' => hne ((hmeml.mp hs).symm.trans (hmeml.mp hs')),
      fun s => ⟨_, hmeml.mpr rfl⟩⟩,
      fun x => Or.inr ⟨fun _ _ => rfl, skeletonKinds_interval_or_circle D.closed x⟩⟩
  have hopiece : ∀ x, (l x).Pairwise fun a b => (D.piece a).2 < (D.piece b).2 := fun x => by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have e1 := hmeml.mp (List.getElem_mem hi)
    have e2 := hmeml.mp (List.getElem_mem hj)
    simp only [QTangleDecomposition.piece, e1, e2]
    simp only [l, List.getElem_pmap, (D.walk_nodup x).1.idxOf_getElem]
    exact hij
  have hoq : ∀ x, ∃ l' : List D.Strand, (skeletonKinds D.closed x).SameLegs (l x) l' ∧
      l'.Pairwise fun a b => (q a).2 < (q b).2 := by
    intro x
    have hfl : ∀ u ∈ flat x, u ∈ QTangle.points D.top D.levels := fun u hu =>
      (D.walk_nodup x).2 u ((h.walk x).perm.mem_iff.mpr hu)
    refine ⟨(flat x).pmap Subtype.mk hfl, ?_, ?_⟩
    · have hw := h.walk x
      rcases hx : D.closed x with _ | _ <;> simp only [skeletonKinds, hx] at hw ⊢
      · exact List.map_injective_iff.mpr Subtype.val_injective
          (by simpa [l, List.map_pmap, SiteKind.SameLegs] using hw)
      · obtain ⟨k, hk⟩ := (hw : (D.walk x).IsRotated (flat x))
        refine ⟨k, List.map_injective_iff.mpr Subtype.val_injective ?_⟩
        simpa [l, List.map_rotate, List.map_pmap] using hk
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hc' : ∀ s ∈ (flat x).pmap Subtype.mk hfl, D.componentOf s = x := fun s hs => by
        obtain ⟨u, hu, rfl⟩ := List.mem_pmap.mp hs
        exact (D.componentOf_eq_iff _ x).mpr ((h.walk x).perm.mem_iff.mpr hu)
      simp only [q, hc' _ (List.getElem_mem hi), hc' _ (List.getElem_mem hj)]
      have hnd : (flat x).Nodup := (h.walk x).perm.nodup_iff.mp (D.walk_nodup x).1
      simp only [List.getElem_pmap, hnd.idxOf_getElem]
      exact hij
  set u := (List.ofFn (D.levelValue Φ)).prod with hu
  set turned := glue R (fun s : D.Strand => (s, 0)) r u with hturned
  have hid : Function.Injective fun s : D.Strand => (s, 0) := fun a b hab => (Prod.mk.inj hab).1
  have hturn : ∀ {g : D.Strand → X × ℕ}, Function.Injective g →
      glue R g r u = glue R g (fun _ => false) turned := fun {g} hg =>
    (CompletedChordAlgebra.glue_glue R hid hg r (fun _ => false) hg (fun _ => rfl)
      (fun _ _ _ hlt => Or.inl hlt) (fun a => (Bool.xor_false _).symm) u).symm
  have hhead : ∀ x, (D.walk x).headD (0, 0) ∈ D.walk x := fun x => by
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x)]
    exact List.head_mem _
  let s₀ : X → D.Strand := fun x => ⟨_, (D.walk_nodup x).2 _ (hhead x)⟩
  have hs₀ : ∀ x, D.componentOf (s₀ x) = x := fun x => (D.componentOf_eq_iff _ x).mpr (hhead x)
  set P := ((Finset.univ : Finset X).toList.map fun x =>
    pull R (singleStrand x) (nu Φ ^ nD x)).prod with hP
  have hins : ∀ {g : D.Strand → X × ℕ}, Function.Injective g → (∀ x, (g (s₀ x)).1 = x) →
      glue R g (fun _ => false) (((Finset.univ : Finset X).toList.map fun x =>
        pull R (singleStrand (s₀ x)) (nu Φ ^ nD x)).prod * turned) = P * glue R g r u :=
    fun {g} hg hg' => by
      rw [glue_prod_single_mul hg, hturn hg, hP]
      simp only [hg']
  have hcomm : ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (L : List ι) (m : ι → ℕ)
      (v : CompletedChordAlgebra R ι),
      Commute (L.map fun t => pull R (singleStrand t) (nu Φ ^ m t)).prod v :=
    fun L m v => Commute.list_prod_left _ _ fun w hw => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hw
      exact commute_completed_pull_single t _ _
  set m : Y ⊕ Z → ℕ := Sum.elim nA nB with hm
  set LA := (Finset.univ : Finset Y).toList
  set LB := (Finset.univ : Finset Z).toList
  have hside : pull R (Sum.elim some fun _ => none) (A.withNu Φ nA) *
      pull R (Sum.elim (fun _ => none) some) (B.withNu Φ nB) =
      ((LA.map Sum.inl ++ LB.map Sum.inr).map fun t : Y ⊕ Z =>
        pull R (singleStrand t) (nu Φ ^ m t)).prod * glue R p r u := by
    have hl : pull R (Sum.elim some fun _ => none) (LA.map fun y =>
        pull R (singleStrand y) (nu Φ ^ nA y)).prod = ((LA.map Sum.inl).map fun t : Y ⊕ Z =>
          pull R (singleStrand t) (nu Φ ^ m t)).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun y _ => ?_)
      simp only [Function.comp_apply, CompletedChordAlgebra.pull_pull, m, Sum.elim_inl]
      exact DFunLike.congr_fun (congrArg (fun F => pull R F)
        (funext fun t => by rcases t with t | t <;> simp [singleStrand])) _
    have hr' : pull R (Sum.elim (fun _ => none) some) (LB.map fun z =>
        pull R (singleStrand z) (nu Φ ^ nB z)).prod = ((LB.map Sum.inr).map fun t : Y ⊕ Z =>
          pull R (singleStrand t) (nu Φ ^ m t)).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
      simp only [Function.comp_apply, CompletedChordAlgebra.pull_pull, m, Sum.elim_inr]
      exact DFunLike.congr_fun (congrArg (fun F => pull R F)
        (funext fun t => by rcases t with t | t <;> simp [singleStrand])) _
    rw [hglue, show A.withNu Φ nA = (LA.map fun y => pull R (singleStrand y) (nu Φ ^ nA y)).prod *
        A.compositeValue Φ from rfl,
      show B.withNu Φ nB = (LB.map fun z => pull R (singleStrand z) (nu Φ ^ nB z)).prod *
        B.compositeValue Φ from rfl,
      map_mul, map_mul, hl, hr', List.map_append, List.prod_append]
    exact (hcomm _ m _).symm.mul_mul_mul_comm _ _
  have hsum : ((LA.map Sum.inl ++ LB.map Sum.inr).map fun t : Y ⊕ Z =>
      pull R (singleStrand (p' t).1) (nu Φ ^ m t)).prod = P := by
    have hperm : ((Finset.univ : Finset X).toList.flatMap c).Perm
        (LA.map Sum.inl ++ LB.map Sum.inr) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.mpr
        ⟨fun x _ => h.joining.toIsCutting.nodup x, (Finset.nodup_toList _).imp
          fun e => h.joining.toIsCutting.disjoint _ _ e⟩) ?_).mpr fun t => ?_
      · refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
          (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
        intro a ha b hb
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hb
        simp
      · refine iff_of_true (List.mem_flatMap.mpr
          ⟨site t, Finset.mem_toList.mpr (Finset.mem_univ _), hsite t⟩) ?_
        rcases t with y | z <;> simp [LA, LB]
    rw [← (hperm.map _).prod_eq' ?_, List.map_flatMap, List.flatMap_def, List.prod_flatten,
      List.map_map, hP]
    · refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
      rw [Function.comp_apply, hnD x, ← prod_single_pow Φ x m (c x)]
      exact congrArg List.prod (List.map_congr_left fun t ht => by
        simp only [p', hsite' ht])
    · exact List.pairwise_map.mpr
        (List.pairwise_of_forall fun _ _ => commute_completed_pull_single _ _ _)
  rw [show D.withNu Φ nD = P * glue R D.piece r u from rfl,
    ← hins (piece_injective D) hs₀,
    completedChordsToJacobi_glue_congr (piece_injective D) hq l hl
      (fun x y hy => hmeml.mp hy) (fun x y hy => hmeml.mp hy)
      (fun x => ⟨l x, SiteKind.SameLegs.refl _ _, hopiece x⟩) hoq,
    hins hq hs₀, ← hglue2, ← hsum, ← glue_prod_single_mul hp',
    completedChordsToJacobi_glue hp' h.isJoining (fun x y hy => hsite' hy) fun x =>
      ⟨c x, SiteKind.SameLegs.refl _ _, ?_⟩]
  · rw [hside]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [p', hsite' (List.getElem_mem hi), hsite' (List.getElem_mem hj),
      (h.joining.toIsCutting.nodup x).idxOf_getElem]
    exact hij

end QTangleDecomposition

end FiniteTypeFoundations

end

/-
The multilinear operation of an unlabelled tangle on a general planar algebra, after V. F. R. Jones,
Planar algebras I, Proposition 1.13.
-/
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# The operation of a tangle with several boxes

A tangle whose boxes have names, each name being that of one box, takes a family of labelled
tangles, one for each name, to the labelled tangle with these put into the boxes.  In a general
planar algebra this descends to exactly one multilinear map on the elements that the tangles
present: a planar algebra is an algebra over all planar tangles.

## Main definitions and results

* `Checks.PlanarAlgebra.substitute`: a list of slices with other lists put into its boxes.
* `Checks.PlanarAlgebra.existsUnique_multilinearMap`: the operation of a tangle.
-/

open PlanarAlgebraB

namespace Checks.PlanarAlgebra

universe u v w

/-- The names of the boxes of size `k` when there is one box of size `j i` for each `i`. -/
abbrev BoxName {ι : Type*} (j : ι → ℕ) (k : ℕ) : Type _ :=
  { i : ι // j i = k }

variable {N : ℕ → Type v} {L : ℕ → Type u}

/-- What a slice becomes when each box with the name `n` is replaced by the slices `t n`. -/
def substituteSlice (t : ∀ k, N k → List (Slice L)) : Slice N → List (Slice L)
  | (p, Sum.inl c) => [(p, Sum.inl c)]
  | (p, Sum.inr x) => (t x.1 x.2).map (Slice.shift p)

/-- A list of slices in which each box with the name `n` is replaced by the slices `t n`, moved to
the place of the box. -/
def substitute (t : ∀ k, N k → List (Slice L)) (w : List (Slice N)) : List (Slice L) :=
  w.flatMap (substituteSlice t)

/-- Lists of slices that fit into the boxes of a list of slices may be put into them. -/
theorem valid_substitute {t : ∀ k, N k → List (Slice L)} (ht : ∀ k n, Valid false k (t k n) k)
    {c k : ℕ} {w : List (Slice N)} (hw : Valid false c w k) :
    Valid false c (substitute t w) k := by
  induction w generalizing c with
  | nil => exact hw
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [substitute, List.flatMap_cons]
    refine Valid.append ?_ (ih hw)
    obtain ⟨p, (_ | _) | ⟨m, n⟩⟩ := g
    · exact ⟨hg, rfl⟩
    · exact ⟨hg, rfl⟩
    · have hpm : p + m ≤ c := hg.1
      have e : c - m + m = c := by omega
      change Valid false c ((t m n).map (Slice.shift p)) (c - m + m)
      rw [e]
      exact valid_map_shift hg.2 hpm (ht m n)

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} (Φ : Presentation K L P incl)

/-- The value of a list of slices whose boxes carry the elements presented by some tangles is the
value of the list with these tangles put into the boxes. -/
theorem expand_relabel_substitute {N : ℕ → Type*} {k : ℕ} {t : ∀ k, N k → List (Slice L)}
    (ht : ∀ k n, Valid false k (t k n) k) :
    ∀ (w : List (Slice N)) {c : ℕ} {u : List (Slice L)}, Valid false k u c → Valid false c w k →
      Φ.expand k (w.map (Slice.relabel fun m n => Φ.wordValue m (t m n))) u =
        Φ.wordValue k (u ++ substitute t w)
  | [], c, u, _, _ => by simp [Presentation.expand, substitute]
  | (p, Sum.inl b) :: w, c, u, hu, hw => by
    have h := Φ.expand_plain (k := k)
      (w.map (Slice.relabel fun m n => Φ.wordValue m (t m n))) [(p, b)] u
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
    rw [List.map_cons]
    refine h.trans ?_
    rw [expand_relabel_substitute ht w (c := c - Slice.top ((p, Sum.inl b) : Slice L) +
        Slice.bot ((p, Sum.inl b) : Slice L))
      (hu.append (show Valid false c [((p, Sum.inl b) : Slice L)] _ by
        rcases b <;> exact ⟨hw.1, rfl⟩)) (by rcases b <;> exact hw.2)]
    simp [substitute, substituteSlice]
  | (p, Sum.inr ⟨m, n⟩) :: w, c, u, hu, hw => by
    have h' : (p + m ≤ c ∧ shade false p = false) ∧ Valid false (c - m + m) w k := hw
    have hwc : Valid false c w k := (show c - m + m = c by omega) ▸ h'.2
    obtain ⟨F, hF, hx⟩ := Φ.exists_expand_box
      (w.map (Slice.relabel fun m n => Φ.wordValue m (t m n))) hu h'.1.1 h'.1.2
      ((valid_map_relabel _).2 hwc)
    change Φ.expand k (Slice.box p (Φ.wordValue m (t m n)) ::
      w.map (Slice.relabel fun m n => Φ.wordValue m (t m n))) u = _
    rw [hx, hF _ (ht m n), expand_relabel_substitute ht w
      (hu.append (valid_map_shift h'.1.2 h'.1.1 (ht m n))) hwc, List.append_assoc]
    rfl

/-- The family of elements `x i`, read on the names of the boxes. -/
def elementOf {ι : Type*} {j : ι → ℕ} (x : ∀ i, P (j i)) (k : ℕ) (n : BoxName j k) : P k :=
  n.2 ▸ x n.1

/-- A label of a list of slices is carried by one of its boxes. -/
theorem exists_eq_append_box {N : ℕ → Type*} {w : List (Slice N)} {n : Sigma N}
    (h : n ∈ boxLabels w) : ∃ (U V : List (Slice N)) (p : ℕ), w = U ++ (p, Sum.inr n) :: V := by
  obtain ⟨⟨p, κ⟩, hg, hn⟩ := List.mem_filterMap.1 (Multiset.mem_coe.1 h)
  obtain ⟨U, V, rfl⟩ := List.append_of_mem hg
  obtain rfl : κ = Sum.inr n := Sum.getRight?_eq_some_iff.1 hn
  exact ⟨U, V, p, rfl⟩

omit [∀ k, Ring (P k)] in
/-- The elements carried by a list of slices without a box named `i` do not depend on the element
given to `i`. -/
theorem map_relabel_update {ι : Type*} [DecidableEq ι] {j : ι → ℕ} {w : List (Slice (BoxName j))}
    {i : ι} (hi : (⟨j i, i, rfl⟩ : Sigma (BoxName j)) ∉ boxLabels w) (x : ∀ i, P (j i))
    (y : P (j i)) :
    w.map (Slice.relabel (elementOf (j := j) (Function.update x i y))) =
      w.map (Slice.relabel (elementOf x)) := by
  refine List.map_congr_left fun g hg => ?_
  obtain ⟨p, c | ⟨m, i', rfl⟩⟩ := g
  · rfl
  · have hne : i' ≠ i := by
      rintro rfl
      exact hi (Multiset.mem_coe.2 (List.mem_filterMap.2 ⟨_, hg, rfl⟩))
    simp [Slice.relabel, elementOf, hne]

/-- In a list of slices that has one box with each name, the value depends linearly on each
element. -/
theorem exists_linearMap_update {ι : Type*} [DecidableEq ι] {j : ι → ℕ} {k : ℕ}
    {w : List (Slice (BoxName j))} (hw : Valid false k w k) (hn : (boxLabels w).Nodup) {i : ι}
    (hi : (⟨j i, i, rfl⟩ : Sigma (BoxName j)) ∈ boxLabels w) (x : ∀ i, P (j i)) :
    ∃ F : P (j i) →ₗ[K] P k, ∀ y : P (j i),
      Φ.expand k (w.map (Slice.relabel (elementOf (j := j) (Function.update x i y)))) [] = F y := by
  obtain ⟨U, V, p, rfl⟩ := exists_eq_append_box hi
  rw [boxLabels_append, boxLabels_cons] at hn
  have hU : (⟨j i, i, rfl⟩ : Sigma (BoxName j)) ∉ boxLabels U := fun h =>
    Multiset.disjoint_left.1 (Multiset.nodup_add.1 hn).2.2 h
      (Multiset.mem_add.2 (Or.inl (Multiset.mem_singleton_self _)))
  have hV : (⟨j i, i, rfl⟩ : Sigma (BoxName j)) ∉ boxLabels V := fun h =>
    Multiset.disjoint_left.1 (Multiset.nodup_add.1 (Multiset.nodup_add.1 hn).2.1).2.2
      (Multiset.mem_singleton_self _) h
  obtain ⟨c, hwU, hwV⟩ := hw.of_append
  have h' : (p + j i ≤ c ∧ shade false p = false) ∧ Valid false (c - j i + j i) V k := hwV
  have hc : Valid false c V k := (show c - j i + j i = c by omega) ▸ h'.2
  obtain ⟨F, hF⟩ := Φ.exists_expand_annular h'.1.1 h'.1.2
    ((valid_map_relabel (elementOf x)).2 hc) (U.map (Slice.relabel (elementOf x))) (u := []) rfl
    ((valid_map_relabel (elementOf x)).2 hwU)
  refine ⟨F, fun y => ?_⟩
  have hb : Valid false (j i) [Slice.box 0 y] (j i) :=
    ⟨⟨Nat.le_of_eq (Nat.zero_add _), rfl⟩, by show j i - j i + j i = j i; omega⟩
  refine Eq.trans ?_ ((hF _ hb).symm.trans (congrArg F (Φ.expand_box_zero y)))
  rw [List.map_append, List.map_cons, map_relabel_update hU, map_relabel_update hV]
  simp [Slice.relabel, Slice.shift, Slice.box, elementOf]

/-- **Proposition 1.13.** Let `T` be a tangle whose boxes have names, each name being that of
exactly one box.  In a general planar algebra there is exactly one multilinear map that takes the
elements presented by any labelled tangles, one for each name, to the element presented by `T` with
these tangles put into its boxes.  It depends on `T` only, and not on the list of slices chosen for
it. -/
theorem existsUnique_multilinearMap {ι : Type*} [Finite ι] {j : ι → ℕ} {k : ℕ}
    (T : TangleB (BoxName j) false k k) (hn : T.labels.Nodup)
    (hT : ∀ i, (⟨j i, i, rfl⟩ : Sigma (BoxName j)) ∈ T.labels) :
    ∃! F : MultilinearMap K (fun i => P (j i)) (P k),
      ∀ (w : List (Slice (BoxName j))) (hw : Valid false k w k), TangleB.ofWord w hw = T →
        ∀ (t : ι → List (Slice L)) (ht : ∀ i, Valid false (j i) (t i) (j i)),
          ∃ h : Valid false k (substitute (fun _ n => t n.1) w) k,
            F (fun i => Φ.toFun (j i) (MonoidAlgebra.of K _ (TangleB.ofWord (t i) (ht i)))) =
              Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) := by
  classical
  obtain ⟨w₀, hw₀, rfl⟩ := T.exists_ofWord
  rw [TangleB.labels_ofWord] at hn
  have hlin := fun (x : ∀ i, P (j i)) (i : ι) => exists_linearMap_update Φ hw₀ hn (hT i) x
  let F : MultilinearMap K (fun i => P (j i)) (P k) := MultilinearMap.mk'
    (fun x => Φ.expand k (w₀.map (Slice.relabel (elementOf (j := j) x))) [])
    (fun x i y z => by
      obtain ⟨F, hF⟩ := hlin x i
      rw [hF, hF, hF, map_add])
    (fun x i c y => by
      obtain ⟨F, hF⟩ := hlin x i
      rw [hF, hF, map_smul])
  have ht' : ∀ {t : ι → List (Slice L)}, (∀ i, Valid false (j i) (t i) (j i)) →
      ∀ m (n : BoxName j m), Valid false m (t n.1) m := by
    rintro t ht m ⟨i, rfl⟩
    exact ht i
  have hF : ∀ (w : List (Slice (BoxName j))) (hw : Valid false k w k),
      TangleB.ofWord w hw = TangleB.ofWord w₀ hw₀ → ∀ (t : ι → List (Slice L))
        (ht : ∀ i, Valid false (j i) (t i) (j i)),
          ∃ h : Valid false k (substitute (fun _ n => t n.1) w) k,
            F (fun i => Φ.toFun (j i) (MonoidAlgebra.of K _ (TangleB.ofWord (t i) (ht i)))) =
              Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) := by
    intro w hw hwT t ht
    refine ⟨valid_substitute (ht' ht) hw, ?_⟩
    set x := fun i => Φ.toFun (j i) (MonoidAlgebra.of K _ (TangleB.ofWord (t i) (ht i)))
    have hx : elementOf (j := j) x = fun m n => Φ.wordValue m (t n.1) := by
      funext m ⟨i, hi⟩
      subst hi
      exact (Φ.wordValue_of_valid (ht i)).symm
    have h₁ : Φ.expand k (w₀.map (Slice.relabel (elementOf (j := j) x))) [] =
        Φ.expand k (w.map (Slice.relabel (elementOf (j := j) x))) [] :=
      congrArg (fun T => Φ.expandTangle k (TangleB.relabel (elementOf (j := j) x) T)) hwT.symm
    refine h₁.trans ?_
    rw [hx, expand_relabel_substitute Φ (t := fun _ n => t n.1) (ht' ht) w (u := []) rfl hw,
      List.nil_append, Φ.wordValue_of_valid]
  refine ⟨F, hF, fun G hG => ?_⟩
  have hGF : G.compLinearMap (fun i => (Φ.toFun (j i)).toLinearMap) =
      F.compLinearMap fun i => (Φ.toFun (j i)).toLinearMap := by
    refine Module.Basis.ext_multilinear
      (fun i => MonoidAlgebra.basis (TangleB L false (j i) (j i)) K) fun v => ?_
    choose t ht hv using fun i => (v i).exists_ofWord
    obtain ⟨_, h₁⟩ := hG w₀ hw₀ rfl t ht
    obtain ⟨_, h₂⟩ := hF w₀ hw₀ rfl t ht
    simpa [hv] using h₁.trans h₂.symm
  refine MultilinearMap.ext fun x => ?_
  choose y hy using fun i => Φ.surjective (j i) (x i)
  have := congrArg (fun H => H y) hGF
  simpa [hy] using this

end Checks.PlanarAlgebra

import Canon.Lemmas.ComplementaryLemmas.Cobar.Composition

/-!
# Degrees of cochains

The differential of a cochain of degree `n` has degree `n + 1`, and degrees add up under
composition.
-/

universe u v

open DerivedGeometry DerivedGeometry.Twist

namespace ComplementaryLemmas.Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

theorem twist_mem {i : ℤ} {a : A.carrier} (ha : a ∈ A.deg i) : twist A a ∈ A.deg i := by
  rw [twist_apply ha]
  exact zsmul_mem ha _

theorem shiftSign_mem (n : ℤ) {i : ℤ} {a : A.carrier} (ha : a ∈ A.deg i) :
    shiftSign A n a ∈ A.deg i :=
  zsmul_mem (twistPow_mem n ha) _

namespace HasTotalDegree

variable {L M N P : DGModule A} {n m : ℤ} {f : List A.carrier → M.carrier → N.carrier}

theorem mem_of_eq {y : N.carrier} {i j : ℤ} (hy : y ∈ N.deg i) (h : i = j) : y ∈ N.deg j :=
  h ▸ hy

theorem cons (hf : HasTotalDegree n f) {a : A.carrier} {i : ℤ} (ha : a ∈ A.deg i) :
    HasTotalDegree (n - i - 1) fun l => f (a :: l) := by
  intro l e h m x hx
  refine mem_of_eq (hf (List.Forall₂.cons ha h) hx) ?_
  simp only [List.sum_cons, List.length_cons]
  push_cast
  ring

theorem mergeLetter (hf : HasTotalDegree n f) {a : A.carrier} {i : ℤ} (ha : a ∈ A.deg i) :
    HasTotalDegree (n - i) (mergeLetter f a) := by
  intro l e h m x hx
  rcases h with _ | ⟨hb, h⟩
  · refine mem_of_eq (hf List.Forall₂.nil (M.smul_mem ha hx)) ?_
    simp only [List.sum_nil, List.length_nil]
    ring
  · refine mem_of_eq (hf (List.Forall₂.cons (SetLike.mul_mem_graded ha hb) h) hx) ?_
    simp only [List.sum_cons, List.length_cons]
    ring

theorem barD (hf : HasTotalDegree n f) : HasTotalDegree (n + 1) (barD f) := by
  intro l e h m x hx
  induction h generalizing f n with
  | nil =>
    refine mem_of_eq (hf List.Forall₂.nil (M.d_mem hx)) ?_
    ring
  | @cons a i l e ha h ih =>
    refine add_mem (add_mem (mem_of_eq (hf (List.Forall₂.cons (A.d_mem ha) h) hx) ?_)
      (mem_of_eq (hf.mergeLetter (twist_mem ha) h hx) ?_))
      (mem_of_eq (ih (hf.cons (neg_mem (twist_mem ha)))) ?_)
    all_goals
      simp only [List.sum_cons, List.length_cons]
      push_cast
      ring

theorem leftAction (hf : HasTotalDegree n f) : HasTotalDegree (n + 1) (leftAction n f) := by
  intro l e h m x hx
  rcases h with _ | ⟨ha, h⟩
  · exact zero_mem _
  · refine mem_of_eq (N.smul_mem (twistPow_mem _ ha) (hf h hx)) ?_
    simp only [List.sum_cons, List.length_cons]
    push_cast
    ring

theorem cobarD (hf : HasTotalDegree n f) : HasTotalDegree (n + 1) (cobarD n f) := by
  intro l e h m x hx
  refine sub_mem (add_mem (zsmul_mem (mem_of_eq (N.d_mem (hf h hx)) ?_) _) (hf.leftAction h hx))
    (hf.barD h hx)
  ring

theorem composite {g : List A.carrier → N.carrier → P.carrier} (hg : HasTotalDegree m g)
    (hf : HasTotalDegree n f) : HasTotalDegree (n + m) (composite n g f) := by
  intro l e h i x hx
  induction h generalizing g m with
  | nil =>
    refine mem_of_eq (hg List.Forall₂.nil (hf List.Forall₂.nil hx)) ?_
    simp only [List.sum_nil, List.length_nil]
    ring
  | @cons a j l e ha h ih =>
    refine add_mem (mem_of_eq (hg List.Forall₂.nil (hf (List.Forall₂.cons ha h) hx)) ?_)
      (mem_of_eq (ih (hg.cons (shiftSign_mem n ha))) ?_)
    all_goals
      simp only [List.sum_cons, List.length_cons, List.sum_nil, List.length_nil]
      push_cast
      ring

end HasTotalDegree

end ComplementaryLemmas.Cobar

/-
The chord pattern of the standard graph and its handle tuple.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternPeak
import Canon.Lemmas.DefectTQFT.AGS.TwistGroup

/-!
# The standard chord pattern

The ends `a`, `b`, `ā`, `b̄` of the handles, one handle after the other, form a pattern with one
face; its word is the word around the cilium and its tuple lists the two loops of the handles.
The tuples similar to the standard one are its images under the group of the handle twists.

## Main definitions

* `DefectTQFT.standardEnds`, `DefectTQFT.standardLetters`: the pattern and its word.
* `DefectTQFT.standardTuple`: the loops of the handles.

## Main results

* `DefectTQFT.isFace_standardEnds`: one face.
* `DefectTQFT.exists_twistGroup_of_similar`: similar tuples are images under twists.
-/

open FreeGroup FreeGroup.ChordPattern

namespace DefectTQFT

variable {g : ℕ}

/-- The ends of a handle in their order from the cilium. -/
def handleEnds (i : Fin g) : List (Fin (2 * g) × Bool) :=
  [(indexA i, true), (indexB i, true), (indexA i, false), (indexB i, false)]

/-- The letters read around a handle. -/
def handleLetters (i : Fin g) : List (Fin (2 * g) × Bool) :=
  [(indexA i, true), (indexB i, false), (indexA i, false), (indexB i, true)]

/-- The ends of the standard graph. -/
def standardEnds (g : ℕ) : List (Fin (2 * g) × Bool) :=
  (List.finRange g).flatMap handleEnds

/-- The letters read around the standard graph. -/
def standardLetters (g : ℕ) : List (Fin (2 * g) × Bool) :=
  (List.finRange g).flatMap handleLetters

/-- The loops of the handles. -/
def standardTuple (g : ℕ) : List (FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g))) :=
  (List.finRange g).map fun i => (handleA i, handleB i)

theorem eq_of_mem_handleEnds {i j : Fin g} {l : Fin (2 * g) × Bool} (hi : l ∈ handleEnds i)
    (hj : l.1 = indexA j ∨ l.1 = indexB j) : i = j := by
  simp only [handleEnds, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hj with hj | hj <;> rcases hi with rfl | rfl | rfl | rfl <;>
    · simp only [indexA, indexB, Fin.ext_iff] at hj ⊢
      omega

theorem isFace_flatMap {L : List (Fin g)} (hL : L.Nodup) :
    IsFace (L.flatMap handleEnds) (L.flatMap handleLetters) := by
  induction L with
  | nil => exact ⟨List.nodup_nil, by simp, .refl _, none, rfl, rfl⟩
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.flatMap_cons]
    refine IsFace.append ?_ (ih hL.2) fun l hl hl' => ?_
    · exact isFace_crossing (p := (indexA i, true)) (q := (indexB i, true))
        (by simp [flipLetter, indexA, indexB, Fin.ext_iff])
    · obtain ⟨j, hj, hlj⟩ := List.mem_flatMap.1 hl'
      refine hL.1 ?_
      rwa [← eq_of_mem_handleEnds hlj (j := i)]
      simp only [handleEnds, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> simp

/-- **The standard pattern has one face, with the word around the cilium.** -/
theorem isFace_standardEnds (g : ℕ) : IsFace (standardEnds g) (standardLetters g) :=
  isFace_flatMap (List.nodup_finRange g)

theorem mem_standardEnds (l : Fin (2 * g) × Bool) : l ∈ standardEnds g := by
  obtain ⟨x, b⟩ := l
  rcases exists_indexA_or_indexB x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by cases b <;> simp [handleEnds]⟩

/-- The value of the standard word is the word around the cilium. -/
theorem wordValue_standardLetters (g : ℕ) :
    wordValue FreeGroup.of (standardLetters g) = AGS.boundaryWord g := by
  rw [boundaryWord_eq_prod, List.ofFn_eq_map, standardLetters]
  induction List.finRange g with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons, wordValue_append, ih, List.map_cons, List.prod_cons]
    simp [handleLetters, letterValue, mul_assoc]

theorem sub_flatMap {L : List (Fin g)} {i : Fin g} (hi : i ∉ L) :
    sub (L.flatMap handleEnds) [indexA i, indexB i] = [] :=
  List.filter_eq_nil_iff.2 fun l hl => by
    obtain ⟨j, hj, hlj⟩ := List.mem_flatMap.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
    exact fun h => hi (eq_of_mem_handleEnds hlj h ▸ hj)

theorem isTuple_flatMap {G : Type*} [Group G] (f : Fin (2 * g) → G) {L : List (Fin g)}
    (hL : L.Nodup) :
    IsTuple (L.flatMap handleEnds) f (L.map fun i => (f (indexA i), f (indexB i))) := by
  induction L with
  | nil => exact .nil f
  | cons i L ih =>
    have h := isFace_flatMap hL
    rw [List.nodup_cons] at hL
    set S := [indexA i, indexB i] with hS
    have hsub : sub ((i :: L).flatMap handleEnds) S = handleEnds i := by
      rw [List.flatMap_cons, sub_append, sub_flatMap hL.1, List.append_nil]
      simp [sub, handleEnds, S]
    have hfree : free ((i :: L).flatMap handleEnds) S = L.flatMap handleEnds := by
      rw [List.flatMap_cons, free, List.filter_append, ← free, ← free]
      rw [show free (handleEnds i) S = [] by simp [free, handleEnds, S], List.nil_append]
      refine List.filter_eq_self.2 fun l hl => decide_eq_true fun hl' => hL.1 ?_
      obtain ⟨j, hj, hlj⟩ := List.mem_flatMap.1 hl
      rwa [← eq_of_mem_handleEnds (j := i) hlj (by simpa [S] using hl')]
    have hc : Crosses ((i :: L).flatMap handleEnds) (indexA i, true) (indexB i, true) := hsub
    have hP := hc.isFace_word h.nodup
    obtain ⟨e₁, -, e₃⟩ := compress_of_gathered h (P := S) hP
      (by rw [hsub, hfree, List.flatMap_cons]) hP (fun x hx => hx) f
    have hempty : compress (sub ((i :: L).flatMap handleEnds) S) S = [] := by
      have hP' : IsFace (sub (sub ((i :: L).flatMap handleEnds) S) S)
          (word (sub (sub ((i :: L).flatMap handleEnds) S) S)) := by
        rw [ChordPattern.sub_sub fun x hx => hx]
        exact hP
      refine List.Perm.eq_nil ((compress_perm (h.nodup.filter _) hP').trans (List.Perm.of_eq ?_))
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      simp only [decide_eq_true_eq, not_not]
      exact (mem_sub.1 hx).2
    rw [hempty, List.nil_append, hfree] at e₁
    refine .cons (indexA i, true) (indexB i, true) hc ?_
    show IsTuple (compress _ S) (compressMarking _ S f) _
    rw [e₁]
    have hL' := isFace_flatMap hL.2
    refine (ih hL.2).congr hL'.nodup fun l hl => (e₃ _ ?_).symm
    rw [hfree]
    exact mem_true_of_mem hL' hl

/-- The tuple of the standard pattern. -/
theorem isTuple_standardEnds {G : Type*} [Group G] (f : Fin (2 * g) → G) :
    IsTuple (standardEnds g) f ((List.finRange g).map fun i => (f (indexA i), f (indexB i))) :=
  isTuple_flatMap f (List.nodup_finRange g)

/-- An entry of a list of values. -/
theorem ofFn_eq_append {X : Type*} {F : Fin g → X} {s r : List X} {x : X}
    (e : List.ofFn F = s ++ x :: r) :
    ∃ h : s.length < g, F ⟨s.length, h⟩ = x ∧
      ∀ y, List.ofFn (Function.update F ⟨s.length, h⟩ y) = s ++ y :: r := by
  have hlen := congrArg List.length e
  simp at hlen
  have h : s.length < g := by omega
  refine ⟨h, ?_, fun y => ?_⟩
  · have := congrArg (fun l => l[s.length]?) e
    simpa [List.getElem?_ofFn, h] using this
  · have : s ++ y :: r = (List.ofFn F).set s.length y := by simp [e]
    rw [this]
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]

/-- A move is given by a twist. -/
theorem exists_twist_of_move {t t' : List (FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)))}
    (h : Move t t') (hlen : t.length = g) :
    ∃ τ ∈ twistGroup g, ∀ φ : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g)),
      t = (standardTuple g).map (fun x => (φ x.1, φ x.2)) →
      t' = (standardTuple g).map fun x => (φ (τ x.1), φ (τ x.2)) := by
  simp only [standardTuple, List.map_map]
  simp only [← List.ofFn_eq_map, Function.comp_def]
  cases h with
  | twistA s r a b =>
    have hs : s.length < g := by simp at hlen; omega
    refine ⟨twistA ⟨s.length, hs⟩, Subgroup.subset_closure (.inl (.inl ⟨_, rfl⟩)), fun φ e => ?_⟩
    obtain ⟨h', hx, hupd⟩ := ofFn_eq_append e.symm
    simp only [Prod.mk.injEq] at hx
    rw [← hupd]
    refine congrArg List.ofFn (funext fun j => ?_)
    by_cases hj : j = ⟨s.length, hs⟩
    · subst hj
      simp [twistA_apply, hx]
    · simp [twistA_apply, hj]
  | twistB s r a b =>
    have hs : s.length < g := by simp at hlen; omega
    refine ⟨twistB ⟨s.length, hs⟩, Subgroup.subset_closure (.inl (.inr ⟨_, rfl⟩)), fun φ e => ?_⟩
    obtain ⟨h', hx, hupd⟩ := ofFn_eq_append e.symm
    simp only [Prod.mk.injEq] at hx
    rw [← hupd]
    refine congrArg List.ofFn (funext fun j => ?_)
    by_cases hj : j = ⟨s.length, hs⟩
    · subst hj
      simp [twistB_apply, hx]
    · simp [twistB_apply, hj]
  | chain s r a b c d =>
    have hs : s.length + 1 < g := by simp at hlen; omega
    have hne : (⟨s.length, by omega⟩ : Fin g) ≠ ⟨s.length + 1, hs⟩ := by simp
    refine ⟨twistChain hne, Subgroup.subset_closure (.inr ⟨_, _, hne, rfl, rfl⟩), fun φ e => ?_⟩
    obtain ⟨h₁, hx, hupd⟩ := ofFn_eq_append e.symm
    obtain ⟨h₂, hy, hupd'⟩ := ofFn_eq_append
      (s := s ++ [(a * (b * c)⁻¹, b * c * b * (b * c)⁻¹)]) (x := (c, d)) (r := r)
      ((hupd (a * (b * c)⁻¹, b * c * b * (b * c)⁻¹)).trans (by simp))
    have hi : (⟨(s ++ [(a * (b * c)⁻¹, b * c * b * (b * c)⁻¹)]).length, h₂⟩ : Fin g) =
        ⟨s.length + 1, hs⟩ := Fin.ext (by simp)
    rw [hi] at hy
    rw [Function.update_of_ne hne.symm] at hy
    simp only [Prod.mk.injEq] at hx hy
    rw [show
      s ++ (a * (b * c)⁻¹, b * c * b * (b * c)⁻¹) :: (b * c * c * (b * c)⁻¹, b * c * d) :: r =
      (s ++ [(a * (b * c)⁻¹, b * c * b * (b * c)⁻¹)]) ++
        (b * c * c * (b * c)⁻¹, b * c * d) :: r by simp, ← hupd', hi]
    refine congrArg List.ofFn (funext fun j => ?_)
    obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := twistChain_apply hne
    by_cases hj : j = ⟨s.length + 1, hs⟩
    · subst hj
      simp [t₃, t₄, handleChain, hx, hy]
    by_cases hj' : j = ⟨s.length, by omega⟩
    · subst hj'
      simp [t₁, t₂, handleChain, hx, hy, hne]
    · simp [hj, hj', (t₅ j hj' hj).1, (t₅ j hj' hj).2]

theorem length_eq_of_similar {G : Type*} [Group G] {t t' : List (G × G)}
    (h : ChordPattern.Similar t t') :
    t.length = t'.length := by
  induction h with
  | rel _ _ h => cases h <;> simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A tuple similar to the standard one is its image under handle twists.** -/
theorem exists_twistGroup_of_similar
    {t : List (FreeGroup (Fin (2 * g)) × FreeGroup (Fin (2 * g)))}
    (h : ChordPattern.Similar t (standardTuple g)) :
    ∃ ρ ∈ twistGroup g, t = (standardTuple g).map fun x => (ρ x.1, ρ x.2) := by
  suffices key : ∀ t t', ChordPattern.Similar t t' → t.length = g →
      ((∃ ρ ∈ twistGroup g, t = (standardTuple g).map fun x => (ρ x.1, ρ x.2)) ↔
        ∃ ρ ∈ twistGroup g, t' = (standardTuple g).map fun x => (ρ x.1, ρ x.2)) from
    (key t _ h (by rw [length_eq_of_similar h]; simp [standardTuple])).2
      ⟨1, one_mem _, by simp⟩
  intro t t' h
  induction h with
  | rel t t' h =>
    intro hlen
    obtain ⟨τ, hτ, hmove⟩ := exists_twist_of_move h hlen
    refine ⟨fun ⟨ρ, hρ, e⟩ => ⟨ρ * τ, mul_mem hρ hτ, hmove ρ.toMonoidHom e⟩,
      fun ⟨ρ, hρ, e⟩ => ?_⟩
    refine ⟨ρ * τ⁻¹, mul_mem hρ (inv_mem hτ), ?_⟩
    -- the homomorphism that gives `t`
    let φ : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g)) :=
      handleHom fun i => t[(i : ℕ)]'(by omega)
    have hφ : t = (standardTuple g).map fun x => (φ x.1, φ x.2) := by
      refine List.ext_getElem (by simp [standardTuple, hlen]) fun n h₁ h₂ => ?_
      simp only [standardTuple, List.getElem_map, List.getElem_finRange, φ,
        (handleHom_apply _ _).1, (handleHom_apply _ _).2]
      rfl
    have e' := (hmove φ hφ).symm.trans e
    simp only [standardTuple, List.map_map, Function.comp_def, List.map_inj_left,
      List.mem_finRange, forall_const, Prod.mk.injEq] at e'
    have hhom : φ.comp τ.toMonoidHom = ρ.toMonoidHom := by
      refine FreeGroup.ext_hom _ _ fun x => ?_
      rcases exists_indexA_or_indexB x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(e' i).1, (e' i).2]
    rw [hφ]
    refine List.map_congr_left fun x _ => ?_
    have key : ∀ y, φ y = (ρ * τ⁻¹) y := fun y => by
      have := DFunLike.congr_fun hhom (τ.symm y)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this
      exact this
    rw [key, key]
  | refl => exact fun _ => Iff.rfl
  | symm x y hxy ih => exact fun hlen => (ih (by rw [length_eq_of_similar hxy, hlen])).symm
  | trans x y z hxy _ ih ih' =>
    exact fun hlen => (ih hlen).trans (ih' (by rw [← length_eq_of_similar hxy, hlen]))

end DefectTQFT

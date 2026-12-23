import Canon.Arrow.OrientedFI
import Canon.Lemmas.Arrow.Listed
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Isolated arrows: a criterion

Whether an arrow diagram given by a numbering has an isolated arrow is read off the words of
that numbering: along an edge the two ends of an arrow are consecutive letters, and along a
circle they are consecutive letters of a rotation of the word. For diagrams with listed words
this can be decided.
-/

namespace Arrow

universe u v w

variable {V : Type u} [Quiver.{v} V] {C : Type w}

/-- The two ends of the arrow `a` are consecutive letters of a word. -/
def IsAdjacentIn {n : ℕ} (a : Fin n) (l : List (Fin n ⊕ Fin n)) : Prop :=
  [Sum.inl a, Sum.inr a] <:+: l ∨ [Sum.inr a, Sum.inl a] <:+: l

/-- It can be decided whether the two ends of an arrow are consecutive letters of a word. -/
instance {n : ℕ} (a : Fin n) (l : List (Fin n ⊕ Fin n)) : Decidable (IsAdjacentIn a l) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- If the image of a list under an injective map is a contiguous sublist of the image of a second
list, then the first list is a contiguous sublist of the second. -/
theorem infix_of_map_infix_map {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} (h : l₁.map f <:+: l₂.map f) : l₁ <:+: l₂ := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨u, v, rfl, hu, -⟩ := List.map_eq_append_iff.1 hst.symm
  obtain ⟨u₁, u₂, rfl, -, hu₂⟩ := List.map_eq_append_iff.1 hu
  rw [List.map_injective_iff.2 hf hu₂]
  exact ⟨u₁, v, rfl⟩

/-- Renumbering the arrows of a word by a permutation `σ` keeps adjacency: the two ends of `σ a` are
consecutive letters of the renumbered word exactly when the two ends of `a` are consecutive letters
of the word. -/
theorem isAdjacentIn_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n)
    (l : List (Fin n ⊕ Fin n)) :
    IsAdjacentIn (σ a) (l.map (Sum.map σ σ)) ↔ IsAdjacentIn a l := by
  have hinj : Function.Injective (Sum.map σ σ) := Sum.map_injective.2 ⟨σ.injective, σ.injective⟩
  have h1 : [Sum.inl (σ a), Sum.inr (σ a)] = [Sum.inl a, Sum.inr a].map (Sum.map σ σ) := rfl
  have h2 : [Sum.inr (σ a), Sum.inl (σ a)] = [Sum.inr a, Sum.inl a].map (Sum.map σ σ) := rfl
  unfold IsAdjacentIn
  rw [h1, h2]
  exact ⟨Or.imp (infix_of_map_infix_map hinj) (infix_of_map_infix_map hinj),
    Or.imp (fun h => h.map _) (fun h => h.map _)⟩

/-- A diagram with numbered arrows has an isolated arrow exactly when the two ends of one of
its arrows are consecutive letters of its word along an edge, or of a rotation of its word
along a circle. -/
theorem DiagramOn.hasIsolatedArrow_mk_iff {n : ℕ} (N : Numbered V C n) :
    (DiagramOn.mk N).HasIsolatedArrow ↔
      ∃ a : Fin n, (∃ e : Quiver.Total V, IsAdjacentIn a (N.1 (Sum.inl e))) ∨
        ∃ c : C, ∃ k < (N.1 (Sum.inr c)).length, IsAdjacentIn a ((N.1 (Sum.inr c)).rotate k) := by
  classical
  constructor
  · rintro ⟨m, N', a, e, hmk, hadj⟩
    obtain rfl : m = n := congrArg DiagramOn.degree hmk
    obtain ⟨σ, h1, h2⟩ := (DiagramOn.mk_eq_mk_iff N N').1 hmk.symm
    refine ⟨σ.symm a, ?_⟩
    have ha : IsAdjacentIn (σ (σ.symm a)) (N'.1 e) := by rwa [Equiv.apply_symm_apply]
    rcases e with e | c
    · rw [h1 e, isAdjacentIn_map] at ha
      exact Or.inl ⟨e, ha⟩
    · obtain ⟨k, hk⟩ := h2 c
      rw [hk, ← List.map_rotate, isAdjacentIn_map] at ha
      have hlen : 0 < (N.1 (Sum.inr c)).length := by
        rcases ha with h | h <;> have := h.length_le <;> simp at this <;> omega
      refine Or.inr ⟨c, k % (N.1 (Sum.inr c)).length, Nat.mod_lt _ hlen, ?_⟩
      rwa [List.rotate_mod]
  · rintro ⟨a, ⟨e, he⟩ | ⟨c, k, -, hk⟩⟩
    · exact ⟨n, N, a, Sum.inl e, rfl, he⟩
    · have hmem : ∀ e x, x ∈ Function.update N.1 (Sum.inr c) ((N.1 (Sum.inr c)).rotate k) e ↔
          x ∈ N.1 e := by
        intro e x
        by_cases he : e = Sum.inr c
        · subst he
          rw [Function.update_self, List.mem_rotate]
        · rw [Function.update_of_ne he]
      have hN' : IsEndWording (Function.update N.1 (Sum.inr c) ((N.1 (Sum.inr c)).rotate k)) := by
        refine ⟨fun e => ?_, fun x => ?_⟩
        · by_cases he : e = Sum.inr c
          · subst he
            rw [Function.update_self]
            exact List.nodup_rotate.2 (N.2.1 _)
          · rw [Function.update_of_ne he]
            exact N.2.1 e
        · simpa only [hmem] using N.2.2 x
      have hk' : IsAdjacentIn a
          (Function.update N.1 (Sum.inr c) ((N.1 (Sum.inr c)).rotate k) (Sum.inr c)) := by
        rwa [Function.update_self]
      refine ⟨n, ⟨_, hN'⟩, a, Sum.inr c, ?_, hk'⟩
      refine ((DiagramOn.mk_eq_mk_iff _ _).2 ⟨1, fun e => ?_, fun c' => ?_⟩).symm
      · simp
      · by_cases hc : c' = c
        · subst hc
          exact ⟨k, by simp⟩
        · refine ⟨0, ?_⟩
          have hne : (Sum.inr c' : Quiver.Total V ⊕ C) ≠ Sum.inr c := fun h => hc (Sum.inr.inj h)
          simp [Function.update_of_ne hne]

namespace Listed

/-- A diagram with listed words has an isolated arrow exactly when the two ends of one of its
arrows are consecutive letters of a word along an edge, or of a rotation of a word along a
circle. -/
theorem hasIsolatedArrow_diagram_iff (es : List (ℕ × ℕ)) (c n : ℕ)
    (ws cs : List (List (Fin n ⊕ Fin n))) (h : IsWording (wordsOf ws cs es.length c)) :
    (diagram es c n ws cs h).HasIsolatedArrow ↔
      ∃ a : Fin n, (∃ i : Fin es.length, IsAdjacentIn a (ws.getD i [])) ∨
        ∃ j : Fin c, ∃ k < (cs.getD j []).length, IsAdjacentIn a ((cs.getD j []).rotate k) := by
  unfold diagram
  rw [DiagramOn.hasIsolatedArrow_mk_iff]
  refine exists_congr fun a => or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨e, he⟩
    exact ⟨Graph.index e, he⟩
  · rintro ⟨i, hi⟩
    exact ⟨Graph.edge es i, hi⟩

/-- It can be decided whether a diagram with listed words has an isolated arrow. -/
instance decidableHasIsolatedArrow (es : List (ℕ × ℕ)) (c n : ℕ)
    (ws cs : List (List (Fin n ⊕ Fin n))) (h : IsWording (wordsOf ws cs es.length c)) :
    Decidable (diagram es c n ws cs h).HasIsolatedArrow :=
  decidable_of_iff _ (hasIsolatedArrow_diagram_iff es c n ws cs h).symm

end Listed

/-- A formal combination of arrow diagrams lies in the oriented FI relation exactly when every
diagram that occurs in it has an isolated arrow. -/
theorem mem_orientedFI_iff {R : Type*} [CommRing R] {x : DiagramOn V C →₀ R} :
    x ∈ orientedFI R V C ↔ ∀ D ∈ x.support, D.HasIsolatedArrow := by
  have h : orientedFI R V C = Finsupp.supported R R {D | D.HasIsolatedArrow} := by
    rw [Finsupp.supported_eq_span_single]
    unfold orientedFI
    congr 1
    ext r
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact ⟨D, hD, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨D, hD, rfl⟩
  rw [h, Finsupp.mem_supported]
  rfl

end Arrow

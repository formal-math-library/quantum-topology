import Canon.FiniteTypeFoundations.QTangleIntegral.ChordTangle
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Orders by height

The list of the points over a component in the order of increasing height depends only on the
component and the order, not on the heights.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

variable {X L L' : Type} [DecidableEq X] [Fintype L]

theorem pairwise_sortByHeight {key : L → X × ℕ} (hkey : Function.Injective key) (x : X) :
    (sortByHeight key x).Pairwise fun a b => (key a).2 < (key b).2 := by
  have h : (sortByHeight key x).Pairwise fun a b => decide ((key a).2 ≤ (key b).2) = true :=
    List.pairwise_mergeSort
      (le := fun a b => decide ((key a).2 ≤ (key b).2))
      (fun a b c h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun a b => by simpa using le_total (key a).2 (key b).2) _
  refine ((h.and (nodup_sortByHeight key x)).imp_of_mem ?_)
  intro a b ha hb hab
  rcases lt_or_eq_of_le (of_decide_eq_true hab.1) with h' | h'
  · exact h'
  · exact absurd (hkey (Prod.ext (((mem_sortByHeight key).mp ha).trans
      ((mem_sortByHeight key).mp hb).symm) h')) hab.2

omit [DecidableEq X] [Fintype L] in
/-- Two lists with the same elements that increase in height are equal. -/
theorem eq_of_increasing {key : L → X × ℕ} {l₁ l₂ : List L}
    (h₁ : l₁.Pairwise fun a b => (key a).2 < (key b).2)
    (h₂ : l₂.Pairwise fun a b => (key a).2 < (key b).2) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    l₁ = l₂ := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.not_gt) h₁ h₂ ?_
  exact (List.perm_ext_iff_of_nodup (h₁.imp fun h e => h.ne (by rw [e]))
    (h₂.imp fun h e => h.ne (by rw [e]))).mpr hmem

/-- A bijection that keeps the component and the order on every component carries the list by
height to the list by height. -/
theorem sortByHeight_map [Fintype L'] {key : L → X × ℕ} {key' : L' → X × ℕ}
    (hkey : Function.Injective key) (hkey' : Function.Injective key') (e : L ≃ L')
    (hsite : ∀ a, (key' (e a)).1 = (key a).1)
    (hord : ∀ a b, (key a).1 = (key b).1 → (key a).2 < (key b).2 →
      (key' (e a)).2 < (key' (e b)).2) (x : X) :
    sortByHeight key' x = (sortByHeight key x).map e := by
  refine eq_of_increasing (key := key') (pairwise_sortByHeight hkey' x) ?_ ?_
  · rw [List.pairwise_map]
    exact (pairwise_sortByHeight hkey x).imp_of_mem fun ha hb h =>
      hord _ _ (((mem_sortByHeight key).mp ha).trans ((mem_sortByHeight key).mp hb).symm) h
  · intro b
    rw [mem_sortByHeight, List.mem_map]
    constructor
    · intro hb
      refine ⟨e.symm b, (mem_sortByHeight key).mpr ?_, e.apply_symm_apply b⟩
      rw [← hsite, e.apply_symm_apply]
      exact hb
    · rintro ⟨a, ha, rfl⟩
      rw [hsite]
      exact (mem_sortByHeight key).mp ha

/-- Placings in the same order give the same Jacobi diagram, up to the names of the legs. -/
theorem placedTangle_iso [DecidableEq L] [Fintype L'] [DecidableEq L'] {τ : L → L} {τ' : L' → L'}
    (hτ : Function.Involutive τ) (hτ₂ : ∀ l, τ l ≠ l) (hτ' : Function.Involutive τ')
    (hτ₂' : ∀ l, τ' l ≠ l) {key : L → X × ℕ} {key' : L' → X × ℕ}
    (hkey : Function.Injective key) (hkey' : Function.Injective key') (e : L ≃ L')
    (hpair : ∀ a, e (τ a) = τ' (e a)) (hsite : ∀ a, (key' (e a)).1 = (key a).1)
    (hord : ∀ a b, (key a).1 = (key b).1 → (key a).2 < (key b).2 →
      (key' (e a)).2 < (key' (e b)).2) (κ : X → SiteKind) :
    TangleDiagram.Iso κ (placedTangle key τ hτ hτ₂) (placedTangle key' τ' hτ' hτ₂') := by
  refine TangleDiagram.Iso.of_pair (D := placedTangle key τ hτ hτ₂)
    (E := placedTangle key' τ' hτ' hτ₂') (Equiv.refl (Fin 0)) e ?_ ?_
  · rintro (⟨v, _⟩ | (a : L))
    · exact v.elim0
    · change Sum.inr (τ' (e a)) = Sum.inr (e (τ a))
      rw [hpair]
  · intro x
    exact SiteKind.SameLegs.of_eq _ (sortByHeight_map hkey hkey' e hsite hord x)

/-- Two points of one component with no point between them follow each other in the list by
height. -/
theorem exists_sortByHeight_eq_append {key : L → X × ℕ} (hkey : Function.Injective key)
    {p q : L} (hpq : (key p).1 = (key q).1) (hlt : (key p).2 < (key q).2)
    (hgap : ∀ a, (key a).1 = (key q).1 → (key a).2 ≤ (key p).2 ∨ (key q).2 ≤ (key a).2) :
    ∃ l₁ l₂, sortByHeight key (key q).1 = l₁ ++ p :: q :: l₂ := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem ((mem_sortByHeight key (l := q)).mpr rfl)
  have hpw := pairwise_sortByHeight hkey (key q).1
  rw [hAB, List.pairwise_append] at hpw
  obtain ⟨hA, hB, hAB'⟩ := hpw
  have hp : p ∈ A := by
    have : p ∈ A ++ q :: B := hAB ▸ (mem_sortByHeight key).mpr hpq
    rcases List.mem_append.mp this with h | h
    · exact h
    · exfalso
      rcases List.mem_cons.mp h with rfl | h
      · exact hlt.ne rfl
      · exact absurd ((List.pairwise_cons.mp hB).1 p h) hlt.not_gt
  rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
  · simp at hp
  · have ha : a = p := by
      have ha1 : (key a).1 = (key q).1 := (mem_sortByHeight key).mp (by rw [hAB]; simp)
      have ha2 : (key a).2 < (key q).2 := hAB' a (by simp) q List.mem_cons_self
      have ha3 : (key a).2 ≤ (key p).2 := (hgap a ha1).resolve_right ha2.not_ge
      rcases List.mem_append.mp (List.concat_eq_append ▸ hp) with h | h
      · rw [List.concat_eq_append, List.pairwise_append] at hA
        exact absurd (hA.2.2 p h a List.mem_cons_self) ha3.not_gt
      · exact (List.mem_singleton.mp h).symm
    subst ha
    exact ⟨A', B, by rw [hAB]; simp⟩

/-- The Jacobi diagram of the chord diagram of a valid raw chord set, read on any naming of its
end points. -/
theorem chordTangle_ofRaw_iso [DecidableEq L] {τ : L → L} (hτ : Function.Involutive τ)
    (hτ' : ∀ l, τ l ≠ l) {key : L → X × ℕ} (hkey : Function.Injective key)
    {T : Finset (Sym2 (X × ℕ))} (hT : Raw.IsValid T) (hmem : ∀ a, s(key a, key (τ a)) ∈ T)
    (hcov : ∀ z ∈ Raw.points T, ∃ a, key a = z) (κ : X → SiteKind) :
    TangleDiagram.Iso κ (placedTangle key τ hτ hτ') (chordTangle (Diagram.ofRaw T)) := by
  have hpts : ∀ a, key a ∈ Raw.points T := fun a =>
    Raw.mem_points.mpr ⟨_, hmem a, Sym2.mem_mk_left _ _⟩
  have hnorm : (Diagram.ofRaw T).chords = T.image (Sym2.map (Raw.rank (Raw.points T))) :=
    Diagram.chords_ofRaw_of_isValid hT
  have hR : ∀ a, Raw.rank (Raw.points T) (key a) ∈ Raw.points (Diagram.ofRaw T).chords := by
    intro a
    rw [hnorm, Raw.points_image]
    exact Finset.mem_image_of_mem _ (hpts a)
  let e : L → {z // z ∈ Raw.points (Diagram.ofRaw T).chords} := fun a => ⟨_, hR a⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      exact hkey (Raw.rank_injOn _ (hpts a) (hpts b) (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [hnorm, Raw.points_image] at hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a, rfl⟩ := hcov y hy
      exact ⟨a, rfl⟩
  refine placedTangle_iso hτ hτ' _ _ hkey Subtype.val_injective (Equiv.ofBijective e he) ?_
    (fun a => rfl) ?_ κ
  · intro a
    refine (partner_eq (Diagram.ofRaw T).isValid_chords ?_).symm
    change s(Raw.rank _ (key a), Raw.rank _ (key (τ a))) ∈ (Diagram.ofRaw T).chords
    rw [hnorm]
    exact Finset.mem_image.mpr ⟨_, hmem a, rfl⟩
  · intro a b hab h
    exact Raw.rank_lt_rank (hpts a) hab h

end FiniteTypeFoundations

end

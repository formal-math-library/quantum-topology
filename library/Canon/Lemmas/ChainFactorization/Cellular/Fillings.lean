/-
The ways to fill marked places with the entries of a list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Distributions

/-!
# Filling places

A filling of a list of places `C` with a list `rest` gives each place a block, none where there is
no room, so that the blocks in order make up `rest`.

* `ChainFactorization.fillings`: all fillings.
* `ChainFactorization.mem_fillings`, `nodup_fillings`: each occurs once.
* `ChainFactorization.blockOf`: the block at a place.
-/

namespace ChainFactorization

variable {A E F : Type*}

/-- The ways to fill places with a list, nothing where there is no room. -/
def fillings (room : A → Bool) (C : List A) (rest : List E) : List (List (A × List E)) :=
  (distributions (C.map room) rest).map C.zip

/-- Fillings are given by their places, their entries in order, and the room. -/
theorem mem_fillings {room : A → Bool} {C : List A} {rest : List E} {P : List (A × List E)} :
    P ∈ fillings room C rest ↔ P.map Prod.fst = C ∧ P.flatMap Prod.snd = rest ∧
      ∀ b ∈ P, room b.1 = false → b.2 = [] := by
  simp only [fillings, List.mem_map, mem_distributions]
  constructor
  · rintro ⟨pieces, ⟨hfit, rfl⟩, rfl⟩
    have hlen : pieces.length = C.length := by simpa using hfit.length_eq.symm
    refine ⟨List.map_fst_zip hlen.ge, by rw [List.flatMap, List.map_snd_zip hlen.le], ?_⟩
    rintro ⟨x, B⟩ hb
    refine List.forall₂_zip hfit ?_
    rw [List.zip_map_left]
    exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
  · rintro ⟨rfl, rfl, h⟩
    refine ⟨P.map Prod.snd, ⟨?_, rfl⟩, (List.zip_of_prod rfl rfl).symm⟩
    rw [List.map_map]
    induction P with
    | nil => exact List.Forall₂.nil
    | cons b P ih =>
      exact List.Forall₂.cons (h b List.mem_cons_self)
        (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Each filling occurs once. -/
theorem nodup_fillings (room : A → Bool) (C : List A) (rest : List E) :
    (fillings room C rest).Nodup := by
  refine (nodup_distributions _ _).map_on fun p hp q hq hpq => ?_
  have e : ∀ t ∈ distributions (C.map room) rest, (C.zip t).map Prod.snd = t := fun t ht =>
    List.map_snd_zip (by rw [length_of_mem_distributions ht, List.length_map])
  rw [← e p hp, ← e q hq, hpq]

/-- Changing the entries filled in changes the fillings. -/
theorem fillings_map (room : A → Bool) (C : List A) (rest : List E) (f : E → F) :
    fillings room C (rest.map f) =
      (fillings room C rest).map (List.map fun b => (b.1, b.2.map f)) := by
  simp only [fillings, distributions_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp [List.zip_map_right, Prod.map]

/-- Fillings only use the room at the places. -/
theorem fillings_congr {room room' : A → Bool} {C : List A} (h : ∀ x ∈ C, room x = room' x)
    (rest : List E) : fillings room C rest = fillings room' C rest := by
  rw [fillings, fillings, List.map_congr_left h]

section Block

variable [DecidableEq A]

/-- The block at a place. -/
def blockOf (P : List (A × List E)) (u : A) : List E := (P.lookup u).getD []

variable {P : List (A × List E)}

/-- There is no block off the places. -/
theorem blockOf_eq_nil {u : A} (h : u ∉ P.map Prod.fst) : blockOf P u = [] := by
  have : P.lookup u = none := List.lookup_eq_none_iff.2 fun p hp => by
    simp only [bne_iff_ne, ne_eq]
    exact fun he => h (List.mem_map.2 ⟨p, hp, he.symm⟩)
  simp [blockOf, this]

/-- The block at a place that occurs once. -/
theorem blockOf_eq (h : (P.map Prod.fst).Nodup) {b : A × List E} (hb : b ∈ P) :
    blockOf P b.1 = b.2 := by
  induction P with
  | nil => cases hb
  | cons p P ih =>
    obtain ⟨a, B⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · simp [blockOf]
    · have hne : b.1 ≠ a := fun he => h.1 (List.mem_map.2 ⟨b, hb, he⟩)
      simpa [blockOf, List.lookup_cons, beq_eq_false_iff_ne.2 hne] using ih h.2 hb

/-- The places with their blocks are the filling. -/
theorem map_blockOf (h : (P.map Prod.fst).Nodup) :
    (P.map Prod.fst).map (fun u => (u, blockOf P u)) = P := by
  rw [List.map_map]
  exact (List.map_congr_left fun b hb => by simp [blockOf_eq h hb]).trans (List.map_id P)

/-- The blocks in the order of the places. -/
theorem flatMap_blockOf (h : (P.map Prod.fst).Nodup) :
    (P.map Prod.fst).flatMap (blockOf P) = P.flatMap Prod.snd := by
  conv_rhs => rw [← map_blockOf h, List.flatMap_map]

/-- The entries of a block are entries of the blocks. -/
theorem mem_of_mem_blockOf {u : A} {e : E} (h : e ∈ blockOf P u) : e ∈ P.flatMap Prod.snd := by
  unfold blockOf at h
  cases hl : P.lookup u with
  | none => simp [hl] at h
  | some B =>
    rw [hl] at h
    obtain ⟨l₁, l₂, hb, -⟩ := List.lookup_eq_some_iff.1 hl
    simp only [hb, List.flatMap_append, List.flatMap_cons, List.mem_append]
    exact Or.inr (Or.inl h)

end Block

end ChainFactorization

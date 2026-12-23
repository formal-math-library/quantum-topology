import Canon.Bridge.Proofs.CraneYetter.Moves.Facets
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# The simplices at a tetrahedron of a closed oriented family

In a closed oriented family exactly one of the two orientations of a 4-simplex belongs to the
family, and an increasing tetrahedron lies in two simplices, which induce opposite orientations
on it.

## Main results

* `CraneYetter.Bridge.Facets.IsClosed.comp_mem_iff`: the orientations of a simplex.
* `CraneYetter.Bridge.Facets.IsClosed.exists_cofaces`: the two simplices at a tetrahedron.
-/

open Finset

namespace CraneYetter.Bridge.Facets

variable {V : Type*}

/-- An increasing tuple is determined by its range. -/
theorem eq_of_range_eq [LinearOrder V] {m : ℕ} {p q : Fin m → V} (hp : StrictMono p)
    (hq : StrictMono q) (h : Set.range p = Set.range q) : p = q :=
  (hp.range_inj hq).1 h

/-- An injective tuple is put in increasing order by a permutation. -/
theorem exists_perm_strictMono [LinearOrder V] {m : ℕ} {p : Fin m → V}
    (hp : Function.Injective p) : ∃ e : Equiv.Perm (Fin m), StrictMono (p ∘ e) :=
  ⟨Tuple.sort p,
    (Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Tuple.sort p).injective)⟩

/-- A tuple with the vertex at `i` brought to the front. -/
theorem cons_comp_succAbove {n : ℕ} (t : Fin (n + 1) → V) (i : Fin (n + 1)) :
    Fin.cons (t i) (t ∘ i.succAbove) = t ∘ ⇑(Fin.cycleRange i).symm := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-- The tetrahedron opposite to `i` gets from the increasing simplex `t` the orientation of the
family that is positive at even positions when `t` belongs to it, and at odd ones otherwise. -/
def IsUp (P : Finset (Fin 5 → V)) (t : Fin 5 → V) (i : Fin 5) : Prop :=
  t ∈ P ↔ Even (i : ℕ)

section Order

variable [LinearOrder V] {P : Finset (Fin 5 → V)}

/-- A face is increasing. -/
theorem strictMono_of_mem_faces {m : ℕ} {q : Fin m → V} (h : q ∈ faces P m) : StrictMono q :=
  (mem_faces.1 h).1

/-- A part of a face is a face. -/
theorem comp_mem_faces {m n : ℕ} {q : Fin m → V} (h : q ∈ faces P m) {u : Fin n → Fin m}
    (hu : StrictMono u) : q ∘ u ∈ faces P n := by
  obtain ⟨hq, t, ht, v, rfl⟩ := mem_faces.1 h
  exact mem_faces.2 ⟨hq.comp hu, t, ht, v ∘ u, rfl⟩

/-- An increasing tuple is a simplex if and only if it is a simplex in some order. -/
theorem mem_faces_five {q : Fin 5 → V} :
    q ∈ faces P 5 ↔ StrictMono q ∧ ∃ e : Equiv.Perm (Fin 5), q ∘ e ∈ P := by
  rw [mem_faces]
  refine and_congr_right fun hq => ⟨?_, ?_⟩
  · rintro ⟨t, ht, u, rfl⟩
    have hu : Function.Injective u := hq.injective.of_comp
    refine ⟨(Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).2 ⟨hu, rfl⟩)).symm,
      ?_⟩
    convert ht using 1
    funext l
    exact congrArg t (Equiv.ofBijective_apply_symm_apply u _ l)
  · rintro ⟨e, he⟩
    exact ⟨_, he, e.symm, funext fun l => by simp⟩

namespace IsClosed

variable (hP : IsClosed P)
include hP

/-- A reordered simplex belongs to the family exactly when the sign of the reordering fits. -/
theorem comp_mem_iff {t : Fin 5 → V} (ht : t ∈ faces P 5) (e : Equiv.Perm (Fin 5)) :
    t ∘ e ∈ P ↔ (Equiv.Perm.sign e = 1 ↔ t ∈ P) := by
  obtain ⟨-, e₀, he₀⟩ := mem_faces_five.1 ht
  have key : ∀ d : Equiv.Perm (Fin 5),
      t ∘ d ∈ P ↔ Equiv.Perm.sign d = Equiv.Perm.sign e₀ := fun d => by
    have hd : t ∘ d = (t ∘ e₀) ∘ ⇑(e₀⁻¹ * d) := by funext l; simp
    rw [hd]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e₀⁻¹ * d)) with h | h
    · refine iff_of_true (hP.comp_mem _ he₀ _ h) ?_
      rw [map_mul, map_inv, inv_mul_eq_one] at h
      exact h.symm
    · refine iff_of_false (hP.comp_notMem _ he₀ _ h) fun h' => ?_
      rw [map_mul, map_inv, h', inv_mul_cancel] at h
      exact absurd h (by decide)
  have h1 := key 1
  rw [map_one] at h1
  rw [key, show t = t ∘ ⇑(1 : Equiv.Perm (Fin 5)) from rfl, h1]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign e₀) with h' | h' <;> simp [h, h']

/-- A simplex brought to the front at `i` belongs to the family exactly when `i` is up in it. -/
theorem cons_mem_iff {t : Fin 5 → V} (ht : t ∈ faces P 5) (i : Fin 5) :
    Fin.cons (t i) (t ∘ i.succAbove) ∈ P ↔ IsUp P t i := by
  rw [cons_comp_succAbove, hP.comp_mem_iff ht, IsUp, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  rcases Nat.even_or_odd (i : ℕ) with h | h
  · simp [h, h.neg_one_pow]
  · simp [h.neg_one_pow, Nat.not_even_iff_odd.2 h, show (-1 : ℤˣ) ≠ 1 by decide]

omit hP in
/-- Two increasing simplices on the vertices of `q` and `v` agree. -/
theorem eq_of_comp_succAbove_eq {t t' : Fin 5 → V} {i i' : Fin 5} (ht : StrictMono t)
    (ht' : StrictMono t') (h : t ∘ i.succAbove = t' ∘ i'.succAbove) (hv : t i = t' i') :
    t = t' ∧ i = i' := by
  have hr : ∀ (s : Fin 5 → V) (l : Fin 5),
      Set.range s = insert (s l) (Set.range (s ∘ l.succAbove)) := fun s l => by
    rw [Set.range_comp, Fin.range_succAbove, ← Set.image_insert_eq, Set.insert_eq,
      Set.union_compl_self, Set.image_univ]
  have he : t = t' := eq_of_range_eq ht ht' (by rw [hr t i, hr t' i', h, hv])
  exact ⟨he, ht.injective (by rw [hv, he])⟩

/-- An increasing tetrahedron of the family lies in exactly two increasing simplices; it is up in
the first and not in the second. -/
theorem exists_cofaces {q : Fin 4 → V} (hq : q ∈ faces P 4) :
    ∃ t t' : Fin 5 → V, ∃ i i' : Fin 5, t ∈ faces P 5 ∧ t' ∈ faces P 5 ∧ t ≠ t' ∧
      t ∘ i.succAbove = q ∧ t' ∘ i'.succAbove = q ∧ IsUp P t i ∧ ¬ IsUp P t' i' ∧
        ∀ s ∈ faces P 5, ∀ l : Fin 5, s ∘ l.succAbove = q →
          (s = t ∧ l = i) ∨ (s = t' ∧ l = i') := by
  obtain ⟨hqm, s₀, hs₀, u, hu⟩ := mem_faces.1 hq
  obtain ⟨e₀, he₀⟩ := exists_perm_strictMono (hP.injective _ hs₀)
  have hs : s₀ ∘ e₀ ∈ faces P 5 := mem_faces.2 ⟨he₀, s₀, hs₀, e₀, rfl⟩
  set s := s₀ ∘ e₀
  have huinj : Function.Injective u := fun a b h => hqm.injective (by simp [← hu, h])
  obtain ⟨l, hl⟩ : ∃ l, l ∉ Set.range (⇑e₀.symm ∘ u) := by
    by_contra hc
    push Not at hc
    exact absurd (Fintype.card_le_of_surjective _ hc) (by simp)
  have hsl : s ∘ l.succAbove = q := by
    refine eq_of_range_eq (he₀.comp (Fin.strictMono_succAbove l)) hqm ?_
    rw [Set.range_comp, Fin.range_succAbove,
      show q = s ∘ (⇑e₀.symm ∘ u) by funext a; simp [s, ← hu], Set.range_comp]
    congr 1
    refine Set.eq_of_subset_of_ncard_le (fun a ha => ?_) ?_ |>.symm
    · exact fun h => hl (h ▸ ha)
    · rw [Set.ncard_range_of_injective (e₀.symm.injective.comp huinj), Set.ncard_compl]
      simp
  have hswap : ∀ v : V, Fin.cons v (q ∘ Equiv.swap 0 1) =
      (Fin.cons v q : Fin 5 → V) ∘ ⇑(Equiv.swap (1 : Fin 5) 2) := fun v => by
    funext a; fin_cases a <;> rfl
  -- a vertex completing `q` gives an increasing simplex with `q` as a facet
  have hface : ∀ v : V, ∀ c : Equiv.Perm (Fin 5), (Fin.cons v q : Fin 5 → V) ∘ c ∈ P →
      ∃ t i, t ∈ faces P 5 ∧ t ∘ Fin.succAbove i = q ∧ t i = v := fun v c hc => by
    have hinj : Function.Injective (Fin.cons v q : Fin 5 → V) := by
      have := (hP.injective _ hc).comp c.symm.injective
      simpa [Function.comp_assoc] using this
    obtain ⟨e, he⟩ := exists_perm_strictMono hinj
    refine ⟨_, e.symm 0, mem_faces.2 ⟨he, _, hc, c.symm ∘ e, by funext; simp⟩, ?_, by simp⟩
    refine eq_of_range_eq (he.comp (Fin.strictMono_succAbove _)) hqm ?_
    rw [Set.range_comp, Fin.range_succAbove, Set.image_comp, e.image_compl, Set.image_singleton,
      Equiv.apply_symm_apply, show ({0}ᶜ : Set (Fin 5)) = Set.range Fin.succ by simp,
      ← Set.range_comp]
    rfl
  -- uniqueness and existence on either side
  have hopp : ∀ v : V, Fin.cons v q ∈ P → ∃! v', Fin.cons v' (q ∘ Equiv.swap 0 1) ∈ P :=
    fun v hv => by simpa using hP.existsUnique_opposite _ hv
  have hopp' : ∀ v : V, Fin.cons v (q ∘ Equiv.swap 0 1) ∈ P → ∃! v', Fin.cons v' q ∈ P :=
    fun v hv => by
      simpa [Function.comp_assoc, ← Equiv.Perm.coe_mul] using hP.existsUnique_opposite _ hv
  have hodd : ∀ v : V, (∃ t i, t ∈ faces P 5 ∧ t ∘ Fin.succAbove i = q ∧ t i = v) →
      (Fin.cons v (q ∘ Equiv.swap 0 1) ∈ P ↔ ¬ Fin.cons v q ∈ P) := by
    rintro v ⟨t, i, ht, rfl, rfl⟩
    rw [hswap, cons_comp_succAbove, Function.comp_assoc, ← Equiv.Perm.coe_mul,
      hP.comp_mem_iff ht, hP.comp_mem_iff ht, map_mul, Equiv.Perm.sign_swap (by decide)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.cycleRange i).symm) with h | h <;>
      simp [h, show (-1 : ℤˣ) ≠ 1 by decide]
  obtain ⟨⟨vu, hvu⟩, ⟨vd, hvd⟩⟩ :
      (∃ v, Fin.cons v q ∈ P) ∧ ∃ v, Fin.cons v (q ∘ Equiv.swap 0 1) ∈ P := by
    by_cases h : Fin.cons (s l) q ∈ P
    · exact ⟨⟨_, h⟩, (hopp _ h).exists⟩
    · have h' := (hodd _ ⟨s, l, hs, hsl, rfl⟩).2 h
      exact ⟨(hopp' _ h').exists, ⟨_, h'⟩⟩
  obtain ⟨t, i, ht, hti, htv⟩ := hface vu 1 (by simpa using hvu)
  obtain ⟨t', i', ht', hti', htv'⟩ := hface vd (Equiv.swap 1 2) (by rwa [← hswap])
  have hup : IsUp P t i := (hP.cons_mem_iff ht i).1 (by rwa [htv, hti])
  have hdown : ¬ IsUp P t' i' := fun h => by
    have := (hP.cons_mem_iff ht' i').2 h
    rw [hti', htv'] at this
    exact (hodd vd ⟨t', i', ht', hti', htv'⟩).1 hvd this
  refine ⟨t, t', i, i', ht, ht', ?_, hti, hti', hup, hdown, fun r hr m hrm => ?_⟩
  · rintro rfl
    have he : i = i' := Fin.succAbove_left_injective (funext fun a =>
      (strictMono_of_mem_faces ht).injective (congrFun (hti.trans hti'.symm) a))
    exact hdown (he ▸ hup)
  · by_cases h : Fin.cons (r m) q ∈ P
    · exact Or.inl (eq_of_comp_succAbove_eq (strictMono_of_mem_faces hr)
        (strictMono_of_mem_faces ht) (hrm.trans hti.symm)
        (((hopp' vd hvd).unique h hvu).trans htv.symm))
    · have h' := (hodd _ ⟨r, m, hr, hrm, rfl⟩).2 h
      exact Or.inr (eq_of_comp_succAbove_eq (strictMono_of_mem_faces hr)
        (strictMono_of_mem_faces ht') (hrm.trans hti'.symm)
        (((hopp vu hvu).unique h' hvd).trans htv'.symm))

end IsClosed

end Order

end CraneYetter.Bridge.Facets

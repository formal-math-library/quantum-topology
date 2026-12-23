/-
Orientations of a complex with ordered vertices, given by the signs of its tetrahedra.
-/
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# Orientations by signs

Let the vertices of a complex be linearly ordered, so that a tetrahedron is a strictly increasing
sequence `v` of four vertices and its `i`-th face is `v ∘ i.succAbove`. The boundary of the
tetrahedron is the alternating sum of its faces. An orientation gives each tetrahedron a sign,
and the sign `(-1) ^ i` times the sign of `v` to the `i`-th face of `v`.

## Main results

* `Checks.SimplexSigns.exists_isOrientation_iff`: signs of the tetrahedra come from an orientation
  in the sense of `PreAbstractSimplicialComplex.IsOrientation` exactly when two tetrahedra with a
  common face always give it opposite signs.
* `Checks.SimplexSigns.isOrientation_unique`: the signs determine the orientation.
* `Checks.SimplexSigns.existsUnique_of_isSingularManifold`: in an oriented singular manifold, such
  as a closed manifold, each triangle is a face of two tetrahedra, once with each sign.
-/

open Equiv Function

namespace Checks.SimplexSigns

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- A strictly increasing sequence is determined by its set of values. -/
theorem eq_of_image_eq {n : ℕ} {u v : Fin n → V} (hu : StrictMono u) (hv : StrictMono v)
    (h : Finset.univ.image u = Finset.univ.image v) : u = v := by
  refine (StrictMono.range_inj hu hv).1 ?_
  have := congrArg (fun s : Finset V => (s : Set V)) h
  simpa using this

omit [LinearOrder V] in
/-- The ordering of a tetrahedron that lists the vertex `v i` first and then the others. -/
theorem comp_cycleRange_symm (v : Fin 4 → V) (i : Fin 4) :
    v ∘ i.cycleRange.symm = Fin.cons (v i) (v ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.cycleRange_symm_zero]
  · simp [Fin.cycleRange_symm_succ]

/-- The permutation that moves the `i`-th entry to the front has sign `(-1) ^ i`. -/
theorem sign_cycleRange_symm (i : Fin 4) : Perm.sign i.cycleRange.symm = (-1) ^ (i : ℕ) := by
  rw [Perm.sign_symm, Fin.sign_cycleRange]

omit [LinearOrder V] in
/-- A permutation of the entries does not change the set of values. -/
theorem image_comp_perm [DecidableEq V] (v : Fin 4 → V) (π : Perm (Fin 4)) :
    Finset.univ.image (v ∘ π) = Finset.univ.image v := by
  rw [← Finset.image_image, Finset.image_univ_equiv]

/-- An ordering whose last three entries increase is obtained from the increasing one by moving
one entry to the front. -/
theorem exists_eq_comp_cycleRange_symm {v : Fin 4 → V} (hv : Injective v)
    (ht : StrictMono fun i : Fin 3 => v i.succ) :
    ∃ (u : Fin 4 → V) (i : Fin 4), StrictMono u ∧ v = u ∘ i.cycleRange.symm := by
  have hu : StrictMono (v ∘ Tuple.sort v) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
  refine ⟨v ∘ Tuple.sort v, (Tuple.sort v).symm 0, hu, ?_⟩
  rw [comp_cycleRange_symm]
  have h0 : (v ∘ Tuple.sort v) ((Tuple.sort v).symm 0) = v 0 := by simp
  rw [h0]
  have h1 : (fun i : Fin 3 => v i.succ) =
      (v ∘ Tuple.sort v) ∘ ((Tuple.sort v).symm 0).succAbove := by
    refine (StrictMono.range_inj ht (hu.comp (Fin.strictMono_succAbove _))).1 ?_
    rw [Set.range_comp (v ∘ Tuple.sort v), Fin.range_succAbove,
      Set.image_compl_eq_range_sdiff_image hu.injective, Set.image_singleton, h0,
      (Tuple.sort v).surjective.range_comp]
    change Set.range (v ∘ Fin.succ) = _
    rw [Set.range_comp, Fin.range_succ, Set.image_compl_eq_range_sdiff_image hv,
      Set.image_singleton]
  rw [← h1]
  exact (Fin.cons_self_tail v).symm

/-- The orderings of tetrahedra that are positive for given signs of the increasing orderings. -/
def positive (K : PreAbstractSimplicialComplex V) (ε : (Fin 4 → V) → ℤˣ) : Set (Fin 4 → V) :=
  {v | Injective v ∧ Finset.univ.image v ∈ K.faces ∧
    ε (v ∘ Tuple.sort v) * Perm.sign (Tuple.sort v) = 1}

/-- An increasing ordering is positive when its sign is. -/
theorem mem_positive_iff {ε : (Fin 4 → V) → ℤˣ} {v : Fin 4 → V} (hv : StrictMono v)
    (hf : Finset.univ.image v ∈ K.faces) : v ∈ positive K ε ↔ ε v = 1 := by
  have h : Tuple.sort v = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.2 hv.monotone
  simp [positive, h, hv.injective, hf]

/-- A permutation of the entries keeps an ordering positive exactly when it is even. -/
theorem comp_perm_mem_positive_iff {ε : (Fin 4 → V) → ℤˣ} {v : Fin 4 → V} (hv : Injective v)
    (hf : Finset.univ.image v ∈ K.faces) (π : Perm (Fin 4)) :
    v ∘ π ∈ positive K ε ↔ (v ∈ positive K ε ↔ Perm.sign π = 1) := by
  have h1 : π * Tuple.sort (v ∘ π) = Tuple.sort v :=
    Equiv.ext fun i => hv (congrFun Tuple.comp_perm_comp_sort_eq_comp_sort i)
  have h2 : Perm.sign (Tuple.sort v) = Perm.sign π * Perm.sign (Tuple.sort (v ∘ π)) := by
    rw [← h1, map_mul]
  simp only [positive, Set.mem_ofPred_eq, hv, hv.comp π.injective, image_comp_perm, hf, true_and,
    Tuple.comp_perm_comp_sort_eq_comp_sort, h2]
  rcases Int.units_eq_one_or (ε (v ∘ Tuple.sort v)) with h | h <;>
  rcases Int.units_eq_one_or (Perm.sign π) with h' | h' <;>
  rcases Int.units_eq_one_or (Perm.sign (Tuple.sort (v ∘ π))) with h'' | h'' <;>
  simp [h, h', h'']

/-- Signs of the tetrahedra of a finite complex of dimension at most three, with ordered vertices,
are those of an orientation exactly when any two tetrahedra with a common face induce opposite
signs on it, where the `i`-th face of a tetrahedron has `(-1) ^ i` times its sign. -/
theorem exists_isOrientation_iff (hfin : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 4)
    (ε : (Fin 4 → V) → ℤˣ) :
    (∃ P, K.IsOrientation P ∧
      ∀ v, StrictMono v → Finset.univ.image v ∈ K.faces → (v ∈ P ↔ ε v = 1)) ↔
    ∀ v w : Fin 4 → V, StrictMono v → StrictMono w → Finset.univ.image v ∈ K.faces →
      Finset.univ.image w ∈ K.faces → v ≠ w → ∀ i j : Fin 4, v ∘ i.succAbove = w ∘ j.succAbove →
        (-1) ^ (i : ℕ) * ε v = -((-1) ^ (j : ℕ) * ε w) := by
  constructor
  · rintro ⟨P, hP, hε⟩ v w hv hw hvf hwf hne i j hij
    have h1 := hP.2.1 v hv.injective hvf i.cycleRange.symm
    have h2 := hP.2.1 w hw.injective hwf j.cycleRange.symm
    have h3 := hP.2.2.1 (v ∘ i.cycleRange.symm) (w ∘ j.cycleRange.symm)
      (hv.injective.comp (Equiv.injective _)) (by rwa [image_comp_perm])
      (hw.injective.comp (Equiv.injective _)) (by rwa [image_comp_perm]) ?_ ?_
    · rw [h1, h2, hε v hv hvf, hε w hw hwf, sign_cycleRange_symm, sign_cycleRange_symm] at h3
      rcases Int.units_eq_one_or (ε v) with h | h <;>
      rcases Int.units_eq_one_or (ε w) with h' | h' <;>
      rcases Int.units_eq_one_or ((-1) ^ (i : ℕ)) with hi | hi <;>
      rcases Int.units_eq_one_or ((-1) ^ (j : ℕ)) with hj | hj <;>
      simp [h, h', hi, hj] at h3 ⊢
    · intro h
      refine hne (eq_of_image_eq hv hw ?_)
      rw [← image_comp_perm v i.cycleRange.symm, ← image_comp_perm w j.cycleRange.symm]
      congr 1
      rw [comp_cycleRange_symm, comp_cycleRange_symm, hij]
      congr 1
      simpa [comp_cycleRange_symm] using h
    · intro k hk
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hk
      rw [comp_cycleRange_symm, comp_cycleRange_symm, hij]
      rfl
  · intro h
    refine ⟨positive K ε, ⟨fun v hv => ⟨hv.1, hv.2.1⟩,
      fun v hv hf π => comp_perm_mem_positive_iff hv hf π, ?_, hfin, hdim⟩,
      fun v hv hf => mem_positive_iff hv hf⟩
    intro v w hv hvf hw hwf h0 hoff
    have htail : (fun i : Fin 3 => v i.succ) = fun i : Fin 3 => w i.succ :=
      funext fun i => hoff _ (Fin.succ_ne_zero i)
    -- sort the three common vertices
    let σ : Perm (Fin 3) := Tuple.sort fun i : Fin 3 => v i.succ
    let τ : Perm (Fin 4) := Perm.decomposeFin.symm (0, σ)
    have hτ : ∀ i : Fin 3, τ i.succ = (σ i).succ := fun i => by
      simp [τ, Perm.decomposeFin_symm_apply_succ]
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hmono : StrictMono fun i : Fin 3 => v (σ i).succ :=
      (Tuple.monotone_sort fun i : Fin 3 => v i.succ).strictMono_of_injective
        ((hv.comp (Fin.succ_injective 3)).comp σ.injective)
    obtain ⟨u, i, hu, huv⟩ := exists_eq_comp_cycleRange_symm (v := v ∘ τ) (hv.comp τ.injective)
      (by simpa only [comp_apply, hτ] using hmono)
    obtain ⟨u', j, hu', huw⟩ := exists_eq_comp_cycleRange_symm (v := w ∘ τ) (hw.comp τ.injective)
      (by
        simp only [comp_apply, hτ]
        exact (funext fun i => congrFun htail (σ i)) ▸ hmono)
    have huf : Finset.univ.image u ∈ K.faces := by
      rwa [← image_comp_perm u i.cycleRange.symm, ← huv, image_comp_perm]
    have huf' : Finset.univ.image u' ∈ K.faces := by
      rwa [← image_comp_perm u' j.cycleRange.symm, ← huw, image_comp_perm]
    have hi : u i = v 0 := by
      have := congrFun huv 0
      rw [comp_cycleRange_symm, Fin.cons_zero, comp_apply, hτ0] at this
      exact this.symm
    have hj : u' j = w 0 := by
      have := congrFun huw 0
      rw [comp_cycleRange_symm, Fin.cons_zero, comp_apply, hτ0] at this
      exact this.symm
    have hfaces : u ∘ i.succAbove = u' ∘ j.succAbove := funext fun k => by
      have h1 := congrFun huv k.succ
      have h2 := congrFun huw k.succ
      rw [comp_cycleRange_symm, Fin.cons_succ, comp_apply, hτ] at h1 h2
      rw [← h1, ← h2]
      exact congrFun htail (σ k)
    have hne : u ≠ u' := by
      rintro rfl
      have hij : i = j := Fin.succAbove_left_injective
        (funext fun k => hu.injective (congrFun hfaces k))
      exact h0 (by rw [← hi, ← hj, hij])
    have key := h u u' hu hu' huf huf' hne i j hfaces
    have h1 := comp_perm_mem_positive_iff (ε := ε) hv hvf τ
    have h2 := comp_perm_mem_positive_iff (ε := ε) hw hwf τ
    rw [huv, comp_perm_mem_positive_iff hu.injective huf, mem_positive_iff hu huf,
      sign_cycleRange_symm] at h1
    rw [huw, comp_perm_mem_positive_iff hu'.injective huf', mem_positive_iff hu' huf',
      sign_cycleRange_symm] at h2
    by_cases hp : v ∈ positive K ε <;> by_cases hq : w ∈ positive K ε <;>
    rcases Int.units_eq_one_or (ε u) with h3 | h3 <;>
    rcases Int.units_eq_one_or (ε u') with h4 | h4 <;>
    rcases Int.units_eq_one_or ((-1) ^ (i : ℕ)) with h5 | h5 <;>
    rcases Int.units_eq_one_or ((-1) ^ (j : ℕ)) with h6 | h6 <;>
    rcases Int.units_eq_one_or (Perm.sign τ) with h7 | h7 <;>
    simp [h3, h4, h5, h6, h7, hp, hq] at h1 h2 key ⊢

/-- An orientation is determined by the signs of the increasing orderings of the tetrahedra. -/
theorem isOrientation_unique {P Q : Set (Fin 4 → V)} (hP : K.IsOrientation P)
    (hQ : K.IsOrientation Q)
    (h : ∀ v, StrictMono v → Finset.univ.image v ∈ K.faces → (v ∈ P ↔ v ∈ Q)) : P = Q := by
  have key : ∀ {P Q : Set (Fin 4 → V)}, K.IsOrientation P → K.IsOrientation Q →
      (∀ v, StrictMono v → Finset.univ.image v ∈ K.faces → (v ∈ P ↔ v ∈ Q)) → P ⊆ Q := by
    intro P Q hP hQ h v hv
    obtain ⟨hinj, hf⟩ := hP.1 v hv
    have hu : StrictMono (v ∘ Tuple.sort v) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hinj.comp (Tuple.sort v).injective)
    have huf : Finset.univ.image (v ∘ Tuple.sort v) ∈ K.faces := by rwa [image_comp_perm]
    have hv' : (v ∘ Tuple.sort v) ∘ (Tuple.sort v).symm = v := by
      funext i
      simp
    rw [← hv', hQ.2.1 _ hu.injective huf, ← h _ hu huf, ← hP.2.1 _ hu.injective huf, hv']
    exact hv
  exact (key hP hQ h).antisymm (key hQ hP fun v hv hf => (h v hv hf).symm)

/-- In a complex with an orientation, two tetrahedra with a common face induce opposite signs on
it. -/
theorem ite_mul_eq_neg {P : Set (Fin 4 → V)} [DecidablePred (· ∈ P)] (hP : K.IsOrientation P)
    {v w : Fin 4 → V} (hv : StrictMono v) (hw : StrictMono w) (hvf : Finset.univ.image v ∈ K.faces)
    (hwf : Finset.univ.image w ∈ K.faces) (hne : v ≠ w) {i j : Fin 4}
    (hij : v ∘ i.succAbove = w ∘ j.succAbove) :
    (-1) ^ (i : ℕ) * (if v ∈ P then 1 else -1 : ℤˣ) =
      -((-1) ^ (j : ℕ) * (if w ∈ P then 1 else -1 : ℤˣ)) :=
  (exists_isOrientation_iff hP.2.2.2.1 hP.2.2.2.2 fun v => if v ∈ P then 1 else -1).1
    ⟨P, hP, fun v _ _ => by split_ifs with h <;> simp [h]⟩ v w hv hw hvf hwf hne i j hij

/-- In an oriented singular manifold each triangle `u` is a face of exactly two tetrahedra, once
with the sign `+` and once with the sign `-`: for each sign `s` there is exactly one tetrahedron
`v` with a position `i` such that `u` is the `i`-th face of `v` and gets the sign `s`. -/
theorem existsUnique_of_isSingularManifold (hK : K.IsSingularManifold) {P : Set (Fin 4 → V)}
    (hP : K.IsOrientation P) {u : Fin 3 → V} (hu : StrictMono u)
    (huf : Finset.univ.image u ∈ K.faces) (s : ℤˣ) :
    ∃! p : (Fin 4 → V) × Fin 4, StrictMono p.1 ∧ Finset.univ.image p.1 ∈ K.faces ∧
      p.1 ∘ p.2.succAbove = u ∧ (p.1 ∈ P ↔ (-1) ^ (p.2 : ℕ) = s) := by
  classical
  obtain ⟨a, b, hab, hl⟩ := hK.2.2.2 _ huf (by
    rw [Finset.card_image_of_injective _ hu.injective, Finset.card_fin])
  have himage : ∀ (v : Fin 4 → V) (i : Fin 4), v ∘ i.succAbove = u →
      Finset.univ.image v = {v i} ∪ Finset.univ.image u := by
    rintro v i rfl
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
      comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, rfl⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨_, rfl⟩
  -- the tetrahedron spanned by the triangle and a point of its link
  have hex : ∀ c, {c} ∈ (K.link (Finset.univ.image u)).faces → ∃ (v : Fin 4 → V) (i : Fin 4),
      StrictMono v ∧ Finset.univ.image v ∈ K.faces ∧ v ∘ i.succAbove = u ∧ v i = c := by
    rintro c ⟨-, hd, hc⟩
    have hcu : c ∉ Set.range u := by simpa using hd
    obtain ⟨v, i, hv, h⟩ := exists_eq_comp_cycleRange_symm
      (Fin.cons_injective_iff.2 ⟨hcu, hu.injective⟩) (by simpa using hu)
    rw [comp_cycleRange_symm] at h
    obtain ⟨h0, h1⟩ := Fin.cons_injective2 h
    refine ⟨v, i, hv, ?_, h1.symm, h0.symm⟩
    rw [himage v i h1.symm, ← h0]
    exact hc
  have hlink : ∀ (v : Fin 4 → V) (i : Fin 4), StrictMono v → Finset.univ.image v ∈ K.faces →
      v ∘ i.succAbove = u → v i = a ∨ v i = b := by
    intro v i hv hvf hvu
    have h : {v i} ∈ (K.link (Finset.univ.image u)).faces := by
      refine ⟨Finset.singleton_nonempty _, ?_, himage v i hvu ▸ hvf⟩
      rw [Finset.disjoint_singleton_left, ← hvu]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, comp_apply, not_exists]
      exact fun k hk => Fin.succAbove_ne i k (hv.injective hk)
    rw [hl] at h
    rcases h with h | h
    · exact Or.inl (Finset.singleton_injective h)
    · exact Or.inr (Finset.singleton_injective h)
  have huniq : ∀ (v w : Fin 4 → V) (i j : Fin 4), StrictMono v → StrictMono w →
      v ∘ i.succAbove = u → w ∘ j.succAbove = u → v i = w j → (v, i) = (w, j) := by
    intro v w i j hv hw hvu hwu h
    obtain rfl : v = w := eq_of_image_eq hv hw (by rw [himage v i hvu, himage w j hwu, h])
    rw [hv.injective h]
  obtain ⟨v, i, hv, hvf, hvu, hva⟩ := hex a (hl ▸ Or.inl rfl)
  obtain ⟨w, j, hw, hwf, hwu, hwb⟩ := hex b (hl ▸ Or.inr rfl)
  have hne : v ≠ w := by
    rintro rfl
    have hij : i = j := Fin.succAbove_left_injective
      (funext fun k => hv.injective (congrFun (hvu.trans hwu.symm) k))
    exact hab (by rw [← hva, ← hwb, hij])
  have hsign := ite_mul_eq_neg hP hv hw hvf hwf hne (hvu.trans hwu.symm)
  by_cases hs : v ∈ P ↔ (-1) ^ (i : ℕ) = s
  · refine ⟨(v, i), ⟨hv, hvf, hvu, hs⟩, ?_⟩
    rintro ⟨x, k⟩ ⟨hx, hxf, hxu, hxs⟩
    rcases hlink x k hx hxf hxu with h | h
    · exact huniq _ _ _ _ hx hv hxu hvu (h.trans hva.symm)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq _ _ _ _ hx hw hxu hwu (h.trans hwb.symm))
      by_cases h1 : v ∈ P <;> by_cases h2 : x ∈ P <;>
      rcases Int.units_eq_one_or ((-1) ^ (i : ℕ)) with h3 | h3 <;>
      rcases Int.units_eq_one_or ((-1) ^ (k : ℕ)) with h4 | h4 <;>
      rcases Int.units_eq_one_or s with h5 | h5 <;>
      simp [h1, h2, h3, h4, h5] at hs hxs hsign
  · refine ⟨(w, j), ⟨hw, hwf, hwu, ?_⟩, ?_⟩
    · by_cases h1 : v ∈ P <;> by_cases h2 : w ∈ P <;>
      rcases Int.units_eq_one_or ((-1) ^ (i : ℕ)) with h3 | h3 <;>
      rcases Int.units_eq_one_or ((-1) ^ (j : ℕ)) with h4 | h4 <;>
      rcases Int.units_eq_one_or s with h5 | h5 <;>
      simp [h1, h2, h3, h4, h5] at hs hsign ⊢
    rintro ⟨x, k⟩ ⟨hx, hxf, hxu, hxs⟩
    rcases hlink x k hx hxf hxu with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq _ _ _ _ hx hv hxu hvu (h.trans hva.symm))
      exact absurd hxs hs
    · exact huniq _ _ _ _ hx hw hxu hwu (h.trans hwb.symm)

end Checks.SimplexSigns

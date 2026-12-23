/-
Tilde grid homology as the associated graded homology of the filtered tilde complex.
-/
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.EulerCharacteristic.AssociatedGraded
import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered

/-!
# Tilde grid homology and the filtered tilde complex

With every variable set to zero the generators of the grid complex are the grid states, and the
rectangles that meet neither kind of decoration are the entries of the tilde differential between
states of one Alexander grading.  So for a diagram of a knot tilde grid homology is the homology
of the associated graded complex of the filtered tilde complex, and it vanishes off the integral
Alexander gradings.

## Main results

* `FloerAnalysis.Grid.nonempty_gradedPieceHomology_tildeComplex_equiv_gridHomology`.
* `FloerAnalysis.Grid.subsingleton_gridHomology_univ`: nothing off the integral gradings.
-/

namespace FloerAnalysis.Grid

open _root_.Grid GridConcordance

variable {n : ℕ} {G : Diagram n}

/-- For a diagram of a knot every Alexander grading is the total one. -/
theorem generatorDegree_zero_eq_iff (hG : ∀ i j, G.comp i = G.comp j) [Nonempty G.Component]
    (x : Equiv.Perm (Fin n)) (d a : ℤ) :
    G.generatorDegree (x, 0) = (d, fun _ => (a : ℚ)) ↔
      G.maslov x = d ∧ G.totalAlexander x = a := by
  refine (generatorDegree_eq_iff hG (x, 0) d a).trans ?_
  simp [hatDegree, hatLevel]

/-- A generator of the piece of tilde grid homology has no variable. -/
theorem eq_zero_of_mem_gradedPiece_univ {k : ℤ} {s : G.Component → ℚ}
    {v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2}
    (hv : v ∈ G.gradedPiece (ZMod 2) Finset.univ k s) :
    ∀ p ∈ v.support, p.2 = 0 ∧ G.generatorDegree p = (k, s) := fun _ hp =>
  ⟨funext fun i => ((Finsupp.mem_supported _ _).1 hv hp).1 i (Finset.mem_univ i),
    ((Finsupp.mem_supported _ _).1 hv hp).2⟩

/-- **Tilde grid homology is the associated graded homology of the tilde complex.** -/
theorem nonempty_gradedPieceHomology_tildeComplex_equiv_gridHomology
    (hG : ∀ i j, G.comp i = G.comp j) [Nonempty G.Component] (d a : ℤ) :
    Nonempty (GradedPieceHomology (tildeComplex G).grading (tildeComplex G).filtration
        (tildeComplex G).d d a ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d (fun _ => (a : ℚ))) := by
  classical
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n => (1 : ℤˣ)) := Or.inl (by decide)
  rw [G.gridHomology_eq (ZMod 2) (fun _ => 1) Finset.univ hS]
  let σ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      (Equiv.Perm (Fin n) →₀ ZMod 2) := Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst
  let P : ℤ → Submodule (ZMod 2) ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
    fun j => G.gradedPiece (ZMod 2) Finset.univ j fun _ => (a : ℚ)
  have hσv : ∀ j, ∀ v ∈ P j, ∀ x, σ v x = v (x, 0) := fun j v hv x => by
    change Finsupp.mapDomain Prod.fst v x = _
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
      Finset.sum_eq_single (x, (0 : Fin n → ℕ))]
    · simp
    · rintro ⟨y, b⟩ hp hne
      have hb : b = 0 := (eq_zero_of_mem_gradedPiece_univ hv _ hp).1
      exact Finsupp.single_eq_of_ne fun h => hne (by rw [hb]; exact congrArg (·, 0) h.symm)
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  have hG' : ∀ j (z : Equiv.Perm (Fin n) →₀ ZMod 2), z ∈ (tildeComplex G).grading j ↔
      ∀ x, z x ≠ 0 → G.maslov x = j := fun j z =>
    (Finsupp.mem_supported _ z).trans (forall_congr' fun x => by
      rw [Finset.mem_coe]; exact imp_congr Finsupp.mem_support_iff Iff.rfl)
  have hF : ∀ j (z : Equiv.Perm (Fin n) →₀ ZMod 2), z ∈ (tildeComplex G).filtration j ↔
      ∀ x, z x ≠ 0 → G.totalAlexander x ≤ j := fun j z =>
    (Finsupp.mem_supported _ z).trans (forall_congr' fun x => by
      rw [Finset.mem_coe]; exact imp_congr Finsupp.mem_support_iff Iff.rfl)
  have hP : ∀ j, ∀ v ∈ P j, ∀ x, v (x, 0) ≠ 0 → G.maslov x = j ∧ G.totalAlexander x = a :=
    fun j v hv x hx => (generatorDegree_zero_eq_iff hG x j a).1
      (eq_zero_of_mem_gradedPiece_univ hv _ (Finsupp.mem_support_iff.2 hx)).2
  refine nonempty_subquotient_equiv_cyclesModBoundaries
    (tildeComplex G).d (G.blockedBoundary (ZMod 2) (fun _ => 1) Finset.univ)
    (tildeComplex G).grading ((tildeComplex G).filtration a)
    ((tildeComplex G).filtration (a - 1)) P σ d
    (fun j => (tildeComplex G).gradedFiltered.d_grade j)
    ((tildeComplex G).gradedFiltered.d_level (a - 1))
    (fun j v hv => G.blockedBoundary_mem_gradedPiece (ZMod 2) _ Finset.univ (by simpa using hv))
    (fun j v hv => ⟨(hG' j _).2 fun x hx => (hP j v hv x (hσv j v hv x ▸ hx)).1,
      (hF a _).2 fun x hx => (hP j v hv x (hσv j v hv x ▸ hx)).2.le⟩)
    (fun j (z : Equiv.Perm (Fin n) →₀ ZMod 2) hz => ?_) (fun j v hv hv₀ => ?_) (fun j v hv => ?_)
  · refine ⟨(z.filter fun x => G.totalAlexander x = a).mapDomain fun x => (x, 0), ?_, ?_⟩
    · refine (Finsupp.mem_supported _ _).2 fun p hp => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hp))
      rw [Finsupp.support_filter, Finset.mem_filter] at hx
      exact ⟨fun _ _ => rfl, (generatorDegree_zero_eq_iff hG x j a).2
        ⟨(hG' j z).1 hz.1 x (Finsupp.mem_support_iff.1 hx.1), hx.2⟩⟩
    · have hσz : σ ((z.filter fun x => G.totalAlexander x = a).mapDomain fun x => (x, 0)) =
          z.filter fun x => G.totalAlexander x = a := by
        change Finsupp.mapDomain Prod.fst (Finsupp.mapDomain _ _) = _
        rw [← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_id
      set u := (z.filter fun x => G.totalAlexander x = a).mapDomain fun x => (x, (0 : Fin n → ℕ))
      refine ⟨(hG' j (z - σ u)).2 fun x hx => ?_, (hF _ (z - σ u)).2 fun x hx => ?_⟩ <;>
        rw [Finsupp.sub_apply, hσz, Finsupp.filter_apply] at hx <;>
        split_ifs at hx with h <;> try exact absurd (sub_self _) hx
      · exact (hG' j z).1 hz.1 x (by simpa using hx)
      · have := (hF a z).1 hz.2 x (by simpa using hx)
        omega
  · refine Finsupp.ext fun p => ?_
    obtain ⟨x, b⟩ := p
    by_contra hp
    obtain ⟨rfl : b = 0, -⟩ := eq_zero_of_mem_gradedPiece_univ hv (x, b)
      (Finsupp.mem_support_iff.2 hp)
    have h1 := (hF _ (σ v)).1 hv₀ x (by rwa [hσv j v hv x])
    have h2 := (hP j v hv x hp).2
    omega
  · -- commutation modulo the level below
    change tildeDifferential G (σ v) - σ (G.blockedBoundary (ZMod 2) (fun _ => 1) Finset.univ v) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {x | G.totalAlexander x ≤ a - 1}
    change v ∈ Finsupp.supported (ZMod 2) (ZMod 2) _ at hv
    rw [Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨x, b⟩, ⟨hb, hdeg⟩, rfl⟩ := hu
      obtain rfl : b = 0 := funext fun i => hb i (Finset.mem_univ i)
      obtain ⟨-, hxa⟩ := (generatorDegree_zero_eq_iff hG x j a).1 hdeg
      change tildeDifferential G (Finsupp.mapDomain Prod.fst (Finsupp.single (x, 0) 1)) -
        σ (G.blockedBoundary (ZMod 2) (fun _ => 1) Finset.univ (Finsupp.single (x, 0) 1)) ∈ _
      rw [Finsupp.mapDomain_single, tildeDifferential_single, G.blockedBoundary_single,
        map_sum]
      simp only [σ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Units.val_one,
        Int.cast_one, mul_one]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun r : EmptyRectB n =>
        r.src = x ∧ TildeCond G r) (fun r => ∀ i, r.rect.chain (i, G.X i) = 0),
        Finset.filter_filter, Finset.filter_filter, add_sub_right_comm]
      refine add_mem ?_ (sum_mem fun r hr => ?_)
      · rw [sub_eq_zero.2 (Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun r _ => rfl)]
        · exact zero_mem _
        · simp only [TildeCond, Finset.mem_univ, forall_true_left]
          tauto
      · obtain ⟨⟨hsrc, ht⟩, hX⟩ := (Finset.mem_filter.1 hr).2
        refine Finsupp.single_mem_supported (ZMod 2) (1 : ZMod 2) ?_
        change G.totalAlexander r.tgt ≤ a - 1
        have hsum := totalAlexander_tgt_le_of_tildeCond G ht
        have hne : G.totalAlexander r.tgt ≠ G.totalAlexander r.src := by
          intro h
          refine hX fun i => ?_
          have h1 : (G.totalAlexander r.src : ℚ) - G.totalAlexander r.tgt =
              ((∑ i, r.rect.chain (i, G.X i) : ℤ) : ℚ) := by
            rw [G.totalAlexander_cast, G.totalAlexander_cast, ← Finset.sum_sub_distrib]
            simp only [G.alexander_src_sub_tgt r, ← Int.cast_sum, ht _, sub_zero]
            exact congrArg (fun z : ℤ => (z : ℚ)) (Finset.sum_fiberwise Finset.univ G.comp _)
          rw [h, sub_self] at h1
          refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ?_).1 (Int.cast_eq_zero.1 h1.symm) i
            (Finset.mem_univ i)
          rcases r.rect.chain_eq_zero_or_eq_one (i, G.X i) with h | h <;> simp [h]
        rw [hsrc, hxa] at hsum hne
        omega
    | zero =>
      simp only [map_zero, sub_zero]
      exact zero_mem _
    | add u w _ _ hu hw =>
      simp only [map_add, add_sub_add_comm]
      exact add_mem hu hw
    | smul c u _ hu =>
      simp only [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ c hu

/-- Tilde grid homology of a knot diagram vanishes off the integral Alexander gradings. -/
theorem subsingleton_gridHomology_univ (hG : ∀ i j, G.comp i = G.comp j) [Nonempty G.Component]
    (d : ℤ) {s : G.Component → ℚ} (hs : ∀ a : ℤ, s ≠ fun _ => (a : ℚ)) :
    Subsingleton (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
  have hv : (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) = 0 := Finsupp.ext fun p => by
    by_contra hp
    have h := congrArg Prod.snd
      (eq_zero_of_mem_gradedPiece_univ v.2.2 p (Finsupp.mem_support_iff.2 hp)).2
    refine hs (G.totalAlexander p.1) (funext fun c => ?_)
    dsimp only at h
    rw [← congrFun h c, Diagram.generatorDegree]
    dsimp only
    rw [G.alexander_eq_totalAlexander hG,
      (eq_zero_of_mem_gradedPiece_univ v.2.2 p (Finsupp.mem_support_iff.2 hp)).1]
    simp
  rw [show v = 0 from Subtype.ext hv]
  exact zero_mem _

end FloerAnalysis.Grid

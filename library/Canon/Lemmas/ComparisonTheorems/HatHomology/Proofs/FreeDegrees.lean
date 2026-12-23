/-
The degrees of the homology of the rectangles without an `O`.
-/
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.ComparisonTheorems.HatHomology.FilteredRank
import Canon.Lemmas.ComparisonTheorems.HatHomology.FreeSigns
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.Grid.MinusHatInvariant
import Canon.Lemmas.Grid.ShiftedUnknot

/-!
# The degrees of the rectangles without an `O`

The rectangles of a grid diagram that contain no `O` do not see the `X`s.  With every `X` in the row
after the `O` of its column the diagram is one of the unknot, and the rectangles do not raise its
Alexander grading.  So the rank of their homology is at most that of the tilde complex of the
unknot: on a diagram with `n` columns this is the number of sets of `k` columns other than the first
one in the Maslov grading `-k`, in total `2 ^ (n - 1)`.

## Main results

* `ComparisonTheorems.HatHomology.finrank_oCells_le`: the rank in one Maslov grading.
* `ComparisonTheorems.HatHomology.sum_freeRank_le`: the total rank.
-/

open Equiv Finsupp Grid Grid.Diagram Module
open scoped DirectSum

namespace ComparisonTheorems.HatHomology

variable {m : ℕ}

/-- The hat groups of a diagram with every `X` in the row after the `O` of its column are those of
the two by two diagram of the unknot. -/
theorem nonempty_hatGroup_shifted_addEquiv (e : Perm (Fin (m + 2))) (S : SignAssignment (m + 2))
    (T : SignAssignment 2)
    (u : {u : (shifted e).Component → Fin (m + 2) // ∀ c, (shifted e).comp (u c) = c})
    (b : ℤ × ℤ) : Nonempty (hatGroup (shifted e) S u b ≃+
      unknotTwo.blockedHomology ℤ T.sign {0} b.1 fun _ => (b.2 : ℚ)) := by
  have h1 : Subsingleton (shifted e).Component := ⟨fun p q => by
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective q
    exact shifted_comp_eq e i j⟩
  have hU : ∀ i j, unknotTwo.comp i = unknotTwo.comp j := by decide
  have h2 : Subsingleton unknotTwo.Component := ⟨fun p q => by
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective q
    exact hU i j⟩
  let c₁ : (shifted e).Component := (shifted e).comp 0
  let f₁ : (shifted e).Component ≃ Fin 1 :=
    ⟨fun _ => 0, fun _ => c₁, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  let f₂ : unknotTwo.Component ≃ Fin 1 := ⟨fun _ => 0, fun _ => unknotTwo.comp 0,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨g⟩ := ((isMoveInvariant_minusHatEquiv ℤ).of_lMoveEquiv (shifted_lMoveEquiv e) f₁
    (fun _ => rfl) f₂ (fun _ => rfl) (fun _ => u.1 c₁) (fun _ => Subsingleton.elim _ _)
    (fun _ => 0) (fun _ => Subsingleton.elim _ _) (S.isSignFunction ℤ)
    (T.isSignFunction ℤ)).2 b.1 fun _ => (b.2 : ℚ)
  have himage : Finset.univ.image (fun _ : Fin 1 => u.1 c₁) = Finset.univ.image u.1 := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_const]
    exact ⟨fun h => ⟨c₁, h⟩, fun ⟨c, h⟩ => by rwa [Subsingleton.elim c₁ c]⟩
  rw [himage, Finset.image_const Finset.univ_nonempty,
    gridHomology_eq _ ℤ T.sign _ (T.isSignFunction ℤ)] at g
  obtain ⟨g'⟩ := nonempty_hatGroup_addEquiv_directSum (shifted e) S u b
  have hsum : ∀ s : (shifted e).Component → ℚ, ∑ c, s c = s c₁ := fun s =>
    Fintype.sum_subsingleton s c₁
  let _ : Unique {s : (shifted e).Component → ℚ // ∑ c, s c = (b.2 : ℚ)} :=
    ⟨⟨⟨fun _ => (b.2 : ℚ), hsum _⟩⟩, fun s => Subtype.ext (funext fun c => by
      rw [Subsingleton.elim c c₁, ← hsum s.1, s.2]
      rfl)⟩
  exact ⟨(g'.trans ((DirectSum.addEquivProd _).trans (AddEquiv.piUnique _))).trans g⟩

open Classical in
/-- The tilde groups of a diagram with every `X` in the row after the `O` of its column are free,
and their ranks count sets of columns. -/
theorem finrank_tildeGroup_shifted (e : Perm (Fin (m + 2))) (S : SignAssignment (m + 2))
    (b : ℤ × ℤ) : Module.Free ℤ (tildeGroup (shifted e) S b) ∧
      Module.Finite ℤ (tildeGroup (shifted e) S b) ∧ finrank ℤ (tildeGroup (shifted e) S b) =
        (({0}ᶜ : Finset (Fin (m + 2))).powerset.filter fun T =>
          b + ((T.card : ℤ), (T.card : ℤ)) = 0).card := by
  obtain ⟨T₀⟩ := nonempty_signAssignment 2
  let u : {u : (shifted e).Component → Fin (m + 2) // ∀ c, (shifted e).comp (u c) = c} :=
    ⟨fun _ => 0, fun c => by
      obtain ⟨i, rfl⟩ := (shifted e).comp_surjective c
      exact shifted_comp_eq e 0 i⟩
  have hu : Finset.univ.image u.1 = {0} :=
    Finset.image_const (Finset.univ_nonempty_iff.2 ⟨(shifted e).comp 0⟩) 0
  have hhat : ∀ c : ℤ × ℤ, Module.Free ℤ (hatGroup (shifted e) S u c) ∧
      Module.Finite ℤ (hatGroup (shifted e) S u c) ∧
        finrank ℤ (hatGroup (shifted e) S u c) = if c = 0 then 1 else 0 := fun c => by
    obtain ⟨g⟩ := nonempty_hatGroup_shifted_addEquiv e S T₀ u c
    split_ifs with hc
    · subst hc
      obtain ⟨g'⟩ := unknotTwo_blockedHomology_hat ℤ T₀.sign
      have f : ℤ ≃ₗ[ℤ] hatGroup (shifted e) S u 0 := (g.toIntLinearEquiv.trans g').symm
      exact ⟨Module.Free.of_equiv f, Module.Finite.equiv f, by rw [← f.finrank_eq, finrank_self]⟩
    · have := unknotTwo_blockedHomology_hat_subsingleton ℤ T₀.sign c.1 (fun _ => (c.2 : ℚ))
        fun h => hc (Prod.ext (Prod.ext_iff.1 h).1
          (Int.cast_eq_zero.1 (congrFun (Prod.ext_iff.1 h).2 (unknotTwo.comp 0))))
      have := g.injective.subsingleton
      exact ⟨inferInstance, inferInstance, finrank_zero_of_subsingleton⟩
  obtain ⟨g⟩ := nonempty_tildeGroup_addEquiv_pi (shifted e) S u b
  have h1 := fun c => (hhat c).1
  have h2 := fun c => (hhat c).2.1
  have f : tildeGroup (shifted e) S b ≃ₗ[ℤ]
      (∀ T : {T : Finset (Fin (m + 2)) // T ⊆ (Finset.univ.image u.1)ᶜ},
        hatGroup (shifted e) S u (b + ((T.1.card : ℤ), (T.1.card : ℤ)))) := g.toIntLinearEquiv
  refine ⟨Module.Free.of_equiv' (Module.Free.pi ℤ _) f.symm,
    @Module.Finite.equiv _ _ _ _ _ _ _ _ Module.Finite.pi f.symm, ?_⟩
  rw [f.finrank_eq]
  refine (finrank_pi_fintype ℤ).trans ?_
  simp only [(hhat _).2.2]
  rw [Finset.card_filter]
  exact (Finset.sum_subtype _ (p := fun T => T ⊆ (Finset.univ.image u.1)ᶜ)
    (fun T => by rw [Finset.mem_powerset, hu])
    fun T => if b + ((T.card : ℤ), (T.card : ℤ)) = 0 then 1 else 0).symm

section Alexander

variable {n : ℕ} (G : Diagram n) (σ : EmptyRectB n → ℤˣ) (x : Perm (Fin n))

open Classical in
/-- The rectangles without a decoration keep the Alexander grading. -/
theorem avoidingBoundary_markCells_mem : avoidingBoundary ℤ σ G.markCells (single x 1) ∈
    supported ℤ ℤ {y | G.totalAlexander y = G.totalAlexander x} := by
  rw [avoidingBoundary_single]
  refine Submodule.sum_mem _ fun r hr => single_mem_supported ℤ _ ?_
  obtain ⟨rfl, h⟩ := (Finset.mem_filter.1 hr).2
  refine Int.cast_injective (α := ℚ) ?_
  rw [G.totalAlexander_cast, G.totalAlexander_cast, (G.containsMarks_markCells.grading_tgt r h).2]

/-- The other rectangles without an `O` lower the Alexander grading. -/
theorem avoidingBoundary_sub_mem :
    (avoidingBoundary ℤ σ (oCells G) - avoidingBoundary ℤ σ G.markCells) (single x 1) ∈
      supported ℤ ℤ {y | G.totalAlexander y < G.totalAlexander x} := by
  classical
  rw [LinearMap.sub_apply, avoidingBoundary, avoidingBoundary, linearCombination_single, one_smul,
    linearCombination_single, one_smul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun r hr => ?_
  obtain rfl := (Finset.mem_filter.1 hr).2
  by_cases hO : r.rect.Avoids (oCells G)
  · by_cases hX : r.rect.Avoids G.markCells
    · rw [if_pos hO, if_pos hX, sub_self]
      exact Submodule.zero_mem _
    · rw [if_pos hO, if_neg hX, sub_zero]
      refine single_mem_supported ℤ _
        (show G.totalAlexander r.tgt < G.totalAlexander r.src from sub_pos.1 ?_)
      rw [FloerAnalysis.Grid.totalAlexander_src_sub_tgt]
      simp only [(avoids_oCells G).1 hO, sub_zero]
      refine (Finset.sum_nonneg fun i _ => r.rect.chain_nonneg _).lt_of_ne fun h0 => hX ?_
      rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun i _ => r.rect.chain_nonneg _] at h0
      rintro ⟨i, l⟩ (h | h)
      · obtain rfl : G.X i = l := h
        exact h0 i (Finset.mem_univ i)
      · exact hO _ h
  · rw [if_neg hO, if_neg fun h => hO fun p hp => h p (Or.inr hp), sub_self]
    exact Submodule.zero_mem _

variable {G σ} in
open Classical in
/-- The rectangles without an `O` lower the Maslov grading by one. -/
theorem avoidingBoundary_oCells_mem {d : ℤ} {v : Perm (Fin n) →₀ ℤ}
    (hv : v ∈ supported ℤ ℤ {x | G.maslov x = d + 1}) :
    avoidingBoundary ℤ σ (oCells G) v ∈ supported ℤ ℤ {x | G.maslov x = d} := by
  refine map_mem_of_single_mem _ _ _ (fun x (hx : G.maslov x = d + 1) => ?_) hv
  rw [avoidingBoundary_single]
  refine Submodule.sum_mem _ fun r hr => single_mem_supported ℤ _ ?_
  obtain ⟨rfl, h⟩ := (Finset.mem_filter.1 hr).2
  have h1 := G.maslov_src r
  rw [Finset.sum_eq_zero fun i _ => (avoids_oCells G).1 h i] at h1
  show G.maslov r.tgt = d
  omega

end Alexander

/-- The number of sets of `-d` columns without the first one, on a diagram with `m + 2` columns. -/
def freeRank (m : ℕ) (d : ℤ) : ℕ :=
  (({0}ᶜ : Finset (Fin (m + 2))).powerset.filter fun T => d + (T.card : ℤ) = 0).card

/-- There is one empty set of columns. -/
theorem freeRank_zero_pos (m : ℕ) : 0 < freeRank m 0 :=
  Finset.card_pos.2 ⟨∅, by simp⟩

/-- No set has a negative number of columns. -/
theorem freeRank_eq_zero {d : ℤ} (hd : 0 < d) : freeRank m d = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun T _ h => by omega)

/-- There are `2 ^ (m + 1)` sets of columns. -/
theorem sum_freeRank_le (m : ℕ) (s : Finset ℤ) : ∑ d ∈ s, freeRank m d ≤ 2 ^ (m + 1) := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter ({0}ᶜ : Finset (Fin (m + 2))).powerset s
    fun T => -(T.card : ℤ)
  simp only [neg_eq_iff_add_eq_zero, add_comm] at h
  refine (h.le.trans (Finset.card_filter_le _ _)).trans ?_
  rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  rfl

/-- **The degrees of the rectangles without an `O`.**  The rank of the homology of the rectangles of
a diagram that contain no `O` is in Maslov grading `d` at most the number of sets of `-d` columns
without the first one. -/
theorem finrank_oCells_le (G : Diagram (m + 2)) (S : SignAssignment (m + 2)) (d : ℤ) :
    finrank ℤ (supportedHomology (avoidingBoundary ℤ S.sign (oCells G)) {x | G.maslov x = d}
      {x | G.maslov x = d + 1}) ≤ freeRank m d := by
  let H := shifted G.O
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ x, B ≤ H.totalAlexander x :=
    ⟨Finset.univ.inf' Finset.univ_nonempty H.totalAlexander, fun x =>
      Finset.inf'_le _ (Finset.mem_univ x)⟩
  refine (finrank_supportedHomology_le (D₀ := avoidingBoundary ℤ S.sign H.markCells)
    (h := fun x => (H.totalAlexander x - B).toNat) (s := {x | G.maslov x = d})
    (fun x => supported_mono (fun y hy => ?_) (avoidingBoundary_markCells_mem H S.sign x))
    (fun x => supported_mono (fun y hy => ?_) (avoidingBoundary_sub_mem H S.sign x))
    (avoidingBoundary_avoidingBoundary ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩
      (S.isSignFunction ℤ) fun _ => rfl) fun v hv =>
        avoidingBoundary_oCells_mem hv).trans ?_
  · show (H.totalAlexander y - B).toNat = (H.totalAlexander x - B).toNat
    rw [show H.totalAlexander y = H.totalAlexander x from hy]
  · show (H.totalAlexander y - B).toNat < (H.totalAlexander x - B).toNat
    have := hB y
    have : H.totalAlexander y < H.totalAlexander x := hy
    omega
  · have key : ∀ P Q : ℤ → Set (Perm (Fin (m + 2))),
        (∀ a, P a = {x | x ∈ {x | G.maslov x = d} ∧ H.totalAlexander x = id a}) →
        (∀ a, Q a = {x | x ∈ {x | G.maslov x = d + 1} ∧ H.totalAlexander x = id a}) →
        Nonempty ((⨁ a, supportedHomology (avoidingBoundary ℤ S.sign H.markCells) (P a) (Q a)) ≃+
          supportedHomology (avoidingBoundary ℤ S.sign H.markCells) {x | G.maslov x = d}
            {x | G.maslov x = d + 1}) := fun P Q hP hQ => by
      obtain rfl := funext hP
      obtain rfl := funext hQ
      exact nonempty_directSum_supportedHomology_addEquiv (avoidingBoundary_markCells_mem H S.sign)
        Function.injective_id (fun x _ => ⟨_, rfl⟩) _
    obtain ⟨g⟩ := key (fun a => {x | (H.maslov x, H.totalAlexander x) = (d, a)})
      (fun a => {x | (H.maslov x, H.totalAlexander x) = (d, a) + (1, 0)})
      (fun a => Set.ext fun x => Prod.mk_inj)
      (fun a => Set.ext fun x => by simp [H, Prod.ext_iff, shifted, maslov])
    have h0 : ∀ a, a ≠ d → Subsingleton (tildeGroup H S (d, a)) := fun a ha => by
      obtain ⟨h1, h2, h3⟩ := finrank_tildeGroup_shifted G.O S (d, a)
      refine (finrank_zero_iff (R := ℤ)).1 (h3.trans (Finset.card_eq_zero.2 ?_))
      refine Finset.filter_eq_empty_iff.2 fun T _ h => ha ?_
      have h4 : d + (T.card : ℤ) = 0 := congrArg Prod.fst h
      have h5 : a + (T.card : ℤ) = 0 := congrArg Prod.snd h
      omega
    have := fun a => (finrank_tildeGroup_shifted G.O S (d, a)).2.1
    rw [← (AddEquiv.toIntLinearEquiv (M := ⨁ a, tildeGroup H S (d, a)) g).finrank_eq,
      finrank_directSum_of_subsingleton _ {d} fun a ha => h0 a (Finset.notMem_singleton.1 ha),
      Finset.sum_singleton, (finrank_tildeGroup_shifted G.O S (d, d)).2.2]
    refine Finset.card_le_card fun T hT => ?_
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, congrArg Prod.fst hT.2⟩

end ComparisonTheorems.HatHomology

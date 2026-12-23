import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.Cylinder

/-!
# The mapping cylinder of a pair and the cylinder over the subspace

Let `(X, Y)` be a pair. We remove the second quarter from the cylinder over `Y` in the mapping
cylinder of `Y → X`. By excision the classes of the mapping cylinder relative to the rest are
classes of the cylinder over `Y` relative to its ends.

## Main results

* `ComplementaryLemmas.MapsOfTheories.injective_toGap`: these classes are determined by their restriction
  to the cylinder over `Y`.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.MapsOfTheories

section Pairs

variable {P Q : TopPair.{u}}

/-- The map of pairs given by a map of spaces that respects the subspaces. -/
noncomputable def pairHom (f : P.fst ⟶ Q.fst) (h : ∀ y, f (P.map y) ∈ Set.range Q.map) : P ⟶ Q :=
  TopPair.ofHom f (TopCat.ofHom ⟨fun y => (h y).choose, Q.isEmbedding_map.continuous_iff.2 <|
    (f.hom.comp P.map.hom).continuous.congr fun y => (h y).choose_spec.symm⟩) (by
      ext y
      exact (h y).choose_spec)

/-- Maps of pairs are determined by the maps of the spaces. -/
theorem pairHom_ext {f g : P ⟶ Q} (h : Hom.fst f = Hom.fst g) : f = g := by
  ext y
  · refine Q.isEmbedding_map.injective ((Hom.w_apply f y).trans (.trans ?_ (Hom.w_apply g y).symm))
    exact congrArg (fun q => q (P.map y)) h
  · exact congrArg (fun q => q y) h

/-- A homotopy of maps of spaces that respects the subspaces is a homotopy of maps of pairs. -/
theorem homotopic_of_mem_range {f g : P ⟶ Q} (H : (Hom.fst f).hom.Homotopy (Hom.fst g).hom)
    (h : ∀ t y, H (t, P.map y) ∈ Set.range Q.map) : TopPair.Homotopic f g := by
  have hs (t y) := (h t y).choose_spec
  refine ⟨H, ⟨⟨fun q => (h q.1 q.2).choose, Q.isEmbedding_map.continuous_iff.2 <|
    (show Continuous fun q : I × P.snd => H (q.1, P.map q.2) by fun_prop).congr fun q =>
      (hs q.1 q.2).symm⟩, fun y => ?_, fun y => ?_⟩, ?_⟩
  · exact Q.isEmbedding_map.injective ((hs 0 y).trans ((H.map_zero_left _).trans
      (Hom.w_apply f y).symm))
  · exact Q.isEmbedding_map.injective ((hs 1 y).trans ((H.map_one_left _).trans
      (Hom.w_apply g y).symm))
  · ext q
    exact (hs _ _).symm

end Pairs

/-- The first quarter of the interval. -/
noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

theorem quarter_lt_half : quarter < half := by
  change (1 / 4 : ℝ) < 1 / 2
  norm_num

/-- The interval as the second quarter. -/
noncomputable def ramp : C(I, I) :=
  ⟨fun u => ⟨(1 + u) / 4, by linarith [u.2.1], by linarith [u.2.2]⟩, by fun_prop⟩

/-- The retraction to the second quarter. -/
noncomputable def clamp : C(I, I) :=
  ⟨fun r => Set.projIcc 0 1 zero_le_one (4 * r - 1), by fun_prop⟩

theorem ramp_clamp (r : I) : ramp (clamp r) = max (min r half) quarter := by
  refine Subtype.ext ?_
  change (1 + max (0 : ℝ) (min 1 (4 * r - 1))) / 4 = max (min (r : ℝ) (1 / 2)) (1 / 4)
  rcases le_total (r : ℝ) (1 / 4) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right h]
    norm_num
  · rcases le_total (r : ℝ) (1 / 2) with h' | h'
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left h', max_eq_left h]
      ring
    · rw [min_eq_left (by linarith), min_eq_right h', max_eq_right zero_le_one,
        max_eq_left (by norm_num)]
      norm_num

theorem ramp_ends (b : Bool) : ramp (ends b) = if b then half else quarter := by
  refine Subtype.ext ?_
  cases b
  · change (1 + (0 : ℝ)) / 4 = 1 / 4
    norm_num
  · change (1 + (1 : ℝ)) / 4 = 1 / 2
    norm_num

theorem clamp_eq_ends {r : I} (h : r ≤ quarter ∨ half ≤ r) :
    clamp r = ends (decide (half ≤ r)) := by
  obtain h | h := h
  · rw [decide_eq_false (h.trans_lt quarter_lt_half).not_ge]
    exact Set.projIcc_of_le_left zero_le_one (by linarith [show (r : ℝ) ≤ 1 / 4 from h])
  · rw [decide_eq_true h]
    exact Set.projIcc_of_right_le zero_le_one (by linarith [show (1 / 2 : ℝ) ≤ r from h])

variable (P : TopPair.{u})

/-- The complement of the second copy, without the second quarter of the cylinder. -/
def gap : Set (lowerPair P).fst := {q | q.1.1.2 ≤ quarter ∨ half ≤ q.1.1.2}

/-- The first copy. -/
def bottom : Set (lowerPair P).fst := {q | q.1.1.2 = 0}

/-- The condition of excision. -/
theorem closure_bottom_subset : closure (bottom P) ⊆ interior (gap P) := by
  have h : Continuous fun q : (lowerPair P).fst => q.1.1.2 := by fun_prop
  have hc : IsClosed (bottom P) := isClosed_eq h continuous_const
  rw [hc.closure_eq]
  exact fun q hq => interior_maximal (fun _ h => .inl (le_of_lt h)) (isOpen_lt h continuous_const)
    (Eq.trans_lt hq (show (0 : ℝ) < 1 / 4 by norm_num))

/-- The cylinder over the subspace in the second quarter. -/
noncomputable def toGap : cylinder P.snd ⟶ ofSubset (gap P) :=
  pairHom (TopCat.ofHom ⟨fun q => ⟨⟨(P.map q.1, ramp q.2), .inr (.inr ⟨q.1, rfl⟩)⟩, ne_of_lt
    (show (1 + (q.2 : ℝ)) / 4 < 1 by linarith [q.2.2.2])⟩, by fun_prop⟩) fun ⟨y, b⟩ =>
      ⟨⟨_, by
        change ramp (ends b) ≤ quarter ∨ half ≤ ramp (ends b)
        rw [ramp_ends]
        cases b
        exacts [.inl le_rfl, .inr le_rfl]⟩, rfl⟩

/-- Outside the two copies the points lie over the subspace. -/
theorem mem_range_of_notMem_bottom (q : (complPair (gap P) (bottom P)).fst) :
    q.1.1.1.1 ∈ Set.range P.map := by
  obtain h | h | h := q.1.1.2
  exacts [absurd h q.2, absurd h q.1.2, h]

/-- The part of the cylinder outside the two copies retracts to the second quarter. -/
noncomputable def ofGap : complPair (gap P) (bottom P) ⟶ cylinder P.snd :=
  pairHom (TopCat.ofHom ⟨fun q => ((mem_range_of_notMem_bottom P q).choose, clamp q.1.1.1.2),
    (P.isEmbedding_map.continuous_iff.2 <| (show Continuous fun q :
      (complPair (gap P) (bottom P)).fst => q.1.1.1.1 by fun_prop).congr fun q =>
        (mem_range_of_notMem_bottom P q).choose_spec.symm).prodMk (by fun_prop)⟩) fun q =>
          ⟨(_, decide (half ≤ q.1.1.1.1.2)), Prod.ext rfl (clamp_eq_ends q.2).symm⟩

/-- A class of the gap is determined by its restriction to the cylinder over the subspace. -/
theorem injective_toGap (F : CohomologyTheory.{u}) (n : ℤ) :
    Function.Injective ((F.A n).map (toGap P).op).hom := by
  have hF := F.excision n _ (gap P) (bottom P) (closure_bottom_subset P)
  have hh : TopPair.Homotopic (ofGap P ≫ toGap P) (excisionMap _ (gap P) (bottom P)) := by
    refine homotopic_of_mem_range ⟨⟨fun q => ⟨⟨(q.2.1.1.1.1, max (min q.2.1.1.1.2 (max half q.1))
      (min quarter (σ q.1))), .inr (.inr (mem_range_of_notMem_bottom P q.2))⟩, ?_⟩, ?_⟩,
        fun q => ?_, fun q => ?_⟩ fun t y => ⟨⟨_, ?_⟩, rfl⟩
    · exact ne_of_lt (max_lt ((min_le_left _ _).trans_lt (lt_of_le_of_ne le_one' q.2.1.2))
        ((min_le_left _ _).trans_lt (quarter_lt_half.trans half_lt_one)))
    · fun_prop
    · refine Subtype.ext (Subtype.ext (Prod.ext
        (mem_range_of_notMem_bottom P q).choose_spec.symm (Eq.trans ?_ (ramp_clamp _).symm)))
      change max (min _ (max half 0)) (min quarter (σ 0)) = _
      rw [max_eq_left nonneg', symm_zero, min_eq_left le_one']
    · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
      change max (min _ (max half 1)) (min quarter (σ 1)) = _
      rw [max_eq_right le_one', symm_one, min_eq_right nonneg', min_eq_left le_one',
        max_eq_left nonneg']
      rfl
    · exact y.2.imp (fun h => max_le ((min_le_left _ _).trans h) (min_le_left _ _))
        fun h => le_max_of_le_left (le_min h (le_max_left _ _))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine (ConcreteCategory.bijective_of_isIso ((F.A n).map
    (excisionMap _ (gap P) (bottom P)).op)).1 (.trans ?_ (map_zero _).symm)
  rw [← F.homotopy n hh]
  exact (map_map_comp F n (ofGap P) (toGap P) v).symm.trans ((congrArg _ hv).trans (map_zero _))

end ComplementaryLemmas.MapsOfTheories

import Canon.Lemmas.Coxeter.ArtinKPiOne.FCType
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Cells
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Triangle
import Canon.Lemmas.Topology.StrataWeights

/-!
# The three strata of the covering space in two-dimensional type

When every finite parabolic subgroup has rank at most two, the covering space over the interior of
the Tits cone is covered by three ranks of pieces: one for each element of the Artin group, one for
each coset of the group of an index and one for each cell. Pieces of one positive rank meet only in
pieces of lower rank.

* `CoxeterMatrix.tubeCoset`: the piece of a coset.
* `CoxeterMatrix.tubeStrata`: the cover.
-/

open Set

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- A coset of the Artin group of one index: a line. -/
def ArtinLine : Type _ := Σ s : B, M.BraidGroup ⧸ (M.restrictBraidHom {s}).range

/-- The piece of a coset: its elements over the points that vanish only in `T`. -/
def tubeCoset (T : Set B) (c : M.BraidGroup ⧸ (M.restrictBraidHom T).range) : Set M.TubeCover :=
  {e | (e.deck : M.BraidGroup ⧸ (M.restrictBraidHom T).range) = c ∧ zeroSet e.base.1.1 ⊆ T}

/-- The cosets of the empty set are points. -/
theorem range_restrictBraidHom_empty : (M.restrictBraidHom (∅ : Set B)).range = ⊥ := by
  rw [range_restrictBraidHom, image_empty, Subgroup.closure_empty]

/-- A larger set has larger cosets. -/
theorem mk_eq_mk_of_subset {T T' : Set B} (h : T ⊆ T') {g g' : M.BraidGroup}
    (hg : (g : M.BraidGroup ⧸ (M.restrictBraidHom T).range) = g') :
    (g : M.BraidGroup ⧸ (M.restrictBraidHom T').range) = g' :=
  QuotientGroup.eq.2 (M.range_restrictBraidHom_mono h (QuotientGroup.eq.1 hg))

/-- A line has the same cosets as the powers of its generator. -/
theorem mk_line_eq_iff {s : B} {g g' : M.BraidGroup} :
    (g : M.BraidGroup ⧸ (M.restrictBraidHom {s}).range) = g' ↔
      ∃ k : ℤ, g' = g * M.braidGenerator s ^ k := by
  rw [QuotientGroup.eq, range_restrictBraidHom, image_singleton, ← Subgroup.zpowers_eq_closure,
    Subgroup.mem_zpowers_iff]
  exact exists_congr fun k => eq_inv_mul_iff_mul_eq.trans eq_comm

variable [Fintype B] [DecidableEq B]

/-- The pieces are open. -/
theorem isOpen_tubeCoset (T : Set B) (c : M.BraidGroup ⧸ (M.restrictBraidHom T).range) :
    IsOpen (M.tubeCoset T c) := by
  classical
  induction c using QuotientGroup.induction_on with | _ g => ?_
  convert (M.isOpen_tubePiece T).preimage (continuous_const_smul g⁻¹) using 1
  ext e
  simp only [tubeCoset, tubePiece, mem_preimage, mem_ofPred_eq, tubeCover_smul, QuotientGroup.eq]
  exact and_congr_left fun _ =>
    ⟨fun h => by simpa using (M.restrictBraidHom T).range.inv_mem h,
      fun h => by simpa using (M.restrictBraidHom T).range.inv_mem h⟩

/-- The pieces of finite parabolic subgroups are compactly null. -/
theorem isCompactlyNull_tubeCoset (T : Set B)
    (hT : Finite (M.toCoxeterSystem.parabolicSubgroup T))
    (c : M.BraidGroup ⧸ (M.restrictBraidHom T).range) : IsCompactlyNull (M.tubeCoset T c) := by
  classical
  induction c using QuotientGroup.induction_on with | _ g => ?_
  have := (M.finite_parabolicSubgroup_iff T).1 hT
  convert M.isCompactlyNull_smul_tubePiece T (M.restrictBraidHom_injective T)
    (M.restrict T).isCompactlyNull_tubeCover_of_finite g using 1
  ext e
  simp only [tubeCoset, mem_ofPred_eq, QuotientGroup.eq]
  exact and_congr_left fun _ =>
    ⟨fun h => by simpa using (M.restrictBraidHom T).range.inv_mem h,
      fun h => by simpa using (M.restrictBraidHom T).range.inv_mem h⟩

omit [Fintype B] [DecidableEq B] in
/-- The parabolic subgroup of the empty set is finite. -/
theorem finite_parabolicSubgroup_empty :
    Finite (M.toCoxeterSystem.parabolicSubgroup (∅ : Set B)) := by
  rw [CoxeterSystem.parabolicSubgroup, image_empty, Subgroup.closure_empty]
  infer_instance

variable {M}

/-- **The cover in three strata.** -/
noncomputable def tubeStrata (hM : M.IsTwoDimensional) :
    StrataCover M.TubeCover M.BraidGroup M.ArtinLine M.ArtinCell where
  V₀ g := M.tubeCoset ∅ g
  V₁ L := M.tubeCoset {L.1} L.2
  V₂ c := M.tubeCoset c.1.1 c.2
  r₀₁ g L := (g : M.BraidGroup ⧸ (M.restrictBraidHom {L.1}).range) = L.2
  r₀₂ g c := (g : M.BraidGroup ⧸ (M.restrictBraidHom c.1.1).range) = c.2
  r₁₂ L c := L.1 ∈ c.1.1 ∧ ∀ g : M.BraidGroup,
    (g : M.BraidGroup ⧸ (M.restrictBraidHom {L.1}).range) = L.2 →
      (g : M.BraidGroup ⧸ (M.restrictBraidHom c.1.1).range) = c.2
  isOpen₀ g := M.isOpen_tubeCoset ∅ g
  isOpen₁ L := M.isOpen_tubeCoset _ L.2
  isOpen₂ c := M.isOpen_tubeCoset _ c.2
  null₀ g := M.isCompactlyNull_tubeCoset ∅ M.finite_parabolicSubgroup_empty g
  null₁ L := M.isCompactlyNull_tubeCoset _
    (by
      rw [← Set.pair_eq_singleton L.1]
      exact M.finite_parabolicSubgroup_pair (by simp)) L.2
  null₂ c := M.isCompactlyNull_tubeCoset _
    (by
      obtain ⟨s, t, -, h0, hP⟩ := c.1.2
      rw [hP]
      exact M.finite_parabolicSubgroup_pair h0) c.2
  cover e := by
    have hfin := e.base.2.2
    have h2 := hM.ncard_le_two hfin
    interval_cases hn : (zeroSet e.base.1.1).ncard
    · exact .inl ⟨e.deck, rfl, ((ncard_eq_zero (toFinite _)).1 hn).le⟩
    · obtain ⟨s, hs⟩ := ncard_eq_one.1 hn
      exact .inr (.inl ⟨⟨s, e.deck⟩, rfl, hs.le⟩)
    · obtain ⟨s, t, hne, hst⟩ := ncard_eq_two.1 hn
      exact .inr (.inr ⟨⟨⟨{s, t}, s, t, hne,
        M.entry_ne_zero_of_finite hfin (by simp [hst]) (by simp [hst]), rfl⟩, e.deck⟩, rfl, hst.le⟩)
  disjoint₀ g g' e h h' := by
    have := h.1.symm.trans h'.1
    rw [QuotientGroup.eq, range_restrictBraidHom_empty, Subgroup.mem_bot] at this
    exact inv_mul_eq_one.1 this
  meet₁ := by
    rintro ⟨s, q⟩ ⟨s', q'⟩ e ⟨h, hz⟩ ⟨h', hz'⟩ hne
    refine ⟨e.deck, rfl, fun x hx => hne ?_⟩
    obtain rfl : s = s' := (hz hx).symm.trans (hz' hx)
    exact congrArg (Sigma.mk s) (h.symm.trans h')
  meet₂ := by
    rintro ⟨P, q⟩ ⟨P', q'⟩ e ⟨h, hz⟩ ⟨h', hz'⟩ hne
    by_cases hP : P = P'
    · subst hP
      exact absurd (congrArg (Sigma.mk P) (h.symm.trans h')) hne
    obtain hn | ⟨x, hx⟩ := (zeroSet e.base.1.1).eq_empty_or_nonempty
    · exact .inl ⟨e.deck, rfl, hn.le⟩
    refine .inr ⟨⟨x, e.deck⟩, rfl, fun y hy => ?_⟩
    by_contra hyx
    exact hP (Subtype.ext ((M.pairOrder_eq P hyx (hz hy) (hz hx)).2.trans
      (M.pairOrder_eq P' hyx (hz' hy) (hz' hx)).2.symm))
  mem₀₁ g L e hg hL :=
    (M.mk_eq_mk_of_subset (empty_subset _) hg.1.symm).trans hL.1
  mem₀₂ g c e hg hc :=
    (M.mk_eq_mk_of_subset (empty_subset _) hg.1.symm).trans hc.1
  mem₁₂ := by
    rintro ⟨s, q⟩ c e ⟨h, hz⟩ ⟨hc, hcz⟩ hno
    obtain hn | ⟨x, hx⟩ := (zeroSet e.base.1.1).eq_empty_or_nonempty
    · exact absurd ⟨rfl, hn.le⟩ (hno e.deck)
    obtain rfl : x = s := hz hx
    exact ⟨hcz hx, fun g hg =>
      (M.mk_eq_mk_of_subset (singleton_subset_iff.2 (hcz hx)) (hg.trans h.symm)).trans hc⟩
  subset₀₁ g L hr e he :=
    ⟨(M.mk_eq_mk_of_subset (empty_subset _) he.1).trans hr, he.2.trans (empty_subset _)⟩
  subset₀₂ g c hr e he :=
    ⟨(M.mk_eq_mk_of_subset (empty_subset _) he.1).trans hr, he.2.trans (empty_subset _)⟩
  subset₁₂ L c hr e he := ⟨hr.2 _ he.1, he.2.trans (singleton_subset_iff.2 hr.1)⟩

end CoxeterMatrix

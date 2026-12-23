/-
The middle level and the sections of a double band.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleBand.Exists
import Mathlib.Topology.Homotopy.Lifting

/-!
# The middle level and the sections of a double band

The covering by the sides of a double band over a compact subset is a covering with two sheets.
Its middle level is a bicollared copy of the space of sides, homotopic to the covering in the
ambient space. A section of the covering makes the two halves of the band a band over the subset
itself, and there is one as soon as the subset is connected and the space of sides is not.

## Main definitions

* `Canon.DoubleBand.middle`, `Canon.DoubleBand.middleBand`: the middle level and its band
* `Canon.DoubleBand.signedBand`: the band given by a section

## Main results

* `Canon.DoubleBand.isOpenEmbedding_middleBand`, `Canon.DoubleBand.isOpenEmbedding_signedBand`
* `Canon.DoubleBand.exists_section`
* `Canon.DoubleBand.injective_pathQuotient_middleProj`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon.DoubleBand

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : Set M} {E : Type u} [TopologicalSpace E]
  [CompactSpace E] [T2Space E]
  (D : DoubleBand S E)

omit [CompactSpace E] [T2Space E] [T2Space M] in
theorem map_injOn {e e' : E} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : D.map (e, t) = D.map (e', t')) : e = e' ∧ t = t' := by
  have := congrArg Subtype.val (D.isOpenEmbedding_map.injective
    (a₁ := ⟨(e, t), mem_univ _, ht⟩) (a₂ := ⟨(e', t'), mem_univ _, ht'⟩) h)
  exact Prod.ext_iff.1 this

/-- The covering by the sides is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap D.proj := by
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (D.proj.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun u _ => ?_)
      fun e _ => D.isLocalHomeomorph_proj e)
  obtain ⟨e, rfl⟩ := D.surjective_proj u
  exact (Set.toFinite {e, D.flip e}).subset fun e' he' => D.eq_or_flip he'

omit [CompactSpace E] [T2Space E] [T2Space M] in
/-- The covering by the sides has two sheets. -/
theorem natCard_fibre (u : S) : Nat.card (D.proj ⁻¹' {u}) = 2 := by
  obtain ⟨e, rfl⟩ := D.surjective_proj u
  have : D.proj ⁻¹' {D.proj e} = {e, D.flip e} := Subset.antisymm
    (fun e' he' => D.eq_or_flip he') (by
      rintro _ (rfl | rfl)
      exacts [rfl, D.proj_flip e])
  rw [this, Nat.card_coe_set_eq, ncard_pair (D.flip_ne e).symm]

/-- The middle level. -/
def middle (e : E) : M := D.map (e, 1 / 2)

omit [CompactSpace E] [T2Space E] [T2Space M] in
theorem continuous_middle : Continuous D.middle :=
  D.continuousOn_map.comp_continuous (f := fun e => (e, (1 / 2 : ℝ))) (by fun_prop)
    fun e => ⟨mem_univ _, by norm_num, by norm_num⟩

omit [CompactSpace E] [T2Space E] [T2Space M] in
theorem injective_middle : Function.Injective D.middle := fun _ _ h =>
  (D.map_injOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h).1

/-- The middle level is a copy of the space of sides. -/
def middleHomeomorph : E ≃ₜ range D.middle :=
  (D.continuous_middle.isClosedEmbedding D.injective_middle).isEmbedding.toHomeomorph

omit [T2Space E] in
theorem coe_middleHomeomorph (e : E) :
    (D.middleHomeomorph e : M) = D.map (e, 1 / 2) := rfl

/-- The band about the middle level. -/
def middleBand (q : range D.middle × Ioo (-1 : ℝ) 1) : M :=
  D.map (D.middleHomeomorph.symm q.1, (1 + (q.2 : ℝ)) / 2)

omit [T2Space E] in
theorem isOpenEmbedding_middleBand : IsOpenEmbedding D.middleBand := by
  let φ : range D.middle × Ioo (-1 : ℝ) 1 ≃ₜ ↥((univ : Set E) ×ˢ Ioo (0 : ℝ) 1) :=
    { toFun := fun q => ⟨(D.middleHomeomorph.symm q.1, (1 + (q.2 : ℝ)) / 2), mem_univ _,
        by linarith [q.2.2.1], by linarith [q.2.2.2]⟩
      invFun := fun p => (D.middleHomeomorph p.1.1, ⟨2 * p.1.2 - 1, by linarith [p.2.2.1],
        by linarith [p.2.2.2]⟩)
      left_inv := fun q => Prod.ext (D.middleHomeomorph.apply_symm_apply _)
        (Subtype.ext (by show 2 * ((1 + (q.2 : ℝ)) / 2) - 1 = _; ring))
      right_inv := fun p => Subtype.ext (Prod.ext (D.middleHomeomorph.symm_apply_apply _)
        (by show (1 + (2 * p.1.2 - 1)) / 2 = _; ring))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact D.isOpenEmbedding_map.comp φ.isOpenEmbedding

omit [T2Space E] in
theorem middleBand_zero (d : range D.middle) :
    D.middleBand (d, ⟨0, by norm_num, by norm_num⟩) = d := by
  show D.map (D.middleHomeomorph.symm d, (1 + 0) / 2) = d
  rw [add_zero, ← D.coe_middleHomeomorph, Homeomorph.apply_symm_apply]

/-- The projection of the middle level to the subset. -/
def middleProj : C(range D.middle, S) :=
  D.proj.comp ⟨D.middleHomeomorph.symm, D.middleHomeomorph.symm.continuous⟩

/-- The middle level slides along the band to the subset. -/
def middleHomotopy : ContinuousMap.Homotopy
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).comp D.middleProj)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(range D.middle, M)) where
  toFun p := D.map (D.middleHomeomorph.symm p.2, (p.1 : ℝ) / 2)
  continuous_toFun := D.continuousOn_map.comp_continuous
    (f := fun p : I × range D.middle => (D.middleHomeomorph.symm p.2, (p.1 : ℝ) / 2)) (by fun_prop)
    fun p => ⟨mem_univ _, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  map_zero_left d := by simp [middleProj, D.map_zero]
  map_one_left d := by
    show D.map (D.middleHomeomorph.symm d, ((1 : I) : ℝ) / 2) = d
    rw [Icc.coe_one, ← D.coe_middleHomeomorph, Homeomorph.apply_symm_apply]

/-- The projection of the middle level is injective on homotopy classes of paths. -/
theorem injective_pathQuotient_middleProj (d₁ d₂ : range D.middle) :
    Function.Injective fun γ : Path.Homotopic.Quotient d₁ d₂ => γ.map D.middleProj :=
  fun a b hab => by
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  induction b using Path.Homotopic.Quotient.ind with | mk δ =>
  set eD := D.middleHomeomorph
  have h1 : ((γ.map eD.symm.continuous).map D.proj.continuous).Homotopic
      ((δ.map eD.symm.continuous).map D.proj.continuous) :=
    Path.Homotopic.Quotient.eq.1 hab
  have h2 : (γ.map eD.symm.continuous).Homotopic (δ.map eD.symm.continuous) :=
    Path.Homotopic.Quotient.eq.1 (D.isCoveringMap_proj.injective_path_homotopic_map _ _
      (a₁ := .mk _) (a₂ := .mk _) (Path.Homotopic.Quotient.eq.2 h1))
  obtain ⟨H⟩ := h2.map ⟨eD, eD.continuous⟩
  exact Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => H q
    continuous_toFun := map_continuous H
    map_zero_left := fun s => (H.apply_zero s).trans (eD.apply_symm_apply _)
    map_one_left := fun s => (H.apply_one s).trans (eD.apply_symm_apply _)
    prop' := fun s u hu => (H.prop' s u hu).trans (eD.apply_symm_apply _) }⟩

omit [T2Space E] in
/-- A covering by the sides of a connected subset has a section if the space of sides is not
connected. -/
theorem exists_section [PreconnectedSpace S] (hE : ¬ PreconnectedSpace E) :
    ∃ sec : C(S, E), (∀ u, D.proj (sec u) = u) ∧ ∀ u v, D.flip (sec u) ≠ sec v := by
  classical
  obtain ⟨P, hP, hne, huniv⟩ : ∃ P : Set E, IsClopen P ∧ P.Nonempty ∧ P ≠ univ := by
    by_contra hh
    simp only [not_exists, not_and, ne_eq, not_not] at hh
    exact hE (preconnectedSpace_iff_clopen.2 fun P hP => (P.eq_empty_or_nonempty).imp id
      fun hne => hh P hP hne)
  have hsurj : ∀ Q : Set E, IsClopen Q → Q.Nonempty → D.proj '' Q = univ := fun Q hQ hQne =>
    IsClopen.eq_univ ⟨D.proj.continuous.isClosedMap _ hQ.1,
      D.isLocalHomeomorph_proj.isOpenMap _ hQ.2⟩ (hQne.image _)
  have hone : ∀ u, ∃! e, e ∈ P ∧ D.proj e = u := fun u => by
    obtain ⟨e, he, rfl⟩ := (hsurj P hP hne).superset (mem_univ u)
    obtain ⟨f, hf, hfe⟩ := (hsurj Pᶜ hP.compl (nonempty_compl.2 huniv)).superset
      (mem_univ (D.proj e))
    refine ⟨e, ⟨he, rfl⟩, fun e' he' => (D.eq_or_flip he'.2).resolve_right fun h' => ?_⟩
    rcases D.eq_or_flip hfe with h'' | h''
    · exact hf (h'' ▸ he)
    · exact hf (h''.trans h'.symm ▸ he'.1)
  choose sec hsec hsecu using hone
  have hsecc : Continuous sec := by
    refine continuous_def.2 fun V hV => ?_
    have : sec ⁻¹' V = D.proj '' (V ∩ P) := by
      ext u
      constructor
      · exact fun hu => ⟨sec u, ⟨hu, (hsec u).1⟩, (hsec u).2⟩
      · rintro ⟨e, ⟨heV, heP⟩, rfl⟩
        show sec (D.proj e) ∈ V
        rwa [← hsecu _ e ⟨heP, rfl⟩]
    rw [this]
    exact D.isLocalHomeomorph_proj.isOpenMap _ (hV.inter hP.2)
  refine ⟨⟨sec, hsecc⟩, fun u => (hsec u).2, fun u v huv => ?_⟩
  have hv : D.flip (sec u) ∈ P ∧ D.proj (D.flip (sec u)) = u :=
    ⟨huv.symm ▸ (hsec v).1, (D.proj_flip _).trans (hsec u).2⟩
  exact D.flip_ne (sec u) (hsecu u _ hv)

/-- The two halves of the band laid on the two sides of a section. -/
def signedBand (sec : C(S, E)) (q : S × Ioo (-1 : ℝ) 1) : M :=
  if 0 ≤ (q.2 : ℝ) then D.map (sec q.1, q.2) else D.map (D.flip (sec q.1), -q.2)

omit [CompactSpace E] [T2Space E] [T2Space M] in
theorem signedBand_zero {sec : C(S, E)} (hsec : ∀ u, D.proj (sec u) = u) (u : S)
    {t : Ioo (-1 : ℝ) 1} (ht : (t : ℝ) = 0) : D.signedBand sec (u, t) = u := by
  simp only [signedBand, ht, le_refl, if_true, D.map_zero, hsec]

omit [CompactSpace E] [T2Space E] in
theorem isOpenEmbedding_signedBand [CompactSpace S] {sec : C(S, E)}
    (hsec : ∀ u, D.proj (sec u) = u) (hflip : ∀ u v, D.flip (sec u) ≠ sec v) :
    IsOpenEmbedding (D.signedBand sec) := by
  set w := D.signedBand sec with hw
  have hwS : ∀ q : S × Ioo (-1 : ℝ) 1, w q ∈ S → (q.2 : ℝ) = 0 := fun q hq => by
    simp only [hw, signedBand] at hq
    by_cases hle : 0 ≤ (q.2 : ℝ)
    · rw [if_pos hle] at hq
      exact (D.mem_iff _ _ ⟨hle, q.2.2.2⟩).1 hq
    · rw [if_neg hle] at hq
      have := (D.mem_iff _ _ ⟨by linarith [not_le.1 hle], by linarith [q.2.2.1]⟩).1 hq
      linarith
  have hw0 : ∀ q : S × Ioo (-1 : ℝ) 1, (q.2 : ℝ) = 0 → w q = q.1 := fun q =>
    D.signedBand_zero hsec q.1
  have hmem : ∀ e, e ≠ sec (D.proj e) → sec (D.proj e) = D.flip e := fun e he =>
    (D.eq_or_flip (hsec (D.proj e))).resolve_left (Ne.symm he)
  have hwc : Continuous w := by
    refine continuous_if_le continuous_const (by fun_prop)
      (D.continuousOn_map.comp (f := fun q : S × Ioo (-1 : ℝ) 1 =>
        (sec q.1, (q.2 : ℝ))) (by fun_prop) fun q hq => ⟨mem_univ _, hq, q.2.2.2⟩)
      (D.continuousOn_map.comp (f := fun q : S × Ioo (-1 : ℝ) 1 =>
        (D.flip (sec q.1), -(q.2 : ℝ))) (by fun_prop) fun q hq => ⟨mem_univ _,
          neg_nonneg.2 hq, by linarith [q.2.2.1]⟩) fun q hq => ?_
    rw [← hq, neg_zero, D.map_zero, D.map_zero, D.proj_flip]
  have hwi : Function.Injective w := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ he
    by_cases h0 : (t : ℝ) = 0
    · have h1 := hw0 (u, t) h0
      have h0' : (t' : ℝ) = 0 := hwS (u', t') (by rw [← he, h1]; exact u.2)
      rw [h1, hw0 (u', t') h0'] at he
      exact Prod.ext (Subtype.ext he) (Subtype.ext (h0.trans h0'.symm))
    have h0' : (t' : ℝ) ≠ 0 := fun h' => h0 (hwS (u, t) (by
      rw [he, hw0 (u', t') h']; exact u'.2))
    simp only [hw, signedBand] at he
    rcases lt_or_gt_of_ne h0 with ht | ht <;> rcases lt_or_gt_of_ne h0' with ht' | ht'
    · rw [if_neg ht.not_ge, if_neg ht'.not_ge] at he
      obtain ⟨h1, h2⟩ := D.map_injOn ⟨by linarith, by linarith [t.2.1]⟩
        ⟨by linarith, by linarith [t'.2.1]⟩ he
      exact Prod.ext (((hsec u).symm.trans
        (congrArg D.proj (D.flip.injective h1))).trans (hsec u')) (Subtype.ext (neg_inj.1 h2))
    · rw [if_neg ht.not_ge, if_pos ht'.le] at he
      exact absurd (D.map_injOn ⟨by linarith, by linarith [t.2.1]⟩ ⟨ht', t'.2.2⟩ he).1 (hflip u u')
    · rw [if_pos ht.le, if_neg ht'.not_ge] at he
      exact absurd (D.map_injOn ⟨ht, t.2.2⟩ ⟨by linarith, by linarith [t'.2.1]⟩ he).1.symm
        (hflip u' u)
    · rw [if_pos ht.le, if_pos ht'.le] at he
      obtain ⟨h1, h2⟩ := D.map_injOn ⟨ht, t.2.2⟩ ⟨ht', t'.2.2⟩ he
      exact Prod.ext (((hsec u).symm.trans (congrArg D.proj h1)).trans (hsec u'))
        (Subtype.ext h2)
  have hwo : IsOpenMap w := by
    intro W hW
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨b, hqb, hb1⟩ := exists_between (abs_lt.2 q.2.2)
    have hb0 : 0 < b := (abs_nonneg _).trans_lt hqb
    let K₀ : Set (S × Ioo (-1 : ℝ) 1) := {p | |(p.2 : ℝ)| ≤ b}
    have hK₀ : IsCompact K₀ := by
      have : K₀ = univ ×ˢ (Subtype.val ⁻¹' Icc (-b) b) := by
        ext p
        simp [K₀, abs_le]
      rw [this]
      refine isCompact_univ.prod (IsEmbedding.subtypeVal.isCompact_iff.2 ?_)
      rw [image_preimage_eq_of_subset]
      · exact isCompact_Icc
      · rw [Subtype.range_coe]
        exact Icc_subset_Ioo (by linarith) hb1
    have hout : IsClosed (w '' (K₀ \ W)) := ((hK₀.diff hW).image hwc).isClosed
    refine mem_of_superset (((D.isOpen_image b ⟨hb0, hb1.le⟩).sdiff hout).mem_nhds
      ⟨?_, fun ⟨p, hp, he⟩ => hp.2 (hwi he ▸ hq)⟩) ?_
    · by_cases hle : 0 ≤ (q.2 : ℝ)
      · exact ⟨(sec q.1, q.2), ⟨mem_univ _, hle, (le_abs_self _).trans_lt hqb⟩,
          (if_pos hle).symm⟩
      · exact ⟨(D.flip (sec q.1), -q.2), ⟨mem_univ _, by linarith [not_le.1 hle],
          (neg_le_abs _).trans_lt hqb⟩, (if_neg hle).symm⟩
    rintro x ⟨⟨⟨e, s⟩, ⟨-, hs⟩, rfl⟩, hnot⟩
    obtain ⟨p, hpb, hpe⟩ : ∃ p ∈ K₀, w p = D.map (e, s) := by
      have hs1 : s < 1 := hs.2.trans hb1
      by_cases he : e = sec (D.proj e)
      · refine ⟨(D.proj e, ⟨s, by linarith [hs.1], hs1⟩), by
          show |s| ≤ b
          rw [abs_of_nonneg hs.1]; exact hs.2.le, ?_⟩
        show (if 0 ≤ s then _ else _) = _
        rw [if_pos hs.1, ← he]
      rcases hs.1.eq_or_lt with h0 | h0
      · subst h0
        refine ⟨(D.proj e, ⟨0, by norm_num, by norm_num⟩), by
          show |(0 : ℝ)| ≤ b
          rw [abs_zero]; exact hb0.le, ?_⟩
        rw [hw0 _ rfl, D.map_zero]
      · refine ⟨(D.proj e, ⟨-s, by linarith, by linarith⟩), by
          show |-s| ≤ b
          rw [abs_neg, abs_of_pos h0]; exact hs.2.le, ?_⟩
        show (if 0 ≤ -s then _ else _) = _
        rw [if_neg (by linarith), hmem e he, D.flip_flip]
        simp
    by_cases hpW : p ∈ W
    · exact ⟨p, hpW, hpe⟩
    · exact absurd ⟨p, ⟨hpb, hpW⟩, hpe⟩ hnot
  exact .of_continuous_injective_isOpenMap hwc hwi hwo

end Canon.DoubleBand

/-
A collar of a surface restricted to a part of it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandProduct
import Canon.Lemmas.LowDimensionalTopology.Tower.SuperlevelPolyhedron

/-!
# Collars of parts

A collar of a surface restricts to every part that is closed with closed rest.  Off the middle of
the smaller band the piece is a superlevel of the height cut off at one, a map with boundedly many
pieces, so it is again a bounded polyhedron.

## Main results

* `LowDimensionalTopology.Tower.IsAnnulusCollar.restrict`: the restricted collar.

This file contains auxiliary lemmas only.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The restricted collar.** -/
theorem IsAnnulusCollar.restrict {t K : ℕ} {X A A₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} (hX : IsPolyhedronWith t X)
    (hc : IsAnnulusCollar K X A c) (hA : IsCompact A) (hsub : A₀ ⊆ A) (h₀ : IsClosed A₀)
    (h₁ : IsClosed (A \ A₀)) :
    IsAnnulusCollar (K + (128 * t + 2 * (2 * K + 1) ^ 2 + 2) ^ 12 * 200 ^ 12) X A₀ c := by
  classical
  have hbox : A₀ ×ˢ Icc (-3 : ℝ) 3 ⊆ A ×ˢ Icc (-3 : ℝ) 3 := prod_mono hsub subset_rfl
  have hA₀ : IsCompact A₀ := hA.of_isClosed_subset h₀ hsub
  have hA₁ : IsCompact (A \ A₀) := hA.of_isClosed_subset h₁ sdiff_subset
  obtain ⟨O, hO, hOX⟩ := hc.exists_isOpen
  obtain ⟨ci, hci, hleft⟩ := hc.exists_inverse
  have himage : ∀ {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}, IsCompact S →
      S ⊆ A ×ˢ Icc (-3 : ℝ) 3 → IsClosed (c '' S) := fun hS hSA =>
    (hS.image_of_continuousOn (hc.continuousOn.mono hSA)).isClosed
  -- the open band of the part is open in the piece
  have hopen : ∀ r : ℝ, r ∈ Ioc 0 3 → ∃ U, IsOpen U ∧ U ∩ X = c '' (A₀ ×ˢ Ioo (-r) r) := by
    intro r hr
    set S := (A \ A₀) ×ˢ Icc (-3 : ℝ) 3 ∪ A₀ ×ˢ (Icc (-3) (-r) ∪ Icc r 3)
    have hSA : S ⊆ A ×ˢ Icc (-3 : ℝ) 3 := union_subset (prod_mono sdiff_subset subset_rfl)
      (prod_mono hsub (union_subset (Icc_subset_Icc le_rfl (by linarith [hr.1]))
        (Icc_subset_Icc (by linarith [hr.1]) le_rfl)))
    refine ⟨O \ c '' S, hO.sdiff (himage ((hA₁.prod isCompact_Icc).union
      (hA₀.prod (isCompact_Icc.union isCompact_Icc))) hSA), ?_⟩
    ext y
    constructor
    · rintro ⟨⟨hyO, hy⟩, hyX⟩
      obtain ⟨⟨x, s⟩, hp, rfl⟩ := hOX.subset ⟨hyO, hyX⟩
      have hx : x ∈ A₀ := by
        by_contra hx
        exact hy ⟨(x, s), Or.inl ⟨⟨hp.1, hx⟩, Ioo_subset_Icc_self hp.2⟩, rfl⟩
      refine ⟨(x, s), ⟨hx, ?_, ?_⟩, rfl⟩ <;> by_contra hle <;>
        refine hy ⟨(x, s), Or.inr ⟨hx, ?_⟩, rfl⟩
      · exact Or.inl ⟨hp.2.1.le, not_lt.1 hle⟩
      · exact Or.inr ⟨not_lt.1 hle, hp.2.2.le⟩
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      have hp : (x, s) ∈ A ×ˢ Ioo (-3 : ℝ) 3 :=
        ⟨hsub hx, by linarith [hs.1, hr.2], by linarith [hs.2, hr.2]⟩
      obtain ⟨hO', hX'⟩ := hOX.superset (mem_image_of_mem c hp)
      refine ⟨⟨hO', ?_⟩, hX'⟩
      rintro ⟨q, hq, e⟩
      rw [hc.injOn (hSA hq) ⟨hsub hx, Ioo_subset_Icc_self hp.2⟩ e] at hq
      rcases hq with hq | hq
      · exact hq.1.2 hx
      · rcases hq.2 with h | h <;> linarith [h.1, h.2, hs.1, hs.2]
  refine
    { continuousOn := hc.continuousOn.mono hbox
      injOn := hc.injOn.mono hbox
      mapsTo := hc.mapsTo.mono_left hbox
      apply_zero := fun x hx => hc.apply_zero x (hsub hx)
      mem_frontier_iff := fun p hp => hc.mem_frontier_iff p (hbox hp)
      exists_isOpen := hopen 3 ⟨by norm_num, le_rfl⟩
      hasPiecesOn := (hc.hasPiecesOn.mono_set hbox).mono (Nat.le_add_right _ _)
      exists_inverse := ⟨ci, (hci.mono_set (image_mono hbox)).mono (Nat.le_add_right _ _),
        hleft.mono hbox⟩
      polyhedron := ?_ }
  -- off the middle band the height cut off at one is one
  set M := c '' (A₀ ×ˢ Ioo (-1 : ℝ) 1)
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => if y ∈ M then |(ci y).2| else 1
  have hM : M ⊆ c '' (A₀ ×ˢ Icc (-1 : ℝ) 1) :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have h13 : A₀ ×ˢ Icc (-1 : ℝ) 1 ⊆ A ×ˢ Icc (-3 : ℝ) 3 :=
    prod_mono hsub (Icc_subset_Icc (by norm_num) (by norm_num))
  have hφband : ∀ q ∈ A₀ ×ˢ Icc (-1 : ℝ) 1, φ (c q) = |q.2| := by
    intro q hq
    by_cases hqM : c q ∈ M
    · simp only [φ, if_pos hqM, hleft (h13 hq)]
    · simp only [φ, if_neg hqM]
      rcases hq.2.1.eq_or_lt with h | h
      · simp [← h]
      rcases hq.2.2.eq_or_lt with h' | h'
      · simp [h']
      · exact absurd (mem_image_of_mem c (show q ∈ A₀ ×ˢ Ioo (-1 : ℝ) 1 from ⟨hq.1, h, h'⟩)) hqM
  have hset : X \ M = X ∩ {y | 1 ≤ φ y} := by
    ext y
    refine and_congr_right fun hy => ⟨fun hyM => by simp [φ, if_neg hyM], fun h1 hyM => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hyM
    rw [mem_ofPred_eq, hφband q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩] at h1
    exact absurd (abs_lt.2 hq.2) (not_lt.2 h1)
  have hφK : HasPiecesOn (2 * K + 1) φ X := by
    obtain ⟨L, hL⟩ := hci
    refine ⟨Fin.append (Fin.append (fun i => AffineMap.snd.comp (L i))
      (fun i => -(AffineMap.snd.comp (L i)))) (fun _ : Fin 1 => AffineMap.const ℝ _ 1) ∘
        Fin.cast (by ring), fun y _ => ?_⟩
    by_cases hy : y ∈ M
    · obtain ⟨i, hi⟩ := hL y (image_mono (prod_mono hsub (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc (by norm_num) (by norm_num)))) hy)
      rcases le_total 0 (ci y).2 with h | h
      · refine ⟨Fin.cast (by ring) (Fin.castAdd 1 (Fin.castAdd K i)), ?_⟩
        simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
        simp [φ, if_pos hy, abs_of_nonneg h, ← hi]
      · refine ⟨Fin.cast (by ring) (Fin.castAdd 1 (Fin.natAdd K i)), ?_⟩
        simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left,
          Fin.append_right]
        simp [φ, if_pos hy, abs_of_nonpos h, ← hi]
    · refine ⟨Fin.cast (by ring) (Fin.natAdd (K + K) (0 : Fin 1)), ?_⟩
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
      simp [φ, if_neg hy]
  obtain ⟨U, hU, hUX⟩ := hopen 1 ⟨one_pos, by norm_num⟩
  have hφc : ContinuousOn φ X := by
    have hband : ContinuousOn φ (c '' (A₀ ×ˢ Icc (-1 : ℝ) 1)) := by
      have : CompactSpace ↥(A₀ ×ˢ Icc (-1 : ℝ) 1) :=
        isCompact_iff_compactSpace.1 (hA₀.prod isCompact_Icc)
      let q : ↥(A₀ ×ˢ Icc (-1 : ℝ) 1) → ↥(c '' (A₀ ×ˢ Icc (-1 : ℝ) 1)) :=
        MapsTo.restrict c _ _ (mapsTo_image c _)
      have hq : Continuous q := (hc.continuousOn.mono h13).mapsToRestrict _
      rw [continuousOn_iff_continuous_domRestrict, (hq.isClosedMap.isQuotientMap hq fun y => by
        obtain ⟨p, hp, hpy⟩ := y.2
        exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩).continuous_iff]
      exact (continuous_snd.comp continuous_subtype_val).abs.congr fun p => (hφband p.1 p.2).symm
    have hrest : ContinuousOn φ (X \ U) := continuousOn_const.congr fun y hy =>
      if_neg fun hyM => hy.2 (hUX.superset hyM).1
    refine (hband.union_of_isClosed hrest (himage (hA₀.prod isCompact_Icc) h13)
      (hX.isClosed.sdiff hU)).mono fun y hy => ?_
    by_cases hyU : y ∈ U
    · exact Or.inl (hM (hUX.subset ⟨hyU, hy⟩))
    · exact Or.inr ⟨hy, hyU⟩
  rw [hset]
  exact (hX.superlevel hφK hφc 1).mono (Nat.le_add_left _ _)

end LowDimensionalTopology.Tower

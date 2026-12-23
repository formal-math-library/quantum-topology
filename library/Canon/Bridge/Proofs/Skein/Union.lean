/-
The thickening of a disjoint union of framed links.
-/
import Canon.Bridge.Proofs.Skein.GermMap
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TangleStack

/-!
# The thickening of a disjoint union

The class of the thickening of a disjoint union of two framed links is the class of the union of
thin thickenings of the two links, which may be chosen inside prescribed neighbourhoods of them.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Thin bands stay in an open set that contains the cores. -/
theorem exists_pos_forall_bandSet_thinBand_subset {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : ∀ i, Continuous (b i)) (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {U : Set M}
    (hU : IsOpen U) (hcore : ∀ i s, b i (s, 0) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w ≤ δ → bandSet (thinBand w b) ⊆ U := by
  have key : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, |t| ≤ δ → b i (s, t) ∈ U := fun i => by
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := (0 : ℝ))) (hU.preimage (hb i)) (by
      rintro ⟨s, t⟩ ⟨-, ht⟩
      obtain rfl : t = 0 := ht
      exact hcore i s)
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    refine ⟨ε / 2, half_pos hε, fun s t ht => ?_⟩
    have hp : Periodic (fun x => b i (x, t)) 1 := fun x => hper i x t
    have hs : b i (Int.fract s, t) = b i (s, t) := by
      simpa [Int.self_sub_fract, ← Int.self_sub_floor] using hp.sub_int_mul_eq ⌊s⌋ (x := s)
    rw [← hs]
    refine huv (mk_mem_prod (hu ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩) (hεv ?_))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  choose δ hδ hmem using key
  obtain ⟨d, hd, hdle⟩ := NormalBand.exists_pos_forall_le δ hδ
  refine ⟨d, hd, fun w hw hwd => ?_⟩
  rintro x ⟨i, s, t, ht, rfl⟩
  rw [thinBand_apply]
  refine hmem i s _ ?_
  rw [abs_mul, abs_of_pos hw]
  exact (mul_le_of_le_one_right hw.le ht).trans (hwd.trans (hdle i))

/-- The thickening of a disjoint union is the union of thin thickenings inside given open
neighbourhoods of the two links. -/
theorem linkClass_union {L₁ L₂ : Canon.FramedLink I M} (h : Disjoint L₁.image L₂.image)
    (h₁ : IsInterior L₁) (h₂ : IsInterior L₂) {U₁ U₂ : Set M} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hL₁ : L₁.image ⊆ U₁) (hL₂ : L₂.image ⊆ U₂) :
    ∃ K₁ K₂ : FramedLink I M,
      linkClass L₁ = Quotient.mk (FramedLink.isotopySetoid I M) K₁ ∧
      linkClass L₂ = Quotient.mk (FramedLink.isotopySetoid I M) K₂ ∧
      (K₁ : Set M) ⊆ U₁ ∧ (K₂ : Set M) ⊆ U₂ ∧ Disjoint (K₁ : Set M) (K₂ : Set M) ∧
      linkClass (L₁.union L₂ h) =
        Quotient.mk (FramedLink.isotopySetoid I M) (K₁.union K₂) := by
  obtain ⟨b, hb⟩ := exists_isGermOf h₁
  obtain ⟨c, hc⟩ := exists_isGermOf h₂
  have hof : IsGermOf (L₁.union L₂ h) (Fin.append b c) := hb.union hc h
  have hg : IsBandGerm I (Fin.append b c) := hof.1
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hg
  obtain ⟨δ₁, hδ₁, hs₁⟩ := exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hb.1.1 i).continuous) hb.1.2.1 hU₁
    (fun i s => hL₁ (by rw [hb.core]; exact L₁.proj_band_mem_image i s))
  obtain ⟨δ₂, hδ₂, hs₂⟩ := exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hc.1.1 i).continuous) hc.1.2.1 hU₂
    (fun i s => hL₂ (by rw [hc.core]; exact L₂.proj_band_mem_image i s))
  set w := min ε (min δ₁ δ₂)
  have hw : 0 < w := lt_min hε (lt_min hδ₁ hδ₂)
  have hfam : IsBandFamily I (Fin.append (thinBand w b) (thinBand w c)) :=
    thinBand_append w b c ▸ hthin w hw (min_le_left _ _)
  have hfam₁ : IsBandFamily I (thinBand w b) :=
    ⟨fun i => by simpa using hfam.1 (Fin.castAdd _ i),
      fun i => by simpa using hfam.2.1 (Fin.castAdd _ i),
      fun i s t ht => by
        have := hfam.2.2.1 (Fin.castAdd _ i) s t ht
        rwa [Fin.append_left] at this,
      fun i j s t s' t' ht ht' e => by
        obtain ⟨hij, h'⟩ := hfam.2.2.2.1 (Fin.castAdd _ i) (Fin.castAdd _ j) s t s' t' ht ht'
          (by simpa using e)
        exact ⟨Fin.castAdd_injective _ _ hij, h'⟩,
      fun i s t ht => by simpa using hfam.2.2.2.2 (Fin.castAdd _ i) s t ht⟩
  have hfam₂ : IsBandFamily I (thinBand w c) :=
    ⟨fun i => by simpa using hfam.1 (Fin.natAdd _ i),
      fun i => by simpa using hfam.2.1 (Fin.natAdd _ i),
      fun i s t ht => by
        have := hfam.2.2.1 (Fin.natAdd _ i) s t ht
        rwa [Fin.append_right] at this,
      fun i j s t s' t' ht ht' e => by
        obtain ⟨hij, h'⟩ := hfam.2.2.2.1 (Fin.natAdd _ i) (Fin.natAdd _ j) s t s' t' ht ht'
          (by simpa using e)
        exact ⟨Fin.natAdd_injective _ _ hij, h'⟩,
      fun i s t ht => by simpa using hfam.2.2.2.2 (Fin.natAdd _ i) s t ht⟩
  let K₁ : FramedLink I M := ⟨bandSet (thinBand w b), _, _, hfam₁, rfl⟩
  let K₂ : FramedLink I M := ⟨bandSet (thinBand w c), _, _, hfam₂, rfl⟩
  have hd : Disjoint (K₁ : Set M) (K₂ : Set M) := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', e⟩
    have he := (hfam.2.2.2.1 (Fin.castAdd _ i) (Fin.natAdd _ j) s t s' t' ht ht'
      (by simpa using e.symm)).1
    exact absurd (congrArg Fin.val he) (by simp; omega)
  refine ⟨K₁, K₂, ?_, ?_, hs₁ w hw ((min_le_right _ _).trans (min_le_left _ _)),
    hs₂ w hw ((min_le_right _ _).trans (min_le_right _ _)), hd, ?_⟩
  · exact (linkClass_eq_germClass hb).trans (germClass_eq hb.1 hw hfam₁ K₁ rfl)
  · exact (linkClass_eq_germClass hc).trans (germClass_eq hc.1 hw hfam₂ K₂ rfl)
  · refine (linkClass_eq_germClass hof).trans ?_
    refine germClass_eq hg hw (hthin w hw (min_le_left _ _)) _ ?_
    rw [FramedLink.coe_union hd, thinBand_append]
    exact (bandSet_append _ _).symm

end Skein.OtherBridge

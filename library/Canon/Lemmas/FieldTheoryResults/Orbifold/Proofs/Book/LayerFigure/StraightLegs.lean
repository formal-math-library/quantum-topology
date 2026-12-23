/-
The straight legs in the regular system of the layers.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Regular
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerLegs

/-!
# The straight legs of the layers

The lengths of the segments across the faces are fixed before the neighbourhoods of their centres.
So these neighbourhoods can avoid the coupons and, for one shorter length, every leg beyond it: the
system of the layers keeps the coupons and the legs straight but for their short ends, and moves
these ends as the moves at the faces do.

## Main results

* `FieldTheoryResults.Orbifold.exists_straightLegs`: the system with straight legs.
-/

open Set Filter Function Topology DefectTQFT
open scoped Manifold ContDiff unitInterval
open RibbonGraphB (unitSquare)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)
  (hN : ∀ x q, δ x q = referenceTriangle g N x q)
include hN

/-- **The straight legs.**  For a closed set off the centres of the faces of the straight
tetrahedra and any length, the straight collar of the double is made regular, the collar on the
ends, by a map that keeps the set, the coupons and, beyond a segment shorter than that length,
the legs where they are, and that on these segments does what the moves at the faces do. -/
theorem exists_straightLegs (A : RegionCollar hδ hK) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {Z : Set (BordismB.cylinder (atomSurface g).surface).carrier} (hZ : IsClosed Z)
    (hZf : ∀ a, ¬ IsCollarCore hδ hK a.1 → (doubleCollar hδ hK).faceMap a 0 ∉ Z) :
    ∃ (e k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
        (BordismB.cylinder (atomSurface g).surface).carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
        (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) (r : ℝ),
      0 < r ∧ r < η ∧ r < 17 / 100 ∧
      ((doubleCollar hδ hK).map e he).IsRegular ∧
      ((doubleCollar hδ hK).map e he).IsOriented
        (BordismB.cylinder (atomSurface g).surface).orientation ∧
      (∀ y, e ((BordismB.cylinder (atomSurface g).surface).inEnd y) =
        A.map ((BordismB.cylinder (atomSurface g).surface).inEnd y)) ∧
      (∀ y, e ((BordismB.cylinder (atomSurface g).surface).outEnd y) =
        A.map ((BordismB.cylinder (atomSurface g).surface).outEnd y)) ∧
      (∀ z ∈ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false)),
        k z = z ∧ e z ∈ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false))) ∧
      (∀ z ∉ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false)),
        e z = k z ∧ e z ∉ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false))) ∧
      (∀ t, ¬ IsCollarCore hδ hK t → ∀ p ∈ DualModel.openTetrahedron,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (k ∘ (doubleCollar hδ hK).chart t) p) ∧
      (∀ z ∈ Z, k z = z) ∧
      (∀ t, ∀ q ∈ unitSquare, k ((doubleCollar hδ hK).plaque t q) =
        (doubleCollar hδ hK).plaque t q) ∧
      (∀ a, ∀ u ∈ Icc (0 : ℝ) (1 - 20 / 17 * r),
        k ((doubleCollar hδ hK).legPoint a u) = (doubleCollar hδ hK).legPoint a u) ∧
      (∀ a, (IsCollarCore hδ hK a.1 ∨ ∃ b, (doubleCollar hδ hK).mate a = some b ∧
          IsCollarCore hδ hK b.1) → ∀ u ∈ Icc (0 : ℝ) 1,
        k ((doubleCollar hδ hK).legPoint a u) = (doubleCollar hδ hK).legPoint a u) ∧
      (∀ a b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK a.1 →
        ¬ IsCollarCore hδ hK b.1 → (doubleCollar hδ hK).outgoing a = true →
        IsLayerLine hδ hK a b N r ε k) ∧
      ∀ a, (doubleCollar hδ hK).mate a = none → ¬ IsCollarCore hδ hK a.1 →
        IsTopLine hδ hK a r ε k := by
  classical
  obtain ⟨r₀, hr₀, hmove⟩ := exists_layerLegs hδ hK hN A hε
  set T := doubleCollar hδ hK with hT
  obtain ⟨r, h₁, h₂, h₃⟩ := (Eventually.and (Ioo_mem_nhdsGT hη) (Eventually.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 17 / 100 by norm_num))
    (eventually_all.2 fun a => Ioo_mem_nhdsGT (hr₀ a)))).exists
  obtain ⟨hr, h₁'⟩ := h₁
  -- what the supports avoid
  let S : Fin T.card × Fin 4 → Fin T.card × Fin 4 → Set ℝ := fun a a' =>
    if a' = a ∨ T.mate a = some a' then Icc 0 (1 - 20 / 17 * r) else Icc 0 1
  have hS : ∀ a a', S a a' ⊆ Icc 0 1 := fun a a' => by
    simp only [S]
    split_ifs
    exacts [Icc_subset_Icc_right (by linarith), subset_rfl]
  let D : Fin T.card × Fin 4 → Set (BordismB.cylinder (atomSurface g).surface).carrier := fun a =>
    Z ∪ ((⋃ t, T.plaque t '' unitSquare) ∪ ⋃ a', T.legPoint a' '' S a a')
  have hD : ∀ a, IsClosed (D a) := fun a => hZ.union (.union
    (isClosed_iUnion_of_finite fun t => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((T.continuousOn_chart t).comp (DualModel.contDiff_square.continuous.comp (continuous_fst
        |>.prodMk (continuous_snd.if_const _ (continuous_const.sub continuous_snd)))).continuousOn
          fun q hq => TetraSystem.openTetrahedron_mem_stdSimplex
            (DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hq)))).isClosed)
    (isClosed_iUnion_of_finite fun a' => (T.isCompact_legPoint_image a' (by
      simp only [S]; split_ifs <;> exact isCompact_Icc) (hS a a')).isClosed))
  have hcentre : ∀ a, T.legPoint a 1 = T.faceMap a 0 := fun a => by
    rw [TetraSystem.legPoint_eq_faceMap a (by norm_num)]
    simp [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl]
  have hfaceD : ∀ a, ¬ IsCollarCore hδ hK a.1 → T.faceMap a 0 ∉ D a := fun a ha => by
    rintro (h | h | h)
    · exact hZf a ha h
    · obtain ⟨t, q, hq, e⟩ := mem_iUnion.1 h
      refine sew_notMem_openTetrahedron T a a (Metric.mem_ball_self (by norm_num)) rfl t
        ⟨_, DualModel.square_mem_openTetrahedron (T.plaque_coord_mem t hq), ?_⟩
      rw [T.sew_of_le a a (w := (0 : ℝ × ℝ × ℝ)) le_rfl]
      simpa [TetraSystem.plaque, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using e
    · obtain ⟨a', u, hu, e⟩ := mem_iUnion.1 h
      rcases T.legPoint_eq (hS a a' hu) (right_mem_Icc.2 zero_le_one)
        (e.trans (hcentre a).symm) with ⟨rfl, rfl⟩ | ⟨hm, rfl, -⟩
      · simp only [S, true_or, if_true, mem_Icc] at hu
        linarith
      · simp only [S, T.mate_symm _ _ hm, or_true, if_true, mem_Icc] at hu
        linarith
  let U : Fin T.card × Fin 4 → Set (BordismB.cylinder (atomSurface g).surface).carrier := fun a =>
    if T.faceMap a 0 ∈ D a then univ else (D a)ᶜ
  have hU : ∀ a, U a ∈ 𝓝 (T.faceMap a 0) := fun a => by
    simp only [U]
    split_ifs with h
    exacts [univ_mem, (hD a).isOpen_compl.mem_nhds h]
  have hUD : ∀ a, ¬ IsCollarCore hδ hK a.1 → ∀ y ∈ U a, y ∉ D a := fun a ha y hy => by
    simp only [U, if_neg (hfaceD a ha)] at hy
    exact hy
  obtain ⟨e, k, he, hreg, hor, hin, hout, hR, hRc, hsm, hkid, hline, htop⟩ := hmove U hU
  -- what no support meets stays
  have hfixed : ∀ y, (∀ a, ¬ IsCollarCore hδ hK a.1 → y ∈ D a) → k y = y := fun y hy =>
    hkid y fun a ha _ hyU => hUD a ha y hyU (hy a ha)
  refine ⟨e, k, he, r, hr, h₁', h₂.2, hreg, hor, hin, hout, hR, hRc, hsm,
    fun z hz => hfixed z fun a _ => .inl hz,
    fun t q hq => hfixed _ fun a _ => .inr (.inl (mem_iUnion.2 ⟨t, q, hq, rfl⟩)),
    fun a u hu => hfixed _ fun a' _ => .inr (.inr (mem_iUnion.2 ⟨a, u, ?_, rfl⟩)),
    fun a ha u hu => ?_, fun a b hab ha hb ho => ?_, fun a hm ha => ?_⟩
  · simp only [S]
    split_ifs
    exacts [hu, ⟨hu.1, by linarith [hu.2]⟩]
  · refine hkid _ fun a' ha' hrep hyU =>
      hUD a' ha' _ hyU (.inr (.inr (mem_iUnion.2 ⟨a, u, ?_, rfl⟩)))
    have hne : ¬ (a = a' ∨ T.mate a' = some a) := by
      rintro (rfl | hm)
      · obtain hc | ⟨b, hb, hbc⟩ := ha
        exacts [ha' hc, (hrep b hb).1 hbc]
      · obtain hc | ⟨b, hb, hbc⟩ := ha
        · exact (hrep a hm).1 hc
        · obtain rfl : b = a' := Option.some.inj (hb.symm.trans (T.mate_symm _ _ hm))
          exact ha' hbc
    simp only [S, if_neg hne]
    exact hu
  · exact (hline a b hab ha hb ho).of_eq (h₃ a).2.le fun _ _ => rfl
  · obtain ⟨x, c, γ, hcell, ha2, hev, hc, h0, hγ, hd⟩ := htop a hm ha
    exact ⟨x, c, γ, hcell, ha2, hev, hc.mono (Ico_subset_Ico_right (h₃ a).2.le), h0,
      fun t ht => hγ t (Ico_subset_Ico_right (h₃ a).2.le ht),
      fun t ht => hd t (Ioo_subset_Ioo_right (h₃ a).2.le ht)⟩

end FieldTheoryResults.Orbifold

/-
Normal parametrisations of gluing cobordisms near the glued discs.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscGerm
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingMarks
import Canon.Lemmas.DefectTQFT.Manifold.HalfGermExtend

/-!
# Normal parametrisations near the glued discs

The parametrisation of a gluing cobordism is changed near the segment of each glued disc that
carries a coupon, and nowhere else, until the two sides continue each other straight across it.

## Main results

* `DefectTQFT.FRS.IsGluingParam.exists_sidePush`: the change on one side.
* `DefectTQFT.FRS.IsGluingParam.exists_disc_normal`: the normal parametrisation.
-/

open CategoryTheory DGGPR RibbonGraphB Set Filter Topology
open Metric (ball)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- **A homeomorphism of half a coupon.**  Mutually inverse maps of the half, fixing the middle
and the base, extend by the identity to a homeomorphism of the square. -/
theorem exists_halfSquare_homeomorph (b : Bool) {δ : ℝ} (hδ : 0 < δ) {k k' : ℝ × ℝ → ℝ × ℝ}
    (hk : Continuous k) (hk' : Continuous k')
    (hmap : ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ x ∈ Icc (-(δ / 2)) (δ / 2),
      (k (s, x)).1 ∈ Icc (0 : ℝ) (1 / 4) ∧ (k (s, x)).2 ∈ Icc (-(δ / 2)) (δ / 2) ∧
        k' (k (s, x)) = (s, x))
    (hmap' : ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ x ∈ Icc (-(δ / 2)) (δ / 2),
      (k' (s, x)).1 ∈ Icc (0 : ℝ) (1 / 4) ∧ (k' (s, x)).2 ∈ Icc (-(δ / 2)) (δ / 2) ∧
        k (k' (s, x)) = (s, x))
    (hzero : ∀ x, k (0, x) = (0, x) ∧ k' (0, x) = (0, x))
    (hbase : ∀ x, k (1 / 4, x) = (1 / 4, x) ∧ k' (1 / 4, x) = (1 / 4, x)) :
    ∃ ρ : unitSquare ≃ₜ unitSquare,
      (∀ a : unitSquare, 0 ≤ side b * ((a : ℝ × ℝ).2 - 1 / 2) → ∀ z : ℝ × ℝ,
        z = k (side b * ((a : ℝ × ℝ).2 - 1 / 2) / 2, δ * ((a : ℝ × ℝ).1 - 1 / 2)) →
        (ρ a : ℝ × ℝ) = (z.2 / δ + 1 / 2, 1 / 2 + 2 * side b * z.1)) ∧
      (∀ a : unitSquare, side b * ((a : ℝ × ℝ).2 - 1 / 2) ≤ 0 → ρ a = a) ∧
      (∀ a : unitSquare, (a : ℝ × ℝ).2 = 0 ∨ (a : ℝ × ℝ).2 = 1 → ρ a = a) ∧
      ∀ a, ((ρ a : ℝ × ℝ).2 = 0 ↔ (a : ℝ × ℝ).2 = 0) ∧
        ((ρ a : ℝ × ℝ).2 = 1 ↔ (a : ℝ × ℝ).2 = 1) := by
  have hb : side b = 1 ∨ side b = -1 := by cases b <;> simp [side]
  set j : ℝ × ℝ → ℝ × ℝ := fun a => (side b * (a.2 - 1 / 2) / 2, δ * (a.1 - 1 / 2))
  set j' : ℝ × ℝ → ℝ × ℝ := fun z => (z.2 / δ + 1 / 2, 1 / 2 + 2 * side b * z.1)
  have hjj' : ∀ z, j (j' z) = z := fun z => by
    refine Prod.ext ?_ ?_ <;> simp only [j, j']
    · rcases hb with e | e <;> rw [e] <;> ring
    · field_simp; ring
  have hj'j : ∀ a, j' (j a) = a := fun a => by
    refine Prod.ext ?_ ?_ <;> simp only [j, j']
    · field_simp; ring
    · rcases hb with e | e <;> rw [e] <;> ring
  have hjmem : ∀ a ∈ unitSquare, 0 ≤ (j a).1 →
      (j a).1 ∈ Icc (0 : ℝ) (1 / 4) ∧ (j a).2 ∈ Icc (-(δ / 2)) (δ / 2) := by
    intro a ha h0
    refine ⟨⟨h0, ?_⟩, ?_, ?_⟩
    · simp only [j]
      rcases hb with e | e <;> rw [e] <;> linarith [ha.2.1, ha.2.2]
    · simp only [j]; nlinarith [ha.1.1]
    · simp only [j]; nlinarith [ha.1.2]
  have hj'mem : ∀ z : ℝ × ℝ, z.1 ∈ Icc (0 : ℝ) (1 / 4) → z.2 ∈ Icc (-(δ / 2)) (δ / 2) →
      j' z ∈ unitSquare := by
    intro z h1 h2
    have l1 : -(1 / 2) ≤ z.2 / δ := (le_div_iff₀ hδ).2 (by linarith [h2.1])
    have l2 : z.2 / δ ≤ 1 / 2 := (div_le_iff₀ hδ).2 (by linarith [h2.2])
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [j'] <;> rcases hb with e | e <;>
      (try rw [e]) <;> linarith [h1.1, h1.2]
  set E : (ℝ × ℝ → ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun k a => if 0 ≤ (j a).1 then j' (k (j a)) else a
  have hEc : ∀ {k : ℝ × ℝ → ℝ × ℝ}, Continuous k → (∀ x, k (0, x) = (0, x)) →
      Continuous (E k) := by
    intro k hk h0
    have hjc : Continuous j := by fun_prop
    refine Continuous.if_le ((show Continuous j' by fun_prop).comp (hk.comp hjc)) continuous_id
      continuous_const (continuous_fst.comp hjc) fun a ha => ?_
    conv_rhs => rw [← hj'j a]
    rw [show j a = (0, (j a).2) from Prod.ext ha.symm rfl, h0]
  have hEmem : ∀ {k : ℝ × ℝ → ℝ × ℝ}, (∀ s ∈ Icc (0 : ℝ) (1 / 4),
      ∀ x ∈ Icc (-(δ / 2)) (δ / 2),
        (k (s, x)).1 ∈ Icc (0 : ℝ) (1 / 4) ∧ (k (s, x)).2 ∈ Icc (-(δ / 2)) (δ / 2)) →
      ∀ a ∈ unitSquare, E k a ∈ unitSquare := by
    intro k hk a ha
    simp only [E]
    split_ifs with h0
    · obtain ⟨h1, h2⟩ := hjmem a ha h0
      obtain ⟨h3, h4⟩ := hk _ h1 _ h2
      exact hj'mem _ h3 h4
    · exact ha
  have hinv : ∀ {k k' : ℝ × ℝ → ℝ × ℝ}, (∀ s ∈ Icc (0 : ℝ) (1 / 4),
      ∀ x ∈ Icc (-(δ / 2)) (δ / 2),
        (k (s, x)).1 ∈ Icc (0 : ℝ) (1 / 4) ∧ (k (s, x)).2 ∈ Icc (-(δ / 2)) (δ / 2) ∧
          k' (k (s, x)) = (s, x)) → ∀ a ∈ unitSquare, E k' (E k a) = a := by
    intro k k' hk a ha
    by_cases h0 : 0 ≤ (j a).1
    · obtain ⟨h1, h2⟩ := hjmem a ha h0
      obtain ⟨h3, -, h5⟩ := hk _ h1 _ h2
      simp only [E, if_pos h0, hjj']
      rw [if_pos h3.1, h5, hj'j]
    · simp only [E, if_neg h0]
  let ρ : unitSquare ≃ₜ unitSquare :=
    { toFun := fun a => ⟨E k a, hEmem (fun s hs x hx => ⟨(hmap s hs x hx).1, (hmap s hs x hx).2.1⟩)
        a a.2⟩
      invFun := fun a => ⟨E k' a,
        hEmem (fun s hs x hx => ⟨(hmap' s hs x hx).1, (hmap' s hs x hx).2.1⟩) a a.2⟩
      left_inv := fun a => Subtype.ext (hinv hmap a a.2)
      right_inv := fun a => Subtype.ext (hinv hmap' a a.2)
      continuous_toFun :=
        ((hEc hk fun x => (hzero x).1).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((hEc hk' fun x => (hzero x).2).comp continuous_subtype_val).subtype_mk _ }
  have hlow : ∀ a : unitSquare, side b * ((a : ℝ × ℝ).2 - 1 / 2) ≤ 0 → ρ a = a := by
    intro a ha
    refine Subtype.ext ?_
    show E k a = _
    simp only [E]
    split_ifs with h0
    · have : (j a).1 = 0 := le_antisymm (by simp only [j]; linarith) h0
      rw [show j (a : ℝ × ℝ) = (0, (j a).2) from Prod.ext this rfl, (hzero _).1]
      conv_rhs => rw [← hj'j (a : ℝ × ℝ)]
      rw [show j (a : ℝ × ℝ) = (0, (j a).2) from Prod.ext this rfl]
    · rfl
  have hends : ∀ a : unitSquare, (a : ℝ × ℝ).2 = 0 ∨ (a : ℝ × ℝ).2 = 1 → ρ a = a := by
    intro a ha
    by_cases hneg : side b * ((a : ℝ × ℝ).2 - 1 / 2) ≤ 0
    · exact hlow a hneg
    refine Subtype.ext ?_
    have h4 : (j a).1 = 1 / 4 := by
      rw [not_le] at hneg
      simp only [j]
      rcases hb with e | e <;> rcases ha with e' | e' <;> rw [e, e'] at hneg ⊢ <;> linarith
    show E k a = _
    simp only [E, h4]
    rw [if_pos (by norm_num), show j (a : ℝ × ℝ) = (1 / 4, (j a).2) from Prod.ext h4 rfl,
      (hbase _).1]
    conv_rhs => rw [← hj'j (a : ℝ × ℝ)]
    rw [show j (a : ℝ × ℝ) = (1 / 4, (j a).2) from Prod.ext h4 rfl]
  refine ⟨ρ, fun a ha z hz => ?_, hlow, hends,
    fun a => ⟨⟨fun h => ?_, fun h => by rw [hends a (Or.inl h)]; exact h⟩,
      ⟨fun h => ?_, fun h => by rw [hends a (Or.inr h)]; exact h⟩⟩⟩
  · show E k a = j' z
    simp only [E]
    rw [if_pos (by simp only [j]; linarith), hz]
  · rwa [ρ.injective (hends (ρ a) (Or.inl h))] at h
  · rwa [ρ.injective (hends (ρ a) (Or.inr h))] at h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ}

namespace IsGluingParam

/-- **A change of parameters on one side of one disc.** -/
theorem exists_sidePush (h : IsGluingParam P glue N q δ) (i : Fin P.num) (b : Bool)
    {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hKW : discSegment δ ⊆ W)
    (hWb : W ⊆ ball 0 1) (hg : ContDiffOn ℝ ∞ g (Ioo (-ε) ε ×ˢ W))
    (hfix : ∀ w ∈ W, g (0, w) = (0, w))
    (hpos : ∀ w ∈ discSegment δ, 0 < (fderiv ℝ g (0, w) (1, 0)).1)
    (hseg : ∀ s ∈ Ico 0 ε, ∀ w ∈ discSegment δ, (g (s, w)).2 ∈ discSegment δ ∧
      ((w = meridianPt (-(δ / 2)) ∨ w = meridianPt (δ / 2)) → (g (s, w)).2 = w)) :
    ∃ q', IsGluingParam P glue N q' δ ∧
      (∀ a, (a.1 : ℝ) ≤ 3 / 4 ∨ a.2 ∉ P.capCoord i b '' ball 0 1 → q' a = q a) ∧
      ∃ (ε' : ℝ) (W' : Set (EuclideanSpace ℝ (Fin 2))), 0 < ε' ∧ IsOpen W' ∧
        discSegment δ ⊆ W' ∧ W' ⊆ W ∧
        ∀ s ∈ Ico 0 ε', ∀ w ∈ W', P.capSide q' i b (s, w) = P.capSide q i b (g (s, w)) := by
  obtain ⟨hδ0, hδ1⟩ := h.width
  obtain ⟨Γ, ζ, W', ε₁, hε₁, hW', hKW', hW'W, hΓg, ⟨K, hK, hKsub, hΓK⟩, hΓ0, hsign, hslice, hζ,
    hform⟩ := exists_diffeomorph_eq_germ_half (isCompact_discSegment δ) hW hKW
      (isOpen_Ioo.prod hW) (fun w hw => mk_mem_prod ⟨by linarith, hε⟩ (hKW hw)) hg
      (fun w hw => hfix w hw.2) hpos (show (0 : ℝ) < 1 / 5 by norm_num)
  -- the change of parameters
  obtain ⟨Φ, Ψ, hΦΨ, hΦin, hΦout, hor⟩ := exists_slab_push (t₀ := 1) (σ := -1)
    (c := P.capCoord i b) (Or.inr ⟨rfl, rfl⟩) hW
    (fun w hw => ArcPairs.isLocalDiffeomorphAt_capCoord (hWb hw))
    ((ArcPairs.injOn_capCoord i b).mono hWb) Γ (show (1 / 5 : ℝ) < 1 / 2 by norm_num) hK hKsub
    hΓK hsign
  have hΓin : ∀ z ∈ K, Γ z ∈ K := fun z hz => by
    by_contra hh
    exact hh ((Γ.injective (hΓK _ hh)).symm ▸ hz)
  have hbig : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), 1 / 5 ≤ |z.1| → Γ z = z := fun z hz =>
    hΓK z fun hK' => by
      have := (hKsub hK').1
      exact not_lt.2 hz (abs_lt.2 this)
  have hdepth : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), z.1 ∈ Icc (0 : ℝ) (1 / 4) →
      (Γ z).1 ∈ Icc (0 : ℝ) (1 / 4) := by
    intro z hz
    refine ⟨sign_nonneg_iff.1 (by rw [hsign]; exact sign_nonneg_iff.2 hz.1), ?_⟩
    by_cases hzK : z ∈ K
    · linarith [(hKsub (hΓin z hzK)).1.2]
    · rw [hΓK z hzK]; exact hz.2
  have hout : ∀ a : Icc (0 : ℝ) 1 × S.surface.carrier,
      (a.1 : ℝ) ≤ 3 / 4 ∨ a.2 ∉ P.capCoord i b '' ball 0 1 → Ψ a = a := by
    intro a ha
    have e : Φ ((a.1 : ℝ), a.2) = ((a.1 : ℝ), a.2) := by
      refine hΦout _ ?_
      rintro ⟨z, hz, e⟩
      have e1 : 1 + -1 * z.1 = (a.1 : ℝ) := congrArg Prod.fst e
      have e2 : P.capCoord i b z.2 = a.2 := congrArg Prod.snd e
      rcases ha with ha | ha
      · linarith [(hKsub hz).1.2]
      · exact ha ⟨z.2, hWb (hKsub hz).2, e2⟩
    obtain ⟨h1, h2⟩ := hΦΨ a
    rw [e] at h1 h2
    exact Prod.ext (Subtype.ext h1) h2
  have htop : ∀ a : Icc (0 : ℝ) 1 × S.surface.carrier, (a.1 : ℝ) = 1 → Ψ a = a := by
    intro a ha
    have e : Φ ((a.1 : ℝ), a.2) = ((a.1 : ℝ), a.2) := by
      by_cases hK' : ((a.1 : ℝ), a.2) ∈ slabParam 1 (-1) (P.capCoord i b) '' K
      · obtain ⟨z, hz, e⟩ := hK'
        have e1 : 1 + -1 * z.1 = (a.1 : ℝ) := congrArg Prod.fst e
        have hz0 : z = (0, z.2) := Prod.ext (by linarith) rfl
        rw [← e, hΦin z (hKsub hz).2, hz0, hΓ0]
      · exact hΦout _ hK'
    obtain ⟨h1, h2⟩ := hΦΨ a
    rw [e] at h1 h2
    exact Prod.ext (Subtype.ext h1) h2
  have hcap : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), z.1 ∈ Icc (0 : ℝ) 1 → z.2 ∈ W →
      Ψ (P.capDepth i b z) = P.capDepth i b (Γ z) := by
    intro z hz hw
    obtain ⟨h1, h2⟩ := hΦΨ (P.capDepth i b z)
    have e : (((P.capDepth i b z).1 : ℝ), (P.capDepth i b z).2) =
        slabParam 1 (-1) (P.capCoord i b) z :=
      Prod.ext ((ArcPairs.capDepth_fst (P := P) (i := i) (b := b) hz).trans
        (show 1 - z.1 = 1 + -1 * z.1 by ring)) rfl
    rw [e, hΦin z hw] at h1 h2
    refine Prod.ext (Subtype.ext (h1.trans ?_)) h2
    have hmem : (slabParam 1 (-1) (P.capCoord i b) (Γ z)).1 ∈ Icc (0 : ℝ) 1 := h1 ▸ (Ψ _).1.2
    have hmem' : 1 - (Γ z).1 ∈ Icc (0 : ℝ) 1 := by
      simpa [slabParam, sub_eq_add_neg] using hmem
    show 1 + -1 * (Γ z).1 = (projIcc (0 : ℝ) 1 zero_le_one (1 - (Γ z).1) : ℝ)
    rw [projIcc_of_mem zero_le_one hmem']
    ring
  -- the strip under the coupon is kept
  have hW'seg : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), meridianPt x ∈ W' := fun x hx =>
    hKW' (mem_image_of_mem _ hx)
  have hkeep : ∀ s, 0 ≤ s → ∀ x ∈ Icc (-(δ / 2)) (δ / 2),
      (Γ (s, meridianPt x)).2 ∈ discSegment δ ∧
      ((x = -(δ / 2) ∨ x = δ / 2) → (Γ (s, meridianPt x)).2 = meridianPt x) := by
    intro s hs x hx
    obtain ⟨hor', hf⟩ := hform s _ (hW'seg x hx)
    rw [hf]
    rcases hor' with hmem | hzero
    · obtain ⟨hg1, hg2⟩ := hseg s ⟨hs, hmem.1.2⟩ _ (mem_image_of_mem _ hx)
      refine ⟨?_, fun he => ?_⟩
      · obtain ⟨x', hx', e⟩ := hg1
        rw [← e]
        refine ⟨x + ζ s * (x' - x), ?_, ?_⟩
        · constructor <;> nlinarith [(hζ s).1, (hζ s).2, hx.1, hx.2, hx'.1, hx'.2]
        · simp only [meridianPt, add_smul, mul_smul, sub_smul]
      · rw [hg2 (he.imp (congrArg meridianPt) (congrArg meridianPt)), sub_self, smul_zero, add_zero]
    · rw [hzero, zero_smul, add_zero]
      exact ⟨mem_image_of_mem _ hx, fun _ => rfl⟩
  have hkeep' : ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ x ∈ Icc (-(δ / 2)) (δ / 2),
      (Γ.symm (s, meridianPt x)).1 ∈ Icc (0 : ℝ) (1 / 4) ∧
      (Γ.symm (s, meridianPt x)).2 ∈ discSegment δ := by
    intro s hs x hx
    set z := Γ.symm (s, meridianPt x)
    have hz : Γ z = (s, meridianPt x) := Γ.apply_symm_apply _
    have hz1 : z.1 ∈ Icc (0 : ℝ) (1 / 4) := by
      have h0 : SignType.sign z.1 = SignType.sign s := by rw [← hsign z, hz]
      refine ⟨sign_nonneg_iff.1 (by rw [h0]; exact sign_nonneg_iff.2 hs.1), ?_⟩
      by_cases hzK : z ∈ K
      · linarith [(hKsub hzK).1.2]
      · have e := hΓK z hzK
        rw [hz] at e
        rw [← e]
        exact hs.2
    refine ⟨hz1, ?_⟩
    set φ : ℝ → ℝ := fun y => (Γ (z.1, meridianPt y)).2 0
    have hφ : Continuous φ := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_snd.comp (Γ.continuous.comp
        (continuous_const.prodMk contDiff_meridianPt.continuous)))
    have hend : ∀ y, (y = -(δ / 2) ∨ y = δ / 2) → φ y = y := fun y hy => by
      simp only [φ]
      rw [(hkeep z.1 hz1.1 y (by rcases hy with rfl | rfl <;> constructor <;> linarith)).2 hy,
        (meridianPt_apply y).1]
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc (show -(δ / 2) ≤ δ / 2 by linarith)
      hφ.continuousOn (show x ∈ Icc (φ (-(δ / 2))) (φ (δ / 2)) by
        rwa [hend _ (Or.inl rfl), hend _ (Or.inr rfl)])
    have e : (Γ (z.1, meridianPt y)).2 = (Γ (z.1, z.2)).2 := by
      rw [show ((z.1, z.2) : ℝ × EuclideanSpace ℝ (Fin 2)) = z from rfl, hz,
        eq_meridianPt (mem_discSegment_iff.1 (hkeep z.1 hz1.1 y hy).1).1]
      exact congrArg meridianPt hyx
    rw [← (hslice z.1).1 e]
    exact mem_image_of_mem _ hy
  set k : (ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ → ℝ × ℝ :=
    fun G p => ((G (p.1, meridianPt p.2)).1, (G (p.1, meridianPt p.2)).2 0)
  have hkc : ∀ {G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}, Continuous G →
      Continuous (k G) := fun hG =>
    (continuous_fst.comp (hG.comp (continuous_fst.prodMk
      (contDiff_meridianPt.continuous.comp continuous_snd)))).prodMk
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_snd.comp (hG.comp
        (continuous_fst.prodMk (contDiff_meridianPt.continuous.comp continuous_snd)))))
  have hkmer : ∀ {G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)} {s x : ℝ},
      (G (s, meridianPt x)).2 ∈ discSegment δ →
      G (s, meridianPt x) = ((k G (s, x)).1, meridianPt (k G (s, x)).2) := fun {G} _ _ hG =>
    Prod.ext rfl (eq_meridianPt (mem_discSegment_iff.1 hG).1)
  have hkid : ∀ {G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)} {s x : ℝ},
      G (s, meridianPt x) = (s, meridianPt x) → k G (s, x) = (s, x) := fun {G} _ x hG =>
    Prod.ext (by simp only [k, hG]) (by simp only [k, hG]; exact (meridianPt_apply x).1)
  have hsymm : ∀ z, Γ z = z → Γ.symm z = z := fun z hz => by
    conv_lhs => rw [← hz]
    exact Γ.symm_apply_apply z
  have hquarter : ∀ w : EuclideanSpace ℝ (Fin 2), Γ ((1 / 4 : ℝ), w) = (1 / 4, w) := fun w =>
    hbig _ (by norm_num [abs_of_pos])
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρb⟩ := exists_halfSquare_homeomorph b hδ0 (k := k Γ) (k' := k Γ.symm)
    (hkc Γ.continuous) (hkc Γ.symm.continuous)
    (fun s hs x hx => ⟨hdepth _ hs, (mem_discSegment_iff.1 (hkeep s hs.1 x hx).1).2, by
        show ((Γ.symm ((k Γ (s, x)).1, meridianPt (k Γ (s, x)).2)).1,
          (Γ.symm ((k Γ (s, x)).1, meridianPt (k Γ (s, x)).2)).2 0) = (s, x)
        rw [← hkmer (hkeep s hs.1 x hx).1, Γ.symm_apply_apply, (meridianPt_apply x).1]⟩)
    (fun s hs x hx => ⟨(hkeep' s hs x hx).1, (mem_discSegment_iff.1 (hkeep' s hs x hx).2).2, by
        show ((Γ ((k Γ.symm (s, x)).1, meridianPt (k Γ.symm (s, x)).2)).1,
          (Γ ((k Γ.symm (s, x)).1, meridianPt (k Γ.symm (s, x)).2)).2 0) = (s, x)
        rw [← hkmer (hkeep' s hs x hx).2, Γ.apply_symm_apply, (meridianPt_apply x).1]⟩)
    (fun x => ⟨hkid (hΓ0 _), hkid (hsymm _ (hΓ0 _))⟩)
    (fun x => ⟨hkid (hquarter _), hkid (hsymm _ (hquarter _))⟩)
  refine ⟨q ∘ Ψ, h.comp Ψ Φ hΦΨ (fun z => Φ.mdifferentiable (by simp) z) (hor _)
    (fun a ha => hout a (Or.inl (by rw [ha]; norm_num))) (fun a => ?_) (fun s _ => htop _ rfl)
    (fun s s' => by rw [htop _ rfl, htop _ rfl]) (fun p hp => ?_) h.width (fun j => ?_),
    fun a ha => congrArg q (hout a ha), min ε₁ (1 / 2), W', lt_min hε₁ (by norm_num), hW', hKW',
    hW'W, fun s hs w hw => ?_⟩
  · refine ⟨fun h1 => ?_, fun h1 => by rw [htop a h1]; exact h1⟩
    rwa [Ψ.injective (htop (Ψ a) h1)] at h1
  · -- the lines over the marked points
    refine ⟨id, bijOn_id _, fun v hv => ?_⟩
    have hnear : ∀ᶠ y in 𝓝 (v, p.pt), Φ y = y := by
      have hc : IsCompact (slabParam 1 (-1) (P.capCoord i b) '' K) :=
        hK.image_of_continuousOn fun z hz => (((continuous_const.add
          (continuous_const.mul continuous_fst)).continuousAt).prodMk
          ((ArcPairs.contMDiffAt_capCoord (hWb (hKsub hz).2)).continuousAt.comp
            continuousAt_snd)).continuousWithinAt
      refine eventually_of_mem (hc.isClosed.isOpen_compl.mem_nhds ?_) fun y hy => hΦout y hy
      rintro ⟨z, hz, e⟩
      have e1 : 1 + -1 * z.1 = v := congrArg Prod.fst e
      have e2 : P.capCoord i b z.2 = p.pt := congrArg Prod.snd e
      have hpole : p.pt ∈ P.centres := ⟨(i, b), by
        rw [← e2]
        exact congrArg (P.cap i b)
          (P.mark_unique i b _ (capPoint_mem (hWb (hKsub hz).2)).1 p hp e2.symm).symm⟩
      exact hv.2 (by linarith [(hKsub hz).1.2]) hpole
    refine ⟨((continuous_id.prodMk continuous_const).continuousAt.eventually hnear).mono
        fun t ht => ht, ⟨1, one_pos, hasDerivAt_id v⟩, 1, one_pos, ?_⟩
    have e : (fun y => (Φ (v, y)).2) =ᶠ[𝓝 p.pt] id :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hnear).mono
        fun y hy => congrArg Prod.snd hy
    rw [e.mfderiv_eq, mfderiv_id, one_smul]
    rfl
  · -- the coupons
    have hsq : ∀ (X : Type) (r : Icc (0 : ℝ) 1 × S.surface.carrier → X) (a : unitSquare),
        P.couponSquare r δ j a = r (P.couponSquare id δ j a) := fun X r a => by
      simp only [ArcPairs.couponSquare]
      split_ifs <;> rfl
    have hother : ∀ a : unitSquare, (j ≠ i ∨ side b * ((a : ℝ × ℝ).2 - 1 / 2) ≤ 0) →
        Ψ (P.couponSquare id δ j a) = P.couponSquare id δ j a := by
      intro a ha
      have hw : meridianPt (δ * ((a : ℝ × ℝ).1 - 1 / 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        discSegment_subset_ball h.width (mem_image_of_mem _ ⟨by nlinarith [a.2.1.1],
          by nlinarith [a.2.1.2]⟩)
      rw [ArcPairs.couponSquare_eq_capSide]
      split_ifs with hle <;> rw [ArcPairs.capSide_eq_depth, id_eq]
      · by_cases hb : j = i ∧ false = b
        · obtain ⟨rfl, rfl⟩ := hb
          rcases ha with ha | ha
          · exact absurd rfl ha
          rw [side_false] at ha
          refine htop _ ?_
          rw [ArcPairs.capDepth_fst ⟨by linarith, by linarith [a.2.2.1]⟩]
          linarith
        · refine hout _ (Or.inr ?_)
          rintro ⟨w, hwb, e⟩
          obtain ⟨e1, e2, -⟩ := (ArcPairs.capCoord_eq_iff hwb hw).1 e
          exact hb ⟨e1.symm, e2.symm⟩
      · refine hout _ (Or.inr ?_)
        rintro ⟨w, hwb, e⟩
        obtain ⟨rfl, rfl, -⟩ := (ArcPairs.capCoord_eq_iff hwb hw).1 e
        rcases ha with ha | ha
        · exact ha rfl
        rw [side_true] at ha
        linarith
    by_cases hji : j = i
    swap
    · refine ⟨Homeomorph.refl _, fun a => ?_, fun a => ⟨Iff.rfl, Iff.rfl⟩,
        fun _ _ _ _ hle => hle⟩
      rw [hsq, hsq (r := q), Function.comp_apply, hother a (Or.inl hji)]
      rfl
    subst hji
    refine ⟨ρ, fun a => ?_, hρb, fun a a' he hbd hle => ?_⟩
    · rw [hsq, hsq (r := q), Function.comp_apply]
      refine congrArg q ?_
      by_cases hlo : side b * ((a : ℝ × ℝ).2 - 1 / 2) ≤ 0
      · rw [hρ2 a hlo, hother a (Or.inr hlo)]
      rw [not_le] at hlo
      set s := side b * ((a : ℝ × ℝ).2 - 1 / 2) / 2 with hs
      set x := δ * ((a : ℝ × ℝ).1 - 1 / 2) with hx
      have hsb : side b * side b = 1 := side_mul_self b
      have hpt : ∀ (c : unitSquare) (t y : ℝ), 0 < t → t ≤ 1 / 4 →
          (c : ℝ × ℝ) = (y / δ + 1 / 2, 1 / 2 + 2 * side b * t) →
          P.couponSquare id δ j c = P.capDepth j b (t, meridianPt y) := by
        intro c t y ht ht' hc
        rw [ArcPairs.couponSquare_eq_capSide, hc]
        have hy : δ * (y / δ + 1 / 2 - 1 / 2) = y := by field_simp; ring
        cases b
        · rw [side_false, if_pos (by dsimp only; linarith), hy,
            show 1 / 4 - (1 / 2 + 2 * -1 * t) / 2 = t by ring, ArcPairs.capSide_eq_depth, id_eq]
        · rw [side_true, if_neg (by dsimp only; linarith), hy,
            show (1 / 2 + 2 * 1 * t - 1 / 2) / 2 = t by ring, ArcPairs.capSide_eq_depth, id_eq]
      have hs' : s ∈ Ioc (0 : ℝ) (1 / 4) := by
        refine ⟨by rw [hs]; linarith, ?_⟩
        rw [hs]
        cases b <;> simp only [side_false, side_true] <;> linarith [a.2.2.1, a.2.2.2]
      have hxI : x ∈ Icc (-(δ / 2)) (δ / 2) :=
        ⟨by rw [hx]; nlinarith [a.2.1.1], by rw [hx]; nlinarith [a.2.1.2]⟩
      have hm := hkmer (G := Γ) (hkeep s hs'.1.le x hxI).1
      rw [hpt a s x hs'.1 hs'.2 (Prod.ext (by rw [hx]; field_simp; ring)
          (by rw [hs]; linear_combination (-((a : ℝ × ℝ).2 - 1 / 2)) * hsb)),
        hcap _ ⟨hs'.1.le, by linarith [hs'.2]⟩ (hW'W (hW'seg x hxI)), hm,
        hpt (ρ a) _ _ ?_ (hdepth _ ⟨hs'.1.le, hs'.2⟩).2 (hρ1 a hlo.le _ rfl)]
      exact sign_eq_one_iff.1 (by
        show SignType.sign (Γ (s, meridianPt x)).1 = 1
        rw [hsign]; exact sign_pos hs'.1)
    · rw [hρ3 a hbd, hρ3 a' (he ▸ hbd)]
      exact hle
  · have hs1 : s ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.1, by linarith [hs.2, min_le_right ε₁ (1 / 2 : ℝ)]⟩
    rw [P.capSide_eq_depth, P.capSide_eq_depth, Function.comp_apply, hcap _ hs1 (hW'W hw),
      hΓg s w (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_le (min_le_left _ _)) hw]

/-- Both sides of one disc made straight. -/
theorem exists_disc_normal_one (h : IsGluingParam P glue N q δ) (i : Fin P.num) :
    ∃ q', IsGluingParam P glue N q' δ ∧
      (∀ a, (a.1 : ℝ) ≤ 3 / 4 ∨ (∀ b, a.2 ∉ P.capCoord i b '' ball 0 1) → q' a = q a) ∧
      ∃ (β : ℝ × EuclideanSpace ℝ (Fin 2) → N.toBordismB.carrier) (ε : ℝ)
        (W : Set (EuclideanSpace ℝ (Fin 2))),
        0 < ε ∧ IsOpen W ∧ discSegment δ ⊆ W ∧ W ⊆ ball 0 1 ∧ InjOn β (Ioo (-ε) ε ×ˢ W) ∧
        (∀ z ∈ Ioo (-ε) ε ×ˢ W,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞ β z) ∧
        ∀ b, ∀ s ∈ Ico 0 ε, ∀ w ∈ W, P.capSide q' i b (s, w) = β (side b * s, w) := by
  obtain ⟨β, g, ε, W, hε, hW, hKW, hWb, hinj, hloc, hgerm⟩ := h.exists_discGerm i
  have hsegs : ∀ b, ∀ s ∈ Ico 0 ε, ∀ w ∈ discSegment δ, (g b (s, w)).2 ∈ discSegment δ ∧
      ((w = meridianPt (-(δ / 2)) ∨ w = meridianPt (δ / 2)) → (g b (s, w)).2 = w) :=
    fun b s hs w hw => ⟨((hgerm b).2.2.2 s hs w (hKW hw)).2.2.2.1 hw,
      ((hgerm b).2.2.2 s hs w (hKW hw)).2.2.2.2⟩
  obtain ⟨q₁, h₁, hkeep₁, ε₁, W₁, hε₁, hW₁, hKW₁, hW₁W, he₁⟩ := h.exists_sidePush i true hε hW hKW
    hWb (hgerm true).1 (hgerm true).2.1 (hgerm true).2.2.1 (hsegs true)
  obtain ⟨q₂, h₂, hkeep₂, ε₂, W₂, hε₂, hW₂, hKW₂, hW₂W, he₂⟩ := h₁.exists_sidePush i false hε hW
    hKW hWb (hgerm false).1 (hgerm false).2.1 (hgerm false).2.2.1 (hsegs false)
  have hsame : ∀ {X : Type} {r r' : Icc (0 : ℝ) 1 × S.surface.carrier → X} {c d : Bool}, c ≠ d →
      (∀ a, (a.1 : ℝ) ≤ 3 / 4 ∨ a.2 ∉ P.capCoord i c '' ball 0 1 → r' a = r a) →
      ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), z.2 ∈ ball 0 1 →
        P.capSide r' i d z = P.capSide r i d z := by
    intro X r r' c d hcd hr z hz
    rw [P.capSide_eq_depth, P.capSide_eq_depth]
    refine hr _ (Or.inr ?_)
    rintro ⟨w, hw, e⟩
    exact hcd ((ArcPairs.capCoord_eq_iff hw hz).1 e).2.1
  refine ⟨q₂, h₂, fun a ha => ?_, β, min ε (min ε₁ ε₂), W₁ ∩ W₂,
    lt_min hε (lt_min hε₁ hε₂), hW₁.inter hW₂, subset_inter hKW₁ hKW₂,
    inter_subset_left.trans (hW₁W.trans hWb), hinj.mono ?_, fun z hz => hloc z ?_,
    fun b s hs w hw => ?_⟩
  · rw [hkeep₂ a (ha.imp_right fun h => h false), hkeep₁ a (ha.imp_right fun h => h true)]
  · exact prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
      (inter_subset_left.trans hW₁W)
  · exact prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
      (inter_subset_left.trans hW₁W) hz
  · obtain ⟨hs0, hs2⟩ := hs
    simp only [lt_min_iff] at hs2
    obtain ⟨-, hball, hmeet, -, -⟩ := (hgerm b).2.2.2 s ⟨hs0, hs2.1⟩ w (hW₁W hw.1)
    cases b
    · rw [he₂ s ⟨hs0, hs2.2.2⟩ w hw.2, hsame (by decide) hkeep₁ _ hball, hmeet]
    · rw [hsame (by decide) hkeep₂ _ (hWb (hW₁W hw.1)), he₁ s ⟨hs0, hs2.2.1⟩ w hw.1, hmeet]

/-- **All discs made straight.** -/
theorem exists_disc_normal (h : IsGluingParam P glue N q δ) :
    ∃ q', IsGluingParam P glue N q' δ ∧
      (∀ a, (a.1 : ℝ) ≤ 3 / 4 ∨ a.2 ∉ P.openCaps → q' a = q a) ∧
      ∀ i, ∃ (β : ℝ × EuclideanSpace ℝ (Fin 2) → N.toBordismB.carrier) (ε : ℝ)
        (W : Set (EuclideanSpace ℝ (Fin 2))),
        0 < ε ∧ IsOpen W ∧ discSegment δ ⊆ W ∧ W ⊆ ball 0 1 ∧ InjOn β (Ioo (-ε) ε ×ˢ W) ∧
        (∀ z ∈ Ioo (-ε) ε ×ˢ W,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞ β z) ∧
        ∀ b, ∀ s ∈ Ico 0 ε, ∀ w ∈ W, P.capSide q' i b (s, w) = β (side b * s, w) := by
  suffices ∀ I : Finset (Fin P.num), ∃ q', IsGluingParam P glue N q' δ ∧
      (∀ a, (a.1 : ℝ) ≤ 3 / 4 ∨ a.2 ∉ P.openCaps → q' a = q a) ∧
      ∀ i ∈ I, ∃ (β : ℝ × EuclideanSpace ℝ (Fin 2) → N.toBordismB.carrier) (ε : ℝ)
        (W : Set (EuclideanSpace ℝ (Fin 2))),
        0 < ε ∧ IsOpen W ∧ discSegment δ ⊆ W ∧ W ⊆ ball 0 1 ∧ InjOn β (Ioo (-ε) ε ×ˢ W) ∧
        (∀ z ∈ Ioo (-ε) ε ×ˢ W,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞ β z) ∧
        ∀ b, ∀ s ∈ Ico 0 ε, ∀ w ∈ W, P.capSide q' i b (s, w) = β (side b * s, w) by
    obtain ⟨q', h', hq, hall⟩ := this Finset.univ
    exact ⟨q', h', hq, fun i => hall i (Finset.mem_univ i)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨q, h, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j I hj ih =>
    obtain ⟨q₁, h₁, hq₁, hI⟩ := ih
    obtain ⟨q₂, h₂, hq₂, hnew⟩ := h₁.exists_disc_normal_one j
    refine ⟨q₂, h₂, fun a ha => ?_, fun i hi => ?_⟩
    · refine (hq₂ a (ha.imp_right fun hn b => ?_)).trans (hq₁ a ha)
      rintro ⟨w, hw, e⟩
      exact hn (e ▸ ArcPairs.capCoord_mem_openCaps hw)
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact hnew
    obtain ⟨β, ε, W, hε, hW, hKW, hWb, hinj, hloc, hb⟩ := hI i hi'
    refine ⟨β, ε, W, hε, hW, hKW, hWb, hinj, hloc, fun b s hs w hw => ?_⟩
    rw [← hb b s hs w hw, P.capSide_eq_depth, P.capSide_eq_depth]
    refine hq₂ _ (Or.inr fun c => ?_)
    rintro ⟨u, hu, e⟩
    exact hj (((ArcPairs.capCoord_eq_iff hu (hWb hw)).1 e).1 ▸ hi')

end IsGluingParam

end DefectTQFT.FRS

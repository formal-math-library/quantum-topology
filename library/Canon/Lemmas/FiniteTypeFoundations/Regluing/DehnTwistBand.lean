/-
Dehn twists of a surface in the splitting surface are twists along bands.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Basic
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided
import Canon.Surface.PositiveDehnTwist

/-!
# Bands of Dehn twists

A surface embedded in the surface of a Heegaard splitting carries the annulus of a Dehn twist to
a band of the splitting surface, and the twist extended by the identity is the twist along that
band: with one turn for the right-handed twist and minus one turn for the positive twist.

## Main results

* `exists_isTwistBand_of_isDehnTwist`, `exists_isTwistBand_of_isPositiveDehnTwist`.
-/

open Set Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

open Surface.AnnulusTwist (twist twist_apply)

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
  {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)}

/-- The inside of an embedded band is open in the surface of a Heegaard splitting. -/
theorem isOpen_image_openBand (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (hb : IsEmbedding b) :
    IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}) := by
  let f : Circle × Ioo (0 : ℝ) 1 → ↥(H₁ ∩ H₂) := fun p =>
    b (p.1, inclusion Ioo_subset_Icc_self p.2)
  have hf : Continuous f := hb.continuous.comp
    (continuous_fst.prodMk ((continuous_inclusion Ioo_subset_Icc_self).comp continuous_snd))
  have hinj : Injective f := fun p q e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hb.injective e)
    exact Prod.ext e₁ (inclusion_injective Ioo_subset_Icc_self e₂)
  have hop : IsOpenMap f := Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin 1) × ℝ) (F := EuclideanSpace ℝ (Fin 2)) (ι := id)
    (by simp [finrank_prod]) continuous_id injective_id
    (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod
      (@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ _
        isOpen_Ioo.isOpenEmbedding_subtypeVal ⟨p.2⟩), mem_chart_source _ _, mem_univ _⟩)
    (exists_surface_chart h) hf hinj
  convert hop.isOpen_range using 1
  ext x
  constructor
  · rintro ⟨⟨z, s⟩, hs, rfl⟩
    exact ⟨(z, ⟨s, hs⟩), rfl⟩
  · rintro ⟨⟨z, s⟩, rfl⟩
    exact ⟨_, s.2, rfl⟩

/-- The twist along a band, the identity outside it. -/
def bandTwist (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (k : ℤ) : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂) :=
  extend b (b ∘ twist (k : ℝ)) id

omit [TopologicalSpace M] [T2Space M] in
/-- Twists along a band compose by adding the turns. -/
theorem bandTwist_bandTwist (hb : Injective b) (k l : ℤ) (x : ↥(H₁ ∩ H₂)) :
    bandTwist b k (bandTwist b l x) = bandTwist b (k + l) x := by
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    simp only [bandTwist, hb.extend_apply, comp_apply, Int.cast_add]
    rw [Surface.AnnulusTwist.twist_add]
    rfl
  · simp only [bandTwist, extend_apply' _ _ _ (show ¬∃ p, b p = x from hx), id]

omit [TopologicalSpace M] [T2Space M] in
/-- No turn is the identity. -/
theorem bandTwist_zero (hb : Injective b) (x : ↥(H₁ ∩ H₂)) : bandTwist b 0 x = x := by
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    simp [bandTwist, hb.extend_apply, Surface.AnnulusTwist.twist_zero]
  · exact extend_apply' _ _ _ hx

/-- The twist along a band of a Heegaard surface is continuous. -/
theorem continuous_bandTwist (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (hb : IsEmbedding b)
    (k : ℤ) : Continuous (bandTwist b k) := by
  have hcl : IsClosed (range b) := (isCompact_range hb.continuous).isClosed
  rw [← continuousOn_univ,
    show (univ : Set ↥(H₁ ∩ H₂)) = range b ∪ (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1})ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ range b)).imp id
        fun hx ⟨p, _, e⟩ => hx ⟨p, e⟩).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl (isOpen_image_openBand h hb).isClosed_compl
  · rw [← image_univ, hb.isInducing.continuousOn_image_iff]
    refine (hb.continuous.comp (twist (k : ℝ)).continuous).continuousOn.congr fun p _ => ?_
    exact hb.injective.extend_apply _ _ p
  · refine continuousOn_id.congr fun x hx => ?_
    by_cases hr : x ∈ range b
    · obtain ⟨⟨z, s⟩, rfl⟩ := hr
      show bandTwist b k (b (z, s)) = b (z, s)
      rw [bandTwist, hb.injective.extend_apply, comp_apply, twist_apply]
      have h01 : (s : ℝ) = 0 ∨ (s : ℝ) = 1 := by
        rcases s.2.1.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        rcases s.2.2.eq_or_lt with h1 | h1
        · exact Or.inr h1
        exact absurd (mem_image_of_mem b
          (show (z, s) ∈ {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} from ⟨h0, h1⟩)) hx
      congr 2
      rcases h01 with h0 | h0
      · simp [Surface.AnnulusTwist.profile_of_le (show (s : ℝ) ≤ 1 / 3 by rw [h0]; norm_num)]
      · rw [Surface.AnnulusTwist.profile_of_ge (show 2 / 3 ≤ (s : ℝ) by rw [h0]; norm_num),
          mul_one, Circle.exp_eq_one.2 ⟨k, by ring⟩, mul_one]
    · exact extend_apply' _ _ _ hr

/-- The twist along a band of a Heegaard surface, as a homeomorphism. -/
def bandTwistHomeomorph (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (hb : IsEmbedding b) (k : ℤ) :
    ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂) where
  toFun := bandTwist b k
  invFun := bandTwist b (-k)
  left_inv x := by rw [bandTwist_bandTwist hb.injective, neg_add_cancel, bandTwist_zero hb.injective]
  right_inv x := by
    rw [bandTwist_bandTwist hb.injective, add_neg_cancel, bandTwist_zero hb.injective]
  continuous_toFun := continuous_bandTwist h hb k
  continuous_invFun := continuous_bandTwist h hb (-k)

/-- Twisting along an embedded band of a Heegaard surface is a twist of that band. -/
theorem isTwistBand_bandTwist (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (hb : IsEmbedding b)
    (k : ℤˣ) : IsTwistBand b k (bandTwist b k) :=
  ⟨hb, isOpen_image_openBand h hb, fun p => hb.injective.extend_apply _ _ p,
    fun _ hx => extend_apply' _ _ _ hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {C : Set S} {φ : Surface.Mod o (∅ : Set S)} {e : S → M}

/-- A right-handed twist of a surface embedded in a Heegaard surface is, extended by the
identity, the twist by one turn along the band which its annulus gives; its inverse is the twist
by minus one turn along the same band. -/
theorem exists_isTwistBand_of_isDehnTwist (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂) (hφ : Surface.IsDehnTwist o ∅ C φ) :
    ∃ (bS : Circle × Icc (0 : ℝ) 1 → S) (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)),
      IsEmbedding bS ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ bS ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o bS ∧
      bS '' {p | (p.2 : ℝ) = 1 / 2} = C ∧ (∀ p, (b p : M) = e (bS p)) ∧
      ∀ k : ℤˣ, ∃ (f : Surface.diffeoGroup o (∅ : Set S)) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)),
        QuotientGroup.mk f = φ ^ (k : ℤ) ∧
        (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x)) ∧
        (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y) ∧ IsTwistBand b k ψ := by
  obtain ⟨bS, f, hbS, hsm, hor, -, hcore, hfb, hfout, rfl⟩ := hφ
  let e' : S → ↥(H₁ ∩ H₂) := fun x => ⟨e x, he' (mem_range_self x)⟩
  have hee : IsEmbedding e' := he.codRestrict _ _
  let b := e' ∘ bS
  have hb : IsEmbedding b := hee.comp hbS
  refine ⟨bS, b, hbS, hsm, hor, hcore, fun p => rfl, fun k => ?_⟩
  have hpow : ∀ x, ((f : S ≃ₜ S) ^ (k : ℤ)) x = extend bS (bS ∘ twist ((k : ℤ) : ℝ)) id x := by
    intro x
    by_cases hx : x ∈ range bS
    · obtain ⟨p, rfl⟩ := hx
      rw [hbS.injective.extend_apply, comp_apply]
      rcases Int.units_eq_one_or k with rfl | rfl
      · simp only [Units.val_one, zpow_one, Int.cast_one]
        exact hfb p
      · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, Int.cast_neg, Int.cast_one]
        rw [Homeomorph.inv_def, Homeomorph.symm_apply_eq, hfb]
        congr 1
        rw [← Homeomorph.mul_apply, ← Surface.AnnulusTwist.twist_add, add_neg_cancel,
          Surface.AnnulusTwist.twist_zero, Homeomorph.one_apply]
    · rw [extend_apply' _ _ _ (show ¬∃ p, bS p = x from hx)]
      rcases Int.units_eq_one_or k with rfl | rfl
      · simpa using hfout x hx
      · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
        rw [Homeomorph.inv_def, Homeomorph.symm_apply_eq]
        exact (hfout x hx).symm
  refine ⟨f ^ (k : ℤ), bandTwistHomeomorph h hb k, rfl,
    fun y x hy => ?_, fun y hy => ?_, isTwistBand_bandTwist h hb k⟩
  · obtain rfl : y = e' x := Subtype.ext hy
    show (bandTwist b k (e' x) : M) = e (((f ^ (k : ℤ) : Surface.diffeoGroup o _) : S ≃ₜ S) x)
    rw [SubgroupClass.coe_zpow, hpow]
    by_cases hx : x ∈ range bS
    · obtain ⟨p, rfl⟩ := hx
      rw [bandTwist, show e' (bS p) = b p from rfl, hb.injective.extend_apply,
        hbS.injective.extend_apply]
      rfl
    · rw [extend_apply' _ _ _ (show ¬∃ p, bS p = x from hx), bandTwist,
        extend_apply' (f := b) _ _ (e' x) (fun ⟨p, hp⟩ => hx ⟨p, hee.injective hp⟩)]
      rfl
  · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hy ⟨bS p, congrArg Subtype.val hp⟩

/-- A positive twist of a surface embedded in a Heegaard surface is, extended by the identity,
the twist by minus one turn along the band of its annulus. -/
theorem exists_isTwistBand_of_isPositiveDehnTwist (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂) (hφ : Surface.IsPositiveDehnTwist o ∅ C φ) :
    ∃ (bS : Circle × Icc (0 : ℝ) 1 → S) (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)),
      IsEmbedding bS ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ bS ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o bS ∧
      bS '' {p | (p.2 : ℝ) = 1 / 2} = C ∧ (∀ p, (b p : M) = e (bS p)) ∧
      ∀ k : ℤˣ, ∃ (f : Surface.diffeoGroup o (∅ : Set S)) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)),
        QuotientGroup.mk f = φ ^ (k : ℤ) ∧
        (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x)) ∧
        (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y) ∧ IsTwistBand b (-k) ψ := by
  obtain ⟨bS, b, h₁, h₂, h₃, h₄, h₅, hk⟩ := exists_isTwistBand_of_isDehnTwist h he he' hφ
  refine ⟨bS, b, h₁, h₂, h₃, h₄, h₅, fun k => ?_⟩
  obtain ⟨f, ψ, hf, hψ, hψ', hT⟩ := hk (-k)
  refine ⟨f, ψ, hf.trans ?_, hψ, hψ', hT⟩
  rw [Units.val_neg, zpow_neg, inv_zpow, inv_inv]

end FiniteTypeFoundations.Regluing

import Canon.Lemmas.AdicSpace.DiscreteField
import Canon.Lemmas.AdicSpace.NormPoint

/-!
# The adic spectrum of a nonarchimedean field is a sheafy point

For a nonarchimedean field `K` with its closed unit ball `K°`, the adic spectrum `Spa(K, K°)` is
the single point given by the norm, the rings `K⟨T/s⟩` of its empty rational subsets are zero,
and so `(K, K°)` is sheafy.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Limits Filter Topology

universe u

namespace Spa.NonarchimedeanField

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Every point of `Spa(K, K°)` is the norm: `|a(x)| ≤ |b(x)|` means `‖a‖ ≤ ‖b‖`. -/
theorem vle_iff (x : Spa (NonarchimedeanField.huberPair K)) (a b : K) :
    x.1.vle a b ↔ ‖a‖ ≤ ‖b‖ := by
  refine ⟨fun h => not_lt.1 fun hlt => not_vle_of_norm_lt x hlt h, fun h => ?_⟩
  by_cases hb : b = 0
  · rw [hb, norm_zero] at h
    rw [hb, norm_eq_zero.1 (le_antisymm h (norm_nonneg a))]
    exact @ValuativeRel.vle_refl K _ x.1 0
  · have h1 : ‖a / b‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg b)
    have h2 := @ValuativeRel.mul_vle_mul_left K _ x.1 _ _ (x.2.2 (a / b) h1) b
    rwa [div_mul_cancel₀ a hb, one_mul] at h2

/-- `Spa(K, K°)` has at most one point. -/
instance subsingleton_spa : Subsingleton (Spa (NonarchimedeanField.huberPair K)) :=
  ⟨fun x y => Subtype.ext (ValuativeRel.ext (funext fun a => funext fun b =>
    propext ((vle_iff x a b).trans (vle_iff y a b).symm)))⟩

/-- `Spa(K, K°)` has a point, the norm. -/
instance nonempty_spa : Nonempty (Spa (NonarchimedeanField.huberPair K)) :=
  ⟨normPoint _⟩

/-- The topology of `Spa(K, K°)` is indiscrete. -/
theorem isTop_topology : (TopCat.of (Spa (NonarchimedeanField.huberPair K))).str = ⊤ := by
  refine top_unique fun s _ => ?_
  rw [TopologicalSpace.isOpen_top_iff]
  rcases (Set.subsingleton_of_subsingleton (s := s)).eq_empty_or_singleton with h | ⟨x, h⟩
  · exact Or.inl h
  · exact Or.inr (h.trans (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ rfl))

omit [IsUltrametricDist K] in
/-- If `‖s‖ < ‖t‖` for some `t ∈ T`, then `1` lies in every neighbourhood of `0` in `K(T/s)`:
`(s/t)ⁿ → 0`, the powers of `t/s` are bounded, and `(s/t)ⁿ (t/s)ⁿ = 1`. -/
theorem one_specializes_zero {p : Spa.RationalPresentation K} {t : K} (ht : t ∈ p.T)
    (hst : ‖p.s‖ < ‖t‖) : (1 : p.AwayRing) ⤳ 0 := by
  rw [specializes_iff_pure]
  show pure 1 ≤ @nhds _ (sInf (RingTopology.toTopologicalSpace '' _)) 0
  rw [nhds_sInf]
  refine le_iInf₂ fun _ hτ => ?_
  obtain ⟨τ, ⟨-, hcont, hpb⟩, rfl⟩ := hτ
  let : TopologicalSpace (Localization.Away p.s) := τ.toTopologicalSpace
  show pure (1 : Localization.Away p.s) ≤ 𝓝 0
  intro W hW
  rw [Filter.mem_pure]
  have ht0 : t ≠ 0 := fun h => by
    rw [h, norm_zero] at hst
    exact (norm_nonneg _).not_gt hst
  obtain ⟨V, hV, hVW⟩ := hpb t ht W hW
  have hlt : ‖p.s * t⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 ht0)]
    exact hst
  have htend := (hcont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt)
  rw [map_zero] at htend
  obtain ⟨n, hn⟩ := (htend.eventually hV).exists
  have key := hVW _ hn _ ⟨n, rfl⟩
  simp only [Function.comp_apply, map_pow, ← mul_pow] at key
  rwa [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one,
    IsLocalization.mk'_self, one_pow] at key

/-- `𝒪(∅) = 0` on the adic spectrum of a Huber pair `(K, K⁺)` of a nonarchimedean field: a
presentation `(T, s)` with `U(T/s) = ∅` has `s = 0` or `‖s‖ < ‖t‖` for some `t ∈ T`. -/
theorem zero_eq_one_structureSections_empty (P : HuberPair K) :
    (0 : Spa.structureSections P ∅) = 1 := by
  refine Subtype.ext (funext fun p => ?_)
  change UniformSpace.Completion.coeRingHom (0 : p.1.AwayRing) =
    UniformSpace.Completion.coeRingHom 1
  rcases (rationalOpen_eq_empty_iff P p.1.T p.1.s).1 (Set.subset_empty_iff.1 p.2) with
    hs | ⟨t, ht, hst⟩
  · have : Subsingleton p.1.AwayRing :=
      IsLocalization.subsingleton (M := Submonoid.powers p.1.s) (S := Localization.Away p.1.s)
        ⟨1, by change p.1.s ^ 1 = 0; rw [pow_one, hs]⟩
    rw [Subsingleton.elim (0 : p.1.AwayRing) 1]
  · exact ((one_specializes_zero ht hst).map
      (UniformSpace.Completion.continuous_coe _)).eq.symm

variable (K) in
/-- The Huber pair `(K, K°)` of a nonarchimedean field is sheafy: its adic spectrum is a point
with indiscrete topology, and `𝒪(∅) = 0`. -/
theorem isSheafy : (NonarchimedeanField.huberPair K).IsSheafy :=
  have : Subsingleton (Spa.structureSections (NonarchimedeanField.huberPair K)
      ((⊥ : Opens (Spa (NonarchimedeanField.huberPair K))) :
        Set (Spa (NonarchimedeanField.huberPair K)))) :=
    subsingleton_of_zero_eq_one (zero_eq_one_structureSections_empty _)
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete isTop_topology _
    (TopCommRingCat.isTerminalOfSubsingleton (TopCommRingCat.of
      (Spa.structureSections (NonarchimedeanField.huberPair K)
        ((⊥ : Opens (Spa (NonarchimedeanField.huberPair K))) :
          Set (Spa (NonarchimedeanField.huberPair K))))))

end Spa.NonarchimedeanField

import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Checks.HigherBord.Submersion
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.StatementNotions.OpenModuli.SimplexMaps

/-!
# Families of submanifolds as manifolds

An element of the sheaf `D_d(-; n)` of Galatius, Madsen, Tillmann and Weiss at the extended simplex
is a submanifold of `|Δ^l|_e × ℝ × ℝ^(d - 1 + n)` whose projection to the extended simplex is a
submersion with fibres of dimension `d`, and whose projection to `|Δ^l|_e × ℝ` is proper.  These are
the families of `CobordismProgram.IsFamily`.

## Main results

* `CobordismProgram.isFamily_univ_iff`
-/

open Function HigherBord Manifold Set Topology
open scoped ContDiff

namespace CobordismProgram

variable {r d k l : ℕ}

/-- The differential of the inclusion of the extended simplex in the ambient space is injective, and
its image is the space of the directions of the simplex. -/
theorem injective_mfderiv_simplexVal (t : ExtSimplex l) :
    Injective (mfderiv (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) (Subtype.val : ExtSimplex l → _) t) ∧
      ∀ w, w ∈ simplexDirection l ↔
        ∃ u, mfderiv (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) (Subtype.val : ExtSimplex l → _) t u = w := by
  have hv : MDifferentiableAt (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) (Subtype.val : ExtSimplex l → _) t :=
    StatementNotions.OpenModuli.contMDiff_simplexVal.mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] Fin (l + 1) → ℝ :=
    (mfderiv (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) (Subtype.val : ExtSimplex l → _) t).toLinearMap
  have hinj : Injective D := by
    have h := mfderiv_comp t
      (StatementNotions.OpenModuli.contMDiff_simplexPoint.mdifferentiableAt (by simp)) hv
    rw [show StableMappingClass.Classifying.simplexPoint ∘ (Subtype.val : ExtSimplex l → _) = id
      from funext StableMappingClass.Classifying.simplexPoint_val, mfderiv_id] at h
    intro u v huv
    have h1 := DFunLike.congr_fun h u
    have h2 := DFunLike.congr_fun h v
    exact h1.trans ((congrArg _ huv).trans h2.symm)
  have hle : LinearMap.range D ≤ simplexDirection l := by
    rintro _ ⟨u, rfl⟩
    let L : (Fin (l + 1) → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
    have h := mfderiv_comp t L.mdifferentiableAt hv
    rw [show L ∘ (Subtype.val : ExtSimplex l → _) = fun _ => 1 from funext fun t => by
      simpa [L] using t.2, mfderiv_const, L.mfderiv_eq] at h
    have h1 := DFunLike.congr_fun h u
    have h2 : L (D u) = ∑ i, D u i := by simp [L]
    exact (mem_simplexDirection _).2 (h2.symm.trans h1.symm)
  have h : LinearMap.range D = simplexDirection l :=
    Submodule.eq_of_le_of_finrank_eq hle ((LinearMap.finrank_range_of_inj hinj).trans
      (finrank_euclideanSpace_fin.trans (finrank_simplexDirection_eq l).symm))
  exact ⟨hinj, fun w => (SetLike.ext_iff.1 h w).symm⟩

/-- A set of points of `ℝ^r × ℝ^k × |Δ^l|_e` whose projection to the last two factors is proper is
closed in the ambient space. -/
theorem isClosedEmbedding_toAmbient {M : Set (Total r k l)} (h : IsProperMap fun x : M => x.1.2) :
    IsClosedEmbedding fun x : M => x.1.toAmbient := by
  have hc : Continuous fun x : M => x.1.toAmbient :=
    Total.isInducing_toAmbient.continuous.comp continuous_subtype_val
  have hs : IsClosedEmbedding (Subtype.val : ExtSimplex l → Fin (l + 1) → ℝ) := by
    refine IsClosed.isClosedEmbedding_subtypeVal ?_
    exact isClosed_eq (by fun_prop) continuous_const
  refine .of_continuous_injective_isClosedMap hc
    (Total.toAmbient_injective.comp Subtype.val_injective) ?_
  exact (isProperMap_of_comp_of_t2 hc continuous_snd
    ((isProperMap_id.prodMap hs.isProperMap).comp h)).isClosedMap

/-- The projection of an embedded manifold to the extended simplex is submersive, in the sense of
local equations, where its differential is onto. -/
theorem isSubmersiveOnAt_iff_surjective_mfderiv {M : Set (Total r k l)}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (hM : ContMDiff (𝓡 d) 𝓘(ℝ, Ambient r k l) ∞ fun x : M => x.1.toAmbient)
    (hd : ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Ambient r k l) (fun x : M => x.1.toAmbient) x))
    (hc : IsClosedEmbedding fun x : M => x.1.toAmbient) (x : M) :
    IsSubmersiveOnAt d (Total.toAmbient '' M) (simplexProj r k l) (simplexDirection l)
      x.1.toAmbient ↔ Surjective (mfderiv (𝓡 d) (𝓡 l) (fun x : M => x.1.2.2) x) := by
  have h := Checks.isSubmersiveOnAt_range_iff hM hc hd x (simplexProj r k l) (simplexDirection l)
  rw [finrank_euclideanSpace_fin, ← image_eq_range] at h
  refine h.trans ?_
  let P : Ambient r k l →L[ℝ] Fin (l + 1) → ℝ := (ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _)
  have hf : ContMDiff (𝓡 d) (𝓡 l) ∞ fun x : M => x.1.2.2 :=
    (StatementNotions.OpenModuli.contMDiff_simplexPoint.comp (P.contMDiff.comp hM)).congr fun x =>
      (StableMappingClass.Classifying.simplexPoint_val x.1.2.2).symm
  obtain ⟨hinj, hmem⟩ := injective_mfderiv_simplexVal x.1.2.2
  have hval : ∀ u, simplexProj r k l (mfderiv (𝓡 d) 𝓘(ℝ, Ambient r k l)
      (fun x : M => x.1.toAmbient) x u) = mfderiv (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ)
        (Subtype.val : ExtSimplex l → _) x.1.2.2
          (mfderiv (𝓡 d) (𝓡 l) (fun x : M => x.1.2.2) x u) := by
    intro u
    have h1 := mfderiv_comp x P.mdifferentiableAt (hM.mdifferentiableAt (by simp) (x := x))
    have h2 := mfderiv_comp x
      (StatementNotions.OpenModuli.contMDiff_simplexVal.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp) (x := x))
    rw [P.mfderiv_eq] at h1
    exact DFunLike.congr_fun (h1.symm.trans h2) u
  simp only [hval]
  refine ⟨fun h v => ?_, fun h => ⟨fun u => (hmem _).2 ⟨_, rfl⟩, fun w hw => ?_⟩⟩
  · obtain ⟨u, hu⟩ := h.2 _ ((hmem _).2 ⟨v, rfl⟩)
    exact ⟨u, hinj hu⟩
  · obtain ⟨v, rfl⟩ := (hmem w).1 hw
    obtain ⟨u, rfl⟩ := h v
    exact ⟨u, rfl⟩

/-- **The families of submanifolds over all heights** are the elements of the source's sheaf: the
smooth submanifolds of `ℝ^r × ℝ^k × |Δ^l|_e` of dimension `d + l` whose projection to the extended
simplex is a submersion and whose projection to `ℝ^k × |Δ^l|_e` is proper. -/
theorem isFamily_univ_iff {M : Set (Total r k l)} :
    IsFamily d univ M ↔ IsProperMap (fun x : M => x.1.2) ∧
      ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (d + l))) M, IsManifold (𝓡 (d + l)) ∞ M ∧
        IsSmoothEmbedding (𝓡 (d + l)) 𝓘(ℝ, Ambient r k l) ∞ (fun x : M => x.1.toAmbient) ∧
        ∀ x, Surjective (mfderiv (𝓡 (d + l)) (𝓡 l) (fun x : M => x.1.2.2) x) := by
  constructor
  · intro h
    have hp : IsProperMap fun x : M => x.1.2 := by
      refine isProperMap_iff_isCompact_preimage.2
        ⟨continuous_snd.comp continuous_subtype_val, fun K hK => ?_⟩
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      convert h.isCompact_inter K (subset_univ K) hK using 1
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    have hc := isClosedEmbedding_toAmbient hp
    have hs : IsSubmanifold (d + l) (range fun x : M => x.1.toAmbient) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨-, c, F, hcd, hF, -⟩ := h.submersion x.1 x.2
      rw [image_eq_range] at hF
      exact ⟨c, F, hcd, hF⟩
    obtain ⟨_, hman, hM, hd, -⟩ := exists_chartedSpace_of_isSubmanifold hc.isEmbedding hs
    exact ⟨hp, _, hman, ⟨(isImmersion_iff_injective_mfderiv (by simp)).2 ⟨hM, hd⟩, hc.isEmbedding⟩,
      fun x => (isSubmersiveOnAt_iff_surjective_mfderiv hM hd hc x).1 (h.submersion x.1 x.2)⟩
  · rintro ⟨hp, _, hman, hM, hsub⟩
    refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x hx => ?_⟩
    · convert (hp.isCompact_preimage hK).image continuous_subtype_val using 1
      ext x
      exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩⟩
    · exact (isSubmersiveOnAt_iff_surjective_mfderiv hM.contMDiff
        (hM.isImmersion.injective_mfderiv (by simp)) (isClosedEmbedding_toAmbient hp) ⟨x, hx⟩).2
          (hsub ⟨x, hx⟩)

end CobordismProgram

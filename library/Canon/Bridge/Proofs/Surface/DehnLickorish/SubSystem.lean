/-
The twists of a system generate the mapping class group of the surface cut along its first curve.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Surface.HumphriesSystem

/-!
# A system of one genus less on the capped surface

Let a subgroup of the mapping class group contain the twists of a system of genus `g ≥ 2`. One of
its classes carries `c (2 g)` to `c 1`; it carries the curves of the labels of genus `g - 1` to
curves off `c 1`, which form a system on the surface cut along `c 1` and capped. Hence, if such
systems generate in genus `g - 1`, every class of the capped surface is that of a capped member of
the subgroup.

## Main results

* `Surface.DehnLickorish.exists_mem_mk_capHom_eq_of_image`: for a diffeomorphism carrying
  `c (2 g)` to `c 1` and twists about the images of the smaller labels in the subgroup.
* `Surface.DehnLickorish.exists_mem_mk_capHom_eq`: for the twists of the system.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace Surface.DehnLickorish

variable {S : ClosedOrientedManifold 2}

/-- Positive bands about one set have one twist class. -/
theorem twistClass_eq_of_range_core {e e' : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) e')
    (hp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e)
    (hp' : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e')
    (h : range (fun x : ℝ => e (x, 0)) = range fun x : ℝ => e' (x, 0)) (n : ℤ) :
    Band.twistClass S.orientation he n = Band.twistClass S.orientation he' n :=
  Band.twistClass_eq_of_range_eq Skein.Torus.planeOrientation
    finrank_euclideanSpace_fin (γ := he.parallel 0) (γ' := he'.parallel 0) h he hp (fun _ => rfl)
    he' hp' (fun _ => rfl) n

/-- A positive band about the image of the core of another under an element of the group has the
conjugate twist class. -/
theorem twistClass_eq_conj (R : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    {e b : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) (hb : IsAnnularBand (𝓡 2) b)
    (hp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e)
    (hbp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation b)
    (h : range (fun x : ℝ => e (x, 0)) =
      (R : S.carrier ≃ₜ S.carrier) '' range fun x : ℝ => b (x, 0)) :
    Band.twistClass S.orientation he 1 =
      MappingClassGroup.mk S.orientation ∅ R * Band.twistClass S.orientation hb 1 *
        (MappingClassGroup.mk S.orientation ∅ R)⁻¹ := by
  rw [twistClass_eq_of_range_core he (hb.comp_diffeomorphism R.2.1) hp
    (IsOrientationPreserving.comp R.2.2.1 hbp (R.2.1.1.mdifferentiable (by simp))
      (hb.contMDiff.mdifferentiable (by simp))) (h.trans (range_comp _ _).symm) 1,
    ← Band.conj_twistClass S.orientation hb 1 R]

/-- The labels of genus `g - 1` are labels of genus `g` other than `2 g`, and none of them meets
`2 g`. -/
theorem humphriesIndices_pred {g i : ℕ} (hg : 2 ≤ g) (hi : i ∈ humphriesIndices (g - 1)) :
    i ∈ humphriesIndices g ∧ i ≠ 2 * g ∧ ¬ humphriesMeets i (2 * g) := by
  unfold humphriesIndices at *
  unfold humphriesMeets
  rw [if_pos hg]
  split at hi <;> simp at hi ⊢ <;> omega

variable {g : ℕ} (H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier)))
  (c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier)

/-- If systems of genus `g - 1` generate, a diffeomorphism carries `c (2 g)` to `c 1` and the
twists about the images of the curves of genus `g - 1` are in the subgroup, every class of the
surface cut along `c 1` and capped comes from a member of the subgroup fixing the curve. -/
theorem exists_mem_mk_capHom_eq_of_image (hg : 2 ≤ g)
    (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    (R : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hRi : (R : S.carrier ≃ₜ S.carrier) '' (c (2 * g)).range = (c 1).range)
    (hR : ∀ i ∈ humphriesIndices (g - 1), ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e →
      range (fun x => e (x, 0)) = (R : S.carrier ≃ₜ S.carrier) '' (c i).range →
        Band.twistClass S.orientation he 1 ∈ H)
    (C : (c 1).CutAndCap)
    (hind : ∀ d : ℕ → SimpleClosedCurve (𝓡 2) C.surface.carrier,
      (∀ i ∈ humphriesIndices (g - 1), ∀ j ∈ humphriesIndices (g - 1), humphriesMeets i j →
        (d i).IsTransverse (d j) ∧ ((d i).range ∩ (d j).range).ncard = 1) →
      (∀ i ∈ humphriesIndices (g - 1), ∀ j ∈ humphriesIndices (g - 1), i ≠ j →
        ¬ humphriesMeets i j → Disjoint (d i).range (d j).range) →
      ∀ K : Subgroup (MappingClassGroup C.surface.orientation (∅ : Set C.surface.carrier)),
      (∀ i ∈ humphriesIndices (g - 1), ∀ (e : ℝ × ℝ → C.surface.carrier)
        (he : IsAnnularBand (𝓡 2) e),
        IsOrientationPreserving Skein.Torus.planeManifoldOrientation C.surface.orientation e →
        range (fun x => e (x, 0)) = (d i).range →
        Band.twistClass C.surface.orientation he 1 ∈ K) → K = ⊤)
    (x : MappingClassGroup C.surface.orientation (∅ : Set C.surface.carrier)) :
    ∃ h : (c 1).germStabilizer, MappingClassGroup.mk S.orientation ∅ h.1 ∈ H ∧
      MappingClassGroup.mk C.surface.orientation ∅ (C.capHom h) = x := by
  have hidx : ∀ {i}, i ≤ 2 * g → i ∈ humphriesIndices g := fun {i} hi => by
    rw [humphriesIndices, if_pos hg, Finset.mem_range]; omega
  let d₀ : ℕ → SimpleClosedCurve (𝓡 2) S.carrier := fun i =>
    (c i).mapDiffeomorph (Transitivity.toDiffeomorph R)
  have hd₀ : ∀ i, (d₀ i).range = (R : S.carrier ≃ₜ S.carrier) '' (c i).range := fun i =>
    (c i).range_mapDiffeomorph _
  have hoff : ∀ i ∈ humphriesIndices (g - 1), (d₀ i).range ⊆ (c 1).rangeᶜ := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := humphriesIndices_pred hg hi
    rw [hd₀, ← hRi, subset_compl_iff_disjoint_right]
    exact disjoint_image_of_injective (R : S.carrier ≃ₜ S.carrier).injective
      (hdisj i h1 _ (hidx le_rfl) h2 h3)
  -- the curves of the capped surface
  classical
  have hex : ∀ i : ℕ, ∃ δ : SimpleClosedCurve (𝓡 2) C.surface.carrier,
      i ∈ humphriesIndices (g - 1) →
        (∀ t, δ t = C.toFun (d₀ i t)) ∧ δ.range = C.toFun '' (d₀ i).range := fun i => by
    have h1 : 1 ∈ humphriesIndices (g - 1) := by
      unfold humphriesIndices; split <;> simp <;> omega
    by_cases hi : i ∈ humphriesIndices (g - 1)
    · exact (C.exists_curve_toFun (d₀ i) (hoff i hi)).imp fun δ h _ => h
    · exact (C.exists_curve_toFun (d₀ 1) (hoff 1 h1)).imp fun δ _ hi' => absurd hi' hi
  choose d hd using hex
  let K₀ : Subgroup (c 1).germStabilizer :=
    H.comap ((MappingClassGroup.mk S.orientation ∅).comp (c 1).germStabilizer.subtype)
  have hK : K₀.map ((MappingClassGroup.mk C.surface.orientation ∅).comp C.capHom) = ⊤ := by
    refine hind d (fun i hi j hj hij => ?_) (fun i hi j hj hne hij => ?_) _ fun i hi e he hp hr => ?_
    · obtain ⟨ht, h1⟩ := hmeet i (humphriesIndices_pred hg hi).1 j
        (humphriesIndices_pred hg hj).1 hij
      refine ⟨SimpleClosedCurve.CutAndCap.isTransverse_toFun (ht.mapDiffeomorph _)
        (hoff i hi) (hoff j hj) (hd i hi).1 (hd j hj).1, ?_⟩
      rw [(hd i hi).2, (hd j hj).2,
        SimpleClosedCurve.CutAndCap.ncard_inter_image_toFun (hoff i hi) (hoff j hj), hd₀, hd₀,
        ← image_inter (R : S.carrier ≃ₜ S.carrier).injective,
        ncard_image_of_injective _ (R : S.carrier ≃ₜ S.carrier).injective, h1]
    · rw [(hd i hi).2, (hd j hj).2]
      have h := hdisj i (humphriesIndices_pred hg hi).1 j (humphriesIndices_pred hg hj).1 hne hij
      refine disjoint_iff_inter_eq_empty.2 ?_
      rw [← C.leftInvOn.injOn.image_inter (hoff i hi) (hoff j hj), hd₀, hd₀,
        ← image_inter (R : S.carrier ≃ₜ S.carrier).injective, h.inter_eq, image_empty, image_empty]
    · -- a band about `c i`, moved by `R` and narrowed
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
        ⟨finrank_euclideanSpace_fin⟩
      obtain ⟨b, hb, hbc, hbp⟩ := (c i).exists_band S.orientation Skein.Torus.planeOrientation
      have hRb := hb.comp_diffeomorphism R.2.1
      have hRbp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation
          ((R : S.carrier ≃ₜ S.carrier) ∘ b) :=
        IsOrientationPreserving.comp R.2.2.1 hbp (R.2.1.1.mdifferentiable (by simp))
          (hb.contMDiff.mdifferentiable (by simp))
      have hRbc : ∀ t, ((R : S.carrier ≃ₜ S.carrier) ∘ b) (t, 0) = d₀ i t := fun t =>
        congrArg (R : S.carrier ≃ₜ S.carrier) (hbc t)
      have hmem : Band.twistClass S.orientation hRb 1 ∈ H := by
        exact hR i hi _ hRb hRbp ((congrArg range (funext hRbc)).trans (hd₀ i))
      obtain ⟨b', hb', hb'c, hb'off, -, hb'p, hb'cls⟩ :=
        SimpleClosedCurve.exists_band_off (γ := c 1) hRb fun t => by
          rw [hRbc]; exact hoff i hi ⟨t, rfl⟩
      refine ⟨⟨_, SimpleClosedCurve.twistDiffeo_mem_germStabilizer hb' hb'off 1⟩,
        ?_, ?_⟩
      · change Band.twistClass S.orientation hb' 1 ∈ H
        rw [hb'cls 1]
        exact hmem
      change MappingClassGroup.mk _ _ (C.capHom _) = _
      rw [SimpleClosedCurve.CutAndCap.capHom_twistDiffeo hb' hb'off]
      refine twistClass_eq_of_range_core _ he
        (SimpleClosedCurve.CutAndCap.isOrientationPreserving_toFun_comp hb' hb'off (hb'p hRbp))
        hp ?_ 1
      rw [hr, (hd i hi).2]
      rw [show (fun x : ℝ => (C.toFun ∘ b') (x, 0)) = C.toFun ∘ (d₀ i).toFun from
        funext fun t => congrArg C.toFun ((hb'c t).trans (hRbc t))]
      exact range_comp C.toFun (d₀ i).toFun
  obtain ⟨h, hh, rfl⟩ : x ∈ K₀.map ((MappingClassGroup.mk C.surface.orientation ∅).comp C.capHom) :=
    hK ▸ Subgroup.mem_top x
  exact ⟨h, hh, rfl⟩

/-- If systems of genus `g - 1` generate, every class of the surface cut along `c 1` and capped
comes from a member of the subgroup fixing the curve. -/
theorem exists_mem_mk_capHom_eq (hg : 2 ≤ g)
    (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    (hH : ∀ i ∈ humphriesIndices g, ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e →
      range (fun x => e (x, 0)) = (c i).range → Band.twistClass S.orientation he 1 ∈ H)
    (C : (c 1).CutAndCap)
    (hind : ∀ d : ℕ → SimpleClosedCurve (𝓡 2) C.surface.carrier,
      (∀ i ∈ humphriesIndices (g - 1), ∀ j ∈ humphriesIndices (g - 1), humphriesMeets i j →
        (d i).IsTransverse (d j) ∧ ((d i).range ∩ (d j).range).ncard = 1) →
      (∀ i ∈ humphriesIndices (g - 1), ∀ j ∈ humphriesIndices (g - 1), i ≠ j →
        ¬ humphriesMeets i j → Disjoint (d i).range (d j).range) →
      ∀ K : Subgroup (MappingClassGroup C.surface.orientation (∅ : Set C.surface.carrier)),
      (∀ i ∈ humphriesIndices (g - 1), ∀ (e : ℝ × ℝ → C.surface.carrier)
        (he : IsAnnularBand (𝓡 2) e),
        IsOrientationPreserving Skein.Torus.planeManifoldOrientation C.surface.orientation e →
        range (fun x => e (x, 0)) = (d i).range →
        Band.twistClass C.surface.orientation he 1 ∈ K) → K = ⊤)
    (x : MappingClassGroup C.surface.orientation (∅ : Set C.surface.carrier)) :
    ∃ h : (c 1).germStabilizer, MappingClassGroup.mk S.orientation ∅ h.1 ∈ H ∧
      MappingClassGroup.mk C.surface.orientation ∅ (C.capHom h) = x := by
  have hidx : ∀ {i}, i ≤ 2 * g → i ∈ humphriesIndices g := fun {i} hi => by
    rw [humphriesIndices, if_pos hg, Finset.mem_range]; omega
  obtain ⟨f, hf, hfi⟩ := Transitivity.exists_image_eq_of_system H hg hmeet hH (hidx le_rfl)
  -- `R` carries `c (2 g)` to `c 1`
  set R := f⁻¹ with hR
  have hRH : MappingClassGroup.mk S.orientation ∅ R ∈ H := by rw [map_inv]; exact inv_mem hf
  have hRi : (R : S.carrier ≃ₜ S.carrier) '' (c (2 * g)).range = (c 1).range := by
    rw [← hfi, hR]
    exact (f : S.carrier ≃ₜ S.carrier).symm_image_image _
  refine exists_mem_mk_capHom_eq_of_image H c hg hmeet hdisj R hRi (fun i hi e he hp hr => ?_) C
    hind x
  -- a band about `c i`, moved by `R`
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨b, hb, hbc, hbp⟩ := (c i).exists_band S.orientation Skein.Torus.planeOrientation
  rw [twistClass_eq_conj R he hb hp hbp (hr.trans (by rw [congrArg range (funext hbc)]; rfl))]
  exact mul_mem (mul_mem hRH (hH i (humphriesIndices_pred hg hi).1 b hb hbp
    (congrArg range (funext hbc)))) (inv_mem hRH)

end Surface.DehnLickorish

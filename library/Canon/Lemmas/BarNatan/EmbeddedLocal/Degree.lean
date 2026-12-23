/-
The degree of a dotted cobordism.
-/
import Canon.BarNatan.EmbeddedSphereRelation
import Canon.Khovanov.Mutation.Embedded
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlaneImplant
import Canon.Lemmas.BarNatan.Underlying.ClosedSphere
import Canon.Lemmas.BarNatan.Underlying.Genus
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasurePieces
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Evaluation

/-!
# The degree of a dotted cobordism

The degree of a dotted cobordism is its Euler characteristic, less two for each dot.  Cutting a neck
with a dot on one of the two caps, and leaving out a sphere with one dot, keep the degree.  Between
two given curves the degrees of the cobordisms without closed spheres are bounded.

## Main definitions and results

* `RefinedNotions.EmbeddedLocal.degree`: the degree.
* `RefinedNotions.EmbeddedLocal.eulerCharacteristic_caps`: cutting a neck.
* `RefinedNotions.EmbeddedLocal.eulerCharacteristic_sphere_window`: leaving out a sphere.
* `RefinedNotions.EmbeddedLocal.exists_eulerCharacteristic_le`: the bound.
-/

open Set Topology AlgebraicTopology BarNatan BarNatan.CylinderCobordism
open ComparisonTheorems.WehrliEmbedded

noncomputable section

namespace RefinedNotions.EmbeddedLocal

open FurtherNotions FurtherNotions.AnnularCobordism

section Euler

variable {F F' : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}

/-- **Cutting a neck** in a window raises the Euler characteristic by two. -/
theorem eulerCharacteristic_caps {N : ℕ} (hF : IsHomologyFinite F N) (he : IsOpenEmbedding e)
    (h : e ⁻¹' F = neck) (h' : e ⁻¹' F' = caps) (hout : F \ range e = F' \ range e) :
    eulerCharacteristic F' = eulerCharacteristic F + 2 := by
  obtain ⟨B, hBe, hB, hout', fA, fD, fI, hχ⟩ := exists_isCompact_core he h h' hout
  exact eulerCharacteristic_eq_add_two he.isOpen_range hB.isClosed hBe hout' hF fA fD fI hχ

/-- **A sphere** in a window adds two to the Euler characteristic. -/
theorem eulerCharacteristic_sphere_window {N : ℕ} (hF' : IsHomologyFinite F' N)
    (hc : IsClosed F') (he : IsOpenEmbedding e) (h : e ⁻¹' F = sphere) (h' : e ⁻¹' F' = ∅)
    (hout : F \ range e = F' \ range e) :
    eulerCharacteristic F = eulerCharacteristic F' + 2 := by
  have i : F ∩ range e = e '' sphere := by rw [← h, image_preimage_eq_inter_range]
  have i' : F' \ range e = F' := by
    rw [sdiff_eq_left, ← preimage_eq_empty_iff]
    exact h'
  have f₀ := isHomologyFinite_of_contractibleSpace (X := PUnit.{1})
  have fS := (f₀.prod_sphere 2).1.of_homeomorph ((Homeomorph.punitProd _).trans
    (sphereHomeomorph.symm.trans (he.isEmbedding.homeomorphImage sphere)))
  have hd : Disjoint F' (e '' sphere) := by
    rw [← i']
    exact disjoint_sdiff_left.mono_right (image_subset_range _ _)
  rw [← sdiff_union_inter F (range e), i, hout, i', eulerCharacteristic_union_of_isClosed hc
    (isCompact_sphere.image he.continuous).isClosed hd (hF'.mono (Nat.le_add_right N _))
    (fS.mono (Nat.le_add_left _ N)),
    ← eulerCharacteristic_eq_of_homeomorph (he.isEmbedding.homeomorphImage sphere),
    eulerCharacteristic_sphere]

end Euler

/-- Isotopic sets are homeomorphic. -/
theorem IsotopicIn.nonempty_homeomorph {Ω X Y : Set (ℂ × ℝ)} (h : IsotopicIn Ω X Y) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  exact ⟨Homeomorph.sets (h := ⟨⟨Θ 1, Θ' 1, fun q => (hinv 1 q).1, fun q => (hinv 1 q).2⟩,
    (hΘ.contDiff 1).continuous, (hΘ'.contDiff 1).continuous⟩) (Set.ext fun x => (h x).symm)⟩

/-- Isotopic surfaces in the cylinder have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_boundaryIsotopic {C C' : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder)
    (h : EmbeddedCob3.BoundaryIsotopic C C') : eulerCharacteristic C = eulerCharacteristic C' := by
  obtain ⟨H, ε, -, hH, hG, -, rfl⟩ := h
  obtain ⟨G, hGc, hHm, -, hG⟩ := hG 1 (right_mem_Icc.2 zero_le_one)
  have hc : ContinuousOn (H 1) C := hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p))
    (by fun_prop) fun p hp => ⟨right_mem_Icc.2 zero_le_one, hC hp⟩
  have hG' : ∀ q ∈ H 1 '' C, G q ∈ C ∧ H 1 (G q) = q := by
    rintro _ ⟨p, hp, rfl⟩
    rw [(hG p (hC hp)).1]
    exact ⟨hp, rfl⟩
  exact eulerCharacteristic_eq_of_homeomorph
    { toFun := fun p => ⟨H 1 p, mem_image_of_mem _ p.2⟩
      invFun := fun q => ⟨G q, (hG' q q.2).1⟩
      left_inv := fun p => Subtype.ext (hG p (hC p.2)).1
      right_inv := fun q => Subtype.ext (hG' q q.2).2
      continuous_toFun := hc.domRestrict.subtype_mk _
      continuous_invFun := ((hGc.continuousOn.mono (by
        rintro _ ⟨p, hp, rfl⟩
        exact hHm (hC hp))).domRestrict).subtype_mk _ }

/-- **The Euler characteristics** of the cobordisms between two curves that have no closed sphere
are bounded. -/
theorem exists_eulerCharacteristic_le {B T₀ T₁ : Set ℂ} (h₀ : IsSmoothing B T₀)
    (h₁ : IsSmoothing B T₁) : ∃ N : ℤ, ∀ C : Set (ℂ × ℝ), IsCobordism B T₀ T₁ C →
      ¬ EmbeddedCob3.HasSphereComponent C → eulerCharacteristic C ≤ N := by
  classical
  refine ⟨2 * ((pieces T₀).ncard + (pieces T₁).ncard), fun C hC hs => ?_⟩
  have hfin : ∀ {T}, IsSmoothing B T → (pieces T).Finite := fun hT =>
    have := Underlying.locallyConnectedSpace_of_isNeatCurve hT.2.2.2.1 hT.2.1.isClosed hT.2.2.1
    FurtherNotions.finite_pieces hT.2.1
  obtain ⟨-, -, hc, hsub, hneat, hC0, hC1, hCw⟩ := id hC
  have := Underlying.locallyConnectedSpace_of_isNeatSurface hneat hc.isClosed hsub
  have hfC := FurtherNotions.finite_pieces hc
  have := hfC.fintype
  obtain ⟨N, hN⟩ := Underlying.exists_isHomologyFinite_of_isNeatSurface hneat hc hsub
  rw [eulerCharacteristic_eq_sum_pieces hN]
  let O : Set (ℂ × ℝ) := Metric.ball 0 1 ×ˢ Ioo 0 1
  have h1 : ∀ K : pieces C, eulerCharacteristic (K : Set (ℂ × ℝ)) ≤
      if (K : Set (ℂ × ℝ)) ⊆ O then 0 else 2 := by
    rintro ⟨K, hK⟩
    have hKn := Underlying.isNeatSurface_of_isClosed_sdiff hneat (subset_of_mem_pieces hK)
      (isClosed_sdiff_of_mem_pieces hc.isClosed hK)
    have hKc := hc.of_isClosed_subset (isClosed_of_mem_pieces hc.isClosed hK)
      (subset_of_mem_pieces hK)
    obtain ⟨p, hp, rfl⟩ := id hK
    have hKp : IsConnected (connectedComponentIn C p) := isConnected_connectedComponentIn_iff.2 hp
    dsimp only
    split_ifs with hKO
    · obtain ⟨g, -, hg⟩ :=
        (Underlying.isHypersurface_of_subset hKn hKO).exists_genus (by simp) hKc hKp
      have h2 : eulerCharacteristic ↥(connectedComponentIn C p) ≠ 2 := fun h =>
        hs ⟨p, hp, hKO, (Underlying.nonempty_homeomorph_sphere_iff hKn hKc hKp hKO).2 h⟩
      omega
    · obtain ⟨g, hg⟩ := Underlying.exists_genus hKn hKc hKp ((subset_of_mem_pieces hK).trans hsub)
      omega
  refine (Finset.sum_le_sum fun K _ => h1 K).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- the components with a boundary
  have h2 : ∀ {T : Set ℂ} {t : ℝ}, (∀ z ∈ T, (z, t) ∈ C) → ∀ z ∈ T, connectedComponentIn C (z, t) ∈
      (fun L : Set ℂ => ⋃ w ∈ L, connectedComponentIn C (w, t)) '' pieces T := by
    intro T t hT z hz
    refine ⟨connectedComponentIn T z, ⟨z, hz, rfl⟩, ?_⟩
    refine (iUnion₂_congr fun w hw => ?_).trans (biUnion_const ⟨z, mem_connectedComponentIn hz⟩ _)
    refine (connectedComponentIn_eq (IsPreconnected.subset_connectedComponentIn
      (s := connectedComponentIn T z ×ˢ {t}) (isPreconnected_connectedComponentIn.prod
        isPreconnected_singleton) ⟨mem_connectedComponentIn hz, rfl⟩ ?_ ⟨hw, rfl⟩)).symm
    rintro ⟨w, _⟩ ⟨hw, rfl⟩
    exact hT w (connectedComponentIn_subset _ _ hw)
  have h3 : {K ∈ pieces C | ¬ K ⊆ O} ⊆
      (fun L : Set ℂ => ⋃ w ∈ L, connectedComponentIn C (w, 0)) '' pieces T₀ ∪
        (fun L : Set ℂ => ⋃ w ∈ L, connectedComponentIn C (w, 1)) '' pieces T₁ := by
    rintro K ⟨hK, hKO⟩
    obtain ⟨⟨z, t⟩, hp, hpO⟩ := not_subset.1 hKO
    have hpC := subset_of_mem_pieces hK hp
    obtain ⟨hz, ht⟩ := hsub hpC
    have hKp : K = connectedComponentIn C (z, t) := by
      obtain ⟨q, -, rfl⟩ := hK
      exact connectedComponentIn_eq hp
    rw [hKp]
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with hz1 | hz1
    · have hzB := ((hCw z t hz1).1 hpC).1
      rw [connectedComponentIn_eq (x := (z, t)) (y := (z, 0))]
      · exact Or.inl (h2 (fun w hw => (hC0 w).2 hw) z ((hC0 z).1 ((hCw z 0 hz1).2
          ⟨hzB, le_rfl, zero_le_one⟩)))
      · refine IsPreconnected.subset_connectedComponentIn (s := {z} ×ˢ Icc 0 1)
          (isPreconnected_singleton.prod isPreconnected_Icc) ⟨rfl, ht⟩ ?_
            ⟨rfl, le_rfl, zero_le_one⟩
        rintro ⟨_, s⟩ ⟨rfl, hs⟩
        exact (hCw _ s hz1).2 ⟨hzB, hs⟩
    · rcases ht.1.eq_or_lt with rfl | ht0
      · exact Or.inl (h2 (fun w hw => (hC0 w).2 hw) z ((hC0 z).1 hpC))
      · rcases ht.2.eq_or_lt with rfl | ht1
        · exact Or.inr (h2 (fun w hw => (hC1 w).2 hw) z ((hC1 z).1 hpC))
        · exact absurd ⟨mem_ball_zero_iff.2 hz1, ht0, ht1⟩ hpO
  have h4 := (ncard_le_ncard h3 (((hfin h₀).image _).union ((hfin h₁).image _))).trans
    ((ncard_union_le _ _).trans (add_le_add (ncard_image_le (hfin h₀)) (ncard_image_le (hfin h₁))))
  have h5 : {K ∈ pieces C | ¬ K ⊆ O}.ncard =
      (Finset.univ.filter fun K : pieces C => ¬ (K : Set (ℂ × ℝ)) ⊆ O).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _), ← ncard_coe_finset]
    congr 1
    ext K
    simp [and_comm]
  rw [h5] at h4
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4) zero_le_two

variable {P O₁ O₂ : Set ℂ} {W W' : DecoratedCobordism P O₁ O₂} {e : ℂ × ℝ → ℂ × ℝ}
  {D : Set (ℂ × ℝ)}

/-- **The degree** of a dotted cobordism: its Euler characteristic, less two for each dot. -/
def degree (W : DecoratedCobordism P O₁ O₂) : ℤ :=
  eulerCharacteristic W.surface - 2 * W.dots.ncard

/-- The homology of a cobordism is of finite type. -/
theorem exists_isHomologyFinite_surface (W : DecoratedCobordism P O₁ O₂) :
    ∃ N, IsHomologyFinite W.surface N :=
  Underlying.exists_isHomologyFinite_of_isNeatSurface W.isCobordism.2.2.2.2.1 W.isCobordism.2.2.1
    W.surface_subset

/-- Isotopic dotted cobordisms have the same degree. -/
theorem degree_eq_of_isSupportedFamily {Ω : Set (ℂ × ℝ)} {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hΘ : Manifold.IsSupportedFamily Ω Θ) (hs : Θ 1 '' W.surface = W'.surface)
    (hd : Θ 1 '' W.dots = W'.dots) : degree W = degree W' := by
  have h1 := (hΘ.bijective 1).1
  obtain ⟨f⟩ : Nonempty (W.surface ≃ₜ W'.surface) :=
    IsotopicIn.nonempty_homeomorph ⟨Θ, hΘ, fun x => by rw [← hs, h1.mem_set_image]⟩
  rw [degree, degree, ← hd, ncard_image_of_injective _ h1, eulerCharacteristic_eq_of_homeomorph f]

/-- The number of dots in a window and outside. -/
theorem ncard_dots_eq (he : Function.Injective e) (h : e ⁻¹' W.dots = D) :
    W.dots.ncard = (W.dots \ range e).ncard + D.ncard := by
  rw [← ncard_image_of_injective D he, ← h, image_preimage_eq_inter_range,
    ← ncard_union_eq disjoint_sdiff_inter W.finite_dots.sdiff (W.finite_dots.inter_of_left _),
    sdiff_union_inter]

/-- **Cutting a neck** changes the degree by two, less two for each dot on the caps. -/
theorem degree_caps (he : IsOpenEmbedding e) (hW : W.LooksLike e neck ∅)
    (hW' : W'.LooksLike e caps D) (h : W.AgreeOff W' e) :
    degree W' = degree W + 2 - 2 * D.ncard := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_surface W
  rw [degree, degree, eulerCharacteristic_caps hN he hW.1 hW'.1 h.1,
    ncard_dots_eq he.injective hW.2, ncard_dots_eq he.injective hW'.2, h.2, ncard_empty]
  push_cast
  ring

/-- **Leaving out a sphere** changes the degree by two, less two for each dot on the sphere. -/
theorem degree_sphere (he : IsOpenEmbedding e) (hW : W.LooksLike e sphere D)
    (hW' : W'.LooksLike e ∅ ∅) (h : W.AgreeOff W' e) :
    degree W = degree W' + 2 - 2 * D.ncard := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_surface W'
  rw [degree, degree, eulerCharacteristic_sphere_window hN W'.isCobordism.2.2.1.isClosed he hW.1
    hW'.1 h.1, ncard_dots_eq he.injective hW.2, ncard_dots_eq he.injective hW'.2, h.2, ncard_empty]
  push_cast
  ring

/-- One more dot lowers the degree by two. -/
theorem degree_of_dots_eq_insert (hs : W.surface = W'.surface) {p : ℂ × ℝ}
    (hd : W.dots = insert p W'.dots) (hp : p ∉ W'.dots) : degree W = degree W' - 2 := by
  rw [degree, degree, hs, hd, ncard_insert_of_notMem hp W'.finite_dots]
  push_cast
  ring

end RefinedNotions.EmbeddedLocal

/-
Tests of the coloured invariants of framed knots.
-/
import Canon.Braid.LabelledClosure.Sanity
import Canon.Homfly.Coloured.Sanity
import Canon.Homfly.FramedAnnulus.SkeinCount.ColouredKnot
import Canon.Lemmas.Homfly.ClosedSkeinMap
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.Homfly.Satellite.TubeIsotopy
import Canon.Lemmas.Homfly.SymmetricColoured.SatelliteValue
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.FurtherProofs.SkeinCount.TwistedFraming
import Canon.Lemmas.FurtherProofs.SkeinCount.UnknotHooks
import Canon.Lemmas.FurtherProofs.SkeinCount.UnknotSatellite
import Canon.Lemmas.Soergel.Singular.Outer.UnknotColumn

/-!
# Tests of the coloured invariants

* Over a ring where the idempotents exist each framed knot has one invariant for each partition, and
  isotopic framed knots have the same.
* The invariants are those of the literature for knots of framing zero; the unknot is computed.
* The partition of one gives the value of the knot itself, and turns of the framing give powers of
  `v`.
-/

namespace SkeinCount.ColouredKnotTests

noncomputable section

open Set Homfly
open HeckeAlgebraB.ContentRep (Admissible)
open scoped Manifold

variable {R : Type*} [CommRing R] {v s : Rˣ} {μ : YoungDiagram}
  {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}

/-- **Existence and uniqueness**, where the idempotents exist and `z` is invertible. -/
theorem existsUnique (hs : Admissible (s * s)) (hz : IsUnit ((s : R) - ((s⁻¹ : Rˣ) : R)))
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (μ : YoungDiagram) :
    ∃! h : R, IsColouredInvariant v s K μ h := by
  obtain ⟨E, hE⟩ := exists_isTubularFamily K
  obtain ⟨W, hW⟩ := Annulus.exists_isIdempotentClosure 1 v s hs μ
  obtain ⟨H, hH, -⟩ := exists_planeEquiv_of_linearMap 1 v hz hz.val_inv_mul (planeValue 1 v hz)
    (planeValue_mk 1 v hz)
  have he : H (ClosedSkein.mk 1 v _ (ClosedLink.empty univ)) = 1 := by
    rw [hH, planeInvariant_empty]
  refine ⟨H (ClosedSkein.pushMap hE.isEmbeddingFamily 1 v _ fun _ => W), ⟨E, hE, W, hW, ?_⟩, ?_⟩
  · apply H.injective
    rw [map_smul, he, smul_eq_mul, mul_one]
  · rintro h ⟨E', hE', W', hW', h'⟩
    obtain rfl := isIdempotentClosure_unique hW hW'
    have h2 := congrArg H h'
    rw [map_smul, he, smul_eq_mul, mul_one] at h2
    rw [← h2, hE.pushMap_eq hE']

/-- **Isotopic framed knots have the same invariants.** -/
theorem of_isotopic (h : K.IsotopicB K') {c : R} (hc : IsColouredInvariant v s K μ c) :
    IsColouredInvariant v s K' μ c := by
  obtain ⟨E, hE, W, hW, e⟩ := hc
  obtain ⟨E', hE'⟩ := exists_isTubularFamily K'
  exact ⟨E', hE', W, hW, by rw [← e, hE.pushMap_eq_of_isotopicB hE' h]⟩

/-- **The empty partition** closes to the empty link and gives every knot the invariant one. -/
theorem empty_colour (hμ : μ.cells.card = 0) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    IsColouredInvariant v s K μ (1 : R) := by
  have key : ∀ (l : ℕ) (hl : μ.cells.card = l), l = 0 →
      braidSkeinClass (((1 : Rˣ)⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R)) l
        (aistonMortonAt 1 s μ hl) = 1 := by
    rintro l hl rfl
    exact braidSkeinClass_aistonMortonAt_zero 1 s μ hl
  have he : aistonMortonElement 1 s μ = 1 := by
    have e := key _ rfl hμ
    rwa [aistonMortonAt_self, ← mkAlgHom_eq_skeinClass] at e
  have hclo : ∀ l : ℕ, l = 0 → Annulus.closure 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) l 1 =
      ClosedSkein.mk 1 v _ (ClosedLink.empty Annulus.region) := by
    rintro l rfl
    rw [← map_one (SkeinAlgebra.ofBraid (((1 : Rˣ)⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R))),
      Annulus.closure_ofBraid, Annulus.braidClosure_zero]
  obtain ⟨E, hE⟩ := exists_isTubularFamily K
  refine ⟨E, hE, ClosedSkein.mk 1 v _ (ClosedLink.empty Annulus.region),
    ⟨1, by rw [he, mul_one, Units.val_one, one_smul],
      by rw [he, hclo _ hμ, Units.val_one, one_smul]⟩, ?_⟩
  rw [ClosedSkein.pushMap_mk, one_smul]
  refine congrArg (fun q => ClosedSkein.proj univ 1 v _ (Finsupp.single q 1))
    (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
  refine (hE.isEmbeddingFamily.points_pushUnion fun _ =>
    (ClosedLink.empty Annulus.region).2).trans ?_
  simp [ClosedLink.empty, FramedCurves.points]

/-- **The partition of one** leaves the framed knot as it is: its invariant is the value of the
knot in the framed skein of space. -/
theorem single_cell (hμ : μ.cells.card = 1) (D : ClosedLink univ)
    (hD : D.1.points = ⋃ i, framedPointsOn (K.toFun i) (K.framing i) univ) {c : R} :
    IsColouredInvariant v s K μ c ↔
      ClosedSkein.mk 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) D =
        c • ClosedSkein.mk 1 v _ (ClosedLink.empty univ) := by
  have hW := (isIdempotentClosure_cell_iff (x := 1) (v := v) (s := s) hμ).2 rfl
  constructor
  · rintro ⟨E, hE, W, hW', e⟩
    obtain rfl := isIdempotentClosure_unique hW hW'
    rw [← e, pushMap_core_eq_mk 1 v _ hE D hD]
  · intro h
    obtain ⟨E, hE⟩ := exists_isTubularFamily K
    exact ⟨E, hE, _, hW, by rw [← h, pushMap_core_eq_mk 1 v _ hE D hD]⟩

/-- **Over a field** the invariant is the value of a satellite under a linear form on the skein of
space that is one on the empty link. -/
theorem isSatelliteValue_iff {F : Type*} [Field F] {v s : Fˣ} (hs : (s : F) - ((s⁻¹ : Fˣ) : F) ≠ 0)
    {y : F} : IsSatelliteValue 1 v s K μ y ↔ IsColouredInvariant v s K μ y := by
  obtain ⟨H, hH, -⟩ := exists_planeEquiv_of_linearMap 1 v hs.isUnit hs.isUnit.val_inv_mul
    (planeValue 1 v hs.isUnit) (planeValue_mk 1 v hs.isUnit)
  have he : H (ClosedSkein.mk 1 v _ (ClosedLink.empty univ)) = 1 := by
    rw [hH, planeInvariant_empty]
  constructor
  · rintro ⟨E, hE, W, X, hW, hX, rfl⟩
    refine ⟨E, hE, W, hW, ?_⟩
    have hall : ∀ a, a = H a • ClosedSkein.mk 1 v _ (ClosedLink.empty univ) := fun a =>
      H.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
    rw [hall (ClosedSkein.pushMap _ _ _ _ _), map_smul, hX, smul_eq_mul, mul_one]
  · rintro ⟨E, hE, W, hW, e⟩
    exact ⟨E, hE, W, H.toLinearMap, hW, he, by rw [e, map_smul]; simp [he]⟩

/-- **A change of coefficients** carries invariants to invariants. -/
theorem map {R' : Type*} [CommRing R'] {v' s' : R'ˣ} (σ : R →+* R') (hv : σ v = v') (hs : σ s = s')
    {c : R} (hc : IsColouredInvariant v s K μ c) : IsColouredInvariant v' s' K μ (σ c) := by
  have hs' : σ ((s⁻¹ : Rˣ) : R) = ((s'⁻¹ : R'ˣ) : R') := by
    rw [← (Units.ext hs : Units.map (σ : R →* R') s = s')]
    rfl
  have h : ParamMap σ 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) 1 v' ((s' : R') - ((s'⁻¹ : R'ˣ) : R')) :=
    ⟨by simp, hv, by rw [map_sub, hs, hs']⟩
  obtain ⟨E, hE, W, hW, e⟩ := hc
  refine ⟨E, hE, ClosedSkein.map h W, hW.map h hs, ?_⟩
  rw [← ClosedSkein.map_pushMap h, e, LinearMap.map_smulₛₗ, ClosedSkein.map_mk]

/-- **The invariants of the literature**: for a knot of framing zero the invariants over `ℚ(a, q)`,
at `v = a⁻¹` and `s = q`, are those which at `a = q ^ N` are the quantum invariants of `sl_N`. -/
theorem isColouredHomfly_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : K.toLink = L) (hK : K.IsSelfLinkingNumber 0) {W : (Fin 1 → YoungDiagram) → AQField} :
    IsColouredHomfly L W ↔
      ∀ A, IsColouredInvariant AQField.a⁻¹ AQField.q K (A 0) (W A) := by
  choose V hV using fun A : Fin 1 → YoungDiagram => SymColour.exists_isSatelliteValue K (A 0)
  have hV' := ColouredSanity.isColouredHomfly_of_satellite hL hK hV
  refine ⟨fun h A => ?_, fun h =>
    ColouredSanity.isColouredHomfly_of_satellite hL hK fun A =>
      (isSatelliteValue_iff q_sub_inv_ne_zero).2 (h A)⟩
  rw [ColouredSanity.isColouredHomfly_unique h hV']
  exact (isSatelliteValue_iff q_sub_inv_ne_zero).1 (hV A)

/-- **The unknot** with framing zero, coloured by any partition, has the product over the cells of
`(a q ^ c - a⁻¹ q ^ (-c)) / (q ^ h - q ^ (-h))` as its only invariant, where `c` is the content and
`h` the hook length. -/
theorem unknot_iff (hK : K.toLink = Knot.unknot) (hf : K.IsSelfLinkingNumber 0) {y : AQField} :
    IsColouredInvariant AQField.a⁻¹ AQField.q K μ y ↔
      y = ∏ c ∈ μ.cells,
        ((AQField.a : AQField) * (AQField.q : AQField) ^ ((c.2 : ℤ) - c.1) -
            (AQField.a : AQField)⁻¹ * (AQField.q : AQField) ^ ((c.1 : ℤ) - c.2)) /
          ((AQField.q : AQField) ^ (μ.hookLength c : ℤ) -
            (AQField.q : AQField) ^ (-(μ.hookLength c : ℤ))) := by
  have h := (isColouredHomfly_iff hK hf).1 isColouredHomfly_unknot fun _ => μ
  simp only [TorusKnot.bracket, zpow_one, zpow_neg_one, mul_inv, ← zpow_neg, neg_sub, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val] at h
  exact ⟨fun hy => SymColour.isSatelliteValue_unique hK hK hf hf
    ((isSatelliteValue_iff q_sub_inv_ne_zero).2 hy)
    ((isSatelliteValue_iff q_sub_inv_ne_zero).2 h), fun hy => hy ▸ h⟩

/-- **The unknot** with framing zero, coloured by a row of `r` boxes, has the invariant
`∏ (a q ^ i - a⁻¹ q ^ (-i)) / (q ^ (i + 1) - q ^ (-i - 1))` over `i < r`. -/
theorem unknot_row (hK : K.toLink = Knot.unknot) (hf : K.IsSelfLinkingNumber 0) (r : ℕ)
    {y : AQField} : IsColouredInvariant AQField.a⁻¹ AQField.q K (symmetricColour r) y ↔
      y = symmetricUnknotValue r := by
  obtain ⟨W, hW⟩ := ColouredSanity.exists_isColouredHomfly_knot Knot.unknot
  have h := (isColouredHomfly_iff hK hf).1 hW fun _ => symmetricColour r
  rw [ColouredSanity.isColouredHomfly_unknot_row hW] at h
  refine ⟨fun hy => ?_, fun hy => hy ▸ h⟩
  exact SymColour.isSatelliteValue_unique hK hK hf hf
    ((isSatelliteValue_iff q_sub_inv_ne_zero).2 hy) ((isSatelliteValue_iff q_sub_inv_ne_zero).2 h)

/-- **Framings**: `k` more positive turns of the framing multiply the invariant of a knot coloured
by the partition of one by `v ^ (-k)`. -/
theorem twist (hz : IsUnit ((s : R) - ((s⁻¹ : Rˣ) : R))) (hμ : μ.cells.card = 1) (k : ℤ) {c : R}
    (hc : IsColouredInvariant v s K μ c) :
    IsColouredInvariant v s (K.twist fun _ => k) μ (((v⁻¹ ^ k : Rˣ) : R) * c) := by
  have h := (single_cell hμ (ofFramedLink K) (points_ofFramedLink K)).1 hc
  refine (single_cell hμ (ofFramedLink (K.twist fun _ => k)) (points_ofFramedLink _)).2 ?_
  rw [mul_smul, ← h, mk_ofFramedLink_twist v hz]

/-- **The column**: coloured by a column of `r` boxes the unknot with framing zero has the invariant
`∏ (a q ^ (1 - i) - a⁻¹ q ^ (i - 1)) / (q ^ i - q ^ (-i))` over `1 ≤ i ≤ r`. -/
theorem unknot_column (hK : K.toLink = Knot.unknot) (hf : K.IsSelfLinkingNumber 0) (r : ℕ) :
    IsColouredInvariant AQField.a⁻¹ AQField.q K
      (YoungDiagram.ofRowLens (List.replicate r 1) List.pairwise_replicate_of_refl.sortedGE)
      (∏ i ∈ Finset.Icc 1 r,
        ((AQField.a : AQField) * (AQField.q : AQField) ^ (1 - (i : ℤ)) -
            (AQField.a : AQField)⁻¹ * (AQField.q : AQField) ^ ((i : ℤ) - 1)) /
          ((AQField.q : AQField) ^ (i : ℤ) - (AQField.q : AQField) ^ (-(i : ℤ)))) := by
  obtain ⟨W, hW⟩ := ColouredSanity.exists_isColouredHomfly_knot Knot.unknot
  have hU := Braid.LabelledClosureSanity.isLabelledClosure_unknot
  rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext fun _ => Subsingleton.elim _ _] at hU
  have h := (isColouredHomfly_iff hK hf).1 hW fun _ => YoungDiagram.ofRowLens (List.replicate r 1)
    List.pairwise_replicate_of_refl.sortedGE
  rwa [Soergel.Singular.isColouredHomfly_unknot_column r hU hW] at h

end

end SkeinCount.ColouredKnotTests

/-
Composites of Moore bordisms as gluings of their slabs.
-/
import Canon.Bordism.Gluing
import Canon.Bordism.Unoriented.Gluing
import Canon.Bridge.Proofs.Bord2.Geometry.GlueLine
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedSlab

/-!
# Composites as gluings of slabs

The slab of a composite of Moore bordisms is a gluing of their two slabs along the middle points;
for signs in `ℤˣ` it is so as an oriented bordism.  The two maps apply the maps of a seam to the
time.

## Main definitions

* `Bridge.Bord2.IsStandardSeam M N a b`: maps which present the slab of a composite as a gluing.
* `Bridge.Bord2.IsSlabEmbedding M K φ`: the map `φ` of the line carries the slab of `M` into that
  of `K`; `IsSlabEmbedding.map` is the map of slabs.

## Main results

* `Bridge.Bord2.exists_isStandardSeam`: composites are gluings.
* `Bridge.Bord2.IsSlabEmbedding.isGluing_orientedSlab`: the same with orientations.
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

variable {ε : Type} [InvolutiveNeg ε] {W X Y Z : BordismPoints ε}

/-- The map `φ` of the line carries `[0, 1]` into itself, and over a neighbourhood of the image
the normalised `K` is the image of the normalised `M`. -/
structure IsSlabEmbedding (M : MooreBordism X Y) (K : MooreBordism W Z) (φ : ℝ → ℝ) : Prop where
  normaliser : IsNormaliser (-1) φ
  nonneg : 0 ≤ φ 0
  le_one : φ 1 ≤ 1
  exists_agree : ∃ U, IsOpen U ∧ Icc (φ 0) (φ 1) ⊆ U ∧
    SignedSubmanifold.AgreeOn (U ×ˢ univ) (normalise K).toSubmanifold
      ((normalise M).toSubmanifold.transport (normaliser.lineMap _)
        normaliser.contDiff_lineMap normaliser.contDiff_lineMap_symm)

/-- The points of a slab are those of the normalised curve over `[0, 1]`. -/
theorem range_slabVal (M : MooreBordism X Y) :
    range (slabVal (M := M)) =
      (normalise M).toSubmanifold.carrier ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient) :=
  Subtype.range_coe

namespace IsSlabEmbedding

variable {M : MooreBordism X Y} {K : MooreBordism W Z} {φ : ℝ → ℝ} (h : IsSlabEmbedding M K φ)

include h

/-- A map of slabs is an embedding of the parts over `[0, 1]`. -/
theorem toBox : IsBoxEmbedding (normalise M).toSubmanifold (normalise K).toSubmanifold
    (Icc (0 : ℝ) 1 ×ˢ univ) (h.normaliser.lineMap BordismAmbient) := by
  obtain ⟨U, hU, hIcc, hag⟩ := h.exists_agree
  have hmem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → φ t ∈ Icc (φ 0) (φ 1) := fun ht =>
    ⟨h.normaliser.strictMono.monotone ht.1, h.normaliser.strictMono.monotone ht.2⟩
  refine ⟨h.normaliser.contDiff_lineMap, h.normaliser.contDiff_lineMap_symm,
    fun q hq => ⟨⟨h.nonneg.trans (hmem hq.1).1, (hmem hq.1).2.trans h.le_one⟩, trivial⟩,
    U ×ˢ univ, hU.prod isOpen_univ, ?_, hag⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨hIcc (hmem hq.1), trivial⟩

/-- The map of slabs. -/
def map : Slab M → Slab K :=
  h.toBox.map (range_slabVal M) (range_slabVal K)

/-- The map of slabs applies `φ` to the time. -/
theorem slabVal_map (z : Slab M) :
    slabVal (h.map z) = (φ (slabVal z).1, (slabVal z).2) :=
  h.toBox.val_map _ _ z

/-- The map of slabs is smooth. -/
theorem contMDiff_map : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ h.map :=
  h.toBox.contMDiff_map _ _ isSmoothDomain_slabVal isSmoothDomain_slabVal

/-- The map of slabs is injective. -/
theorem injective_map : Function.Injective h.map :=
  h.toBox.injective_map _ _ isSmoothDomain_slabVal

/-- The image of the map of slabs is the part over the image of `[0, 1]`. -/
theorem range_map : range h.map = {k | (slabVal k).1 ∈ Icc (φ 0) (φ 1)} := by
  refine (h.toBox.range_map _ _ isSmoothDomain_slabVal.injective).trans (Set.ext fun k => ?_)
  have htime : φ ((h.normaliser.lineMap BordismAmbient).symm (slabVal k)).1 = (slabVal k).1 :=
    h.normaliser.homeo.apply_symm_apply _
  simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_Icc]
  rw [← htime, h.normaliser.strictMono.le_iff_le, h.normaliser.strictMono.le_iff_le]

/-- The map of slabs is a local diffeomorphism where its image is a neighbourhood. -/
theorem isLocalDiffeomorphAt_map {z : Slab M} (hz : range h.map ∈ 𝓝 (h.map z)) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ h.map z :=
  h.toBox.isLocalDiffeomorphAt_map _ _ isSmoothDomain_slabVal isSmoothDomain_slabVal hz

end IsSlabEmbedding

/-- A map of slabs preserves orientations. -/
theorem IsSlabEmbedding.preservesAt_map {W X Y Z : BordismPoints ℤˣ} {M : MooreBordism X Y}
    {K : MooreBordism W Z} {φ : ℝ → ℝ} (h : IsSlabEmbedding M K φ) (z : Slab M) :
    (slabOrientation M).PreservesAt (slabOrientation K) h.map z :=
  h.toBox.preservesAt_map (pK := slabPoint) (pK' := slabPoint) (range_slabVal M) (range_slabVal K)
    isSmoothDomain_slabVal isSmoothDomain_slabVal finrank_euclideanSpace_fin
    bijective_mfderiv_slabPoint bijective_mfderiv_slabPoint z

/-- Near `0` the profile of the collars of a slab is the standard one. -/
theorem exists_slabProfile_eq (M : MooreBordism X Y) :
    ∃ w > 0, ∀ r, 0 ≤ r → r < w → slabProfile M r = collarProfile r :=
  (isCollarProfile_slab M).exists_eq

variable (M : MooreBordism X Y) (N : MooreBordism Y Z)

variable {M N}

/-- The maps of a seam at the length of the first bordism embed the two slabs into that of the
composite. -/
theorem isSlabEmbedding_seam {r w η : ℝ} {E a b : ℝ → ℝ} {hE : IsNormaliser r E}
    (hp : IsSeamPair hE M.length w a b) (hr : M.length + N.length + 2 ≤ r) (hη : 0 < η)
    (hη' : η ≤ 1 / 2)
    (hM : SignedSubmanifold.AgreeOn (Ioi (M.length - η) ×ˢ univ) M.toSubmanifold
      Y.toSubmanifold.cylinder)
    (hN : SignedSubmanifold.AgreeOn (Iio η ×ˢ univ) N.toSubmanifold Y.toSubmanifold.cylinder)
    (hK : SignedSubmanifold.AgreeOn (Ioo (M.length - η) (M.length + η) ×ˢ univ)
      (M.comp N).toSubmanifold Y.toSubmanifold.cylinder)
    (hfix : ∀ x ≤ Real.sigmoid (M.length - η / 2), a x = x)
    (hshift : ∀ s ∈ Icc (η / 2) (N.length + 1),
      b (Real.sigmoid s) = Real.sigmoid (s + M.length)) :
    IsSlabEmbedding M (M.comp N) a ∧ IsSlabEmbedding N (M.comp N) b := by
  set L := M.length
  have hL : 0 ≤ L := M.length_nonneg
  have hL' : 0 ≤ N.length := N.length_nonneg
  obtain ⟨hα0, hα1, hβ0, hβ1⟩ := hp.apply_ends
  have hEL : E L = Real.sigmoid L := hE.eq_sigmoid L ⟨by linarith, by linarith⟩
  have hsum : (M.comp N).length + 1 ≤ r := show L + N.length + 1 ≤ r by linarith
  constructor
  · refine ⟨hp.left, hα0.ge, hα1.le.trans hp.image_mem.2,
      Iio (Real.sigmoid (L + η)), isOpen_Iio, fun x hx => lt_of_le_of_lt hx.2
        (by rw [hα1, hEL]; exact Real.sigmoid_strictMono (by linarith)), ?_⟩
    rw [normalise_eq _ hE hsum, normalise_eq M hE (by linarith)]
    exact agreeOn_seam_left hE (by rw [abs_of_nonneg hL]; linarith) hp.left hη hη' hM hK
      (agreeOn_comp_left M N) hfix
  · refine ⟨hp.right, hp.image_mem.1.trans hβ0.ge, hβ1.le,
      Ioi (Real.sigmoid (L - η)), isOpen_Ioi, fun x hx => lt_of_lt_of_le
        (by rw [hβ0, hEL]; exact Real.sigmoid_strictMono (by linarith)) hx.1, ?_⟩
    rw [normalise_eq _ hE hsum, normalise_eq N hE (by linarith)]
    obtain ⟨δ, hδ, -, hZ⟩ := N.exists_collar
    obtain ⟨δ', hδ', -, hZ'⟩ := (M.comp N).exists_collar
    refine agreeOn_seam_right hE (s₀ := 0) (b := N.length)
      (by rw [abs_of_nonneg hL, abs_zero, abs_of_nonneg hL']; linarith) hp.right hη hη' hL'
      (by simpa using hN) hK ?_ (hZ.mono fun q hq => ⟨?_, trivial⟩)
      (hZ'.mono fun q hq => ⟨?_, trivial⟩) fun s hs => ?_
    · rw [sub_zero]
      exact agreeOn_comp_right M N
    · exact mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1])
    · show L + N.length - δ' < q.1
      linarith [mem_Ioi.1 hq.1]
    · rw [sub_zero]
      exact hshift s ⟨by linarith [hs.1], hs.2⟩

/-- Maps of a seam at the length of the first bordism which embed the two slabs present the slab
of the composite as their gluing. -/
theorem isGluing_slab_of_seamPair {r w₀ η : ℝ} {E a b : ℝ → ℝ} {hE : IsNormaliser r E}
    (hp : IsSeamPair hE M.length w₀ a b) (hA : IsSlabEmbedding M (M.comp N) a)
    (hB : IsSlabEmbedding N (M.comp N) b) (hr : M.length + N.length + 1 ≤ r) (hη : 0 < η)
    (hK : SignedSubmanifold.AgreeOn (Ioo (M.length - η) (M.length + η) ×ˢ univ)
      (M.comp N).toSubmanifold Y.toSubmanifold.cylinder) :
    Unoriented.BordismB.IsGluing (slab M) (slab N) (slab (M.comp N)) hA.map hB.map := by
  set L := M.length
  have hw₀ := hp.width_pos
  have hsum : (M.comp N).length + 1 ≤ r := hr
  obtain ⟨w₁, hw₁, hprofM⟩ := exists_slabProfile_eq M
  obtain ⟨w₂, hw₂, hprofN⟩ := exists_slabProfile_eq N
  obtain ⟨w₃, hw₃, hprofK⟩ := exists_slabProfile_eq (M.comp N)
  set w := min (min w₁ w₂) (min w₃ (min w₀ η))
  have hw : 0 < w := lt_min (lt_min hw₁ hw₂) (lt_min hw₃ (lt_min hw₀ hη))
  have hle : w ≤ w₁ ∧ w ≤ w₂ ∧ w ≤ w₃ ∧ w ≤ w₀ ∧ w ≤ η := by simp [w]
  have hC : SignedSubmanifold.AgreeOn ((hE.homeo.symm ⁻¹' Ioo (L - w) (L + w)) ×ˢ univ)
      (normalise (M.comp N)).toSubmanifold Y.toSubmanifold.cylinder := by
    rw [normalise_eq _ hE hsum]
    exact (hE.agreeOn_cylinder hK).mono fun q hq =>
      ⟨Ioo_subset_Ioo (by linarith) (by linarith) hq.1, trivial⟩
  have hsplit : IsSeamSplit (𝓡∂ 1) (𝓡 0) (slabVal (M := M.comp N)) Y.toSubmanifold.incl
      (seamLine hE L BordismAmbient) w hA.map hB.map (slabOutCollar M) (slabInCollar N) :=
    hp.isSeamSplit hA.toBox hB.toBox isSmoothDomain_slabVal isSmoothDomain_slabVal
      isSmoothDomain_slabVal (isSmoothDomain_incl _) (range_slabVal M) (range_slabVal N)
      (range_slabVal (M.comp N)) (by rw [SignedSubmanifold.range_incl, inter_univ]) hw
      (by linarith)
      (fun p ht => Prod.ext (show 1 - slabProfile M _ = _ by
        rw [hprofM _ (halfLineCoord_nonneg p.1) (by linarith)]) rfl)
      (fun p ht => Prod.ext (show slabProfile N _ = _ by
        rw [hprofN _ (halfLineCoord_nonneg p.1) (by linarith)]) rfl) hC
  refine .mk hA.contMDiff_map.continuous hB.contMDiff_map.continuous
    hA.injective_map hB.injective_map hsplit.range_union hsplit.eq_iff
    (fun z hz => hA.isLocalDiffeomorphAt_map (hsplit.range_left_mem_nhds hz))
    (fun z hz => hB.isLocalDiffeomorphAt_map (hsplit.range_right_mem_nhds hz))
    hsplit.isLocalDiffeomorphAt_bicollar ⟨w, hw, fun p hp' => ?_⟩ ⟨w, hw, fun p hp' => ?_⟩
  · refine isSmoothDomain_slabVal.injective ((hA.slabVal_map _).trans (Prod.ext ?_ rfl))
    have h0 := halfLineCoord_nonneg p.1
    have hp'' : halfLineCoord p.1 < w := hp'
    show a (slabProfile M (halfLineCoord p.1)) = slabProfile (M.comp N) (halfLineCoord p.1)
    rw [hprofM _ h0 (by linarith), hprofK _ h0 (by linarith)]
    exact hp.left_fix _ (collarProfile_mem h0 (by linarith : halfLineCoord p.1 ≤ w₀)).1
  · refine isSmoothDomain_slabVal.injective ((hB.slabVal_map _).trans (Prod.ext ?_ rfl))
    have h0 := halfLineCoord_nonneg p.1
    have hp'' : halfLineCoord p.1 < w := hp'
    show b (1 - slabProfile N (halfLineCoord p.1)) =
      1 - slabProfile (M.comp N) (halfLineCoord p.1)
    rw [hprofN _ h0 (by linarith), hprofK _ h0 (by linarith)]
    exact hp.right_fix _ (collarProfile_mem h0 (by linarith : halfLineCoord p.1 ≤ w₀)).1

/-- `a` and `b` are the maps of a seam at the length of the first bordism which embed the two
slabs into that of the composite as a gluing; before the seam `a` is the identity and after it `b`
translates by the length, up to beyond the second bordism. -/
structure IsStandardSeam (M : MooreBordism X Y) (N : MooreBordism Y Z) (a b : ℝ → ℝ) : Prop where
  left : IsSlabEmbedding M (M.comp N) a
  right : IsSlabEmbedding N (M.comp N) b
  isGluing :
    Unoriented.BordismB.IsGluing (slab M) (slab N) (slab (M.comp N)) left.map right.map
  exists_data : ∃ (r η w : ℝ) (E : ℝ → ℝ) (hE : IsNormaliser r E),
    IsSeamPair hE M.length w a b ∧ M.length + N.length + 2 ≤ r ∧ 0 < η ∧ η ≤ 1 / 2 ∧
    SignedSubmanifold.AgreeOn (Ioo (M.length - η) (M.length + η) ×ˢ univ)
      (M.comp N).toSubmanifold Y.toSubmanifold.cylinder ∧
    (∀ x ≤ Real.sigmoid (M.length - η / 2), a x = x) ∧
    ∀ s ∈ Icc (η / 2) (N.length + 1), b (Real.sigmoid s) = Real.sigmoid (s + M.length)

/-- Maps of a seam with fixed points before it and translations after it are standard. -/
theorem isStandardSeam_of_seamPair {r w η : ℝ} {E a b : ℝ → ℝ} {hE : IsNormaliser r E}
    (hp : IsSeamPair hE M.length w a b) (hr : M.length + N.length + 2 ≤ r) (hη : 0 < η)
    (hη' : η ≤ 1 / 2)
    (hM : SignedSubmanifold.AgreeOn (Ioi (M.length - η) ×ˢ univ) M.toSubmanifold
      Y.toSubmanifold.cylinder)
    (hN : SignedSubmanifold.AgreeOn (Iio η ×ˢ univ) N.toSubmanifold Y.toSubmanifold.cylinder)
    (hK : SignedSubmanifold.AgreeOn (Ioo (M.length - η) (M.length + η) ×ˢ univ)
      (M.comp N).toSubmanifold Y.toSubmanifold.cylinder)
    (hfix : ∀ x ≤ Real.sigmoid (M.length - η / 2), a x = x)
    (hshift : ∀ s ∈ Icc (η / 2) (N.length + 1),
      b (Real.sigmoid s) = Real.sigmoid (s + M.length)) :
    IsStandardSeam M N a b :=
  have h := isSlabEmbedding_seam hp hr hη hη' hM hN hK hfix hshift
  ⟨h.1, h.2, isGluing_slab_of_seamPair hp h.1 h.2 (by linarith) hη hK,
    r, η, w, E, hE, hp, hr, hη, hη', hK, hfix, hshift⟩

variable (M N)

/-- The slab of a composite of Moore bordisms is a gluing of their slabs along the maps of a
standard seam. -/
theorem exists_isStandardSeam : ∃ a b : ℝ → ℝ, IsStandardSeam M N a b := by
  obtain ⟨η, hη, hη', hM, hN, hK⟩ := exists_seamWidth M N
  have hL : 0 ≤ M.length := M.length_nonneg
  have hL' : 0 ≤ N.length := N.length_nonneg
  obtain ⟨r, E, α, β, C, hE, hr, -, -, w₀, hw₀, hspec⟩ :=
    exists_isSeamPair 0 M.length (R := N.length + 1) (half_pos hη) (by linarith)
  obtain ⟨hp, -, hfix, hshift⟩ := hspec M.length (abs_of_nonneg hL).le
  rw [abs_of_nonneg hL, abs_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N.length + 1)] at hr
  exact ⟨_, _, isStandardSeam_of_seamPair hp (by linarith) hη hη' hM hN hK hfix
    fun s hs => by simpa using hshift s ⟨by linarith [hs.1], hs.2⟩⟩

/-- For signs in `ℤˣ` a gluing of slabs by maps of slabs is one of oriented slabs. -/
theorem IsSlabEmbedding.isGluing_orientedSlab {X Y Z : BordismPoints ℤˣ} {M : MooreBordism X Y}
    {N : MooreBordism Y Z} {α β : ℝ → ℝ} (hA : IsSlabEmbedding M (M.comp N) α)
    (hB : IsSlabEmbedding N (M.comp N) β)
    (h : Unoriented.BordismB.IsGluing (slab M) (slab N) (slab (M.comp N)) hA.map hB.map) :
    BordismB.IsGluing (orientedSlab M) (orientedSlab N) (orientedSlab (M.comp N)) hA.map hB.map :=
  .mk h.continuous_left h.continuous_right h.injective_left h.injective_right h.range_union
    h.eq_iff h.isLocalDiffeomorphAt_left (fun z _ => hA.preservesAt_map z)
    h.isLocalDiffeomorphAt_right (fun z _ => hB.preservesAt_map z) h.isLocalDiffeomorphAt_bicollar
    h.exists_inCollar h.exists_outCollar

end Bridge.Bord2

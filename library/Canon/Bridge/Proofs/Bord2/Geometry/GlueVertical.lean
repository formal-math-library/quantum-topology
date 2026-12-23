/-
Vertical composites of 2-bordisms as vertical gluings of their squares.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bridge.Proofs.Bord2.Geometry.GlueLine
import Canon.Lemmas.Bordism.FaceCollar
import Canon.Bridge.Proofs.Bord2.Geometry.Equivalence
import Canon.Bridge.Proofs.Bord2.Geometry.Glue
import Canon.Other.Proofs.TQFT.Extended.VerticalComp

/-!
# Vertical composites as gluings of squares

A vertical composite of 2-bordisms is, below the height at which it is cut, the first one and above
it a translate of the second.  Applied to the height, the maps of a seam present its square as a
vertical gluing of the two squares; the same maps present a cylinder as a gluing of two.

## Main results

* `Bridge.Bord2.isGluing_sideMap`: a cylinder is a gluing of two copies of itself.
* `Bridge.Bord2.exists_isVGluing_square`, `exists_isVerticalGluing_orientedSquare`: vertical
  composites are vertical gluings.
* `Bridge.Bord2.isVComp_squareClass`, `isVComp_orientedSquareClass`: the same for classes.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

/-- The map of the tail which applies a normaliser to the time and fixes the height. -/
def IsNormaliser.tailMap {r : ℝ} {E : ℝ → ℝ} (h : IsNormaliser r E) (V : Type*)
    [TopologicalSpace V] : ℝ × (ℝ × V) ≃ₜ ℝ × (ℝ × V) :=
  (Homeomorph.refl ℝ).prodCongr (h.lineMap V)

namespace IsNormaliser

variable {r : ℝ} {E : ℝ → ℝ} (hE : IsNormaliser r E) {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {ε : Type*} [InvolutiveNeg ε]

include hE

/-- The map of the tail is smooth, and so is its inverse. -/
theorem contDiff_tailMap :
    ContDiff ℝ ∞ (hE.tailMap V) ∧ ContDiff ℝ ∞ (hE.tailMap V).symm :=
  ⟨contDiff_id.prodMap hE.contDiff_lineMap, contDiff_id.prodMap hE.contDiff_lineMap_symm⟩

/-- The image of a surface in the unit square, with only the time normalised. -/
def tail {d : ℕ} (A : SignedSubmanifold ε d (ℝ × (ℝ × V))) :
    SignedSubmanifold ε d (ℝ × (ℝ × V)) :=
  A.transport (hE.tailMap V) hE.contDiff_tailMap.1 hE.contDiff_tailMap.2

/-- Normalising the time carries a cylinder to the cylinder on the normalised curve. -/
theorem tail_cylinder {d : ℕ} (Q : SignedSubmanifold ε d (ℝ × V)) :
    hE.tail Q.cylinder =
      (Q.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm).cylinder :=
  Q.cylinder_transport _ _ (fun _ => by simp) _ _ _ _

/-- Normalising the time respects agreement over sets of heights. -/
theorem tail_agreeOn {d : ℕ} {A B : SignedSubmanifold ε d (ℝ × (ℝ × V))} {S : Set ℝ}
    (h : SignedSubmanifold.AgreeOn (S ×ˢ univ) A B) :
    SignedSubmanifold.AgreeOn (S ×ˢ univ) (hE.tail A) (hE.tail B) :=
  (h.transport (hE.tailMap V) hE.contDiff_tailMap.1 hE.contDiff_tailMap.2).mono
    fun _ hq => ⟨hq.1, trivial⟩

/-- Normalising the time commutes with translations of the height. -/
theorem tail_translate {d : ℕ} (A : SignedSubmanifold ε d (ℝ × (ℝ × V))) (c : ℝ) :
    hE.tail (A.translate c) = (hE.tail A).translate c := by
  have htr : ∀ B : SignedSubmanifold ε d (ℝ × (ℝ × V)), B.translate c =
      B.transport ((Homeomorph.addRight c).prodCongr (Homeomorph.refl (ℝ × V)))
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd) := fun B =>
    (SignedSubmanifold.eq_of_agreeOn_univ (SignedSubmanifold.agreeOn_transport_translate _ _ B c
      isOpen_univ fun q _ => by simp [sub_eq_add_neg, Prod.ext_iff, Homeomorph.addRight])).symm
  have h₁ : ContDiff ℝ ∞ ((Homeomorph.addRight c).prodCongr (Homeomorph.refl (ℝ × V))) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have h₂ : ContDiff ℝ ∞ ((Homeomorph.addRight c).prodCongr (Homeomorph.refl (ℝ × V))).symm :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  rw [htr, htr, tail, tail,
    A.transport_transport _ h₁ h₂ _ hE.contDiff_tailMap.1 hE.contDiff_tailMap.2
      (hE.contDiff_tailMap.1.comp h₁) (h₂.comp hE.contDiff_tailMap.2),
    A.transport_transport _ hE.contDiff_tailMap.1 hE.contDiff_tailMap.2 _ h₁ h₂
      (h₁.comp hE.contDiff_tailMap.1) (hE.contDiff_tailMap.2.comp h₂)]
  exact SignedSubmanifold.eq_of_agreeOn_univ
    (SignedSubmanifold.agreeOn_transport_congr _ _ _ A _ _ _ isOpen_univ fun _ _ => rfl)

/-- Normalising height and time is normalising first the time and then the height. -/
theorem surface_eq_tail {X Y : BordismPoints ε} {M N : MooreBordism X Y}
    (S : Canon.TwoBordism M N) :
    hE.surface S = (hE.tail S.toSubmanifold).transport (hE.lineMap (ℝ × BordismAmbient))
      hE.contDiff_lineMap hE.contDiff_lineMap_symm := by
  rw [IsNormaliser.tail, SignedSubmanifold.transport_transport (hE.tailMap BordismAmbient)
    hE.contDiff_tailMap.1 hE.contDiff_tailMap.2 (hE.lineMap (ℝ × BordismAmbient))
    hE.contDiff_lineMap hE.contDiff_lineMap_symm
    (hE.contDiff_lineMap.comp hE.contDiff_tailMap.1)
    (hE.contDiff_tailMap.2.comp hE.contDiff_lineMap_symm)]
  exact SignedSubmanifold.eq_of_agreeOn_univ
    (SignedSubmanifold.agreeOn_transport_congr _ _ _ _ _ _ _ isOpen_univ fun _ _ => rfl)

end IsNormaliser

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N P : MooreBordism X Y}
  {r L w : ℝ} {E a b : ℝ → ℝ} {hE : IsNormaliser r E}

/-- The maps of the segment given by a seam pair. -/
def sideLeft (hp : IsSeamPair hE L w a b) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨a u, (hp.left_mem u.2).1, (hp.left_mem u.2).2.trans hp.image_mem.2⟩

/-- The second map of the segment given by a seam pair. -/
def sideRight (hp : IsSeamPair hE L w a b) (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨b u, hp.image_mem.1.trans (hp.right_mem u.2).1, (hp.right_mem u.2).2⟩

/-- A map of the segment applied to a point of a cylinder. -/
theorem sideVal_cylinderMap (X : BordismPoints ε) (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (q : (Unoriented.BordismB.cylinder (pointManifold X)).carrier) :
    sideVal X (Unoriented.BordismB.cylinderMap (pointManifold X) k q) =
      ((k (Unoriented.BordismB.cylinderDiffeomorph (pointManifold X) q).1 : ℝ),
        (sideVal X q).2) := by
  rw [sideVal, Unoriented.BordismB.cylinderMap, Diffeomorph.apply_symm_apply]
  rfl

/-- The cylinder over a set of points is a gluing of two copies of itself, by the maps of a seam
applied to the segment. -/
theorem isGluing_sideMap (X : BordismPoints ε) (hp : IsSeamPair hE L w a b) :
    Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder (pointManifold X))
      (Unoriented.BordismB.cylinder (pointManifold X))
      (Unoriented.BordismB.cylinder (pointManifold X))
      (Unoriented.BordismB.cylinderMap (pointManifold X) (sideLeft hp))
      (Unoriented.BordismB.cylinderMap (pointManifold X) (sideRight hp)) := by
  set C := X.toSubmanifold.cylinder
  have hrange : range (sideVal X) = C.carrier ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient) := by
    rw [range_sideVal]
    exact Set.ext fun q => ⟨fun h => ⟨⟨trivial, h.2⟩, h.1, trivial⟩, fun h => ⟨h.2.1, h.1.2⟩⟩
  have hA : IsBoxEmbedding C C (Icc (0 : ℝ) 1 ×ˢ univ) (hp.left.lineMap BordismAmbient) :=
    hp.isBoxEmbedding_left isOpen_univ (subset_univ _)
      (by rw [hp.left.transport_cylinder]; exact .refl _ _)
  have hB : IsBoxEmbedding C C (Icc (0 : ℝ) 1 ×ˢ univ) (hp.right.lineMap BordismAmbient) :=
    hp.isBoxEmbedding_right isOpen_univ (subset_univ _)
      (by rw [hp.right.transport_cylinder]; exact .refl _ _)
  have hι := isSmoothDomain_sideVal X
  have h₁ : Unoriented.BordismB.cylinderMap (pointManifold X) (sideLeft hp) =
      hA.map hrange hrange := funext fun q => hι.injective (by
    rw [hA.val_map hrange hrange, sideVal_cylinderMap]
    rfl)
  have h₂ : Unoriented.BordismB.cylinderMap (pointManifold X) (sideRight hp) =
      hB.map hrange hrange := funext fun q => hι.injective (by
    rw [hB.val_map hrange hrange, sideVal_cylinderMap]
    rfl)
  rw [h₁, h₂]
  have hs := hp.isSeamSplit hA hB hι hι hι (isSmoothDomain_incl X.toSubmanifold) hrange hrange
    hrange (by rw [SignedSubmanifold.range_incl, inter_univ]) hp.width_pos le_rfl
    (fun p _ => sideVal_outCollar X p) (fun p _ => sideVal_inCollar X p) (.refl _ _)
  refine .mk (hA.contMDiff_map hrange hrange hι hι).continuous
    (hB.contMDiff_map hrange hrange hι hι).continuous (hA.injective_map hrange hrange hι)
    (hB.injective_map hrange hrange hι) hs.range_union hs.eq_iff
    (fun z hz => hA.isLocalDiffeomorphAt_map hrange hrange hι hι (hs.range_left_mem_nhds hz))
    (fun z hz => hB.isLocalDiffeomorphAt_map hrange hrange hι hι (hs.range_right_mem_nhds hz))
    hs.isLocalDiffeomorphAt_bicollar ⟨w, hp.width_pos, fun p hpw => ?_⟩
    ⟨w, hp.width_pos, fun p hpw => ?_⟩
  · refine hι.injective ((hA.val_map hrange hrange _).trans ?_)
    rw [sideVal_inCollar]
    refine Prod.ext ?_ rfl
    exact hp.left_fix _ (collarProfile_mem (halfLineCoord_nonneg p.1) (le_of_lt hpw)).1
  · refine hι.injective ((hB.val_map hrange hrange _).trans ?_)
    rw [sideVal_outCollar]
    refine Prod.ext ?_ rfl
    exact hp.right_fix _ (collarProfile_mem (halfLineCoord_nonneg p.1) (le_of_lt hpw)).1

/-- Near `0` the profile of the collars of a square is the standard one. -/
theorem exists_squareProfile_eq (S : Canon.TwoBordism M N) :
    ∃ w > 0, ∀ r, 0 ≤ r → r < w → squareProfile S r = collarProfile r :=
  (isCollarProfile_square S).exists_eq

/-- The unit box of heights and times. -/
def unitBox : Set SurfaceAmbient :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient))

/-- The points of a square are those of the normalised surface over the unit box. -/
theorem range_squareVal (S : Canon.TwoBordism M N) :
    range (squareVal (S := S)) = (normaliseSurface S).toSubmanifold.carrier ∩ unitBox :=
  Subtype.range_coe

/-- The heights at which a vertical composite is cut, and maps of a seam there: they embed the two
squares into that of the composite and leave it a cylinder on the middle bordism near the cut. -/
theorem exists_verticalSeam {S : Canon.TwoBordism M N} {T : Canon.TwoBordism N P}
    {U : Canon.TwoBordism M P} (h : Canon.TwoBordism.IsVertComp S T U) :
    ∃ (r L w : ℝ) (E a b : ℝ → ℝ) (hE : IsNormaliser r E) (hp : IsSeamPair hE L w a b),
      IsBoxEmbedding (normaliseSurface S).toSubmanifold (normaliseSurface U).toSubmanifold unitBox
        (hp.left.lineMap (ℝ × BordismAmbient)) ∧
      IsBoxEmbedding (normaliseSurface T).toSubmanifold (normaliseSurface U).toSubmanifold unitBox
        (hp.right.lineMap (ℝ × BordismAmbient)) ∧
      SignedSubmanifold.AgreeOn ((hE.homeo.symm ⁻¹' Ioo (L - w) (L + w)) ×ˢ univ)
        (normaliseSurface U).toSubmanifold (normalise N).toSubmanifold.cylinder := by
  obtain ⟨c, k₁, k₂, hk, hS, hT, hUS, hUT⟩ := h
  obtain ⟨R₁, hR₁⟩ := exists_isBoxed S
  obtain ⟨R₂, hR₂⟩ := exists_isBoxed T
  obtain ⟨R₃, hR₃⟩ := exists_isBoxed U
  obtain ⟨L, hL⟩ : ∃ L, L = (k₁ + k₂) / 2 := ⟨_, rfl⟩
  set η := min (1 / 2) ((k₂ - k₁) / 2)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη' : η ≤ 1 / 2 := min_le_left _ _
  have hk₁ : k₁ ≤ L - η := by linarith [min_le_right (1 / 2) ((k₂ - k₁) / 2)]
  have hk₂ : L + η ≤ k₂ := by linarith [min_le_right (1 / 2) ((k₂ - k₁) / 2)]
  set B := max (max R₁ (max R₂ R₃)) (max (L - c + η) (k₁ - c))
  have hB₁ : R₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂ : R₂ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB₃ : R₃ ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hB₄ : L - c + η ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₅ : k₁ - c ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB0 : 1 ≤ B := hR₁.one_le.trans hB₁
  obtain ⟨r, E, α, β, C, hE, hr, -, -, w, hw, hspec⟩ :=
    exists_isSeamPair (L - c) |L| (R := B + 1) (half_pos hη) (by linarith)
  obtain ⟨hp, -, hfix, hshift⟩ := hspec L le_rfl
  rw [abs_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ B + 1)] at hr
  have hL0 := abs_nonneg L
  have hs0 := abs_nonneg (L - c)
  have hEL : E L = Real.sigmoid L :=
    hE.eq_sigmoid L ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩
  -- the agreements, with the time normalised
  have hN : hE.tail N.toSubmanifold.cylinder = (normalise N).toSubmanifold.cylinder := by
    rw [hE.tail_cylinder, ← normalise_eq N hE (by linarith [hR₁.length_right])]
  have hP : hE.tail P.toSubmanifold.cylinder = (normalise P).toSubmanifold.cylinder := by
    rw [hE.tail_cylinder, ← normalise_eq P hE (by linarith [hR₂.length_right])]
  have hS' : SignedSubmanifold.AgreeOn (Ioi (L - η) ×ˢ univ) (hE.tail S.toSubmanifold)
      (normalise N).toSubmanifold.cylinder :=
    hN ▸ hE.tail_agreeOn (hS.mono fun q hq => show k₁ < q.1 from hk₁.trans_lt hq.1)
  have hT' : SignedSubmanifold.AgreeOn (Iio (L + η) ×ˢ univ)
      (hE.tail (T.toSubmanifold.translate c)) (normalise N).toSubmanifold.cylinder :=
    hN ▸ hE.tail_agreeOn (hT.mono fun q hq => show q.1 < k₂ from lt_of_lt_of_le hq.1 hk₂)
  have hUS' : SignedSubmanifold.AgreeOn (Iio k₂ ×ˢ univ) (hE.tail U.toSubmanifold)
      (hE.tail S.toSubmanifold) :=
    hE.tail_agreeOn (hUS.mono fun q hq => hq.1)
  have hUT' : SignedSubmanifold.AgreeOn (Ioi k₁ ×ˢ univ) (hE.tail U.toSubmanifold)
      (hE.tail (T.toSubmanifold.translate c)) :=
    hE.tail_agreeOn (hUT.mono fun q hq => hq.1)
  have hK : SignedSubmanifold.AgreeOn (Ioo (L - η) (L + η) ×ˢ univ) (hE.tail U.toSubmanifold)
      (normalise N).toSubmanifold.cylinder :=
    (hUS'.mono fun q hq => ⟨hq.1.2.trans_le hk₂, trivial⟩).trans
      (hS'.mono fun q hq => ⟨hq.1.1, trivial⟩)
  have hTtop : SignedSubmanifold.AgreeOn (Ioi B ×ˢ univ) (hE.tail T.toSubmanifold)
      (normalise P).toSubmanifold.cylinder :=
    hP ▸ hE.tail_agreeOn ((hR₂.mono hB₂).top)
  have hUtop : SignedSubmanifold.AgreeOn (Ioi (B + (L - (L - c))) ×ˢ univ)
      (hE.tail U.toSubmanifold) (normalise P).toSubmanifold.cylinder := by
    have h' := (hUT.mono (U' := Ioi (B + c) ×ˢ univ) fun q hq => show k₁ < q.1 by
      linarith [mem_Ioi.1 hq.1]).trans
        (((hR₂.mono hB₂).top.translate c).mono fun q hq => ⟨mem_Ioi.2 (show B < q.1 - c by
          linarith [mem_Ioi.1 hq.1]), trivial⟩)
    rw [SignedSubmanifold.hasSign_translate_cylinder] at h'
    rw [sub_sub_cancel, ← hP]
    exact hE.tail_agreeOn h'
  have hTlow : SignedSubmanifold.AgreeOn (Iio (L - c + η) ×ˢ univ) (hE.tail T.toSubmanifold)
      (normalise N).toSubmanifold.cylinder := by
    have h' := (hT'.translate (-c)).mono (U' := Iio (L - c + η) ×ˢ univ) fun q hq =>
      ⟨show q.1 - -c < L + η by linarith [mem_Iio.1 hq.1], trivial⟩
    rw [hE.tail_translate, SignedSubmanifold.translate_translate, add_neg_cancel,
      SignedSubmanifold.translate_zero, SignedSubmanifold.hasSign_translate_cylinder] at h'
    exact h'
  refine ⟨r, L, min w η, E, fun x => α (L, x), fun x => β (L, x), hE,
    hp.mono (lt_min hw hη) (min_le_left _ _), ?_, ?_, ?_⟩
  · refine hp.isBoxEmbedding_left (U := Iio (Real.sigmoid (L + η))) isOpen_Iio
      (fun x hx => lt_of_le_of_lt hx.2 (by rw [hEL]; exact Real.sigmoid_strictMono (by linarith)))
      ?_
    rw [normaliseSurface_eq (hR₃.mono hB₃) hE (by linarith),
      normaliseSurface_eq (hR₁.mono hB₁) hE (by linarith), hE.surface_eq_tail, hE.surface_eq_tail]
    exact agreeOn_seam_left hE (by linarith) hp.left hη hη' hS' hK
      (hUS'.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le (by linarith), trivial⟩) hfix
  · refine hp.isBoxEmbedding_right (U := Ioi (Real.sigmoid (L - η))) isOpen_Ioi
      (fun x hx => lt_of_lt_of_le (by rw [hEL]; exact Real.sigmoid_strictMono (by linarith)) hx.1)
      ?_
    rw [normaliseSurface_eq (hR₃.mono hB₃) hE (by linarith),
      normaliseSurface_eq (hR₂.mono hB₂) hE (by linarith), hE.surface_eq_tail, hE.surface_eq_tail]
    refine agreeOn_seam_right hE (s₀ := L - c) (b := B) ?_ hp.right hη hη'
      (by linarith) hTlow hK ?_ hTtop hUtop fun s hs => ?_
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ B)]
      linarith
    · rw [sub_sub_cancel, ← hE.tail_translate]
      exact hUT'.mono fun q hq => ⟨hk₁.trans_lt ((sub_lt_self L hη).trans hq.1), trivial⟩
    · exact hshift s ⟨by linarith [hs.1], hs.2⟩
  · rw [normaliseSurface_eq (hR₃.mono hB₃) hE (by linarith), hE.surface_eq_tail]
    exact (hE.agreeOn_cylinder hK).mono fun q hq =>
      ⟨Ioo_subset_Ioo (by linarith [min_le_right w η]) (by linarith [min_le_right w η]) hq.1,
        trivial⟩

/-- The square of a vertical composite of 2-bordisms is a vertical gluing of the two squares, by
maps which apply those of a seam to the height. -/
theorem exists_isVGluing_square {S : Canon.TwoBordism M N} {T : Canon.TwoBordism N P}
    {U : Canon.TwoBordism M P} (h : Canon.TwoBordism.IsVertComp S T U) :
    ∃ (r L w : ℝ) (E a b : ℝ → ℝ) (hE : IsNormaliser r E) (hp : IsSeamPair hE L w a b)
      (hA : IsBoxEmbedding (normaliseSurface S).toSubmanifold (normaliseSurface U).toSubmanifold
        unitBox (hp.left.lineMap (ℝ × BordismAmbient)))
      (hB : IsBoxEmbedding (normaliseSurface T).toSubmanifold (normaliseSurface U).toSubmanifold
        unitBox (hp.right.lineMap (ℝ × BordismAmbient))),
      Unoriented.BordismB.TwoBordism.IsVGluing (sideLeft hp) (sideRight hp) (square S) (square T)
        (square U) (hA.map (range_squareVal S) (range_squareVal U))
        (hB.map (range_squareVal T) (range_squareVal U)) := by
  obtain ⟨r, L, w, E, a, b, hE, hp, hA, hB, hC⟩ := exists_verticalSeam h
  refine ⟨r, L, w, E, a, b, hE, hp, hA, hB, ?_⟩
  obtain ⟨w₁, hw₁, hprofS⟩ := exists_squareProfile_eq S
  obtain ⟨w₂, hw₂, hprofT⟩ := exists_squareProfile_eq T
  obtain ⟨w₃, hw₃, hprofU⟩ := exists_squareProfile_eq U
  set c := min (min w₁ w₂) (min w₃ w)
  have hc : 0 < c := lt_min (lt_min hw₁ hw₂) (lt_min hw₃ hp.width_pos)
  have hle : c ≤ w₁ ∧ c ≤ w₂ ∧ c ≤ w₃ ∧ c ≤ w := by simp [c]
  have hS : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := S)) := isSmoothDomain_squareVal
  have hT : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := T)) := isSmoothDomain_squareVal
  have hU : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := U)) := isSmoothDomain_squareVal
  have hs : IsSeamSplit ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) (squareVal (S := U)) (slabVal (M := N))
      (seamLine hE L (ℝ × BordismAmbient)) c (hA.map (range_squareVal S) (range_squareVal U))
      (hB.map (range_squareVal T) (range_squareVal U)) (squareTargetCollar S)
      (squareSourceCollar T) := by
    refine hp.isSeamSplit hA hB hS hT hU isSmoothDomain_slabVal (range_squareVal S)
      (range_squareVal T) (range_squareVal U) (range_slabVal N) hc hle.2.2.2
      (fun p hpc => ?_) (fun p hpc => ?_)
      (hC.mono fun q hq => ⟨Ioo_subset_Ioo (by linarith) (by linarith) hq.1, trivial⟩)
    · show (1 - squareProfile S _, slabVal p.2) = _
      rw [hprofS _ (halfLineCoord_nonneg p.1) (by linarith)]
    · show (squareProfile T _, slabVal p.2) = _
      rw [hprofT _ (halfLineCoord_nonneg p.1) (by linarith)]
  have hl₁ := fun z hz =>
    hA.isLocalDiffeomorphAt_map (range_squareVal S) (range_squareVal U) hS hU
      (hs.range_left_mem_nhds (a := z) hz)
  have hl₂ := fun z hz =>
    hB.isLocalDiffeomorphAt_map (range_squareVal T) (range_squareVal U) hT hU
      (hs.range_right_mem_nhds (b := z) hz)
  have hcA := (hA.contMDiff_map (range_squareVal S) (range_squareVal U) hS hU).continuous
  have hcB := (hB.contMDiff_map (range_squareVal T) (range_squareVal U) hT hU).continuous
  have hiA := hA.injective_map (range_squareVal S) (range_squareVal U) hS
  have hiB := hB.injective_map (range_squareVal T) (range_squareVal U) hT
  refine ⟨⟨hcA, hcB⟩, ⟨hiA, hiB⟩, ⟨hs.range_union, hs.eq_iff⟩, hl₁, hl₂,
    hs.isLocalDiffeomorphAt_bicollar, ⟨c, hc, fun p hpc => ?_⟩, ⟨c, hc, fun p hpc => ?_⟩,
    isGluing_sideMap X hp, isGluing_sideMap Y hp, c, hc, fun p hpc => ?_, fun p hpc => ?_,
    fun p hpc => ?_, fun p hpc => ?_⟩
  all_goals
    have h0 := halfLineCoord_nonneg p.1
    have hpc' : halfLineCoord p.1 < c := hpc
  · refine hU.injective ((hA.val_map _ _ _).trans ?_)
    show (a (squareProfile S _), slabVal p.2) = (squareProfile U _, slabVal p.2)
    rw [hprofS _ h0 (by linarith), hprofU _ h0 (by linarith),
      hp.left_fix _ (collarProfile_mem h0 (by linarith : halfLineCoord p.1 ≤ w)).1]
  · refine hU.injective ((hB.val_map _ _ _).trans ?_)
    show (b (1 - squareProfile T _), slabVal p.2) = (1 - squareProfile U _, slabVal p.2)
    rw [hprofT _ h0 (by linarith), hprofU _ h0 (by linarith),
      hp.right_fix _ (collarProfile_mem h0 (by linarith : halfLineCoord p.1 ≤ w)).1]
  · refine hU.injective ((hA.val_map _ _ _).trans ?_)
    show (a (sideVal X p.2).1, squareProfile S _, (sideVal X p.2).2) = swapLine BordismAmbient
      (squareProfile U _, sideVal X (Unoriented.BordismB.cylinderMap _ (sideLeft hp) p.2))
    rw [hprofS _ h0 (by linarith), hprofU _ h0 (by linarith), sideVal_cylinderMap]
    rfl
  · refine hU.injective ((hB.val_map _ _ _).trans ?_)
    show (b (sideVal X p.2).1, squareProfile T _, (sideVal X p.2).2) = swapLine BordismAmbient
      (squareProfile U _, sideVal X (Unoriented.BordismB.cylinderMap _ (sideRight hp) p.2))
    rw [hprofT _ h0 (by linarith), hprofU _ h0 (by linarith), sideVal_cylinderMap]
    rfl
  · refine hU.injective ((hA.val_map _ _ _).trans ?_)
    show (a (sideVal Y p.2).1, 1 - squareProfile S _, (sideVal Y p.2).2) = swapLine BordismAmbient
      (reflectLine (ℝ × BordismAmbient) (squareProfile U _,
        sideVal Y (Unoriented.BordismB.cylinderMap _ (sideLeft hp) p.2)))
    rw [hprofS _ h0 (by linarith), hprofU _ h0 (by linarith), sideVal_cylinderMap]
    rfl
  · refine hU.injective ((hB.val_map _ _ _).trans ?_)
    show (b (sideVal Y p.2).1, 1 - squareProfile T _, (sideVal Y p.2).2) = swapLine BordismAmbient
      (reflectLine (ℝ × BordismAmbient) (squareProfile U _,
        sideVal Y (Unoriented.BordismB.cylinderMap _ (sideRight hp) p.2)))
    rw [hprofT _ h0 (by linarith), hprofU _ h0 (by linarith), sideVal_cylinderMap]
    rfl

/-- The class of the square of a vertical composite of 2-cells is a vertical composite of their
classes. -/
theorem isVComp_squareClass (x : TwoCell M N) (y : TwoCell N P) :
    ∃ k₁ k₂, Unoriented.BordismB.TwoBordism.Class.IsVComp k₁ k₂ (squareClass x) (squareClass y)
      (squareClass (x.vcomp y)) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := S.exists_isVertComp T
  obtain ⟨r, L, w, E, a, b, hE, hp, hA, hB, hg⟩ := exists_isVGluing_square hU
  exact ⟨_, _, square S, square T, square U, _, _, rfl, rfl,
    by rw [TwoCell.vcomp_mk hU, squareClass_mk], hg⟩

/-- The collar of the target of a square is a collar of that face. -/
theorem isFaceCollar_squareTargetCollar (S : Canon.TwoBordism M N) :
    BordismB.IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) (squareTargetCollar S) :=
  BordismB.isFaceCollar_of_compactSpace (squareTargetCollar_spec S).1 (squareTargetCollar_spec S).2.1

/-- The collar of the source of a square is a collar of that face. -/
theorem isFaceCollar_squareSourceCollar (S : Canon.TwoBordism M N) :
    BordismB.IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) (squareSourceCollar S) :=
  BordismB.isFaceCollar_of_compactSpace (squareSourceCollar_spec S).1 (squareSourceCollar_spec S).2.1

/-- The oriented square of a vertical composite of 2-bordisms of signed points is a vertical gluing
of the two oriented squares. -/
theorem exists_isVerticalGluing_orientedSquare {X Y : BordismPoints ℤˣ}
    {M N P : MooreBordism X Y} {S : Canon.TwoBordism M N} {T : Canon.TwoBordism N P}
    {U : Canon.TwoBordism M P} (h : Canon.TwoBordism.IsVertComp S T U) :
    ∃ j₁ j₂, BordismB.TwoBordism.IsVerticalGluing (orientedSquare S) (orientedSquare T)
      (orientedSquare U) j₁ j₂ := by
  obtain ⟨r, L, w, E, a, b, hE, hp, hA, hB, hcont, hinj, hcov, hl₁, hl₂, hbi, hsrc, htgt, -, -,
    ε', hε', hX₁, hX₂, hY₁, hY₂⟩ := exists_isVGluing_square h
  have hval : ∀ (Q : BordismPoints ℤˣ) (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (u : Icc (0 : ℝ) 1)
      (x : Q.toSubmanifold.Space),
      Unoriented.BordismB.cylinderMap (pointManifold Q) k
          ((Unoriented.BordismB.cylinderDiffeomorph (pointManifold Q)).symm (u, x)) =
        (Unoriented.BordismB.cylinderDiffeomorph (pointManifold Q)).symm (k u, x) :=
      fun Q k u x => by
    rw [Unoriented.BordismB.cylinderMap, Diffeomorph.apply_symm_apply]
  refine ⟨_, _, ⟨hcont, hinj, hcov, fun z hz => ⟨hl₁ z hz, ?_⟩, fun z hz => ⟨hl₂ z hz, ?_⟩, hbi,
    isFaceCollar_squareTargetCollar S, isFaceCollar_squareSourceCollar T⟩, hsrc, htgt,
    sideLeft hp, sideRight hp, ε', hε', fun t u x ht => ⟨?_, ?_⟩, fun t u y ht => ⟨?_, ?_⟩⟩
  · exact hA.preservesAt_map (pK := squarePoint) (pK' := squarePoint) _ _ isSmoothDomain_squareVal
      isSmoothDomain_squareVal (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])
      bijective_mfderiv_squarePoint bijective_mfderiv_squarePoint z
  · exact hB.preservesAt_map (pK := squarePoint) (pK' := squarePoint) _ _ isSmoothDomain_squareVal
      isSmoothDomain_squareVal (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])
      bijective_mfderiv_squarePoint bijective_mfderiv_squarePoint z
  · exact (hX₁ (t, _) ht).trans (congrArg (fun q => (square U).inCollar (t, q)) (hval X _ u x))
  · exact (hX₂ (t, _) ht).trans (congrArg (fun q => (square U).inCollar (t, q)) (hval X _ u x))
  · exact (hY₁ (t, _) ht).trans (congrArg (fun q => (square U).outCollar (t, q)) (hval Y _ u y))
  · exact (hY₂ (t, _) ht).trans (congrArg (fun q => (square U).outCollar (t, q)) (hval Y _ u y))

/-- The oriented class of a vertical composite of 2-cells is a vertical composite of their
classes. -/
theorem isVComp_orientedSquareClass {X Y : BordismPoints ℤˣ} {M N P : MooreBordism X Y}
    (x : TwoCell M N) (y : TwoCell N P) :
    BordismB.TwoBordism.Class.IsVComp (orientedSquareClass x) (orientedSquareClass y)
      (orientedSquareClass (x.vcomp y)) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := S.exists_isVertComp T
  obtain ⟨j₁, j₂, hg⟩ := exists_isVerticalGluing_orientedSquare hU
  exact ⟨orientedSquare S, orientedSquare T, orientedSquare U, j₁, j₂, rfl, rfl,
    by rw [TwoCell.vcomp_mk hU, orientedSquareClass_mk], hg⟩

end Bridge.Bord2

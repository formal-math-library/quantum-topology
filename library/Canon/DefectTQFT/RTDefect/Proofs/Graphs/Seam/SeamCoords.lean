/-
Coordinates along the seams of a glued model.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Topology.BandSurface
import Canon.Lemmas.Bordism.GluingDomains
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphSlice
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Coordinates along the seams

In a model glued from two, every circle of the common end is the middle of an annulus of one
sheet, whose band is the bicollar of the common end composed with the annulus of the circle.  The
height and the point of the circle are coordinates there, positively oriented.

## Main definitions

* `FieldTheoryResults.RTDefect.IsGluedModel`: a model whose sheets are covered by those of two models.
* `FieldTheoryResults.RTDefect.IsSeamChart`: coordinates along one seam.

## Main results

* `FieldTheoryResults.RTDefect.exists_seamChart`: every seam has coordinates.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' S'' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {Q : CircleModel θ S'} {R : CircleModel θ S''}
  {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface} {j₁ : V.carrier → X.carrier}
  {j₂ : V'.carrier → X.carrier} (M : WallModel k P Q V) (M' : WallModel k Q R V')
  (G : WallModel k P R X)

/-- The sheets of two models map into those of a third, band to band, and cover them. -/
structure IsGluedModel (f : (Σ i, (M.sheet i).carrier) → Σ i, (G.sheet i).carrier)
    (g : (Σ i, (M'.sheet i).carrier) → Σ i, (G.sheet i).carrier)
    (j₁ : V.carrier → X.carrier) (j₂ : V'.carrier → X.carrier) : Prop where
  /-- The maps keep the bands. -/
  band_left : ∀ p r, sigmaBand G (f p, r) = j₁ (sigmaBand M (p, r))
  /-- The maps keep the bands. -/
  band_right : ∀ p r, sigmaBand G (g p, r) = j₂ (sigmaBand M' (p, r))
  /-- The circles of the first end keep their collars. -/
  rim_in : ∀ l q, sigmaRim G (.inl l) q = f (sigmaRim M (.inl l) q)
  /-- The circles of the last end keep their collars. -/
  rim_out : ∀ l q, sigmaRim G (.inr l) q = g (sigmaRim M' (.inr l) q)
  /-- The images cover. -/
  cover : range f ∪ range g = univ
  /-- The maps are continuous. -/
  continuous_left : Continuous f
  /-- The maps are continuous. -/
  continuous_right : Continuous g

/-- The coordinates of height and of the point of the circle along the seam `l` in the sheet
`i`, good up to the height `δ`. -/
structure IsSeamChart (f : (Σ i, (M.sheet i).carrier) → Σ i, (G.sheet i).carrier)
    (g : (Σ i, (M'.sheet i).carrier) → Σ i, (G.sheet i).carrier)
    (j₁ : V.carrier → X.carrier) (j₂ : V'.carrier → X.carrier) (δ : ℝ) (l : Fin Q.count)
    (i : Fin G.count) (b : ℝ × Circle → (G.sheet i).carrier) : Prop where
  /-- The band is the bicollar of the common end over the annulus. -/
  band_eq : ∀ t z r, |t| < δ →
    G.band i (b (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus l (z, r))
  /-- Below the seam it is the collar of the first model. -/
  eq_left : ∀ t z, t ≤ 0 →
    (⟨i, b (t, z)⟩ : Σ i, (G.sheet i).carrier) = f (sigmaRim M (.inr l) (halfLineMk (-t), z))
  /-- Above the seam it is the collar of the second model. -/
  eq_right : ∀ t z, 0 ≤ t →
    (⟨i, b (t, z)⟩ : Σ i, (G.sheet i).carrier) = g (sigmaRim M' (.inl l) (halfLineMk t, z))
  /-- The coordinates are regular. -/
  isLocalDiffeomorphAt : ∀ t z, |t| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z)
  /-- The coordinates are positive. -/
  preservesAt : ∀ t z, |t| < δ → (FRS.realLine.prod Surface.circleOrientation).PreservesAt
    (G.sheet i).orientation b (t, z)

variable {M M' G} {f : (Σ i, (M.sheet i).carrier) → Σ i, (G.sheet i).carrier}
  {g : (Σ i, (M'.sheet i).carrier) → Σ i, (G.sheet i).carrier}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The bicollar is regular and positive near the seam. -/
theorem exists_bicollar_regular (hX : BordismB.IsGluing V V' X j₁ j₂) :
    ∃ δ > (0 : ℝ), ∀ t (y : S'.surface.carrier), |t| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (bicollar V V' j₁ j₂) (t, y) ∧
        (lineOrientation.prod S'.surface.orientation).PreservesAt X.orientation
          (bicollar V V' j₁ j₂) (t, y) := by
  set Good : ℝ → S'.surface.carrier → Prop := fun t y =>
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (bicollar V V' j₁ j₂) (t, y) ∧
      (lineOrientation.prod S'.surface.orientation).PreservesAt X.orientation
        (bicollar V V' j₁ j₂) (t, y)
  have h := (isCompact_univ (X := S'.surface.carrier)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := Good) fun y _ => by
      obtain ⟨Φ, hy, hΦ⟩ := hX.isLocalDiffeomorphAt_bicollar y
      have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), y),
          IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (bicollar V V' j₁ j₂) p :=
        Filter.eventually_of_mem (Φ.open_source.mem_nhds hy) fun p hp => ⟨Φ, hp, hΦ⟩
      exact h1.and ((hX.preservesAt_bicollar y).eventually
        ((hX.isLocalDiffeomorphAt_bicollar y).contMDiffAt.of_le (by simp)))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨δ, hδ, fun t y ht => hb (by simpa [Real.dist_eq] using ht) y (mem_univ y)⟩

/-- **Every seam has coordinates.** -/
theorem exists_seamChart (hX : BordismB.IsGluing V V' X j₁ j₂)
    (h : IsGluedModel M M' G f g j₁ j₂) :
    ∃ δ > (0 : ℝ), ∀ l, ∃ i b, IsSeamChart M M' G f g j₁ j₂ δ l i b := by
  obtain ⟨δ₀, hδ₀, hreg⟩ := exists_bicollar_regular hX
  obtain ⟨δ₁, hδ₁, hp₁⟩ := M.exists_product
  obtain ⟨δ₂, hδ₂, hp₂⟩ := M'.exists_product
  set δ := min δ₀ (min δ₁ δ₂)
  refine ⟨δ, lt_min hδ₀ (lt_min hδ₁ hδ₂), fun l => ?_⟩
  set lo : ℝ × Circle → Σ i, (G.sheet i).carrier := fun p =>
    f (sigmaRim M (.inr l) (halfLineMk (-p.1), p.2)) with hlo
  set hi : ℝ × Circle → Σ i, (G.sheet i).carrier := fun p =>
    g (sigmaRim M' (.inl l) (halfLineMk p.1, p.2)) with hhi
  have hband_lo : ∀ t z r, t ≤ 0 → -t < δ₁ →
      sigmaBand G (lo (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus l (z, r)) := by
    intro t z r ht htδ
    rw [hlo, h.band_left, IsGluing.bicollar_of_nonpos ht]
    refine congrArg j₁ ((hp₁ _ ?_ z r).2 l)
    exact (halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ -t)).trans_lt htδ
  have hband_hi : ∀ t z r, 0 ≤ t → t < δ₂ →
      sigmaBand G (hi (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus l (z, r)) := by
    intro t z r ht htδ
    rw [hhi, h.band_right, hX.bicollar_of_nonneg ht]
    refine congrArg j₂ ((hp₂ _ ?_ z r).1 l)
    exact (halfLineCoord_mk_of_nonneg ht).trans_lt htδ
  have hseam : ∀ z, lo (0, z) = hi (0, z) := fun z => by
    have e := (hband_lo 0 z 0 le_rfl (by rwa [neg_zero])).trans (hband_hi 0 z 0 le_rfl hδ₂).symm
    have e' := G.injective_band (a₁ := ⟨(lo (0, z)).1, (lo (0, z)).2, 0⟩)
      (a₂ := ⟨(hi (0, z)).1, (hi (0, z)).2, 0⟩) e
    exact congrArg (fun p : Σ i, (G.sheet i).carrier × ℝ =>
      (⟨p.1, p.2.1⟩ : Σ i, (G.sheet i).carrier)) e'
  have hclo : Continuous lo := h.continuous_left.comp (continuous_sigmaMk.comp
    ((M.isLocalDiffeomorph_rim _).contMDiff.continuous.comp
      ((continuous_halfLineMk.comp continuous_fst.neg).prodMk continuous_snd)))
  have hchi : Continuous hi := h.continuous_right.comp (continuous_sigmaMk.comp
    ((M'.isLocalDiffeomorph_rim _).contMDiff.continuous.comp
      ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)))
  set a : ℝ × Circle → Σ i, (G.sheet i).carrier := fun p => if p.1 ≤ 0 then lo p else hi p
  have ha_lo : ∀ t z, t ≤ 0 → a (t, z) = lo (t, z) := fun t z ht => if_pos ht
  have ha_hi : ∀ t z, 0 ≤ t → a (t, z) = hi (t, z) := fun t z ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact (if_pos le_rfl).trans (hseam z)
    · exact if_neg (not_le.2 ht)
  have hca : Continuous a := by
    refine continuous_if_le continuous_fst continuous_const hclo.continuousOn hchi.continuousOn ?_
    rintro ⟨t, z⟩ rfl
    exact hseam z
  have hidx : IsLocallyConstant fun p => (a p).1 :=
    (IsLocallyConstant.iff_isOpen_fiber.2 fun i => by
      rw [show (Sigma.fst ⁻¹' {i} : Set (Σ i, (G.sheet i).carrier)) =
        range (Sigma.mk i) from Set.ext fun ⟨j, x⟩ => ⟨
          fun (e : j = i) => by subst e; exact ⟨x, rfl⟩,
          by rintro ⟨y, hy⟩; exact (congrArg Sigma.fst hy).symm⟩]
      exact isOpen_range_sigmaMk).comp_continuous hca
  have hex : ∀ p, ∃ y, (⟨(a (0, 1)).1, y⟩ : Σ i, (G.sheet i).carrier) = a p := fun p => by
    have e : (a p).1 = (a (0, 1)).1 := hidx.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ p) (mem_univ _)
    revert e
    generalize a p = q
    generalize (a (0, 1)).1 = i
    rintro rfl
    exact ⟨q.2, rfl⟩
  set i := (a (0, 1)).1
  choose b hb using hex
  have hbeq : ∀ t z r, |t| < δ →
      G.band i (b (t, z), r) = bicollar V V' j₁ j₂ (t, Q.annulus l (z, r)) := by
    intro t z r ht
    have hd := (abs_lt.1 ht)
    rw [show G.band i (b (t, z), r) = sigmaBand G (a (t, z), r) by rw [← hb]; rfl]
    rcases le_total t 0 with h0 | h0
    · rw [ha_lo t z h0]
      exact hband_lo t z r h0 (by linarith [min_le_right δ₀ (min δ₁ δ₂), min_le_left δ₁ δ₂])
    · rw [ha_hi t z h0]
      exact hband_hi t z r h0 (by linarith [min_le_right δ₀ (min δ₁ δ₂), min_le_right δ₁ δ₂])
  set A : (ℝ × Circle) × ℝ → X.carrier := bicollar V V' j₁ j₂ ∘
    Prod.map id (Q.annulus l) ∘ Equiv.prodAssoc ℝ Circle ℝ
  have key : ∀ t z, |t| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z) ∧
      (DefectTQFT.FRS.realLine.prod Surface.circleOrientation).PreservesAt
        (G.sheet i).orientation b (t, z) := by
    intro t z ht
    obtain ⟨hβ, hβo⟩ := hreg t (Q.annulus l (z, 0)) (ht.trans_le (min_le_left _ _))
    have hP : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id (Q.annulus l)) (t, (z, (0 : ℝ))) :=
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (Q.isLocalDiffeomorph l _)
    let D : Diffeomorph ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ((ℝ × Circle) × ℝ) (ℝ × (Circle × ℝ)) ∞ :=
      { toEquiv := Equiv.prodAssoc ℝ Circle ℝ
        contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
        contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd) }
    have hassoc := D.isLocalDiffeomorph ((t, z), (0 : ℝ))
    have hA : IsLocalDiffeomorphAt ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ A
        ((t, z), (0 : ℝ)) :=
      (hassoc.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × S'.surface.carrier) hP).comp (𝓡∂ (2 + 1))
        X.carrier hβ
    have hev : A =ᶠ[𝓝 ((t, z), (0 : ℝ))] G.band i ∘ Prod.map b id := by
      have : ∀ᶠ p in 𝓝 ((t, z), (0 : ℝ)), |(p : (ℝ × Circle) × ℝ).1.1| < δ :=
        (continuous_fst.comp continuous_fst).abs.continuousAt.eventually_lt continuousAt_const ht
      exact this.mono fun p hp => (hbeq p.1.1 p.1.2 p.2 hp).symm
    have hAb := isLocalDiffeomorphAt_congr_of_eventuallyEq hA hev
    have hinj : Injective (G.band i) := fun p q e => by
      have := G.injective_band (a₁ := ⟨i, p⟩) (a₂ := ⟨i, q⟩) e
      exact eq_of_heq (Sigma.mk.inj this).2
    have hH : IsLocalDiffeomorphAt ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map b id) ((t, z), (0 : ℝ)) :=
      isLocalDiffeomorphAt_of_comp_left hinj (G.isLocalDiffeomorph_band i _) hAb
    have hsw := (((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ℝ (ℝ × Circle)
      ∞).isLocalDiffeomorph ((0 : ℝ), (t, z))).comp ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        ((G.sheet i).carrier × ℝ) hH).comp
        (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (ℝ × (G.sheet i).carrier)
        ((Diffeomorph.prodComm (𝓡∂ 2) 𝓘(ℝ, ℝ) (G.sheet i).carrier ℝ ∞).isLocalDiffeomorph _)
    have hbd : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z) :=
      isLocalDiffeomorphAt_of_prodMap_id (r := (0 : ℝ)) hsw
    refine ⟨hbd, ?_⟩
    have hPo : (lineOrientation.prod (Surface.circleOrientation.prod DefectTQFT.FRS.realLine)
        ).PreservesAt (lineOrientation.prod S'.surface.orientation)
        (Prod.map id (Q.annulus l)) (t, (z, (0 : ℝ))) :=
      Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Q.preserves l _) mdifferentiableAt_id
        ((Q.isLocalDiffeomorph l).contMDiff.mdifferentiableAt (by simp))
    have hAo : ((lineOrientation.prod Surface.circleOrientation).prod
        DefectTQFT.FRS.realLine).PreservesAt X.orientation A ((t, z), (0 : ℝ)) :=
      Manifold.Orientation.PreservesAt.comp
        (f := Prod.map id (Q.annulus l) ∘ Equiv.prodAssoc ℝ Circle ℝ) hβo
        (Manifold.Orientation.PreservesAt.comp (f := Equiv.prodAssoc ℝ Circle ℝ) hPo
          (Manifold.Orientation.preserves_prodAssoc _ _ _ _)
          (hP.mdifferentiableAt (by simp)) (hassoc.mdifferentiableAt (by simp)))
        (hβ.mdifferentiableAt (by simp))
        (MDifferentiableAt.comp (f := Equiv.prodAssoc ℝ Circle ℝ) (x := ((t, z), (0 : ℝ)))
          (hP.mdifferentiableAt (by simp)) (hassoc.mdifferentiableAt (by simp)))
    have hHo := Manifold.Orientation.PreservesAt.of_comp_left (G.preserves_band i _)
      (hAo.congr_of_eventuallyEq hev) ((G.isLocalDiffeomorph_band i _).mdifferentiableAt (by simp))
      (hH.mdifferentiableAt (by simp))
    exact hHo.fst_of_prodMap (Manifold.Orientation.preservesAt_id _ _)
      (hbd.mfderivToContinuousLinearEquiv (by simp)).bijective
      (hbd.mdifferentiableAt (by simp)) mdifferentiableAt_id
  exact ⟨i, b,
    { band_eq := hbeq
      eq_left := fun t z ht => (hb _).trans (ha_lo t z ht)
      eq_right := fun t z ht => (hb _).trans (ha_hi t z ht)
      isLocalDiffeomorphAt := fun t z ht => (key t z ht).1
      preservesAt := fun t z ht => (key t z ht).2 }⟩

end FieldTheoryResults.RTDefect

/-
The cylinder over a surface cut along a handlebody squeezed into its collar.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LineCollar
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# The cylinder cut along the image of a second handlebody

The cylinder `[0, 1] × S` lies in space as the band of a collar between the depths `u₀ < u₁`, the
incoming end outside.  If a diffeomorphism `ψ` of space carries the core at depth `w` of a second
collared handlebody, with boundary `L`, strictly between the two cores of the band, the boundary
of that image cuts the cylinder into a bordism from `S` to `L`, the part outside, and one from `L`
to `S`, the part inside.

## Main definitions

* `GilmerMasbaum.cylinderLine`, `GilmerMasbaum.cylinderPoint`: the cylinder in space and back.

## Main results

* `GilmerMasbaum.exists_isGluing_nestedCut`: the two parts glue to the cylinder.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace GilmerMasbaum

open BordismB (cylinder cylinderDiffeomorph)
open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)

variable {g : ℕ} {S : BordismB.ClosedOrientedManifold 2}

/-- The cylinder over `S` in space, between the depths `u₀` and `u₁` of a collar. -/
def cylinderLine (c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g])
    (u₀ u₁ : ℝ) (z : (cylinder S).carrier) : EuclideanSpace ℝ (Fin 3) :=
  lineCollar c (u₀ + (u₁ - u₀) * ((cylinderDiffeomorph S z).1 : ℝ), (cylinderDiffeomorph S z).2)

/-- The point of the cylinder at a point of the band. -/
def cylinderPoint [Nonempty S.carrier]
    (c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g])
    (u₀ u₁ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : (cylinder S).carrier :=
  (cylinderDiffeomorph S).symm
    (Set.projIcc (0 : ℝ) 1 zero_le_one (((invFun (lineCollar c) v).1 - u₀) / (u₁ - u₀)),
      (invFun (lineCollar c) v).2)

variable {c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c) {u₀ u₁ : ℝ}

include hc in
/-- The cylinder goes continuously into space. -/
theorem continuous_cylinderLine : Continuous (cylinderLine c u₀ u₁) :=
  (contMDiff_lineCollar hc).continuous.comp
    ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
      (continuous_fst.comp (cylinderDiffeomorph S).continuous)))).prodMk
        (continuous_snd.comp (cylinderDiffeomorph S).continuous))

variable [Nonempty S.carrier]

include hc in
/-- Back from space. -/
theorem cylinderPoint_cylinderLine (hu : u₀ < u₁) (z : (cylinder S).carrier) :
    cylinderPoint c u₀ u₁ (cylinderLine c u₀ u₁ z) = z := by
  have hne : u₁ - u₀ ≠ 0 := sub_ne_zero.2 hu.ne'
  rw [cylinderPoint, cylinderLine, leftInverse_invFun (injective_lineCollar hc) _]
  simp [hne, Set.projIcc_val]

include hc in
/-- The cylinder lies injectively in space. -/
theorem injective_cylinderLine (hu : u₀ < u₁) : Injective (cylinderLine c u₀ u₁) :=
  LeftInverse.injective (cylinderPoint_cylinderLine hc hu)

include hc in
/-- To space and back on the band. -/
theorem cylinderLine_cylinderPoint (hu : u₀ < u₁) {q : ℝ × S.carrier} (hq : q.1 ∈ Icc u₀ u₁) :
    cylinderLine c u₀ u₁ (cylinderPoint c u₀ u₁ (lineCollar c q)) = lineCollar c q := by
  have hne : u₁ - u₀ ≠ 0 := sub_ne_zero.2 hu.ne'
  have hmem : (q.1 - u₀) / (u₁ - u₀) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hq.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hq.2])⟩
  rw [cylinderPoint, leftInverse_invFun (injective_lineCollar hc) _, cylinderLine,
    Diffeomorph.apply_symm_apply, Set.projIcc_of_mem _ hmem]
  simp only [mul_div_cancel₀ _ hne, add_sub_cancel]

include hc in
/-- Near a point of the open band the map back is a diffeomorphism that keeps orientation. -/
theorem isLocalDiffeomorphAt_cylinderPoint (hu : u₀ < u₁) {q : ℝ × S.carrier}
    (hq : q.1 ∈ Ioo u₀ u₁) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (cylinderPoint c u₀ u₁) (lineCollar c q) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (cylinder S).orientation
        (cylinderPoint c u₀ u₁) (lineCollar c q) := by
  have hd : 0 < u₁ - u₀ := sub_pos.2 hu
  have hL := isLocalDiffeomorph_lineCollar hc q
  have hinv : invFun (lineCollar c) =ᶠ[𝓝 (lineCollar c q)] hL.localInverse :=
    hL.localInverse_eventuallyEq_right.mono fun v hv =>
      (congrArg (invFun (lineCollar c)) hv).symm.trans
        (leftInverse_invFun (injective_lineCollar hc) _)
  have hI : IsLocalDiffeomorphAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (invFun (lineCollar c))
      (lineCollar c q) :=
    hL.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq hinv
  have hq' : invFun (lineCollar c) (lineCollar c q) = q :=
    leftInverse_invFun (injective_lineCollar hc) q
  have hIo : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.lineOrientation.prod S.orientation) (invFun (lineCollar c)) (lineCollar c q) := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := lineCollar c)
      (by rw [hq']; exact preserves_lineCollar hc q) ?_
      ((isLocalDiffeomorph_lineCollar hc _).mdifferentiableAt (by simp))
      (hI.mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      (hL.localInverse_eventuallyEq_right.mp (hinv.mono fun v h hv =>
        ((congrArg (lineCollar c) h).trans hv).symm))
  -- the band parameters
  let A : ℝ × S.carrier → Icc (0 : ℝ) 1 × S.carrier := fun p =>
    (Set.projIcc (0 : ℝ) 1 zero_le_one ((p.1 - u₀) / (u₁ - u₀)), p.2)
  have hmem : (q.1 - u₀) / (u₁ - u₀) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hq.1]) hd, (div_lt_one hd).2 (by linarith [hq.2])⟩
  have hA : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ A q :=
    Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 2) (N := S.carrier)
      Manifold.isRealCoord_Icc (U := Ioo u₀ u₁) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo
      (φ := fun t => (t - u₀) / (u₁ - u₀)) (ψ := fun s => u₀ + (u₁ - u₀) * s) (by fun_prop)
      (by fun_prop)
      (fun t ht _ => ⟨⟨div_pos (by linarith [ht.1]) hd, (div_lt_one hd).2 (by linarith [ht.2])⟩,
        div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩)
      (fun s hs _ => ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, mem_univ _⟩)
      (fun t _ _ => by field_simp; ring) (fun s _ _ => by field_simp; ring) hq
  have hAo : (Manifold.lineOrientation.prod S.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod S.orientation) A q := by
    have h1 : HasDerivAt (fun t : ℝ => (t - u₀) / (u₁ - u₀)) (1 / (u₁ - u₀)) q.1 :=
      ((hasDerivAt_id q.1).sub_const u₀).div_const _
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one)
        ((q.1 - u₀) / (u₁ - u₀)) :=
      ((contMDiffOn_projIcc _ ⟨hmem.1.le, hmem.2.le⟩).contMDiffAt
        (Icc_mem_nhds hmem.1 hmem.2)).mdifferentiableAt (n := 1) one_ne_zero
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_projIcc hmem.1 hmem.2)
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos h1 (by positivity) _)
        h2 h1.differentiableAt.mdifferentiableAt)
      (Manifold.Orientation.preservesAt_id _ _)
      (MDifferentiableAt.comp q.1 h2 h1.differentiableAt.mdifferentiableAt) mdifferentiableAt_id
  have hAI : IsLocalDiffeomorphAt (𝓡 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ (A ∘ invFun (lineCollar c))
      (lineCollar c q) := hI.comp _ _ (by rw [hq']; exact hA)
  refine ⟨hAI.comp _ _ ((cylinderDiffeomorph S).symm.isLocalDiffeomorph _), ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := (cylinderDiffeomorph S).symm)
    (f := A ∘ invFun (lineCollar c)) (BordismB.preserves_cylinderDiffeomorph_symm S _)
    (Manifold.Orientation.PreservesAt.comp (g := A) (f := invFun (lineCollar c))
      (by rw [hq']; exact hAo) hIo (by rw [hq']; exact hA.mdifferentiableAt (by simp))
      (hI.mdifferentiableAt (by simp)))
    ((cylinderDiffeomorph S).symm.mdifferentiable (by simp) _)
    (hAI.mdifferentiableAt (by simp))

section Cut

variable {g' : ℕ} {L : BordismB.ClosedOrientedManifold 2}
  {c' : L.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g']}
  (hc' : IsBoundaryCollar (Canon.Skein.thickeningOrientation L.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g']) c')

omit [Nonempty S.carrier] in
include hc hc' in
/-- A width of the band about the seam: it stays in the shell between the two cores. -/
theorem exists_shellWidth (w : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hinner : collarCore c u₁ ⊆ ψ '' openCore c' w)
    (houter : ψ '' collarCore c' w ⊆ openCore c u₀) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ s ∈ Icc (w - δ) (w + δ), ∀ y : L.carrier, ∃ q : ℝ × S.carrier,
        q.1 ∈ Ioo u₀ u₁ ∧ lineCollar c q = ψ (lineCollar c' (s, y))) ∧
      ψ '' collarCore c' (w - δ) ⊆ openCore c u₀ ∧
      collarCore c u₁ ⊆ ψ '' openCore c' (w + δ) := by
  obtain ⟨δ, hδ, hband⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (w - δ) (w + δ), ∀ y : L.carrier,
      ψ (lineCollar c' (s, y)) ∈ openCore c u₀ \ collarCore c u₁ := by
    have hV : IsOpen ((fun p : ℝ × L.carrier => ψ (lineCollar c' p)) ⁻¹'
        (openCore c u₀ \ collarCore c u₁)) :=
      ((isOpen_openCore hc u₀).sdiff (isCompact_collarCore hc u₁).isClosed).preimage
        (ψ.continuous.comp (contMDiff_lineCollar hc').continuous)
    obtain ⟨U, V, hU, -, hwU, hV', hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := w))
      (isCompact_univ (X := L.carrier)) hV (by
        rintro ⟨s, y⟩ ⟨rfl, -⟩
        refine ⟨houter (mem_image_of_mem _ ((lineCollar_mem_collarCore_iff hc').2 le_rfl)),
          fun h => ?_⟩
        obtain ⟨v, hv, e⟩ := hinner h
        rw [ψ.injective e, lineCollar_mem_openCore_iff hc'] at hv
        exact lt_irrefl _ hv)
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hwU rfl))
    exact ⟨δ, hδ, fun s hs y => hUV (mk_mem_prod
      (hball (by rwa [Real.closedBall_eq_Icc])) (hV' (mem_univ y)))⟩
  have hshell : ∀ s ∈ Icc (w - δ) (w + δ), ∀ y : L.carrier, ∃ q : ℝ × S.carrier,
      q.1 ∈ Ioo u₀ u₁ ∧ lineCollar c q = ψ (lineCollar c' (s, y)) := fun s hs y => by
    obtain ⟨h0, h1⟩ := hband s hs y
    obtain ⟨q, hq⟩ := exists_lineCollar_eq (openCore_subset_collarCore _ h0)
      fun h => h1 (openCore_subset_collarCore _ h)
    rw [← hq] at h0 h1
    exact ⟨q, ⟨(lineCollar_mem_openCore_iff hc).1 h0,
      not_le.1 fun h => h1 ((lineCollar_mem_collarCore_iff hc).2 h)⟩, hq⟩
  have houterδ : ψ '' collarCore c' (w - δ) ⊆ openCore c u₀ := by
    rw [collarCore_eq_union hc' (show w - δ ≤ w by linarith), image_union]
    refine union_subset houter ?_
    rintro _ ⟨_, ⟨⟨s, y⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩, rfl⟩
    exact (hband s ⟨h1, by linarith⟩ y).1
  have hinnerδ : collarCore c u₁ ⊆ ψ '' openCore c' (w + δ) := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hinner hx
    by_contra hn
    have h : v ∉ openCore c' (w + δ) := fun h' => hn (mem_image_of_mem ψ h')
    obtain ⟨q, rfl⟩ := exists_lineCollar_eq (openCore_subset_collarCore w hv) h
    rw [lineCollar_mem_openCore_iff hc'] at hv h
    exact (hband q.1 ⟨by linarith, not_lt.1 h⟩ q.2).2 hx
  exact ⟨δ, hδ, hshell, houterδ, hinnerδ⟩

include hc hc' in
/-- The seam band is a bicollar that keeps orientation. -/
theorem isLocalDiffeomorphAt_seamBand (hu : u₀ < u₁) (w : ℝ)
    {ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hψ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ)
    {p : ℝ × L.carrier} {q : ℝ × S.carrier} (hq : q.1 ∈ Ioo u₀ u₁)
    (e : lineCollar c q = ψ (lineCollar c' (w + p.1, p.2))) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
        (fun p : ℝ × L.carrier => cylinderPoint c u₀ u₁ (ψ (lineCollar c' (w + p.1, p.2)))) p ∧
      (Manifold.lineOrientation.prod L.orientation).PreservesAt (cylinder S).orientation
        (fun p : ℝ × L.carrier => cylinderPoint c u₀ u₁ (ψ (lineCollar c' (w + p.1, p.2)))) p := by
  obtain ⟨hP, hPo⟩ := isLocalDiffeomorphAt_cylinderPoint hc hu hq
  rw [e] at hP hPo
  let σ : ℝ × L.carrier → ℝ × L.carrier := Prod.map (fun t => w + t) id
  have ht : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => w + t :=
    (Diffeomorph.mk (Equiv.addLeft w) (contDiff_const.add contDiff_id).contMDiff
      (contDiff_const.add contDiff_id).contMDiff).isLocalDiffeomorph
  have hσ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ σ p :=
    (ht p.1).prodMap ((Diffeomorph.refl (𝓡 2) L.carrier ∞).isLocalDiffeomorph p.2)
  have hσo : (Manifold.lineOrientation.prod L.orientation).PreservesAt
      (Manifold.lineOrientation.prod L.orientation) σ p :=
    Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        ((hasDerivAt_id p.1).const_add w) one_pos _)
      (Manifold.Orientation.preservesAt_id _ _)
      (ht p.1 |>.mdifferentiableAt (by simp)) mdifferentiableAt_id
  have hl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (lineCollar c' ∘ σ) p :=
    hσ.comp _ _ (isLocalDiffeomorph_lineCollar hc' _)
  have hψl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
      (ψ ∘ lineCollar c' ∘ σ) p := hl.comp _ _ (ψ.isLocalDiffeomorph _)
  refine ⟨hψl.comp _ _ hP, ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := cylinderPoint c u₀ u₁)
    (f := ψ ∘ lineCollar c' ∘ σ) hPo
    (Manifold.Orientation.PreservesAt.comp (g := ψ) (f := lineCollar c' ∘ σ) (hψ _)
      (Manifold.Orientation.PreservesAt.comp (g := lineCollar c') (f := σ)
        (preserves_lineCollar hc' _) hσo
        ((isLocalDiffeomorph_lineCollar hc' _).mdifferentiableAt (by simp))
        (hσ.mdifferentiableAt (by simp)))
      (ψ.mdifferentiable (by simp) _) (hl.mdifferentiableAt (by simp)))
    (hP.mdifferentiableAt (by simp)) (hψl.mdifferentiableAt (by simp))

end Cut

omit [Nonempty S.carrier] in
/-- A continuous collar whose end lands in an open set lands there near the end. -/
theorem exists_mem_of_end_mem {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {ι : X → P}
    (hι : Continuous ι) (col : EuclideanHalfSpace 1 × S.carrier → X) (hcol : Continuous col)
    (O : Set P) (hO : IsOpen O) (h0 : ∀ x, ι (col (Manifold.halfLineMk 0, x)) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε → ι (col p) ∈ O := by
  have hpre : IsOpen ((fun p : ℝ × S.carrier => ι (col (Manifold.halfLineMk p.1, p.2))) ⁻¹' O) :=
    hO.preimage (hι.comp (hcol.comp
      ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)))
  obtain ⟨U, V, hU, -, h0U, hV', hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := S.carrier)) hpre
    (by rintro ⟨t, x⟩ ⟨rfl, -⟩; exact h0 x)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h := hUV (mk_mem_prod (hball (show Manifold.halfLineCoord p.1 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
    exact hp)) (hV' (mem_univ p.2)))
  rwa [mem_preimage, Manifold.halfLineMk_coord] at h

section Cut

variable {g' : ℕ} {L : BordismB.ClosedOrientedManifold 2}
  {c' : L.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g']}
  (hc' : IsBoundaryCollar (Canon.Skein.thickeningOrientation L.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g']) c')

include hc hc' in
/-- **The cylinder cut along a squeezed handlebody.**  If `ψ` carries the core at depth `w` of the
second collar strictly between the cores at depths `u₁` and `u₀` of the first, then the cylinder
over `S` is a gluing of a bordism from `S` to `L`, which is the part outside the image, and one
from `L` to `S`, the part inside; near the seam the collars are the images of the band of the
second collar. -/
theorem exists_isGluing_nestedCut (hu : u₀ < u₁) (w : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hψ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ)
    (hinner : collarCore c u₁ ⊆ ψ '' openCore c' w)
    (houter : ψ '' collarCore c' w ⊆ openCore c u₀) :
    ∃ (W₁ : BordismB S L) (W₂ : BordismB L S) (j₁ : W₁.carrier → (cylinder S).carrier)
      (j₂ : W₂.carrier → (cylinder S).carrier),
      BordismB.IsGluing W₁ W₂ (cylinder S) j₁ j₂ ∧
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ ∧
      range j₁ = {z | cylinderLine c u₀ u₁ z ∉ ψ '' openCore c' w} ∧
      range j₂ = {z | cylinderLine c u₀ u₁ z ∈ ψ '' collarCore c' w} ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        cylinderLine c u₀ u₁ (j₁ (W₁.outCollar p)) = ψ (lineCollar c' (w - p.1.1 0, p.2))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        cylinderLine c u₀ u₁ (j₂ (W₂.inCollar p)) = ψ (lineCollar c' (w + p.1.1 0, p.2)) := by
  set ι := cylinderLine c u₀ u₁
  have hι : Continuous ι := continuous_cylinderLine hc
  obtain ⟨δ, hδ, hshell, houterδ, hinnerδ⟩ := exists_shellWidth hc hc' w ψ hinner houter
  -- the height and the bicollar
  let G : (cylinder S).carrier → ℝ := fun z =>
    collarDepth c' (w - δ) (w + δ) (ψ.symm (ι z)) - w
  let β : ℝ × L.carrier → (cylinder S).carrier := fun p =>
    cylinderPoint c u₀ u₁ (ψ (lineCollar c' (w + p.1, p.2)))
  have hs : ∀ p : ℝ × L.carrier, |p.1| < δ / 2 → w + p.1 ∈ Icc (w - δ) (w + δ) := fun p hp => by
    constructor <;> linarith [abs_lt.1 hp]
  have hιβ : ∀ p : ℝ × L.carrier, |p.1| < δ / 2 →
      ι (β p) = ψ (lineCollar c' (w + p.1, p.2)) := fun p hp => by
    obtain ⟨q, hq, e⟩ := hshell _ (hs p hp) p.2
    simp only [β, ι, ← e]
    exact cylinderLine_cylinderPoint hc hu (Ioo_subset_Icc_self hq)
  have hval : ∀ p : ℝ × L.carrier, |p.1| < δ / 2 → G (β p) = p.1 := fun p hp => by
    simp only [G, hιβ p hp, Diffeomorph.symm_apply_apply]
    rw [collarDepth_lineCollar hc' (q := (w + p.1, p.2)) (hs p hp)]
    ring
  have hcover : ∀ z, |G z| < δ / 2 → z ∈ β '' {p | |p.1| < δ / 2} := by
    intro z hz
    have h1 := abs_lt.1 hz
    have hv : ψ.symm (ι z) ∈ collarCore c' (w - δ / 2) := by
      refine (le_collarDepth_iff hc' (a := w - δ) (b := w + δ) (by linarith) (by linarith)).1 ?_
      simp only [G] at h1
      linarith [h1.1]
    have hv' : ψ.symm (ι z) ∉ openCore c' (w + δ / 2) := by
      refine (collarDepth_le_iff hc' (a := w - δ) (b := w + δ) (by linarith) (by linarith)).1 ?_
      simp only [G] at h1
      linarith [h1.2]
    obtain ⟨⟨s, y⟩, e⟩ := exists_lineCollar_eq hv hv'
    rw [← e, lineCollar_mem_collarCore_iff hc'] at hv
    rw [← e, lineCollar_mem_openCore_iff hc', not_lt] at hv'
    have hG : G z = s - w := by
      simp only [G, ← e]
      rw [collarDepth_lineCollar hc' ⟨by linarith, by linarith⟩]
    refine ⟨(s - w, y), show |s - w| < δ / 2 from hG ▸ hz, ?_⟩
    simp only [β, add_sub_cancel, e, Diffeomorph.apply_symm_apply]
    exact cylinderPoint_cylinderLine hc hu z
  have hβ : ∀ p : ℝ × L.carrier, |p.1| < δ / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β p ∧
        (Manifold.lineOrientation.prod L.orientation).PreservesAt (cylinder S).orientation β p := by
    intro p hp
    obtain ⟨q, hq, e⟩ := hshell _ (hs p hp) p.2
    obtain ⟨hP, hPo⟩ := isLocalDiffeomorphAt_cylinderPoint hc hu hq
    rw [e] at hP hPo
    exact isLocalDiffeomorphAt_seamBand hc hc' hu w hψ (p := p) hq e
  have hin0 : ∀ x : S.carrier,
      ι ((cylinder S).inCollar (Manifold.halfLineMk 0, x)) = lineCollar c (u₀, x) := fun x => by
    have h : ((BordismB.cylinderInCollar S.carrier (Manifold.halfLineMk 0, x)).1 : ℝ) = 0 :=
      (BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp)
    show lineCollar c (u₀ + (u₁ - u₀) *
      ((BordismB.cylinderInCollar S.carrier (Manifold.halfLineMk 0, x)).1 : ℝ), x) = _
    rw [h, mul_zero, add_zero]
  have hout0 : ∀ x : S.carrier,
      ι ((cylinder S).outCollar (Manifold.halfLineMk 0, x)) = lineCollar c (u₁, x) := fun x => by
    have h : ((BordismB.cylinderOutCollar S.carrier (Manifold.halfLineMk 0, x)).1 : ℝ) = 1 :=
      (BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp)
    show lineCollar c (u₀ + (u₁ - u₀) *
      ((BordismB.cylinderOutCollar S.carrier (Manifold.halfLineMk 0, x)).1 : ℝ), x) = _
    rw [h, mul_one, add_sub_cancel]
  obtain ⟨W₁, W₂, j₁, j₂, hgl, hj₁, hj₂, hr₁, hr₂, ⟨ε₁, hε₁, ho⟩, ε₂, hε₂, hi⟩ :=
    BordismB.exists_isGluing_both_of_bicollar (cylinder S) β G (half_pos hδ)
      (((continuous_collarDepth hc' (by linarith)).comp (ψ.symm.continuous.comp hι)).sub
        continuous_const)
      (fun p hp => (hβ p hp).1)
      (fun p hp p' hp' e => by
        have h := congrArg ι e
        rw [hιβ p hp, hιβ p' hp'] at h
        have h' := injective_lineCollar hc' (ψ.injective h)
        exact Prod.ext (add_left_cancel (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :))
      (fun p hp => (hβ p hp).2) hval hcover
      (by
        obtain ⟨ε, hε, h⟩ := exists_mem_of_end_mem hι (cylinder S).inCollar
          (cylinder S).isLocalDiffeomorph_inCollar.contMDiff.continuous
          (ψ '' collarCore c' (w - δ))ᶜ
          ((isCompact_collarCore hc' _).image ψ.continuous).isClosed.isOpen_compl
          fun x h => by
            rw [hin0] at h
            have h' : lineCollar c (u₀, x) ∈ openCore c u₀ := houterδ h
            exact lt_irrefl u₀
              ((lineCollar_mem_openCore_iff hc (a := u₀) (q := (u₀, x))).1 h')
        refine ⟨ε, hε, fun p hp => ?_⟩
        simp only [G]
        rw [collarDepth_of_notMem hc' (by linarith) fun hv =>
          h p hp ⟨_, openCore_subset_collarCore _ hv, ψ.apply_symm_apply _⟩]
        linarith)
      (by
        obtain ⟨ε, hε, h⟩ := exists_mem_of_end_mem hι (cylinder S).outCollar
          (cylinder S).isLocalDiffeomorph_outCollar.contMDiff.continuous
          (ψ '' openCore c' (w + δ))
          (ψ.toHomeomorph.isOpenMap _ (isOpen_openCore hc' _))
          fun x => by
            rw [hout0]
            exact hinnerδ ((lineCollar_mem_collarCore_iff hc).2 le_rfl)
        refine ⟨ε, hε, fun p hp => ?_⟩
        obtain ⟨v, hv, e⟩ := h p hp
        simp only [G]
        rw [← e, Diffeomorph.symm_apply_apply,
          collarDepth_of_mem hc' (openCore_subset_collarCore _ hv)]
        linarith)
  refine ⟨W₁, W₂, j₁, j₂, hgl, hj₁, hj₂, hr₁.trans (Set.ext fun z => ?_),
    hr₂.trans (Set.ext fun z => ?_), ⟨min ε₁ (δ / 2), lt_min hε₁ (half_pos hδ), fun p hp => ?_⟩,
    ⟨min ε₂ (δ / 2), lt_min hε₂ (half_pos hδ), fun p hp => ?_⟩⟩
  · simp only [mem_ofPred_eq, G, sub_nonpos,
      collarDepth_le_iff hc' (a := w - δ) (b := w + δ) (s := w) (by linarith) (by linarith)]
    exact not_congr ⟨fun h => ⟨_, h, ψ.apply_symm_apply _⟩,
      fun ⟨v, hv, e⟩ => by rwa [← e, ψ.symm_apply_apply]⟩
  · simp only [mem_ofPred_eq, G, sub_nonneg,
      le_collarDepth_iff hc' (a := w - δ) (b := w + δ) (s := w) (by linarith) (by linarith)]
    exact ⟨fun h => ⟨_, h, ψ.apply_symm_apply _⟩,
      fun ⟨v, hv, e⟩ => by rwa [← e, ψ.symm_apply_apply]⟩
  · obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp
    have hp0 : (0 : ℝ) ≤ p.1.1 0 := Manifold.halfLineCoord_nonneg p.1
    rw [ho p hp1, hιβ _ (by rw [abs_neg, abs_of_nonneg hp0]; exact hp2), sub_eq_add_neg]
  · obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp
    have hp0 : (0 : ℝ) ≤ p.1.1 0 := Manifold.halfLineCoord_nonneg p.1
    rw [hi p hp1, hιβ _ (by rw [abs_of_nonneg hp0]; exact hp2)]

end Cut

end GilmerMasbaum

end

/-
The curves of the bands of bracelets.
-/
import Canon.Bridge.Proofs.MarkedSkein.Images
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Other.Proofs.Skein.Marked.Lamination
import Canon.Skein.Muller.QuantumBracelet

/-!
# The curves of bands

A vertical band that is one boundary tangle stands over a smooth simple curve of the surface, a
loop in the interior or an arc between marked points whose two ends, if they are one point, have
separated heights.  Conversely, bands over a smooth family of simple arcs with fixed ends, at
fixed heights, are isotopic.

## Main definitions and results

* `Canon.MarkedSurface.IsSimpleCurve`: one smooth simple curve.
* `Canon.MarkedSurface.exists_isSimpleCurve_of_isBandOver`: the curve of a band.
* `Canon.MarkedSurface.exists_isotopicB_of_family`: isotopic bands from families of arcs.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open _root_.Skein _root_.Skein.MullerSkein.IsQuantumBracelet

variable {S : MarkedSurface}

variable (S) in
/-- A smooth simple curve of a marked surface, a loop in the interior or an arc between marked
points with its interior in the interior of the surface. -/
structure IsSimpleCurve (a : Bool) (γ : ℝ → S.carrier) : Prop where
  /-- A loop has period one. -/
  periodic : a = false → Function.Periodic γ 1
  /-- The curve is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (paramDomain a)
  /-- The velocity is not zero. -/
  velocity_ne : ∀ t ∈ paramDomain a, curveVelocityWithin S a γ t ≠ 0
  /-- An arc ends at marked points. -/
  end_mem : a = true → ∀ b, γ (endParam b) ∈ S.marked
  /-- The inner parameters go to interior points. -/
  interior : ∀ t ∈ innerDomain a, (𝓡∂ 2).IsInteriorPoint (γ t)
  /-- The curve is simple. -/
  simple : ∀ s ∈ innerDomain a, ∀ t ∈ innerDomain a, γ s = γ t → ∃ k : ℤ, t = s + k

namespace IsSimpleCurve

variable {a : Bool} {γ : ℝ → S.carrier}

/-- An inner point is not marked. -/
theorem notMem_marked (h : IsSimpleCurve S a γ) (hS : S.BoundaryMarked) {t : ℝ}
    (ht : t ∈ innerDomain a) : γ t ∉ S.marked := fun hm =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.interior t ht) (hS hm)

end IsSimpleCurve

/-- A product with the line has a point on its boundary exactly over a boundary point. -/
theorem mem_boundary_prod_line_iff {x : S.carrier × ℝ} :
    x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S.carrier × ℝ) ↔ x.1 ∈ (𝓡∂ 2).boundary S.carrier := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- An injective differential of a vertical band gives a velocity which is not zero. -/
theorem velocity_ne_zero_of_band {γ : ℝ → S.carrier} {η : ℝ → ℝ} {r : ℝ} {D : Set ℝ}
    {T : Set (ℝ × ℝ)} {t : ℝ} (hT : T ⊆ Prod.fst ⁻¹' D)
    (hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) T (t, 0))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ D t) (hη : DifferentiableWithinAt ℝ η D t)
    (hr : r ≠ 0)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (verticalBand γ η r) T (t, 0))) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ D t (1 : ℝ) ≠ 0 := by
  have key : ∀ (f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (g : ℝ →L[ℝ] ℝ),
      Function.Injective ((f.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (g.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + r • ContinuousLinearMap.snd ℝ ℝ ℝ)) →
      f 1 ≠ 0 := fun f g hi hv => by
    refine one_ne_zero (congrArg Prod.fst (hi (a₁ := ((1 : ℝ), -g 1 / r)) (a₂ := 0) ?_))
    simp [hv]
    field_simp
    ring
  have hζ : HasFDerivWithinAt (fun q : ℝ × ℝ => η q.1 + r * q.2)
      ((fderivWithin ℝ η D t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        r • ContinuousLinearMap.snd ℝ ℝ ℝ) T (t, 0) :=
    (HasFDerivWithinAt.comp (g := η) (t, (0 : ℝ)) hη.hasFDerivWithinAt
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hT).add
      ((hasFDerivWithinAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul r)
  have h : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (verticalBand γ η r) T (t, 0) _ :=
    hasMFDerivWithinAt_curve_height (I := 𝓡∂ 2) hT hγ.hasMFDerivWithinAt hζ
  rw [h.mfderivWithin hu] at hinj
  exact key _ _ hinj

/-- **The curve of a band.**  A vertical band that is a tangle stands over a simple curve; for an
arc the height is smooth and two ends over one component of the marked points have heights
further apart than the width of the band. -/
theorem exists_isSimpleCurve_of_isBandOver {L : Type*}
    {T : StatedTangle (𝓡∂ 2) (S.marked : Set S.carrier) L} {γ : ℝ → S.carrier} {η : ℝ → ℝ} {r : ℝ}
    (h : IsBandOver T γ η r) :
    ∃ a : Bool, IsSimpleCurve S a γ ∧ γ '' paramDomain a = γ '' Icc 0 1 ∧
      (a = true → ContDiffOn ℝ ∞ η (Icc 0 1) ∧
        (connectedComponentIn (S.marked : Set S.carrier) (γ 0) =
          connectedComponentIn (S.marked : Set S.carrier) (γ 1) → 2 * r < |η 0 - η 1|)) := by
  obtain ⟨hr, hinj, -, hshape⟩ := h
  have hηeq : ∀ (D : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun t => verticalBand γ η r (t, 0)) D →
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ D ∧ ContDiffOn ℝ ∞ η D := fun D hD => by
    refine ⟨contMDiff_fst.comp_contMDiffOn hD, ?_⟩
    have := (contMDiff_snd.comp_contMDiffOn hD).contDiffOn
    simpa [verticalBand, Function.comp_def] using this
  rcases hshape with ⟨⟨⟨hsm, hper, hder, -, hint⟩, -⟩, -⟩ |
    ⟨⟨-, hsm, hder, hbinj, hbd, -⟩, hX, -, hht⟩
  · refine ⟨false, ?_, ?_, fun h => absurd h Bool.false_ne_true⟩
    have hγp : Function.Periodic γ 1 := fun s => congrArg Prod.fst (hper 0 s 0)
    obtain ⟨hγ, hη⟩ := hηeq univ
      ((hsm 0).comp ((contDiff_id.prodMk contDiff_const).contMDiff)).contMDiffOn
    · refine ⟨fun _ => hγp, hγ, fun t _ => ?_, fun h => absurd h Bool.false_ne_true, fun t _ => ?_,
        fun s _ t _ e => ?_⟩
      · have hi := hder 0 t 0 (by norm_num)
        rw [← mfderivWithin_univ] at hi
        exact velocity_ne_zero_of_band (D := univ) (subset_univ _) (uniqueMDiffWithinAt_univ _)
          ((hγ t (mem_univ t)).mdifferentiableWithinAt (by simp))
          ((hη.differentiableOn (by simp)) t (mem_univ t)) hr.ne' hi
      · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
        exact (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hint 0 t 0 (by norm_num)) (mem_boundary_prod_line_iff.2 hb)
      · have hfr : ∀ u, γ (Int.fract u) = γ u := fun u => by
          rw [Int.fract, ← mul_one ((⌊u⌋ : ℤ) : ℝ)]
          exact hγp.sub_int_mul_eq ⌊u⌋
        rcases hinj (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (Int.fract t)
          ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (by rw [hfr, hfr, e]) with h1 | h1 | h1
        · refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
          push_cast
          linarith [Int.self_sub_floor s, Int.self_sub_floor t]
        · exact absurd h1.2 (Int.fract_lt_one t).ne
        · exact absurd h1.1 (Int.fract_lt_one s).ne
    · have hγp : Function.Periodic γ 1 := fun s => congrArg Prod.fst (hper 0 s 0)
      rw [show paramDomain false = univ from rfl, image_univ]
      simpa using (hγp.image_Icc one_pos 0).symm
  · obtain ⟨hγ, hη⟩ := hηeq (Icc 0 1) ((hsm 0).comp
      ((contDiff_id.prodMk contDiff_const).contMDiff).contMDiffOn fun t ht => ⟨ht, by norm_num⟩)
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht => ⟨ht, by norm_num⟩
    refine ⟨true, ⟨fun h => absurd h.symm Bool.false_ne_true, hγ, fun t ht => ?_, fun _ b => ?_,
      fun t ht => ?_, fun s hs t ht e => ?_⟩, rfl, fun _ => ⟨hη, fun hc => ?_⟩⟩
    · exact velocity_ne_zero_of_band (D := Icc 0 1) bandRect_subset_fst
        (uniqueMDiffOn_bandRect _ (hmem t ht))
        ((hγ t ht).mdifferentiableWithinAt (by simp))
        ((hη.differentiableOn (by simp)) t ht) hr.ne' (hder 0 _ (hmem t ht))
    · exact (hX 0 (endParam b) (by cases b <;> simp [endParam]) 0 (by norm_num)).1
    · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
      rcases (hbd 0 (t, 0) (hmem t (Ioo_subset_Icc_self ht))).1
        (mem_boundary_prod_line_iff.2 hb) with h1 | h1
      · exact ht.1.ne' h1
      · exact ht.2.ne h1
    · rcases hinj s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) e with h1 | h1 | h1
      · exact ⟨0, by simp [h1]⟩
      · exact absurd h1.1 hs.1.ne'
      · exact absurd h1.1 hs.2.ne
    · by_contra hle
      rw [not_lt, abs_le] at hle
      set s := (η 1 - η 0) / (2 * r) with hs
      have hs1 : s ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · rw [hs, le_div_iff₀ (by linarith)]; linarith
        · rw [hs, div_le_iff₀ (by linarith)]; linarith
      have hs2 : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs1.2], by linarith [hs1.1]⟩
      have hp : ((0 : ℝ), s) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, hs1⟩
      have hq : ((1 : ℝ), -s) ∈ bandRect := ⟨right_mem_Icc.2 zero_le_one, hs2⟩
      have he := hht _ (Or.inr (mem_iUnion.2 ⟨0, _, hp, rfl⟩)) _
        (Or.inr (mem_iUnion.2 ⟨0, _, hq, rfl⟩)) ((hbd 0 _ hp).2 (Or.inl rfl))
        ((hbd 0 _ hq).2 (Or.inr rfl)) hc (by
          show η 0 + r * s = η 1 + r * -s
          rw [hs]; field_simp; ring)
      exact zero_ne_one (congrArg Prod.fst (hbinj 0 0 _ hp _ hq he).2)

/-- **Bands over a family of arcs.**  A band over an arc is isotopic to the bands over the arcs
of a smooth family of simple arcs with fixed ends, at the same heights. -/
theorem exists_isotopicB_of_family (hS : S.BoundaryMarked)
    {T : MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)} {γ : ℝ → S.carrier} {η : ℝ → ℝ} {r : ℝ}
    (hT : IsBandOver T γ η r) (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    (hsep : connectedComponentIn (S.marked : Set S.carrier) (γ 0) =
      connectedComponentIn (S.marked : Set S.carrier) (γ 1) → 2 * r < |η 0 - η 1|)
    {Γ : ℝ → ℝ → S.carrier}
    (hΓ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Γ p.1 p.2)
      (univ ×ˢ Icc 0 1))
    (hsimple : ∀ u, IsSimpleCurve S true (Γ u)) (h0 : EqOn (Γ 0) γ (Icc 0 1))
    (hend : ∀ u b, Γ u (endParam b) = γ (endParam b))
    (hinj : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, Γ u t = Γ u t' → γ t = γ t') :
    ∃ T' : MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier),
      IsBandOver T' (Γ 1) η r ∧ T.IsotopicB T' := by
  obtain ⟨hr, hγinj, hset, -⟩ := hT
  let c : ℝ → Fin 0 → ℝ × ℝ → S.carrier × ℝ := fun _ i => i.elim0
  let a : ℝ → Fin 1 → ℝ × ℝ → S.carrier × ℝ := fun u _ => verticalBand (Γ u) η r
  let σ : Fin 1 → Bool → Unit := fun _ _ => ()
  have hnat : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, Γ u t = Γ u t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) :=
    fun u t ht t' ht' e => hγinj t ht t' ht' (hinj u t ht t' ht' e)
  have hΓ0 : ∀ u, Γ u 0 = γ 0 := fun u => hend u false
  have hΓ1 : ∀ u, Γ u 1 = γ 1 := fun u => hend u true
  have hpar : ∀ u, IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier) (c u) (a u) := fun u => by
    have hsame : connectedComponentIn (S.marked : Set S.carrier) (Γ u 0) =
        connectedComponentIn (S.marked : Set S.carrier) (Γ u 1) → r + r < |η 0 - η 1| := fun e => by
      rw [hΓ0, hΓ1] at e
      linarith [hsep e]
    refine isTangleParam_verticalArcs (γ := fun _ => Γ u) (η := fun _ => η) (r := fun _ => r)
      (isBandFamily_fin_zero _ _) ?_ (fun _ => (hsimple u).contMDiffOn)
      (fun _ t ht h => (hsimple u).velocity_ne t ht (by
        show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ u) (Icc 0 1) t (1 : ℝ) = 0
        rw [h]; rfl)) (fun _ => hη) (fun _ => hr) ?_ ?_
      (fun _ => ⟨(hsimple u).end_mem rfl false, (hsimple u).end_mem rfl true⟩) ?_
    · rw [bandSet_fin_zero]
      exact disjoint_bot_left
    · intro j j' t ht t' ht' e
      rcases hnat u t ht t' ht' e with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Subsingleton.elim _ _, h⟩
      · exact Or.inr (hsame (by rw [e]))
      · refine Or.inr ?_
        rw [abs_sub_comm]
        exact hsame (by rw [e])
    · intro j t ht
      refine ⟨fun hb => ?_, ?_⟩
      · by_contra hne
        rw [not_or] at hne
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hsimple u).interior t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩) hb
      · rintro (rfl | rfl)
        · exact hS ((hsimple u).end_mem rfl false)
        · exact hS ((hsimple u).end_mem rfl true)
    · intro j j' t ht t' ht' e
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
      · exact Or.inr (hsame e)
      · refine Or.inr ?_
        rw [abs_sub_comm]
        exact hsame e.symm
      · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
  have himage : ∀ u, bandSystemSet (c u) (a u) = verticalBand (Γ u) η r '' bandRect := fun u =>
    bandSystemSet_fin_zero_one _ _
  let mkT : ℝ → MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier) := fun u =>
    ⟨(bandSystemSet (c u) (a u), bandEnds (a u) σ), 0, 1, c u, a u, σ, hpar u, rfl, rfl⟩
  have hTeq : T = mkT 0 := by
    refine StatedTangle.ext_of_fst_eq ?_
    rw [hset]
    refine (image_congr fun p hp => ?_).trans (himage 0).symm
    exact Prod.ext (h0 hp.1).symm rfl
  refine ⟨mkT 1, ⟨hr, hnat 1, himage 1, Or.inr ?_⟩, 0, 1, c, a, σ, ⟨fun i => i.elim0, fun _ => ?_⟩,
    fun u _ => hpar u, by rw [hTeq], rfl⟩
  · have e : (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S.carrier × ℝ)) = c 1 := rfl
    rw [e]
    exact hpar 1
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ × ℝ => Γ p.1 p.2.1)
        (univ ×ˢ bandRect) :=
      hΓ.comp ((contDiff_fst.contMDiff).prodMk
        (contDiff_fst.comp contDiff_snd).contMDiff).contMDiffOn fun p hp => ⟨trivial, hp.2.1⟩
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η p.2.1 + r * p.2.2) (univ ×ˢ bandRect) :=
      (hη.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.2.1).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact h1.prodMk h2.contMDiffOn

end Canon.MarkedSurface

end

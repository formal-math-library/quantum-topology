/-
Flat pictures carried into the cylinder over a surface with banded points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointAssembly
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Pictures
import Canon.Lemmas.Bordism.CylinderUnit
import Canon.Lemmas.Skein.Relative.CollaredGluing
import Canon.Lemmas.Skein.Relative.PartsMap
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box

/-!
# Flat pictures in the cylinder

Pictures at all banded points, carried into the cylinder over the surface by a change of levels,
and closed bands beside them make a relative framed link of the cylinder: a tangle which runs
through, from the cables above to the cables below, straight near both ends.

## Main results

* `GilmerMasbaum.IsFlatPicture.exists_union`: two pictures from one edge each make one.
* `GilmerMasbaum.exists_cylinderBands`: the tangle in the cylinder.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology
open BordismB Manifold

namespace GilmerMasbaum

/-- The boundary of the strip consists of its two edges. -/
theorem mem_regionBoundary_pictureRegion_iff (p : ℝ × ℝ) :
    p ∈ Skein.regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion ↔ p.2 = -24 ∨ p.2 = 24 := by
  have h1 : frontier pictureRegion = {p : ℝ × ℝ | p.2 = -24 ∨ p.2 = 24} := by
    rw [show pictureRegion = Prod.snd ⁻¹' Icc (-24 : ℝ) 24 from rfl,
      ← isOpenMap_snd.preimage_frontier_eq_frontier_preimage continuous_snd,
      frontier_Icc (by norm_num)]
    rfl
  simp [Skein.regionBoundary, h1, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- **Two pictures which end at one edge each make one picture.** -/
theorem IsFlatPicture.exists_union {m n : ℕ} {S S' : Set (ℝ × ℝ)} {N M N' M' : ℕ}
    {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ}
    {b' : Fin N' → ℝ × ℝ → ℝ × ℝ} {a' : Fin M' → ℝ × ℝ → ℝ × ℝ}
    (h : IsFlatPicture m 0 S b a) (h' : IsFlatPicture 0 n S' b' a')
    (hd : Disjoint (Skein.bandSet b ∪ Skein.arcSet a) (Skein.bandSet b' ∪ Skein.arcSet a')) :
    ∃ (N'' M'' : ℕ) (b'' : Fin N'' → ℝ × ℝ → ℝ × ℝ) (a'' : Fin M'' → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture m n (S ∪ S') b'' a'' ∧ Skein.bandSet b'' ∪ Skein.arcSet a'' =
        Skein.bandSet b ∪ Skein.arcSet a ∪ (Skein.bandSet b' ∪ Skein.arcSet a') := by
  set kf : Bool → ℕ := fun p => bif p then m + 0 else 0 + n with hkf
  set nf : Bool → ℕ := fun p => bif p then N else N' with hnf
  set mf : Bool → ℕ := fun p => bif p then M else M' with hmf
  let ξf : ∀ p, Fin (kf p) → ℝ → ℝ × ℝ
    | true => pictureEnd m 0
    | false => pictureEnd 0 n
  let bf : ∀ p, Fin (nf p) → ℝ × ℝ → ℝ × ℝ
    | true => b
    | false => b'
  let af : ∀ p, Fin (mf p) → ℝ × ℝ → ℝ × ℝ
    | true => a
    | false => a'
  have hparam : ∀ p, Skein.IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion (ξf p) (bf p) (af p) := by
    rintro (_ | _)
    exacts [h'.param, h.param]
  have hdis : Pairwise fun p p' => Disjoint (Skein.bandSet (bf p) ∪ Skein.arcSet (af p))
      (Skein.bandSet (bf p') ∪ Skein.arcSet (af p')) := by
    rintro (_ | _) (_ | _) hne
    exacts [absurd rfl hne, hd.symm, hd, absurd rfl hne]
  set eb := (Fintype.equivFin (Σ p, Fin (nf p))).symm
  set ea := (Fintype.equivFin (Σ p, Fin (mf p))).symm
  obtain ⟨hp, hset⟩ := Skein.IsRelLinkParam.of_parts (ξ := pictureEnd m n) hparam hdis eb ea
    (fun p r => by
      cases p
      · refine Fin.addCases (fun r => r.elim0) (fun r => ⟨Fin.natAdd m r, fun t _ => ?_⟩) r
        simp only [ξf, pictureEnd, Fin.append_right]
      · refine Fin.addCases (fun r => ⟨Fin.castAdd n r, fun t _ => ?_⟩) (fun r => r.elim0) r
        exact congrFun ((Fin.append_left _ _ r).trans (Fin.append_left _ _ r).symm) t)
    (fun x => by
      refine Fin.addCases (fun r => ⟨true, Fin.castAdd 0 r, fun t _ => ?_⟩)
        (fun r => ⟨false, Fin.natAdd 0 r, fun t _ => ?_⟩) x <;>
        simp only [ξf, pictureEnd, Fin.append_left, Fin.append_right])
  have hU : Skein.bandSet (fun j => bf (eb j).1 (eb j).2) ∪
      Skein.arcSet (fun j => af (ea j).1 (ea j).2) =
        Skein.bandSet b ∪ Skein.arcSet a ∪ (Skein.bandSet b' ∪ Skein.arcSet a') :=
    hset.trans (Set.union_eq_iUnion.trans (iUnion_congr fun p => by cases p <;> rfl)).symm
  have h0 : ∀ V, strandBands 0 V = ∅ := fun V =>
    eq_empty_iff_forall_notMem.2 fun _ ⟨_, r, _⟩ => r.elim0
  refine ⟨_, _, _, _, ⟨hp, ?_, fun z hz => ?_, ?_, ?_, fun j e => ?_⟩, hU⟩
  · rw [← h.core_eq, ← h'.core_eq]
    ext z
    constructor
    · rintro (⟨j, s, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · obtain ⟨p, i⟩ := eb j
        cases p
        exacts [Or.inr (Or.inl ⟨i, s, rfl⟩), Or.inl (Or.inl ⟨i, s, rfl⟩)]
      · obtain ⟨p, i⟩ := ea j
        cases p
        exacts [Or.inr (Or.inr ⟨i, s, hs, rfl⟩), Or.inl (Or.inr ⟨i, s, hs, rfl⟩)]
    · rintro ((⟨i, s, rfl⟩ | ⟨i, s, hs, rfl⟩) | (⟨i, s, rfl⟩ | ⟨i, s, hs, rfl⟩))
      · exact Or.inl ⟨eb.symm ⟨true, i⟩, s, congrArg (fun x : Σ p, Fin (nf p) =>
          bf x.1 x.2 (s, 0)) (eb.apply_symm_apply ⟨true, i⟩)⟩
      · exact Or.inr ⟨ea.symm ⟨true, i⟩, s, hs, congrArg (fun x : Σ p, Fin (mf p) =>
          af x.1 x.2 (s, 0)) (ea.apply_symm_apply ⟨true, i⟩)⟩
      · exact Or.inl ⟨eb.symm ⟨false, i⟩, s, congrArg (fun x : Σ p, Fin (nf p) =>
          bf x.1 x.2 (s, 0)) (eb.apply_symm_apply ⟨false, i⟩)⟩
      · exact Or.inr ⟨ea.symm ⟨false, i⟩, s, hs, congrArg (fun x : Σ p, Fin (mf p) =>
          af x.1 x.2 (s, 0)) (ea.apply_symm_apply ⟨false, i⟩)⟩
  · rw [hU] at hz
    exact hz.elim (h.over_interval z) (h'.over_interval z)
  · rw [hU, union_inter_distrib_right, h.below, h'.below, h0, union_empty]
  · rw [hU, union_inter_distrib_right, h.above, h'.above, h0, empty_union]
  · show ∃ σ δ : ℝ, |σ| = 1 ∧ 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      Skein.endGerm (af (ea j).1 (ea j).2) e (s, t) =
        Skein.endGerm (af (ea j).1 (ea j).2) e (0, t) + (0, σ * s)
    obtain ⟨p, i⟩ := ea j
    cases p
    exacts [h'.ends i e, h.ends i e]

/-- The change of levels goes down from `1` to `0`. -/
theorem IsPictureLevels.bounds {θ : ℝ → ℝ} {κ : ℝ} (hθ : IsPictureLevels θ κ) :
    θ (-24) = 1 ∧ θ 24 = 0 ∧ StrictAntiOn θ (Icc (-24) 24) ∧
      ∀ v ∈ Icc (-24 : ℝ) 24, θ v ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, he⟩ := hθ.edges
  obtain ⟨e1, e2⟩ := he 0 ⟨le_rfl, hδ.le⟩
  rw [mul_zero, collarProfile_zero, add_zero, sub_zero] at e1
  rw [mul_zero, collarProfile_zero, sub_zero] at e2
  have hanti : StrictAntiOn θ (Icc (-24) 24) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hθ.smooth.continuous.continuousOn
      fun v hv => hθ.deriv_neg v (interior_subset hv)
  refine ⟨e1, e2, hanti, fun v hv => ⟨?_, ?_⟩⟩
  · rw [← e2]
    exact hanti.antitoneOn hv (right_mem_Icc.2 (by norm_num)) hv.2
  · rw [← e1]
    exact hanti.antitoneOn (left_mem_Icc.2 (by norm_num)) hv hv.1

/-- A point of the cylinder is given by its level and its point of the surface. -/
theorem cylinder_ext {S : ClosedOrientedManifold 2} {x y : (cylinder S).carrier}
    (h₁ : ((cylinderDiffeomorph S x).1 : ℝ) = (cylinderDiffeomorph S y).1)
    (h₂ : (cylinderDiffeomorph S x).2 = (cylinderDiffeomorph S y).2) : x = y :=
  (cylinderDiffeomorph S).injective (Prod.ext (Subtype.ext h₁) h₂)

/-- The window of the pictures: the strip over the interval. -/
def pictureWindow : Set (ℝ × ℝ) := Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-24 : ℝ) 24

section Chart

variable {S : ExtendedSurface} {P : WRT.BandedPoints S} {θ : ℝ → ℝ} {κ : ℝ}

/-- The level and the point of a point of the chart. -/
theorem pictureChart_coords (hθ : IsPictureLevels θ κ) (i : Fin P.count) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-24 : ℝ) 24) :
    ((cylinderDiffeomorph S.surface (pictureChart P θ i p)).1 : ℝ) = θ p.2 ∧
      (cylinderDiffeomorph S.surface (pictureChart P θ i p)).2 =
        P.interval i ((p.1 - 3) / (3 / 2)) := by
  rw [pictureChart, Diffeomorph.apply_symm_apply]
  exact ⟨by rw [projIcc_of_mem _ (hθ.bounds.2.2.2 _ hp)], rfl⟩

/-- The argument of the interval lies in `[-1, 1]` on the window. -/
theorem window_arg_mem {u : ℝ} (hu : u ∈ Icc (3 / 2 : ℝ) (9 / 2)) :
    (u - 3) / (3 / 2) ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The chart is smooth on the window. -/
theorem contMDiffOn_pictureChart (hθ : IsPictureLevels θ κ) (i : Fin P.count) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (pictureChart P θ i) pictureWindow := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
      (fun p : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one (θ p.2)) pictureWindow :=
    contMDiffOn_projIcc.comp (hθ.smooth.comp contDiff_snd).contMDiff.contMDiffOn
      fun p hp => hθ.bounds.2.2.2 _ hp.2
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (fun p : ℝ × ℝ => P.interval i ((p.1 - 3) / (3 / 2))) pictureWindow :=
    (P.contMDiffOn_interval i).comp
      ((contDiff_fst.sub contDiff_const).div_const _).contMDiff.contMDiffOn
      fun p hp => window_arg_mem hp.1
  exact (cylinderDiffeomorph S.surface).symm.contMDiff.comp_contMDiffOn (h1.prodMk h2)

/-- The charts are injective on the window and two of them meet nowhere. -/
theorem pictureChart_injective {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) κ)
    {i i' : Fin P.count} {p p' : ℝ × ℝ} (hp : p ∈ pictureWindow) (hp' : p' ∈ pictureWindow)
    (h : pictureChart P (θ i) i p = pictureChart P (θ i') i' p') : i = i' ∧ p = p' := by
  obtain ⟨a1, a2⟩ := pictureChart_coords (hθ i) i (P := P) hp.2
  obtain ⟨b1, b2⟩ := pictureChart_coords (hθ i') i' (P := P) hp'.2
  rw [h] at a1 a2
  obtain ⟨hi, hu⟩ := P.interval_injective i i' _ (window_arg_mem hp.1) _ (window_arg_mem hp'.1)
    (a2.symm.trans b2)
  subst hi
  exact ⟨rfl, Prod.ext (by linarith) ((hθ i).bounds.2.2.1.injOn hp.2 hp'.2 (a1.symm.trans b1))⟩

/-- The chart sends the two edges, and them only, into the boundary. -/
theorem pictureChart_mem_boundary_iff (hθ : IsPictureLevels θ κ) (i : Fin P.count) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-24 : ℝ) 24) :
    pictureChart P θ i p ∈ (𝓡∂ (2 + 1)).boundary (cylinder S.surface).carrier ↔
      p.2 = -24 ∨ p.2 = 24 := by
  rw [(cylinder S.surface).boundary_eq, mem_union,
    mem_inCollar_image_iff_of_cylinder (cylinder S.surface) (cylinderDiffeomorph S.surface)
      (fun _ => rfl),
    mem_outCollar_image_iff_of_cylinder (cylinder S.surface) (cylinderDiffeomorph S.surface)
      (fun _ => rfl), (pictureChart_coords hθ i hp).1]
  obtain ⟨e1, e2, hanti, -⟩ := hθ.bounds
  constructor
  · rintro (h | h)
    · exact Or.inr (hanti.injOn hp (right_mem_Icc.2 (by norm_num)) (h.trans e2.symm))
    · exact Or.inl (hanti.injOn hp (left_mem_Icc.2 (by norm_num)) (h.trans e1.symm))
  · rintro (h | h) <;> rw [h]
    exacts [Or.inr e1, Or.inl e2]

/-- The chart is immersed on the window. -/
theorem injective_mfderivWithin_pictureChart (hθ : IsPictureLevels θ κ) (i : Fin P.count)
    {p : ℝ × ℝ} (hp : p ∈ pictureWindow) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (pictureChart P θ i) pictureWindow p) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) pictureWindow p :=
    (((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) p
      hp).uniqueMDiffWithinAt
  have hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (pictureChart P θ i) pictureWindow p :=
    (contMDiffOn_pictureChart hθ i p hp).mdifferentiableWithinAt (by simp)
  set e := cylinderDiffeomorph S.surface with he
  have hlev : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞
      (fun z : (cylinder S.surface).carrier => ((e z).1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp e.contMDiff)
  have hpt : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞
      (fun z : (cylinder S.surface).carrier => (e z).2) := contMDiff_snd.comp e.contMDiff
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), L = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2)
      (P.interval i) (Icc (-1) 1) ((p.1 - 3) / (3 / 2)) := ⟨_, rfl⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hA : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      ((fun z => ((e z).1 : ℝ)) ∘ pictureChart P θ i) pictureWindow p : ℝ × ℝ →L[ℝ] ℝ) =
      deriv θ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (mfderivWithin_congr (f := fun q : ℝ × ℝ => θ q.2)
      (fun q hq => (pictureChart_coords hθ i hq.2).1) (pictureChart_coords hθ i hp.2).1).trans <|
    mfderivWithin_eq_fderivWithin.trans <|
      (((hθ.smooth.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).hasFDerivWithinAt).fderivWithin
        (((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) p hp)
  have hA' : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      ((fun z => ((e z).1 : ℝ)) ∘ pictureChart P θ i) pictureWindow p =
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => ((e z).1 : ℝ)) (pictureChart P θ i p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (pictureChart P θ i) pictureWindow p) :=
    mfderiv_comp_mfderivWithin p (hlev.mdifferentiableAt (by simp)) hc hu
  have hv2 : v.2 = 0 := by
    have e1 := congrArg (fun M => M v) (hA.symm.trans hA')
    have e2 : (deriv θ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) v = 0 :=
      e1.trans ((congrArg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => ((e z).1 : ℝ))
        (pictureChart P θ i p)) hv).trans
          (map_zero (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => ((e z).1 : ℝ)) (pictureChart P θ i p))))
    exact (mul_eq_zero.1 e2).resolve_left (hθ.deriv_neg p.2 hp.2).ne
  have hs : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => (q.1 - 3) / (3 / 2))
      pictureWindow p ((2 / 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivAt.hasFDerivWithinAt ?_)
    exact (((hasFDerivAt_fst (p := p)).sub_const 3).const_mul (2 / 3 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by ring)
  have hB : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      ((fun z => (e z).2) ∘ pictureChart P θ i) pictureWindow p :
        ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      L.comp ((2 / 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    subst hL
    exact (mfderivWithin_congr (f := fun q : ℝ × ℝ => P.interval i ((q.1 - 3) / (3 / 2)))
      (fun q hq => (pictureChart_coords hθ i hq.2).2) (pictureChart_coords hθ i hp.2).2).trans
      (((((P.contMDiffOn_interval i) _ (window_arg_mem hp.1)).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt.comp p hs
        (show pictureWindow ⊆ (fun q : ℝ × ℝ => (q.1 - 3) / (3 / 2)) ⁻¹' Icc (-1) 1 from
          fun q hq => window_arg_mem hq.1)).mfderivWithin hu)
  have hB' : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      ((fun z => (e z).2) ∘ pictureChart P θ i) pictureWindow p =
      (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun z => (e z).2) (pictureChart P θ i p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (pictureChart P θ i) pictureWindow p) :=
    mfderiv_comp_mfderivWithin p (hpt.mdifferentiableAt (by simp)) hc hu
  have hL1 : L (2 / 3 * v.1) = 0 := by
    have e1 := congrArg (fun M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => M v)
      (hB.symm.trans hB')
    exact e1.trans ((congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun z => (e z).2)
      (pictureChart P θ i p)) hv).trans
        (map_zero (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun z => (e z).2) (pictureChart P θ i p))))
  have hv1 : v.1 = 0 := by
    by_contra hne
    have h1 : L 1 = 0 := by
      have h2 : L ((2 / 3 * v.1)⁻¹ • (2 / 3 * v.1)) = (2 / 3 * v.1)⁻¹ • L (2 / 3 * v.1) :=
        L.map_smul _ _
      rwa [hL1, smul_zero, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hne)] at h2
    subst hL
    exact P.mfderivWithin_interval_ne_zero i _ (window_arg_mem hp.1)
      (ContinuousLinearMap.ext_ring h1)
  exact Prod.ext hv1 hv2

end Chart

/-- A closed set off the end of a collar avoids a thin collar. -/
theorem exists_height_avoid {N : Type*} [TopologicalSpace N] [CompactSpace N] {X : Type*}
    [TopologicalSpace X] {c : EuclideanHalfSpace 1 × N → X} (hc : Continuous c) {B : Set X}
    (hB : IsClosed B) (h0 : ∀ y, c (halfLineMk 0, y) ∉ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, halfLineCoord q.1 < ε → c q ∉ B := by
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := N))
    (hB.isOpen_compl.preimage hc) (by rintro ⟨t, y⟩ ⟨rfl, -⟩; exact h0 y)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hu.preimage continuous_halfLineMk) 0 (h0u rfl)
  refine ⟨ε, hε, fun q hq => ?_⟩
  have hq₁ : q.1 ∈ u := by
    rw [← halfLineMk_coord q.1]
    refine hball ?_
    simpa [Metric.mem_ball, abs_of_nonneg (halfLineCoord_nonneg q.1)] using hq
  exact huv (mk_mem_prod hq₁ (hv (mem_univ q.2)))

/-- The cables of the points with other colours. -/
theorem mem_recolour_cableSet_iff {S : ExtendedSurface} (P : WRT.BandedPoints S)
    (c : Fin P.count → ℕ) (y : S.surface.carrier) :
    y ∈ (P.recolour c).cableSet ↔
      ∃ i r, ∃ t ∈ Icc (-1 : ℝ) 1, P.interval i (Skein.cableStrand (c i) r t) = y := by
  constructor
  · rintro ⟨j, t, ht, rfl⟩
    exact ⟨_, _, t, ht, rfl⟩
  · rintro ⟨i, r, t, ht, rfl⟩
    exact ⟨finSigmaFinEquiv ⟨i, r⟩, t, ht, congrArg (fun x : Σ i, Fin (c i) =>
      P.interval x.1 (Skein.cableStrand _ x.2 t)) (finSigmaFinEquiv.symm_apply_apply ⟨i, r⟩)⟩

/-- The place of a strand in the window. -/
theorem strandPlace_arg (n : ℕ) (r : Fin n) (t : ℝ) :
    (strandPlace n r t - 3) / (3 / 2) = Skein.cableStrand n r t := by
  simp [strandPlace]

/-- The strands lie in the window. -/
theorem strandPlace_mem {n : ℕ} (r : Fin n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    strandPlace n r t ∈ Icc (3 / 2 : ℝ) (9 / 2) := by
  obtain ⟨h1, h2⟩ := Skein.cableStrand_mem_Icc r ht
  constructor <;> · unfold strandPlace; linarith

section Cylinder

variable {S : ExtendedSurface} (P : WRT.BandedPoints S) {κ : ℝ}

/-- The chart reads the lower edge at the outgoing end and the upper at the incoming end. -/
theorem pictureChart_edge {θ : ℝ → ℝ} (hθ : IsPictureLevels θ κ) (i : Fin P.count) (u : ℝ) :
    pictureChart P θ i (u, -24) =
        (cylinder S.surface).outCollar (halfLineMk 0, P.interval i ((u - 3) / (3 / 2))) ∧
      pictureChart P θ i (u, 24) =
        (cylinder S.surface).inCollar (halfLineMk 0, P.interval i ((u - 3) / (3 / 2))) := by
  obtain ⟨e1, e2, -, -⟩ := hθ.bounds
  have hh : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  constructor <;> refine cylinder_ext ?_ ?_
  · rw [(pictureChart_coords hθ i ⟨le_rfl, by norm_num⟩).1]
    exact e1.trans ((cylinderOutCollar_fst _).trans (by rw [hh, collarProfile_zero, sub_zero])).symm
  · rw [(pictureChart_coords hθ i ⟨le_rfl, by norm_num⟩).2]
    rfl
  · rw [(pictureChart_coords hθ i ⟨by norm_num, le_rfl⟩).1]
    exact e2.trans ((cylinderInCollar_fst _).trans (by rw [hh, collarProfile_zero])).symm
  · rw [(pictureChart_coords hθ i ⟨by norm_num, le_rfl⟩).2]
    rfl

/-- Near the outgoing end the carried pictures are the strands below, near the incoming end those
above. -/
theorem exists_pictures_collar_iff {θ : Fin P.count → ℝ → ℝ}
    (hθ : ∀ i, IsPictureLevels (θ i) κ) (c c' : Fin P.count → ℕ)
    {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
    (h : ∀ i, IsFlatPicture (c i) (c' i) (S₀ i) (b i) (a i))
    (hwin : ∀ i, Skein.bandSet (b i) ∪ Skein.arcSet (a i) ⊆ pictureWindow) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε →
      ((cylinder S.surface).outCollar q ∈
          (⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i))) ↔
        q.2 ∈ (P.recolour c).cableSet) ∧
      ((cylinder S.surface).inCollar q ∈
          (⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i))) ↔
        q.2 ∈ (P.recolour c').cableSet) := by
  have m1 : (-23 : ℝ) ∈ Icc (-24 : ℝ) 24 := ⟨by norm_num, by norm_num⟩
  have m2 : (23 : ℝ) ∈ Icc (-24 : ℝ) 24 := ⟨by norm_num, by norm_num⟩
  have g1 : ∀ i, 0 < 1 - θ i (-23) := fun i => sub_pos.2 ((hθ i).bounds.1 ▸
    (hθ i).bounds.2.2.1 (left_mem_Icc.2 (by norm_num)) m1 (by norm_num))
  have g2 : ∀ i, 0 < θ i 23 := fun i => (hθ i).bounds.2.1 ▸
    (hθ i).bounds.2.2.1 m2 (right_mem_Icc.2 (by norm_num)) (by norm_num)
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ i, ε ≤ 1 - θ i (-23) ∧ ε ≤ θ i 23 :=
    eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
      ((eventually_le_nhds (g1 i)).and (eventually_le_nhds (g2 i))).filter_mono
        nhdsWithin_le_nhds)
  obtain ⟨ε, hε, hεle⟩ := he.exists
  refine ⟨ε, hε, fun q hq => ?_⟩
  have hq1 : ∀ i, halfLineCoord q.1 < 1 - θ i (-23) := fun i => hq.trans_le (hεle i).1
  have hq2 : ∀ i, halfLineCoord q.1 < θ i 23 := fun i => hq.trans_le (hεle i).2
  have h0 : 0 ≤ halfLineCoord q.1 := halfLineCoord_nonneg q.1
  have hp0 := collarProfile_nonneg h0
  have hple : collarProfile (halfLineCoord q.1) ≤ halfLineCoord q.1 :=
    div_le_self h0 (by linarith)
  have hout := cylinderOutCollar_fst q
  have hin := cylinderInCollar_fst q
  constructor
  · rw [mem_recolour_cableSet_iff]
    constructor
    · rintro hx
      obtain ⟨i, p, hp, hpq⟩ := mem_iUnion.1 hx
      obtain ⟨c1, c2⟩ := pictureChart_coords (hθ i) i (P := P) (hwin i hp).2
      rw [hpq] at c1 c2
      have hv : p.2 ≤ -23 := by
        by_contra hlt
        have := (hθ i).bounds.2.2.1.antitoneOn m1 (hwin i hp).2 (not_le.1 hlt).le
        have := hq1 i
        have e3 : θ i p.2 = 1 - collarProfile (halfLineCoord q.1) := c1.symm.trans hout
        linarith
      obtain ⟨-, r, t, ht, hu⟩ :=
        ((h i).below.le ⟨hp, hv⟩ : p ∈ strandBands (c i) (Icc (-24) (-23)))
      exact ⟨i, r, t, ht, by rw [← strandPlace_arg, ← hu]; exact c2.symm⟩
    · rintro ⟨i, r, t, ht, hy⟩
      obtain ⟨v, hv, hθv⟩ : 1 - collarProfile (halfLineCoord q.1) ∈
          θ i '' Icc (-24) (-23) :=
        intermediate_value_Icc' (by norm_num) (hθ i).smooth.continuous.continuousOn
          ⟨by linarith [hq1 i], by rw [(hθ i).bounds.1]; linarith⟩
      refine mem_iUnion.2 ⟨i, (strandPlace (c i) r t, v),
        ((h i).below.ge ⟨hv, r, t, ht, rfl⟩).1, ?_⟩
      refine cylinder_ext ?_ ?_
      · rw [(pictureChart_coords (hθ i) i (p := (strandPlace (c i) r t, v))
          ⟨hv.1, hv.2.trans (by norm_num)⟩).1, hθv]
        exact hout.symm
      · rw [(pictureChart_coords (hθ i) i (p := (strandPlace (c i) r t, v))
          ⟨hv.1, hv.2.trans (by norm_num)⟩).2, strandPlace_arg, hy]
        rfl
  · rw [mem_recolour_cableSet_iff]
    constructor
    · rintro hx
      obtain ⟨i, p, hp, hpq⟩ := mem_iUnion.1 hx
      obtain ⟨c1, c2⟩ := pictureChart_coords (hθ i) i (P := P) (hwin i hp).2
      rw [hpq] at c1 c2
      have hv : 23 ≤ p.2 := by
        by_contra hlt
        have := (hθ i).bounds.2.2.1.antitoneOn (hwin i hp).2 m2 (not_le.1 hlt).le
        have := hq2 i
        have e3 : θ i p.2 = collarProfile (halfLineCoord q.1) := c1.symm.trans hin
        linarith
      obtain ⟨-, r, t, ht, hu⟩ :=
        ((h i).above.le ⟨hp, hv⟩ : p ∈ strandBands (c' i) (Icc 23 24))
      exact ⟨i, r, t, ht, by rw [← strandPlace_arg, ← hu]; exact c2.symm⟩
    · rintro ⟨i, r, t, ht, hy⟩
      obtain ⟨v, hv, hθv⟩ : collarProfile (halfLineCoord q.1) ∈ θ i '' Icc 23 24 :=
        intermediate_value_Icc' (by norm_num) (hθ i).smooth.continuous.continuousOn
          ⟨by rw [(hθ i).bounds.2.1]; linarith, by linarith [hq2 i]⟩
      refine mem_iUnion.2 ⟨i, (strandPlace (c' i) r t, v),
        ((h i).above.ge ⟨hv, r, t, ht, rfl⟩).1, ?_⟩
      refine cylinder_ext ?_ ?_
      · rw [(pictureChart_coords (hθ i) i (p := (strandPlace (c' i) r t, v))
          ⟨le_trans (by norm_num) hv.1, hv.2⟩).1, hθv]
        exact hin.symm
      · rw [(pictureChart_coords (hθ i) i (p := (strandPlace (c' i) r t, v))
          ⟨le_trans (by norm_num) hv.1, hv.2⟩).2, strandPlace_arg, hy]
        rfl

/-- **Pictures at all points and closed bands beside them** make a relative framed link of the
cylinder which runs through between the cables, a product near both ends, run through at the
speed of the change of levels. -/
theorem exists_cylinderBands {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) κ)
    (c c' : Fin P.count → ℕ)
    {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
    (h : ∀ i, IsFlatPicture (c i) (c' i) (S₀ i) (b i) (a i))
    {k : ℕ} {b₀ : Fin k → ℝ × ℝ → (cylinder S.surface).carrier}
    (hb₀ : Skein.IsBandFamily (𝓡∂ (2 + 1)) b₀)
    (hi₀ : ∀ j s t, |t| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ j (s, t)))
    (hd : ∀ i, Disjoint (Skein.bandSet b₀)
      (pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)))) :
    ∃ (n l : ℕ) (b' : Fin n → ℝ × ℝ → (cylinder S.surface).carrier)
      (a' : Fin l → ℝ × ℝ → (cylinder S.surface).carrier),
      Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
        (Fin.append (fun j t => (cylinder S.surface).outCollar
            (halfLineMk 0, (P.recolour c).cable j t))
          fun j t => (cylinder S.surface).inCollar (halfLineMk 0, (P.recolour c').cable j (-t)))
        b' a' ∧
      Skein.bandSet b' ∪ Skein.arcSet a' = Skein.bandSet b₀ ∪
        ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)) ∧
      ({z | ∃ j s, b' j (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a' j (s, 0) = z}) =
        (range fun p : Fin k × ℝ => b₀ p.1 (p.2, 0)) ∪ ⋃ i, pictureChart P (θ i) i '' S₀ i ∧
      (∀ j, (∃ j₀, ∀ s t, |t| ≤ 1 → b' j (s, t) = b₀ j₀ (s, t)) ∨
        ∃ i j₀, ∀ s t, |t| ≤ 1 → b' j (s, t) = pictureChart P (θ i) i (b i j₀ (s, t))) ∧
      (∀ j, ∃ i j₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        a' j q = pictureChart P (θ i) i (a i j₀ q)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ q, halfLineCoord q.1 < ε →
        ((cylinder S.surface).outCollar q ∈ Skein.bandSet b' ∪ Skein.arcSet a' ↔
            q.2 ∈ (P.recolour c).cableSet) ∧
          ((cylinder S.surface).inCollar q ∈ Skein.bandSet b' ∪ Skein.arcSet a' ↔
            q.2 ∈ (P.recolour c').cableSet)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ j e, ∀ s ∈ Icc (0 : ℝ) δ,
        (∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, Skein.endGerm (a' j) e (0, t) =
              (cylinder S.surface).outCollar (halfLineMk 0, (P.recolour c).cable i t)) →
          ∀ t ∈ Icc (-1 : ℝ) 1, Skein.endGerm (a' j) e (s, t) = Skein.productEnd
            (cylinder S.surface).outCollar ((P.recolour c).cable i) κ (s, t)) ∧
        ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, Skein.endGerm (a' j) e (0, t) =
              (cylinder S.surface).inCollar (halfLineMk 0, (P.recolour c').cable i (-t))) →
          ∀ t ∈ Icc (-1 : ℝ) 1, Skein.endGerm (a' j) e (s, t) = Skein.productEnd
            (cylinder S.surface).inCollar (fun t => (P.recolour c').cable i (-t)) κ (s, t) := by
  classical
  -- the pictures lie in the window, their closed bands in its interior
  have hmem : ∀ i, ∀ z ∈ Skein.bandSet (b i) ∪ Skein.arcSet (a i), z.2 ∈ Icc (-24 : ℝ) 24 := by
    rintro i z (⟨j, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
    · exact (interior_subset ((h i).param.2.1 j s t ht) : b i j (s, t) ∈ pictureRegion)
    · exact ((h i).param.2.2.2.2.2.2.1 j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩).1
  have hwin : ∀ i, Skein.bandSet (b i) ∪ Skein.arcSet (a i) ⊆ pictureWindow := fun i z hz => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((h i).over_interval z hz)
    exact ⟨⟨by linarith, by linarith⟩, hmem i z hz⟩
  have hband : ∀ i, Skein.bandSet (b i) ⊆ interior pictureWindow := by
    intro i z hz
    obtain ⟨j, s, t, ht, rfl⟩ := id hz
    obtain ⟨h1, h2⟩ := abs_lt.1 ((h i).over_interval _ (Or.inl hz))
    have h3 := (h i).param.2.1 j s t ht
    rw [show pictureRegion = Prod.snd ⁻¹' Icc (-24 : ℝ) 24 from rfl,
      ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Icc] at h3
    rw [pictureWindow, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  -- one picture in the cylinder
  let ξf : ∀ i, Fin (c i + c' i) → ℝ → (cylinder S.surface).carrier := fun i =>
    Fin.append (fun r t => (cylinder S.surface).outCollar
        (halfLineMk 0, P.interval i (Skein.cableStrand (c i) r t)))
      fun r t => (cylinder S.surface).inCollar
        (halfLineMk 0, P.interval i (Skein.cableStrand (c' i) r (-t)))
  have hone : ∀ i, ∃ bi : Fin (N i) → ℝ × ℝ → (cylinder S.surface).carrier,
      Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ (ξf i) bi
          (fun j q => pictureChart P (θ i) i (a i j q)) ∧
        (∀ j s t, |t| ≤ 1 → bi j (s, t) = pictureChart P (θ i) i (b i j (s, t))) ∧
        Skein.bandSet bi ∪ Skein.arcSet (fun j q => pictureChart P (θ i) i (a i j q)) =
          pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)) := fun i => by
    refine (h i).param.exists_map_on (hwin i) (hband i) (contMDiffOn_pictureChart (hθ i) i)
      (fun x hx => injective_mfderivWithin_pictureChart (hθ i) i (hwin i hx))
      (fun x hx y hy e => (pictureChart_injective hθ (hwin i hx) (hwin i hy) e).2)
      (fun x hx => ⟨mem_univ _, ?_⟩) fun r t _ => ?_
    · rw [Skein.regionBoundary_univ_eq_boundary, mem_regionBoundary_pictureRegion_iff,
        pictureChart_mem_boundary_iff (hθ i) i (hmem i x hx)]
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) r
      · simp only [pictureEnd, ξf, Fin.append_left]
        rw [(pictureChart_edge P (hθ i) i _).1, strandPlace_arg]
      · simp only [pictureEnd, ξf, Fin.append_right]
        rw [(pictureChart_edge P (hθ i) i _).2, strandPlace_arg]
  choose bi hbi hval hset using hone
  -- all pictures
  have hdis : Pairwise fun i i' =>
      Disjoint (Skein.bandSet (bi i) ∪ Skein.arcSet fun j q => pictureChart P (θ i) i (a i j q))
        (Skein.bandSet (bi i') ∪ Skein.arcSet fun j q => pictureChart P (θ i') i' (a i' j q)) := by
    intro i i' hne
    rw [hset, hset]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact hne (pictureChart_injective hθ (hwin i hx) (hwin i' hy) e.symm).1
  set eb := (finSigmaFinEquiv (n := N)).symm with heb
  set ea := (finSigmaFinEquiv (n := M)).symm with hea
  obtain ⟨hparts, hpset⟩ := Skein.IsRelLinkParam.of_parts
    (ξ := Fin.append (fun j t => (cylinder S.surface).outCollar
        (halfLineMk 0, (P.recolour c).cable j t))
      fun j t => (cylinder S.surface).inCollar (halfLineMk 0, (P.recolour c').cable j (-t)))
    hbi hdis eb ea
    (fun i r => by
      refine Fin.addCases (fun r => ⟨Fin.castAdd _ (finSigmaFinEquiv (n := c) ⟨i, r⟩),
        fun t _ => ?_⟩) (fun r => ⟨Fin.natAdd _ (finSigmaFinEquiv (n := c') ⟨i, r⟩),
        fun t _ => ?_⟩) r
      · simp only [ξf, Fin.append_left]
        exact (congrFun (Fin.append_left _ _ _) t).trans <| congrArg
          (fun x : Σ i, Fin (c i) => (cylinder S.surface).outCollar
          (halfLineMk 0, P.interval x.1 (Skein.cableStrand _ x.2 t)))
          (finSigmaFinEquiv.symm_apply_apply ⟨i, r⟩)
      · simp only [ξf, Fin.append_right]
        exact (congrFun (Fin.append_right _ _ _) t).trans <| congrArg
          (fun x : Σ i, Fin (c' i) => (cylinder S.surface).inCollar
          (halfLineMk 0, P.interval x.1 (Skein.cableStrand _ x.2 (-t))))
          (finSigmaFinEquiv.symm_apply_apply ⟨i, r⟩))
    (fun x => by
      refine Fin.addCases (fun j => ⟨_, Fin.castAdd _ ((finSigmaFinEquiv (n := c)).symm j).2,
        fun t _ => ?_⟩) (fun j => ⟨_, Fin.natAdd _ ((finSigmaFinEquiv (n := c')).symm j).2,
        fun t _ => ?_⟩) x
      · simp only [ξf, Fin.append_left]
        rfl
      · simp only [ξf, Fin.append_right]
        rfl)
  have hUset : Skein.bandSet (fun j => bi (eb j).1 (eb j).2) ∪
      Skein.arcSet (fun j q => pictureChart P (θ (ea j).1) (ea j).1 (a (ea j).1 (ea j).2 q)) =
        ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)) :=
    hpset.trans (iUnion_congr hset)
  have hd' : Disjoint (Skein.bandSet b₀) (Skein.bandSet (fun j => bi (eb j).1 (eb j).2) ∪
      Skein.arcSet (fun j q => pictureChart P (θ (ea j).1) (ea j).1 (a (ea j).1 (ea j).2 q))) := by
    rw [hUset]
    exact disjoint_iUnion_right.2 hd
  have hall := hparts.append_bands hb₀ (fun j s t _ => by simp) hd'
  have hS : Skein.bandSet (Fin.append b₀ fun j => bi (eb j).1 (eb j).2) ∪
      Skein.arcSet (fun j q => pictureChart P (θ (ea j).1) (ea j).1 (a (ea j).1 (ea j).2 q)) =
      Skein.bandSet b₀ ∪
        ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)) := by
    rw [Skein.bandSet_append, union_assoc, hUset]
  refine ⟨_, _, _, _, hall, hS, ?_, fun j => ?_, fun j => ⟨_, _, fun q _ => rfl⟩, ?_, ?_⟩
  · -- the middle lines
    have h00 : |(0 : ℝ)| ≤ 1 := by simp
    ext z
    constructor
    · rintro (⟨j, s, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [Fin.append_left]
          exact Or.inl ⟨(j, s), rfl⟩
        · rw [Fin.append_right, hval _ _ s 0 h00]
          exact Or.inr (mem_iUnion.2 ⟨_, _, (h _).core_eq.le (Or.inl ⟨_, s, rfl⟩), rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨_, _, (h _).core_eq.le (Or.inr ⟨_, s, hs, rfl⟩), rfl⟩)
    · rintro (⟨⟨j, s⟩, rfl⟩ | hz)
      · exact Or.inl ⟨Fin.castAdd _ j, s, by rw [Fin.append_left]⟩
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hz
        rcases (h i).core_eq.ge hp with ⟨j, s, rfl⟩ | ⟨j, s, hs, rfl⟩
        · refine Or.inl ⟨Fin.natAdd _ (finSigmaFinEquiv ⟨i, j⟩), s, ?_⟩
          rw [Fin.append_right]
          exact (congrArg (fun x : Σ i, Fin (N i) => bi x.1 x.2 (s, 0))
            (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)).trans (hval i j s 0 h00)
        · exact Or.inr ⟨finSigmaFinEquiv ⟨i, j⟩, s, hs, congrArg
            (fun x : Σ i, Fin (M i) => pictureChart P (θ x.1) x.1 (a x.1 x.2 (s, 0)))
            (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)⟩
  · refine Fin.addCases (fun j => Or.inl ⟨j, fun s t _ => by rw [Fin.append_left]⟩)
      (fun j => Or.inr ⟨_, _, fun s t ht => by rw [Fin.append_right]; exact hval _ _ s t ht⟩) j
  · -- near the ends
    have hB : IsClosed (Skein.bandSet b₀) := by
      rw [Skein.bandSet_eq_iUnion]
      exact isClosed_iUnion_of_finite fun j => (hb₀.isCompact_band j).isClosed
    have havoid : ∀ z ∈ (𝓡∂ (2 + 1)).boundary (cylinder S.surface).carrier,
        z ∉ Skein.bandSet b₀ := by
      rintro z hz ⟨j, s, t, ht, rfl⟩
      exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hi₀ j s t ht) hz
    obtain ⟨ε₁, hε₁, h1⟩ := exists_height_avoid
      (cylinder S.surface).isLocalDiffeomorph_outCollar.contMDiff.continuous hB fun y =>
        havoid _ ((cylinder S.surface).boundary_eq ▸ Or.inr ⟨_, by simp [halfLineMk], rfl⟩)
    obtain ⟨ε₂, hε₂, h2⟩ := exists_height_avoid
      (cylinder S.surface).isLocalDiffeomorph_inCollar.contMDiff.continuous hB fun y =>
        havoid _ ((cylinder S.surface).boundary_eq ▸ Or.inl ⟨_, by simp [halfLineMk], rfl⟩)
    obtain ⟨ε₃, hε₃, h3⟩ := exists_pictures_collar_iff P hθ c c' h hwin
    refine ⟨min ε₃ (min ε₁ ε₂), lt_min hε₃ (lt_min hε₁ hε₂), fun q hq => ?_⟩
    obtain ⟨q3, q12⟩ := lt_min_iff.1 hq
    obtain ⟨q1, q2⟩ := lt_min_iff.1 q12
    rw [hS, mem_union, mem_union, or_iff_right (h1 q q1), or_iff_right (h2 q q2)]
    exact h3 q q3
  · -- the ends at unit speed
    choose δθ hδθ hedge using fun i => (hθ i).edges
    choose σ δe hσ hδe hende using fun j e => (h (ea j).1).ends (ea j).2 e
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ δθ i) ∧ δ ≤ 1 ∧
        ∀ j e, δ ≤ δe j e := by
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ (∀ i, δ ≤ δθ i) ∧ δ ≤ 1 ∧
          ∀ j e, δ ≤ δe j e :=
        eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
          (eventually_le_nhds (hδθ i)).filter_mono
            nhdsWithin_le_nhds).and (((eventually_le_nhds one_pos).filter_mono
          nhdsWithin_le_nhds).and (eventually_all.2 fun j => eventually_all.2 fun e =>
            (eventually_le_nhds (hδe j e)).filter_mono nhdsWithin_le_nhds)))
      obtain ⟨δ, hδ⟩ := h1.exists
      exact ⟨δ, hδ⟩
    refine ⟨δ, hδ, fun j e s hs => ?_⟩
    have hs1 : s ≤ δe j e := hs.2.trans (hδle.2.2 j e)
    obtain ⟨e1, e2, hanti, -⟩ := (hθ (ea j).1).bounds
    obtain ⟨hedge1, hedge2⟩ := hedge (ea j).1 s ⟨hs.1, hs.2.trans (hδle.1 _)⟩
    have hin : ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        Skein.endGerm (a (ea j).1 (ea j).2) e (s', t) ∈ Skein.bandSet (b (ea j).1) ∪
          Skein.arcSet (a (ea j).1) := fun s' hs' t ht => by
      obtain ⟨u1, u2⟩ := Skein.endFlip_mem (e := e) (⟨hs', ht⟩ : (s', t) ∈ Skein.bandRect)
      rw [Skein.endGerm_eq_comp_endFlip]
      exact Or.inr ⟨_, _, _, u1.1, u1.2, abs_le.2 u2, rfl⟩
    have hcore : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ y : S.surface.carrier,
        (pictureChart P (θ (ea j).1) (ea j).1 (Skein.endGerm (a (ea j).1 (ea j).2) e (0, t)) =
            (cylinder S.surface).outCollar (halfLineMk 0, y) →
          pictureChart P (θ (ea j).1) (ea j).1 (Skein.endGerm (a (ea j).1 (ea j).2) e (s, t)) =
            (cylinder S.surface).outCollar (halfLineMk (κ * s), y)) ∧
        (pictureChart P (θ (ea j).1) (ea j).1 (Skein.endGerm (a (ea j).1 (ea j).2) e (0, t)) =
            (cylinder S.surface).inCollar (halfLineMk 0, y) →
          pictureChart P (θ (ea j).1) (ea j).1 (Skein.endGerm (a (ea j).1 (ea j).2) e (s, t)) =
            (cylinder S.surface).inCollar (halfLineMk (κ * s), y)) := by
      intro t ht y
      obtain ⟨z, hz⟩ : ∃ z, z = Skein.endGerm (a (ea j).1 (ea j).2) e (0, t) := ⟨_, rfl⟩
      have hzI : z.2 ∈ Icc (-24 : ℝ) 24 := hz ▸ hmem _ _ (hin 0 ⟨le_rfl, zero_le_one⟩ t ht)
      have hgo := hmem _ _ (hin δ ⟨hδ.le, hδle.2.1⟩ t ht)
      rw [hende j e δ ⟨hδ.le, hδle.2.2 j e⟩ t ht] at hgo
      rw [hende j e s ⟨hs.1, hs1⟩ t ht, ← hz]
      rw [← hz] at hgo
      obtain ⟨c1, c2⟩ := pictureChart_coords (hθ (ea j).1) (ea j).1 (P := P) hzI
      have hh : halfLineCoord (halfLineMk (κ * s)) = κ * s :=
        halfLineCoord_mk_of_nonneg (mul_nonneg (hθ (ea j).1).pos.le hs.1)
      have hs24 : s ≤ 1 := hs.2.trans hδle.2.1
      constructor <;> intro heq <;> rw [heq] at c1 c2
      · have hz2 : z.2 = -24 := hanti.injOn hzI (left_mem_Icc.2 (by norm_num)) (by
          rw [e1, ← c1]
          exact (cylinderOutCollar_fst _).trans (by simp [collarProfile_zero]))
        have hσ1 : σ j e = 1 := by
          rcases (abs_eq zero_le_one).1 (hσ j e) with h' | h'
          · exact h'
          · exfalso
            have h'' := hgo.1
            simp only [Prod.snd_add, hz2, h'] at h''
            linarith
        refine cylinder_ext ?_ ?_
        · rw [(pictureChart_coords (hθ (ea j).1) (ea j).1 (by
            simp only [Prod.snd_add, hz2, hσ1]; constructor <;> linarith [hs.1])).1]
          simp only [Prod.snd_add, hz2, hσ1, one_mul, hedge1]
          exact ((cylinderOutCollar_fst _).trans (by rw [hh])).symm
        · rw [(pictureChart_coords (hθ (ea j).1) (ea j).1 (by
            simp only [Prod.snd_add, hz2, hσ1]; constructor <;> linarith [hs.1])).2]
          simp only [Prod.fst_add, add_zero]
          exact c2.symm
      · have hz2 : z.2 = 24 := hanti.injOn hzI (right_mem_Icc.2 (by norm_num)) (by
          rw [e2, ← c1]
          exact (cylinderInCollar_fst _).trans (by simp [collarProfile_zero]))
        have hσ1 : σ j e = -1 := by
          rcases (abs_eq zero_le_one).1 (hσ j e) with h' | h'
          · exfalso
            have h'' := hgo.2
            simp only [Prod.snd_add, hz2, h'] at h''
            linarith
          · exact h'
        refine cylinder_ext ?_ ?_
        · rw [(pictureChart_coords (hθ (ea j).1) (ea j).1 (by
            simp only [Prod.snd_add, hz2, hσ1]; constructor <;> linarith [hs.1])).1]
          simp only [Prod.snd_add, hz2, hσ1, neg_mul, one_mul, ← sub_eq_add_neg, hedge2]
          exact ((cylinderInCollar_fst _).trans (by rw [hh])).symm
        · rw [(pictureChart_coords (hθ (ea j).1) (ea j).1 (by
            simp only [Prod.snd_add, hz2, hσ1]; constructor <;> linarith [hs.1])).2]
          simp only [Prod.fst_add, add_zero]
          exact c2.symm
    have hgerm : ∀ q : ℝ × ℝ,
        Skein.endGerm (fun p => pictureChart P (θ (ea j).1) (ea j).1 (a (ea j).1 (ea j).2 p)) e q =
          pictureChart P (θ (ea j).1) (ea j).1 (Skein.endGerm (a (ea j).1 (ea j).2) e q) :=
      fun q => by cases e <;> rfl
    constructor <;> intro i hi t ht
    · exact (hgerm _).trans ((hcore t ht _).1 ((hgerm _).symm.trans (hi t ht)))
    · exact (hgerm _).trans ((hcore t ht _).2 ((hgerm _).symm.trans (hi t ht)))

end Cylinder

end GilmerMasbaum

end

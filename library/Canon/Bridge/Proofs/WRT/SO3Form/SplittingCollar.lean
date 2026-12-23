/-
The first side of a Heegaard splitting with the standard collar.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSide
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveImmersion
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Bridge.Proofs.WRT.SO3Form.AxisGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The standard handlebody onto a side, matching the standard collar

The normal lines about the rounded handlebody form a side collar in the sphere.  In the collar of
the splitting reparametrised by the rounded profile along these lines the extension over the side
carries the standard collar exactly onto the two-sided collar near the surface.

## Main results

* `WRT.HeegaardSplitting.exists_sideDiffeomorph_collar`: the diffeomorphism.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.StandardCollar

open HandlebodyProfile RegularFunction

variable (g : ℕ)

/-- The depth on a normal line at a time: negative times are inside. -/
def bandTime (p : Surface g × ℝ) : Surface g × ℝ := (p.1, -(width g * Real.arctan p.2))

/-- The depths stay in the band. -/
theorem bandTime_mem (p : Surface g × ℝ) : bandTime g p ∈ band g := by
  have hw := (width_spec g).1
  have h1 := Real.arctan_lt_pi_div_two p.2
  have h2 := Real.neg_pi_div_two_lt_arctan p.2
  have h3 := Real.pi_le_four
  exact ⟨mem_univ _, show -(2 * width g) < -(width g * Real.arctan p.2) by nlinarith,
    show -(width g * Real.arctan p.2) < 2 * width g by nlinarith⟩

/-- Negative times are inside. -/
theorem bandTime_snd_pos_iff (p : Surface g × ℝ) : 0 < (bandTime g p).2 ↔ p.2 < 0 := by
  have hw := (width_spec g).1
  rw [← Real.arctan_lt_zero]
  show 0 < -(width g * Real.arctan p.2) ↔ _
  constructor <;> intro h <;> nlinarith

/-- The change of times is a smooth injection with bijective differential. -/
theorem bandTime_spec : Injective (bandTime g) ∧
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (bandTime g) ∧
    ∀ p, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (bandTime g) p) := by
  have hw := (width_spec g).1
  have hσ : ContDiff ℝ ∞ fun t => -(width g * Real.arctan t) :=
    (contDiff_const.mul Real.contDiff_arctan).neg
  refine ⟨fun p q h => ?_, contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd), fun p => ?_⟩
  · simp only [bandTime, Prod.mk.injEq, neg_inj, mul_eq_mul_left_iff, hw.ne', or_false] at h
    exact Prod.ext h.1 (Real.arctan_injective h.2)
  · have hd : HasDerivAt (fun t => -(width g * Real.arctan t))
        (-(width g * (1 / (1 + p.2 ^ 2)))) p.2 :=
      ((Real.hasDerivAt_arctan p.2).const_mul _).neg
    have hm := (hasMFDerivAt_id (I := 𝓡 2) p.1).prodMap (p := p) hd.hasFDerivAt.hasMFDerivAt
    change Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (id : Surface g → Surface g) fun t => -(width g * Real.arctan t)) p)
    erw [hm.mfderiv, mfderiv_id, hd.hasFDerivAt.hasMFDerivAt.mfderiv]
    have hne : -(width g * (1 / (1 + p.2 ^ 2))) ≠ 0 := by
      have : 0 < 1 / (1 + p.2 ^ 2) := by positivity
      nlinarith
    refine Bijective.prodMap (f := id) (g := fun v : ℝ => v • -(width g * (1 / (1 + p.2 ^ 2))))
      bijective_id ⟨fun a b h => ?_, fun b => ⟨b / (-(width g * (1 / (1 + p.2 ^ 2)))), ?_⟩⟩
    · exact mul_right_cancel₀ hne h
    · show (b / -(width g * (1 / (1 + p.2 ^ 2)))) • -(width g * (1 / (1 + p.2 ^ 2))) = b
      rw [smul_eq_mul, div_mul_cancel₀ _ hne]

/-- The points on the normal lines of the band at the times, in the sphere. -/
def sideCollar (p : Surface g × ℝ) : SphereThree := toSphereThree (normalMap g (bandTime g p))

/-- The normal lines form a collar of the inside of the rounded handlebody as a side. -/
theorem isSideCollar_sideCollar :
    IsSideCollar (sideCollar g) (toSphereThree '' {q | 0 < HandlebodyProfile.rounded g q}) ∧
      ∀ p, sideCollar g (p, 0) = toSphereThree (incl p) := by
  obtain ⟨C, hC, hC0, -⟩ := exists_sphereSideCollar g
  obtain ⟨hi, hs, hb⟩ := bandTime_spec g
  have h0 : ∀ p, sideCollar g (p, 0) = toSphereThree (incl p) := fun p => by
    simp [sideCollar, bandTime, normalMap]
  have hn : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (normalMap g ∘ bandTime g) p :=
    fun p => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem
      ((contMDiff_normalMap g).comp hs).contMDiffOn ?_
    rw [mfderiv_comp p ((contMDiff_normalMap g).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
    exact ((width_spec g).2.2.1 _ (bandTime_mem g p)).comp (hb p)
  refine ⟨⟨fun p => (hn p).comp _ _ (isLocalDiffeomorphAt_toSphereThree _),
    fun a b h => hi ((width_spec g).2.1 (bandTime_mem g a) (bandTime_mem g b)
      (toSphereThree_injective h)), fun p t => ?_, hC.isOpen, ?_⟩, h0⟩
  · rw [sideCollar, toSphereThree_injective.mem_set_image]
    exact (rounded_normalMap_pos_iff g (bandTime_mem g _)).trans (bandTime_snd_pos_iff g (p, t))
  · rw [hC.frontier_eq]
    ext x
    constructor <;> rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ <;>
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, by rw [hC0, h0]⟩

/-- The height of the two-sided collar over a time: the rounded profile rescaled. -/
def sideHeight (p : Surface g × ℝ) : Surface g × ℝ :=
  (p.1, -(2 / level g) * HandlebodyProfile.rounded g (normalMap g (bandTime g p)))

/-- Reparametrising a side collar by the heights gives a side collar. -/
theorem isSideCollar_comp_sideHeight {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {C : Surface g × ℝ → X} {U : Set X} (hC : IsSideCollar C U) :
    IsSideCollar (C ∘ sideHeight g) U := by
  obtain ⟨hi, hs, hb⟩ := bandTime_spec g
  have hL := (level_spec g).1
  have hc : -(2 / level g) ≠ 0 := neg_ne_zero.2 (div_ne_zero two_ne_zero hL.ne')
  let D : (Surface g × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (Surface g × ℝ) :=
    (Diffeomorph.refl (𝓡 2) _ ∞).prodCongr
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 _ hc)).toDiffeomorph
  have e : sideHeight g = D ∘ climb g ∘ bandTime g := by
    funext p
    exact Prod.ext rfl (by simp [D, sideHeight, climb, Units.smul_def])
  have hsm := (contMDiff_climb g).comp hs
  have hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (climb g ∘ bandTime g) p := fun p => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hsm.contMDiffOn ?_
    rw [mfderiv_comp p ((contMDiff_climb g).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_climb g (bandTime_mem g p)).comp (hb p)
  have hzero : ∀ p, sideHeight g (p, 0) = (p, 0) := fun p => by
    simp [sideHeight, bandTime, rounded_normalMap_zero]
  refine ⟨fun p => ?_, ?_, fun p t => ?_, hC.isOpen, ?_⟩
  · rw [e]
    exact ((hloc p).comp _ _ (D.isLocalDiffeomorph _)).comp _ _ (hC.isLocalDiffeomorph _)
  · rw [e]
    exact hC.injective.comp (D.injective.comp fun a b h =>
      hi (injOn_climb g (bandTime_mem g a) (bandTime_mem g b) h))
  · rw [comp_apply, sideHeight, hC.mem_iff, mul_neg_iff]
    have h2 : 0 < 2 / level g := div_pos two_pos hL
    simp only [neg_pos, neg_lt_zero, h2, h2.not_gt, false_and, true_and, false_or]
    exact (rounded_normalMap_pos_iff g (bandTime_mem g _)).trans (bandTime_snd_pos_iff g (p, t))
  · rw [hC.frontier_eq]
    ext x
    constructor <;> rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ <;>
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, by simp [hzero]⟩

/-- The reflection restricted to the surface commutes with the standard collar. -/
theorem exists_surfaceReflection : ∃ rS : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g,
    ∀ q : Surface g × openUnitInterval, reverseAxis (1 : Fin 3)
      (collar g q : EuclideanSpace ℝ (Fin 3)) = (collar g (rS q.1, q.2)).1 := by
  set L := reverseAxis (1 : Fin 3)
  have hp : ∀ q, profile g (L q) = profile g q := fun q => by
    refine congrArg (edge - ·) (Finset.sum_congr rfl fun k _ => ?_)
    cases k <;> simp [factor, L, reverseAxis_apply]
  have hr : ∀ q, HandlebodyProfile.rounded g (L q) = HandlebodyProfile.rounded g q := fun q => by
    simp [HandlebodyProfile.rounded, hp, L, reverseAxis_apply]
  let f : Surface g → Surface g := fun a => ⟨L (incl a), (hr _).trans (toFun_incl a)⟩
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f :=
    contMDiff_of_incl (L.contDiff.contMDiff.comp contMDiff_incl)
  have hff : ∀ a, f (f a) = a := fun a => isEmbedding_incl.injective (reverseAxis_reverseAxis 1 _)
  refine ⟨⟨⟨f, f, hff, hff⟩, hf, hf⟩, fun q => ?_⟩
  have hn : ∀ a t, normalMap g (f a, t) = L (normalMap g (a, t)) := fun a t => by
    show L (incl a) + t • gradient g (L (incl a)) = L (incl a + t • gradient g (incl a))
    rw [gradient_reverseAxis g hr, map_add, map_smul]
  obtain ⟨h1, h2⟩ := sink_spec g (levelPoint_snd_mem g q)
  obtain ⟨h3, h4⟩ := sink_spec g (levelPoint_snd_mem g (f q.1, q.2))
  have hy : (sink g (levelPoint g q)).1 = q.1 := congrArg Prod.fst h2
  have hs : sink g (levelPoint g (f q.1, q.2)) = (f q.1, (sink g (levelPoint g q)).2) := by
    refine injOn_climb g h3 ⟨mem_univ _, h1.2⟩ (h4.trans (Prod.ext rfl ?_))
    show level g * (1 - q.2) =
      HandlebodyProfile.rounded g (normalMap g (f q.1, (sink g (levelPoint g q)).2))
    rw [hn, hr, ← hy]
    exact (rounded_normalMap_sink g q).symm
  show L (HandlebodyProfile.squeeze g _) =
    HandlebodyProfile.squeeze g (normalMap g (sink g (levelPoint g (f q.1, q.2))))
  rw [hs, hn, ← hy]
  set y := normalMap g ((sink g (levelPoint g q)).1, (sink g (levelPoint g q)).2)
  show L (HandlebodyProfile.squeeze g y) = HandlebodyProfile.squeeze g (L y)
  ext i
  fin_cases i <;> simp [HandlebodyProfile.squeeze, hp, L, reverseAxis_apply]

/-- Near the surface the collar is on small times of the normal lines, above which the rounded
profile is the level. -/
theorem exists_forall_bandTime_eq {δ : ℝ} (hδ : 0 < δ) : ∃ a₀ : openUnitInterval,
    ∀ q : Surface g × openUnitInterval, a₀ < q.2 → ∃ t : ℝ, |t| < δ ∧
      bandTime g (q.1, t) = sink g (levelPoint g q) := by
  have hw := (width_spec g).1
  have hd : 0 < Real.arctan (min δ 1) := Real.arctan_pos.2 (lt_min hδ one_pos)
  have hlt := Real.arctan_lt_pi_div_two (min δ 1)
  have hpi := Real.pi_le_four
  set d := width g * Real.arctan (min δ 1)
  have hd0 : 0 < d := mul_pos hw hd
  have hd2 : d < 2 * width g := by nlinarith
  have hcont : Continuous fun a : Surface g => HandlebodyProfile.rounded g (normalMap g (a, d)) :=
    (HandlebodyProfile.contDiff_rounded g).continuous.comp
      ((contMDiff_normalMap g).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨m, hm, hmin⟩ := isCompact_univ.exists_forall_le' (a := 0) hcont.continuousOn
    fun a _ => (rounded_normalMap_pos_iff g (y := (a, d))
      ⟨mem_univ _, show -(2 * width g) < d by linarith, hd2⟩).2 hd0
  have hL := (level_spec g).1
  refine ⟨⟨max (1 / 2) (1 - m / level g), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith [div_pos hm hL])⟩, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := sink_spec g (levelPoint_snd_mem g q)
  have hy : (sink g (levelPoint g q)).1 = q.1 := congrArg Prod.fst h2
  have hv : HandlebodyProfile.rounded g (normalMap g (sink g (levelPoint g q))) =
      level g * (1 - q.2) :=
    rounded_normalMap_sink g q
  set σ := (sink g (levelPoint g q)).2 with hσ
  rw [show sink g (levelPoint g q) = (q.1, σ) from Prod.ext hy rfl] at h1 hv
  have hσ0 : 0 < σ := (rounded_normalMap_pos_iff g h1).1
    (hv ▸ (levelPoint_snd_mem g q).1)
  have hq' : 1 - m / level g < q.2 := lt_of_le_of_lt (le_max_right _ _) hq
  have hσd : σ < d := by
    refine ((strictMonoOn_rounded_normalMap g q.1).lt_iff_lt h1.2
      ⟨by linarith, hd2⟩).1 ?_
    show HandlebodyProfile.rounded g (normalMap g (q.1, σ)) <
      HandlebodyProfile.rounded g (normalMap g (q.1, d))
    rw [hv]
    refine lt_of_lt_of_le ?_ (hmin q.1 (mem_univ _))
    have := mul_lt_mul_of_pos_left hq' hL
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hL.ne'] at this
    linarith
  have ha : 0 < σ / width g ∧ σ / width g < Real.arctan (min δ 1) :=
    ⟨div_pos hσ0 hw, (div_lt_iff₀ hw).2 (by linarith)⟩
  have ht : Real.arctan (Real.tan (σ / width g)) = σ / width g :=
    Real.arctan_tan (by linarith) (by linarith)
  have ht0 : 0 < Real.tan (σ / width g) := Real.arctan_pos.1 (ht.symm ▸ ha.1)
  refine ⟨-Real.tan (σ / width g), ?_, ?_⟩
  · rw [abs_neg, abs_of_pos ht0]
    exact lt_of_lt_of_le (Real.arctan_strictMono.lt_iff_lt.1 (ht.symm ▸ ha.2)) (min_le_left _ _)
  · refine Prod.ext hy.symm ?_
    show -(width g * Real.arctan (-Real.tan (σ / width g))) = σ
    rw [Real.arctan_neg, ht]
    field_simp

end Canon.StandardCollar

namespace WRT.HeegaardSplitting

open Canon Canon.HandlebodyProfile Canon.RegularFunction Canon.StandardCollar

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- A diffeomorphism of the surfaces which carries a maximal cut system of curves bounding discs
in the rounded handlebody to curves bounding discs in the first side extends to a diffeomorphism
of the open handlebodies which carries the standard collar to the two-sided collar. -/
theorem exists_extension_collar [ConnectedSpace (Surface g)] (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (x : CutVertex g (Surface g))
    (hx : ∀ i, ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ HandlebodyProfile.rounded g (D w)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = incl (x.curve i t))
    (hφ : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, D w ∈ closure (s.lower : Set SphereThree)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) =
        s.bicollar (φ (x.curve i t), 0)) :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower) (a₀ : openUnitInterval),
      ∀ q : Surface g × openUnitInterval, a₀ < q.2 →
        (e (StandardCollar.collar g q) : SphereThree) =
          s.bicollar (φ q.1, -2 * (1 - (q.2 : ℝ))) := by
  have : ConnectedSpace (StandardCollar.surface g).carrier := ‹ConnectedSpace (Surface g)›
  obtain ⟨hC, hC0⟩ := isSideCollar_sideCollar g
  have hC' := isSideCollar_comp_sideHeight g (s.isSideCollar φ)
  obtain ⟨C, -, -, hcl⟩ := exists_sphereSideCollar g
  have hz : ∀ p : Surface g, sideHeight g (p, 0) = (p, 0) := fun p => by
    simp [sideHeight, bandTime, rounded_normalMap_zero]
  obtain ⟨Ψ, δ, hδ, hsrc, himg, hlev⟩ := IsSideCollar.exists_extension_sphere
    (S := StandardCollar.surface g) (S' := StandardCollar.surface g) hC hC'
    (Diffeomorph.refl (𝓡 2) _ ∞) x
    (fun i => by
      obtain ⟨D, hD, hDin, hDrim⟩ := hx i
      exact ⟨toSphereThree ∘ D, continuous_toSphereThree.comp_continuousOn hD,
        fun w hw => hcl ▸ mem_image_of_mem _ (hDin w hw), fun t =>
          (congrArg toSphereThree (hDrim t)).trans (hC0 _).symm⟩)
    (fun i => by
      obtain ⟨D, hD, hDin, hDrim⟩ := hφ i
      exact ⟨D, hD, hDin, fun t => (hDrim t).trans
        (congrArg (fun z => s.bicollar (φ z.1, z.2)) (hz _)).symm⟩)
  obtain ⟨e₀, he₀⟩ := s.exists_extensionDiffeomorph hC hC' hδ hsrc himg hlev
  obtain ⟨a₀, ha₀⟩ := exists_forall_bandTime_eq g hδ
  refine ⟨e₀, a₀, fun q hq => ?_⟩
  obtain ⟨t, ht, he⟩ := ha₀ q hq
  rw [he₀, StandardCollar.collar, unsqueeze_squeeze (StandardCollar.rounded_pos g q), ← he]
  refine ((hlev q.1 t ht).2).trans (congrArg s.bicollar (Prod.ext rfl ?_))
  show -(2 / StandardCollar.level g) *
    HandlebodyProfile.rounded g (normalMap g (bandTime g (q.1, t))) = _
  rw [he, rounded_normalMap_sink]
  have := (level_spec g).1
  field_simp

/-- Diffeomorphisms of the handlebodies and of the surfaces matching the collars keep or turn
the orientations together. -/
theorem isOrientationPreserving_iff_of_collar
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower} {φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    {a₀ : openUnitInterval}
    (h : ∀ q : Surface g × openUnitInterval, a₀ < q.2 →
      (e (StandardCollar.collar g q) : SphereThree) =
        s.bicollar (φ q.1, -2 * (1 - (q.2 : ℝ)))) :
    IsOrientationPreserving (standardHandlebodyOrientation [g]) s.lowerOrientation.toOther e ↔
      IsOrientationPreserving (StandardCollar.orientation g) oF.toOther φ := by
  obtain ⟨u, hu⟩ : ∃ u : openUnitInterval, a₀ < u :=
    ⟨⟨(1 + a₀) / 2, by linarith [a₀.2.1], by linarith [a₀.2.2]⟩,
      show (a₀ : ℝ) < (1 + a₀) / 2 by linarith [a₀.2.2]⟩
  set oU := standardHandlebodyOrientation [g]
  set oL := s.lowerOrientation.toOther
  have hh := isOrientationPreserving_halfHeight
  have hb : IsOrientationPreserving (oF.toOther.prod ManifoldOrientation.real)
      s.orientation.toOther s.bicollar := by
    have := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 s.preserves
    rwa [Skein.thickenedOrientation, Manifold.Orientation.toOther_prod,
      Skein.OtherBridge.toOther_realLine] at this
  have hv : IsOrientationPreserving oL s.orientation.toOther
      (Subtype.val : s.lower → SphereThree) :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).2 s.preserves_lower
  have hc := StandardCollar.isBoundaryCollar g
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : openUnitInterval => -2 * (1 - (t : ℝ)) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_subtype_val
  -- the two sides of the formula at a point near the surface
  have hlhs : ∀ p {o : ManifoldOrientation (𝓡 3) (standardHandlebodyUnion [g])}
      {o₁ : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)},
      PreservesOrientationAt o oL e (StandardCollar.collar g (p, u)) →
      PreservesOrientationAt o₁ o (StandardCollar.collar g) (p, u) →
      PreservesOrientationAt o₁ s.orientation.toOther
        (Subtype.val ∘ e ∘ StandardCollar.collar g) (p, u) := fun p o o₁ he hk =>
    PreservesOrientationAt.comp (hv _)
      (PreservesOrientationAt.comp he hk
        (e.mdifferentiable (by simp) _) (hc.contMDiff.mdifferentiableAt (by simp)))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((e.contMDiff.comp hc.contMDiff).mdifferentiableAt (by simp))
  have hrhs : ∀ p {o : ManifoldOrientation (𝓡 2) (Surface g)},
      PreservesOrientationAt o oF.toOther φ p →
      PreservesOrientationAt (o.prod Skein.heightOrientation) s.orientation.toOther
        (Subtype.val ∘ e ∘ StandardCollar.collar g) (p, u) := fun p o hp => by
    have hev : (Subtype.val ∘ e ∘ StandardCollar.collar g : _ → SphereThree) =ᶠ[𝓝 (p, u)]
        s.bicollar ∘ Prod.map φ fun t : openUnitInterval => -2 * (1 - (t : ℝ)) := by
      filter_upwards [(continuous_snd.tendsto (p, u)).eventually (Ioi_mem_nhds hu)] with q hq
      exact h q hq
    have hcomp : PreservesOrientationAt (o.prod Skein.heightOrientation) s.orientation.toOther
        (s.bicollar ∘ Prod.map φ fun t : openUnitInterval => -2 * (1 - (t : ℝ))) (p, u) :=
      PreservesOrientationAt.comp (hb _) (hp.prodMap (hh u) (φ.mdifferentiable (by simp) _)
          (hsm.mdifferentiableAt (by simp)))
        (s.isLocalDiffeomorph.mdifferentiable (by simp) _)
        ((φ.contMDiff.prodMap hsm).mdifferentiableAt (by simp))
    exact hcomp.congr hev
  have hneg : (-StandardCollar.orientation g).prod Skein.heightOrientation =
      -Skein.thickeningOrientation (StandardCollar.orientation g) :=
    ManifoldOrientation.ext (funext fun _ => prodOrientation_neg_left _ _)
  constructor
  · intro he p
    rcases preservesOrientationAt_or_neg (o := StandardCollar.orientation g) (o' := oF.toOther)
      (bijective_differential (φ.isLocalDiffeomorph p) (by simp)) with hp | hn
    · exact hp
    have hl := hlhs p (he _) (hc.isOrientationPreserving _)
    have hr := hrhs p (preservesOrientationAt_neg_left_iff.2 hn)
    rw [hneg] at hr
    exact absurd (preservesOrientationAt_neg_left_iff.1 hr) hl.not_neg
  · intro hp
    obtain ⟨p⟩ : Nonempty (Surface g) := inferInstance
    set q₀ := StandardCollar.collar g (p, u)
    rcases preservesOrientationAt_or_neg (o := oU) (o' := oL)
      (bijective_differential (e.isLocalDiffeomorph q₀) (by simp)) with he | he
    · exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => e.contMDiff.contMDiffAt.of_le (by simp))
        (fun y _ => bijective_differential (e.isLocalDiffeomorph y) (by simp)) (mem_univ q₀) he
        (mem_univ q)
    have hl := hlhs p (preservesOrientationAt_neg_left_iff.2 he)
      (preservesOrientationAt_neg_neg_iff.2 (hc.isOrientationPreserving _))
    exact absurd (preservesOrientationAt_neg_left_iff.1 hl) (hrhs p (hp p)).not_neg

/-- **The side with the standard collar.**  A diffeomorphism of the open standard handlebody
onto the first handlebody carries the standard collar near the surface to the two-sided collar
through a diffeomorphism of the surfaces, both keeping the orientations. -/
theorem exists_sideDiffeomorph_collar :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
      (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (a₀ : openUnitInterval),
      IsOrientationPreserving (standardHandlebodyOrientation [g]) s.lowerOrientation.toOther e ∧
      IsOrientationPreserving (StandardCollar.orientation g) oF.toOther φ ∧
      ∀ q : Surface g × openUnitInterval, a₀ < q.2 →
        (e (StandardCollar.collar g q) : SphereThree) =
          s.bicollar (φ q.1, -2 * (1 - (q.2 : ℝ))) := by
  have : ConnectedSpace (Surface g) := (StandardSurface.isSurfaceOfType g).connectedSpace
  obtain ⟨x, hx⟩ := StandardSurface.exists_meridianVertex g
  obtain ⟨φ₀, hφ⟩ := s.exists_surfaceDiffeomorph x hx
  obtain ⟨e₀, a₀, hval⟩ := s.exists_extension_collar φ₀ x hx hφ
  obtain ⟨r, hr, hrev⟩ := exists_reflection g
  rcases s.isOrientationPreserving_or_reflection hrev e₀ with h | h
  · exact ⟨e₀, φ₀, a₀, h, (s.isOrientationPreserving_iff_of_collar hval).1 h, hval⟩
  obtain ⟨rS, hrS⟩ := exists_surfaceReflection g
  have hval' : ∀ q : Surface g × openUnitInterval, a₀ < q.2 →
      ((r.trans e₀) (StandardCollar.collar g q) : SphereThree) =
        s.bicollar ((rS.trans φ₀) q.1, -2 * (1 - (q.2 : ℝ))) := fun q hq => by
    show (e₀ (r (StandardCollar.collar g q)) : SphereThree) = _
    rw [show r (StandardCollar.collar g q) = StandardCollar.collar g (rS q.1, q.2) from
      Subtype.ext ((hr _).trans (hrS q))]
    exact hval (rS q.1, q.2) hq
  exact ⟨_, _, a₀, h, (s.isOrientationPreserving_iff_of_collar hval').1 h, hval'⟩

end WRT.HeegaardSplitting

end

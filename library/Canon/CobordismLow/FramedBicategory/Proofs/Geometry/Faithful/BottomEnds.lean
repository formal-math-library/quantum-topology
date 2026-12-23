import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.EndCapping
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.CylinderEnd
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Ends

/-!
# The ends of a surface going up from circles to nothing

The surface of a 2-bordism from closed curves to a bordism without points is the cylinder on the
curves below some height and compact above every height. Bands going down the cylinders on
parametrised circles cap it.

## Main results

* `CobordismLow.exists_endCapping_of_circles`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε]
  {X Y : BordismPoints ε} {P Q : MooreBordism X Y}

/-- A parametrised circle times an exponential height has bijective differential. -/
theorem bijective_mfderiv_curve_expHeight
    (γ : SimpleClosedCurve (𝓡 1) P.toSubmanifold.Space) (a : ℝ) (q : ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ))
      (fun q : ℝ × ℝ => ((γ.toFun q.1, a - Real.exp (q.2 - 1)) : P.toSubmanifold.Space × ℝ))
      q) := by
  have hval : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ))
      (fun q : ℝ × ℝ => ((γ.toFun q.1, a - Real.exp (q.2 - 1)) : P.toSubmanifold.Space × ℝ))
      q v = ((v.1 • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ.toFun q.1 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 1)), -(Real.exp (q.2 - 1) * v.2)) := fun v => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (γ.toFun ∘ Prod.fst) q
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ.toFun q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
      (γ.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        (hasFDerivAt_fst.hasMFDerivAt)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : ℝ × ℝ => a - Real.exp (q.2 - 1)) q
        (-(Real.exp (q.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      (((hasFDerivAt_snd (p := q)).sub_const 1).exp.const_sub a).hasMFDerivAt
    refine (DFunLike.congr_fun (h1.prodMk h2).mfderiv v).trans ?_
    change ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ.toFun q.1 v.1 : EuclideanSpace ℝ (Fin 1)),
      -(Real.exp (q.2 - 1) • v.2)) = _
    refine Prod.ext ?_ rfl
    exact (congrArg _ (mul_one v.1).symm).trans
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ.toFun q.1).map_smul v.1 (1 : ℝ))
  have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ.toFun q.1 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 :=
    γ.immersion _
  set D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ))
      (fun q : ℝ × ℝ => ((γ.toFun q.1, a - Real.exp (q.2 - 1)) : P.toSubmanifold.Space × ℝ))
      q).toLinearMap
  have hi : Injective D := (injective_iff_map_eq_zero D).2 fun v hv0 => by
    have h := (hval v).symm.trans hv0
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Prod.ext ((smul_eq_zero.1 h1).resolve_right hv) ?_
    simpa [Real.exp_ne_zero] using h2
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
    (by simp)).1 hi⟩

/-- The surface is compact above bands which go down its lower cylinder on covering circles. -/
theorem isCompact_compl_iUnion_bands (T : TwoBordism P Q) (hX : X.toSubmanifold.carrier = ∅)
    (hY : Y.toSubmanifold.carrier = ∅) (hQ : Q.toSubmanifold.carrier = ∅) {ι : Type}
    (γ : ι → SimpleClosedCurve (𝓡 1) P.toSubmanifold.Space)
    (hcover : ⋃ l, (γ l).range = univ) {a : ℝ}
    (ha : AgreeOn (Iio a ×ˢ univ) T.toSubmanifold P.toSubmanifold.cylinder)
    {c : ι → ℝ × ℝ → T.toSubmanifold.Space}
    (hincl : ∀ l q, T.toSubmanifold.incl (c l q) =
      (a - Real.exp (q.2 - 1), P.toSubmanifold.incl ((γ l).toFun q.1)))
    (hopen : IsOpen (⋃ l, c l '' {x | 0 < x.2})) :
    IsCompact (⋃ l, c l '' {x | 0 < x.2})ᶜ := by
  obtain ⟨b, hb⟩ := T.exists_top
  have hK : IsCompact (T.toSubmanifold.carrier ∩ heightSlab (a - 1) (max (b + 1) (a - 1))) := by
    obtain ⟨δ, -, hl⟩ := T.exists_left
    obtain ⟨R, hr⟩ := T.exists_right
    convert T.isCompact_inter _ (isCompact_Icc.prod (isCompact_Icc (a := δ) (b := R))) using 1
    ext q
    refine ⟨fun ⟨hq, hab⟩ ↦ ⟨hq, hab, le_of_not_gt fun h ↦ ?_, le_of_not_gt fun h ↦ ?_⟩,
      fun ⟨hq, h⟩ ↦ ⟨hq, h.1⟩⟩
    · exact hX.le ((hl q ⟨trivial, h, trivial⟩).1.1 hq).2.2
    · exact hY.le ((hr q ⟨trivial, h, trivial⟩).1.1 hq).2.2
  have hK' : IsCompact (T.toSubmanifold.incl ⁻¹'
      (T.toSubmanifold.carrier ∩ heightSlab (a - 1) (max (b + 1) (a - 1)))) :=
    T.toSubmanifold.isEmbedding_incl.toIsInducing.isCompact_preimage' hK
      (by rw [T.toSubmanifold.range_incl]; exact inter_subset_left)
  refine hK'.of_isClosed_subset hopen.isClosed_compl fun x hx => ?_
  refine ⟨T.toSubmanifold.incl_mem x, le_of_not_gt fun hlt => ?_, le_of_not_gt fun hgt => ?_⟩
  · have hxa : (T.toSubmanifold.incl x).1 < a := by linarith
    have hP := ((ha _ ⟨hxa, trivial⟩).1.1 (T.toSubmanifold.incl_mem x)).2
    obtain ⟨y, hy⟩ := (P.toSubmanifold.range_incl).ge hP
    obtain ⟨l, t, rfl⟩ := mem_iUnion.1 (hcover.ge (mem_univ y))
    refine hx (mem_iUnion.2 ⟨l, (t, Real.log (a - (T.toSubmanifold.incl x).1) + 1),
      show 0 < Real.log (a - (T.toSubmanifold.incl x).1) + 1 by
        linarith [Real.log_pos (show 1 < a - (T.toSubmanifold.incl x).1 by linarith)],
      T.toSubmanifold.isEmbedding_incl.injective ?_⟩)
    rw [hincl]
    exact Prod.ext (by simp [Real.exp_log (show 0 < a - (T.toSubmanifold.incl x).1 by linarith)])
      hy
  · have hxb : b < (T.toSubmanifold.incl x).1 := by
      linarith [le_max_left (b + 1) (a - 1)]
    exact hQ.le ((hb _ ⟨hxb, trivial⟩).1.1 (T.toSubmanifold.incl_mem x)).2

/-- A surface from finitely many parametrised circles to nothing has a capping in whose discs the
angle is the parameter of the circles and the distance from the centre falls with the height. -/
theorem exists_endCapping_of_circles (T : TwoBordism P Q) (hX : X.toSubmanifold.carrier = ∅)
    (hY : Y.toSubmanifold.carrier = ∅) (hQ : Q.toSubmanifold.carrier = ∅)
    (o : ManifoldOrientation (𝓡 2) T.toSubmanifold.Space) {ι : Type} [Finite ι]
    (γ : ι → SimpleClosedCurve (𝓡 1) P.toSubmanifold.Space)
    (hd : Pairwise (Disjoint on fun l => (γ l).range)) (hcover : ⋃ l, (γ l).range = univ)
    {a : ℝ} (ha : AgreeOn (Iio a ×ˢ univ) T.toSubmanifold P.toSubmanifold.cylinder) :
    ∃ C : EndCapping T.toSubmanifold.Space ι,
      IsOrientationPreserving o C.surface.orientation C.incl ∧
      ∀ l r t, 0 < r → ∃ x, T.toSubmanifold.incl x =
          (a - Real.exp (capHeight r - 1), P.toSubmanifold.incl ((γ l).toFun t)) ∧
        C.disc l (turnPolar (t, r)) = C.incl x := by
  let s₀ : Iio a := ⟨a - 1, show a - 1 < a by linarith⟩
  have hh : ∀ s, a - Real.exp s ∈ Iio a := fun s =>
    show a - Real.exp s < a by linarith [Real.exp_pos s]
  let c : ι → ℝ × ℝ → T.toSubmanifold.Space := fun l q =>
    endPoint ha s₀ ((γ l).toFun q.1, a - Real.exp (q.2 - 1))
  have hincl : ∀ l q, T.toSubmanifold.incl (c l q) =
      (a - Real.exp (q.2 - 1), P.toSubmanifold.incl ((γ l).toFun q.1)) := fun l q =>
    incl_endPoint ha s₀ (p := ((γ l).toFun q.1, _)) (hh _)
  have hinj : ∀ l l' p q, c l p = c l' q →
      p.2 = q.2 ∧ (γ l).toFun p.1 = (γ l').toFun q.1 := fun l l' p q h => by
    have h' := congrArg T.toSubmanifold.incl h
    rw [hincl, hincl, Prod.ext_iff] at h'
    obtain ⟨h1, h2⟩ := h'
    refine ⟨sub_left_injective (b := (1 : ℝ)) (Real.exp_injective ?_),
        P.toSubmanifold.isEmbedding_incl.injective h2⟩
    have h1' : a - Real.exp (p.2 - 1) = a - Real.exp (q.2 - 1) := h1
    linarith
  have hband : ∀ l, IsAnnularBand (𝓡 2) (c l) := fun l => by
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) ∞
        fun q : ℝ × ℝ => (((γ l).toFun q.1, a - Real.exp (q.2 - 1)) : P.toSubmanifold.Space × ℝ) :=
      ((γ l).contMDiff_toFun.comp contDiff_fst.contMDiff).prodMk
        (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_snd.sub contDiff_const))).contMDiff
    have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (c l) := fun q =>
      (contMDiffAt_endPoint ha s₀ isOpen_Iio (p := ((γ l).toFun q.1, a - Real.exp (q.2 - 1)))
        (hh _)).comp q (hsm q)
    refine ⟨hc, fun x s => ?_, fun p q h => ?_, fun q => ?_⟩
    · change endPoint ha s₀ ((γ l).toFun (x + 1), _) = _
      rw [(γ l).periodic x]
    · exact ⟨(hinj l l p q h).1, (γ l).injective_mod _ _ (hinj l l p q h).2⟩
    · have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (c l) q =
          (mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (endPoint ha s₀)
            ((γ l).toFun q.1, a - Real.exp (q.2 - 1))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ))
            (fun q : ℝ × ℝ => (((γ l).toFun q.1, a - Real.exp (q.2 - 1)) : P.toSubmanifold.Space ×
                ℝ))
            q) :=
        mfderiv_comp q ((contMDiffAt_endPoint ha s₀ isOpen_Iio
          (p := ((γ l).toFun q.1, a - Real.exp (q.2 - 1))) (hh _)).mdifferentiableAt (by simp))
          (hsm.mdifferentiableAt (by simp))
      rw [hd]
      refine ((isLocalDiffeomorphAt_endPoint ha s₀ isOpen_Iio (p := ((γ l).toFun q.1,
        a - Real.exp (q.2 - 1))) (hh _)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (bijective_mfderiv_curve_expHeight (γ l) a q)
  have hdd : Pairwise (Disjoint on fun l => range (c l)) := fun l l' hll => disjoint_left.2 (by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (hd hll) ⟨p.1, rfl⟩ ⟨q.1, (hinj l' l q p hq).2⟩)
  have himage : ∀ l (A : ℝ), c l '' {x | A ≤ x.2} = T.toSubmanifold.incl ⁻¹'
      (Iic (a - Real.exp (A - 1)) ×ˢ (P.toSubmanifold.incl '' (γ l).range)) := fun l A => by
    ext x
    constructor
    · rintro ⟨q, (hq : A ≤ q.2), rfl⟩
      rw [mem_preimage, hincl]
      exact ⟨show a - Real.exp (q.2 - 1) ≤ a - Real.exp (A - 1) by gcongr, _, ⟨q.1, rfl⟩, rfl⟩
    · rintro ⟨hx1, _, ⟨t, rfl⟩, hx2⟩
      have hx1' : (T.toSubmanifold.incl x).1 ≤ a - Real.exp (A - 1) := hx1
      have hpos : 0 < a - (T.toSubmanifold.incl x).1 := by linarith [Real.exp_pos (A - 1)]
      refine ⟨(t, Real.log (a - (T.toSubmanifold.incl x).1) + 1),
        sub_le_iff_le_add.1 ((Real.le_log_iff_exp_le hpos).2 (by linarith)),
        T.toSubmanifold.isEmbedding_incl.injective ?_⟩
      rw [hincl]
      exact Prod.ext (by simp [Real.exp_log hpos]) hx2
  have hclosed : ∀ l A, IsClosed (c l '' {x | A ≤ x.2}) := fun l A => by
    rw [himage]
    have hγc : IsCompact (γ l).range := by
      change IsCompact (range (γ l).toFun)
      rw [← (γ l).periodic.image_Icc zero_lt_one 0]
      exact isCompact_Icc.image (γ l).contMDiff_toFun.continuous
    exact (isClosed_Iic.prod (hγc.image
      P.toSubmanifold.isEmbedding_incl.continuous).isClosed).preimage
        T.toSubmanifold.isEmbedding_incl.continuous
  have hopen : IsOpen (⋃ l, c l '' {x | 0 < x.2}) := isOpen_iUnion fun l =>
    (isLocalDiffeomorph_of_bijective_mfderiv (hband l).contMDiff
      (hband l).bijective_mfderiv).isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  obtain ⟨C, hCo, hC⟩ := exists_endCapping o hband hdd hclosed
    (isCompact_compl_iUnion_bands T hX hY hQ γ hcover ha hincl hopen)
  exact ⟨C, hCo, fun l r t hr => ⟨c l (t, capHeight r), hincl l _, hC l r t hr⟩⟩

end CobordismLow

end

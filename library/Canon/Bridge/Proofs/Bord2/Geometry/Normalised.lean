/-
Moore bordisms and their 2-bordisms carried into the unit interval and the unit square.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Reparametrisation
import Canon.Other.Proofs.TQFT.Extended.TwoBordism

/-!
# Normalised Moore bordisms

A normaliser carries a Moore bordism to one of length `1`, whose part over `[0, 1]` is the
compactification of the whole bordism; the product of two normalisers does the same for
2-bordisms and the unit square.  The results do not depend on the normalisers.

## Main definitions

* `Bridge.Bord2.normalise M`: the Moore bordism of length `1`.
* `Bridge.Bord2.IsBoxed S R`: `S` is cylindrical outside the box of size `R`.
* `Bridge.Bord2.normaliseSurface S`: the 2-bordism between the normalised bordisms.

## Main results

* `Bridge.Bord2.normalise_eq`, `normaliseSurface_eq`: independence of the normalisers.
* `Canon.SignedSubmanifold.cylinder_transport`: products of increasing diffeomorphisms of the line
  with diffeomorphisms carry cylinders to cylinders.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}

/-- The transport along the identity changes nothing. -/
theorem transport_refl (M : SignedSubmanifold ε d V) (h : ContDiff ℝ ∞ (Homeomorph.refl V))
    (h' : ContDiff ℝ ∞ (Homeomorph.refl V).symm) : M.transport (Homeomorph.refl V) h h' = M := by
  refine eq_of_agreeOn_univ fun q _ => ⟨?_, fun v a => ?_⟩
  · rw [mem_transport]
    rfl
  · rw [hasSign_transport]
    have : fderiv ℝ (Homeomorph.refl V).symm q = ContinuousLinearMap.id ℝ V :=
      (hasFDerivAt_id q).fderiv
    rw [this]
    rfl

/-- The product of an increasing diffeomorphism of the line with a diffeomorphism carries the
cylinder on a signed submanifold to the cylinder on its image. -/
theorem cylinder_transport (M : SignedSubmanifold ε d V) (e : ℝ ≃ₜ ℝ) (g : V ≃ₜ V')
    (he : ∀ t, 0 < deriv e.symm t) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g.symm)
    (heg : ContDiff ℝ ∞ (e.prodCongr g)) (heg' : ContDiff ℝ ∞ (e.prodCongr g).symm) :
    M.cylinder.transport (e.prodCongr g) heg heg' = (M.transport g hg hg').cylinder := by
  refine eq_of_agreeOn_univ (agreeOn_of_hasSign isOpen_univ (fun q _ => ?_) fun q _ hq => ?_)
  · rw [mem_transport]
    exact ⟨fun h => ⟨trivial, (mem_transport _ _ _ _ _).2 h.2⟩,
      fun h => ⟨trivial, (mem_transport _ _ _ _ _).1 h.2⟩⟩
  · rw [mem_transport] at hq
    obtain ⟨v, a, hv⟩ := (M.transport g hg hg').exists_hasSign
      ((mem_transport g hg hg' M q.2).2 hq.2)
    refine ⟨cylinderFrame v, a, ?_, hasSign_cylinderFrame _ hv q.1⟩
    have hv' := hv
    rw [hasSign_transport] at hv'
    rw [hasSign_transport]
    have he' : DifferentiableAt ℝ e.symm q.1 :=
      differentiableAt_of_deriv_ne_zero (he q.1).ne'
    have hd : HasFDerivAt (e.prodCongr g).symm ((fderiv ℝ e.symm q.1).prodMap
        (fderiv ℝ g.symm q.2)) q :=
      he'.hasFDerivAt.prodMap q (hg'.differentiable (by simp) q.2).hasFDerivAt
    set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of (Fin.cons (Fin.cons (deriv e.symm q.1) 0)
        fun i => Fin.cons 0 ((1 : Matrix (Fin d) (Fin d) ℝ) i))
    have hAw : fderiv ℝ (e.prodCongr g).symm q ∘ cylinderFrame v =
        frameComb A (cylinderFrame (fderiv ℝ g.symm q.2 ∘ v)) := by
      rw [hd.fderiv]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;>
        simp [A, cylinderFrame, frameComb, Fin.sum_univ_succ, Matrix.one_apply, ite_smul]
    have hA : 0 < A.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have h1 : (Matrix.of fun i j => (1 : Matrix (Fin d) (Fin d) ℝ) i j) = 1 := rfl
      simpa [A, Matrix.submatrix, h1] using he q.1
    rw [hAw]
    exact M.cylinder.hasSign_of_det_pos (M.hasSign_cylinderFrame hv' _) hA

end Canon.SignedSubmanifold

namespace Bridge.Bord2

open Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- The diffeomorphism of `ℝ × V` which applies a normaliser to the line. -/
def IsNormaliser.lineMap {r : ℝ} {E : ℝ → ℝ} (h : IsNormaliser r E) (V : Type*)
    [TopologicalSpace V] : ℝ × V ≃ₜ ℝ × V :=
  h.homeo.prodCongr (Homeomorph.refl V)

/-- The diffeomorphism of `ℝ × (ℝ × V)` which applies a normaliser to height and time. -/
def IsNormaliser.squareMap {r : ℝ} {E : ℝ → ℝ} (h : IsNormaliser r E) (V : Type*)
    [TopologicalSpace V] : ℝ × (ℝ × V) ≃ₜ ℝ × (ℝ × V) :=
  h.homeo.prodCongr (h.lineMap V)

namespace IsNormaliser

variable {r r' : ℝ} {E F : ℝ → ℝ} (hE : IsNormaliser r E) (hF : IsNormaliser r' F)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

include hE

/-- The inverse of a normaliser has positive derivative. -/
theorem deriv_homeo_symm_pos (t : ℝ) : 0 < deriv hE.homeo.symm t := by
  rw [homeo, MonotoneInterpolation.homeomorph_symm_eq_invFun]
  exact MonotoneInterpolation.deriv_invFun_pos hE.contDiff hE.deriv_pos (hE.surjective t)

/-- The map of the line of a normaliser is smooth. -/
theorem contDiff_lineMap : ContDiff ℝ ∞ (hE.lineMap V) :=
  hE.contDiff_homeo.prodMap contDiff_id

/-- The inverse of the map of the line of a normaliser is smooth. -/
theorem contDiff_lineMap_symm : ContDiff ℝ ∞ (hE.lineMap V).symm :=
  hE.contDiff_homeo_symm.prodMap contDiff_id

/-- The map of the square of a normaliser is smooth. -/
theorem contDiff_squareMap : ContDiff ℝ ∞ (hE.squareMap V) :=
  hE.contDiff_homeo.prodMap hE.contDiff_lineMap

/-- The inverse of the map of the square of a normaliser is smooth. -/
theorem contDiff_squareMap_symm : ContDiff ℝ ∞ (hE.squareMap V).symm :=
  hE.contDiff_homeo_symm.prodMap hE.contDiff_lineMap_symm

/-- The inverse of a normaliser is below a time in the range exactly below its sigmoid. -/
theorem symm_lt_iff {s τ : ℝ} (hs : s ∈ Icc (-r) r) :
    hE.homeo.symm τ < s ↔ τ < Real.sigmoid s := by
  conv_rhs => rw [← hE.homeo.apply_symm_apply τ, homeo_apply, ← hE.eq_sigmoid s hs]
  exact hE.strictMono.lt_iff_lt.symm

/-- The inverse of a normaliser is above a time in the range exactly above its sigmoid. -/
theorem lt_symm_iff {s τ : ℝ} (hs : s ∈ Icc (-r) r) :
    s < hE.homeo.symm τ ↔ Real.sigmoid s < τ := by
  conv_rhs => rw [← hE.homeo.apply_symm_apply τ, homeo_apply, ← hE.eq_sigmoid s hs]
  exact hE.strictMono.lt_iff_lt.symm

include hF

/-- Two normalisers have the same inverse on the sigmoids of their common range. -/
theorem symm_eq_symm {τ s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-r) r) (h₁ : s₁ ∈ Icc (-r) r)
    (h₀' : s₀ ∈ Icc (-r') r') (h₁' : s₁ ∈ Icc (-r') r')
    (hτ : τ ∈ Ioo (Real.sigmoid s₀) (Real.sigmoid s₁)) :
    hE.homeo.symm τ = hF.homeo.symm τ := by
  have h2 := (hE.lt_symm_iff h₀).2 hτ.1
  have h3 := (hE.symm_lt_iff h₁).2 hτ.2
  rw [eq_comm, hF.homeo.symm_apply_eq, hF.homeo_apply,
    hF.eq_sigmoid _ ⟨h₀'.1.trans h2.le, h3.le.trans h₁'.2⟩,
    ← hE.eq_sigmoid _ ⟨h₀.1.trans h2.le, h3.le.trans h₁.2⟩, ← hE.homeo_apply,
    Homeomorph.apply_symm_apply]

omit hF

/-- A normaliser fixes cylinders. -/
theorem transport_cylinder {d : ℕ} (Q : SignedSubmanifold ε d V) :
    Q.cylinder.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm =
      Q.cylinder :=
  (Q.cylinder_transport _ _ hE.deriv_homeo_symm_pos contDiff_id contDiff_id _ _).trans
    (congrArg SignedSubmanifold.cylinder (Q.transport_refl _ _))

/-- A normaliser carries the cylinder on a curve to the cylinder on its image. -/
theorem transport_squareMap_cylinder {d : ℕ} (Q : SignedSubmanifold ε d (ℝ × V)) :
    Q.cylinder.transport (hE.squareMap V) hE.contDiff_squareMap hE.contDiff_squareMap_symm =
      (Q.transport (hE.lineMap V) hE.contDiff_lineMap hE.contDiff_lineMap_symm).cylinder :=
  Q.cylinder_transport _ _ hE.deriv_homeo_symm_pos _ _ _ _

/-- A normaliser fixes double cylinders on point sets. -/
theorem transport_sheet (Q : BordismPoints ε) :
    Q.sheet.transport (hE.squareMap _) hE.contDiff_squareMap hE.contDiff_squareMap_symm =
      Q.sheet :=
  (Q.toSubmanifold.cylinder.cylinder_transport _ _ hE.deriv_homeo_symm_pos hE.contDiff_lineMap
    hE.contDiff_lineMap_symm _ _).trans
      (congrArg SignedSubmanifold.cylinder (hE.transport_cylinder Q.toSubmanifold))

/-- Normalised, a Moore bordism is the cylinder on its source near `0` and on its target
near `1`. -/
theorem exists_collar (M : MooreBordism X Y) (hr : M.length + 1 ≤ r) : ∃ δ > 0, δ ≤ 1 / 4 ∧
    SignedSubmanifold.AgreeOn (Iio δ ×ˢ univ)
      (M.toSubmanifold.transport (hE.lineMap _) hE.contDiff_lineMap hE.contDiff_lineMap_symm)
      X.toSubmanifold.cylinder ∧
    SignedSubmanifold.AgreeOn (Ioi (1 - δ) ×ˢ univ)
      (M.toSubmanifold.transport (hE.lineMap _) hE.contDiff_lineMap hE.contDiff_lineMap_symm)
      Y.toSubmanifold.cylinder := by
  obtain ⟨δ₀, hδ₀, hX, hY⟩ := M.exists_collar
  have hL := M.length_nonneg
  set δ₁ := min δ₀ 1
  have h₁ : 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ δ₁ ≤ 1 := ⟨lt_min hδ₀ one_pos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨min (1 / 4) (min (Real.sigmoid δ₁) (1 - Real.sigmoid (M.length - δ₁))),
    lt_min (by norm_num) (lt_min (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))),
    min_le_left _ _, ?_, ?_⟩
  · have h := (hX.transport (hE.lineMap BordismAmbient) hE.contDiff_lineMap
      hE.contDiff_lineMap_symm)
    rw [hE.transport_cylinder] at h
    refine h.mono fun q hq => ⟨?_, trivial⟩
    exact ((hE.symm_lt_iff ⟨by linarith, by linarith⟩).2
      ((mem_Iio.1 hq.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans_le h₁.2.1
  · have h := (hY.transport (hE.lineMap BordismAmbient) hE.contDiff_lineMap
      hE.contDiff_lineMap_symm)
    rw [hE.transport_cylinder] at h
    refine h.mono fun q hq => ⟨?_, trivial⟩
    refine lt_of_le_of_lt (b := M.length - δ₁) (by linarith) ((hE.lt_symm_iff
      ⟨by linarith, by linarith⟩).2 ?_)
    linarith [mem_Ioi.1 hq.1, (min_le_right (1 / 4) (min (Real.sigmoid δ₁)
      (1 - Real.sigmoid (M.length - δ₁)))).trans (min_le_right _ _)]

include hF

/-- Normalisations of a Moore bordism by two normalisers agree. -/
theorem transport_eq (M : MooreBordism X Y) (hr : M.length + 1 ≤ r) (hr' : M.length + 1 ≤ r') :
    M.toSubmanifold.transport (hE.lineMap _) hE.contDiff_lineMap hE.contDiff_lineMap_symm =
      M.toSubmanifold.transport (hF.lineMap _) hF.contDiff_lineMap hF.contDiff_lineMap_symm := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  have hL := M.length_nonneg
  set δ₁ := min δ 1
  have hδ₁ : 0 < δ₁ ∧ δ₁ ≤ δ ∧ δ₁ ≤ 1 := ⟨lt_min hδ one_pos, min_le_left _ _, min_le_right _ _⟩
  refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
  rcases lt_or_ge q.1 (Real.sigmoid δ₁) with h | h
  · refine (hX.transport (hE.lineMap BordismAmbient) hE.contDiff_lineMap hE.contDiff_lineMap_symm
      |>.mono (U' := {z : ℝ × BordismAmbient | z.1 < Real.sigmoid δ₁}) ?_).trans ?_ q (show q.1 < _ from h)
    · exact fun z hz => ⟨((hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 hz).trans_le hδ₁.2.1,
        trivial⟩
    · rw [hE.transport_cylinder, ← hF.transport_cylinder]
      exact (hX.transport (hF.lineMap BordismAmbient) hF.contDiff_lineMap
        hF.contDiff_lineMap_symm |>.mono fun z hz =>
          ⟨((hF.symm_lt_iff ⟨by linarith, by linarith⟩).2 hz).trans_le hδ₁.2.1, trivial⟩).symm
  rcases lt_or_ge q.1 (Real.sigmoid (M.length + 1 / 2)) with h' | h'
  · refine SignedSubmanifold.agreeOn_transport_congr _ _ _ _ _ _ _
      (isOpen_Ioo.prod isOpen_univ) (U := Ioo (Real.sigmoid 0) (Real.sigmoid (M.length + 1 / 2))
        ×ˢ univ) (fun z hz => ?_) q ⟨⟨(Real.sigmoid_strictMono hδ₁.1).trans_le h, h'⟩, trivial⟩
    exact Prod.ext (hE.symm_eq_symm hF (s₀ := 0) (s₁ := M.length + 1 / 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hz.1) rfl
  · have hlt : Real.sigmoid M.length < q.1 :=
      (Real.sigmoid_strictMono (show M.length < M.length + 1 / 2 by linarith)).trans_le h'
    refine (hY.transport (hE.lineMap BordismAmbient) hE.contDiff_lineMap hE.contDiff_lineMap_symm
      |>.mono (U' := {z : ℝ × BordismAmbient | Real.sigmoid M.length < z.1}) ?_).trans ?_ q
        (show Real.sigmoid M.length < q.1 from hlt)
    · exact fun z hz => ⟨lt_trans (show M.length - δ < M.length by linarith)
        ((hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hz), trivial⟩
    · rw [hE.transport_cylinder, ← hF.transport_cylinder]
      exact (hY.transport (hF.lineMap BordismAmbient) hF.contDiff_lineMap
        hF.contDiff_lineMap_symm |>.mono fun z hz =>
          ⟨lt_trans (show M.length - δ < M.length by linarith)
            ((hF.lt_symm_iff ⟨by linarith, by linarith⟩).2 hz), trivial⟩).symm

end IsNormaliser

/-- A Moore bordism carried into the unit interval: a Moore bordism of length `1`. -/
def normalise (M : MooreBordism X Y) : MooreBordism X Y where
  length := 1
  toSubmanifold :=
    M.toSubmanifold.transport ((exists_isNormaliser (M.length + 1)).choose_spec.lineMap _)
      (IsNormaliser.contDiff_lineMap _) (IsNormaliser.contDiff_lineMap_symm _)
  length_nonneg := zero_le_one
  isCompact_slab := by
    set h := (exists_isNormaliser (M.length + 1)).choose_spec
    have he : (M.toSubmanifold.transport (h.lineMap _) h.contDiff_lineMap
        h.contDiff_lineMap_symm).carrier ∩ Icc 0 1 ×ˢ univ = h.lineMap BordismAmbient ''
          (M.toSubmanifold.carrier ∩
            Icc (h.homeo.symm 0) (h.homeo.symm 1) ×ˢ univ) := by
      rw [Homeomorph.image_eq_preimage_symm]
      ext q
      simp only [mem_inter_iff, SignedSubmanifold.mem_transport, mem_preimage, mem_prod, mem_Icc,
        mem_univ, and_true]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · exact (strictMono_of_deriv_pos h.deriv_homeo_symm_pos).le_iff_le.symm
      · exact (strictMono_of_deriv_pos h.deriv_homeo_symm_pos).le_iff_le.symm
    rw [he]
    exact (M.isCompact_inter _ _).image (h.lineMap BordismAmbient).continuous
  exists_collar := by
    obtain ⟨δ, hδ, -, h₀, h₁⟩ :=
      (exists_isNormaliser (M.length + 1)).choose_spec.exists_collar M le_rfl
    exact ⟨δ, hδ, h₀, h₁⟩

/-- The normalised bordism does not depend on the normaliser. -/
theorem normalise_eq (M : MooreBordism X Y) {r : ℝ} {E : ℝ → ℝ} (h : IsNormaliser r E)
    (hr : M.length + 1 ≤ r) :
    (normalise M).toSubmanifold =
      M.toSubmanifold.transport (h.lineMap _) h.contDiff_lineMap h.contDiff_lineMap_symm :=
  (exists_isNormaliser (M.length + 1)).choose_spec.transport_eq h M le_rfl hr

/-- `S` is cylindrical outside the box of size `R`, which exceeds the two lengths. -/
structure IsBoxed {M N : MooreBordism X Y} (S : Canon.TwoBordism M N) (R : ℝ) : Prop where
  length_left : M.length + 1 ≤ R
  length_right : N.length + 1 ≤ R
  bottom : SignedSubmanifold.AgreeOn (Iio (-R) ×ˢ univ) S.toSubmanifold M.toSubmanifold.cylinder
  top : SignedSubmanifold.AgreeOn (Ioi R ×ˢ univ) S.toSubmanifold N.toSubmanifold.cylinder
  right : SignedSubmanifold.AgreeOn (univ ×ˢ (Ioi R ×ˢ univ)) S.toSubmanifold Y.sheet

namespace IsBoxed

variable {M N : MooreBordism X Y} {S : Canon.TwoBordism M N} {R : ℝ}

/-- A larger box is one too. -/
theorem mono (h : IsBoxed S R) {R' : ℝ} (hR : R ≤ R') : IsBoxed S R' :=
  ⟨h.length_left.trans hR, h.length_right.trans hR,
    h.bottom.mono fun q hq => ⟨show q.1 < -R by linarith [mem_Iio.1 hq.1], trivial⟩,
    h.top.mono fun q hq => ⟨show R < q.1 by linarith [mem_Ioi.1 hq.1], trivial⟩,
    h.right.mono fun q hq =>
      ⟨trivial, show R < q.2.1 by linarith [mem_Ioi.1 hq.2.1], trivial⟩⟩

/-- The size of a box is positive. -/
theorem one_le (h : IsBoxed S R) : 1 ≤ R := by
  linarith [h.length_left, M.length_nonneg]

end IsBoxed

/-- Every 2-bordism has a box. -/
theorem exists_isBoxed {M N : MooreBordism X Y} (S : Canon.TwoBordism M N) :
    ∃ R, IsBoxed S R := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨c, hc⟩ := S.exists_right
  refine ⟨max (max (-a) b) (max c (max (M.length + 1) (N.length + 1))),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    ha.mono fun q hq => ⟨?_, trivial⟩, hb.mono fun q hq => ⟨?_, trivial⟩,
    hc.mono fun q hq => ⟨trivial, ?_, trivial⟩⟩
  · simp only [mem_Iio] at hq ⊢
    have := hq.1
    simp only [mem_Iio] at this
    linarith [(le_max_left (-a) b).trans (le_max_left _ (max c (max (M.length + 1)
      (N.length + 1))))]
  · have := mem_Ioi.1 hq.1
    exact mem_Ioi.2 (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) this)
  · exact mem_Ioi.2 (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      (mem_Ioi.1 hq.2.1))

namespace IsNormaliser

variable {r r' : ℝ} {E F : ℝ → ℝ} (hE : IsNormaliser r E) (hF : IsNormaliser r' F)
  {M N : MooreBordism X Y} {S : Canon.TwoBordism M N} {R : ℝ}

include hE

/-- The image of a 2-bordism in the unit square, continued by cylinders. -/
def surface (S : Canon.TwoBordism M N) : SignedSubmanifold ε 2 SurfaceAmbient :=
  S.toSubmanifold.transport (hE.squareMap _) hE.contDiff_squareMap hE.contDiff_squareMap_symm

/-- Low down the image of a 2-bordism is the cylinder on the normalised source. -/
theorem surface_bottom (hS : IsBoxed S R) (hr : R + 1 ≤ r) :
    SignedSubmanifold.AgreeOn {q | q.1 < Real.sigmoid (-R)} (hE.surface S)
      (normalise M).toSubmanifold.cylinder := by
  have h := hS.bottom.transport (hE.squareMap BordismAmbient) hE.contDiff_squareMap
    hE.contDiff_squareMap_symm
  rw [hE.transport_squareMap_cylinder,
    ← normalise_eq M hE (by linarith [hS.length_left])] at h
  exact h.mono fun q hq =>
    ⟨(hE.symm_lt_iff ⟨by linarith, by linarith [hS.one_le]⟩).2 hq, trivial⟩

/-- High up the image of a 2-bordism is the cylinder on the normalised target. -/
theorem surface_top (hS : IsBoxed S R) (hr : R + 1 ≤ r) :
    SignedSubmanifold.AgreeOn {q | Real.sigmoid R < q.1} (hE.surface S)
      (normalise N).toSubmanifold.cylinder := by
  have h := hS.top.transport (hE.squareMap BordismAmbient) hE.contDiff_squareMap
    hE.contDiff_squareMap_symm
  rw [hE.transport_squareMap_cylinder,
    ← normalise_eq N hE (by linarith [hS.length_right])] at h
  exact h.mono fun q hq =>
    ⟨(hE.lt_symm_iff ⟨by linarith [hS.one_le], by linarith⟩).2 hq, trivial⟩

/-- Late the image of a 2-bordism is the double cylinder on the target object. -/
theorem surface_right (hS : IsBoxed S R) (hr : R + 1 ≤ r) :
    SignedSubmanifold.AgreeOn {q | Real.sigmoid R < q.2.1} (hE.surface S) Y.sheet := by
  have h := hS.right.transport (hE.squareMap BordismAmbient) hE.contDiff_squareMap
    hE.contDiff_squareMap_symm
  rw [hE.transport_sheet] at h
  exact h.mono fun q hq =>
    ⟨trivial, (hE.lt_symm_iff ⟨by linarith [hS.one_le], by linarith⟩).2 hq, trivial⟩

/-- Early the image of a 2-bordism is the double cylinder on the source object. -/
theorem surface_left {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (h : SignedSubmanifold.AgreeOn (univ ×ˢ (Iio δ ×ˢ univ)) S.toSubmanifold X.sheet) :
    SignedSubmanifold.AgreeOn {q | q.2.1 < Real.sigmoid δ} (hE.surface S) X.sheet := by
  have h' := h.transport (hE.squareMap BordismAmbient) hE.contDiff_squareMap
    hE.contDiff_squareMap_symm
  rw [hE.transport_sheet] at h'
  exact h'.mono fun q hq =>
    ⟨trivial, (hE.symm_lt_iff ⟨by linarith, hδr⟩).2 hq, trivial⟩

include hF

/-- The images of a 2-bordism under two normalisers agree. -/
theorem surface_eq (hS : IsBoxed S R) (hr : R + 1 ≤ r) (hr' : R + 1 ≤ r') :
    hE.surface S = hF.surface S := by
  obtain ⟨δ₀, hδ₀, hl₀⟩ := S.exists_left
  have hR := hS.one_le
  set δ := min δ₀ 1
  have hδ : 0 < δ ∧ δ ≤ 1 := ⟨lt_min hδ₀ one_pos, min_le_right _ _⟩
  have hl : SignedSubmanifold.AgreeOn (univ ×ˢ (Iio δ ×ˢ univ)) S.toSubmanifold X.sheet :=
    hl₀.mono fun q hq => ⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_left _ _), trivial⟩
  refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
  rcases lt_or_ge q.1 (Real.sigmoid (-R)) with h | h
  · exact ((hE.surface_bottom hS hr).trans (hF.surface_bottom hS hr').symm) q h
  rcases lt_or_ge (Real.sigmoid R) q.1 with h₁ | h₁
  · exact ((hE.surface_top hS hr).trans (hF.surface_top hS hr').symm) q h₁
  rcases lt_or_ge (Real.sigmoid R) q.2.1 with h₂ | h₂
  · exact ((hE.surface_right hS hr).trans (hF.surface_right hS hr').symm) q h₂
  rcases lt_or_ge q.2.1 (Real.sigmoid δ) with h₃ | h₃
  · exact ((hE.surface_left hδ.1 (by linarith) hl).trans
      (hF.surface_left hδ.1 (by linarith) hl).symm) q h₃
  have hlo : Real.sigmoid (-R - 1) < Real.sigmoid (-R) :=
    Real.sigmoid_strictMono (by linarith)
  have hhi : Real.sigmoid R < Real.sigmoid (R + 1) := Real.sigmoid_strictMono (by linarith)
  have hzero : Real.sigmoid (-R - 1) < Real.sigmoid δ :=
    Real.sigmoid_strictMono (by linarith [hδ.1])
  refine SignedSubmanifold.agreeOn_transport_congr _ _ _ _ _ _ _
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ))
    (U := Ioo (Real.sigmoid (-R - 1)) (Real.sigmoid (R + 1)) ×ˢ
      (Ioo (Real.sigmoid (-R - 1)) (Real.sigmoid (R + 1)) ×ˢ univ)) (fun z hz => ?_) q
    ⟨⟨hlo.trans_le h, h₁.trans_lt hhi⟩, ⟨hzero.trans_le h₃, h₂.trans_lt hhi⟩, trivial⟩
  have key : ∀ {τ}, τ ∈ Ioo (Real.sigmoid (-R - 1)) (Real.sigmoid (R + 1)) →
      hE.homeo.symm τ = hF.homeo.symm τ := fun hτ =>
    hE.symm_eq_symm hF ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hτ
  exact Prod.ext (key hz.1) (Prod.ext (key hz.2.1) rfl)

end IsNormaliser

/-- A 2-bordism carried into the unit square. -/
def normaliseSurface {M N : MooreBordism X Y} (S : Canon.TwoBordism M N) :
    Canon.TwoBordism (normalise M) (normalise N) where
  toSubmanifold :=
    (exists_isNormaliser ((exists_isBoxed S).choose + 1)).choose_spec.surface S
  isCompact_inter K hK := by
    set h := (exists_isNormaliser ((exists_isBoxed S).choose + 1)).choose_spec
    have he : (h.surface S).carrier ∩ heightTime ⁻¹' K = h.squareMap BordismAmbient ''
        (S.toSubmanifold.carrier ∩ heightTime ⁻¹'
          (Prod.map h.homeo.symm h.homeo.symm '' K)) := by
      rw [Homeomorph.image_eq_preimage_symm]
      ext q
      simp only [mem_inter_iff, IsNormaliser.surface, SignedSubmanifold.mem_transport,
        mem_preimage]
      refine and_congr_right fun _ => ⟨fun hq => ⟨_, hq, rfl⟩, ?_⟩
      rintro ⟨x, hx, hxq⟩
      have : x = heightTime q := (h.homeo.symm.injective.prodMap h.homeo.symm.injective) hxq
      rwa [← this]
    rw [he]
    exact (S.isCompact_inter _ (hK.image (by fun_prop))).image (h.squareMap _).continuous
  exists_bottom :=
    ⟨_, ((exists_isNormaliser _).choose_spec.surface_bottom (exists_isBoxed S).choose_spec
      le_rfl).mono fun _ hq => hq.1⟩
  exists_top :=
    ⟨_, ((exists_isNormaliser _).choose_spec.surface_top (exists_isBoxed S).choose_spec
      le_rfl).mono fun _ hq => hq.1⟩
  exists_left := by
    obtain ⟨δ, hδ, h⟩ := S.exists_left
    have h' : SignedSubmanifold.AgreeOn (univ ×ˢ (Iio (min δ 1) ×ˢ univ)) S.toSubmanifold
        X.sheet :=
      h.mono fun q hq => ⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_left _ _), trivial⟩
    exact ⟨_, Real.sigmoid_pos _, ((exists_isNormaliser _).choose_spec.surface_left
      (lt_min hδ one_pos) ((min_le_right _ _).trans
        (by linarith [(exists_isBoxed S).choose_spec.one_le])) h').mono fun _ hq => hq.2.1⟩
  exists_right :=
    ⟨_, ((exists_isNormaliser _).choose_spec.surface_right (exists_isBoxed S).choose_spec
      le_rfl).mono fun _ hq => hq.2.1⟩

/-- The normalised 2-bordism does not depend on the normaliser. -/
theorem normaliseSurface_eq {M N : MooreBordism X Y} {S : Canon.TwoBordism M N} {R r : ℝ}
    {E : ℝ → ℝ} (hS : IsBoxed S R) (h : IsNormaliser r E) (hr : R + 1 ≤ r) :
    (normaliseSurface S).toSubmanifold = h.surface S := by
  obtain ⟨F, hF⟩ := exists_isNormaliser (max (max R (exists_isBoxed S).choose) r + 1)
  calc (normaliseSurface S).toSubmanifold = hF.surface S :=
        (exists_isNormaliser _).choose_spec.surface_eq hF (exists_isBoxed S).choose_spec le_rfl
          (by linarith [le_max_right R (exists_isBoxed S).choose,
            le_max_left (max R (exists_isBoxed S).choose) r])
    _ = h.surface S := by
        refine (h.surface_eq hF hS hr ?_).symm
        linarith [le_max_left R (exists_isBoxed S).choose,
          le_max_left (max R (exists_isBoxed S).choose) r]

end Bridge.Bord2

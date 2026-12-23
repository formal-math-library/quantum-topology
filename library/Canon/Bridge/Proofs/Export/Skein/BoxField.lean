/-
A field along bands that are flat in a box, vertical in the middle of the box.
-/
import Canon.Bridge.Proofs.Export.Skein.BandReparam
import Canon.Bridge.Proofs.Skein.InverseField
import Canon.Export.Skein.BoxInsertion

/-!
# A vertical field along bands flat in a box

Bands that are flat in a box get a field along their cores, transverse to them, which is vertical
in the middle of the box and a positive normal far from it.  The same field serves for all bands
that are flat in the box and have the same set and the same cores outside its unit cube.

## Main results

* `Export.exists_box_field`: the field.
-/

open Set Function Filter Module Bundle
open scoped Manifold ContDiff Topology
open Canon.Skein (IsPositiveEmbedding vertical triple)
open Canon.Skein.BoxAlgebra (IsTransverseField coreSet flatPt)
open Skein.OtherBridge (coreVel coreWidth ballCut)

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The determinant of a linear map of the plane. -/
theorem det_prod_eq (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    A.det = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The image of a constant vector of space by the coordinates is smooth along a curve where the
curve is in their image. -/
theorem contMDiffAt_pushed_vector (hφ : IsPositiveEmbedding o φ) {γ : ℝ → M} {s : ℝ}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hs : γ s ∈ range φ) (v : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t => (⟨γ t,
      Canon.differential (𝓡 3) I φ (invFun φ (γ t)) v⟩ : TangentBundle I M)) s := by
  obtain ⟨p, hp⟩ := hs
  have hinv : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun t => invFun φ (γ t)) s :=
    ((hp ▸ Canon.contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv p) :
      ContMDiffAt I (𝓡 3) ∞ (invFun φ) (γ s))).comp s (hγ s)
  have hpt : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ (fun t => (⟨invFun φ (γ t), v⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) s := by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨hinv, by simpa using contMDiffAt_const⟩
  refine (((hφ.2.1.contMDiff_tangentMap (m := ∞) le_rfl).contMDiffAt).comp s
    hpt).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuous.continuousAt.eventually
    (hφ.1.isOpen_range.mem_nhds ⟨p, hp⟩)] with t ht
  exact Bundle.TotalSpace.ext (invFun_eq ht).symm (heq_of_eq rfl)

variable [T2Space M] {k : ℕ} {b : Fin k → ℝ × ℝ → M}

omit [T2Space M] in
/-- Where a band is flat in the coordinates, velocity, width and the vertical vector make a
positive frame. -/
theorem isPositiveFrame_of_isFlatInBox (hE : finrank ℝ E = 3) (hφ : IsPositiveEmbedding o φ)
    (hflat : IsFlatInBox φ b) {i : Fin k} {s : ℝ} (hs : b i (s, 0) ∈ range φ) :
    Canon.IsPositiveFrame (o.orient (b i (s, 0))) (triple hE (coreVel (I := I) b i s)
      (coreWidth (I := I) b i s)
      (Canon.differential (𝓡 3) I φ (invFun φ (b i (s, 0))) vertical : E)) := by
  obtain ⟨g, hg, hdet⟩ := hflat i s 0 (by simp) hs
  have hgd : DifferentiableAt ℝ g (s, 0) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h, det_prod_eq] at hdet
    simp at hdet
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => boxPlane (g q)
  have hf : DifferentiableAt ℝ f (s, 0) := by
    have h : Differentiable ℝ boxPlane := by
      refine differentiable_euclidean.2 fun l => ?_
      fin_cases l <;> simp [boxPlane]
    exact (h _).comp _ hgd
  have hpt : invFun φ (b i (s, 0)) = f (s, 0) := by
    rw [hg.self_of_nhds]
    exact leftInverse_invFun hφ.1.injective _
  have hev : b i =ᶠ[𝓝 (s, (0 : ℝ))] φ ∘ f := hg
  have hw : ∀ v, fderiv ℝ f (s, 0) v 0 = (fderiv ℝ g (s, 0) v).1 ∧
      fderiv ℝ f (s, 0) v 1 = (fderiv ℝ g (s, 0) v).2 ∧ fderiv ℝ f (s, 0) v 2 = 0 := fun v =>
    ⟨Skein.OtherBridge.fderiv_coord hf (k := 0)
      (G := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g (s, 0)))
      (by simp [f, boxPlane]; exact hasFDerivAt_fst.comp (s, (0 : ℝ)) hgd.hasFDerivAt) v,
    Skein.OtherBridge.fderiv_coord hf (k := 1)
      (G := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g (s, 0)))
      (by simp [f, boxPlane]; exact hasFDerivAt_snd.comp (s, (0 : ℝ)) hgd.hasFDerivAt) v,
    (Skein.OtherBridge.fderiv_coord hf (k := 2) (G := 0)
      (by simpa [f, boxPlane] using hasFDerivAt_const (0 : ℝ) ((s, 0) : ℝ × ℝ)) v).trans rfl⟩
  rw [show coreVel (I := I) b i s = _ from
      Skein.OtherBridge.mfderiv_of_eventuallyEq_space hφ.2.1 hev hf (1, 0),
    show coreWidth (I := I) b i s = _ from
      Skein.OtherBridge.mfderiv_of_eventuallyEq_space hφ.2.1 hev hf (0, 1), hpt,
    show b i (s, 0) = φ (f (s, 0)) from hev.self_of_nhds]
  refine Skein.OtherBridge.isPositiveFrame_differential hE hφ _ _ _ _ ?_
  obtain ⟨a0, a1, a2⟩ := hw (1, 0)
  obtain ⟨c0, c1, c2⟩ := hw (0, 1)
  rw [a0, a1, a2, c0, c1, c2]
  rw [det_prod_eq] at hdet
  simp [vertical]
  linarith

/-- **A field along flat bands.**  For bands flat in coordinates of space there is a field, smooth
along their cores and transverse to them, which is vertical on the cube of half-side `2` and on
the flat points of levels in `(-2, 2)`, and which serves for every family of bands flat there
with the same set and cores outside the unit cube, provided the cores of both at those levels
are in that cube. -/
theorem exists_box_field (hE : finrank ℝ E = 3) (hφ : IsPositiveEmbedding o φ)
    (hb : Skein.IsBandFamily I b) (hflat : IsFlatInBox φ b)
    (hnear : ∀ w : ℝ × ℝ, |w.2| < 2 → φ (flatPt w) ∈ coreSet b → |w.1| < 1) :
    ∃ W : M → E, (∀ w : ℝ × ℝ, |w.2| < 2 → W (φ (flatPt w)) =
        Canon.differential (𝓡 3) I φ (flatPt w) vertical) ∧
      ∀ {l : ℕ} (b' : Fin l → ℝ × ℝ → M), Skein.IsBandFamily I b' → IsFlatInBox φ b' →
        (∀ w : ℝ × ℝ, |w.2| < 2 → φ (flatPt w) ∈ coreSet b' → |w.1| < 1) →
        coreSet b' \ φ '' {q | ∀ a, |q a| ≤ 1} = coreSet b \ φ '' {q | ∀ a, |q a| ≤ 1} →
        Skein.bandSet b' \ φ '' {q | ∀ a, |q a| ≤ 1} =
          Skein.bandSet b \ φ '' {q | ∀ a, |q a| ≤ 1} →
        IsTransverseField I b' W := by
  classical
  obtain ⟨hband, -⟩ := Skein.OtherBridge.exists_isGermOf_of_isBandGerm hb.isBandGerm
  choose q hq hqper hqproj hqpos using fun i => Canon.Skein.exists_positive_normal hE o
    (hband.smooth i) (hband.periodic i) (hband.independent i)
  let Qi : Fin k → ℝ → E := fun i t => (q i t).2
  let core : Fin k × ℝ → M := fun p => b p.1 (p.2, 0)
  have hfac : FactorsThrough (fun p : Fin k × ℝ => Qi p.1 p.2) core := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨rfl, -, z, rfl⟩ := hb.2.2.2.1 i j s 0 t 0 (by simp) (by simp) h
    have := (hqper i).int_mul z s
    rw [mul_one] at this
    simp only [Qi]
    rw [this]
  let χ : M → ℝ := extend φ ballCut 0
  let P : M → E := fun x => Canon.differential (𝓡 3) I φ (invFun φ x) vertical
  let Q : M → E := extend core (fun p => Qi p.1 p.2) 0
  let V : M → E := fun x => χ x • P x + (1 - χ x) • Q x
  let strip : Set M := (φ ∘ flatPt) '' {w | |w.2| < 2}
  let W : M → E := fun x => if x ∈ strip then P x else V x
  have hψ : ∀ p, invFun φ (φ p) = p := leftInverse_invFun hφ.1.injective
  have hχφ : ∀ p, χ (φ p) = ballCut p := fun p => hφ.1.injective.extend_apply _ _ p
  have hQ : ∀ i s, Q (b i (s, 0)) = Qi i s := fun i s => hfac.extend_apply 0 (i, s)
  have hC : IsCompact {p : EuclideanSpace ℝ (Fin 3) | ∀ a, |p a| ≤ 29 / 10} := by
    have h : {p : EuclideanSpace ℝ (Fin 3) | ∀ a, |p a| ≤ 29 / 10} =
        (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-(29 / 10)) (29 / 10)) := by
      ext p
      simp [abs_le, Pi.le_def, forall_and]
    rw [h]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ :=
    (Skein.OtherBridge.contMDiff_extend_zero_of_embedding (P := ℝ) hφ.2.1 hφ.1
      hφ.bijective_mfderiv (f := fun p => ballCut p.1)
      (Skein.OtherBridge.contDiff_ballCut.comp contDiff_fst) hC (fun p _ hp => by_contra fun h0 =>
        hp fun a => Skein.OtherBridge.abs_le_of_ballCut_ne_zero h0 a)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))
  have hmid : ∀ p, (∀ a, |p a| ≤ 13 / 5) → W (φ p) = P (φ p) := fun p hp => by
    simp only [W]
    split_ifs
    · rfl
    · simp only [V, hχφ, Skein.OtherBridge.ballCut_eq_one hp]
      simp
  have hWV : ∀ {l : ℕ} {b' : Fin l → ℝ × ℝ → M},
      (∀ w : ℝ × ℝ, |w.2| < 2 → φ (flatPt w) ∈ coreSet b' → |w.1| < 1) →
      ∀ x ∈ coreSet b', W x = V x := by
    intro l b' hnear' x hx
    simp only [W]
    split_ifs with h
    · obtain ⟨w, hw, rfl⟩ := h
      have h1 := hnear' w hw hx
      have hcube : ∀ a, |flatPt w a| ≤ 13 / 5 := fun a => by
        have hw' : |w.2| < 2 := hw
        fin_cases a <;> simp [flatPt, Canon.Skein.Encircling.graphPt] <;> linarith
      simp only [V, comp_apply, hχφ, Skein.OtherBridge.ballCut_eq_one hcube]
      simp
    · rfl
  refine ⟨W, fun w hw => ?_, fun {l} b' hb' hflat' hnear' hcore hset => ?_⟩
  · simp only [W]
    rw [if_pos ⟨w, hw, rfl⟩]
    simp only [P, hψ]
  -- the field along the bands given first
  have hsm : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞
      fun t => (⟨b i (t, 0), W (b i (t, 0))⟩ : TangentBundle I M) := by
    intro i s
    let γ : ℝ → M := fun t => b i (t, 0)
    have hγ : ContMDiff 𝓘(ℝ) I ∞ γ :=
      (hb.1 i).comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
    have hN : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t => (⟨γ t, Qi i t⟩ : TangentBundle I M)) s :=
      (hq i s).congr_of_eventuallyEq (Eventually.of_forall fun t =>
        Bundle.TotalSpace.ext (hqproj i t).symm (heq_of_eq rfl))
    have hW : ∀ t, W (γ t) = χ (γ t) • P (γ t) + (1 - χ (γ t)) • Qi i t := fun t => by
      rw [hWV hnear _ ⟨i, t, rfl⟩]
      simp only [V, γ, hQ]
    have hχγ : ContDiffAt ℝ ∞ (fun t => χ (γ t)) s := (hχs.comp hγ).contDiff.contDiffAt
    by_cases hr : γ s ∈ range φ
    · refine (Skein.OtherBridge.contMDiffAt_smul_add_smul (contMDiffAt_pushed_vector hφ hγ hr
        vertical) hN hχγ (b := fun t => 1 - χ (γ t))
        (contDiffAt_const.sub hχγ)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun t => Bundle.TotalSpace.ext rfl (heq_of_eq (hW t))
    · have hfar : ∀ᶠ t in 𝓝 s, χ (γ t) = 0 := by
        filter_upwards [hγ.continuous.continuousAt.eventually
          ((hC.image hφ.2.1.continuous).isClosed.isOpen_compl.mem_nhds
            (fun h => hr (image_subset_range _ _ h)))] with t ht
        by_contra h0
        by_cases ht' : γ t ∈ range φ
        · obtain ⟨p, hp⟩ := ht'
          rw [← hp, hχφ] at h0
          exact ht ⟨p, fun a => Skein.OtherBridge.abs_le_of_ballCut_ne_zero h0 a, hp⟩
        · exact h0 (extend_apply' _ _ _ ht')
      refine hN.congr_of_eventuallyEq ?_
      filter_upwards [hfar] with t ht
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show W (γ t) = Qi i t
      simp [hW, ht]
  have hind : ∀ i s, LinearIndependent ℝ
      ![coreVel (I := I) b i s, coreWidth (I := I) b i s, W (b i (s, 0))] := by
    intro i s
    rw [hWV hnear _ ⟨i, s, rfl⟩]
    set x := b i (s, 0)
    have hQpos : Canon.IsPositiveFrame (o.orient x)
        (triple hE (coreVel (I := I) b i s) (coreWidth (I := I) b i s) (Qi i s)) := by
      simp only [Skein.OtherBridge.coreVel_eq_curveVelocity i (hb.1 i) s]
      exact hqpos i s
    have hχ01 : χ x ∈ Icc (0 : ℝ) 1 := by
      by_cases hr : x ∈ range φ
      · obtain ⟨p, hp⟩ := hr
        rw [← hp, hχφ]
        exact Skein.OtherBridge.ballCut_mem p
      · simp [χ, extend_apply' _ _ _ hr]
    have hpos := Canon.Skein.isPositiveFrame_triple_convex hE (o := o.orient x)
      (a := coreVel (I := I) b i s) (b := coreWidth (I := I) b i s) (c := P x) (c' := Qi i s)
      hχ01.1 (sub_nonneg.2 hχ01.2) (add_sub_cancel _ _)
      (fun h0 => isPositiveFrame_of_isFlatInBox hE hφ hflat
        (by_contra fun hn => h0 (extend_apply' _ _ _ hn))) fun _ => hQpos
    have h := Skein.OtherBridge.linearIndependent_of_isPositiveFrame hE hpos
    simpa only [V, x, hQ] using h
  -- the field along the others
  let inner : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ a, |p a| < 13 / 5}
  have hio : IsOpen inner := by
    simp only [inner, ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_lt (by fun_prop) continuous_const
  have hcc : IsClosed (φ '' {p : EuclideanSpace ℝ (Fin 3) | ∀ a, |p a| ≤ 1}) := by
    refine ((hC.of_isClosed_subset ?_ fun p hp a => (hp a).trans (by norm_num)).image
      hφ.2.1.continuous).isClosed
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) continuous_const
  refine ⟨fun i s => ?_, fun i s => ?_⟩
  all_goals
    by_cases hx : b' i (s, 0) ∈ φ '' {p | ∀ a, |p a| ≤ 1}
  · obtain ⟨p, hp, hpx⟩ := hx
    have hγ : ContMDiff 𝓘(ℝ) I ∞ fun t => b' i (t, 0) :=
      (hb'.1 i).comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
    refine (contMDiffAt_pushed_vector hφ hγ ⟨p, hpx⟩ vertical).congr_of_eventuallyEq ?_
    filter_upwards [hγ.continuous.continuousAt.eventually
      ((hφ.1.isOpenMap _ hio).mem_nhds ⟨p, fun a => (hp a).trans_lt (by norm_num), hpx⟩)]
      with t ht
    obtain ⟨p', hp', hpt⟩ := ht
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show W (b' i (t, 0)) = _
    rw [← hpt]
    exact hmid p' fun a => (hp' a).le
  · exact (transverseAt_of_eventually_mem hb' hb hsm hind
      (((hb'.continuous i).continuousAt.eventually (hcc.isOpen_compl.mem_nhds hx)).and
        ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
          (show |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp)) |>.mono fun w hw =>
        (hset.subset ⟨⟨i, w.1, w.2, le_of_lt hw.2, rfl⟩, hw.1⟩).1)
      (((hb'.continuous i).comp (Continuous.prodMk_left (0 : ℝ))).continuousAt.eventually
        (hcc.isOpen_compl.mem_nhds hx) |>.mono fun r hr =>
        (hcore.subset ⟨⟨i, r, rfl⟩, hr⟩).1)).1
  · obtain ⟨p, hp, hpx⟩ := hx
    rw [← hpx, hmid p fun a => (hp a).trans (by norm_num), hpx]
    exact Skein.OtherBridge.linearIndependent_of_isPositiveFrame hE
      (isPositiveFrame_of_isFlatInBox hE hφ hflat' ⟨p, hpx⟩)
  · exact (transverseAt_of_eventually_mem hb' hb hsm hind
      (((hb'.continuous i).continuousAt.eventually (hcc.isOpen_compl.mem_nhds hx)).and
        ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
          (show |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp)) |>.mono fun w hw =>
        (hset.subset ⟨⟨i, w.1, w.2, le_of_lt hw.2, rfl⟩, hw.1⟩).1)
      (((hb'.continuous i).comp (Continuous.prodMk_left (0 : ℝ))).continuousAt.eventually
        (hcc.isOpen_compl.mem_nhds hx) |>.mono fun r hr =>
        (hcore.subset ⟨⟨i, r, rfl⟩, hr⟩).1)).2

end Export

end

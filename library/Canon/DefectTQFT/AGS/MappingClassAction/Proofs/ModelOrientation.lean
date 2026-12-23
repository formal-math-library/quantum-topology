import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDomain
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding.UpperSheet
import Canon.Surface.Wajnryb.Proofs.Relations.LeftTwists
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit

/-!
# The orientation of the model surface

The standard surface, oriented as the boundary of the handlebody in space reversed, has the
orientation of its collar: over a flat point of the upper sheet both make the horizontal
projection positive.

## Main results

* `DefectTQFT.AGS.boundarySurface_reverse_orientation`
* `DefectTQFT.AGS.handlebodySurface_orientation`
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Canon Canon.HandlebodyProfile Canon.StandardSurface Canon.DoubleModel Canon.RegularFunction
open Canon.Skein.Torus (planeOrientation planeManifoldOrientation preservesOrientation_of_det)

noncomputable section

namespace DefectTQFT.AGS

/-- Space with its last coordinate moved down as the second factor grows. -/
private def lowerTo (W : ℝ → ℝ) (u : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u.1.1, u.1.2, W u.2]

private theorem reverses_lowerTo {W : ℝ → ℝ} {a : ℝ × ℝ} {t w : ℝ} (hw : w < 0)
    (hW : HasDerivAt W w t) :
    MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (lowerTo W) (a, t) ∧
      PreservesOrientationAt (-(planeManifoldOrientation.prod ManifoldOrientation.real))
        (standardOrientation 3) (lowerTo W) (a, t) := by
  set D := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
        w • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ]) with hD
  have hΦ : HasFDerivAt (lowerTo W) D (a, t) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp (a, t)
      (hasFDerivAt_pi (φ := fun i (z : (ℝ × ℝ) × ℝ) => ![z.1.1, z.1.2, W z.2] i)
        (φ' := ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
          w • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ]) |>.2
        (Fin.forall_fin_succ.2 ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).fst,
          Fin.forall_fin_two.2 ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).snd,
          hW.comp_hasFDerivAt (a, t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, t)))⟩⟩))
  have hm : HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (lowerTo W) (a, t) D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΦ.hasMFDerivAt
  refine ⟨hm.mdifferentiableAt, ?_⟩
  have hinj : Function.Injective D := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ h
    simp [hD, EuclideanSpace.equiv, Fin.forall_fin_succ, funext_iff, hw.ne] at h
    simp [h]
  rw [preservesOrientationAt_neg_left_iff]
  have hbij : Function.Bijective D := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [finrank_euclideanSpace])).1 hinj⟩
  refine (preservesOrientationAt_or_neg
    (o := planeManifoldOrientation.prod ManifoldOrientation.real)
    (o' := standardOrientation 3) (x := (a, t))
    (by rw [differential, hm.mfderiv]; exact hbij)).resolve_left fun h => ?_
  have h' : PreservesOrientation D.toLinearMap (prodOrientation planeOrientation realOrientation)
      (euclideanOrientation 3) := by
    have := h
    unfold PreservesOrientationAt differential at this
    rwa [hm.mfderiv] at this
  let ν : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := -LinearMap.id
  have hν : LinearMap.det ν = -1 := by
    rw [show ν = (-1 : ℝ) • LinearMap.id by simp [ν], LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin]
    norm_num
  have hν' : PreservesOrientation ν (euclideanOrientation 3) (-euclideanOrientation 3) :=
    (preservesOrientation_or_neg (A := ν)
      (show Function.Bijective ν from (LinearEquiv.neg ℝ).bijective) _ _).resolve_left fun h0 => by
      have := (preservesOrientation_self_iff_det_pos _ _).1 h0
      rw [hν] at this
      linarith
  refine (preservesOrientation_of_det (ν ∘ₗ D.toLinearMap) ?_).not_neg (h'.comp hν')
  simpa [ν, hD, EuclideanSpace.equiv, Matrix.det_fin_three] using hw

/-- The standard surface reversed as a boundary in space has the orientation of its collar. -/
theorem boundarySurface_reverse_orientation (g : ℕ) :
    (boundarySurface g).reverse.orientation = StandardCollar.orientation g := by
  set b := (boundarySurface g).orientation
  have hF : ∀ k : Option (Fin g), 1 / 2 < factor g k !₂[(-3 / 2 : ℝ), 0, 0] := fun k => by
    rcases k with _ | i
    · simp [factor]
      nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · simp [factor]
      nlinarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
  obtain ⟨p, hincl⟩ : ∃ p : Surface g, incl p = !₂[(-3 / 2 : ℝ), 0, √edge] := by
    refine ⟨lift g true (-3 / 2, 0), ?_⟩
    rw [incl_lift true (fun k => le_trans (by norm_num) (hF k).le),
      profile_eq_edge fun k => (hF k).le]
    simp [sign]
  have hp : 0 < incl p 2 := by rw [hincl]; simp [edge_pos]
  have hflat : profile g =ᶠ[𝓝 (incl p)] fun _ => edge := by
    have hF' : ∀ k : Option (Fin g), 1 / 2 < factor g k (incl p) := fun k => by
      have := hF k
      rw [hincl]
      rcases k with _ | i <;> simpa [factor] using this
    filter_upwards [eventually_all.2 fun k => ((contDiff_factor g k).continuous.continuousAt
      (x := incl p)).eventually (eventually_gt_nhds (hF' k))] with x hx
    exact profile_eq_edge fun k => (hx k).le
  have hid : ∀ x : Surface g, Function.Bijective (differential (𝓡 2) (𝓡 2) id x) := fun x => by
    rw [differential, mfderiv_id]
    exact Function.bijective_id
  have hflag : PreservesOrientationAt b (-StandardCollar.orientation g) id p := by
    refine (preservesOrientationAt_or_neg (hid p)).resolve_left fun hbad => ?_
    -- then the projection would preserve both
    have hpd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) plane p :=
      contMDiff_plane.mdifferentiableAt (by simp)
    have hplane : PreservesOrientationAt b planeManifoldOrientation plane p :=
      (preservesOrientationAt_plane hp hflat).comp hbad hpd mdifferentiableAt_id
    set W : ℝ → ℝ := fun s => √(edge - collarLevel g s)
    obtain ⟨w, hw, hW⟩ : ∃ w, w < 0 ∧ HasDerivAt W w 0 := by
      have h0 : 0 < edge - collarLevel g 0 := by
        have h := (eventually_collar_flat hp hflat ⟨1 / 2, by norm_num, by norm_num⟩).1
        rw [collarLevel_zero]
        norm_num at h
        linarith
      refine ⟨_, ?_, ((((contDiff_collarLevel g).differentiable (by simp)) 0).hasDerivAt.const_sub
        edge).sqrt h0.ne'⟩
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (deriv_collarLevel_pos g 0))
        (by positivity)
    have hX : (fun q : Surface g × ℝ => spaceCollar g q) =ᶠ[𝓝 (p, (0 : ℝ))]
        lowerTo W ∘ Prod.map plane id := by
      have hopen : IsOpen {x : Surface g | 0 < incl x 2} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp
          isEmbedding_incl.continuous)
      have hev : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), 0 < incl q.1 2 ∧
          profile g =ᶠ[𝓝 (incl q.1)] fun _ => edge := by
        refine Filter.Eventually.and (continuous_fst.continuousAt.eventually
          (hopen.mem_nhds (show p ∈ {x : Surface g | 0 < incl x 2} from hp))) ?_
        exact ((isEmbedding_incl.continuous.comp continuous_fst).continuousAt
          (x := (p, (0 : ℝ)))).eventually
          (show ∀ᶠ x in 𝓝 (incl p), profile g =ᶠ[𝓝 x] fun _ => edge from
            hflat.eventuallyEq_nhds)
      filter_upwards [hev] with q hq
      obtain ⟨hz, hfl⟩ := hq
      have hL := (StandardCollar.level_spec g).1
      let u : openUnitInterval := ⟨1 - Real.sigmoid q.2, by linarith [Real.sigmoid_lt_one q.2],
        by linarith [Real.sigmoid_pos q.2]⟩
      have hu : StandardCollar.levelPoint g (q.1, u) = levelMap g q := Prod.ext rfl <| by
        show StandardCollar.level g * (1 - (1 - Real.sigmoid q.2)) = collarLevel g q.2
        rw [collarLevel, sub_sub_cancel]
      have h := (eventually_collar_flat hz hfl u).2.self_of_nhds
      change HandlebodyProfile.squeeze g (StandardCollar.normalMap g
        (StandardCollar.sink g (StandardCollar.levelPoint g (q.1, u)))) = _ at h
      rw [hu] at h
      set n := spaceCollar g q with hn
      change HandlebodyProfile.squeeze g n = _ at h
      have h0 : n 0 = incl q.1 0 := by
        simpa [HandlebodyProfile.squeeze, raiseTo, plane] using congrArg (· 0) h
      have h1 : n 1 = incl q.1 1 := by
        simpa [HandlebodyProfile.squeeze, raiseTo, plane] using congrArg (· 1) h
      have hprof : profile g n = edge := (profile_congr h0 h1).trans hfl.self_of_nhds
      have h2 : n 2 = W q.2 := by
        have h2' := congrArg (· 2) h
        simp [HandlebodyProfile.squeeze, raiseTo, flatHeight, hprof] at h2'
        have he := Real.sqrt_pos.2 edge_pos
        field_simp at h2'
        rw [show W q.2 = √(edge - StandardCollar.level g * Real.sigmoid q.2) from rfl]
        simpa [u] using h2'
      ext i
      fin_cases i
      · simpa [lowerTo, plane] using h0
      · simpa [lowerTo, plane] using h1
      · simpa [lowerTo] using h2
    obtain ⟨hLd, hLo⟩ := reverses_lowerTo (a := plane p) hw hW
    have hP : PreservesOrientationAt (b.prod ManifoldOrientation.real)
        (planeManifoldOrientation.prod ManifoldOrientation.real) (Prod.map plane id) (p, (0 : ℝ)) :=
      hplane.prodMap (preservesOrientationAt_id _) hpd mdifferentiableAt_id
    rw [preservesOrientationAt_neg_left_iff] at hLo
    exact (isOrientationPreserving_spaceCollar g (p, (0 : ℝ))).not_neg
      ((PreservesOrientationAt.comp (f := Prod.map plane id) (x := (p, (0 : ℝ))) hLo hP hLd
        (hpd.prodMap mdifferentiableAt_id)).congr hX)
  refine ManifoldOrientation.ext (funext fun x => ?_)
  have hx : PreservesOrientationAt b (-StandardCollar.orientation g) id x :=
    hflag.of_isPreconnected isPreconnected_univ (fun y _ => contMDiffAt_id) (fun y _ => hid y)
      (mem_univ p) (mem_univ x)
  unfold PreservesOrientationAt differential at hx
  rw [mfderiv_id] at hx
  show -b.orient x = (StandardCollar.orientation g).orient x
  rcases Orientation.eq_or_eq_neg ((StandardCollar.orientation g).orient x) (-b.orient x)
    (Fintype.card_fin _) with h | h
  · exact h.symm
  · exfalso
    have h2 : (-StandardCollar.orientation g).orient x = -b.orient x := by
      show -(StandardCollar.orientation g).orient x = _
      refine (congrArg (fun o => -o) h).trans ?_
      induction b.orient x using Module.Ray.ind with | h f hf => simp [neg_rayOfNeZero]
    have hx' : PreservesOrientation (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)
        (b.orient x) (-b.orient x) := h2 ▸ hx
    exact (preservesOrientation_id (b.orient x)).not_neg hx'

/-- The orientation of the model of the state spaces is that of the collar. -/
theorem handlebodySurface_orientation (g : ℕ) :
    (DGGPR.StateSpace.Handlebody.surface g).orientation = leftOrientation (g + 1) :=
  congrArg Manifold.Orientation.ofOther (boundarySurface_reverse_orientation (g + 1))

end DefectTQFT.AGS

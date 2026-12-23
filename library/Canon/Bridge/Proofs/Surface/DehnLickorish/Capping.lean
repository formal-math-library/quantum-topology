/-
Capping the diffeomorphisms that are the identity near a curve.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Capping the maps that fix a curve

A diffeomorphism of a closed oriented surface that is the identity near a simple closed curve
gives a diffeomorphism of the surface cut along the curve and capped, the identity near the two
new points.

* `Canon.SimpleClosedCurve.germStabilizer`: the diffeomorphisms that are the identity near the
  curve.
* `Canon.SimpleClosedCurve.CutAndCap.capHom`: the homomorphism to the diffeomorphisms of the
  capped surface.
* `Canon.SimpleClosedCurve.CutAndCap.capHom_twistDiffeo`: a twist off the curve goes to a twist.
* `Canon.SimpleClosedCurve.exists_band_off`: every band with core off the curve can be narrowed
  to one off the curve with the same twist class.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon

namespace SimpleClosedCurve

variable {S : ClosedOrientedManifold 2}

/-- The orientation-preserving diffeomorphisms that are the identity near a curve. -/
def germStabilizer (γ : SimpleClosedCurve (𝓡 2) S.carrier) :
    Subgroup (markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) where
  carrier := {f | ∀ x ∈ γ.range, ∀ᶠ y in 𝓝 x, (f : S.carrier ≃ₜ S.carrier) y = y}
  one_mem' := fun _ _ => .of_forall fun _ => rfl
  mul_mem' := fun {f g} hf hg x hx => by
    filter_upwards [hf x hx, hg x hx] with y h1 h2
    change (f : S.carrier ≃ₜ S.carrier) ((g : S.carrier ≃ₜ S.carrier) y) = y
    rw [h2, h1]
  inv_mem' := fun {f} hf x hx => by
    filter_upwards [hf x hx] with y h
    change (f : S.carrier ≃ₜ S.carrier).symm y = y
    exact (Homeomorph.symm_apply_eq _).2 h.symm

variable {γ : SimpleClosedCurve (𝓡 2) S.carrier}

/-- A map that is the identity near the curve carries its complement to itself. -/
theorem apply_notMem_range {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : f ∈ γ.germStabilizer) {x : S.carrier} (hx : x ∉ γ.range) :
    (f : S.carrier ≃ₜ S.carrier) x ∉ γ.range := fun h => by
  have h' := (hf _ h).self_of_nhds
  exact hx ((f : S.carrier ≃ₜ S.carrier).injective h' ▸ h)

/-- A map that is the identity near the curve fixes a thin strip of a band about it. -/
theorem exists_strip_fixed {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : f ∈ γ.germStabilizer) {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hγ : ∀ t, e (t, 0) = γ t) :
    ∃ δ > 0, ∀ q : ℝ × ℝ, |q.2| ≤ δ → (f : S.carrier ≃ₜ S.carrier) (e q) = e q := by
  obtain ⟨δ, hδ, h⟩ := he.exists_pos_forall_strip_mem
    (U := interior {y | (f : S.carrier ≃ₜ S.carrier) y = y}) isOpen_interior fun t =>
      mem_interior_iff_mem_nhds.2 (hf _ ⟨t, (hγ t).symm⟩)
  exact ⟨δ, hδ, fun q hq =>
    (interior_subset (h q.1 q.2 hq) : e q ∈ {y | (f : S.carrier ≃ₜ S.carrier) y = y})⟩

/-- The twist along a band off the curve is the identity near it. -/
theorem twistDiffeo_mem_germStabilizer {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hoff : Set.range e ⊆ γ.rangeᶜ) (n : ℤ) :
    Band.twistDiffeo S.orientation he n ∈ γ.germStabilizer := fun x hx => by
  filter_upwards [(Band.isClosed_image_strip he).isOpen_compl.mem_nhds (x := x)
    fun ⟨q, _, hq⟩ => hoff ⟨q, hq⟩ hx] with y hy
  exact (Band.differential_twist_of_notMem he n (Band.isClosed_image_strip he) hy).1

/-- A band with core off the curve can be narrowed to a band off the curve, with the same core,
sense and twist classes. -/
theorem exists_band_off {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t : ℝ, e (t, 0) ∉ γ.range) :
    ∃ (e' : ℝ × ℝ → S.carrier) (he' : IsAnnularBand (𝓡 2) e'),
      (∀ t : ℝ, e' (t, 0) = e (t, 0)) ∧ Set.range e' ⊆ γ.rangeᶜ ∧ Set.range e' ⊆ Set.range e ∧
      (IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e →
        IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e') ∧
      ∀ n, Band.twistClass S.orientation he' n = Band.twistClass S.orientation he n := by
  obtain ⟨r, hr, hrm⟩ := he.exists_pos_forall_strip_mem γ.isCompact_range.isClosed.isOpen_compl
    hcore
  have hσ : ContDiff ℝ ∞ (squeezeLine r) := contDiff_squeezeLine r
  have hσ' : ∀ y, 0 < deriv (squeezeLine r) y := fun y => by
    rw [show squeezeLine r = fun s => r * (2 / Real.pi) * Real.arctan s from rfl,
      ((Real.hasDerivAt_arctan y).const_mul (r * (2 / Real.pi))).deriv]
    have := Real.pi_pos
    positivity
  have hu : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
  have he' := Band.isAnnularBand_comp_prod he (u := id) contDiff_id (fun _ => rfl) hu hσ hσ'
  refine ⟨e ∘ Prod.map id (squeezeLine r), he', fun t => by simp [squeezeLine_zero], ?_,
    range_comp_subset_range _ _, fun hp => ?_, fun n =>
      (Band.twistClass_comp_prod he contDiff_id (fun _ => rfl) hu hσ hσ' he' n).symm⟩
  · rintro _ ⟨q, rfl⟩
    exact hrm q.1 _ (abs_squeezeLine_lt hr q.2).le
  · refine he.isOrientationPreserving_comp Skein.Torus.planeOrientation hp
      (contDiff_fst.prodMk (hσ.comp contDiff_snd)) fun q => ?_
    have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, squeezeLine r q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv (squeezeLine r) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk
        ((hσ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)
    show 0 < LinearMap.det (fderiv ℝ (fun q : ℝ × ℝ => (q.1, squeezeLine r q.2)) q).toLinearMap
    rw [hd.fderiv, det_of_apply_fst (a := 1) (by simp)]
    simpa using hσ' q.2

namespace CutAndCap

variable (c : γ.CutAndCap)

/-- The two new points of the capped surface. -/
def centres : Set c.surface.carrier := {c.disc₁ 0, c.disc₂ 0}

open Classical in
/-- A self-map of the surface read on the capped surface, fixing the two new points. -/
def capFun (f : S.carrier → S.carrier) (y : c.surface.carrier) : c.surface.carrier :=
  if y ∈ c.centres then y else c.toFun (f (c.invFun y))

variable {c}

/-- The capped map fixes the two new points. -/
theorem capFun_of_mem (f : S.carrier → S.carrier) {y : c.surface.carrier} (hy : y ∈ c.centres) :
    c.capFun f y = y :=
  if_pos hy

/-- The capped map off the two new points. -/
theorem capFun_of_notMem (f : S.carrier → S.carrier) {y : c.surface.carrier}
    (hy : y ∉ c.centres) : c.capFun f y = c.toFun (f (c.invFun y)) :=
  if_neg hy

/-- The capped map is the old map on the old surface less the curve. -/
theorem capFun_toFun (f : S.carrier → S.carrier) {x : S.carrier} (hx : x ∉ γ.range) :
    c.capFun f (c.toFun x) = c.toFun (f x) := by
  rw [capFun_of_notMem f (c.mapsTo_toFun hx), c.leftInvOn hx]

/-- There are finitely many new points. -/
theorem finite_centres : c.centres.Finite :=
  (finite_singleton _).insert _

/-- The complement of the new points is open. -/
theorem isOpen_compl_centres : IsOpen c.centresᶜ :=
  finite_centres.isClosed.isOpen_compl

/-- The identity is capped to the identity. -/
theorem capFun_id (y : c.surface.carrier) : c.capFun id y = y := by
  by_cases hy : y ∈ c.centres
  · exact capFun_of_mem _ hy
  · rw [capFun_of_notMem _ hy, id, c.rightInvOn hy]

/-- Capping respects composition of maps that keep the complement of the curve. -/
theorem capFun_comp (f : S.carrier → S.carrier) {g : S.carrier → S.carrier}
    (hg : MapsTo g γ.rangeᶜ γ.rangeᶜ) (y : c.surface.carrier) :
    c.capFun (f ∘ g) y = c.capFun f (c.capFun g y) := by
  by_cases hy : y ∈ c.centres
  · simp only [capFun_of_mem _ hy]
  · rw [capFun_of_notMem g hy, capFun_toFun f (hg (c.mapsTo_invFun hy)),
      capFun_of_notMem _ hy, comp_apply]

/-- Near a new point the capped map is the identity. -/
private theorem eventually_capFun_eq_aux {d : EuclideanSpace ℝ (Fin 2) → c.surface.carrier}
    {b : ℝ × ℝ → S.carrier} (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d)
    (hb : IsAnnularBand (𝓡 2) b) (hγ : ∀ t, b (t, 0) = γ t)
    (hdb : ∀ q : ℝ × ℝ, 0 < q.2 → c.toFun (b q) = d (turnPolar q)) (h0 : d 0 ∈ c.centres)
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : f ∈ γ.germStabilizer) :
    ∀ᶠ y in 𝓝 (d 0), c.capFun (f : S.carrier ≃ₜ S.carrier) y = y := by
  obtain ⟨δ, hδ, hfix⟩ := exists_strip_fixed hf hb hγ
  refine mem_of_superset ((hd.isLocalHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
    ⟨0, mem_ball_self hδ, rfl⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · exact capFun_of_mem _ h0
  set q : ℝ × ℝ :=
    ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi), ‖v‖)
  have hq : 0 < q.2 := norm_pos_iff.2 hv0
  have hmem : b q ∉ γ.range :=
    hb.image_prod_subset_compl hγ (S := Ioi 0) (by simp) ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
  have hqv : turnPolar q = v := turnPolar_arg v
  show c.capFun _ (d v) = d v
  rw [← hqv, ← hdb q hq, capFun_toFun _ hmem, hfix q]
  rw [abs_of_pos hq]
  exact (mem_ball_zero_iff.1 hv).le

/-- Near each new point the capped map is the identity. -/
theorem eventually_capFun_eq {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : f ∈ γ.germStabilizer) {z : c.surface.carrier} (hz : z ∈ c.centres) :
    ∀ᶠ y in 𝓝 z, c.capFun (f : S.carrier ≃ₜ S.carrier) y = y := by
  rcases hz with rfl | rfl
  · exact eventually_capFun_eq_aux c.isLocalDiffeomorph_disc₁ c.isAnnularBand_band c.band_core
      c.toFun_band_pos (.inl rfl) hf
  · exact eventually_capFun_eq_aux c.isLocalDiffeomorph_disc₂
      c.isAnnularBand_band.flip (fun t => by simp [c.band_core])
      (fun q hq => by
        rw [c.toFun_band_neg (q.1, -q.2) (neg_neg_iff_pos.2 hq), neg_neg])
      (.inr rfl) hf

/-- The map to the capped surface is smooth at every point off the curve. -/
theorem contMDiffAt_toFun {x : S.carrier} (hx : x ∉ γ.range) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.toFun x :=
  c.contMDiffOn_toFun.contMDiffAt (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)

/-- The map back is smooth off the two new points. -/
theorem contMDiffAt_invFun {y : c.surface.carrier} (hy : y ∉ c.centres) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.invFun y :=
  c.contMDiffOn_invFun.contMDiffAt (isOpen_compl_centres.mem_nhds hy)

/-- The map back preserves orientations off the two new points. -/
theorem preservesOrientationAt_invFun {y : c.surface.carrier} (hy : y ∉ c.centres) :
    PreservesOrientationAt c.surface.orientation S.orientation c.invFun y := by
  have hx := c.mapsTo_invFun hy
  have h : PreservesOrientationAt S.orientation S.orientation (c.invFun ∘ c.toFun) (c.invFun y) :=
    (preservesOrientationAt_id _).congr
      (eventually_of_mem (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)
        fun z hz => c.leftInvOn hz)
  have hm : MDifferentiableAt (𝓡 2) (𝓡 2) c.invFun (c.toFun (c.invFun y)) := by
    rw [c.rightInvOn hy]
    exact (contMDiffAt_invFun hy).mdifferentiableAt (by simp)
  have := (c.preservesOrientationAt _ hx).of_comp_right h hm
    ((contMDiffAt_toFun hx).mdifferentiableAt (by simp))
  rwa [c.rightInvOn hy] at this

/-- The capped map is smooth. -/
theorem contMDiff_capFun {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : f ∈ γ.germStabilizer) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (c.capFun (f : S.carrier ≃ₜ S.carrier)) := fun y => by
  by_cases hy : y ∈ c.centres
  · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_capFun_eq hf hy)
  · have hev : c.capFun (f : S.carrier ≃ₜ S.carrier) =ᶠ[𝓝 y]
        fun z => c.toFun ((f : S.carrier ≃ₜ S.carrier) (c.invFun z)) :=
      eventually_of_mem (isOpen_compl_centres.mem_nhds hy) fun z hz => capFun_of_notMem _ hz
    exact (ContMDiffAt.comp (f := (f : S.carrier ≃ₜ S.carrier) ∘ c.invFun) y
      (contMDiffAt_toFun (apply_notMem_range hf (c.mapsTo_invFun hy)))
      (f.2.1.1.contMDiffAt.comp y (contMDiffAt_invFun hy))).congr_of_eventuallyEq hev

/-- The capped map preserves orientations. -/
theorem isOrientationPreserving_capFun
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : f ∈ γ.germStabilizer) :
    IsOrientationPreserving c.surface.orientation c.surface.orientation
      (c.capFun (f : S.carrier ≃ₜ S.carrier)) := fun y => by
  by_cases hy : y ∈ c.centres
  · exact (preservesOrientationAt_id y).congr (eventually_capFun_eq hf hy)
  · have hx := c.mapsTo_invFun hy
    refine PreservesOrientationAt.congr ?_
      (eventually_of_mem (isOpen_compl_centres.mem_nhds hy) fun z hz =>
        capFun_of_notMem _ hz : c.capFun (f : S.carrier ≃ₜ S.carrier) =ᶠ[𝓝 y]
          c.toFun ∘ (f : S.carrier ≃ₜ S.carrier) ∘ c.invFun)
    refine PreservesOrientationAt.comp (f := (f : S.carrier ≃ₜ S.carrier) ∘ c.invFun)
      (o' := S.orientation) (c.preservesOrientationAt _ (apply_notMem_range hf hx))
      (PreservesOrientationAt.comp (f.2.2.1 _) (preservesOrientationAt_invFun hy)
        (f.2.1.1.mdifferentiableAt (by simp))
        ((contMDiffAt_invFun hy).mdifferentiableAt (by simp)))
      ((contMDiffAt_toFun (apply_notMem_range hf hx)).mdifferentiableAt (by simp))
      ((f.2.1.1.contMDiffAt.comp y (contMDiffAt_invFun hy)).mdifferentiableAt (by simp))

variable (c)

/-- The diffeomorphisms that are the identity near the curve act on the capped surface. -/
def capHom : γ.germStabilizer →*
    markedDiffeomorphismGroup c.surface.orientation (∅ : Set c.surface.carrier) where
  toFun f :=
    ⟨{ toFun := c.capFun (f.1 : S.carrier ≃ₜ S.carrier)
       invFun := c.capFun ((f⁻¹).1 : S.carrier ≃ₜ S.carrier)
       left_inv := fun y => by
         rw [← capFun_comp _ fun x hx => apply_notMem_range f.2 hx]
         refine (congrArg (fun g => c.capFun g y) (funext fun x => ?_)).trans (capFun_id y)
         exact (f.1 : S.carrier ≃ₜ S.carrier).symm_apply_apply x
       right_inv := fun y => by
         rw [← capFun_comp _ fun x hx => apply_notMem_range (f⁻¹).2 hx]
         refine (congrArg (fun g => c.capFun g y) (funext fun x => ?_)).trans (capFun_id y)
         exact (f.1 : S.carrier ≃ₜ S.carrier).apply_symm_apply x
       continuous_toFun := (contMDiff_capFun f.2).continuous
       continuous_invFun := (contMDiff_capFun (f⁻¹).2).continuous },
      ⟨contMDiff_capFun f.2, contMDiff_capFun (f⁻¹).2⟩, isOrientationPreserving_capFun f.2,
      image_empty _⟩
  map_one' := Subtype.ext (Homeomorph.ext capFun_id)
  map_mul' f g := Subtype.ext (Homeomorph.ext fun y =>
    capFun_comp _ (fun x hx => apply_notMem_range g.2 hx) y)

variable {c}

/-- The capped map on the old surface less the curve. -/
theorem capHom_apply_toFun (f : γ.germStabilizer) {x : S.carrier} (hx : x ∉ γ.range) :
    (c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier) (c.toFun x) =
      c.toFun ((f.1 : S.carrier ≃ₜ S.carrier) x) :=
  capFun_toFun _ hx

/-- The capped map fixes the new points. -/
theorem capHom_apply_of_mem (f : γ.germStabilizer) {z : c.surface.carrier} (hz : z ∈ c.centres) :
    (c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier) z = z :=
  capFun_of_mem _ hz

/-- The image of a band off the curve is a band of the capped surface. -/
theorem isAnnularBand_toFun_comp {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hoff : Set.range e ⊆ γ.rangeᶜ) : IsAnnularBand (𝓡 2) (c.toFun ∘ e) where
  contMDiff q := (contMDiffAt_toFun (hoff ⟨q, rfl⟩)).comp q he.contMDiff.contMDiffAt
  periodic x s := congrArg c.toFun (he.periodic x s)
  injective_mod p q h :=
    he.injective_mod p q (c.leftInvOn.injOn (hoff ⟨p, rfl⟩) (hoff ⟨q, rfl⟩) h)
  bijective_mfderiv q := by
    have hq : e q ∈ γ.rangeᶜ := hoff ⟨q, rfl⟩
    have ht := (contMDiffAt_toFun (c := c) hq).mdifferentiableAt (by simp)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      differential (𝓡 2) (𝓡 2) c.toFun (e q)
    have hinj : Injective A := by
      refine LeftInverse.injective (g := differential (𝓡 2) (𝓡 2) c.invFun (c.toFun (e q)))
        fun v => ?_
      have h := differential_comp (I := 𝓡 2) (J := 𝓡 2) (K := 𝓡 2) (g := c.invFun)
        ((contMDiffAt_invFun (c.mapsTo_toFun hq)).mdifferentiableAt (by simp)) ht
      have hid : differential (𝓡 2) (𝓡 2) (c.invFun ∘ c.toFun) (e q) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
        have hev : c.invFun ∘ c.toFun =ᶠ[𝓝 (e q)] id :=
          eventually_of_mem (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hq)
            fun z hz => c.leftInvOn hz
        exact (congrArg _ rfl).trans (hev.mfderiv_eq.trans mfderiv_id)
      rw [hid] at h
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
        h).symm
    have hA : Bijective (mfderiv (𝓡 2) (𝓡 2) c.toFun (e q)) :=
      ⟨hinj, LinearMap.surjective_of_injective (f := A.toLinearMap) hinj⟩
    rw [mfderiv_comp q ht (he.contMDiff.mdifferentiableAt (by simp))]
    exact hA.comp (he.bijective_mfderiv q)

/-- The image of a positive band off the curve is positive. -/
theorem isOrientationPreserving_toFun_comp {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hoff : Set.range e ⊆ γ.rangeᶜ)
    (hp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e) :
    IsOrientationPreserving Skein.Torus.planeManifoldOrientation c.surface.orientation
      (c.toFun ∘ e) := fun q =>
  (c.preservesOrientationAt _ (hoff ⟨q, rfl⟩)).comp (hp q)
    ((contMDiffAt_toFun (hoff ⟨q, rfl⟩)).mdifferentiableAt (by simp))
    (he.contMDiff.mdifferentiableAt (by simp))

/-- A twist off the curve is capped to the twist along the image band. -/
theorem capHom_twistDiffeo {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hoff : Set.range e ⊆ γ.rangeᶜ) (n : ℤ) :
    c.capHom ⟨Band.twistDiffeo S.orientation he n, twistDiffeo_mem_germStabilizer he hoff n⟩ =
      Band.twistDiffeo c.surface.orientation (isAnnularBand_toFun_comp (c := c) he hoff) n := by
  refine Subtype.ext (Homeomorph.ext fun y => ?_)
  show c.capFun (Band.twist e n) y = Band.twist (c.toFun ∘ e) n y
  by_cases hy : y ∈ c.centres
  · rw [capFun_of_mem _ hy, Band.twist_of_notMem]
    rintro ⟨q, rfl⟩
    exact c.mapsTo_toFun (hoff ⟨q, rfl⟩) hy
  rw [capFun_of_notMem _ hy]
  by_cases hx : c.invFun y ∈ Set.range e
  · obtain ⟨q, hq⟩ := hx
    have hy' : (c.toFun ∘ e) q = y := by rw [comp_apply, hq, c.rightInvOn hy]
    rw [← hq, Band.twist_apply he]
    conv_rhs => rw [← hy', Band.twist_apply (isAnnularBand_toFun_comp (c := c) he hoff)]
    rfl
  · rw [Band.twist_of_notMem hx, c.rightInvOn hy, Band.twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨q, by rw [← hq, comp_apply, c.leftInvOn (hoff ⟨q, rfl⟩)]⟩

/-- A surface cut along a curve that does not separate it and capped is connected. -/
theorem connectedSpace_surface (hγ : IsConnected γ.rangeᶜ) : ConnectedSpace c.surface.carrier := by
  have hc : IsConnected (c.toFun '' γ.rangeᶜ) :=
    hγ.image _ c.contMDiffOn_toFun.continuousOn
  have heq : c.toFun '' γ.rangeᶜ = c.centresᶜ := by
    refine Subset.antisymm (image_subset_iff.2 c.mapsTo_toFun) fun y hy => ?_
    exact ⟨c.invFun y, c.mapsTo_invFun hy, c.rightInvOn hy⟩
  rw [heq] at hc
  refine connectedSpace_iff_univ.2 ?_
  have hlim : ∀ d : EuclideanSpace ℝ (Fin 2) → c.surface.carrier, Continuous d →
      (∀ v, v ≠ 0 → d v ∉ c.centres) → d 0 ∈ closure c.centresᶜ := fun d hd hoff =>
    mem_closure_of_tendsto (b := 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)))
      ((hd.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hoff)
  have hdense : closure c.centresᶜ = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ c.centres
    · rcases hz with rfl | rfl
      · refine hlim _ c.isLocalDiffeomorph_disc₁.contMDiff.continuous fun v hv h => ?_
        rcases h with h | h
        · exact hv (c.injective_disc₁ h)
        · exact Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨v, rfl⟩ ⟨0, rfl⟩ h
      · refine hlim _ c.isLocalDiffeomorph_disc₂.contMDiff.continuous fun v hv h => ?_
        rcases h with h | h
        · exact Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨v, rfl⟩ h.symm
        · exact hv (c.injective_disc₂ h)
    · exact subset_closure hz
  exact hdense ▸ hc.closure

end CutAndCap

end SimpleClosedCurve

end Canon

end

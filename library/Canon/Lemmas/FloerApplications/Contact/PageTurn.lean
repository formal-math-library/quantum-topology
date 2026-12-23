/-
Turning the pages of an open book.
-/
import Canon.HeegaardFloer.Contact
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turning the pages of an open book

An open book of a compact three-manifold has a smooth field with unit angular speed which, in
the tubes in which the angle is that of the disc coordinate, is the rotation of the disc.  Its
flow turns the pages and fixes the binding pointwise.  If the manifold is connected, every page
is path-connected, as a loop about the binding turns once.

## Main results

* `FarFloer.Contact.exists_turningField`: the field.
* `FarFloer.Contact.exists_pageTurn`: the flow.
* `FarFloer.Contact.isPathConnected_page`: the pages are connected.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Contact

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The curve through the point `T i p` that turns the disc coordinate at unit speed. -/
def turningCurve (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) (u : ℝ) : M :=
  T i (p.1, (Circle.exp u : ℂ) * p.2)

/-- The velocity of the rotation of the disc coordinate at the point `T i p`. -/
def turningVelocity (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i p) 0 (1 : ℝ)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The rotation is unchanged when the circle coordinate is moved by a period. -/
theorem turningVelocity_congr (T : Knot.Tube L) {i j : Fin n} {p q : ℝ × ℂ}
    (h : T i p = T j q) : turningVelocity T i p = turningVelocity T j q := by
  obtain ⟨rfl, hw, k, hk⟩ := T.injective h
  have hc : turningCurve T i p = turningCurve T i q := funext fun u =>
    T.apply_eq_iff.2 ⟨rfl, by rw [hw], k, hk⟩
  rw [turningVelocity, hc, turningVelocity]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of the rotation is the image of the rotation field of the disc. -/
theorem turningVelocity_eq (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    turningVelocity T i p = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p
      ((0 : ℝ), Complex.I * p.2) := by
  have h1 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * p.2) (Complex.I * p.2) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const p.2
    simpa [Circle.coe_exp] using this
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun u : ℝ => (p.1, (Circle.exp u : ℂ) * p.2)) 0
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * p.2))) :=
    (hasMFDerivAt_const p.1 (0 : ℝ)).prodMk h1.hasFDerivAt.hasMFDerivAt
  have h3 : p = (p.1, (Circle.exp (0 : ℝ) : ℂ) * p.2) := by simp
  have h4 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i)
      (p.1, (Circle.exp (0 : ℝ) : ℂ) * p.2)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) := by
    rw [← h3]
    exact ((T.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (congrArg (· (1 : ℝ)) (h4.comp 0 h2).mfderiv).trans ?_
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p)
    (Prod.ext rfl (one_smul ℝ (Complex.I * p.2)))

omit [T2Space M] in
/-- A tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tube (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => T.contMDiff i q) ?_
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact ⟨T.mfderiv_injective i p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p).toLinearMap)) hfin).1
    (T.mfderiv_injective i p)⟩

omit [T2Space M] in
/-- Near each point of a solid torus the rotation is a smooth field. -/
theorem exists_local_turning (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    ∃ U ∈ 𝓝 (T i p), ∃ g : M → ℝ × ℂ, g (T i p) = p ∧ (∀ y ∈ U, T i (g y) = y) ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun y => (⟨y, turningVelocity T i (g y)⟩ : TangentBundle (𝓡 3) M)) U := by
  set h := isLocalDiffeomorphAt_tube T i p
  refine ⟨h.localInverse.source, h.localInverse.open_source.mem_nhds h.localInverse_mem_source,
    h.localInverse, h.localInverse_left_inv h.localInverse_mem_target,
    fun y hy => h.localInverse_right_inv hy, ?_⟩
  have hsec : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).tangent ∞
      fun q : ℝ × ℂ => (⟨q, ((0 : ℝ), Complex.I * q.2)⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ)) := by
    have e := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℂ))
      (M' := ℂ) (n := ∞))
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : ℝ × ℂ => (⟨q.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
        fun q : ℝ × ℂ => (⟨q.2, Complex.I * q.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := by
      have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
          fun w : ℂ => (⟨w, Complex.I * w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := by
        refine contMDiff_vectorSpace_iff_contDiff.2 ?_
        exact contDiff_const.mul contDiff_id
      exact hv.comp contMDiff_snd
    exact e.comp (h1.prodMk h2)
  have hT := (T.contMDiff i).contMDiff_tangentMap (m := ∞) (by simp)
  have hcomp := (hT.comp hsec).comp_contMDiffOn h.localInverse_contMDiffOn
  refine hcomp.congr fun y hy => ?_
  have hy' := h.localInverse_right_inv hy
  simp only [comp_apply, tangentMap]
  refine Bundle.TotalSpace.ext hy'.symm ?_
  exact heq_of_eq (turningVelocity_eq T i (h.localInverse y))

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The angle of an open book turns by the angle of a rotation of the disc coordinate. -/
theorem angle_mul {π : M → ℂ} {T : Knot.Tube L}
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) (u : ℝ) :
    π (T i (t, (Circle.exp u : ℂ) * w)) = (Circle.exp u : ℂ) * π (T i (t, w)) := by
  rw [hπ i t w hw, hπ i t _ (mul_ne_zero (Circle.coe_ne_zero _) hw), norm_mul, Circle.norm_coe,
    one_mul, mul_div_assoc]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A point of a tube with a non-zero disc coordinate is off the link. -/
theorem notMem_iUnion_range_of_ne_zero (T : Knot.Tube L) (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T i (t, w) ∉ ⋃ j, range (L j) := fun h => by
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
  rw [← T.core j s] at hs
  exact hw (T.injective hs.symm).2.1

/-- **A turning field.**  There is a smooth field which is the rotation in the tubes, so that it
vanishes on the binding, and along which the angle grows at unit speed off the binding. -/
theorem exists_turningField [CompactSpace M] {π : M → ℂ} {T : Knot.Tube L}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ v : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i p, ‖p.2‖ ≤ 1 → v (T i p) = turningVelocity T i p) ∧
      ∀ x ∉ ⋃ i, range (L i),
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (v x)) = Complex.I * π x := by
  set B := ⋃ i, range (L i) with hB
  have hBc : IsClosed B := L.isClosed_carrier
  have hrot : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 →
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (T i p) (turningVelocity T i p)) =
        Complex.I * π (T i p) := by
    intro i p hp
    have hc0 : turningCurve T i p 0 = T i p := by simp [turningCurve]
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π (turningCurve T i p 0) := by
      rw [hc0]
      exact (hsm _ (notMem_iUnion_range_of_ne_zero T i p.1 hp)).1.mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i p) 0 := by
      refine MDifferentiableAt.comp (g := T i) (0 : ℝ)
        ((T.contMDiff i).mdifferentiableAt (by simp)) ?_
      exact mdifferentiableAt_const.prodMk
        (((Complex.ofRealCLM.differentiableAt.mul_const Complex.I).cexp.mul_const
          p.2).mdifferentiableAt)
    have he : π ∘ turningCurve T i p = fun u => (Circle.exp u : ℂ) * π (T i p) :=
      funext fun u => angle_mul hπ i p.1 hp u
    have hder : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * π (T i p))
        (Complex.I * π (T i p)) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        Complex.I).cexp.mul_const (π (T i p))
      simpa [Circle.coe_exp] using this
    have h1 := mfderiv_comp_apply (0 : ℝ) hd hcd (1 : ℝ)
    rw [he, mfderiv_eq_fderiv, hc0] at h1
    refine h1.symm.trans ?_
    exact hder.deriv
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {u | (∀ i p, T i p = x → ‖p.2‖ ≤ 1 → u = turningVelocity T i p) ∧
      (x ∉ B → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x u) = Complex.I * π x)})
    (fun x => ?_) (fun x₀ => ?_)).elim fun v hv =>
      ⟨v, v.contMDiff, fun i p hp => (hv _).1 i p rfl hp, fun x hx => (hv x).2 hx⟩
  · rintro u ⟨hu₁, hu₂⟩ u' ⟨hu₁', hu₂'⟩ a b - - hab
    refine ⟨fun i p hp hp' => ?_, fun hx => ?_⟩
    · rw [hu₁ i p hp hp', hu₁' i p hp hp']
      exact Convex.combo_self hab (turningVelocity T i p)
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (a • u + b • u') = _
      rw [map_add, map_smul, map_smul]
      show a • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x u) +
        b • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x u') = _
      rw [hu₂ hx, hu₂' hx, ← add_smul, hab, one_smul]
  · by_cases hx₀ : x₀ ∈ T.closedTube
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx₀
      obtain ⟨p, -, rfl⟩ := hi
      obtain ⟨U, hU, g, -, hgT, hgs⟩ := exists_local_turning T i p
      refine ⟨U, hU, fun y => turningVelocity T i (g y), hgs,
        fun y hy => ⟨fun j q hq _ => ?_, fun hyB => ?_⟩⟩
      · exact turningVelocity_congr T ((hgT y hy).trans hq.symm)
      · have hne : (g y).2 ≠ 0 := fun h0 => hyB <| by
          rw [← hgT y hy, show g y = ((g y).1, 0) from Prod.ext rfl h0, T.core]
          exact mem_iUnion.2 ⟨i, _, rfl⟩
        have key : ∀ z, z = y → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π z
              (turningVelocity T i (g y))) = Complex.I * π z →
            (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π y (turningVelocity T i (g y))) =
              Complex.I * π y := by
          rintro z rfl h
          exact h
        exact key _ (hgT y hy) (hrot i (g y) hne)
    · have hxB : x₀ ∉ B := fun h => hx₀ <| by
        obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨j, (s, 0), ⟨trivial, by simp⟩, T.core j s⟩
      set O := T.closedTubeᶜ ∩ Bᶜ with hO'
      have hO : IsOpen O := T.isCompact_closedTube.isClosed.isOpen_compl.inter hBc.isOpen_compl
      set d : ∀ x : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := fun x =>
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x with hd'
      -- the derivative of the angle is perpendicular to the angle
      have hperp : ∀ y ∈ O, ∀ u, (starRingEnd ℂ (π y) * d y u).re = 0 := by
        intro y hy u
        have hd := (hsm y hy.2).1.mdifferentiableAt (by simp)
        have he : (fun z => ‖π z‖ ^ 2) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
          filter_upwards [hBc.isOpen_compl.mem_nhds hy.2] with z hz
          rw [(hsm z hz).2.1, one_pow]
        have h1 := mfderiv_comp_apply (g := fun z : ℂ => ‖z‖ ^ 2) (f := π) y
          (differentiableAt_id.norm_sq ℝ).mdifferentiableAt hd u
        rw [show (fun z : ℂ => ‖z‖ ^ 2) ∘ π = fun z => ‖π z‖ ^ 2 from rfl,
          he.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, fderiv_norm_sq_apply] at h1
        have h2 : (0 : ℝ) = (2 • innerSL ℝ (π y)) (d y u) := h1
        simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul] at h2
        rw [Complex.inner] at h2
        push_cast at h2
        rw [mul_comm]
        linarith
      obtain ⟨u₀, hu₀⟩ : ∃ u, (starRingEnd ℂ (π x₀) * d x₀ u).im ≠ 0 := by
        by_contra! h
        refine (hsm x₀ hxB).2.2 (ContinuousLinearMap.ext fun u => ?_)
        have hz : starRingEnd ℂ (π x₀) * d x₀ u = 0 :=
          Complex.ext (hperp x₀ ⟨hx₀, hxB⟩ u) (h u)
        have hne : starRingEnd ℂ (π x₀) ≠ 0 := by
          rw [← norm_ne_zero_iff, Complex.norm_conj, (hsm x₀ hxB).2.1]
          exact one_ne_zero
        exact (mul_eq_zero.1 hz).resolve_left hne
      obtain ⟨σ, hσ, hσ₀⟩ := FiberBundle.exists_contMDiff_section_eq (I := 𝓡 3)
        (EuclideanSpace ℝ (Fin 3)) (V := (TangentSpace (𝓡 3) : M → Type _)) (x := x₀)
        (show TangentSpace (𝓡 3) x₀ from u₀)
      set f : M → ℝ := fun y => (starRingEnd ℂ (π y) * d y (σ y)).im with hf'
      have hf : ∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f y := by
        intro y hy
        have hre : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (π z).re) y :=
          Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp y (hsm y hy.2).1
        have him : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (π z).im) y :=
          Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp y (hsm y hy.2).1
        refine ((hre.mul (Manifold.contMDiffAt_mfderiv_apply him (hσ y))).sub
          (him.mul (Manifold.contMDiffAt_mfderiv_apply hre (hσ y)))).congr_of_eventuallyEq ?_
        filter_upwards [hO.mem_nhds hy] with z hz
        have hd := (hsm z hz.2).1.mdifferentiableAt (by simp)
        have h1 := mfderiv_comp_apply (g := Complex.imCLM) (f := π) z
          Complex.imCLM.mdifferentiableAt hd (σ z)
        have h2 := mfderiv_comp_apply (g := Complex.reCLM) (f := π) z
          Complex.reCLM.mdifferentiableAt hd (σ z)
        rw [Complex.imCLM.mfderiv_eq] at h1
        rw [Complex.reCLM.mfderiv_eq] at h2
        have h1' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (π z).im) z (σ z) = (d z (σ z)).im := h1
        have h2' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (π z).re) z (σ z) = (d z (σ z)).re := h2
        show _ = (π z).re * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (π z).im) z (σ z)) -
          (π z).im * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (π z).re) z (σ z))
        rw [h1', h2', hf']
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hf₀ : f x₀ ≠ 0 := by
        simpa [hf', hσ₀] using hu₀
      set U := O ∩ {y | f y ≠ 0} with hU'
      have hfc : ContinuousOn f O := fun y hy => (hf y hy).continuousAt.continuousWithinAt
      have hU : IsOpen U := hfc.isOpen_inter_preimage hO isOpen_compl_singleton
      refine ⟨U, hU.mem_nhds ⟨⟨hx₀, hxB⟩, hf₀⟩, fun y => (f y)⁻¹ • σ y, ?_,
        fun y hy => ⟨fun j q hq hq1 => ?_, fun hyB => ?_⟩⟩
      · refine fun y hy => (ContMDiffAt.smul_section ?_ (hσ y)).contMDiffWithinAt
        exact (contDiffAt_inv ℝ hy.2).contMDiffAt.comp y (hf y hy.1)
      · have hmem : y ∈ T.closedTube := by
          refine mem_iUnion.2 ⟨j, ?_⟩
          rw [← hq]
          exact ⟨q, ⟨mem_univ _, by simpa using hq1⟩, rfl⟩
        exact absurd hmem hy.1.1
      · show d y ((f y)⁻¹ • (show EuclideanSpace ℝ (Fin 3) from σ y)) = _
        rw [map_smul]
        have hz : starRingEnd ℂ (π y) * d y (σ y) = (f y : ℂ) * Complex.I :=
          Complex.ext (by simp [hperp y hy.1 (σ y)]) (by simp [hf'])
        have hπy : π y * starRingEnd ℂ (π y) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (hsm y hyB).2.1]
          norm_num
        have hdy : d y (σ y) = π y * ((f y : ℂ) * Complex.I) := by
          rw [← hz, ← mul_assoc, hπy, one_mul]
        have hfy : (f y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.2
        rw [Complex.real_smul, hdy, Complex.ofReal_inv]
        field_simp

/-- **The pages turn.**  The flow of a turning field is a smooth page turn: it is a one-parameter
group of diffeomorphisms, it fixes the binding and it is the rotation in the closed tubes. -/
theorem exists_pageTurn [CompactSpace M] {π : M → ℂ} {T : Knot.Tube L}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      HeegaardFloer.IsContactDiagram.IsPageTurn L π (fun t => (H t).toHomeomorph) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
        H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2) := by
  obtain ⟨v, hv, hvT, hvπ⟩ := exists_turningField hsm hπ
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ := Manifold.exists_contMDiff_flow hv isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hΘt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) := fun t =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := hΘt t
      contMDiff_invFun := hΘt (-t) }
  have hH : ∀ t x, H t x = Θ t x := fun _ _ => rfl
  -- the orbits in the tubes
  have htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2) := by
    intro i p hp u
    have hsm' : ∀ r, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i p) r := fun r => by
      refine MDifferentiableAt.comp (g := T i) r ((T.contMDiff i).mdifferentiableAt (by simp)) ?_
      exact mdifferentiableAt_const.prodMk
        (((Complex.ofRealCLM.differentiableAt.mul_const Complex.I).cexp.mul_const
          p.2).mdifferentiableAt)
    have hγ : IsMIntegralCurve (turningCurve T i p) v := by
      intro r
      refine (hsm' r).hasMFDerivAt.congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i p) r (1 : ℝ) =
        (1 : ℝ) • v (turningCurve T i p r)
      rw [one_smul]
      have hval : v (turningCurve T i p r) =
          turningVelocity T i (p.1, (Circle.exp r : ℂ) * p.2) :=
        hvT i _ (by simpa [norm_mul] using hp)
      rw [hval, turningVelocity]
      have hcurve : turningCurve T i (p.1, (Circle.exp r : ℂ) * p.2) =
          turningCurve T i p ∘ fun s => s + r := by
        funext s
        simp only [turningCurve, comp_apply, Circle.exp_add, Circle.coe_mul, mul_assoc]
      rw [hcurve]
      have h0 := mfderiv_comp_apply (g := turningCurve T i p) (f := fun s : ℝ => s + r) (0 : ℝ)
        (by simpa using hsm' r) (differentiableAt_id.add_const r).mdifferentiableAt (1 : ℝ)
      rw [mfderiv_eq_fderiv (f := fun s : ℝ => s + r), fderiv_add_const] at h0
      refine Eq.trans ?_ h0.symm
      have key : ∀ a : ℝ, a = r → (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i p) a (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i p) r (1 : ℝ) := by
        rintro a rfl
        rfl
      refine (key _ (zero_add r)).symm.trans (congrArg
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i p) (0 + r)) ?_)
      rw [fderiv_fun_id]
      rfl
    have h := hΘu (turningCurve T i p) (-(|u| + 1)) (|u| + 1)
      ⟨by linarith [abs_nonneg u], by linarith [abs_nonneg u]⟩ (hγ.isMIntegralCurveOn _) u
      ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    simpa [turningCurve, hH] using h.symm
  have hfix : ∀ t, ∀ q ∈ ⋃ i, range (L i), H t q = q := by
    intro t q hq
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
    have := htube j (s, 0) (by simp) t
    simpa [T.core] using this
  have hoff : ∀ t, ∀ q ∉ ⋃ i, range (L i), H t q ∉ ⋃ i, range (L i) := by
    intro t q hq h
    exact hq (by
      have := hfix (-t) _ h
      rw [hH, hH, ← hΘadd, neg_add_cancel, hΘ0] at this
      rwa [this])
  refine ⟨H, hΘ, fun s t x => hΘadd s t x, ⟨hΘ.continuous, hΘ0, hfix, ?_⟩, htube⟩
  intro t q hq
  set G : ℝ → ℂ := fun u => starRingEnd ℂ (Circle.exp u : ℂ) * π (H u q) with hG
  have hd : ∀ u, HasDerivAt G 0 u := by
    intro u
    have hπd : HasDerivAt (fun u => π (H u q)) (Complex.I * π (H u q)) u := by
      have h1 := ((hsm _ (hoff u q hq)).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp u
        (hΘc q u)
      have h2 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ) (hasMFDerivAt_iff_hasFDerivAt.1 h1)
      refine h2.congr_deriv ?_
      show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (H u q) ((1 : ℝ) • v (H u q)) = _
      rw [one_smul]
      exact hvπ _ (hoff u q hq)
    have he : HasDerivAt (fun u : ℝ => starRingEnd ℂ (Circle.exp u : ℂ))
        (-Complex.I * starRingEnd ℂ (Circle.exp u : ℂ)) u := by
      have hce : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ))
          ((Circle.exp u : ℂ) * Complex.I) u := by
        simpa [Circle.coe_exp] using
          ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).cexp
      refine (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        hce).congr_deriv ?_
      simp [mul_comm]
    refine (he.mul hπd).congr_deriv ?_
    ring
  have hconst : G t = G 0 := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  have h0 : G 0 = π q := by simp [hG, hH, hΘ0]
  rw [h0, hG] at hconst
  show π (H t q) = _
  rw [← hconst, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  simp

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The complement of a link with a tube in a connected manifold is connected. -/
theorem isPreconnected_compl_binding [ConnectedSpace M] [T2Space M] (T : Knot.Tube L) :
    IsPreconnected (⋃ i, range (L i))ᶜ := by
  set B := ⋃ i, range (L i) with hB
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdis
  let A : Fin n → Set M := fun i => T i '' (univ ×ˢ {w : ℂ | w ≠ 0})
  have hAB : ∀ i, A i ⊆ Bᶜ := by
    rintro i _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact notMem_iUnion_range_of_ne_zero T i t hw
  have hA : ∀ i, A i ⊆ U ∨ A i ⊆ V := fun i => by
    have hpc : IsPreconnected (univ ×ˢ {w : ℂ | w ≠ 0} : Set (ℝ × ℂ)) :=
      isPreconnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isConnected.isPreconnected
    refine isPreconnected_iff_subset_of_disjoint.1 (hpc.image _ (T.continuous i).continuousOn)
      U V hU hV ((hAB i).trans hcov) ?_
    exact subset_eq_empty (inter_subset_inter_left _ (hAB i)) hdis
  have hfull : ∀ i q, q ∈ range (T i) → q ∈ B ∨ q ∈ A i := by
    rintro i _ ⟨⟨t, w⟩, rfl⟩
    by_cases hw : w = 0
    · exact Or.inl (hw ▸ mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)
    · exact Or.inr ⟨(t, w), ⟨trivial, hw⟩, rfl⟩
  let ext : Set M → Set M := fun W => (W ∩ Bᶜ) ∪ ⋃ i ∈ {i | A i ⊆ W}, range (T i)
  have hopen : ∀ W, IsOpen W → IsOpen (ext W) := fun W hW =>
    (hW.inter L.isClosed_carrier.isOpen_compl).union
      (isOpen_biUnion fun i _ => (T.isOpenMap i).isOpen_range)
  have hext : ∀ W, ext W ∩ Bᶜ ⊆ W := by
    rintro W q ⟨h | h, hq⟩
    · exact h.1
    · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 h
      exact hi ((hfull i q hqi).resolve_left hq)
  have hunion : ext U ∪ ext V = univ := eq_univ_of_forall fun q => by
    by_cases hq : q ∈ B
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
      rcases hA i with h | h
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, h, (s, 0), T.core i s⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, h, (s, 0), T.core i s⟩))
    · rcases hcov hq with h | h
      · exact Or.inl (Or.inl ⟨h, hq⟩)
      · exact Or.inr (Or.inl ⟨h, hq⟩)
  have hinter : ext U ∩ ext V = ∅ := by
    refine eq_empty_of_forall_notMem fun q ⟨h, h'⟩ => ?_
    by_cases hq : q ∈ B
    · obtain ⟨i, hi, ⟨t, w⟩, hw⟩ := mem_iUnion₂.1 (h.resolve_left fun h => h.2 hq)
      obtain ⟨j, hj, ⟨t', w'⟩, hw'⟩ := mem_iUnion₂.1 (h'.resolve_left fun h => h.2 hq)
      obtain ⟨rfl, -, -⟩ := T.injective (hw.trans hw'.symm)
      have ha : T i (0, 1) ∈ A i := ⟨(0, 1), ⟨trivial, one_ne_zero⟩, rfl⟩
      exact (hdis.subset ⟨hAB i ha, hi ha, hj ha⟩ : False)
    · exact (hdis.subset ⟨hq, hext U ⟨h, hq⟩, hext V ⟨h', hq⟩⟩ : False)
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ (ext U) (ext V)
      (hopen U hU) (hopen V hV) hunion.ge (by rw [univ_inter]; exact hinter) with h | h
  · exact Or.inl fun q hq => hext U ⟨h (mem_univ q), hq⟩
  · exact Or.inr fun q hq => hext V ⟨h (mem_univ q), hq⟩

/-- **The pages are connected.**  A page of an open book of a compact connected manifold with a
non-empty binding is path-connected. -/
theorem isPathConnected_page [CompactSpace M] [ConnectedSpace M] {π : M → ℂ} {T : Knot.Tube L}
    (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (c : Circle) :
    IsPathConnected ({q | π q = c} \ ⋃ i, range (L i)) := by
  obtain ⟨H, hHs, hHadd, hturn, htube⟩ := exists_pageTurn hsm hπ
  obtain ⟨hHc, hH0, hfix, hang⟩ := hturn
  set B := ⋃ i, range (L i) with hB
  have hoff : ∀ t, ∀ q ∉ B, H t q ∉ B := fun t q hq h => hq <| by
    rwa [(H t).injective ((hfix t _ h).trans rfl)] at h
  have hHz : ∀ x, H 0 x = x := hH0
  set base := T ⟨0, hn⟩ (0, (c : ℂ)) with hbase
  have hbm : base ∈ {q | π q = c} \ B := by
    refine ⟨?_, notMem_iUnion_range_of_ne_zero T _ _ (Circle.coe_ne_zero c)⟩
    show π base = c
    rw [hbase, hπ _ _ _ (Circle.coe_ne_zero c), Circle.norm_coe]
    simp
  refine ⟨base, hbm, fun {q} hq => ?_⟩
  -- the complement of the binding is path-connected
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hpc : IsPathConnected Bᶜ :=
    (L.isClosed_carrier.isOpen_compl.isConnected_iff_isPathConnected).1
      ⟨⟨base, hbm.2⟩, isPreconnected_compl_binding T⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn q hq.2 base hbm.2
  -- lift the angle of the path
  have hπc : ContinuousOn π Bᶜ := fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt
  let P : C(unitInterval, Circle) :=
    ⟨fun t => ⟨π (γ t), by simpa [Submonoid.unitSphere] using (hsm _ (hγ t)).2.1⟩,
      Continuous.subtype_mk (hπc.comp_continuous γ.continuous hγ) fun t => by
        simpa [Submonoid.unitSphere] using (hsm _ (hγ t)).2.1⟩
  have hP0 : P 0 = Circle.exp (Complex.arg (c : ℂ)) := by
    rw [Circle.exp_arg]
    exact Subtype.ext (show π (γ 0) = _ by rw [γ.source]; exact hq.1)
  obtain ⟨θ, hθ, hθ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts P (Complex.arg (c : ℂ)) hP0
  have hθe : ∀ t, (Circle.exp (θ t) : ℂ) = π (γ t) := fun t =>
    congrArg Subtype.val (congrFun hθ t)
  set δ : unitInterval → M := fun t => H (Complex.arg (c : ℂ) - θ t) (γ t) with hδ
  have hδc : Continuous δ := hHc.comp
    ((continuous_const.sub θ.continuous).prodMk γ.continuous)
  have hδm : ∀ t, δ t ∈ {q | π q = c} \ B := by
    intro t
    refine ⟨?_, hoff _ _ (hγ t)⟩
    show π ((H _).toHomeomorph (γ t)) = _
    rw [hang _ _ (hγ t), ← hθe, ← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel,
      Circle.exp_arg]
  have hδ0 : δ 0 = q := by simp [hδ, hθ0, hHz]
  -- at the other end the pages have turned a whole number of times about the binding
  have hone : δ 1 = base := by
    have h1 : (Circle.exp (θ 1) : ℂ) = c := by
      rw [hθe, γ.target]; exact hbm.1
    have h1' : Circle.exp (Complex.arg (c : ℂ) - θ 1) = 1 := by
      rw [Circle.exp_sub, Circle.exp_arg, Subtype.ext h1, div_self']
    simp only [hδ, γ.target, hbase]
    rw [htube _ _ (show ‖((0 : ℝ), (c : ℂ)).2‖ ≤ 1 from (Circle.norm_coe c).le) _, h1']
    simp
  exact (JoinedIn.symm ⟨⟨⟨δ, hδc⟩, hδ0, hone⟩, hδm⟩)

end FarFloer.Contact

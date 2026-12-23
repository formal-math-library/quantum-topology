/-
The first piece of the hierarchy of a knot is taut.
-/
import Canon.Bridge.Proofs.Knot.SurfaceGenus
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.ExteriorParts

/-!
# The first piece of the hierarchy of a knot is taut

The edge of the exterior of a knot is a torus, so each part of the edge of the first piece has the
Euler characteristic of the sheet.  A competitor is bounded by a parallel of the knot.  The
parallels form a smooth family of knots, so they all have the genus of the knot, and the competitor
has no greater Euler characteristic than a surface of least genus.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_isotopic_section`: the parallels are isotopic to the knot.
* `Canon.Sutured.IsSurfaceExterior.isTaut_of_cut`: the piece is taut.
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The longitudes of the tube are knots. -/
theorem exists_section (hX : IsSurfaceExterior F τ E φ) (w : ℂ) :
    ∃ J : Knot, J.curve = fun t => τ (Circle.exp (2 * π * t), w) := by
  let e : ℝ → Circle := fun t => Circle.exp (2 * π * t)
  have hes : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ e :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hd (t : ℝ) : HasDerivAt (fun s => (e s : ℂ)) ((e t : ℂ) * ((2 * π : ℝ) * Complex.I)) t := by
    simpa [e, Circle.coe_exp] using
      ((((hasDerivAt_id' t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I).cexp
  have hγ : ContDiff ℝ ∞ fun t => τ (e t, w) :=
    contMDiff_iff_contDiff.1 (hX.contMDiff.comp (hes.prodMk contMDiff_const))
  refine ⟨Knot.ofCurve _ hγ (fun t => ?_) (fun t h0 => ?_) fun s t hst => ?_, rfl⟩
  · simp only [e, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · -- the tube has a smooth local inverse, which reads the angle off the curve
    have hl := hX.isSeifertFramedTube.1.isLocalDiffeomorph (e t, w)
    let q : EuclideanSpace ℝ (Fin 3) → ℂ := fun v => ((hl.localInverse (toSphereThree v)).1 : ℂ)
    have hq : DifferentiableAt ℝ q (τ (e t, w)) := by
      refine MDifferentiableAt.differentiableAt ?_
      have h1 := hl.localInverse_contMDiffAt.comp (τ (e t, w)) contMDiff_toSphereThree.contMDiffAt
      exact ((contMDiff_coe_sphere.comp contMDiff_fst).contMDiffAt.comp _ h1).mdifferentiableAt
        (by simp)
    have hev : (fun s => q (τ (e s, w))) =ᶠ[𝓝 t] fun s => (e s : ℂ) := by
      filter_upwards [(hes.continuous.prodMk continuous_const).tendsto t
        hl.localInverse_eventuallyEq_left] with s hs
      exact congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) hs
    have h1 := hq.hasFDerivAt.comp_hasDerivAt (f := fun s => τ (e s, w)) t
      (hγ.differentiable (by simp) t).hasDerivAt
    rw [h0, map_zero] at h1
    simpa [Real.pi_ne_zero] using (h1.congr_of_eventuallyEq hev.symm).unique (hd t)
  · have h1 : e s = e t := congrArg Prod.fst (hX.isOpenEmbedding.injective hst)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩)
    push_cast [zsmul_eq_mul]
    nlinarith [Real.pi_pos]

/-- The longitudes of the tube are isotopic to the knot. -/
theorem exists_isotopic_section (hX : IsSurfaceExterior F τ E φ) (w : ℂ) :
    ∃ J : Knot, K.1.IsIsotopic J.1 ∧
      J.1.sphereImage = range fun z => toSphereThree (τ (z, w)) := by
  choose J hJ using hX.exists_section
  have hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ (Circle.exp (2 * π * x.2), x.1 • w) :=
    contMDiff_iff_contDiff.1 (hX.contMDiff.comp ((contMDiff_circleExp.comp
      (contDiff_const.mul contDiff_snd).contMDiff).prodMk
        (contDiff_fst.smul contDiff_const).contMDiff))
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family (n := 1) (a := 0) (b := 1)
    (H := fun _ u t => τ (Circle.exp (2 * π * t), u • w)) (fun _ => hsm) fun u _ =>
      ⟨(J (u • w)).1, finCongr (J (u • w)).2.symm, fun i => by
        rw [Subsingleton.elim i 0]
        exact hJ (u • w)⟩
  refine ⟨K.move ψ, K.isIsotopic_move ψ, ?_⟩
  have hexp (z : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
    ⟨Complex.arg z / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  have hK : K.1.image = range fun z => τ (z, 0) := by
    refine image_injective.2 toSphereThree_injective ?_
    rw [← range_comp]
    exact hX.isSeifertFramedTube.1.range_core.symm
  have hm : (K.move ψ).1.image = ψ.toFun 1 '' K.1.image := (image_iUnion.trans
    (iUnion_congr fun i => (range_comp (ψ.toFun 1) (K.1.curve i)).symm)).symm
  rw [Link.sphereImage, hm, hK, ← range_comp, ← range_comp]
  refine congrArg range (funext fun z => ?_)
  obtain ⟨t, rfl⟩ := hexp z
  have := hψ 0 t
  rw [zero_smul, one_smul] at this
  exact congrArg toSphereThree this

/-- The exterior cut along the sheet of a surface of least genus, with a parallel of the knot as its
one suture, is taut if spheres in it bound balls. -/
theorem isTaut_of_cut (hX : IsSurfaceExterior F τ E φ) {h : ℕ} (hh : K.1.HasSeifertGenus h)
    (hg : F.HasGenus h) {ε : ℝ} {P₀ : Piece SphereThree}
    (hadm : E.IsAdmissibleWidth φ ε) (hheight : P₀.height = E.cutHeight φ ε)
    (hsign : ∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
      (P₀.sign x = 0 ↔ E.cutSign φ x = 0))
    {w : ℂ} (hsut : P₀.sutures = range fun z => toSphereThree (τ (z, w)))
    (hb : Chartwise.SpheresBoundBalls {x | 0 < P₀.height x}) : P₀.IsTaut := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- a Seifert surface of genus `k` has Euler characteristic `1 - 2 * k`
  have hχ {L : Knot} {G : SeifertSurface L.1} {k : ℕ} (hk : G.HasGenus k) :
      HasEulerChar G.carrier (1 - 2 * (k : ℤ)) := by
    have := (G.isSurfaceOfType_carrier L.2 hk).hasEulerChar one_pos
    rwa [show surfaceEulerChar k 1 = 1 - 2 * (k : ℤ) by simp [surfaceEulerChar]; ring] at this
  have hsheet : eulerCharacteristic (E.sheet φ) = 1 - 2 * (h : ℤ) := by
    obtain ⟨e⟩ := hX.nonempty_homeomorph_sheet
    exact ((hχ hg).of_homeomorph e.symm).eulerCharacteristic_eq
  obtain ⟨hcp, hcm⟩ := hadm.eulerCharacteristic_cut hX.isSheet (ManifoldOrientation.sphere 3)
  rw [hX.eulerCharacteristic_rPlus, zero_add, hsheet] at hcp
  rw [← hX.balanced, hX.eulerCharacteristic_rPlus, zero_add, hsheet] at hcm
  have hedge : P₀.edge = {z | E.cutHeight φ ε z = 0} := by rw [← hheight]; rfl
  have hp : eulerCharacteristic P₀.rPlus = 1 - 2 * (h : ℤ) := by
    rw [show P₀.rPlus = {z | E.cutHeight φ ε z = 0 ∧ 0 ≤ E.cutSign φ z} from ?_, hcp]
    ext x
    refine ⟨fun hx => ⟨hedge.le hx.1, ?_⟩, fun hx => ⟨hedge.ge hx.1, ?_⟩⟩
    · rcases hx.2.lt_or_eq with h' | h'
      exacts [((hsign x hx.1).1.1 h').le, ((hsign x hx.1).2.1 h'.symm).ge]
    · rcases hx.2.lt_or_eq with h' | h'
      exacts [((hsign x (hedge.ge hx.1)).1.2 h').le, ((hsign x (hedge.ge hx.1)).2.2 h'.symm).ge]
  have hm : eulerCharacteristic P₀.rMinus = 1 - 2 * (h : ℤ) := by
    rw [show P₀.rMinus = {z | E.cutHeight φ ε z = 0 ∧ E.cutSign φ z ≤ 0} from ?_, hcm]
    ext x
    exact ⟨fun hx => ⟨hedge.le hx.1, not_lt.1 fun h' => hx.2.not_gt ((hsign x hx.1).1.2 h')⟩,
      fun hx => ⟨hedge.ge hx.1, not_lt.1 fun h' =>
        hx.2.not_gt ((hsign x (hedge.ge hx.1)).1.1 h')⟩⟩
  refine ⟨hb, hp.trans hm.symm, fun g hg' => ?_⟩
  rw [hp]
  obtain ⟨J, hKJ, hJim⟩ := hX.exists_isotopic_section w
  have hJ : J.1.sphereImage = {x | P₀.height x = 0 ∧ g x = 0} := by
    rw [hJim, ← hsut]
    exact Set.ext fun x => and_congr_right fun hx => (hg'.zero_iff x hx).symm
  have hneg : P₀.height (toSphereThree (τ (1, 0))) < 0 := not_le.1 fun h0 => by
    have h1 : 0 < E.height (toSphereThree (τ (1, 0))) :=
      (E.cutHeight_nonneg_subset hadm.1 (hheight ▸ h0)).1
    rw [hX.height_tube 1 0 (by simp)] at h1
    norm_num at h1
  have hs : toSphereThree (τ (1, w)) ∈ P₀.sutures := hsut.ge ⟨1, rfl⟩
  have hconn : IsPreconnected P₀.sutures := hsut ▸ isPreconnected_range
    (continuous_toSphereThree.comp (hX.contMDiff.continuous.comp (by fun_prop)))
  obtain ⟨G, ⟨e⟩⟩ := Knot.exists_surface_of_level P₀.isCompactSide.contMDiff hg'.contMDiff
    hg'.regular hg'.transverse hJ hneg (hJim.ge ⟨1, rfl⟩)
  obtain ⟨k, hk⟩ := G.exists_genus
  have hle : h ≤ k := (hKJ.hasSeifertGenus hh).2 ⟨G, hk⟩
  exact hg'.eulerCharacteristic_le_of_component isOrientableManifold_sphere hconn hs
    (((hχ hk).of_homeomorph e).eulerCharacteristic_eq.trans_le (by omega))

end Canon.Sutured.IsSurfaceExterior

end

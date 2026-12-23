/-
The cover of a slice disc's double branched cover fills a corner of the closed model.
-/
import Canon.Lemmas.CassonGordon.Model.Filling
import Canon.Lemmas.CassonGordon.Model.SquareCorners
import Canon.Lemmas.CassonGordon.SliceCover.CoverSmooth
import Canon.Lemmas.CassonGordon.SliceCover.Data
import Canon.Lemmas.Manifold.SphereCone

/-!
# The filling given by the cover of a slice disc

The end of the cyclic cover of the double branched cover of a slice disc is the cylinder over the
space induced from the sphere along the character on the rotations of the lens space: the map
`[g, u] ↦ g • s u` by the lift `s` of the sphere is a homeomorphism onto the base of the end.
With the smooth part of the cover this is a filling for the rotations at the corners of the square
of the Fermat surface.

## Main results

* `CassonGordon.isLocalDiffeomorphAt_logPolar`: polar coordinates with logarithmic radius.
* `CassonGordon.SliceCoverData.exists_filling`.
-/

open scoped Manifold ContDiff
open Metric Set Function Topology AlgebraicTopology Multiplicative

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace CassonGordon

/-- `v ↦ (v / ‖v‖, log ‖v‖)` is a local diffeomorphism off the origin. -/
theorem isLocalDiffeomorphAt_logPolar (u₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (fun z => (Manifold.SphereCone.radial u₀ z, Real.log ‖z‖)) v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hnorm : ∀ b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ,
      ‖Real.exp b.2 • (b.1 : EuclideanSpace ℝ (Fin 4))‖ = Real.exp b.2 := fun b => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  let Ψ : PartialDiffeomorph (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 4))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) ∞ :=
    { toFun := fun z => (Manifold.SphereCone.radial u₀ z, Real.log ‖z‖)
      invFun := fun b => Real.exp b.2 • (b.1 : EuclideanSpace ℝ (Fin 4))
      source := {z | z ≠ 0}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun b _ =>
        show _ ≠ 0 from smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere _)
      left_inv' := fun z hz => by
        show Real.exp (Real.log ‖z‖) •
          (Manifold.SphereCone.radial u₀ z : EuclideanSpace ℝ (Fin 4)) = z
        rw [Real.exp_log (norm_pos_iff.2 hz), Manifold.SphereCone.norm_smul_radial u₀ hz]
      right_inv' := fun b _ => by
        refine Prod.ext (Manifold.SphereCone.radial_smul u₀ (Real.exp_pos _) b.1) ?_
        show Real.log ‖_‖ = b.2
        rw [hnorm, Real.log_exp]
      open_source := isOpen_ne
      open_target := isOpen_univ
      contMDiffOn_toFun := (Manifold.SphereCone.contMDiffOn_radial (n := 3) u₀).prodMk
        (ContDiffOn.contMDiffOn fun z hz =>
          ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).contDiffWithinAt)
      contMDiffOn_invFun := (Real.contDiff_exp.contMDiff.comp contMDiff_snd |>.smul
        (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn }
  exact ⟨Ψ, hv, fun _ _ => rfl⟩

namespace SliceCoverData

open Knot.CassonGordon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {C : Knot.CutOut K}
  {N : ℕ} [NeZero N] (D : SliceCoverData C N)

omit [NeZero N] in
/-- The character which sends the generator of `ℤ/N` to the deck transformation of the
rotation. -/
theorem exists_monoidHom : ∃ φ : Multiplicative (ZMod N) →*
    Multiplicative (ZMod (D.p ^ (D.exponent + 1))), φ (ofAdd 1) = D.generator := by
  have hN : zmultiplesHom _ (toAdd D.generator) (N : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← toAdd_pow, ← toAdd_one]
    exact congrArg toAdd (orderOf_dvd_iff_pow_eq_one.1 (D.orderOf_generator.symm ▸ D.dvd_order))
  refine ⟨(ZMod.lift N ⟨zmultiplesHom _ (toAdd D.generator), hN⟩).toMultiplicative, ?_⟩
  show ofAdd (ZMod.lift N _ (1 : ZMod N)) = D.generator
  rw [← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
  rfl

/-- **The cover of the slice disc is a filling.** -/
theorem exists_filling (hN : 1 < N) :
    ∃ (φ : Multiplicative (ZMod N) →* Multiplicative (ZMod (D.p ^ (D.exponent + 1))))
      (NB : Type) (_ : TopologicalSpace NB) (_ : T2Space NB) (_ : SigmaCompactSpace NB)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) NB) (_ : IsManifold (𝓡 4) ∞ NB)
      (_ : MulAction (Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) NB),
      φ (ofAdd 1) = D.generator ∧
        Nonempty (Filling φ (SquareSurface.cornerRot N (2 : ZMod N)) D.Cover NB) := by
  have : NeZero (D.p ^ (D.exponent + 1)) := ⟨pow_ne_zero _ D.prime_p.ne_zero⟩
  obtain ⟨φ, hφ⟩ := D.exists_monoidHom
  obtain ⟨Cb, UC, -, -, hUCo, hUC, hCUC, -, NB, _, _, _, _, _, _, hsm, eN, heN, heNg, heNr,
    hlift⟩ := exists_coverSmooth C D.isClosedEmbedding_plane D.mem_range_plane_iff
      D.isCoveringMap_double D.isOpenEmbedding_endMap D.proj_endMap D.range_endMap
      D.natCard_preimage_double D.isQuotientCoveringMap_cover D.isLocalDiffeomorph_lens
  set R := SquareSurface.cornerRot N (2 : ZMod N)
  let L := ↥(coverFibre D.isQuotientCoveringMap_cover (endSection D.endMap))
  -- the point of the sphere of `ℂ²` with given real coordinates
  let ζ : RotSphere R → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun u => Manifold3.coordSphere.symm u
  have hζc : Continuous ζ := Manifold3.coordSphere.symm.continuous
  have hζi : Injective ζ := Manifold3.coordSphere.symm.injective
  have hζs : Surjective ζ := Manifold3.coordSphere.symm.surjective
  have hrot : ∀ u : RotSphere R, ζ (ofAdd (1 : ZMod N) • u) = lensRotation N (ζ u) := fun u => by
    have h1 : ZMod.toCircle (1 : ZMod N) = Circle.exp (2 * Real.pi / N) := by
      rw [← Int.cast_one, Circle.ext_iff, ZMod.toCircle_intCast, Circle.coe_exp]
      push_cast
      ring_nf
    have h2 : ZMod.toCircle ((2 : ZMod N) * 1) = Circle.exp (2 * Real.pi / N) ^ (2 : ℤ) := by
      rw [mul_one, ← one_add_one_eq_two, AddChar.map_add_eq_mul, h1, zpow_two]
    refine Subtype.ext ?_
    show Manifold3.coordIsometry.symm (Manifold3.realRot (ZMod.toCircle (1 : ZMod N))
      (ZMod.toCircle ((2 : ZMod N) * 1)) u.vec) = _
    rw [h1, h2]
    exact Manifold3.coordIsometry.symm_apply_apply _
  let σ : RotSphere R → L := fun u => D.endLift (ζ u)
  have hσc : Continuous σ := D.endLift.continuous.comp hζc
  have hpow : ∀ h : Multiplicative (ZMod N), ∃ n : ℕ, ofAdd (1 : ZMod N) ^ n = h := fun h =>
    ⟨(toAdd h).val, toAdd.injective (by simp)⟩
  have hσ : ∀ (h : Multiplicative (ZMod N)) u, σ (h • u) = φ h • σ u := fun h u => by
    obtain ⟨n, rfl⟩ := hpow h
    induction n with
    | zero => simp [one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul, map_mul, mul_smul, ← ih, hφ]
      show D.endLift (ζ _) = _
      rw [hrot, D.endLift_lensRotation]
  have hiter : ∀ (n : ℕ) (u : RotSphere R),
      ζ (ofAdd (1 : ZMod N) ^ n • u) = (lensRotation N)^[n] (ζ u) := fun n u => by
    induction n with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ n ih => rw [pow_succ', mul_smul, hrot, ih, iterate_succ_apply']
  have hfree : ∀ (g : Multiplicative (ZMod (D.p ^ (D.exponent + 1)))) (b : D.Cover),
      g • b = b → g = 1 := fun g b h =>
    D.isQuotientCoveringMap_cover.isCancelSMul.right_cancel' g 1 b (by rwa [one_smul])
  -- the base of the end
  let Ψ₀ : Induced φ (RotSphere R) → L := fun z => Induced.index z • σ (Induced.proj z)
  have hΨ₀ : Continuous Ψ₀ := continuous_iff_continuousAt.2 fun z => by
    refine ((Induced.isOpenEmbedding_mk (Induced.index z)).continuousAt_iff
      (x := Induced.proj z)).1 (Continuous.continuousAt ?_)
    exact (((continuous_const_smul (Induced.index z)).comp
      (continuous_subtype_val.comp hσc)).subtype_mk _ :)
  have hΨ₁ : ∀ z z' : Induced φ (RotSphere R), MulAction.orbitRel (Multiplicative (ZMod N)) _ z z' →
      Ψ₀ z = Ψ₀ z' := by
    rintro _ z' ⟨h, rfl⟩
    show (Induced.index z' * (φ h)⁻¹) • σ (h • Induced.proj z') = _
    rw [hσ, smul_smul, inv_mul_cancel_right]
  let Ψ : InducedQuotient φ (RotSphere R) → L := Quotient.lift Ψ₀ hΨ₁
  have hΨclass : ∀ g u, Ψ (inducedClass φ g u) = g • σ u := fun g u => rfl
  have hΨc : Continuous Ψ := hΨ₀.quotient_lift hΨ₁
  have hΨg : ∀ g l, Ψ (g • l) = g • Ψ l := fun g l => by
    obtain ⟨g', u, rfl⟩ := exists_inducedClass_eq l
    rw [smul_inducedClass, hΨclass, hΨclass, mul_smul]
  have hΨs : Surjective Ψ := fun l => by
    obtain ⟨y, hy⟩ := D.surjective_lens (D.fibreMap l)
    obtain ⟨g, hg⟩ := (D.fibreMap_eq_iff l (D.endLift y)).1 (by rw [D.fibreMap_endLift, hy])
    obtain ⟨u, rfl⟩ := hζs y
    exact ⟨inducedClass φ g u, hg⟩
  have hΨi : Injective Ψ := fun l l' e => by
    obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
    obtain ⟨g', u', rfl⟩ := exists_inducedClass_eq l'
    rw [hΨclass, hΨclass] at e
    have e' : σ u = (g⁻¹ * g') • σ u' := by rw [mul_smul, ← e, inv_smul_smul]
    have h1 : D.lens (ζ u') = D.lens (ζ u) := by
      rw [← D.fibreMap_endLift, ← D.fibreMap_endLift, eq_comm]
      exact (D.fibreMap_eq_iff _ _).2 ⟨_, e'.symm⟩
    obtain ⟨n, hn⟩ :=
      exists_iterate_lensRotation_eq (π := D.lens) hN D.lens_eq_iff _ _ h1
    set h := ofAdd (1 : ZMod N) ^ n
    have hu : h • u' = u := hζi ((hiter n u').trans hn)
    refine inducedClass_eq_iff.2 ⟨h, ?_, hu⟩
    have h3 : φ h = g⁻¹ * g' := by
      refine inv_mul_eq_one.1 (hfree ((φ h)⁻¹ * (g⁻¹ * g')) (σ u' : D.Cover) ?_)
      have h4 : ((φ h)⁻¹ * (g⁻¹ * g')) • σ u' = σ u' := by
        rw [mul_smul, ← e', ← hu, hσ, inv_smul_smul]
      exact congrArg Subtype.val h4
    rw [h3, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have : T2Space L := inferInstanceAs (T2Space
    ↥(D.cover ⁻¹' range (endSection D.endMap)))
  let Ψh : InducedQuotient φ (RotSphere R) ≃ₜ L :=
    hΨc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hΨi, hΨs⟩)
  have himg : ∀ s : Set ℝ,
      (fun p : InducedQuotient φ (RotSphere R) × ℝ => D.coverEnd (Ψ p.1, p.2)) '' (univ ×ˢ s) =
        D.coverEnd '' (univ ×ˢ s) := fun s => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨_, ⟨trivial, hp⟩, rfl⟩
    · rintro _ ⟨⟨l, t⟩, ⟨-, hp⟩, rfl⟩
      obtain ⟨l', rfl⟩ := hΨs l
      exact ⟨(l', t), ⟨trivial, hp⟩, rfl⟩
  -- the end in the smooth part
  obtain ⟨e', he', hee'⟩ := hlift
    (D.coverEnd.comp ((D.endLift.comp ContinuousMap.fst).prodMk ContinuousMap.snd)) fun y t => by
      show D.cover (D.coverEnd (D.endLift y, t)) = _
      rw [D.cover_coverEnd, D.fibreMap_endLift]
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨φ, NB, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hφ, ⟨{
    orientation := D.orientation
    isOrientation := D.isOrientation_orientation
    mapsOrientation_smul := fun g f hf => by
      rw [show f = ((Homeomorph.smul g : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) from
        ContinuousMap.ext hf]
      exact D.mapsOrientation_smul g
    free := hfree
    cylinder := fun p => D.coverEnd (Ψ p.1, p.2)
    isCylinderEnd := ⟨D.isOpenEmbedding_coverEnd.comp
        (Ψh.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
      fun t => himg (Ici t) ▸ D.isClosed_tail t, fun t => himg (Ioi t) ▸ D.isCompact_core t⟩
    cylinder_smul := fun g l t => by
      show D.coverEnd (Ψ (g • l), t) = g • D.coverEnd (Ψ l, t)
      rw [hΨg, D.coverEnd_smul]
    incl := eN
    isOpenEmbedding_incl := heN
    incl_smul := heNg
    contMDiff_smul := hsm
    singularNhd := UC
    isOpen_singularNhd := hUCo
    eq_one_of_mem := hUC
    exists_smul_mem := fun z hz => hCUC z (by rwa [heNr, mem_compl_iff, not_not] at hz)
    endPoint := fun v => e' (Manifold3.coordSphere.symm (Manifold.SphereCone.radial u₀ v),
      Real.log ‖v‖)
    isLocalDiffeomorphAt_endPoint := fun v hv =>
      ((isLocalDiffeomorphAt_logPolar u₀ hv).comp _ _
        ((Manifold3.coordSphere.symm.isLocalDiffeomorph _).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _))).comp _ _ (he' _)
    incl_endPoint := fun u t => ?_ }⟩⟩
  have h1 : Manifold.SphereCone.radial u₀ (polarPoint (u, t)) = u :=
    Manifold.SphereCone.radial_smul u₀ (Real.exp_pos t) _
  rw [hee', h1, norm_polarPoint, Real.log_exp, hΨclass, one_smul]
  rfl

end SliceCoverData

end CassonGordon

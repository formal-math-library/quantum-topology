/-
A surgery presentation whose meridians a given class does not kill.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFields
import Canon.Bridge.Proofs.CGP.Torsion.ValueExists
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.Characters
import Canon.Bridge.Proofs.Export.CGP.MeridianHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists

/-!
# A presentation for the surgery formula

A closed connected oriented three-manifold with a non-zero homomorphism `p` on its first homology
is surgery on a framed link whose meridians have classes off the kernel of `p`; so they have
infinite order, and every field without zeros has a charge.  The gluing is a surgery map of the
tube in the 3-sphere onto the copy, whose meridian circles represent the classes.  These are
the hypotheses of the surgery formula for the maximal abelian torsion.

* `Canon.SpatialFramedLink.hasTubeFramings_of_straight`: straight tubes realise the framings.
* `SmoothEulerStructure.exists_surgery_presentation`: the data of the formula.
-/

open CategoryTheory AlgebraicTopology Topology Set Complex
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Canon.SpatialFramedLink

/-- Open tubes which are straight along a positive multiple of the framings realise the framing
numbers. -/
theorem hasTubeFramings_of_straight {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 < ε)
    (hτ : L.toLink.IsOpenTubeFamily τ)
    (hline : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1,
      τ i (t, (s : ℂ)) = L.curve i t + (s * ε) • L.framing i t) :
    L.toLink.HasTubeFramings τ L.framingNumber := by
  have hvec : ∀ i t, Link.tubeVector τ i t = ε • L.framing i t := fun i t => by
    have h1 : HasDerivAt (fun x : ℝ => τ i (t, (x : ℂ))) (Link.tubeVector τ i t) 0 :=
      ((hτ.smooth i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    have h2 : HasDerivWithinAt (fun x : ℝ => τ i (t, (x : ℂ))) (ε • L.framing i t)
        (Icc 0 1) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const ε).smul_const (L.framing i t)).const_add
        (L.curve i t)
      rw [one_mul] at this
      exact this.hasDerivWithinAt.congr (fun x hx => hline i t x hx)
        (hline i t 0 (left_mem_Icc.2 zero_le_one))
    exact (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
      h1.hasDerivWithinAt h2
  refine Link.hasTubeFramings_of_hasPushOffLinking hτ fun i => ?_
  rw [show Link.tubeVector τ i = _ from funext (hvec i)]
  exact (L.hasPushOffLinking_framingNumber i).smul_pos hε

end Canon.SpatialFramedLink

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The data of the surgery formula.**  For a non-zero homomorphism `p` on `H₁(M)` there is a
presentation of `M` by a framed link, with the classes `μ i` of its meridians off the kernel of
`p` and with a charge for every field without zeros. -/
theorem exists_surgery_presentation (o : Manifold.Orientation (𝓡 3) M)
    (p : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ) (hp : p ≠ 0) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace X.carrier)
      (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (L : Canon.SpatialFramedLink)
      (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
      (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      L.numComponents ≠ 0 ∧
      Canon.IsOrientationPreserving X.orientation o.toOther e ∧
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      (∃ hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ,
        Manifold3.IsSurgeryMap (_root_.Manifold.sphereOrientation 3)
          (Knot.Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere 0 1
          (_root_.Manifold.Orientation.ofOther X.orientation) ψ ∧
        ∀ i, ∃ γ : C(Circle, ↥L.toLink.imageᶜ),
          Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ ∧
          ∀ z : Circle, Canon.toSphereThree (γ z) =
            (Knot.Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere i (0, (z : ℂ))) ∧
      (∀ i (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, X.carrier)),
        Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) univ γ →
        (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) →
          μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ')))))) ∧
      (∀ i, p (μ i) ≠ 0) ∧
      ∀ (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u),
        ∃ k, L.toLink.HasCharge X.orientation τ ψ σ (pullField e u hu) k := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let A := ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)
  obtain ⟨X, e, he⟩ := CGP.exists_smallModel o
  have : ConnectedSpace X.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  -- the level times `i`, read modulo two
  have hlin : ∀ f : A →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), ∃ g : A →ₗ[ℤ]
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), ∀ a, g a = f a := fun f =>
    ⟨{ toFun := f
       map_add' := f.map_add
       map_smul' := fun n a => (congrArg f (int_smul_eq_zsmul _ n a)).trans (map_zsmul f n a) },
      fun _ => rfl⟩
  obtain ⟨g, hg⟩ := hlin (((QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))).comp
    (AddMonoidHom.mulRight I)).comp ((Int.castAddHom ℂ).comp p))
  have hinj : ∀ a, g a = 0 → p a = 0 := fun a h => by
    rw [hg, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq_zero_iff _).1 h)
    have := congrArg Complex.im hn
    simpa using this.symm
  obtain ⟨w, hw⟩ := CGP.kronecker_one_surjective (M := M) _ g
  have hw0 : w ≠ 0 := fun h => hp (AddMonoidHom.ext fun a => hinj a (by
    rw [← hw, h, map_zero, LinearMap.zero_apply]))
  obtain ⟨c, hc0, hc⟩ := CGP.exists_loopClass e hw0
  obtain ⟨L, τ, ε, ψ, σ, hn, -, hε, hline, hpos, hgl, hval⟩ :=
    Canon.ColouredTriple.exists_cube_gluing X hc0
  have hτ := Canon.SpatialFramedLink.hasTubeFramings_of_straight hε hgl.tubes hline
  let j : C(↥(L.toLink.image)ᶜ, X.carrier) :=
    ⟨fun x => ψ (Canon.toSphereThree (x : EuclideanSpace ℝ (Fin 3))),
      continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
        (hgl.exterior_localDiffeomorph _ fun h => x.2
          (Canon.toSphereThree_injective.mem_set_image.1 h)).contMDiffAt.continuousAt
        (Canon.continuous_toSphereThree.comp continuous_subtype_val).continuousAt⟩
  choose γ hγ using fun i => hgl.tubes.exists_isMeridianLoop i
  let cls : C(Circle, X.carrier) → A := fun δ =>
    Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ δ)))))
  set o₀ := _root_.Manifold.Orientation.ofOther X.orientation
  have hg₀ : L.toLink.IsSurgeryGluing o₀.toOther τ ψ σ := by
    rwa [_root_.Manifold.Orientation.toOther_ofOther]
  refine ⟨X, inferInstance, e, L, τ, ψ, σ, fun i => cls (j.comp (γ i)), hn, he, hτ,
    ⟨hgl, Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing hg₀ hpos, fun i => ?_⟩,
    fun i δ δ' hδ hδ' => ?_, fun i h0 => ?_, fun u hu => hgl.exists_hasCharge _⟩
  · obtain ⟨δ, hδ, hδτ⟩ := hgl.tubes.exists_isMeridianLoop_tubeSign i
    refine ⟨δ, hδ, fun z => ?_⟩
    show Canon.toSphereThree (δ z : EuclideanSpace ℝ (Fin 3)) =
      Knot.stereoInv (τ i ((2 * Real.pi)⁻¹ * 0, (z : ℂ)))
    rw [hδτ, hgl.tubes.tubeSign_eq_one hpos i, one_mul, mul_zero, Knot.toSphereThree_eq_stereoInv]
  · rw [show δ' = j.comp δ from ContinuousMap.ext hδ']
    -- homomorphisms to `ℂ/2ℤ` separate classes
    refine sub_eq_zero.1 (by_contra fun hne => ?_)
    obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
    let ι : AddCircle (1 : ℚ) →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
      QuotientAddGroup.lift _ ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))).comp
        ((AddMonoidHom.mulLeft 2).comp (Rat.castHom ℂ).toAddMonoidHom)) fun x hx => by
          obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
          exact (QuotientAddGroup.eq_zero_iff _).2
            (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp [mul_comm]⟩)
    obtain ⟨f, hf⟩ := hlin (ι.comp χ)
    obtain ⟨v, hv⟩ := CGP.kronecker_one_surjective (M := M) _ f
    obtain ⟨d, hd⟩ := singularCohomologyB.exists_loopHomologyHom ⟨e, e.continuous⟩ v
    have key : ∀ δ : C(Circle, X.carrier), f (cls δ) = d (Canon.loopHomologyClass δ) := fun δ =>
      (by rw [← hv]; exact (Canon.kronecker_loopClass v _).trans (hd δ).symm)
    refine hχ ?_
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (χ (cls (j.comp (γ i)) - cls (j.comp δ)))
    have h1 : f (cls (j.comp (γ i)) - cls (j.comp δ)) = 0 := by
      rw [map_sub, key, key, ← Canon.singularHomologyMap_loopHomologyClass j,
        ← Canon.singularHomologyMap_loopHomologyClass j,
        Export.loopHomologyClass_meridian_eq hgl.tubes i (hγ i) hδ, sub_self]
    replace h1 : ι (χ (cls (j.comp (γ i)) - cls (j.comp δ))) = 0 := (hf _).symm.trans h1
    rw [← hq] at h1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h1)
    show χ _ = 0
    rw [← hq]
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
    refine Rat.cast_injective (α := ℂ) (mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_)
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, eq_ratCast] at hn
    rw [← hn]
    simp [mul_comm]
  · obtain ⟨γ₀, γ₀', hγ₀, hγ₀', hne⟩ := hval i
    refine hne ?_
    rw [show γ₀' = j.comp γ₀ from ContinuousMap.ext hγ₀',
      ← Canon.singularHomologyMap_loopHomologyClass j,
      Export.loopHomologyClass_meridian_eq hgl.tubes i hγ₀ (hγ i),
      Canon.singularHomologyMap_loopHomologyClass j, hc (j.comp (γ i))]
    refine (Canon.kronecker_loopClass w _).symm.trans ?_
    rw [hw, hg]
    show QuotientAddGroup.mk ((p _ : ℂ) * I) = _
    rw [show p (cls (j.comp (γ i))) = 0 from h0]
    simp

end SmoothEulerStructure

end

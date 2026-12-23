import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Bridge.Proofs.SpinModular.FrameClasses.FrameBundle
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Meridian

/-!
# Generalised spin structures read on surgery gluings

A generalised spin structure is a class on the positive frames with its spin character as value
on the turns.  When the structure lives on the result of surgery along a tube in the sphere, its
values on the positive meridians are the values that the class has on a gluing along any isotopic
link of space, and pull-backs of structures are pulled back classes.

## Main definitions

* `SpinModular.structureEquiv`: the bijection of structures and classes.

## Main results

* `SpinModular.exists_meridianGluing`
* `SpinModular.exists_gluing_isMeridianValue_iff`
* `SpinModular.pullbackClass_of_isPullback`
* `SpinModular.natCard_sphereStructure`
-/

noncomputable section

open Module Set Function Metric Filter
open scoped Manifold ContDiff Real Topology

universe w

namespace SpinModular

open Canon
open Canon.Skein.FrameParity (E3)
open Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {G : Type*} [CommGroup G] {c : G}

/-- Generalised spin structures are the classes on the positive frames with the value of the
spin character on the turns. -/
def structureEquiv [ConnectedSpace M] (p₀ : Manifold.OrientedFrameBundle o) :
    Manifold.GeneralisedSpinStructure o p₀ c ≃
      {s : singularHomology 1 (PositiveFrames o.toOther 3) →+ Additive G //
        ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = Additive.ofMul c} :=
  (frameClassEquiv finrank_euclideanSpace_fin p₀).subtypeEquiv fun ξ =>
    rotation_iff_planeTurn finrank_euclideanSpace_fin le_rfl p₀ ξ c

/-- The class of a structure has the spin character as value on turns. -/
theorem apply_planeTurn [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (γ : C(Circle, PositiveFrames o.toOther 3)) (hγ : IsPlaneTurn γ) :
    frameClassEquiv finrank_euclideanSpace_fin p₀ σ.1 (closedCurveClass γ) = Additive.ofMul c :=
  (structureEquiv p₀ σ).2 γ hγ

/-- A square one spin character is killed by two. -/
theorem ofMul_add_self (hc : c * c = 1) : Additive.ofMul c + Additive.ofMul c = 0 := by
  rw [← ofMul_mul, hc, ofMul_one]

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Manifold.Orientation (𝓡 3) M'}

/-- The class of a pulled back structure is the pulled back class. -/
theorem pullbackClass_of_isPullback [ConnectedSpace M] [ConnectedSpace M']
    {p₀ : Manifold.OrientedFrameBundle o}
    {p₀' : Manifold.OrientedFrameBundle o'} (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M')
    (hΦ : IsOrientationPreserving o.toOther o'.toOther Φ)
    {σ : Manifold.GeneralisedSpinStructure o p₀ c}
    {σ' : Manifold.GeneralisedSpinStructure o' p₀' c} (h : σ.IsPullback Φ σ') :
    frameClassEquiv finrank_euclideanSpace_fin p₀ σ.1 =
      pullbackClass Φ hΦ (frameClassEquiv finrank_euclideanSpace_fin p₀' σ'.1) := by
  have := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
  have := Manifold.SpinStructureB.pathConnectedSpace_frames p₀'
  refine addMonoidHom_ext_closedCurveClass fun γ => ?_
  let e : Manifold.OrientedFrameBundle o ≃ₜ PositiveFrames o.toOther 3 :=
    Manifold.OrientedFrameBundle.otherHomeomorph finrank_euclideanSpace_fin
  let e' : Manifold.OrientedFrameBundle o' ≃ₜ PositiveFrames o'.toOther 3 :=
    Manifold.OrientedFrameBundle.otherHomeomorph finrank_euclideanSpace_fin
  let β : C(Circle, Manifold.OrientedFrameBundle o) :=
    (e.symm : C(PositiveFrames o.toOther 3, Manifold.OrientedFrameBundle o)).comp γ
  obtain ⟨β', hβ', hval⟩ := h β
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop p₀ β
  obtain ⟨a', ha'⟩ := FundamentalGroup.exists_representsLoop p₀' β'
  have h1 : ContinuousMap.comp (e : C(Manifold.OrientedFrameBundle o, PositiveFrames o.toOther 3))
      β = γ := ContinuousMap.ext fun z => e.apply_symm_apply (γ z)
  have h2 : ContinuousMap.comp (e' : C(Manifold.OrientedFrameBundle o', PositiveFrames o'.toOther 3))
      β' = (PositiveFrames.push hΦ (Φ.contMDiff.of_le (by simp))).comp γ := by
    refine ContinuousMap.ext fun z => Subtype.ext (funext fun k => ?_)
    show (β' z).1.2 (Fin.cast finrank_euclideanSpace_fin.symm k) =
      tangentMap (𝓡 3) (𝓡 3) Φ ((γ z).1 k)
    rw [(hβ' z).2]
    exact congrArg (fun f : PositiveFrames o.toOther 3 => tangentMap (𝓡 3) (𝓡 3) Φ (f.1 k))
      (DFunLike.congr_fun h1 z)
  rw [pullbackClass, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, ← h2]
  conv_lhs => rw [← h1]
  rw [frameClassEquiv_closedCurveClass _ p₀ σ.1 ha, frameClassEquiv_closedCurveClass _ p₀' σ'.1 ha',
    hval a a' ha ha']

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- Maps that agree near a point carry the tangent vectors there alike. -/
theorem tangentMap_congr_of_eventuallyEq {f g : M → M'} {x : TangentBundle (𝓡 3) M}
    (h : f =ᶠ[𝓝 x.proj] g) : tangentMap (𝓡 3) (𝓡 3) f x = tangentMap (𝓡 3) (𝓡 3) g x := by
  refine Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq ?_)
  exact congrArg (fun D : E3 →L[ℝ] E3 => D x.2) h.mfderiv_eq

variable {G₀ : Type*} [AddCommGroup G₀] {a : G₀}

/-- The class of the three-sphere, for the orientation of this library. -/
theorem existsUnique_sphereClass_toOther (ha : a + a = 0) :
    ∃! s : singularHomology 1 (PositiveFrames (Manifold.sphereOrientation 3).toOther 3) →+ G₀,
      ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = a := by
  rw [Manifold.toOther_sphereOrientation]
  exact existsUnique_sphereClass ha

/-- The three-sphere has exactly one generalised spin structure. -/
theorem natCard_sphereStructure (hc : c * c = 1)
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) :
    Nat.card (Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) q₀ c) = 1 := by
  rw [Nat.card_congr (structureEquiv q₀), Nat.card_eq_one_iff_exists]
  obtain ⟨s, hs, huniq⟩ := existsUnique_sphereClass_toOther (ofMul_add_self hc)
  exact ⟨⟨s, hs⟩, fun t => Subtype.ext (huniq t.1 t.2)⟩

section Curve

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Θ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {μ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {d : C(Circle, ↥F.toLink.complement)}

/-- Where the map of the exterior is the map of a gluing read through a diffeomorphism of the
sphere, a structure exceeds that of the sphere on loops of frames over a curve by the value of
its class on the coordinate frame along the image of the curve. -/
theorem apply_imageLoop [ConnectedSpace M] (hc : c * c = 1) {p₀ : Manifold.OrientedFrameBundle o}
    (s : Manifold.GeneralisedSpinStructure o p₀ c)
    (hg : F.toLink.IsSurgeryGluing o.toOther τ ψ σ)
    (hΘ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ)
    (hμ : ∀ z, Θ (μ z) = toSphereThree (d z).1) (hgψ : ∀ z, g =ᶠ[𝓝 (μ z)] ψ ∘ Θ)
    {q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    {σ₀ : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) q₀ →* G}
    (hσ₀ : Manifold.IsGeneralisedSpinClass c σ₀)
    (γ : C(Circle, Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)))
    (γ' : C(Circle, Manifold.OrientedFrameBundle o)) (hγ : ∀ z, (γ z).1.1 = μ z)
    (hγ' : Manifold.OrientedFrameBundle.IsImageLoop g γ γ')
    (a : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) q₀)
    (a' : FundamentalGroup (Manifold.OrientedFrameBundle o) p₀)
    (ha : FundamentalGroup.RepresentsLoop a γ) (ha' : FundamentalGroup.RepresentsLoop a' γ') :
    Additive.ofMul (s.1 a') = Additive.ofMul (σ₀ a) +
      frameClassEquiv finrank_euclideanSpace_fin p₀ s.1
        (closedCurveClass (hg.exteriorFrame.comp d)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  have hca := ofMul_add_self hc
  have hΘ'' : IsOrientationPreserving (Manifold.sphereOrientation 3).toOther
      (ManifoldOrientation.sphere 3) Θ := by
    have h := ((Manifold.sphereOrientation 3).preserves_toOther_iff
      (Manifold.sphereOrientation 3) Θ).2 hΘ
    rwa [Manifold.toOther_sphereOrientation] at h ⊢
  let eS : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3) ≃ₜ
      PositiveFrames (Manifold.sphereOrientation 3).toOther 3 :=
    Manifold.OrientedFrameBundle.otherHomeomorph finrank_euclideanSpace_fin
  let eM : Manifold.OrientedFrameBundle o ≃ₜ PositiveFrames o.toOther 3 :=
    Manifold.OrientedFrameBundle.otherHomeomorph finrank_euclideanSpace_fin
  let P := PositiveFrames.push (n := 3) hΘ'' (Θ.contMDiff.of_le (by simp))
  obtain ⟨s₁, hs₁, -⟩ := existsUnique_sphereClass hca
  have hsΘ : frameClassEquiv finrank_euclideanSpace_fin q₀ σ₀ =
      s₁.comp (singularHomologyMap 1 P) :=
    (existsUnique_sphereClass_toOther hca).unique
      ((rotation_iff_planeTurn finrank_euclideanSpace_fin le_rfl q₀ σ₀ c).1 hσ₀) fun δ hδ => by
        rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
        exact hs₁ _ (hδ.push hΘ'' _)
  let β : C(Circle, PositiveFrames (ManifoldOrientation.sphere 3) 3) :=
    P.comp ((eS : C(_, _)).comp γ)
  let β' : C(Circle, PositiveFrames o.toOther 3) := (eM : C(_, _)).comp γ'
  have hproj : ∀ z k, ((γ z).1.2 k).proj = μ z := fun z k => by
    obtain ⟨b, -, hb⟩ := (γ z).2
    exact (congrArg Bundle.TotalSpace.proj (hb k)).trans (hγ z)
  have hβ : ∀ z k, (β' z).1 k = tangentMap (𝓡 3) (𝓡 3) ψ ((β z).1 k) := fun z k => by
    show (γ' z).1.2 (Fin.cast finrank_euclideanSpace_fin.symm k) = tangentMap (𝓡 3) (𝓡 3) ψ
      (tangentMap (𝓡 3) (𝓡 3) Θ ((γ z).1.2 (Fin.cast finrank_euclideanSpace_fin.symm k)))
    rw [(hγ' z).2]
    have hp := hproj z (Fin.cast finrank_euclideanSpace_fin.symm k)
    generalize (γ z).1.2 (Fin.cast finrank_euclideanSpace_fin.symm k) = x at hp ⊢
    have hev : g =ᶠ[𝓝 x.proj] ψ ∘ Θ := by
      rw [hp]
      exact hgψ z
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (Θ x.proj) := by
      rw [hp, hμ]
      refine (hg.exterior_localDiffeomorph _ ?_).mdifferentiableAt (by simp)
      rintro ⟨y, hy, hye⟩
      exact (d z).2 (toSphereThree_injective hye ▸ hy)
    rw [← tangentMap_comp_at x hd (Θ.mdifferentiable (by simp) _)]
    exact tangentMap_congr_of_eventuallyEq hev
  have hfoot : ∀ z, PositiveFrames.foot (ManifoldOrientation.sphere 3) 3 (β z) =
      toSphereThree (d z).1 := fun z => by
    show Θ ((γ z).1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0)).proj = _
    rw [hproj, hμ]
  have h1 := apply_tangentMap_eq_sphereClass_add hca (apply_planeTurn s) hg hs₁ β β' hβ d hfoot
  have h4 := frameClassEquiv_closedCurveClass finrank_euclideanSpace_fin p₀ s.1 ha'
  have h5 := frameClassEquiv_closedCurveClass finrank_euclideanSpace_fin q₀ σ₀ ha
  rw [hsΘ, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at h5
  rw [← h4, ← h5]
  exact h1

/-- Over a curve on which the map of the exterior is that of a gluing read through a
diffeomorphism of the sphere there is a loop of frames with an image loop. -/
theorem exists_imageLoop (hg : F.toLink.IsSurgeryGluing o.toOther τ ψ σ)
    (hΘ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ)
    (hμ : ∀ z, Θ (μ z) = toSphereThree (d z).1) (hgψ : ∀ z, g =ᶠ[𝓝 (μ z)] ψ ∘ Θ)
    (hgd : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) g (μ z)) :
    ∃ (γ : C(Circle, Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)))
      (γ' : C(Circle, Manifold.OrientedFrameBundle o)),
      (∀ z, (γ z).1.1 = μ z) ∧ Manifold.OrientedFrameBundle.IsImageLoop g γ γ' := by
  let eS : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3) ≃ₜ
      PositiveFrames (Manifold.sphereOrientation 3).toOther 3 :=
    Manifold.OrientedFrameBundle.otherHomeomorph finrank_euclideanSpace_fin
  let eM : Manifold.OrientedFrameBundle o ≃ₜ PositiveFrames o.toOther 3 :=
    Manifold.OrientedFrameBundle.otherHomeomorph finrank_euclideanSpace_fin
  have hΘi : IsOrientationPreserving (ManifoldOrientation.sphere 3)
      (Manifold.sphereOrientation 3).toOther Θ.symm := by
    have h := ((Manifold.sphereOrientation 3).preserves_toOther_iff
      (Manifold.sphereOrientation 3) Θ.symm).2 hΘ.diffeomorph_symm
    rwa [Manifold.toOther_sphereOrientation] at h ⊢
  have g₀ : (flatUnlink 0).toLink.IsSurgeryGluing (ManifoldOrientation.sphere 3)
      (fun j => j.elim0) id (fun j => j.elim0) :=
    Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _
  let d₀ : C(Circle, ↥(flatUnlink 0).toLink.complement) :=
    ⟨fun z => ⟨(d z).1, fun hm => (mem_iUnion.1 hm).choose.elim0⟩, by fun_prop⟩
  let Q := PositiveFrames.push (n := 3) hΘi (Θ.symm.contMDiff.of_le (by simp))
  have hy : ∀ z, Θ.symm (toSphereThree (d z).1) = μ z := fun z => by
    rw [← hμ, Θ.symm_apply_apply]
  refine ⟨(eS.symm : C(PositiveFrames (Manifold.sphereOrientation 3).toOther 3,
      Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))).comp
        (Q.comp (g₀.exteriorFrame.comp d₀)),
    (eM.symm : C(PositiveFrames o.toOther 3, Manifold.OrientedFrameBundle o)).comp
      (hg.exteriorFrame.comp d), hy, fun z => ⟨?_, fun k => ?_⟩⟩
  · show ψ (toSphereThree (d z).1) = g (Θ.symm (toSphereThree (d z).1))
    rw [hy, ← hμ]
    exact (hgψ z).eq_of_nhds.symm
  · let v₀ : TangentBundle (𝓡 3) E3 :=
      ⟨(d z).1, EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) 1⟩
    show tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) v₀ = tangentMap (𝓡 3) (𝓡 3) g
      (tangentMap (𝓡 3) (𝓡 3) Θ.symm (tangentMap (𝓡 3) (𝓡 3) toSphereThree v₀))
    have hS3 : MDifferentiableAt (𝓡 3) (𝓡 3) toSphereThree (d z).1 :=
      contMDiff_toSphereThree.mdifferentiableAt (by simp)
    have hgd' : MDifferentiableAt (𝓡 3) (𝓡 3) g (Θ.symm (toSphereThree (d z).1)) := by
      rw [hy]
      exact hgd z
    have hev : ψ ∘ toSphereThree =ᶠ[𝓝 (d z).1] (g ∘ Θ.symm) ∘ toSphereThree := by
      have hc : ContinuousAt (fun y => Θ.symm (toSphereThree y)) (d z).1 :=
        Θ.symm.continuous.continuousAt.comp hS3.continuousAt
      have hn : {y | g y = ψ (Θ y)} ∈ 𝓝 (Θ.symm (toSphereThree (d z).1)) := by
        rw [hy]
        exact hgψ z
      filter_upwards [hc.preimage_mem_nhds hn] with y hy
      show ψ (toSphereThree y) = g (Θ.symm (toSphereThree y))
      rw [hy.out, Θ.apply_symm_apply]
    rw [← tangentMap_comp_at _ hgd' (Θ.symm.mdifferentiable (by simp) _),
      ← tangentMap_comp_at _ (hgd'.comp _ (Θ.symm.mdifferentiable (by simp) _)) hS3]
    exact tangentMap_congr_of_eventuallyEq hev

end Curve

section Gluing

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The compact shells about a link in which the meridians of radius two lie. -/
theorem exists_meridianShell {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (T : Knot.Tube L) :
    ∃ C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsCompact C ∧ Disjoint C T.closedTube ∧
      ∀ i z, C ∈ 𝓝 (T.positiveMeridian i z) := by
  let A : Set ℂ := {w | 3 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3}
  have hA : IsCompact A := (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun w hw => mem_closedBall_zero_iff.2 hw.2
  refine ⟨⋃ i, T i '' (Icc (-1 : ℝ) 1 ×ˢ A),
    isCompact_iUnion fun i => (isCompact_Icc.prod hA).image (T.continuous i), ?_, fun i z => ?_⟩
  · refine disjoint_left.2 fun x hx hm => ?_
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw, -⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, ⟨t', w'⟩, ⟨-, hw'⟩, he⟩ := mem_iUnion.1 hm
    rw [mem_closedBall_zero_iff, (T.injective he).2.1] at hw'
    linarith
  · obtain ⟨b, -, hb⟩ := exists_positiveMeridian_eq T i
    set p : ℝ × ℂ := Knot.Tube.discConjIf b (0, 2 * (z : ℂ)) with hp
    have hp1 : p.1 = 0 := by rw [hp, Knot.Tube.discConjIf_fst]
    have hp2 : ‖p.2‖ = 2 := by
      cases b <;> simp [hp, Knot.Tube.discConjIf, Knot.Tube.discConj, Circle.norm_coe]
    have hn : Icc (-1 : ℝ) 1 ×ˢ A ∈ 𝓝 p := prod_mem_nhds
      (Icc_mem_nhds (lt_of_lt_of_eq (by norm_num) hp1.symm) (lt_of_eq_of_lt hp1 one_pos))
      (mem_of_superset ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const) |>.mem_nhds
          (show p.2 ∈ {w : ℂ | 3 / 2 < ‖w‖} ∩ {w | ‖w‖ < 3} by simp [hp2]; norm_num))
        fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩)
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) p :=
      isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint univ_mem (T.contMDiff_self i).contMDiffOn
        (T.mfderiv_self_bijective i p)
    obtain ⟨φ, hpφ, hφ⟩ := hl
    rw [hb]
    refine mem_of_superset ?_ (subset_iUnion _ i)
    have h1 : φ.toOpenPartialHomeomorph '' ((Icc (-1 : ℝ) 1 ×ˢ A) ∩ φ.source) ∈
        𝓝 (φ.toOpenPartialHomeomorph p) := by
      rw [← φ.toOpenPartialHomeomorph.map_nhds_eq hpφ]
      exact Filter.image_mem_map (inter_mem hn (φ.open_source.mem_nhds hpφ))
    rw [show φ.toOpenPartialHomeomorph p = T i p from (hφ hpφ).symm] at h1
    refine mem_of_superset h1 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.1, hφ hq.2⟩

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- A presentation has a gluing along an isotopic link of space in which the map of the exterior
near the positive meridians is that of the gluing read through a diffeomorphism of the sphere, and
the meridians are loops on which classes of the complement take their linking coefficients. -/
theorem exists_meridianGluing (h : Kirby.IsSurgeryExterior L T M o g)
    {L₀ : Knot.Link (𝓡 3) E3 m} {v : Fin m → ℝ → E3}
    {hv : ∀ i, IsFraming (L₀.toPeriodOne.curve i) (v i)} (hiso : L.toLink.IsotopicB L₀.toSphere)
    (hfr : ∀ i, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = L.framing i) :
    ∃ (τ : Fin m → ℝ × ℂ → E3) (ψ : SphereThree → M) (σ : Fin m → ℝ × ℂ → M)
      (Θ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (D : Fin m → C(Circle, ↥L₀.toPeriodOne.complement)),
      L₀.toPeriodOne.HasTubeFramings τ
        (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber ∧
      L₀.toPeriodOne.IsSurgeryGluing o.toOther τ ψ σ ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ ∧
      (∀ i z, Θ (T.positiveMeridian i z) = toSphereThree (D i z).1) ∧
      (∀ i z, g =ᶠ[𝓝 (T.positiveMeridian i z)] ψ ∘ Θ) ∧
      (∀ i z, MDifferentiableAt (𝓡 3) (𝓡 3) g (T.positiveMeridian i z)) ∧
      ∀ (i : Fin m) {A : Type w} [AddCommGroup A]
        {α : singularHomology 1 ↥L₀.toPeriodOne.complement →+ A} {u : Fin m → A},
        HasLinkingValues L₀.toPeriodOne α u → α (closedCurveClass (D i)) = u i := by
  obtain ⟨hlk, ⟨e, he⟩, hsm, hor⟩ := h
  obtain ⟨C, hC, hCT, hCm⟩ := exists_meridianShell T
  obtain ⟨Θ, S, ψ, σ, hΘo, hΘ, hS, hg, hgC⟩ := exists_isSurgeryGluing_eqOn
    (T := T) (g := g) ⟨e, he, hsm, hor⟩ hiso hC hCT (R := 3) (by norm_num)
  choose D hD hDα using fun i => exists_positiveMeridianLoop T S Θ hΘo i (hΘ i)
  refine ⟨S.toPeriodOne, ψ, σ, Θ, D, (S.hasTubeFramings_toPeriodOne_iff _).2 fun i =>
      (S.framingNumber_toSpatial i).symm.trans ((hS i).trans ((hlk i).trans (hfr i).symm)),
    hg, hΘo, hD, fun i z => ?_, fun i z => ?_, fun i {A} _ {α} {u} hu => hDα i hu⟩
  · filter_upwards [hCm i z] with y hy using hgC y hy
  · exact (hsm.contMDiffAt (T.isClosed_closedTube.isOpen_compl.mem_nhds
      (disjoint_left.1 hCT (mem_of_mem_nhds (hCm i z))))).mdifferentiableAt (by simp)

/-- The values of a structure on the positive meridians are those of its class on a gluing along
a tube of an isotopic link in space. -/
theorem exists_gluing_isMeridianValue_iff (h : Kirby.IsSurgeryExterior L T M o g)
    {L₀ : Knot.Link (𝓡 3) E3 m} {v : Fin m → ℝ → E3}
    {hv : ∀ i, IsFraming (L₀.toPeriodOne.curve i) (v i)} (hiso : L.toLink.IsotopicB L₀.toSphere)
    (hfr : ∀ i, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = L.framing i) :
    ∃ (τ : Fin m → ℝ × ℂ → E3) (ψ : SphereThree → M) (σ : Fin m → ℝ × ℂ → M),
      L₀.toPeriodOne.HasTubeFramings τ
        (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber ∧
      L₀.toPeriodOne.IsSurgeryGluing o.toOther τ ψ σ ∧
      ∀ {G : Type w} [CommGroup G] {c : G}, c * c = 1 →
        ∀ (p₀ : Manifold.OrientedFrameBundle o) (s : Manifold.GeneralisedSpinStructure o p₀ c)
          (d : Fin m → G),
          (∀ i, s.IsMeridianValue g T i (d i)) ↔
            HasSurgeryValues (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink) ψ (Additive.ofMul c)
              (frameClassEquiv finrank_euclideanSpace_fin p₀ s.1) (Additive.ofMul ∘ d) := by
  obtain ⟨τ, ψ, σ, Θ, D, hτ, hg, hΘo, hD, hgψ, hgd, hDα⟩ := exists_meridianGluing h hiso hfr
  set F : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  refine ⟨τ, ψ, σ, hτ, hg, fun {G} _ {c} hc p₀ s d => ?_⟩
  have hca := ofMul_add_self hc
  have hsc := apply_planeTurn s
  set sc := frameClassEquiv finrank_euclideanSpace_fin p₀ s.1
  obtain ⟨u, ⟨hu, -⟩, -⟩ := existsUnique_surgeryValues (F := F) hca hsc hτ hg
  have hα := (hasSurgeryValues_iff (F := F) hca hsc hg).1 hu
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  have hloops : ∀ i, ∃ (q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ₀ : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) q₀ →* G),
      Manifold.IsGeneralisedSpinClass c σ₀ ∧
        ∃ (γ : C(Circle, Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)))
          (γ' : C(Circle, Manifold.OrientedFrameBundle o)),
          (∀ z, (γ z).1.1 = T.positiveMeridian i z) ∧
            Manifold.OrientedFrameBundle.IsImageLoop g γ γ' ∧
            (∃ a : FundamentalGroup _ q₀, FundamentalGroup.RepresentsLoop a γ) ∧
            ∃ a' : FundamentalGroup _ p₀, FundamentalGroup.RepresentsLoop a' γ' := fun i => by
    obtain ⟨γ, γ', hγ, hγ'⟩ := exists_imageLoop (F := F) hg hΘo (hD i) (hgψ i) (hgd i)
    obtain ⟨t, ht, -⟩ := existsUnique_sphereClass_toOther hca
    let σ₀ := (structureEquiv (γ 1)).symm ⟨t, ht⟩
    have := Manifold.SpinStructureB.pathConnectedSpace_frames (γ 1)
    have := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
    exact ⟨γ 1, σ₀.1, σ₀.2, γ, γ', hγ, hγ', FundamentalGroup.exists_representsLoop (γ 1) γ,
      FundamentalGroup.exists_representsLoop p₀ γ'⟩
  have key : ∀ i, s.IsMeridianValue g T i (u i).toMul := fun i =>
    ⟨hloops i, fun q₀ σ₀ hσ₀ γ γ' hγ hγ' a a' ha ha' => by
      have h1 := apply_imageLoop (F := F) hc s hg hΘo (hD i) (hgψ i) hσ₀ γ γ' hγ hγ' a a' ha ha'
      have h2 : sc (closedCurveClass (hg.exteriorFrame.comp (D i))) = u i := by
        have h3 := hDα i hα
        rw [AddMonoidHom.comp_apply] at h3
        exact (congrArg sc (singularHomologyMap_closedCurveClass _ _)).symm.trans h3
      have h4 := (h1.trans (congrArg (Additive.ofMul (σ₀ a) + ·) h2)).trans (add_comm _ _)
      exact congrArg Additive.toMul h4⟩
  constructor
  · intro hd
    suffices Additive.ofMul ∘ d = u from this ▸ hu
    funext i
    obtain ⟨q₀, σ₀, hσ₀, γ, γ', hγ, hγ', ⟨a, ha⟩, a', ha'⟩ := hloops i
    have h1 := (key i).2 q₀ σ₀ hσ₀ γ γ' hγ hγ' a a' ha ha'
    rw [(hd i).2 q₀ σ₀ hσ₀ γ γ' hγ hγ' a a' ha ha'] at h1
    exact congrArg Additive.ofMul (mul_right_cancel h1)
  · intro hd i
    obtain rfl : Additive.ofMul ∘ d = u := (existsUnique_linkingValues hg.tubes _).unique
      ((hasSurgeryValues_iff (F := F) hca hsc hg).1 hd) hα
    exact key i

end Gluing

end SpinModular

end

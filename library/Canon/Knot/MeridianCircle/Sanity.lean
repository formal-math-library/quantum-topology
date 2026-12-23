/-
Tests for meridian circles of links.
-/
import Canon.Knot.MeridianCircle
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Tube.Sanity
import Canon.Lemmas.FurtherTheory.MeridianCircle.Disks
import Canon.Lemmas.InstantonFloer.MeridianDisk
import Canon.Lemmas.InstantonFloer.MeridianExists
import Canon.Lemmas.InstantonFloer.OrientedMeridian
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.PeripheralCircles

/-!
# Tests for `Knot.Link.IsMeridianCircle`

An example around the unknot, the concentric circle as a non-example, and the defining properties:
a meridian circle is an embedded circle off the link that links its component once.  In `ℝ³` the
meridian circles are the boundary circles of the fibre discs of the tubes of the link; they are the
circles `L` of the oriented links `K ⊔ L` of Kronheimer and Mrowka, without their directions.
Inverse stereographic projection carries them to meridian circles in the 3-sphere.
-/

namespace Knot

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace MeridianCircleSanity

/-- The values of a map of the plane along `θ ↦ e^{iθ}` are its values on the unit circle. -/
theorem range_comp_cexp {X : Type*} (f : ℂ → X) :
    (Set.range fun θ : ℝ => f (Complex.exp (θ * Complex.I))) = f '' Metric.sphere 0 1 := by
  rw [← abs_one, ← range_circleMap, ← Set.range_comp]
  simp [circleMap, Function.comp_def]

/-- Property. In `ℝ³` the meridian circles of a component are the boundary circles
`{T i (t, e^{iθ}) | θ ∈ ℝ}` of the fibre discs of the smooth tubes `T` of the link. -/
theorem isMeridianCircle_iff_exists_tube {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (c : Set (EuclideanSpace ℝ (Fin 3))) :
    L.IsMeridianCircle i c ↔ ∃ (T : Tube L) (t : ℝ),
      c = Set.range fun θ : ℝ => T i (t, Complex.exp (θ * Complex.I)) := by
  constructor
  · rintro ⟨t, v, D, rfl⟩
    obtain ⟨T, hT⟩ := FurtherTheory.exists_tube_circle D
    exact ⟨T, t, ((range_comp_cexp fun w => T i (t, w)).trans
      (Set.image_congr fun w hw => hT w (mem_sphere_zero_iff_norm.1 hw))).symm⟩
  · rintro ⟨T, t, rfl⟩
    exact ⟨t, _, FurtherTheory.fibreDisk T i t, range_comp_cexp fun w => T i (t, w)⟩

/-- Example. The circle of the half-plane `y = 0, x > 0` traced by `θ ↦ (e^{cos θ}, 0, sin θ)` is a
meridian circle of the unknot. -/
theorem isMeridianCircle_unknot :
    unknot.IsMeridianCircle 0
      (Set.range fun θ : ℝ => (!₂[Real.exp (Real.cos θ), 0, Real.sin θ] :
        EuclideanSpace ℝ (Fin 3))) := by
  refine (isMeridianCircle_iff_exists_tube _ _ _).2
    ⟨TubeSanity.expTube, 0, congrArg Set.range (funext fun θ => ?_)⟩
  rw [TubeSanity.expTube_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

/-- Property. A meridian circle misses every component of the link. -/
theorem disjoint_carrier {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} (L : Link (𝓡 3) M n) (i : Fin n) (c : Set M) (h : L.IsMeridianCircle i c) :
    Disjoint c L.carrier := by
  obtain ⟨t, v, D, rfl⟩ := h
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ hx
  obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hx
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  rw [D.eq_zero_of_apply_eq hw1.le hs.symm, norm_zero] at hw1
  exact zero_ne_one hw1

/-- Property. Every component of a link in a 3-manifold has a meridian circle, also a component along
which the orientation of the manifold reverses, which has no tube. -/
theorem exists_isMeridianCircle {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (L : Link (𝓡 3) M n) (i : Fin n) :
    ∃ c, L.IsMeridianCircle i c := by
  obtain ⟨v, ⟨D⟩⟩ := SingularInstanton.exists_nonempty_meridianDisk L i 0
  exact ⟨_, 0, v, D, rfl⟩

/-- Property. The image in the 3-sphere of a meridian circle of a link of `ℝ³` is a meridian circle
of the image of the link. -/
theorem isMeridianCircle_toSphere {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (c : Set (EuclideanSpace ℝ (Fin 3))) (h : L.IsMeridianCircle i c) :
    L.toSphere.IsMeridianCircle i (stereoInv '' c) := by
  obtain ⟨t, v, D, rfl⟩ := h
  exact ⟨t, _, D.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective,
    Set.image_image _ _ _⟩

/-- Value. A meridian circle is traced by a smooth closed curve without double points whose Gauss
linking integral with the component is `4π` or `-4π`: it links the component once. -/
theorem exists_curve_linkingIntegral {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (c : Set (EuclideanSpace ℝ (Fin 3))) (h : L.IsMeridianCircle i c) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ s t, L i s ≠ γ t) ∧ Set.range γ = c ∧
      (linkingIntegral (L i) γ = 4 * Real.pi ∨ linkingIntegral (L i) γ = -(4 * Real.pi)) := by
  obtain ⟨T, t, rfl⟩ := (isMeridianCircle_iff_exists_tube L i c).1 h
  set F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u θ =>
    T i (u * t, Complex.exp (θ * Complex.I)) with hF
  have hexp : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (θ * Complex.I) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hFs : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2 :=
    (T.contDiff_apply i).comp
      ((contDiff_fst.mul contDiff_const).prodMk (hexp.comp contDiff_snd))
  have hperiod : ∀ θ : ℝ, Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (θ * Complex.I) := fun θ => by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hFp : ∀ u, Function.Periodic (F u) (2 * Real.pi) := fun u θ => by
    simp only [hF, hperiod]
  have hne : ∀ u s θ, L i s ≠ F u θ := fun u s θ e =>
    T.apply_mem_compl_range i _ (Complex.exp_ne_zero _) ⟨s, e⟩
  have hinj : ∀ s θ, F 1 s = F 1 θ → ∃ k : ℤ, s - θ = k * (2 * Real.pi) := by
    intro s θ e
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (T.disc_eq_of_apply_eq e)
    refine ⟨k, ?_⟩
    have h2 : ((s - θ : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  have hfam := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => L i) (g₂ := F)
    (((L.contDiff i).of_le ENat.LEInfty.out).comp contDiff_snd) (hFs.of_le ENat.LEInfty.out)
    (fun _ => L.periodic i) hFp hne 1 0
  have h0 : F 0 = T.meridian i 0 := by
    funext θ
    simp only [hF, zero_mul]
    rfl
  rw [h0, T.linkingIntegral_meridian i] at hfam
  refine ⟨F 1, hFs.comp (contDiff_const.prodMk contDiff_id), hFp 1, hinj, hne 1, ?_, ?_⟩
  · simp only [hF, one_mul]
  · rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero i) with hs | hs
    · right
      rw [hfam, hs]
      ring
    · left
      rw [hfam, hs]
      ring

/-- Value. A meridian circle has a direction in which its linking number with the component is `1`:
it is traced by a smooth closed curve without double points whose Gauss linking integral with the
component is `4π`. -/
theorem exists_curve_linkingIntegral_eq {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (c : Set (EuclideanSpace ℝ (Fin 3))) (h : L.IsMeridianCircle i c) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ s t, L i s ≠ γ t) ∧ Set.range γ = c ∧ linkingIntegral (L i) γ = 4 * Real.pi := by
  obtain ⟨γ, h1, h2, h3, h4, h5, h6 | h6⟩ := exists_curve_linkingIntegral L i c h
  · exact ⟨γ, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨fun s => γ (-s), h1.comp contDiff_neg, fun s => ?_, fun s t e => ?_,
      fun s t => h4 s (-t), (neg_surjective.range_comp γ).trans h5, ?_⟩
    · show γ (-(s + 2 * Real.pi)) = γ (-s)
      rw [neg_add, ← sub_eq_add_neg, h2.sub_eq]
    · obtain ⟨k, hk⟩ := h3 _ _ e
      exact ⟨-k, by push_cast; linarith⟩
    · rw [linkingIntegral_comp_neg_right _ h2, h6, neg_neg]

/-- Property. The circle that Kronheimer and Mrowka add to an oriented link at a basepoint, with
linking number `1` there, is a meridian circle once its direction is forgotten, and in `ℝ³` every
meridian circle arises in this way. -/
theorem isMeridianCircle_iff_exists_orientedArcLink {n : ℕ}
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (c : Set (EuclideanSpace ℝ (Fin 3))) :
    L.IsMeridianCircle i c ↔ ∃ (t : ℝ) (v : TangentSpace (𝓡 3) (L i t))
      (D : SingularInstanton.MeridianDisk L i t v),
        c = Set.range ((D.orientedArcLink o).link (Fin.last n)) := by
  refine exists_congr fun t => exists_congr fun v => exists_congr fun D => ?_
  rw [show Set.range ((D.orientedArcLink o).link (Fin.last n)) = D '' Metric.sphere 0 1 from ?_]
  by_cases h : D.IsPositive o
  · rw [SingularInstanton.MeridianDisk.orientedArcLink_of_isPositive h,
      SingularInstanton.MeridianDisk.arcLink_link_last]
    exact range_comp_cexp D
  · rw [SingularInstanton.MeridianDisk.orientedArcLink_of_not_isPositive h,
      SingularInstanton.MeridianDisk.arcLink_link_last]
    refine (range_comp_cexp D.conj).trans (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨w, hw, rfl⟩
      exact ⟨starRingEnd ℂ w, by simpa using hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨starRingEnd ℂ w, by simpa using hw, by simp⟩

/-- Non-example. The circle of radius `e` around the origin of the plane of the unknot, a parallel
of the unknot that does not link it, is not a meridian circle. -/
theorem not_isMeridianCircle_concentric :
    ¬ unknot.IsMeridianCircle 0
      (Set.range fun θ : ℝ =>
        (!₂[Real.exp 1 * Real.cos θ, Real.exp 1 * Real.sin θ, 0] :
          EuclideanSpace ℝ (Fin 3))) := by
  intro h
  obtain ⟨γ, hγ, hγp, hγi, hγne, hγr, hγlk⟩ := exists_curve_linkingIntegral unknot 0 _ h
  set T := TubeSanity.expTube
  set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ =>
    !₂[Real.exp 1 * Real.cos θ, Real.exp 1 * Real.sin θ, 0] with hP
  have hPT : ∀ θ, P θ = T 0 (θ, 1) := fun θ => by
    rw [TubeSanity.expTube_apply]
    simp [hP]
  have hPd : ContDiff ℝ ∞ P := by
    rw [show P = fun θ => T 0 (θ, 1) from funext hPT]
    exact (T.contDiff_apply 0).comp (contDiff_id.prodMk contDiff_const)
  have hPp : Function.Periodic P (2 * Real.pi) := fun θ => by
    simp only [hPT, T.periodic]
  have hPmem : ∀ θ, P θ ∈ (Set.range (unknot 0))ᶜ := fun θ => by
    rw [hPT]
    exact T.apply_mem_compl_range 0 θ one_ne_zero
  have hγmem : ∀ θ, γ θ ∈ (Set.range (unknot 0))ᶜ := fun θ ⟨s, hs⟩ => hγne s θ hs
  set b : ↥(Set.range (unknot 0))ᶜ := ⟨P 0, hPmem 0⟩
  let p : Path b b :=
    { toFun := fun s => ⟨P (2 * Real.pi * s), hPmem _⟩
      continuous_toFun := (hPd.continuous.comp (by fun_prop)).subtype_mk _
      source' := by simp [b]
      target' := by simpa [b] using hPp 0 }
  set b' : ↥(Set.range (unknot 0))ᶜ := ⟨γ 0, hγmem 0⟩
  let q : Path b' b' :=
    { toFun := fun s => ⟨γ (2 * Real.pi * s), hγmem _⟩
      continuous_toFun := (hγ.continuous.comp (by fun_prop)).subtype_mk _
      source' := by simp [b']
      target' := by simpa [b'] using hγp 0 }
  have hzero : linkingIntegral (unknot 0) P = 0 := by
    have hu : ∀ s, coords3 (unknot 0 s) = (Real.cos s, Real.sin s, 0) := fun s => by
      rw [coords3_apply, (TubeSanity.expTube_core s).1]
      rfl
    have hc : ∀ s, coords3 (P s) = (Real.exp 1 * Real.cos s, Real.exp 1 * Real.sin s, 0) :=
      fun s => rfl
    have du : ∀ s : ℝ, deriv (fun s => (Real.cos s, Real.sin s, (0 : ℝ))) s =
        (-Real.sin s, Real.cos s, 0) := fun s =>
      ((Real.hasDerivAt_cos s).prodMk
        ((Real.hasDerivAt_sin s).prodMk (hasDerivAt_const s 0))).deriv
    have dc : ∀ s : ℝ,
        deriv (fun s => (Real.exp 1 * Real.cos s, Real.exp 1 * Real.sin s, (0 : ℝ))) s =
          (Real.exp 1 * -Real.sin s, Real.exp 1 * Real.cos s, 0) := fun s =>
      (((Real.hasDerivAt_cos s).const_mul _).prodMk
        (((Real.hasDerivAt_sin s).const_mul _).prodMk (hasDerivAt_const s 0))).deriv
    simp only [linkingIntegral, GaussLinking.gaussLinking, GaussLinking.gaussIntegrand,
      GaussLinking.det3, hu, hc, du, dc, Prod.fst_sub, Prod.snd_sub]
    simp
  have hp1 := (T.abelianization_eq_one_iff 0 (γ := P) (hPd.of_le ENat.LEInfty.out)
    (fun u θ e => hPmem θ ⟨u, e⟩) (b := b) (hPT 0) p (fun _ => rfl)).2 hzero
  have hrange : Set.range (fun θ => (⟨P θ, hPmem θ⟩ : ↥(Set.range (unknot 0))ᶜ)) =
      Set.range fun θ => (⟨γ θ, hγmem θ⟩ : ↥(Set.range (unknot 0))ᶜ) := by
    ext x
    have hx := Set.ext_iff.1 hγr (x : EuclideanSpace ℝ (Fin 3))
    simp only [Set.mem_range, Subtype.ext_iff] at hx ⊢
    exact hx.symm
  have hiff := FundamentalGroup.abelianization_of_eq_one_iff_of_range_eq
    (c := fun θ => (⟨P θ, hPmem θ⟩ : ↥(Set.range (unknot 0))ᶜ))
    (c' := fun θ => (⟨γ θ, hγmem θ⟩ : ↥(Set.range (unknot 0))ᶜ))
    (hPd.continuous.subtype_mk _) (hγ.continuous.subtype_mk _)
    (fun θ => Subtype.ext (hPp θ)) (fun θ => Subtype.ext (hγp θ))
    (fun s θ e => by
      have e' := Subtype.ext_iff.1 e
      simp only [hPT] at e'
      exact T.exists_int_of_apply_eq e')
    (fun s θ e => hγi s θ (Subtype.ext_iff.1 e)) hrange p q (fun _ => rfl) fun _ => rfl
  have hq := toAdd_linkingHom_mul ((unknot.contDiff 0).of_le ENat.LEInfty.out) (unknot.periodic 0)
    (hγ.of_le ENat.LEInfty.out) hγne q fun _ => rfl
  have hh : linkingHom ((unknot.contDiff 0).of_le ENat.LEInfty.out) (unknot.periodic 0) b'
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = 1 := by
    rw [← Abelianization.lift_apply_of
      (linkingHom ((unknot.contDiff 0).of_le ENat.LEInfty.out) (unknot.periodic 0) b'),
      hiff.1 hp1, map_one]
  rw [hh] at hq
  simp at hq
  rcases hγlk with h | h <;> rw [h] at hq <;> linarith [Real.pi_pos]

end MeridianCircleSanity

end

end Knot

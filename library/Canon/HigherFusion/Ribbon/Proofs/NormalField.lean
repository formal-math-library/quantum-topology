/-
Normal fields of families of curves and their local normal functions.
-/
import Canon.HigherFusion.Ribbon.Proofs.SliceEquation
import Canon.Lemmas.HigherFusion.Ribbon.AlignedNormals
import Canon.Lemmas.HigherFusion.Ribbon.SpreadExtension

/-!
# Normal fields of families of curves

A normal field of a family of curves gives at each point, continuously, a map of space onto the
plane that kills the velocities of the curve through the point in its slice.  So its kernel is the
tangent line of the curve: it is contained in the kernel of the derivative of every function that
vanishes on the family, and over the intervals of the last direction, where the curves cross the
horizontal planes, the field is onto on horizontal vectors.  Near each of its points the family
has a function with values in the plane that vanishes on it with derivative in the slices aligned
with the field.

## Main definitions

* `HigherFusion.Ribbon.IsNormalField M ν`: `ν` is a continuous normal field of the family `M`.

## Main results

* `HigherFusion.Ribbon.IsNormalField.exists_horizontal`
* `HigherFusion.Ribbon.IsNormalField.eventually_aligned`
* `HigherFusion.Ribbon.IsNormalField.exists_localFunction`
-/

open scoped ContDiff Topology

open HigherBord Set Filter

noncomputable section

namespace HigherFusion.Ribbon

variable {J : Cell} {l : ℕ}

/-- A function smooth near a point has in the slice the derivative of its extension to the
coordinates. -/
theorem hasFDerivAt_sliceDeriv {f : SpacePoint l → Fin 2 → ℝ} {O : Set (SpacePoint l)}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O))
    {x : SpacePoint l} (hx : x ∈ O) :
    HasFDerivAt (fun v => f (v, x.2)) (sliceDeriv f x) x.1 ∧
      sliceDeriv f x = coordDeriv (fun v => f (spaceRetract v)) x :=
  have h := hasFDerivAt_slice_of_contDiffOn hO hf hx
  ⟨h.differentiableAt.hasFDerivAt, h.fderiv⟩

/-- A family of maps to the plane over a set of curves: continuous, onto, and killing the
velocities of the curves in their slices. -/
structure IsNormalField (M : Set (SpacePoint J.dim))
    (ν : SpacePoint J.dim → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) : Prop where
  continuousOn : ContinuousOn ν M
  surjective : ∀ x ∈ M, Function.Surjective (ν x)
  velocity : ∀ x ∈ M, ∀ (γ : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ), HasDerivAt γ v 0 → γ 0 = x.1 →
    (∀ᶠ t in 𝓝 0, (γ t, x.2) ∈ M) → ν x v = 0

variable {M : Set (SpacePoint J.dim)} {ν : SpacePoint J.dim → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
  {x : SpacePoint J.dim}

/-- A vector of the slice that is killed by a local equation of a family of curves is the velocity
of a curve in the family and in the slice. -/
theorem exists_sliceCurve (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hx : x ∈ M)
    {c : ℕ} {F : Ambient 0 3 J.dim → Fin c → ℝ}
    (hF : IsLocalEquation (Total.toAmbient '' {t : Total 0 3 J.dim | t.2 ∈ M})
      (Total.toAmbient ((0, x) : Total 0 3 J.dim)) F)
    {e : Ambient 0 3 J.dim} (he : fderiv ℝ F (Total.toAmbient ((0, x) : Total 0 3 J.dim)) e = 0)
    (he2 : e.2.2 = 0) :
    ∃ γ : ℝ → Fin 3 → ℝ, HasDerivAt γ e.2.1 0 ∧ γ 0 = x.1 ∧
      ∀ᶠ t in 𝓝 0, (γ t, x.2) ∈ M := by
  obtain ⟨-, -, O, π, -, -, -, hO, hxO, hπ, -, -, hπM⟩ := exists_straightening hM hx
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve ⟨(0, x), hx, rfl⟩ he
  have hγ2 : HasDerivAt (fun t => (γ t).2) e.2 0 := hγ.snd
  have h0 : (γ 0).2 = spaceCoord x := by rw [hγ0]; rfl
  have hπd := ((hπ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hxO)).hasFDerivAt
  have h2 : HasDerivAt (fun t => (γ t).2.1) (fderiv ℝ π (spaceCoord x) e.2) 0 := by
    refine ((h0.symm ▸ hπd :
      HasFDerivAt π (fderiv ℝ π (spaceCoord x)) (γ 0).2).comp_hasDerivAt 0 hγ2)
        |>.congr_of_eventuallyEq ?_
    filter_upwards [hγM, hγ2.continuousAt.preimage_mem_nhds (hO.mem_nhds (h0.symm ▸ hxO))]
      with t ht htO
    obtain ⟨t', ht', he'⟩ := ht
    have hc : spaceCoord t'.2 = (γ t).2 := congrArg Prod.snd he'
    have htO' : spaceCoord t'.2 ∈ O := hc ▸ htO
    show (γ t).2.1 = π (γ t).2
    rw [← hc, (hπM t'.2 htO').2 ht']
  have h1 : HasDerivAt (fun t => (γ t).2.1) e.2.1 0 :=
    ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin (J.dim + 1) → ℝ)).hasFDerivAt.comp_hasDerivAt 0
      hγ2 :)
  have heq : e.2.1 = fderiv ℝ π (spaceCoord x) (e.2.1, 0) := by
    rw [← he2]
    exact h1.unique h2
  refine ⟨fun t => π (x.1 + t • e.2.1, x.2.1), ?_, by simpa using (hπM x hxO).2 hx, ?_⟩
  · have hl : HasDerivAt
        (fun t : ℝ => ((x.1 + t • e.2.1, x.2.1) : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)))
        (e.2.1, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e.2.1).const_add x.1
    have hd : HasFDerivAt π (fderiv ℝ π (spaceCoord x)) (x.1 + (0 : ℝ) • e.2.1, x.2.1) := by
      simpa using hπd
    have h := hd.comp_hasDerivAt 0 hl
    rw [← heq] at h
    exact h
  · have hc : Continuous fun t : ℝ => ((x.1 + t • e.2.1, x.2) : SpacePoint J.dim) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (show spaceCoord ⁻¹' O ∈ 𝓝 (x.1 + (0 : ℝ) • e.2.1, x.2) by
        simpa using (hO.preimage (continuous_spaceCoord _)).mem_nhds
          (show x ∈ spaceCoord ⁻¹' O from hxO))] with t ht
    exact (hπM (x.1 + t • e.2.1, x.2) ht).1

/-- Through every point of a family of curves runs a curve of the family in the slice with
non-zero velocity. -/
theorem exists_velocity (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hx : x ∈ M) :
    ∃ (γ : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ), v ≠ 0 ∧ HasDerivAt γ v 0 ∧ γ 0 = x.1 ∧
      ∀ᶠ t in 𝓝 0, (γ t, x.2) ∈ M := by
  obtain ⟨-, c, F, hc, hF, hmaps, -⟩ := hM.submersion ((0, x) : Total 0 3 J.dim) hx
  let K := LinearMap.ker
    (fderiv ℝ F (Total.toAmbient ((0, x) : Total 0 3 J.dim)) : Ambient 0 3 J.dim →ₗ[ℝ] Fin c → ℝ)
  let q : K →ₗ[ℝ] Fin (J.dim + 1) → ℝ := (simplexProj 0 3 J.dim) ∘ₗ K.subtype
  have hq : ¬ Function.Injective q := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 : Module.finrank ℝ (LinearMap.range q) < Module.finrank ℝ (Fin (J.dim + 1) → ℝ) := by
      refine Submodule.finrank_lt fun h => ?_
      obtain ⟨⟨e, he⟩, hqe⟩ := (h ▸ Submodule.mem_top :
        Pi.single (0 : Fin (J.dim + 1)) (1 : ℝ) ∈ LinearMap.range q)
      have h0 := (mem_simplexDirection _).1 (hmaps e he)
      rw [show simplexProj 0 3 J.dim e = Pi.single 0 1 from hqe] at h0
      simp at h0
    have h3 := hF.finrank_ker_add
    rw [Module.finrank_fin_fun] at h2
    simp only [K] at h1
    omega
  obtain ⟨e, he, hne⟩ : ∃ e : K, q e = 0 ∧ e ≠ 0 := by
    by_contra! h
    exact hq ((injective_iff_map_eq_zero q).2 h)
  obtain ⟨γ, hγ, hγ0, hγM⟩ := exists_sliceCurve hM hx hF e.2 he
  refine ⟨γ, e.1.2.1, fun hv => hne (Subtype.ext ?_), hγ, hγ0, hγM⟩
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext hv he)

/-- A function vanishing on a family kills the velocities of its curves in the slices. -/
theorem sliceDeriv_velocity_eq_zero {f : SpacePoint J.dim → Fin 2 → ℝ}
    {O : Set (SpacePoint J.dim)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O))
    (h0 : ∀ y ∈ M, y ∈ O → f y = 0) (hxO : x ∈ O) {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = x.1) (hγM : ∀ᶠ t in 𝓝 0, (γ t, x.2) ∈ M) :
    sliceDeriv f x v = 0 := by
  have hd : HasFDerivAt (fun v => f (v, x.2)) (sliceDeriv f x) (γ 0) :=
    hγ0.symm ▸ (hasFDerivAt_sliceDeriv hO hf hxO).1
  have h1 := hd.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt ((fun v => f (v, x.2)) ∘ γ) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t => ((γ t, x.2) : SpacePoint J.dim)) 0 :=
      hγ.continuousAt.prodMk continuousAt_const
    filter_upwards [hγM, hc.preimage_mem_nhds (hO.mem_nhds (by rw [hγ0]; exact hxO))] with t ht htO
    exact h0 _ ht htO
  exact h1.unique h2

/-- A map onto the plane kills only the multiples of a non-zero vector it kills. -/
theorem exists_smul_eq_of_apply_eq_zero {L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hL : Function.Surjective L) {v u : Fin 3 → ℝ} (hv : v ≠ 0) (hLv : L v = 0) (hLu : L u = 0) :
    ∃ a : ℝ, a • v = u := by
  have h := LinearMap.finrank_range_add_finrank_ker (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)
  rw [LinearMap.range_eq_top.2 hL, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h
  have hk : Module.finrank ℝ (LinearMap.ker (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) = 1 := by omega
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨v, hLv⟩ : LinearMap.ker (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ))
    fun h0 => hv (congrArg Subtype.val h0)).1 hk ⟨u, hLu⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- The kernel of a normal field lies in that of the derivative in the slice of every function
that vanishes on the family. -/
theorem IsNormalField.sliceDeriv_eq_zero (hν : IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) {f : SpacePoint J.dim → Fin 2 → ℝ}
    {O : Set (SpacePoint J.dim)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O))
    (h0 : ∀ y ∈ M, y ∈ O → f y = 0) (hx : x ∈ M) (hxO : x ∈ O) {u : Fin 3 → ℝ}
    (hu : ν x u = 0) : sliceDeriv f x u = 0 := by
  obtain ⟨γ, v, hv, hγ, hγ0, hγM⟩ := exists_velocity hM hx
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_apply_eq_zero (hν.surjective x hx) hv
    (hν.velocity x hx γ v hγ hγ0 hγM) hu
  rw [map_smul, sliceDeriv_velocity_eq_zero hO hf h0 hxO hγ hγ0 hγM, smul_zero]

/-- A function vanishing on the family whose derivative in the slice is aligned with a normal
field at one point of the family has this property at the nearby points of the family. -/
theorem IsNormalField.eventually_aligned (hν : IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) {f : SpacePoint J.dim → Fin 2 → ℝ}
    {O : Set (SpacePoint J.dim)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O))
    (h0 : ∀ y ∈ M, y ∈ O → f y = 0) (hx : x ∈ M) (hxO : x ∈ O)
    (h : AreAligned (sliceDeriv f x) (ν x)) :
    ∃ U : Set (SpacePoint J.dim), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ M, y ∈ U → y ∈ O ∧ AreAligned (sliceDeriv f y) (ν y) := by
  have hc := ((continuousOn_sliceDeriv hO hf).continuousAt (hO.mem_nhds hxO)).continuousWithinAt
    (s := M)
  have hev := eventually_areAligned hc (hν.continuousOn x hx) (hν.surjective x hx) h (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), self_mem_nhdsWithin]
      with y hyO hy using fun u hu => hν.sliceDeriv_eq_zero hM hO hf h0 hy hyO hu)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  exact ⟨U ∩ O, hUo.inter hO, ⟨hxU, hxO⟩, fun y hy hyU => ⟨hyU.2, hU y hyU.1 hy⟩⟩

/-- Over an interval of the last direction a normal field is onto on the horizontal vectors. -/
theorem IsNormalField.exists_horizontal (hν : IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hx : x ∈ M) (hs : J.InSlab 2 x)
    (w : Fin 2 → ℝ) : ∃ v, v 2 = 0 ∧ ν x v = w := by
  obtain ⟨j, h₁, h₂⟩ := hs
  obtain ⟨-, c, F, -, hF, -, honto⟩ := hM.cut_submersive 2 j ((0, x) : Total 0 3 J.dim) hx h₁ h₂
  obtain ⟨e, he, hp⟩ := honto ((fun _ => 1), 0) ⟨trivial, Submodule.zero_mem _⟩
  have he1 : e.2.1 2 = 1 := congrFun (congrArg Prod.fst hp) ⟨2, le_rfl⟩
  obtain ⟨γ, hγ, hγ0, hγM⟩ := exists_sliceCurve hM hx hF he (congrArg Prod.snd hp)
  have hk : ν x e.2.1 = 0 := hν.velocity x hx γ _ hγ hγ0 hγM
  obtain ⟨u, hu⟩ := hν.surjective x hx w
  exact ⟨u - u 2 • e.2.1, by simp [he1], by simp [hu, hk]⟩

/-- Near each of its points a family of curves has a function to the plane that vanishes on it
and has the value of a given normal field there as derivative in the slice. -/
theorem IsNormalField.exists_localFunction (hν : IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hx : x ∈ M) :
    ∃ (O : Set (SpacePoint J.dim)) (f : SpacePoint J.dim → Fin 2 → ℝ), IsOpen O ∧ x ∈ O ∧
      ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ M, y ∈ O → f y = 0) ∧ sliceDeriv f x = ν x := by
  obtain ⟨G, hG, hGs, hev⟩ := exists_sliceEquation hM hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
  let L := coordDeriv G x
  obtain ⟨S, hS⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hGs)
  have hret : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
      spaceCoord (spaceRetract v) :=
    contDiff_fst.prodMk ((contDiff_retractToSimplex _).comp contDiff_snd)
  have hι : HasFDerivAt (fun v : Fin 3 → ℝ => (v, x.2.1))
      (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) (Fin (J.dim + 1) → ℝ)) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2.1 x.1)
  have hGd : HasFDerivAt (fun v => G (v, x.2.1)) L x.1 :=
    (hG.differentiable (by simp) _).hasFDerivAt.comp x.1 hι
  let A : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ := (ν x).comp S
  refine ⟨U, fun y => A (G (spaceCoord y)), hUo, hxU,
    (A.contDiff.comp (hG.comp hret)).contDiffOn, fun y hy hyU => ?_, ?_⟩
  · show A (G (spaceCoord y)) = 0
    rw [(hU y hyU).1 hy, map_zero]
  · refine ((A.hasFDerivAt.comp x.1 hGd).fderiv).trans (ContinuousLinearMap.ext fun u => ?_)
    -- the kernel of the slice derivative of the equation is that of the field
    obtain ⟨γ, v, hv, hγ, hγ0, hγM⟩ := exists_velocity hM hx
    have hLv : L v = 0 := by
      have h := sliceDeriv_velocity_eq_zero (f := fun y => G (spaceCoord y)) hUo
        (hG.comp hret).contDiffOn (fun y hy hyU => (hU y hyU).1 hy) hxU hγ hγ0 hγM
      rwa [show sliceDeriv (fun y => G (spaceCoord y)) x = L from hGd.fderiv] at h
    have hS' : L (S (L u)) = L u := DFunLike.congr_fun hS (L u)
    obtain ⟨a, ha⟩ := exists_smul_eq_of_apply_eq_zero hGs hv hLv
      (show L (S (L u) - u) = 0 by rw [map_sub, hS', sub_self])
    have hk : ν x (S (L u) - u) = 0 := by
      rw [← ha, map_smul, hν.velocity x hx γ v hγ hγ0 hγM, smul_zero]
    rw [map_sub, sub_eq_zero] at hk
    exact hk

end HigherFusion.Ribbon

end

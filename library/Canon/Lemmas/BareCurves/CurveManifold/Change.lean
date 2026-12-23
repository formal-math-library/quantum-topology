/-
Changes between smooth families of embedded surfaces are smooth.
-/
import Canon.Lemmas.BareCurves.CleanCurves
import Canon.Lemmas.BareCurves.Linear.Velocity
import Canon.Lemmas.BareCurves.Position
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Changes between families of surfaces

Let two smooth families contain the same embedded surfaces.  If the second family has no direction
in which its surface does not move, the parameter of the second family is a smooth function of the
parameter of the first one.

## Main results

* `BareCurves.mem_range_curveDeriv_of_frequently`: the tangent planes of an immersion are closed.
* `BareCurves.contDiffAt_of_range_eq`: changes between families of surfaces are smooth.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Linear

variable {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- An immersion of a vector space has a smooth left inverse. -/
private theorem exists_leftInverse_of_injective_fderiv {f : B → C} {b : B} (hf : ContDiffAt ℝ ∞ f b)
    (hi : Injective (fderiv ℝ f b)) :
    ∃ g : C → B, ContDiffAt ℝ ∞ g (f b) ∧ ∀ᶠ b' in 𝓝 b, g (f b') = b' := by
  have := FiniteDimensional.complete ℝ B
  let L := fderiv ℝ f b
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) L.range
  let e := (LinearEquiv.ofInjective L.toLinearMap hi).toContinuousLinearEquiv
  let A : C →L[ℝ] B := (e.symm : L.range →L[ℝ] B).comp p
  have hA (a : B) : A (L a) = a := (congrArg e.symm (hp ⟨L a, a, rfl⟩)).trans (e.symm_apply_apply a)
  have h1 : ContDiffAt ℝ ∞ (fun b => A (f b)) b := A.contDiff.contDiffAt.comp b hf
  have h2 : HasFDerivAt (fun b => A (f b)) (ContinuousLinearEquiv.refl ℝ B : B →L[ℝ] B) b :=
    (A.hasFDerivAt.comp b (hf.differentiableAt (by simp)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext hA)
  exact ⟨fun c => h1.localInverse h2 (by simp) (A c),
    (h1.to_localInverse h2 (by simp)).comp (f b) A.contDiff.contDiffAt,
    (h1.hasStrictFDerivAt' h2 (by simp)).eventually_left_inverse⟩

/-- Finitely many linear conditions are enough. -/
private theorem exists_finset_forall_mem {ι : Type*} (N : Submodule ℝ B) (K : ι → Submodule ℝ B)
    (h : ∀ a ∈ N, (∀ i, a ∈ K i) → a = 0) :
    ∃ s : Finset ι, ∀ a ∈ N, (∀ i ∈ s, a ∈ K i) → a = 0 := by
  classical
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := IsArtinian.set_has_minimal
    (range fun s : Finset ι => N ⊓ s.inf K) ⟨_, ∅, rfl⟩
  refine ⟨s, fun a ha has => h a ha fun i => ?_⟩
  have h1 : ¬N ⊓ (insert i s).inf K < N ⊓ s.inf K := hs _ ⟨_, rfl⟩
  rw [Finset.inf_insert, inf_left_comm, inf_lt_right, not_not] at h1
  exact h1 ⟨ha, Submodule.mem_finsetInf.2 has⟩

end Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The tangent planes of an immersion are closed**: a smooth field that is tangent to the surface
at points near `p` is so at `p`. -/
theorem mem_range_curveDeriv_of_frequently [FiniteDimensional ℝ E] {u : S → X} {ξ : S → E} {p : S}
    (hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ u p) (hd : Injective (curveDeriv (E := E) u p))
    (hξ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, ξ q⟩ : TangentBundle 𝓘(ℝ, E) X)) p)
    (h : ∃ᶠ q in 𝓝 p, ξ q ∈ range (curveDeriv (E := E) u q)) :
    ξ p ∈ range (curveDeriv (E := E) u p) := by
  have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
  have hp := mem_extChartAt_source (I := 𝓡∂ 2) p
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  have hs := extChartAt_source_mem_nhds (I := 𝓡∂ 2) p
  have hus := hu.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))
  -- the differential and the field in charts
  let M (q : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    (tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q)).comp
      ((curveDeriv (E := E) u q).comp (tangentCoordChange (𝓡∂ 2) p q q))
  have hM : ContinuousAt M p := by
    refine (hu.mfderiv_const (m := ∞) (by simp)).continuousAt.congr ?_
    filter_upwards [hs, hus] with q hq hq'
    exact inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, E)) id u (curveDeriv (E := E) u)
      (extChartAt_source (I := 𝓡∂ 2) p ▸ hq) (extChartAt_source (I := 𝓘(ℝ, E)) (u p) ▸ hq')
  let η (q : S) : E := tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (ξ q)
  have hη : ContinuousAt η p := (contMDiffAt_field_iff.1 hξ).2.continuousAt
  have hMp : M p = curveDeriv (E := E) u p := ContinuousLinearMap.ext fun a => by
    simp only [M, ContinuousLinearMap.comp_apply, tangentCoordChange_self hp,
      tangentCoordChange_self hx]
  -- a left inverse
  obtain ⟨Λ, hΛ⟩ := (M p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hMp ▸ hd))
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := Λ.toContinuousLinearMap
  have hA : A.comp (M p) = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.ext fun a => DFunLike.congr_fun hΛ a
  have hAM : ContinuousAt (fun q => A.comp (M q)) p := by fun_prop
  have hI : ContinuousAt (fun q => (A.comp (M q)).inverse) p :=
    ContinuousAt.comp (f := fun q => A.comp (M q)) (g := ContinuousLinearMap.inverse) (by
      rw [hA]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) _).continuousAt) hAM
  have hinv : ∀ᶠ q in 𝓝 p, (A.comp (M q)).IsInvertible :=
    hAM.eventually (show ∀ᶠ L in 𝓝 (A.comp (M p)), L.IsInvertible from hA ▸
      ContinuousLinearEquiv.nhds (.refl ℝ (EuclideanSpace ℝ (Fin 2))))
  have h1 : ∃ᶠ q in 𝓝 p, η q = M q ((A.comp (M q)).inverse (A (η q))) := by
    refine (h.and_eventually (hinv.and hs)).mono ?_
    rintro q ⟨⟨b, hb⟩, hq, hqs⟩
    have h2 := mem_extChartAt_source (I := 𝓡∂ 2) q
    have h3 : M q (tangentCoordChange (𝓡∂ 2) q p q b) = η q := by
      simp only [M, η, ContinuousLinearMap.comp_apply]
      rw [tangentCoordChange_comp ⟨⟨h2, hqs⟩, h2⟩, tangentCoordChange_self h2, hb]
    rw [← h3]
    exact congrArg (M q) (hq.inverse_apply_self _).symm
  have h2 : η p = M p _ := tendsto_nhds_unique_of_frequently_eq hη
    (hM.clm_apply (hI.clm_apply (A.continuous.continuousAt.comp hη))) h1
  exact ⟨_, (hMp ▸ h2.symm).trans (tangentCoordChange_self hx)⟩

section Families

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : V → S → X} {z : V}

/-- The velocities of a family of maps are smooth. -/
private theorem isSmoothAlong_familyVelocity
    (hw : ∀ p, ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (z, p))
    (a : V) : IsSmoothAlong (w z) (familyVelocity E w z a) := fun p => by
  have h0 : z + (0 : ℝ) • a = z := by rw [zero_smul, add_zero]
  have h1 := contMDiffAt_velocity (w := fun s : ℝ => w (z + s • a)) (t := 0) (p := p)
    (ContMDiffAt.comp_of_eq (hw p) ((ContDiff.contMDiff (by fun_prop :
      ContDiff ℝ ∞ fun s : ℝ => z + s • a)).contMDiffAt.comp (0, p) contMDiffAt_fst |>.prodMk
        contMDiffAt_snd) (Prod.ext h0 rfl))
  have h2 (q) : velocity E (fun s : ℝ => w (z + s • a) q) 0 = familyVelocity E w z a q := by
    let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w z q) z
    have h3 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w z q) (z + (0 : ℝ) • a) D := by
      rw [h0]
      exact ((ContMDiffAt.comp (f := fun z => (z, q)) z (hw q)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : HasDerivAt (fun s : ℝ => z + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
    exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (h3.comp (0 : ℝ)
      h4.hasFDerivAt.hasMFDerivAt).mfderiv).trans (congrArg D (one_smul ℝ a))
  simp only [h2] at h1
  exact h1.congr_of_eventuallyEq (.of_forall fun q => congrArg (fun z' =>
    (⟨w z' q, familyVelocity E w z a q⟩ : TangentBundle 𝓘(ℝ, E) X)) h0.symm)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A family of maps in charts at an inner point. -/
private theorem hasFDerivAt_inCharts {p : S} (hp : p ∈ (𝓡∂ 2).interior S)
    (hw : ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (z, p)) :
    let c := extChartAt (𝓡∂ 2) p
    let f (r : V × EuclideanSpace ℝ (Fin 2)) : E := extChartAt 𝓘(ℝ, E) (w z p) (w r.1 (c.symm r.2))
    ContDiffAt ℝ ∞ f (z, c p) ∧ ∀ a b, fderiv ℝ f (z, c p) (a, b) =
      familyVelocity E w z a p + curveDeriv (E := E) (w z) p b := by
  intro c f
  have hc : c p ∈ interior c.target := ModelWithCorners.isInteriorPoint_iff.1 hp
  have hcp : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
  have hf : ContDiffAt ℝ ∞ f (z, c p) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, V).prod (𝓡∂ 2)) ∞
        (fun r : V × EuclideanSpace ℝ (Fin 2) => (r.1, c.symm r.2)) (z, c p) :=
      contDiffAt_fst.contMDiffAt.prodMk (((contMDiffOn_extChartAt_symm p).contMDiffAt
        (mem_interior_iff_mem_nhds.1 hc)).comp (z, c p) (contDiffAt_snd (E := V)).contMDiffAt)
    exact (ContMDiffAt.comp_of_eq (f := fun r : V × EuclideanSpace ℝ (Fin 2) => (r.1, c.symm r.2))
      (ContMDiffAt.comp (z, p) (contMDiffAt_extChartAt (n := ∞)) hw) h1
        (congrArg (Prod.mk z) hcp)).contDiffAt
  refine ⟨hf, fun a b => ?_⟩
  have h1 := (hf.differentiableAt (by simp)).hasFDerivAt
  have h2 : fderiv ℝ f (z, c p) (a, 0) = familyVelocity E w z a p := by
    have h3 := (ContMDiffAt.comp (f := fun z => (z, p)) z hw
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp) |>.hasMFDerivAt.2
    have h4 : HasFDerivAt (fun z' => f (z', c p))
        ((fderiv ℝ f (z, c p)).comp (.inl ℝ V (EuclideanSpace ℝ (Fin 2)))) z :=
      HasFDerivAt.comp (f := fun z' => (z', c p)) z h1 (hasFDerivAt_prodMk_left z (c p))
    refine congrArg (fun L : V →L[ℝ] E => L a) (h4.unique ((h3.hasFDerivAt ?_).congr_of_eventuallyEq
      (.of_forall fun z' => ?_)))
    · simp
    · exact congrArg (fun q => extChartAt 𝓘(ℝ, E) (w z p) (w z' q)) hcp
  have h3 : fderiv ℝ f (z, c p) (0, b) = curveDeriv (E := E) (w z) p b := by
    have h3 := (ContMDiffAt.comp (f := fun p => (z, p)) p hw
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp) |>.hasMFDerivAt.2
    have h4 : HasFDerivAt (fun b => f (z, b)) ((fderiv ℝ f (z, c p)).comp (.inr ℝ V _)) (c p) :=
      h1.comp (c p) (hasFDerivAt_prodMk_right z (c p))
    refine congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b)
      (h4.unique (h3.hasFDerivAt ?_))
    exact mem_of_superset (mem_interior_iff_mem_nhds.1 hc) (extChartAt_target_subset_range p)
  rw [← h2, ← h3, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

variable {V' P : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Changes between two families of maps near a common immersion. -/
private theorem contDiffAt_of_tendsto {F : V → S → X} {F' : V' → S → X} {y : V → P} {y' : V' → P}
    {φ : V → V'} {θ : V → S → S} {Q : Finset S} (hQ : ∀ p ∈ Q, p ∈ (𝓡∂ 2).interior S)
    (hF : ∀ p, ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => F q.1 q.2) (z, p))
    (hF' : ∀ p, ContMDiffAt (𝓘(ℝ, V').prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V' × S => F' q.1 q.2)
      (φ z, p)) (hy : ContDiffAt ℝ ∞ y z) (hy' : ContDiffAt ℝ ∞ y' (φ z)) (h0 : F' (φ z) = F z)
    (hd : ∀ p, Injective (curveDeriv (E := E) (F z) p)) (hφ : ContinuousAt φ z)
    (hθ : ∀ p, Tendsto (fun z => θ z p) (𝓝 z) (𝓝 p))
    (h : ∀ᶠ z' in 𝓝 z, y' (φ z') = y z' ∧ ∀ p, F' (φ z') (θ z' p) = F z' p)
    (hi : ∀ a : V', fderiv ℝ y' (φ z) a = 0 → (∀ p ∈ Q, familyVelocity E F' (φ z) a p ∈
      range (curveDeriv (E := E) (F z) p)) → a = 0) :
    ContDiffAt ℝ ∞ φ z ∧ ∀ p ∈ Q, ∀ a, familyVelocity E F z a p -
      familyVelocity E F' (φ z) (fderiv ℝ φ z a) p ∈ range (curveDeriv (E := E) (F z) p) := by
  have hf (p : Q) := hasFDerivAt_inCharts (hQ p p.2) (hF p)
  have hf' (p : Q) := hasFDerivAt_inCharts (hQ p p.2) (hF' p)
  rw [h0] at hf'
  let c (p : Q) := extChartAt (𝓡∂ 2) p.1
  let f (p : Q) (r : V × EuclideanSpace ℝ (Fin 2)) : E :=
    extChartAt 𝓘(ℝ, E) (F z p) (F r.1 ((c p).symm r.2))
  let f' (p : Q) (r : V' × EuclideanSpace ℝ (Fin 2)) : E :=
    extChartAt 𝓘(ℝ, E) (F z p) (F' r.1 ((c p).symm r.2))
  have hf1 (p) : ContDiffAt ℝ ∞ (f p) (z, c p p) := (hf p).1
  have hf1' (p) : ContDiffAt ℝ ∞ (f' p) (φ z, c p p) := (hf' p).1
  let Φ (z' : V) : P × (Q → E) := (y z', fun p => f p (z', c p p))
  let Ψ (r : V' × (Q → EuclideanSpace ℝ (Fin 2))) : P × (Q → E) :=
    (y' r.1, fun p => f' p (r.1, r.2 p))
  let r (z' : V) : V' × (Q → EuclideanSpace ℝ (Fin 2)) := (φ z', fun p => c p (θ z' p))
  let b : V' × (Q → EuclideanSpace ℝ (Fin 2)) := (φ z, fun p => c p p)
  have hcp (p : Q) : (c p).symm (c p p) = p := (c p).left_inv (mem_extChartAt_source p.1)
  have hr : Tendsto r (𝓝 z) (𝓝 b) := hφ.tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun p =>
    (continuousAt_extChartAt p.1).tendsto.comp (hθ p))
  have hΨr : ∀ᶠ z' in 𝓝 z, Ψ (r z') = Φ z' := by
    filter_upwards [h, eventually_all.2 fun p : Q =>
      (hθ p).eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p.1)] with z' h1 h2
    refine Prod.ext h1.1 (funext fun p => ?_)
    simp only [Ψ, r, f', Φ, f, hcp]
    rw [(c p).left_inv (h2 p), h1.2]
  have hΦ : ContDiffAt ℝ ∞ Φ z := hy.prodMk (contDiffAt_pi.2 fun p =>
    (hf1 p).comp z (f := fun z' => (z', c p p)) (contDiffAt_id.prodMk contDiffAt_const))
  have hΨ : ContDiffAt ℝ ∞ Ψ b := (hy'.comp b contDiffAt_fst).prodMk (contDiffAt_pi.2 fun p =>
    (hf1' p).comp b (f := fun r => (r.1, r.2 p)) (by fun_prop))
  have hΦ' (a) : fderiv ℝ Φ z a = (fderiv ℝ y z a, fun p : Q => familyVelocity E F z a p) := by
    have h1 : HasFDerivAt Φ ((fderiv ℝ y z).prod (.pi fun p =>
        (fderiv ℝ (f p) (z, c p p)).comp (.inl ℝ V (EuclideanSpace ℝ (Fin 2))))) z :=
      (hy.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_pi.2 fun p =>
        HasFDerivAt.comp (f := fun z' => (z', c p p)) z
          ((hf1 p).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left z _))
    rw [h1.fderiv]
    exact Prod.ext rfl (funext fun p => ((hf p).2 a 0).trans (by rw [map_zero, add_zero]))
  have hΨ' (a x) : fderiv ℝ Ψ b (a, x) = (fderiv ℝ y' (φ z) a, fun p : Q =>
      familyVelocity E F' (φ z) a p + curveDeriv (E := E) (F z) p (x p)) := by
    let A (p : Q) : V' × (Q → EuclideanSpace ℝ (Fin 2)) →L[ℝ] V' × EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ V' _).prod ((ContinuousLinearMap.proj p).comp (.snd ℝ V' _))
    have h1 : HasFDerivAt Ψ (((fderiv ℝ y' (φ z)).comp (.fst ℝ V' _)).prod (.pi fun p =>
        (fderiv ℝ (f' p) (φ z, c p p)).comp (A p))) b :=
      ((hy'.differentiableAt (by simp)).hasFDerivAt.comp b hasFDerivAt_fst).prodMk
        (hasFDerivAt_pi.2 fun p => HasFDerivAt.comp (f := A p) b
          ((hf1' p).differentiableAt (by simp)).hasFDerivAt (A p).hasFDerivAt)
    rw [h1.fderiv]
    exact Prod.ext rfl (funext fun p => (hf' p).2 a (x p))
  have hinj : Injective (fderiv ℝ Ψ b) := (injective_iff_map_eq_zero _).2 fun ⟨a, x⟩ h1 => by
    rw [hΨ', Prod.mk_eq_zero] at h1
    have h2 (p : Q) := congrFun h1.2 p
    obtain rfl := hi a h1.1 fun p hp => ⟨-x ⟨p, hp⟩, by
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left (h2 ⟨p, hp⟩)).symm⟩
    refine Prod.ext rfl (funext fun p => hd p ?_)
    have h3 : familyVelocity E F' (φ z) 0 p = 0 := map_zero _
    have h4 := h2 p
    rw [h3, zero_add] at h4
    exact h4.trans (map_zero _).symm
  obtain ⟨g, hg, hgΨ⟩ := exists_leftInverse_of_injective_fderiv hΨ hinj
  have hrg : r =ᶠ[𝓝 z] g ∘ Φ := by
    filter_upwards [hr.eventually hgΨ, hΨr] with z' h1 h2
    rw [comp_apply, ← h2, h1]
  have hb : Ψ b = Φ z := Prod.ext h.self_of_nhds.1 (funext fun p => by
    simp only [Ψ, b, f', Φ, f, h0])
  have hr1 : ContDiffAt ℝ ∞ r z := (ContDiffAt.comp z (hb ▸ hg) hΦ).congr_of_eventuallyEq hrg
  refine ⟨contDiffAt_fst.comp z hr1, fun p hp a => ?_⟩
  have h1 := (hr1.differentiableAt (by simp)).hasFDerivAt
  have hrb : r z = b := tendsto_nhds_unique hr1.continuousAt hr
  have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ b) (r z) := by
    rw [hrb]
    exact (hΨ.differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp z h1).congr_of_eventuallyEq (f₁ := Φ) (hΨr.mono fun _ h => h.symm)
  have h4 : HasFDerivAt φ ((ContinuousLinearMap.fst ℝ V' _).comp (fderiv ℝ r z)) z :=
    HasFDerivAt.comp (g := Prod.fst) z hasFDerivAt_fst h1
  have h5 : fderiv ℝ Φ z a = fderiv ℝ Ψ b (fderiv ℝ φ z a, (fderiv ℝ r z a).2) := by
    rw [h3.fderiv, h4.fderiv]
    rfl
  rw [hΦ', hΨ'] at h5
  refine ⟨(fderiv ℝ r z a).2 ⟨p, hp⟩, ?_⟩
  exact (sub_eq_of_eq_add' (congrFun (congrArg Prod.snd h5) ⟨p, hp⟩)).symm

end Families

variable [FiniteDimensional ℝ E] [T2Space X] [CompactSpace S] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] [CompactSpace S'] {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- **Changes between smooth families of embedded surfaces are smooth**, if the second family moves
in all directions. -/
theorem contDiffAt_of_range_eq {F : V → S → X} {F' : V' → S' → X} {y : V → P} {y' : V' → P}
    {φ : V → V'} {z₀ : V}
    (hF : ∀ p, ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => F q.1 q.2) (z₀, p))
    (hF' : ∀ p, ContMDiffAt (𝓘(ℝ, V').prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V' × S' => F' q.1 q.2)
      (φ z₀, p)) (hy : ContDiffAt ℝ ∞ y z₀) (hy' : ContDiffAt ℝ ∞ y' (φ z₀))
    (hi : Injective (F z₀)) (hd : ∀ p, Injective (curveDeriv (E := E) (F z₀) p))
    (hi' : Injective (F' (φ z₀))) (hd' : ∀ p, Injective (curveDeriv (E := E) (F' (φ z₀)) p))
    (hφ : ContinuousAt φ z₀)
    (h : ∀ᶠ z in 𝓝 z₀, y' (φ z) = y z ∧ range (F' (φ z)) = range (F z))
    (h0 : ∀ a : V', fderiv ℝ y' (φ z₀) a = 0 → (∀ p, (mfderiv 𝓘(ℝ, V') 𝓘(ℝ, E) (fun z => F' z p)
      (φ z₀) : V' →L[ℝ] E) a ∈ range (curveDeriv (E := E) (F' (φ z₀)) p)) → a = 0) :
    ContDiffAt ℝ ∞ φ z₀ ∧ ∀ (a : V) (p : S) (p' : S'), F' (φ z₀) p' = F z₀ p →
      let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => F z p) z₀
      let D' : V' →L[ℝ] E := mfderiv 𝓘(ℝ, V') 𝓘(ℝ, E) (fun z => F' z p') (φ z₀)
      D a - D' (fderiv ℝ φ z₀ a) ∈ range (curveDeriv (E := E) (F z₀) p) := by
  classical
  have hFz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (F z₀) := fun p =>
    ContMDiffAt.comp (f := fun p => (z₀, p)) p (hF p) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hFz' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (F' (φ z₀)) := fun p =>
    ContMDiffAt.comp (f := fun p => (φ z₀, p)) p (hF' p) (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_eq hFz hi hd hFz' hi' hd' h.self_of_nhds.2.symm
  -- the second family on the first surface
  let G (z : V') (p : S) : X := F' z (e p)
  have hG (p) : ContMDiffAt (𝓘(ℝ, V').prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V' × S => G q.1 q.2)
      (φ z₀, p) := ContMDiffAt.comp (f := fun q : V' × S => (q.1, e q.2)) (φ z₀, p) (hF' (e p))
    (contMDiffAt_fst.prodMk (e.contMDiff.contMDiffAt.comp (φ z₀, p) contMDiffAt_snd))
  have hG0 : G (φ z₀) = F z₀ := he
  have h1 (z p) : ∃ q, F z p ∈ range (F' (φ z)) → G (φ z) q = F z p := by
    by_cases h1 : F z p ∈ range (F' (φ z))
    · obtain ⟨q, hq⟩ := h1
      exact ⟨e.symm q, fun _ => (congrArg (F' (φ z)) (e.apply_symm_apply q)).trans hq⟩
    · exact ⟨p, fun h => (h1 h).elim⟩
  choose θ hθ using h1
  have hθz : ∀ᶠ z in 𝓝 z₀, y' (φ z) = y z ∧ ∀ p, G (φ z) (θ z p) = F z p :=
    h.mono fun z hz => ⟨hz.1, fun p => hθ z p (hz.2 ▸ mem_range_self p)⟩
  have hθp (p : S) : Tendsto (fun z => θ z p) (𝓝 z₀) (𝓝 p) := by
    refine tendsto_nhds.2 fun U hU hpU => ?_
    have h1 : ∀ᶠ z in 𝓝 z₀, ∀ q ∈ Uᶜ, G (φ z) q ≠ F z p := by
      refine hU.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun q hq => ?_
      have h2 : ContinuousAt (fun x : V × S => G (φ x.1) x.2) (z₀, q) :=
        ContinuousAt.comp (f := fun x : V × S => (φ x.1, x.2)) (x := (z₀, q)) (hG q).continuousAt
          ((hφ.comp (x := (z₀, q)) continuousAt_fst).prodMk continuousAt_snd)
      have h3 : ContinuousAt (fun x : V × S => F x.1 p) (z₀, q) :=
        ContinuousAt.comp (f := fun x : V × S => (x.1, p)) (x := (z₀, q)) (hF p).continuousAt
          (continuousAt_fst.prodMk continuousAt_const)
      exact (h2.prodMk h3).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        fun h4 : G (φ z₀) q = F z₀ p => hq (hi ((congrFun hG0 q).symm.trans h4) ▸ hpU))
    filter_upwards [h1, hθz] with z h1 h2
    exact not_not.1 fun h3 => h1 _ h3 (h2.2 p)
  -- finitely many points
  have hv (a) : IsSmoothAlong (F z₀) (familyVelocity E G (φ z₀) a) :=
    hG0 ▸ isSmoothAlong_familyVelocity hG a
  have hdense (p : S) := mem_closure_iff_frequently.1 ((𝓡∂ 2).dense_interior p)
  obtain ⟨Q, hQ⟩ := exists_finset_forall_mem (fderiv ℝ y' (φ z₀)).ker
    (fun p : (𝓡∂ 2).interior S => (curveDeriv (E := E) (F z₀) p).range.comap
      (mfderiv 𝓘(ℝ, V') 𝓘(ℝ, E) (fun z => G z p) (φ z₀) : V' →L[ℝ] E).toLinearMap)
    fun a ha h1 => h0 a ha fun p' => by
      obtain ⟨p, rfl⟩ : ∃ p, e p = p' := ⟨e.symm p', e.apply_symm_apply p'⟩
      rw [← range_curveDeriv_comp, he]
      exact mem_range_curveDeriv_of_frequently (hFz p) (hd p) (hv a p)
        ((hdense p).mono fun q hq => h1 ⟨q, hq⟩)
  have key {Q' : Finset ((𝓡∂ 2).interior S)} (hQ' : Q ⊆ Q') :=
    contDiffAt_of_tendsto (E := E) (Q := Q'.image Subtype.val) (fun p hp => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
      exact q.2) hF hG hy hy' hG0 hd hφ hθp
      hθz fun a ha h1 => hQ a ha fun p hp => h1 p (Finset.mem_image_of_mem _ (hQ' hp))
  refine ⟨(key subset_rfl).1, fun a p p' hp => ?_⟩
  obtain rfl : e p = p' := hi' ((congrFun he p).trans hp.symm)
  refine mem_range_curveDeriv_of_frequently (ξ := fun p => familyVelocity E F z₀ a p -
    familyVelocity E G (φ z₀) (fderiv ℝ φ z₀ a) p) (hFz p) (hd p) ?_ ((hdense p).mono fun q hq =>
      (key (Finset.subset_insert ⟨q, hq⟩ Q)).2 q (by simp [hq]) a)
  have h1 := contMDiff_field_add (isSmoothAlong_familyVelocity hF a)
    (contMDiff_field_smul (-1) (hv (fderiv ℝ φ z₀ a)))
  simp only [neg_one_smul, ← sub_eq_add_neg] at h1
  exact h1 p

end BareCurves

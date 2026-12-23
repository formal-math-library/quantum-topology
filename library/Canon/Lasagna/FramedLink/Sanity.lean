/-
Tests for oriented framed links given by their vectors.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Models.RoundAnnulus
import Canon.Lemmas.Knot.TubeCoreField

/-!
# Tests for `Lasagna.OrientedFramedLink`

* Every tube gives a framed link: here the great circle of `S³` with a field of its `k` times
  twisted tube.
* Direction: the tangents are positive cones, so the reversed great circle is another link.
* Framing: exactly one vector at each point of the link, never tangent to it; a field that is only
  finitely often differentiable is none.
* Links are carried by the identity to themselves and to nothing else.
* A diffeomorphism carries each link to exactly one link, composites carry links along.
* The reflection that reverses the round unknot does not carry it to itself, although it keeps
  its points and its framing, and neither does the one that turns its framing round.
* A dilation of `ℝ⁴` multiplies the framing vectors.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff
open Metric Module RoundAnnulus FlatDisc

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The data of a parametrisation and a field give an oriented framed link. -/
theorem exists_of_parametrization {n : ℕ} (K : Knot.Link I M n)
    (ν : Fin n → ℝ → TangentBundle I M) (h1 : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (ν i))
    (h2 : ∀ i, Function.Periodic (ν i) (2 * Real.pi)) (h3 : ∀ i t, (ν i t).proj = K i t)
    (h4 : ∀ i t (c : ℝ), ν i t ≠ ⟨K i t, c • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩) :
    ∃ L : OrientedFramedLink I M, L.carrier = K.carrier ∧ L.framing = {v | ∃ i t, v = ν i t} := by
  refine ⟨⟨{v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩},
    {v | ∃ i t, v = ν i t}, n, K, ν, h1, h2, h3, h4, rfl, rfl⟩, ?_, rfl⟩
  ext x
  constructor
  · rintro ⟨v, ⟨i, t, a, -, rfl⟩, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, t, rfl⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨⟨K i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

/-- **Example.**  The great circle of the 3-sphere with the field of its `k` times twisted tube is
an oriented framed link, whose points are those of the great circle. -/
theorem exists_greatCircle (k : ℤ) :
    ∃ L : SphereLink, L.carrier = Knot.SphereTube.greatCircle.carrier ∧
      L.framing = Set.range ((Knot.SphereTube.tube k).coreField 1 0) := by
  obtain ⟨L, h1, h2⟩ := exists_of_parametrization Knot.SphereTube.greatCircle
    ((Knot.SphereTube.tube k).coreField 1) ((Knot.SphereTube.tube k).contMDiff_coreField 1)
    ((Knot.SphereTube.tube k).periodic_coreField 1) ((Knot.SphereTube.tube k).proj_coreField 1)
    ((Knot.SphereTube.tube k).coreField_ne one_ne_zero)
  refine ⟨L, h1, h2.trans ?_⟩
  ext v
  simp [Fin.exists_fin_one, eq_comm]

/-- There are links with points. -/
theorem exists_nonempty_carrier : ∃ L : SphereLink, L.carrier.Nonempty := by
  obtain ⟨L, h, -⟩ := exists_greatCircle 0
  exact ⟨L, h ▸ ⟨_, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩⟩

/-- The points of the framing are those of the link. -/
theorem proj_image_framing (L : OrientedFramedLink I M) :
    Bundle.TotalSpace.proj '' L.framing = L.carrier := by
  obtain ⟨n, K, ν, -, -, h3, -, ht, hf⟩ := L.exists_parametrization'
  rw [OrientedFramedLink.carrier, ht, hf]
  ext x
  constructor
  · rintro ⟨v, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨⟨K i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩, ⟨i, t, 1, one_pos, rfl⟩,
      (h3 i t).symm⟩
  · rintro ⟨v, ⟨i, t, a, -, rfl⟩, rfl⟩
    exact ⟨ν i t, ⟨i, t, rfl⟩, h3 i t⟩

/-- There is one framing vector at each point. -/
theorem framing_injOn (L : OrientedFramedLink I M) :
    Set.InjOn Bundle.TotalSpace.proj L.framing := by
  obtain ⟨n, K, ν, -, h2, h3, -, -, hf⟩ := L.exists_parametrization'
  rw [hf]
  rintro v ⟨i, s, rfl⟩ w ⟨j, t, rfl⟩ h
  rw [h3, h3] at h
  obtain ⟨rfl, m, hm⟩ := K.injective h
  rw [show s = t + (m : ℝ) * (2 * Real.pi) from by linarith]
  exact (h2 i).int_mul m t

/-- The tangents are closed under multiplication by positive numbers. -/
theorem smul_mem_tangents (L : OrientedFramedLink I M) {v : TangentBundle I M}
    (hv : v ∈ L.tangents) {a : ℝ} (ha : 0 < a) :
    (⟨v.proj, a • v.snd⟩ : TangentBundle I M) ∈ L.tangents := by
  obtain ⟨n, K, ν, -, -, -, -, ht, -⟩ := L.exists_parametrization'
  rw [ht] at hv ⊢
  obtain ⟨i, t, b, hb, rfl⟩ := hv
  exact ⟨i, t, a * b, mul_pos ha hb, by simp [smul_smul]⟩

/-- A point determines its tangents up to a positive factor: an oriented link goes through each of
its points in one direction. -/
theorem exists_pos_smul_eq (L : OrientedFramedLink I M) {v w : TangentBundle I M}
    (hv : v ∈ L.tangents) (hw : w ∈ L.tangents) (h : v.proj = w.proj) :
    ∃ a : ℝ, 0 < a ∧ w = ⟨v.proj, a • v.snd⟩ := by
  obtain ⟨n, K, ν, -, -, -, -, ht, -⟩ := L.exists_parametrization'
  rw [ht] at hv hw
  obtain ⟨i, s, a, ha, rfl⟩ := hv
  obtain ⟨j, t, b, hb, rfl⟩ := hw
  obtain ⟨rfl, m, hm⟩ := K.injective (show K i s = K j t from h)
  have e : mfderiv 𝓘(ℝ, ℝ) I (K i) s (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ) := by
    have hc : K i = K i ∘ fun u : ℝ => u + (m : ℝ) * (2 * Real.pi) :=
      funext fun u => ((K.periodic i).int_mul m u).symm
    have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + (m : ℝ) * (2 * Real.pi)) t
        (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).add_const _)
    have hs : t + (m : ℝ) * (2 * Real.pi) = s := by linarith
    conv_rhs => rw [hc]
    rw [mfderiv_comp t (((K.contMDiff i).mdifferentiable (by simp)) _) hshift.mdifferentiableAt,
      hshift.mfderiv, hs]
    rfl
  refine ⟨b / a, div_pos hb ha, ?_⟩
  rw [Bundle.TotalSpace.mk.injEq]
  refine ⟨h.symm, heq_of_eq ?_⟩
  rw [smul_smul, div_mul_cancel₀ b ha.ne', e]
  rfl

/-- The negative of a tangent is not a tangent: a link and its reverse are different. -/
theorem neg_notMem_tangents (L : OrientedFramedLink I M) {v : TangentBundle I M}
    (hv : v ∈ L.tangents) : (⟨v.proj, -v.snd⟩ : TangentBundle I M) ∉ L.tangents := fun hn => by
  obtain ⟨a, ha, e⟩ := exists_pos_smul_eq L hv hn rfl
  have h1 : -v.snd = a • v.snd := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e).2
  have h2 : (1 + a) • v.snd = 0 := by rw [add_smul, one_smul, ← h1, add_neg_cancel]
  obtain ⟨n, K, ν, -, -, -, -, ht, -⟩ := L.exists_parametrization'
  rw [ht] at hv
  obtain ⟨i, t, b, hb, rfl⟩ := hv
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ) = 0 :=
    ((smul_eq_zero.1 h2).resolve_left (by linarith)) |> (smul_eq_zero.1 ·) |>.resolve_left hb.ne'
  exact K.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h3)

/-- A framing vector is no multiple of a tangent at the same point; in particular it is not
zero. -/
theorem framing_ne_smul (L : OrientedFramedLink I M) {v : TangentBundle I M}
    (hv : v ∈ L.tangents) (c : ℝ) :
    (⟨v.proj, c • v.snd⟩ : TangentBundle I M) ∉ L.framing := fun hn => by
  obtain ⟨n, K, ν, -, h2, h3, h4, ht, hf⟩ := L.exists_parametrization'
  rw [ht] at hv
  rw [hf] at hn
  obtain ⟨i, t, a, ha, rfl⟩ := hv
  obtain ⟨j, s, e⟩ := hn
  have hp : K i t = K j s := (congrArg Bundle.TotalSpace.proj e).trans (h3 j s)
  obtain ⟨rfl, m, hm⟩ := K.injective hp
  have e' : ν i s = ν i t := by
    rw [show t = s + (m : ℝ) * (2 * Real.pi) from by linarith]
    exact ((h2 i).int_mul m s).symm
  exact h4 i t (c * a) (e'.symm.trans (e.symm.trans (by rw [smul_smul])))

/-- **Non-example.**  No link with points is framed by its own tangents. -/
theorem framing_ne_tangents (L : OrientedFramedLink I M) (h : L.carrier.Nonempty) :
    L.framing ≠ L.tangents := fun e => by
  obtain ⟨_, v, hv, -⟩ := h
  exact framing_ne_smul L hv 1 (by rw [one_smul, e]; exact hv)

/-- If an odd power of the absolute value of a smooth function is smooth, then the function has
derivative `0` at its zeros. -/
theorem deriv_eq_zero_of_abs_pow (k : ℕ) {g : ℝ → ℝ} {s : ℝ} (hs : g s = 0) (hg : ContDiff ℝ ∞ g)
    (h : ContDiff ℝ ∞ fun u => |g u| ^ (2 * k + 1)) : deriv g s = 0 := by
  by_contra hne
  have hd := ((hg.differentiable (by simp) s).hasDerivAt).hasFDerivAt_equiv hne
  have hi := hg.contDiffAt.to_localInverse hd (by simp)
  refine Real.not_contDiffAt_pow_mul_abs_pow 0 k
    ((h.contDiffAt.comp 0 (hs ▸ hi)).congr_of_eventuallyEq ?_)
  filter_upwards [hs ▸ (hg.contDiffAt.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse]
    with x hx
  simp [ContDiffAt.localInverse, hx]

/-- **Non-example.**  A field that is not smooth is no framing, whatever the number of its
continuous derivatives: here `1 + |sin t| ^ (2 * k + 1)` times the field of the untwisted tube at
the angle `t` of the great circle. -/
theorem not_exists_corner (k : ℕ) : ¬ ∃ L : SphereLink, L.framing = Set.range fun t : ℝ =>
    (Knot.SphereTube.tube 0).coreField ((1 + |Real.sin t| ^ (2 * k + 1) : ℝ) : ℂ) 0 t := by
  rintro ⟨L, h⟩
  obtain ⟨n, K, ν, hν, -, hp, -, -, hf⟩ := L.exists_parametrization'
  have hv (r t : ℝ) : sphereVec ((Knot.SphereTube.tube 0).coreField (r : ℂ) 0 t) =
      r • normalVector := by
    have e : ((0 : ℝ), (r : ℂ)) = r • ((0 : ℝ), (1 : ℂ)) := by simp
    let D := (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _)
      ((Knot.SphereTube.tube 0) 0 (t, 0))).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ((Knot.SphereTube.tube 0) 0) (t, 0))
    exact (congrArg D e).trans ((map_smul D r _).trans (congrArg (r • ·) (sphereVec_coreField t)))
  have key (i : Fin n) (u : ℝ) : ∃ t, (K i u : EuclideanSpace ℝ (Fin 4)) = plane (circle t) ∧
      sphereVec (ν i u) = (1 + |Real.sin t| ^ (2 * k + 1)) • normalVector := by
    obtain ⟨t, ht⟩ := (hf.symm.trans h).subset ⟨i, u, rfl⟩
    exact ⟨t, by rw [← hp, ← ht]; exact coe_greatCircle_eq_plane t, by rw [← ht]; exact hv _ _⟩
  obtain ⟨i, s, hs⟩ := (h.symm.trans hf).subset ⟨0, rfl⟩
  have hs' : (K i s : EuclideanSpace ℝ (Fin 4)) = plane (circle 0) := by
    rw [← hp, ← hs]
    exact coe_greatCircle_eq_plane 0
  have hd : ContDiff ℝ ∞ (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞)).comp (K.contMDiff i))
  have hb : ContDiff ℝ ∞ (fun u => sphereVec (ν i u)) :=
    contMDiff_iff_contDiff.1 ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 4)).comp
      (((contMDiff_coe_sphere (m := ∞)).contMDiff_tangentMap (m := ∞) le_rfl).comp (hν i)))
  have hj (j : Fin 4) : HasDerivAt (fun u => (K i u : EuclideanSpace ℝ (Fin 4)) j)
      (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) s j) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s
      (hd.differentiable (by simp) s).hasDerivAt
  have hc (j : Fin 4) (hj' : j = 2 ∨ j = 3) (u : ℝ) :
      (K i u : EuclideanSpace ℝ (Fin 4)) j = 0 := by
    obtain ⟨t, ht, -⟩ := key i u
    rcases hj' with rfl | rfl <;> simp [ht, plane_apply]
  refine Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    ((K.contMDiff i).mdifferentiable (by simp) s) (K.mfderiv_ne_zero i s) ?_
  ext j
  fin_cases j
  · refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun u => ?_) (hj 0)
    obtain ⟨t, ht, -⟩ := key i u
    simpa [ht, hs', plane_apply, circle] using Real.cos_le_one t
  · have h1 : ContDiff ℝ ∞ fun u => sphereVec (ν i u) 2 - 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp hb).sub contDiff_const
    refine (hj 1).deriv.symm.trans (deriv_eq_zero_of_abs_pow k
      (by simp [hs', plane_apply, circle])
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp hd) ?_)
    convert h1 using 2 with u
    obtain ⟨t, ht, hw⟩ := key i u
    simp [ht, hw, plane_apply, circle, normalVector]
  · exact (hj 2).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (hc 2 (.inl rfl))))
  · exact (hj 3).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (hc 3 (.inr rfl))))

/-- A framed link of the 3-sphere goes through each of its points in one direction only. -/
theorem sphereLink_neg_notMem_tangents : ∀ (L : SphereLink)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), v ∈ L.tangents →
    (⟨v.proj, -v.snd⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∉
      L.tangents :=
  fun L _ hv => neg_notMem_tangents L hv

/-- A framed link of the 3-sphere has one framing vector at each point. -/
theorem sphereLink_framing_injOn :
    ∀ L : SphereLink, Set.InjOn Bundle.TotalSpace.proj L.framing :=
  fun L => framing_injOn L

/-- No framing vector of a link of the 3-sphere is zero. -/
theorem sphereLink_zero_notMem_framing : ∀ (L : SphereLink)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (⟨x, 0⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∉ L.framing :=
  fun L x hx => by
    obtain ⟨v, hv, rfl⟩ := (proj_image_framing L).subset ⟨_, hx, rfl⟩
    exact framing_ne_smul L hv 0 (by rwa [zero_smul])

/-- Equal tangents and different framings make different links: the identity does not carry one
to the other. -/
theorem sphereLink_isMappedTo_id_imp :
    ∀ L L' : SphereLink, L.IsMappedTo id L' → L.framing = L'.framing :=
  fun L L' h => by rw [← h.2, tangentMap_id, Set.image_id]

/-- The identity carries a link to itself and to no other link. -/
theorem isMappedTo_id_iff (L L' : OrientedFramedLink I M) :
    L.IsMappedTo id L' ↔ L = L' := by
  unfold OrientedFramedLink.IsMappedTo
  rw [tangentMap_id, Set.image_id, Set.image_id]
  exact ⟨fun h => OrientedFramedLink.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

section maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A diffeomorphism carries every link to exactly one link, whose points are the images of its
points. -/
theorem existsUnique_isMappedTo [T2Space M'] (f : M ≃ₘ^∞⟮I, I'⟯ M') (L : OrientedFramedLink I M) :
    ∃! L' : OrientedFramedLink I' M', L.IsMappedTo f L' := by
  obtain ⟨n, K, ν, hν, hνP, hνp, hνn, ht, hf⟩ := L.exists_parametrization'
  have e : ∀ w : TangentBundle I M, tangentMap I' I f.symm (tangentMap I I' f w) = w := fun w => by
    rw [← tangentMap_comp_at w (f.symm.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _),
      show (f.symm : M' → M) ∘ f = id from funext f.symm_apply_apply, tangentMap_id]
    rfl
  have hd : ∀ x, Function.Injective (mfderiv I I' f x) := fun x u v h => by
    have h' := (e ⟨x, u⟩).symm.trans
      ((congrArg (tangentMap I' I f.symm)
        (show tangentMap I I' f ⟨x, u⟩ = tangentMap I I' f ⟨x, v⟩ from
          Bundle.TotalSpace.ext rfl (heq_of_eq h))).trans (e ⟨x, v⟩))
    exact eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h').2
  let K' := K.map f f.contMDiff f.injective hd
  have hv : ∀ i t (c : ℝ), tangentMap I I' f ⟨K i t, c • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩ =
      ⟨K' i t, c • mfderiv 𝓘(ℝ, ℝ) I' (K' i) t (1 : ℝ)⟩ := fun i t c => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv I I' f (K i t) (c • _) = c • mfderiv 𝓘(ℝ, ℝ) I' (f ∘ K i) t (1 : ℝ)
    rw [mfderiv_comp t (f.mdifferentiable (by simp) _)
      (((K.contMDiff i).mdifferentiable (by simp)) t)]
    exact map_smul _ _ _
  refine ⟨⟨tangentMap I I' f '' L.tangents, tangentMap I I' f '' L.framing, n, K',
    fun i t => tangentMap I I' f (ν i t),
    fun i => (f.contMDiff.contMDiff_tangentMap (by simp)).comp (hν i),
    fun i t => congrArg (tangentMap I I' f) (hνP i t), fun i t => congrArg f (hνp i t),
    fun i t c h => hνn i t c ?_, ?_, ?_⟩, ⟨rfl, rfl⟩, fun L' h => ?_⟩
  · have := congrArg (tangentMap I' I f.symm) (h.trans (hv i t c).symm)
    exact (e _).symm.trans (this.trans (e _))
  · rw [ht]
    ext w
    constructor
    · rintro ⟨_, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i, t, a, ha, hv i t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i, t, a, ha, rfl⟩, hv i t a⟩
  · rw [hf]
    ext w
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, rfl⟩
  · exact OrientedFramedLink.ext h.1.symm h.2.symm

/-- The points of the image of a link are the images of its points. -/
theorem isMappedTo_carrier {f : M → M'} {L : OrientedFramedLink I M}
    {L' : OrientedFramedLink I' M'} (h : L.IsMappedTo f L') : L'.carrier = f '' L.carrier :=
  by rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, ← h.1, Set.image_image,
    Set.image_image]; rfl

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']

/-- A composite carries a link to the image of its image. -/
theorem isMappedTo_comp {f : M → M'} {g : M' → M''} (hf : MDifferentiable I I' f)
    (hg : MDifferentiable I' I'' g) {L : OrientedFramedLink I M} {L' : OrientedFramedLink I' M'}
    {L'' : OrientedFramedLink I'' M''} (h : L.IsMappedTo f L') (h' : L'.IsMappedTo g L'') :
    L.IsMappedTo (g ∘ f) L'' := by
  unfold OrientedFramedLink.IsMappedTo
  rw [tangentMap_comp hg hf, Set.image_comp, Set.image_comp, h.1, h.2]
  exact h'

end maps

/-- **Non-example.**  The reflection of the coordinate `x₁` keeps the points and the framing
vectors of the round unknot and reverses its direction: it does not carry the unknot to
itself. -/
theorem not_isMappedTo_flip_direction :
    Manifold.sphereDiffeomorph (n := 3) (flip 1) '' roundUnknot.carrier = roundUnknot.carrier ∧
    tangentMap (𝓡 3) (𝓡 3) (Manifold.sphereDiffeomorph (n := 3) (flip 1)) '' roundUnknot.framing =
      roundUnknot.framing ∧
    ¬ roundUnknot.IsMappedTo (Manifold.sphereDiffeomorph (n := 3) (flip 1)) roundUnknot := by
  set g := Manifold.sphereDiffeomorph (n := 3) (flip 1)
  have hp : ∀ t, g (Knot.SphereTube.greatCircle 0 t) = Knot.SphereTube.greatCircle 0 (-t) :=
    fun t => Subtype.ext <| by
      show flip 1 _ = _
      rw [coe_greatCircle_eq_plane, coe_greatCircle_eq_plane]
      ext i
      rw [flip_apply]
      fin_cases i <;> simp [plane_apply]
  have hF : ∀ t, tangentMap (𝓡 3) (𝓡 3) g ((Knot.SphereTube.tube 0).coreField 1 0 t) =
      (Knot.SphereTube.tube 0).coreField 1 0 (-t) := fun t => by
    refine ext_sphereVec ?_ ((sphereVec_flip 1 _).trans ?_)
    · exact (congrArg g ((Knot.SphereTube.tube 0).proj_coreField 1 0 t)).trans
        ((hp t).trans ((Knot.SphereTube.tube 0).proj_coreField 1 0 (-t)).symm)
    · rw [sphereVec_coreField, sphereVec_coreField]
      ext i
      rw [flip_apply]
      fin_cases i <;> simp [normalVector]
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [CapDiagram.carrier_roundUnknot, ← Set.range_comp,
      show g ∘ Knot.SphereTube.greatCircle 0 =
        Knot.SphereTube.greatCircle 0 ∘ Equiv.neg ℝ from funext hp,
      EquivLike.range_comp]
  · show _ '' Set.range _ = Set.range _
    rw [← Set.range_comp, show tangentMap (𝓡 3) (𝓡 3) g ∘
        (Knot.SphereTube.tube 0).coreField 1 0 =
        (Knot.SphereTube.tube 0).coreField 1 0 ∘ Equiv.neg ℝ from funext hF, EquivLike.range_comp]
  · obtain ⟨t, c, hc, e⟩ : tangentMap (𝓡 3) (𝓡 3) g ⟨Knot.SphereTube.greatCircle 0 0,
        (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) 0 (1 : ℝ)⟩ ∈
        roundUnknot.tangents :=
      h.1.subset (Set.mem_image_of_mem _ ⟨0, 1, one_pos, rfl⟩)
    have h1 : plane (circle t) = plane (circle 0) := by
      have := congrArg (fun v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
        (v.proj : EuclideanSpace ℝ (Fin 4))) e
      have h0 := congrArg Subtype.val (hp 0)
      rw [neg_zero] at h0
      exact ((coe_greatCircle_eq_plane t).symm.trans this.symm).trans
        (h0.trans (coe_greatCircle_eq_plane 0))
    have h2 : flip 1 (plane ((1 : ℝ) • circle' 0)) = plane (c • circle' t) := by
      have := congrArg sphereVec e
      rwa [sphereVec_flip, sphereVec_tangent, sphereVec_tangent] at this
    have hc0 : Real.cos t = 1 := by
      simpa [circle, plane_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h1
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h2
    simp [flip_apply, circle', plane_apply, hc0] at this
    linarith

/-- **Non-example.**  The reflection of the coordinate `x₂` fixes every point of the round unknot
and turns its framing round: it does not carry the unknot to itself. -/
theorem not_isMappedTo_flip_framing :
    (∀ p ∈ roundUnknot.carrier, Manifold.sphereDiffeomorph (n := 3) (flip 2) p = p) ∧
    ¬ roundUnknot.IsMappedTo (Manifold.sphereDiffeomorph (n := 3) (flip 2)) roundUnknot := by
  refine ⟨fun p hp => ?_, fun h => ?_⟩
  · rw [CapDiagram.carrier_roundUnknot] at hp
    obtain ⟨t, rfl⟩ := hp
    refine Subtype.ext ?_
    show flip 2 _ = _
    rw [coe_greatCircle_eq_plane]
    ext i
    rw [flip_apply]
    fin_cases i <;> simp [plane_apply]
  · obtain ⟨t, e⟩ : tangentMap (𝓡 3) (𝓡 3) (Manifold.sphereDiffeomorph (n := 3) (flip 2))
        ((Knot.SphereTube.tube 0).coreField 1 0 0) ∈ roundUnknot.framing :=
      h.2.subset (Set.mem_image_of_mem _ ⟨0, rfl⟩)
    have h2 := (congrArg sphereVec e).symm
    rw [sphereVec_flip, sphereVec_coreField, sphereVec_coreField] at h2
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h2
    simp [flip_apply, normalVector] at this
    linarith

/-- A dilation of `ℝ⁴` by `c` moves the framing vector `(p, u)` to `(c p, c u)`. -/
theorem isMappedTo_dilation_framing :
    ∀ (c : ℝ) (L L' : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      L.IsMappedTo (fun x : EuclideanSpace ℝ (Fin 4) => c • x) L' → ∀ v ∈ L.framing,
      (⟨c • v.proj, c • (show EuclideanSpace ℝ (Fin 4) from v.2)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ L'.framing := fun c L L' h v hv => by
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => c • x)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) v.proj :=
    (hasFDerivAt_id (𝕜 := ℝ) v.proj).const_smul c
  refine h.2 ▸ ⟨v, hv, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
  exact DFunLike.congr_fun hd.hasMFDerivAt.mfderiv v.2

end Lasagna

end

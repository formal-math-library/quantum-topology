/-
Isotopies of framed curves and of framed tangles are induced by diffeomorphisms of space.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Tangle.CircleFraming
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.Unfolding

/-!
# Isotopy extension for framed tangles

A smooth family of framed tangles, whose end points may slide, is induced by a family of
diffeomorphisms of space that starts at the identity and whose differentials carry the framing
along.  So isotopy with free ends, which `FramedTangleB.FreeEndIsotopic` defines by smooth
families of framed tangles, is the same as being deformed through framed tangles by a family of
diffeomorphisms.

Near a point of a moving curve the family is `y ↦ c s t + A s t (y - c 0 t)`, where `t` is a local
parameter of the curve, extended to space, and `A s t` carries the frame of the velocity, the
framing and their vector product from time `0` to time `s`.  All these local families have the
same values and differentials on the curves, so a partition of unity glues them, and the isotopy
extension theorem for germs along a compact set applies.

## Main results

* `FurtherNotions.exists_contDiff_jet_of_local`: one-jets along a compact set that extend near every
  point are the jets of one smooth map.
* `FurtherNotions.exists_supportedFamily_framed`: isotopy extension for framed curves.
* `FurtherNotions.exists_supportedFamily_of_isSmoothFamily`: isotopy extension for framed tangles.
* `FurtherNotions.freeEndIsotopic_iff_exists_diffeomorphisms`: isotopy with free ends by
  diffeomorphisms.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

namespace FurtherNotions

section Manifold

open Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Gluing of extensions of one-jets.**  Let values `φ i s` and linear maps `L i s` be given at
the points `p i` of a compact set, with a parameter `s`.  If near every point they are the values
and the differentials of a smooth map of the parameter and the point, then so they are for one
smooth map on the whole space. -/
theorem exists_contDiff_jet_of_local {ι : Type*} {p : ι → E} (hK : IsCompact (range p))
    {φ : ι → ℝ → F} {L : ι → ℝ → E →L[ℝ] F}
    (H : ∀ i, ∃ U : Set E, IsOpen U ∧ p i ∈ U ∧ ∃ g : ℝ × E → F,
      ContDiffOn ℝ ∞ g (univ ×ˢ U) ∧ ∀ j, p j ∈ U → ∀ s,
        g (s, p j) = φ j s ∧ HasFDerivAt (fun y => g (s, y)) (L j s) (p j)) :
    ∃ f : ℝ × E → F, ContDiff ℝ ∞ f ∧ ∀ j s,
      f (s, p j) = φ j s ∧ HasFDerivAt (fun y => f (s, y)) (L j s) (p j) := by
  choose U hU hpU g hg hgj using H
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU
    (range_subset_iff.2 fun i => mem_iUnion.2 ⟨i, hpU i⟩)
  have ht' : range p ⊆ ⋃ i : t, U i := fun y hy => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK (isOpen_iUnion fun i : t => hU i) ht'
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK'.isClosed
    (fun i : t => U i) (fun i => hU i) hK'U
  have hsum : ∀ y ∈ K', ∑ i, χ i y = 1 := fun y hy => by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one hy
  have hoff : ∀ (i : t) (y : E), y ∉ U i → ∀ᶠ y' in 𝓝 y, χ i y' = 0 := fun i y hy =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχ i h)
  refine ⟨fun q => ∑ i, χ i q.2 • g i q, ContDiff.sum fun i _ => ?_, fun j s => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨s, y⟩
    by_cases hy : y ∈ U i
    · exact ((χ i).contMDiff.contDiff.comp contDiff_snd).contDiffAt.smul
        ((hg i).contDiffAt ((isOpen_univ.prod (hU i)).mem_nhds ⟨mem_univ s, hy⟩))
    · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (s, y)).eventually (hoff i y hy)] with q hq
      rw [hq, zero_smul]
  · have hval : ∀ i : t, χ i (p j) • g i (s, p j) = χ i (p j) • φ j s := fun i => by
      by_cases hy : p j ∈ U i
      · rw [(hgj i j hy s).1]
      · rw [(hoff i _ hy).self_of_nhds, zero_smul, zero_smul]
    have hd : ∀ i : t, HasFDerivAt
        (fun y => χ i y • (g i (s, y) - (φ j s + L j s (y - p j)))) (0 : E →L[ℝ] F) (p j) := by
      intro i
      by_cases hy : p j ∈ U i
      · have h1 : HasFDerivAt (fun y => g i (s, y) - (φ j s + L j s (y - p j)))
            (L j s - L j s) (p j) :=
          (hgj i j hy s).2.sub (((L j s).hasFDerivAt.comp (p j)
            ((hasFDerivAt_id (p j)).sub_const (p j))).const_add _)
        have h2 := ((χ i).contMDiff.contDiff.differentiable (by simp) (p j)).hasFDerivAt.fun_smul h1
        have h0 : g i (s, p j) - (φ j s + L j s (p j - p j)) = 0 := by
          rw [(hgj i j hy s).1, sub_self, map_zero, add_zero, sub_self]
        rw [h0, sub_self, smul_zero, zero_add] at h2
        exact h2.congr_fderiv (by ext; simp)
      · refine (hasFDerivAt_const (0 : F) (p j)).congr_of_eventuallyEq ?_
        filter_upwards [hoff i _ hy] with y hy
        rw [hy, zero_smul]
    have hjK : p j ∈ interior K' := hKK' (mem_range_self j)
    constructor
    · simp only [hval, ← Finset.sum_smul, hsum _ (interior_subset hjK), one_smul]
    · have h3 : HasFDerivAt (fun y => φ j s + L j s (y - p j)) (L j s) (p j) :=
        ((L j s).hasFDerivAt.comp (p j) ((hasFDerivAt_id (p j)).sub_const (p j))).const_add _
      have h4 := h3.fun_add (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hd i)
      rw [Finset.sum_const_zero, add_zero] at h4
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.mem_nhds hjK] with y hy
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hsum y (interior_subset hy), one_smul]
      abel

end Manifold

section Manifold

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A moving curve with moving frames, near one of its points.**  Let `c s` be a smooth family
of curves and `A s t` linear maps, smooth in both parameters for `t ∈ J`, which carry the velocity
of `c 0` to that of `c s`.  Near the point `c 0 t₁`, if the velocity does not vanish there, the
points `c s t` and the maps `A s t` are the values and the differentials at `c 0 t` of one smooth
map of `s` and the point. -/
theorem exists_local_jet {c : ℝ → ℝ → E} (hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2)
    {A : ℝ → ℝ → E →L[ℝ] E} {J : Set ℝ} (hJ : IsOpen J)
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => A q.1 q.2) (univ ×ˢ J))
    (hAc : ∀ s, ∀ t ∈ J, A s t (deriv (c 0) t) = deriv (c s) t) {t₁ : ℝ} (ht₁ : t₁ ∈ J)
    (hd : deriv (c 0) t₁ ≠ 0) :
    ∃ ε > 0, ∃ U : Set E, IsOpen U ∧ c 0 t₁ ∈ U ∧ ∃ g : ℝ × E → E,
      ContDiffOn ℝ ∞ g (univ ×ˢ U) ∧ ∀ t, |t - t₁| < ε → ∀ s,
        g (s, c 0 t) = c s t ∧ HasFDerivAt (fun y => g (s, y)) (A s t) (c 0 t) := by
  have hcs : ∀ s, ContDiff ℝ ∞ (c s) := fun s => hc.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hd
  have hu : ContDiff ℝ ∞ fun t => ℓ (c 0 t) := ℓ.contDiff.comp (hcs 0)
  have hderiv : ∀ s t, HasDerivAt (c s) (deriv (c s) t) t := fun s t =>
    ((hcs s).differentiable (by simp) t).hasDerivAt
  have hdu : deriv (fun t => ℓ (c 0 t)) t₁ ≠ 0 := fun h =>
    hℓ ((ℓ.hasFDerivAt.comp_hasDerivAt t₁ (hderiv 0 t₁)).deriv.symm.trans h)
  obtain ⟨ε, hε, V, hV, ρ, hρ, hρu⟩ :=
    IsotopyExtension.exists_local_inverse_of_deriv_ne_zero hu hdu
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJ t₁ ht₁
  set U : Set E := ℓ ⁻¹' (V ∩ ρ ⁻¹' J) with hU
  have hUo : IsOpen U := (hρ.continuousOn.isOpen_inter_preimage hV hJ).preimage ℓ.continuous
  have hmem : ∀ t, |t - t₁| < min ε δ → c 0 t ∈ U ∧ ρ (ℓ (c 0 t)) = t := fun t ht => by
    obtain ⟨h1, h2⟩ := hρu t (ht.trans_le (min_le_left _ _))
    refine ⟨⟨h1, ?_⟩, h2⟩
    rw [mem_preimage, h2]
    exact hδJ (by simpa [Real.dist_eq] using ht.trans_le (min_le_right _ _))
  have hθ : ContDiffOn ℝ ∞ (fun y => ρ (ℓ y)) U :=
    hρ.comp ℓ.contDiff.contDiffOn fun y hy => hy.1
  refine ⟨min ε δ, lt_min hε hδ, U, hUo, (hmem t₁ (by simpa using ⟨hε, hδ⟩)).1,
    fun q => c q.1 (ρ (ℓ q.2)) + A q.1 (ρ (ℓ q.2)) (q.2 - c 0 (ρ (ℓ q.2))), ?_, fun t ht s => ?_⟩
  · have hθ' : ContDiffOn ℝ ∞ (fun q : ℝ × E => ρ (ℓ q.2)) (univ ×ˢ U) :=
      hθ.comp contDiffOn_snd fun q hq => hq.2
    have hpair : ContDiffOn ℝ ∞ (fun q : ℝ × E => (q.1, ρ (ℓ q.2))) (univ ×ˢ U) :=
      contDiffOn_fst.prodMk hθ'
    exact (hc.comp_contDiffOn hpair).add ((hA.comp hpair fun q hq => ⟨mem_univ _, hq.2.2⟩).clm_apply
      (contDiffOn_snd.sub ((hcs 0).comp_contDiffOn hθ')))
  · obtain ⟨hyU, hρt⟩ := hmem t ht
    have htJ : t ∈ J := hρt ▸ hyU.2
    refine ⟨by simp [hρt], ?_⟩
    have hθd : HasFDerivAt (fun y => ρ (ℓ y)) (fderiv ℝ (fun y => ρ (ℓ y)) (c 0 t)) (c 0 t) :=
      ((hθ.contDiffAt (hUo.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
    set θ' := fderiv ℝ (fun y => ρ (ℓ y)) (c 0 t)
    have hcθ : ∀ s, HasFDerivAt (fun y => c s (ρ (ℓ y))) (θ'.smulRight (deriv (c s) t)) (c 0 t) :=
      fun s => by
        have h := hderiv s t
        nth_rewrite 2 [← hρt] at h
        exact (h.hasFDerivAt.comp (c 0 t) hθd).congr_fderiv (by ext; simp)
    have hAθ : DifferentiableAt ℝ (fun y => A s (ρ (ℓ y))) (c 0 t) := by
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => A q.1 q.2) (s, ρ (ℓ (c 0 t))) :=
        hA.contDiffAt ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _, hyU.2⟩)
      exact DifferentiableAt.comp (g := fun q : ℝ × ℝ => A q.1 q.2) (c 0 t)
        (h1.differentiableAt (by simp)) ((differentiableAt_const s).prodMk hθd.differentiableAt)
    have h := (hcθ s).fun_add
      (hAθ.hasFDerivAt.clm_apply ((hasFDerivAt_id (c 0 t)).fun_sub (hcθ 0)))
    refine h.congr_fderiv ?_
    ext v
    simp [hρt, hAc s t htJ]

end Manifold

section TangleB

open TangleB

/-- The linear map that carries the vectors `a`, `b` and `a × b` to `a'`, `b'` and `a' × b'`, for
linearly independent `a` and `b`. -/
noncomputable def frameTransport (a b a' b' : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (dotL (cross a b) (cross a b))⁻¹ • ((dotL (cross b (cross a b))).smulRight a' +
    ((dotL (cross (cross a b) a)).smulRight b' + (dotL (cross a b)).smulRight (cross a' b')))

/-- The value of `FurtherNotions.frameTransport`. -/
theorem frameTransport_apply (a b a' b' v : ℝ × ℝ × ℝ) :
    frameTransport a b a' b' v = (dotL (cross a b) (cross a b))⁻¹ •
      (dotL (cross b (cross a b)) v • a' + (dotL (cross (cross a b) a) v • b' +
        dotL (cross a b) v • cross a' b')) :=
  rfl

/-- The transport of a frame carries its first vector to the first vector of the other frame. -/
theorem frameTransport_left {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b])
    (a' b' : ℝ × ℝ × ℝ) : frameTransport a b a' b' a = a' := by
  rw [frameTransport_apply, dotL_cross_cross_left, dotL_cross_right, dotL_cross_left, zero_smul,
    zero_smul, add_zero, add_zero, smul_smul, inv_mul_cancel₀ (dotL_cross_self_pos h).ne', one_smul]

/-- The transport of a frame carries its second vector to the second vector of the other one. -/
theorem frameTransport_right {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b])
    (a' b' : ℝ × ℝ × ℝ) : frameTransport a b a' b' b = b' := by
  rw [frameTransport_apply, dotL_cross_cross_right, dotL_cross_right, dotL_cross_left, zero_smul,
    zero_smul, zero_add, add_zero, smul_smul, inv_mul_cancel₀ (dotL_cross_self_pos h).ne', one_smul]

/-- The transport of a frame to itself is the identity. -/
theorem frameTransport_self {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b]) :
    frameTransport a b a b = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [frameTransport_apply, inv_smul_eq_iff₀ (dotL_cross_self_pos h).ne']
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · simp only [dotL_apply, cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, ContinuousLinearMap.id_apply]
    ring

/-- The transport from one frame to another one is bijective. -/
theorem frameTransport_bijective {a b a' b' : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b])
    (h' : LinearIndependent ℝ ![a', b']) : Bijective (frameTransport a b a' b') := by
  have hinj : Injective (frameTransport a b a' b').toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hD := (dotL_cross_self_pos h).ne'
    have hD' := (dotL_cross_self_pos h').ne'
    have h0 : dotL (cross b (cross a b)) v • a' + (dotL (cross (cross a b) a) v • b' +
        dotL (cross a b) v • cross a' b') = 0 := by
      have := (frameTransport_apply a b a' b' v).symm.trans hv
      exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hD)
    have e1 := congrArg (dotL (cross b' (cross a' b'))) h0
    have e2 := congrArg (dotL (cross (cross a' b') a')) h0
    have e3 := congrArg (dotL (cross a' b')) h0
    simp only [map_add, map_smul, map_zero, dotL_cross_cross_left, dotL_cross_cross_right,
      dotL_cross_left, dotL_cross_right, smul_eq_mul, mul_zero, add_zero, zero_add, mul_eq_zero,
      hD', or_false] at e1 e2 e3
    have hv' := frameTransport_apply a b a b v
    rw [frameTransport_self h, e1, e2, e3] at hv'
    simpa using hv'
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The transport of frames depends smoothly on both frames. -/
theorem contDiffOn_frameTransport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
    {a b a' b' : X → ℝ × ℝ × ℝ} (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S)
    (ha' : ContDiffOn ℝ ∞ a' S) (hb' : ContDiffOn ℝ ∞ b' S)
    (h : ∀ x ∈ S, LinearIndependent ℝ ![a x, b x]) :
    ContDiffOn ℝ ∞ (fun x => frameTransport (a x) (b x) (a' x) (b' x)) S := by
  have hcross : ∀ {f g : X → ℝ × ℝ × ℝ}, ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
      ContDiffOn ℝ ∞ (fun x => cross (f x) (g x)) S := fun hf hg => by
    unfold cross
    fun_prop
  have hdot : ∀ {f : X → ℝ × ℝ × ℝ}, ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ (fun x => dotL (f x)) S :=
    fun hf => by
      unfold dotL
      fun_prop
  have hw := hcross ha hb
  have hD : ContDiffOn ℝ ∞ (fun x => dotL (cross (a x) (b x)) (cross (a x) (b x))) S :=
    (hdot hw).clm_apply hw
  exact (hD.inv fun x hx => (dotL_cross_self_pos (h x hx)).ne').smul
    (((hdot (hcross hb hw)).smulRight ha').add
      (((hdot (hcross hw ha)).smulRight hb').add ((hdot hw).smulRight (hcross ha' hb'))))

/-- **Isotopy extension for framed curves.**  Let finitely or infinitely many curves `c i s` with
vector fields `ν i s` along them depend smoothly on `s`; let their union at `s = 0` be compact and
separated, let the fields be nowhere tangent, and let no two points of the curves meet that were
different at `s = 0`.  Then a family of diffeomorphisms of space that starts at the identity moves
the curves and carries their velocities and the fields along by its differentials. -/
theorem exists_supportedFamily_framed {I : Type*} {D : I → Set ℝ}
    {c ν : I → ℝ → ℝ → ℝ × ℝ × ℝ} (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c i q.1 q.2)
    (hν : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ν i q.1 q.2)
    (hK : IsCompact (⋃ i, c i 0 '' D i))
    (hsep : ∀ i, ∀ t₁ ∈ D i, ∀ ε > 0, ∃ U ∈ 𝓝 (c i 0 t₁), ∀ i', ∀ t' ∈ D i', c i' 0 t' ∈ U →
      ∃ t, |t - t₁| < ε ∧ ∀ s, c i' s t' = c i s t ∧ deriv (c i' s) t' = deriv (c i s) t ∧
        ν i' s t' = ν i s t)
    (hind : ∀ i s, ∀ t ∈ D i, LinearIndependent ℝ ![deriv (c i s) t, ν i s t])
    (hinj : ∀ s i i', ∀ t ∈ D i, ∀ t' ∈ D i', c i s t = c i' s t' → c i 0 t = c i' 0 t') :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ : ℝ → ℝ), Manifold.IsSupportedFamily univ Θ ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ u, τ u ∈ Icc (0 : ℝ) 1) ∧
      ∀ i, ∀ t ∈ D i, ∀ u, Θ u (c i 0 t) = c i (τ u) t ∧
        fderiv ℝ (Θ u) (c i 0 t) (deriv (c i 0) t) = deriv (c i (τ u)) t ∧
        fderiv ℝ (Θ u) (c i 0 t) (ν i 0 t) = ν i (τ u) t := by
  let A : I → ℝ → ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun i s t =>
    frameTransport (deriv (c i 0) t) (ν i 0 t) (deriv (c i s) t) (ν i s t)
  let p : (Σ i, D i) → ℝ × ℝ × ℝ := fun x => c x.1 0 x.2
  have hp : range p = ⋃ i, c i 0 '' D i := by
    ext y
    simp [p]
  have hdc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (c i q.1) q.2 := fun i =>
    ContDiff.fderiv_apply (f := fun (q : ℝ × ℝ) t => c i q.1 t) (k := fun _ => (1 : ℝ)) (m := ∞)
      ((hc i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      contDiff_const (by simp)
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q.2) := contDiff_const.prodMk contDiff_snd
  obtain ⟨f, hf, hfj⟩ := exists_contDiff_jet_of_local (p := p) (hp ▸ hK)
    (φ := fun x s => c x.1 s x.2) (L := fun x s => A x.1 s x.2) (by
      rintro ⟨i, t₁, ht₁⟩
      let J : Set ℝ := {t | LinearIndependent ℝ ![deriv (c i 0) t, ν i 0 t]}
      have hJ : IsOpen J := by
        refine isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun k => ?_)
        fin_cases k
        · exact (hdc i).continuous.comp (Continuous.prodMk_right 0)
        · exact (hν i).continuous.comp (Continuous.prodMk_right 0)
      obtain ⟨ε, hε, U, hU, hpU, g, hg, hgt⟩ := exists_local_jet (hc i) (A := A i) hJ
        (contDiffOn_frameTransport ((hdc i).comp h0).contDiffOn ((hν i).comp h0).contDiffOn
          (hdc i).contDiffOn (hν i).contDiffOn fun q hq => hq.2)
        (fun s t ht => frameTransport_left ht _ _) (hind i 0 t₁ ht₁)
        ((hind i 0 t₁ ht₁).ne_zero 0)
      obtain ⟨U', hU', hsepU⟩ := hsep i t₁ ht₁ ε hε
      refine ⟨U ∩ interior U', hU.inter isOpen_interior, ⟨hpU, mem_interior_iff_mem_nhds.2 hU'⟩, g,
        hg.mono (prod_mono_right inter_subset_left), ?_⟩
      rintro ⟨i', t', ht'⟩ hmem s
      obtain ⟨t, ht, he⟩ := hsepU i' t' ht' (interior_subset hmem.2)
      have hA : A i' s t' = A i s t := by
        simp only [A, (he s).2.1, (he s).2.2, (he 0).2.1, (he 0).2.2]
      simp only [p, hA, (he s).1, (he 0).1]
      exact hgt t ht s)
  have hjet : ∀ i, ∀ t ∈ D i, ∀ s, f (s, c i 0 t) - f (0, c i 0 t) + c i 0 t = c i s t ∧
      HasFDerivAt (fun y => f (s, y) - f (0, y) + y) (A i s t) (c i 0 t) := fun i t ht s => by
    obtain ⟨h1, h2⟩ := hfj ⟨i, t, ht⟩ s
    obtain ⟨h3, h4⟩ := hfj ⟨i, t, ht⟩ 0
    simp only [p] at h1 h2 h3 h4
    refine ⟨by rw [h1, h3, sub_add_cancel],
      ((h2.fun_sub h4).fun_add (hasFDerivAt_id _)).congr_fderiv ?_⟩
    simp only [A, frameTransport_self (hind i 0 t ht), sub_add_cancel]
  have hrep : ∀ y ∈ ⋃ i, c i 0 '' D i, ∃ i, ∃ t ∈ D i, y = c i 0 t := fun y hy => by
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hy
    exact ⟨i, t, ht, rfl⟩
  obtain ⟨Θ, τ, hΘ, -, hτ, hτ0, hτ1, hτI, hev⟩ := Manifold.exists_supportedFamily_extending
    (W := univ) (O := univ) (V := ∅) hK isOpen_univ (subset_univ _)
    (f := fun s y => f (s, y) - f (0, y) + y)
    ((hf.sub (hf.comp (contDiff_const.prodMk contDiff_snd))).add contDiff_snd).contDiffOn
    (fun y _ => by simp) isOpen_univ isOpen_empty (by simp) (fun s _ y hy y' hy' he => by
      obtain ⟨i, t, ht, rfl⟩ := hrep y hy
      obtain ⟨i', t', ht', rfl⟩ := hrep y' hy'
      exact hinj s i i' t ht t' ht' (((hjet i t ht s).1.symm.trans he).trans (hjet i' t' ht' s).1))
    (fun s _ y hy => by
      obtain ⟨i, t, ht, rfl⟩ := hrep y hy
      rw [(hjet i t ht s).2.fderiv]
      exact frameTransport_bijective (hind i 0 t ht) (hind i s t ht))
    (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨Θ, τ, hΘ, hτ, hτ0, hτ1, hτI, fun i t ht u => ?_⟩
  have hmem : c i 0 t ∈ ⋃ i, c i 0 '' D i := mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩
  have he : Θ u =ᶠ[𝓝 (c i 0 t)] fun y => f (τ u, y) - f (0, y) + y :=
    (hev.filter_mono (nhds_le_nhdsSet hmem)).mono fun y hy => hy u
  obtain ⟨h1, h2⟩ := hjet i t ht (τ u)
  rw [he.fderiv_eq, h2.fderiv, he.self_of_nhds]
  exact ⟨h1, frameTransport_left (hind i 0 t ht) _ _, frameTransport_right (hind i 0 t ht) _ _⟩

end TangleB

section FramedTangleB

open FramedTangleB

variable {a c : ℕ}

/-- **Isotopy extension for framed tangles.**  A smooth family of framed tangles, whose end points
may move, is induced by a family of diffeomorphisms of space that starts at the identity: they
carry the arcs and the closed components of the framed tangle at time `0`, parameter by parameter,
to those of the others, and their differentials carry its framing to the framings of the
others. -/
theorem exists_supportedFamily_of_isSmoothFamily {F : ℝ → FramedTangleB a c}
    (hF : IsSmoothFamily F) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ : ℝ → ℝ), Manifold.IsSupportedFamily univ Θ ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ u, τ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Θ u ((F 0).arc i t) = (F (τ u)).arc i t ∧
        fderiv ℝ (Θ u) ((F 0).arc i t) ((F 0).arcFrame i t) = (F (τ u)).arcFrame i t) ∧
      ∀ j t u, Θ u ((F 0).circle j t) = (F (τ u)).circle j t ∧
        fderiv ℝ (Θ u) ((F 0).circle j t) ((F 0).circleFrame j t) = (F (τ u)).circleFrame j t := by
  obtain ⟨⟨-, -, hA, hC⟩, hN, hM⟩ := hF
  have key := exists_supportedFamily_framed
    (I := Fin a ⊕ Fin c) (D := TangleB.familyDomain)
    (c := TangleB.familyCurve fun s => (F s).toTangleB)
    (ν := fun x s t => x.elim (fun i => (F s).arcFrame i t) fun j => (F s).circleFrame j t)
    (by rintro (i | j); exacts [hA i, hC j]) (by rintro (i | j); exacts [hN i, hM j]) ?_ ?_ ?_ ?_
  · obtain ⟨Θ, τ, hΘ, hτ, h0, h1, hI, h⟩ := key
    exact ⟨Θ, τ, hΘ, hτ, h0, h1, hI,
      fun i t ht u => ⟨(h (.inl i) t ht u).1, (h (.inl i) t ht u).2.2⟩,
      fun j t u => ⟨(h (.inr j) t (mem_univ t) u).1, (h (.inr j) t (mem_univ t) u).2.2⟩⟩
  · refine isCompact_iUnion ?_
    rintro (i | j)
    · exact isCompact_Icc.image ((F 0).arc_contDiff i).continuous
    · have e : TangleB.familyCurve (fun s => (F s).toTangleB) (.inr j) 0 ''
          TangleB.familyDomain (a := a) (.inr j) = range ((F 0).circle j) := image_univ
      rw [e]
      exact ((F 0).circle_periodic j).compact_of_continuous one_ne_zero
        ((F 0).circle_contDiff j).continuous
  · rintro (i | j) t₁ ht₁ ε hε
    · obtain ⟨U, hU, hUarc, hUcirc⟩ := (F 0).arc_separated i ht₁ hε
      refine ⟨U, hU, ?_⟩
      rintro (i' | j') t' ht' hmem
      · obtain ⟨rfl, hlt⟩ := hUarc i' t' ht' hmem
        exact ⟨t', hlt, fun s => ⟨rfl, rfl, rfl⟩⟩
      · exact absurd hmem (hUcirc j' t')
    · obtain ⟨U, hU, hUarc, hUcirc⟩ := (F 0).circle_separated j t₁ hε
      refine ⟨U, hU, ?_⟩
      rintro (i' | j') t' ht' hmem
      · exact absurd hmem (hUarc i' t' ht')
      · obtain ⟨rfl, m, hlt⟩ := hUcirc j' t' hmem
        have e : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Periodic f 1 → f t' = f (t' - m) := fun hp => by
          simpa using (hp.sub_int_mul_eq (x := t') m).symm
        exact ⟨t' - m, hlt, fun s => ⟨e ((F s).circle_periodic j'),
          e ((F s).toTangleB.deriv_circle_periodic j'), e ((F s).circleFrame_periodic j')⟩⟩
  · rintro (i | j) s t ht
    · exact (LinearIndependent.pair_iff' ((F s).arc_deriv_ne_zero i t ht)).2 fun r =>
        ((F s).arcFrame_not_tangent i t ht r).symm
    · exact (LinearIndependent.pair_iff' ((F s).circle_deriv_ne_zero j t)).2 fun r =>
        ((F s).circleFrame_not_tangent j t r).symm
  · rintro s (i | j) (i' | j') t ht t' ht' he
    · obtain ⟨rfl, rfl⟩ := (F s).arc_injective i i' t ht t' ht' he
      rfl
    · exact absurd he ((F s).arc_ne_circle i j' t ht t')
    · exact absurd he.symm ((F s).arc_ne_circle i' j t' ht' t)
    · obtain ⟨rfl, m, hm⟩ := (F s).toTangleB.circle_eq_imp he
      have h := (F 0).toTangleB.circle_add_int j t' m
      rwa [show t' + m = t by linarith] at h

/-- **Isotopy by diffeomorphisms.**  Two framed tangles are isotopic with free ends exactly when,
after a rescaling of the box of the first, a family of diffeomorphisms of space that starts at the
identity deforms it through framed tangles into the second, up to a change of parametrisation. -/
theorem freeEndIsotopic_iff_exists_diffeomorphisms {T T' : FramedTangleB a c} :
    T.FreeEndIsotopic T' ↔ ∃ T₁ : FramedTangleB a c, T.IsRescaling T₁ ∧
      ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (G : ℝ → FramedTangleB a c),
        Manifold.IsSupportedFamily univ Θ ∧
        (∀ u, (G u).width = T₁.width ∧ (G u).height = T₁.height) ∧
        (∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, (G u).arc i t = Θ u (T₁.arc i t) ∧
          (G u).arcFrame i t = fderiv ℝ (Θ u) (T₁.arc i t) (T₁.arcFrame i t)) ∧
        (∀ u j t, (G u).circle j t = Θ u (T₁.circle j t) ∧
          (G u).circleFrame j t = fderiv ℝ (Θ u) (T₁.circle j t) (T₁.circleFrame j t)) ∧
        (G 1).IsReparam T' := by
  constructor
  · rintro ⟨T₁, hres, F, hF, h0, h1⟩
    obtain ⟨Θ, τ, hΘ, -, -, hτ1, -, hA, hC⟩ := exists_supportedFamily_of_isSmoothFamily hF
    obtain ⟨σ, ρ, φ, ψ, hw, hh, hφ, hψ⟩ := (isReparam_iff_isReparamOf _ _).1 h0.symm
    have H : ∀ u, (F (τ u)).IsReparamOf T₁.width T₁.height (fun i t => Θ u (T₁.arc i t))
        (fun j t => Θ u (T₁.circle j t))
        (fun i t => fderiv ℝ (Θ u) (T₁.arc i t) (T₁.arcFrame i t))
        (fun j t => fderiv ℝ (Θ u) (T₁.circle j t) (T₁.circleFrame j t)) := fun u => by
      refine ⟨σ, ρ, φ, ψ, (hF.1.1 _).trans hw, (hF.1.2.1 _).trans hh, fun i => ?_, fun j => ?_⟩
      · obtain ⟨hd, e0, e1, he⟩ := hφ i
        refine ⟨hd, e0, e1, fun t ht => ?_⟩
        have ht' := hd.mem_Icc e0 e1 ht
        simp only [(he t ht).1, (he t ht).2]
        exact hA i _ ht' u
      · obtain ⟨hd, e1, he⟩ := hψ j
        refine ⟨hd, e1, fun t => ?_⟩
        simp only [(he t).1, (he t).2]
        exact hC j _ u
    refine ⟨T₁, hres, Θ, fun u => mkOfReparam _ _ _ _ _ _
      (fun i => hΘ.1.comp (contDiff_const.prodMk (T₁.arc_contDiff i)))
      (fun i => contDiff_fderiv_stage hΘ.1 contDiff_const (T₁.arc_contDiff i)
        (T₁.arcFrame_contDiff i)) ⟨_, H u⟩, hΘ, fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, (isReparam_mkOfReparam _ _ _ (H 1)).symm.trans ?_⟩
    rwa [hτ1]
  · rintro ⟨T₁, hres, Θ, G, hΘ, hbox, hA, hC, h1⟩
    have H : ∀ u, (G u).IsReparamOf T₁.width T₁.height (fun i t => Θ u (T₁.arc i t))
        (fun j t => Θ u (T₁.circle j t))
        (fun i t => fderiv ℝ (Θ u) (T₁.arc i t) (T₁.arcFrame i t))
        (fun j t => fderiv ℝ (Θ u) (T₁.circle j t) (T₁.circleFrame j t)) := fun u =>
      ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, (hbox u).1, (hbox u).2,
        fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t ht =>
          ⟨(hA u i t ht).1.symm, (hA u i t ht).2.symm⟩⟩,
        fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t =>
          ⟨(hC u j t).1.symm, (hC u j t).2.symm⟩⟩⟩
    have hid : Θ 0 = id := funext hΘ.2.1
    refine ⟨T₁, hres, fun u => mkOfReparam _ _ _ _ _ _
      (fun i => hΘ.1.comp (contDiff_const.prodMk (T₁.arc_contDiff i)))
      (fun i => contDiff_fderiv_stage hΘ.1 contDiff_const (T₁.arc_contDiff i)
        (T₁.arcFrame_contDiff i)) ⟨_, H u⟩,
      isSmoothFamily_mkOfReparam _ _ _ _ _ _ _
        (fun i => hΘ.1.comp (contDiff_fst.prodMk ((T₁.arc_contDiff i).comp contDiff_snd)))
        (fun j => hΘ.1.comp (contDiff_fst.prodMk ((T₁.circle_contDiff j).comp contDiff_snd)))
        (fun i => contDiff_fderiv_stage hΘ.1 contDiff_fst ((T₁.arc_contDiff i).comp contDiff_snd)
          ((T₁.arcFrame_contDiff i).comp contDiff_snd))
        (fun j => contDiff_fderiv_stage hΘ.1 contDiff_fst
          ((T₁.circle_contDiff j).comp contDiff_snd)
          ((T₁.circleFrame_contDiff j).comp contDiff_snd)),
      isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_) (fun i t _ => ?_) (fun j t => ?_),
      (isReparam_mkOfReparam _ _ _ (H 1)).symm.trans h1⟩
    · exact hΘ.2.1 _
    · exact hΘ.2.1 _
    · change fderiv ℝ (Θ 0) _ _ = _
      rw [hid, fderiv_id, ContinuousLinearMap.id_apply]
    · change fderiv ℝ (Θ 0) _ _ = _
      rw [hid, fderiv_id, ContinuousLinearMap.id_apply]

end FramedTangleB

end FurtherNotions

/-
The common part of a curve and a nearby curve.
-/
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.Neck.Pinching

/-!
# Common parts of curves

Off the node the curves of a pinching are near the limit curve.  Sections and forms are carried from
one curve to the other there.

## Main definitions

* `BareCurves.IsCommonPart`: a part of a curve is identified with a part of another curve.
* `BareCurves.carryForm`: a form with its support in the common part, along the other curve.

## Main results

* `BareCurves.Pinching.eventually_isCommonPart`: the common part of the curves of a pinching.
* `BareCurves.IsCommonPart.smul_mem_normalSections`: normal sections are carried back.
* `BareCurves.IsCommonPart.carryForm_mem`: forms are carried to forms.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S S' : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S']

/-- The map `φ`, with the inverse `ψ`, identifies the part `K` of the curve `u` with a part of the
curve `u'`.  There the maps `T p` carry the tangent spaces of `X` along `u` to those along `u'`,
with the inverse `T' p`, and the rotations `I p` to `I' (φ p)`. -/
structure IsCommonPart (J J' : EndoField E X) (i : M → X) (u : S → X) (u' : S' → X) (K : Set S)
    (φ : S → S') (ψ : S' → S) (T T' I : S → E →L[ℝ] E) (I' : S' → E →L[ℝ] E) : Prop where
  contMDiffAt_map : ∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ p
  contMDiffAt_inv : ∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ (φ p)
  inv_map : ∀ p ∈ K, ψ (φ p) = p
  map_inv : ∀ p ∈ K, ∀ᶠ q in 𝓝 (φ p), φ (ψ q) = q
  mem_boundary_iff : ∀ p ∈ K, φ p ∈ (𝓡∂ 2).boundary S' ↔ p ∈ (𝓡∂ 2).boundary S
  contMDiffAt : ∀ p ∈ K, ∀ w : S → E,
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p →
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u' (φ q), T q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) p
  contMDiffAt_symm : ∀ p ∈ K, ∀ w : S → E,
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u' (φ q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p →
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, T' q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) p
  symm_apply : ∀ p ∈ K, ∀ e, T' p (T p e) = e ∧ T p (T' p e) = e
  map_structure : ∀ p ∈ K, ∀ e,
    T p (structureAt J (u p) e) = structureAt J' (u' (φ p)) (T p e)
  map_curveDeriv : ∀ p ∈ K, ∀ a, ∃ b, T p (curveDeriv u p a) = curveDeriv u' (φ p) b
  map_threefoldDeriv : ∀ p ∈ K, p ∈ (𝓡∂ 2).boundary S → ∀ m v, i m = u p → ∃ m' v',
    i m' = u' (φ p) ∧ T p (threefoldDeriv i m v) = threefoldDeriv i m' v'
  turn_map : ∀ p ∈ K, ∀ e, I' (φ p) (T p e) = T p (I p e)

section Transport

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {i : M → X}
  {e₀ : P} {y : P → S → X} {K : Set S} {Θ Θ' : P → S → E →L[ℝ] E}
  (hT : IsTransport J' i e₀ y K Θ Θ')
include hT

/-- The nearby curves to which there is transport are smooth. -/
theorem IsTransport.eventually_contMDiffAt (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y e₀)) {p : S}
    (hp : p ∈ K) : ∀ᶠ q in 𝓝 (e₀, p), ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : P × S => y q.1 q.2) q := by
  filter_upwards [hT.contMDiffAt p hp] with q hq
  exact (Bundle.contMDiffAt_totalSpace.1 (hq (fun _ => 0) (contMDiffAt_field_iff.2
    ⟨(hy.comp contMDiff_snd) q, by simpa using contMDiffAt_const⟩))).1

/-- Curves that are near a curve over a compact set have a common part with it. -/
theorem IsTransport.eventually_forall_isCommonPart [FiniteDimensional ℝ E]
    (hK : IsCompact K) (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y e₀)) :
    ∀ᶠ e in 𝓝 e₀, ∀ {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
      {v : S' → X} {φ : S → S'} {ψ : S' → S} {I : S → E →L[ℝ] E} {I' : S' → E →L[ℝ] E},
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v → (∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ p ∧
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ (φ p) ∧
        (∀ᶠ q in 𝓝 p, ψ (φ q) = q ∧ v (φ q) = y e q ∧
          (φ q ∈ (𝓡∂ 2).boundary S' ↔ q ∈ (𝓡∂ 2).boundary S)) ∧
        ∀ᶠ q in 𝓝 (φ p), φ (ψ q) = q) → (∀ p ∈ K, ∀ a, I' (φ p) (Θ e p a) = Θ e p (I p a)) →
      IsCommonPart (J' e₀) (J' e) i (y e₀) v K φ ψ (Θ e) (Θ' e) I I' := by
  have hev {Q : P × S → Prop} (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), Q q) :
      ∀ᶠ e in 𝓝 e₀, ∀ p ∈ K, Q (e, p) := hK.eventually_forall_of_forall_eventually h
  filter_upwards [hev hT.contMDiffAt, hev hT.contMDiffAt_symm, hev hT.symm_apply,
    hev hT.map_structure, hev hT.map_curveDeriv, hev hT.map_threefoldDeriv,
    hev fun p hp => hT.eventually_contMDiffAt hy hp] with e h1 h2 h3 h4 h5 h6 h13 S' _ _ v φ ψ I I'
    h9 h7 h8
  have h10 (p) (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, v (φ q) = y e q :=
    (h7 p hp).2.2.1.mono fun q hq => hq.2.1
  have h11 (p) (hp : p ∈ K) : v (φ p) = y e p := (h10 p hp).self_of_nhds
  have h12 (p : S) : ContMDiffAt (𝓡∂ 2) (𝓘(ℝ, P).prod (𝓡∂ 2)) ∞ (fun q : S => (e, q)) p :=
    contMDiffAt_const.prodMk contMDiffAt_id
  refine ⟨fun p hp => (h7 p hp).1, fun p hp => (h7 p hp).2.1,
    fun p hp => (h7 p hp).2.2.1.self_of_nhds.1, fun p hp => (h7 p hp).2.2.2,
    fun p hp => (h7 p hp).2.2.1.self_of_nhds.2.2, fun p hp w hw => ?_, fun p hp w hw => ?_,
    fun p hp a => h3 p hp a, fun p hp a => ?_, fun p hp a => ?_, fun p hp hp' m v hm => ?_, h8⟩
  · refine ((h1 p hp (fun q => w q.2) (hw.comp (e, p) contMDiffAt_snd)).comp p
      (h12 p)).congr_of_eventuallyEq ?_
    filter_upwards [h10 p hp] with q hq
    exact congrArg (fun x => (⟨x, Θ e q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) hq
  · refine contMDiffAt_field_apply (I := fun q : P × S => Θ' q.1 q.2)
      (f := fun q => y q.1 q.2) (h13 p hp) (h2 p hp) (h12 p) rfl
      (hw.congr_of_eventuallyEq ?_)
    filter_upwards [h10 p hp] with q hq
    exact congrArg (fun x => (⟨x, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) hq.symm
  · exact (h4 p hp a).trans (by rw [← h11 p hp])
  · obtain ⟨b, hb⟩ := h5 p hp a
    refine ⟨mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p b, hb.trans ?_⟩
    have h14 := mfderiv_comp p ((h9 (φ p)).mdifferentiableAt (by simp))
      ((h7 p hp).1.mdifferentiableAt (by simp))
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b)
      ((Filter.EventuallyEq.mfderiv_eq (h10 p hp)).symm.trans h14)
  · obtain ⟨m', v', hm', hv'⟩ := h6 p hp hp' m v hm
    exact ⟨m', v', hm'.trans (h11 p hp).symm, hv'⟩

end Transport

/-- Curves of a family that are near its limit over a compact set have a common part with it. -/
theorem IsTransport.eventually_isCommonPart [FiniteDimensional ℝ E] [IsManifold (𝓡∂ 2) ∞ S]
    {J' : ℝ → EndoField E X} {i : M → X} {y : ℝ → S → X} {K : Set S} {Θ Θ' : ℝ → S → E →L[ℝ] E}
    (hT : IsTransport J' i 0 y K Θ Θ') (hK : IsCompact K)
    (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y 0))
    {v : ℝ → BareMap (range i)} (hv : ∀ᶠ r in 𝓝[>] 0, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v r).toFun)
    {φ : ∀ r, S → (v r).carrier} {ψ : ∀ r, (v r).carrier → S}
    (hφ : ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ r) p ∧
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ r) (φ r p) ∧
      (∀ᶠ q in 𝓝 p, ψ r (φ r q) = q ∧ (v r).toFun (φ r q) = y r q ∧
        (φ r q ∈ (𝓡∂ 2).boundary (v r).carrier ↔ q ∈ (𝓡∂ 2).boundary S)) ∧
      ∀ᶠ q in 𝓝 (φ r p), φ r (ψ r q) = q) {I : S → E →L[ℝ] E}
    {I' : ∀ r, (v r).carrier → E →L[ℝ] E}
    (hI : ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ K, ∀ e, I' r (φ r p) (Θ r p e) = Θ r p (I p e)) :
    ∀ᶠ r in 𝓝[>] 0, IsCommonPart (J' 0) (J' r) i (y 0) (v r).toFun K (φ r) (ψ r) (Θ r) (Θ' r) I
      (I' r) := by
  filter_upwards [nhdsWithin_le_nhds (hT.eventually_forall_isCommonPart hK hy), hv, hφ, hI]
    with r h1 h2 h3 h4 using h1 h2 h3 h4

/-- The curves of a pinching have a common part with the limit curve. -/
theorem Pinching.eventually_isCommonPart [FiniteDimensional ℝ E]
    [BorderedRiemannSurface S] [CompactSpace S] {J' : ℝ → EndoField E X} {i : M → X} {u : S → X}
    {I : S → E →L[ℝ] E} {v : ℝ → BareMap (range i)} (P : Pinching J' i u I v) :
    ∀ᶠ r in 𝓝[>] 0, IsCommonPart (J' 0) (J' r) i u (v r).toFun (interior P.disc)ᶜ (P.map r)
      (P.inv r) (P.transport r) (P.transportInv r) I (P.turn r) := by
  obtain ⟨z, hz, -⟩ := P.exists_jump
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (P.path 0) := by
    rw [P.path_zero]
    exact fun p => (Bundle.contMDiffAt_totalSpace.1 (hz.1 p)).1
  have h := P.isTransport.eventually_isCommonPart isOpen_interior.isClosed_compl.isCompact
    hu (P.isBorderedCurve.mono fun r hr => hr.contMDiff) P.contMDiffAt_map
    P.turn_map
  rwa [P.path_zero] at h

/-- The form `f` along `u`, which is zero off `D`, as a form along `u'`. -/
def carryForm (u : S → X) (u' : S' → X) (φ : S → S') (ψ : S' → S) (T T' : S → E →L[ℝ] E) (D : Set S)
    (f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (p : S') : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  open Classical in
  if p ∈ φ '' D then (T (ψ p)).comp ((f (ψ p)).comp (LinearMap.toContinuousLinearMap
    ((curveDeriv (E := E) u (ψ p)).toLinearMap.leftInverse ∘ₗ (T' (ψ p)).toLinearMap ∘ₗ
      (curveDeriv (E := E) u' p).toLinearMap))) else 0

/-- Injective linear maps between the images of injective linear maps of the same space are onto. -/
private theorem exists_apply_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A B : V →L[ℝ] E} (hA : Function.Injective A)
    (hB : Function.Injective B) {T : E →L[ℝ] E} (hT : Function.Injective T)
    (h : ∀ a, ∃ b, T (A a) = B b) (b : V) : ∃ a, T (A a) = B b := by
  let L := B.toLinearMap
  have hL (a) : L (L.leftInverse (T (A a))) = T (A a) := by
    obtain ⟨b, hb⟩ := h a
    rw [hb]
    exact congrArg L (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 hB) b)
  let g := L.leftInverse ∘ₗ T.toLinearMap ∘ₗ A.toLinearMap
  have hg : Function.Injective g := fun a a' haa' =>
    hA (hT (((hL a).symm.trans (congrArg L haa')).trans (hL a')))
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hg b
  exact ⟨a, (hL a).symm.trans (congrArg L ha)⟩

namespace IsCommonPart

variable {J J' : EndoField E X} {i : M → X} {u : S → X} {u' : S' → X} {K : Set S} {φ : S → S'}
  {ψ : S' → S} {T T' I : S → E →L[ℝ] E} {I' : S' → E →L[ℝ] E}
  (h : IsCommonPart J J' i u u' K φ ψ T T' I I')
include h

/-- The maps back commute with the rotations. -/
theorem symm_turn {p : S} (hp : p ∈ K) (e : E) : T' p (I' (φ p) e) = I p (T' p e) := by
  conv_lhs => rw [← (h.symm_apply p hp e).2, h.turn_map p hp, (h.symm_apply p hp _).1]

/-- The maps are injective. -/
theorem injective {p : S} (hp : p ∈ K) : Function.Injective (T p) := fun a b hab => by
  rw [← (h.symm_apply p hp a).1, hab, (h.symm_apply p hp b).1]

/-- The maps carry the tangent spaces of the threefold onto each other. -/
theorem exists_threefoldDeriv (hu : IsBorderedCurve J i u) {p : S} (hp : p ∈ K)
    (hp' : p ∈ (𝓡∂ 2).boundary S) {m m' : M} (hm : i m = u p) (hm' : i m' = u' (φ p))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ w, T p (threefoldDeriv i m w) = threefoldDeriv i m' v := by
  have hr (m) : Function.Injective (threefoldDeriv (E := E) i m) := fun a b hab =>
    sub_eq_zero.1 (hu.isTotallyReal m (a - b) 0 (by simp [hab]))
  refine exists_apply_eq (hr m) (hr m') (h.injective hp) (fun a => ?_) v
  obtain ⟨m₁, v₁, h1, h2⟩ := h.map_threefoldDeriv p hp hp' m a hm
  obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (h1.trans hm'.symm)
  exact ⟨v₁, h2⟩

/-- Normal sections along the other curve, carried back and cut off, are normal sections. -/
theorem smul_mem_normalSections (hu : IsBorderedCurve J i u) {w : S' → E}
    (hw : w ∈ normalSections u' i I') {χ : S → ℝ} (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ)
    (hs : tsupport χ ⊆ K) : (fun p => χ p • T' p (w (φ p))) ∈ normalSections u i I := by
  have hχ' {p} (hp : χ p ≠ 0) : p ∈ K := hs (subset_tsupport _ hp)
  refine ⟨fun p => contMDiffAt_field_iff.2 ⟨hu.contMDiff p, ?_⟩, fun p => ?_, fun p hp => ?_⟩
  · simp only [map_smul]
    exact contMDiffAt_smul_of_tsupport (hχ p) fun hp => (contMDiffAt_field_iff.1
      (h.contMDiffAt_symm p (hs hp) _ ((hw.1 (φ p)).comp p (h.contMDiffAt_map p (hs hp))))).2
  · by_cases hp : χ p = 0
    · simp [hp]
    · rw [map_smul, map_smul, ← h.symm_turn (hχ' hp), ← h.symm_turn (hχ' hp), hw.2.1, map_neg,
        smul_neg]
  · by_cases hp' : χ p = 0
    · obtain ⟨m, hm⟩ := hu.mapsTo hp
      exact ⟨m, hm, 0, by simp [hp']⟩
    · obtain ⟨m, hm⟩ := hu.mapsTo hp
      obtain ⟨m', hm', v', hv'⟩ := hw.2.2 _ ((h.mem_boundary_iff p (hχ' hp')).2 hp)
      obtain ⟨v, hv⟩ := h.exists_threefoldDeriv hu (hχ' hp') hp hm hm' v'
      refine ⟨m, hm, χ p • v, ?_⟩
      beta_reduce
      rw [hv', ← hv, map_neg, h.symm_turn (hχ' hp'), h.symm_turn (hχ' hp'),
        (h.symm_apply p (hχ' hp') _).1]
      simp

variable (hi : ∀ p, Function.Injective (curveDeriv (E := E) u p))
include hi

/-- The maps carry the tangent planes of the curves onto each other. -/
theorem exists_curveDeriv (hi' : ∀ p, Function.Injective (curveDeriv (E := E) u' p)) {p : S}
    (hp : p ∈ K) (b : EuclideanSpace ℝ (Fin 2)) :
    ∃ a, T p (curveDeriv u p a) = curveDeriv u' (φ p) b :=
  exists_apply_eq (hi p) (hi' _) (h.injective hp) (h.map_curveDeriv p hp) b

variable {D : Set S} {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : ∀ p ∉ D, f p = 0)
include hf

/-- The values of a form that is carried to the other curve. -/
theorem carryForm_apply {p : S} (hp : p ∈ K) {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : T p (curveDeriv u p a) = curveDeriv u' (φ p) b) :
    carryForm u u' φ ψ T T' D f (φ p) b = T p (f p a) := by
  rw [carryForm]
  split_ifs with h1
  · have h2 : (curveDeriv (E := E) u p).toLinearMap.leftInverse
        (T' p (curveDeriv u' (φ p) b)) = a := by
      rw [← hab, (h.symm_apply p hp _).1]
      exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (hi p)) a
    rw [h.inv_map p hp]
    exact congrArg (fun a => T p (f p a)) h2
  · rw [hf p fun h2 => h1 ⟨p, h2, rfl⟩]
    simp

/-- Forms with values in the normal planes are carried to such forms. -/
theorem carryForm_mem [FiniteDimensional ℝ E] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S']
    [CompactSpace S] [T2Space S'] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hu' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u')
    (hi' : ∀ p, Function.Injective (curveDeriv (E := E) u' p))
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hh' : ∀ p v, curveDeriv (E := E) u' p (turn v) = structureAt J' (u' p) (curveDeriv u' p v))
    (hD : closure D ⊆ interior K) (hfm : f ∈ bundleForms J u fun p => -(I p).comp (I p)) :
    carryForm u u' φ ψ T T' D f ∈ bundleForms J' u' fun p => -(I' p).comp (I' p) := by
  refine ⟨fun v => ?_, fun p b => ?_⟩
  · have hpr : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2) ∞ fun w : TangentBundle (𝓡∂ 2) S' => w.1 :=
      Bundle.contMDiff_proj _
    by_cases hv : v.1 ∈ φ '' closure D
    · obtain ⟨p, hp, hpv⟩ := hv
      have hpK := interior_subset (hD hp)
      have h0 : ψ v.1 = p := by rw [← hpv, h.inv_map p hpK]
      have h1 : ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2) ∞ (fun w : TangentBundle (𝓡∂ 2) S' => ψ w.1) v :=
        (h.contMDiffAt_inv p hpK).comp_of_eq (hpr v) hpv.symm
      have h2 := h.map_inv p hpK
      have h3 := mem_interior_iff_mem_nhds.1 (hD hp)
      rw [hpv] at h2
      rw [← h0] at h3
      replace h2 : ∀ᶠ w in 𝓝 v, φ (ψ w.1) = w.1 := (hpr v).continuousAt.eventually h2
      replace h3 : ∀ᶠ w in 𝓝 v, ψ w.1 ∈ K := h1.continuousAt.eventually h3
      have h4 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun w : TangentBundle (𝓡∂ 2) S' =>
          (⟨u (ψ w.1), T' (ψ w.1) (curveDeriv u' w.1 w.2)⟩ : TangentBundle 𝓘(ℝ, E) X)) v := by
        refine contMDiffAt_field_apply (I := T') (f := fun q => u' (φ q))
          ((hu' (φ p)).comp p (h.contMDiffAt_map p hpK)) (h.contMDiffAt_symm p hpK) h1 h0
          (((hu'.contMDiff_tangentMap (m := ∞) (by simp)) v).congr_of_eventuallyEq ?_)
        filter_upwards [h2] with w hw
        exact congrArg (fun q => (⟨u' q, curveDeriv (E := E) u' w.1 w.2⟩ :
          TangentBundle 𝓘(ℝ, E) X)) hw
      let a (w : TangentBundle (𝓡∂ 2) S') : EuclideanSpace ℝ (Fin 2) :=
        (curveDeriv (E := E) u (ψ w.1)).toLinearMap.leftInverse
          (T' (ψ w.1) (curveDeriv (E := E) u' w.1 w.2))
      have h5 : ∀ᶠ w in 𝓝 v, curveDeriv (E := E) u (ψ w.1) (a w) =
          T' (ψ w.1) (curveDeriv (E := E) u' w.1 w.2) := by
        filter_upwards [h2, h3] with w h5 h6
        obtain ⟨b, hb⟩ := h.exists_curveDeriv hi hi' h6 w.2
        rw [h5] at hb
        have h7 : T' (ψ w.1) (curveDeriv (E := E) u' w.1 w.2) = curveDeriv u (ψ w.1) b := by
          rw [← (h.symm_apply _ h6 (curveDeriv u (ψ w.1) b)).1]
          exact congrArg _ hb.symm
        change curveDeriv u (ψ w.1) ((curveDeriv (E := E) u (ψ w.1)).toLinearMap.leftInverse
          (T' (ψ w.1) (curveDeriv (E := E) u' w.1 w.2))) = _
        rw [h7]
        exact congrArg _ (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (hi _)) b)
      have h6 : ContMDiffAt (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun w : TangentBundle (𝓡∂ 2) S' =>
          (⟨ψ w.1, a w⟩ : TangentBundle (𝓡∂ 2) S)) v := by
        refine contMDiffAt_of_curveDeriv (y := fun _ : ℝ => u) (e := fun _ => 0)
          ((hu.comp contMDiff_snd) _) (hi _) contMDiffAt_const h1 (h4.congr_of_eventuallyEq ?_)
        filter_upwards [h5] with w hw
        exact congrArg (Bundle.TotalSpace.mk _) hw
      have h7 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun w : TangentBundle (𝓡∂ 2) S' =>
          (⟨u' (φ (ψ w.1)), T (ψ w.1) (f (ψ w.1) (a w))⟩ : TangentBundle 𝓘(ℝ, E) X)) v :=
        contMDiffAt_field_apply (I := T) (f := u) (g := fun q => u' (φ q)) (hu p)
          (h.contMDiffAt p hpK) h1 h0 ((hfm.1 _).comp v h6)
      refine h7.congr_of_eventuallyEq ?_
      filter_upwards [h2, h3, h5] with w h8 h9 h10
      have h11 := h.carryForm_apply hi hf h9 (a := a w) (b := w.2) (by
        rw [h10, (h.symm_apply _ h9 _).2, h8])
      rw [h8] at h11
      exact (congrArg (Bundle.TotalSpace.mk _) h11).trans (congrArg (fun q => (⟨u' q,
        T (ψ w.1) (f (ψ w.1) (a w))⟩ : TangentBundle 𝓘(ℝ, E) X)) h8.symm)
    · have h1 : IsClosed (φ '' closure D) := (isClosed_closure.isCompact.image_of_continuousOn
        fun p hp => (h.contMDiffAt_map p
          (interior_subset (hD hp))).continuousAt.continuousWithinAt).isClosed
      have h2 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun w : TangentBundle (𝓡∂ 2) S' =>
          (⟨u' w.1, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)) v :=
        contMDiffAt_field_iff.2 ⟨(hu'.comp hpr) v, by simpa using contMDiffAt_const⟩
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(hpr v).continuousAt.eventually (h1.isOpen_compl.mem_nhds hv)] with w hw
      have h3 : carryForm u u' φ ψ T T' D f w.1 = 0 :=
        if_neg fun h4 => hw (image_mono subset_closure h4)
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
        (⟨u' w.1, L w.2⟩ : TangentBundle 𝓘(ℝ, E) X)) h3
  · by_cases hp : p ∈ φ '' D
    · obtain ⟨p, hp, rfl⟩ := hp
      have hpK := interior_subset (hD (subset_closure hp))
      obtain ⟨a, ha⟩ := h.exists_curveDeriv hi hi' hpK b
      rw [h.carryForm_apply hi hf hpK ha, h.carryForm_apply hi hf hpK (a := turn a) (by
        rw [hh, h.map_structure p hpK, ha, hh']), (hfm.2 p a).2, map_neg, h.map_structure p hpK]
      refine ⟨?_, rfl⟩
      conv_rhs => rw [← (hfm.2 p a).1]
      simp [h.turn_map p hpK]
    · simp [carryForm, hp]

omit hi hf in
/-- Forms are carried so that the rotations correspond to each other. -/
theorem carryForm_comp (hD : D ⊆ K) : carryForm u u' φ ψ T T' D (fun p => (I p).comp (f p)) =
    fun p => (I' p).comp (carryForm u u' φ ψ T T' D f p) := by
  funext p
  by_cases hp : p ∈ φ '' D
  · rw [carryForm, carryForm, if_pos hp, if_pos hp]
    obtain ⟨p, hp, rfl⟩ := hp
    rw [h.inv_map p (hD hp)]
    exact ContinuousLinearMap.ext fun b => (h.turn_map p (hD hp) _).symm
  · simp [carryForm, hp]

end IsCommonPart

end BareCurves

end

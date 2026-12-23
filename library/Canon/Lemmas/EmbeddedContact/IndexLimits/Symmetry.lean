/-
Relative intersection numbers do not depend on the order of the surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.CommonCopy

/-!
# Symmetry of relative intersection numbers

The relative intersection number of `u` and `v` is the number of intersections of `u` with `v` after
a short motion in the direction of the frame.  If the motion is a flow, then `u` meets the moved
surface `v` where `u`, moved back, meets `v`.  A short motion in the opposite direction counts the
same number, since opposite frames do not turn about each other.

## Main results

* `EmbeddedContact.HasRelativeIntersection.eventually_hasIntersectionNumber`: short motions in the
  direction of the frame give the relative intersection number.
* `EmbeddedContact.HasRelativeIntersection.symm`: the symmetry.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- **Common points of two families of punctured surfaces** at one time form a compact set. -/
theorem isCompact_setOf_eq_at {M D D' : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace D]
    [CompactSpace D] [TopologicalSpace D'] [CompactSpace D'] {G : ℝ → D → ℝ × M}
    {H : ℝ → D' → ℝ × M} {A : Finset D} {A' : Finset D'}
    (hG : ContinuousOn (fun q : ℝ × D => G q.1 q.2) (Icc 0 1 ×ˢ (A : Set D)ᶜ))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ (A' : Set D')ᶜ))
    {σ : D → ℤˣ} {C : D → Set M} {σ' : D' → ℤˣ} {C' : D' → Set M}
    (hA : ∀ p ∈ A, TendsToEnd G p (σ p) (C p) ∧ IsCompact (C p))
    (hA' : ∀ p ∈ A', TendsToEnd H p (σ' p) (C' p) ∧ IsCompact (C' p))
    (hd : ∀ p ∈ A, ∀ p' ∈ A', σ p = σ' p' → Disjoint (C p) (C' p')) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCompact {r ∈ (A : Set D)ᶜ ×ˢ (A' : Set D')ᶜ | G t r.1 = H t r.2} := by
  convert ((isCompact_setOf_eq hG hH hA hA' hd).inter_right
    ((isClosed_singleton (x := t)).preimage continuous_fst)).image continuous_snd using 1
  ext r
  exact ⟨fun hr => ⟨(t, r), ⟨⟨ht, hr.1.1, hr.1.2, hr.2⟩, rfl⟩, rfl⟩, by
    rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact ⟨⟨hx.2.1, hx.2.2.1⟩, hx.2.2.2⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {P : ℝ → M → M}

/-- The opposite motion. -/
theorem IsMotion.neg (hP : IsMotion P ψ) : IsMotion (fun t => P (-t)) fun x => -ψ x where
  contMDiff := hP.contMDiff.comp (f := fun r : ℝ × M => (-r.1, r.2))
    ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  map_zero x := by rw [neg_zero, hP.map_zero]
  hasMFDerivAt x := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 (-ContinuousLinearMap.id ℝ ℝ) :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).neg.hasMFDerivAt
    have h2 := hP.hasMFDerivAt x
    rw [← neg_zero] at h2
    exact (h2.comp (0 : ℝ) h1).congr_mfderiv (ContinuousLinearMap.ext fun t =>
      (neg_smul (R := ℝ) (M := EuclideanSpace ℝ (Fin 3)) t (ψ x)).trans (smul_neg _ _).symm)

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u v : Parametrisation M} {q : ℤ}

/-- Opposite frames do not turn about each other. -/
theorem hasTurns_neg (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {C : Set M}
    (hC : C ∈ reebOrbits α) (hψ : IsFrameOn α ψ C) : HasTurns α J ψ (fun x => -ψ x) C 0 := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  refine ⟨γ, T, fun _ => 1 / 2, hγ, rfl, continuous_const, fun t => ?_, by simp⟩
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ (γ t)
  obtain ⟨h1, h2⟩ := hψ (γ t) (mem_range_self t)
  have h3 : frameCoord α J ψ (γ t) (-ψ (γ t)) = -1 :=
    (frameCoord_eq (α := α) (J := J) ψ (γ t) (-ψ (γ t))).trans ((map_neg _ _).trans
      (congrArg _ (h.planeCoord_self ((hA _).symm.trans h1) h2)))
  have h4 : (2 * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h3, h4, Complex.exp_pi_mul_I, norm_neg, norm_one, Complex.ofReal_one, one_mul]

/-- **Short motions** in the direction of the frame give the relative intersection number. -/
theorem HasRelativeIntersection.eventually_hasIntersectionNumber [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : HasRelativeIntersection α ψ u v q) (hP : IsMotion P ψ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.moved (P ε) r.2} ∧
        HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (P ε)) q := by
  obtain ⟨σ, C, hC⟩ := h.1.exists_ends hα
  obtain ⟨σ', C', hC'⟩ := h.2.1.exists_ends hα
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id h.1
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id h.2.1
  filter_upwards [h.eventually_eq hα hJ he hP, (Finset.eventually_all u.punctures).2 fun p hp =>
    (Finset.eventually_all v.punctures).2 fun p' hp' =>
      hP.eventually_notMem hα (hC p hp).2.1 (hC' p' hp').2.1 (hC' p' hp').2.2] with ε h1 h2
  have hPs : ContMDiff (𝓡 3) (𝓡 3) ∞ (P ε) :=
    hP.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hQ := hPs.continuous.comp (continuous_snd (X := ℝ))
  have hc := isCompact_setOf_eq_at (G := fun _ => u.map) (H := fun _ => v.moved (P ε))
    (hus.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    ((continuousOn_moved hvs.continuousOn hPs.continuous).comp continuousOn_snd fun q hq => hq.2)
    (fun p hp => (hC p hp).1) (σ' := σ')
    (C' := fun p => (fun q : ℝ × M => P ε q.2) '' (Icc 0 1 ×ˢ C' p))
    (fun p hp => ⟨(hC' p hp).1.1.map (Q := fun _ => P ε) hQ,
      (isCompact_Icc.prod (hC' p hp).1.2).image hQ⟩)
    (fun p hp p' hp' _ => disjoint_left.2 (by
      rintro _ hx ⟨q, hq, rfl⟩
      exact h2 p hp p' hp' q.2 hq.2 hx)) (left_mem_Icc.2 zero_le_one)
  obtain ⟨n, hn⟩ := exists_hasIntersectionNumber hα u.isOpen_interior v.isOpen_interior
    (u.isOpen_interior.prod v.isOpen_interior) subset_rfl hus
    ((contMDiff_fst.comp_contMDiffOn hvs).prodMk
      (hPs.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hvs))) hc
  exact ⟨hc, h1 n hn ▸ hn⟩

/-- The surface `u` meets the surface `v`, moved by a flow, where `u`, moved back, meets `v`. -/
theorem HasIntersectionNumber.moved_neg [IsManifold 𝓘(ℂ) ω u.Domain] [T2Space u.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] [T2Space v.Domain] (hu : ContinuousOn u.map u.interior)
    (hv : ContinuousOn v.map v.interior) (hP : Continuous fun r : ℝ × M => P r.1 r.2)
    (hP0 : ∀ x, P 0 x = x) (hPa : ∀ s t x, P (s + t) x = P s (P t x)) {ε : ℝ}
    (hc : IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.moved (P ε) r.2})
    (h : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (P ε)) q) :
    HasIntersectionNumber α (v.interior ×ˢ u.interior) v.map (u.moved (P (-ε))) q := by
  have hmoved {w : Parametrisation M} (hw : ContinuousOn w.map w.interior) {f : ℝ → ℝ}
      (hf : Continuous f) : ContinuousOn (fun r : ℝ × w.Domain => w.moved (P (f r.1)) r.2)
        (Icc 0 1 ×ˢ w.interior) := by
    have h1 := hw.comp (f := fun r : ℝ × w.Domain => r.2) (s := Icc 0 1 ×ˢ w.interior)
      continuousOn_snd fun r hr => hr.2
    exact h1.fst.prodMk (hP.comp_continuousOn ((hf.comp continuous_fst).continuousOn.prodMk h1.snd))
  have hid {w : Parametrisation M} : w.moved (P 0) = w.map := funext fun x => by
    simp only [Parametrisation.moved, hP0, Prod.mk.eta]
  have hmeet (t : ℝ) (x y : M) : P (-(t * ε)) x = P ((1 - t) * ε) y ↔ x = P ε y := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := congrArg (P (t * ε)) h
      rwa [← hPa, ← hPa, add_neg_cancel, hP0, ← add_mul, add_sub_cancel, one_mul] at h1
    · rw [h, ← hPa]
      congr 1
      ring
  have h1 := HasIntersectionNumber.of_homotopy (α := α) (n := q)
    (G := fun t => u.moved (P (-(t * ε)))) (H := fun t => v.moved (P ((1 - t) * ε)))
    (u.isOpen_interior.prod v.isOpen_interior) subset_rfl
    (hmoved hu (f := fun t => -(t * ε)) (by fun_prop))
    (hmoved hv (f := fun t => (1 - t) * ε) (by fun_prop)) ?_ (by simpa [hid] using h)
  · simpa [hid] using h1.swap
  · convert isCompact_Icc (a := (0 : ℝ)) (b := 1).prod hc using 1
    ext ⟨t, z, w⟩
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [Parametrisation.moved, Prod.ext_iff, hmeet]

/-- **Symmetry** of relative intersection numbers. -/
theorem HasRelativeIntersection.symm [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (h : HasRelativeIntersection α ψ u v q) : HasRelativeIntersection α ψ v u q := by
  obtain ⟨P, hP, hP0, hPc, hPa, -⟩ := Manifold.exists_contMDiff_flow hψ (K := univ) isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hM : IsMotion P ψ := ⟨hP, hP0, fun x => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (show EuclideanSpace ℝ (Fin 3) from ψ (P 0 x))) := hPc x 0
    rwa [hP0] at h1⟩
  obtain ⟨q', hq'⟩ := exists_hasRelativeIntersection hα he hψ h.2.1 h.1
  obtain ⟨hu1, hu2, hu3, hus, hue⟩ := id h.1
  obtain ⟨hv1, hv2, hv3, hvs, hve⟩ := id h.2.1
  choose! σ C k hC using hue
  choose! σ' C' k' hC' using hve
  have hneg : IsFramedSurface α (fun x => -ψ x) u := by
    refine ⟨hu1, hu2, hu3, hus, fun p hp => ⟨σ p, C p, k p, (hC p hp).1, fun y hy => ?_,
      fun y _ => hψ.neg_section.continuous.continuousAt⟩⟩
    obtain ⟨A, -, hA, -⟩ := exists_isComplexPlane hα hJ y
    obtain ⟨h1, h2⟩ := (hC p hp).2.1 y hy
    exact ⟨(hA _).trans ((map_neg A _).trans (neg_eq_zero.2 ((hA _).symm.trans h1))),
      neg_ne_zero.2 h2⟩
  have h1 := hM.eventually_eq_add (d := 0) hα hJ he hM.neg h.2.1 h.1 hneg
    ⟨σ', C', k', fun p hp => (hC' p hp).1, rfl, rfl⟩ ⟨σ, C, k, fun p hp => (hC p hp).1, rfl, rfl⟩
    fun B hB => by
      obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem_support_union (Finset.mem_inter.1 hB).2
      obtain ⟨⟨-, γ, T, -, hγ, hγC, -⟩, hp', -⟩ := hC p hp
      exact hasTurns_neg hα hJ ⟨γ, T, hγ, hγC⟩ hp'
  obtain ⟨ε, ⟨h2, h3⟩, ⟨-, h4⟩, h5⟩ := ((h.eventually_hasIntersectionNumber hα hJ he hM).and
    ((hq'.eventually_hasIntersectionNumber hα hJ he hM).and h1)).exists
  have h6 : q = q' := by
    simpa using h5 q' q h4 (h3.moved_neg hus.continuousOn hvs.continuousOn hP.continuous hP0 hPa h2)
  exact h6 ▸ hq'

end EmbeddedContact

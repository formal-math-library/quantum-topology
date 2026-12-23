/-
The relative intersection number is well defined.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Intersection.Count
import Canon.Lemmas.EmbeddedContact.Intersection.Motion

/-!
# The relative intersection number is well defined

On a closed contact manifold the number of intersections of a curve with a pushed copy of a second
one depends neither on the motion along the frame nor on the copy.

## Main results

* `EmbeddedContact.eventually_count_eq`: it stays the same when the velocity of the motion is
  changed through frames.
* `EmbeddedContact.HasRelativeIntersection.eventually_eq`: it is the number of intersections of all
  copies that are pushed a small way along the frame.
* `EmbeddedContact.HasRelativeIntersection.unique`: the relative intersection number is unique.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {u v : Parametrisation M}

/-- A surface moved by a family of maps is joined to itself by the family, when all intersections
with a second surface remain in a compact set. -/
theorem areJoined_moved [T2Space v.Domain] {D : Type*} [TopologicalSpace D] {f : D → ℝ × M}
    {φ : ℝ × M → M} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ φ)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    {K : Set (D × v.surface)} (hK : IsCompact K)
    (hKm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b, f a = v.moved (fun x => φ (s, x)) b → (a, b) ∈ K) :
    AreJoined f (v.moved fun x => φ (0, x)) (v.moved fun x => φ (1, x)) := by
  let τ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × v.surface => v.moved (fun x => φ (τ p.1, x)) p.2 :=
    (contMDiff_fst.comp ((contMDiff_restrict hv).comp contMDiff_snd)).prodMk
      (hφ.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_snd.comp ((contMDiff_restrict hv).comp contMDiff_snd))))
  refine ⟨_, hH.continuous, fun t ht b => ?_, fun t ht b => ?_, ⟨K, hK, fun t a b h =>
    hKm _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ a b h⟩, ∅,
    isCompact_empty, fun t b _ => hH.contMDiffAt⟩
  · have h : τ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h]
  · have h : τ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [h]

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {f g : ℝ × ℝ × M → M}
  {X Y : ℝ → (x : M) → TangentSpace (𝓡 3) x}

/-- When two surfaces are moved for a small time and the relative velocity on the orbits of the
second lies in the contact planes and is not zero, the moved orbits at their ends are disjoint. -/
theorem eventually_forall_isEnd_ne [T2Space M] [CompactSpace M] [T2Space u.Domain]
    [T2Space v.Domain] (hα : Manifold3.IsContactForm o α)
    (hue : ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m)
    (hve : ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m)
    (hf : IsMotion f X) (hg : IsMotion g Y)
    (hXY : ∀ p ∈ v.punctures, ∀ σ C m, v.IsEnd α p σ C m → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C,
      α x (fun _ => X s x - Y s x) = 0 ∧ X s x - Y s x ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ u.punctures, ∀ q ∈ v.punctures, ∀ σ C m σ' C' m',
      u.IsEnd α p σ C m → v.IsEnd α q σ' C' m' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, ∀ y ∈ C',
        g (ε, s, x) ≠ f (ε, s, y) := by
  refine (eventually_all_finset _).2 fun p hp => (eventually_all_finset _).2 fun q hq => ?_
  obtain ⟨σ, C, m, h⟩ := hue p hp
  obtain ⟨σ', C', m', h'⟩ := hve q hq
  have hXY' := hXY q hq σ' C' m' h'
  obtain ⟨-, γ, T, c, hγ, hC, -⟩ := id h
  obtain ⟨-, γ', T', c', hγ', hC', -⟩ := id h'
  filter_upwards [eventually_forall_ne hα hf hg hγ' hγ (hC'.symm ▸ hXY')]
    with ε hε σ₁ C₁ m₁ σ₂ C₂ m₂ h₁ h₂ s hs x hx y hy he
  refine hε s hs y ?_ x ?_ he.symm
  · rwa [hC', (h'.unique h₂).2.1]
  · rwa [hC, (h.unique h₁).2.1]

/-- The ends of a framed surface. -/
theorem IsFramedSurface.exists_isEnd {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (h : IsFramedSurface α ψ v) : ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m := fun p hp => by
  obtain ⟨σ, C, m, h, -⟩ := h.2.2.2.2 p hp
  exact ⟨σ, C, m, h⟩

/-- The frame of a framed surface over the orbits at its ends. -/
theorem IsFramedSurface.isFrameOn [T2Space M] {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (h : IsFramedSurface α ψ v) : ∀ p ∈ v.punctures, ∀ σ C m, v.IsEnd α p σ C m →
      IsFrameOn α ψ C := fun p hp σ C m h' => by
  obtain ⟨σ', C', m', h, hC, -⟩ := h.2.2.2.2 p hp
  exact (h.unique h').2.1 ▸ hC

/-- Two copies of a surface `v`, pushed by the first and the last map of a family such that the
orbits at the ends of `v` are never moved to those of `u`, have the same number of intersections
with `u`. -/
theorem IsCount.eq_of_isPushed [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} (hu : IsFramedSurface α ψ u)
    (hv : IsFramedSurface α ψ' v) {φ : ℝ × M → M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ φ)
    (hne : ∀ p ∈ u.punctures, ∀ q ∈ v.punctures, ∀ σ C m σ' C' m', u.IsEnd α p σ C m →
      v.IsEnd α q σ' C' m' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, ∀ y ∈ C', x ≠ φ (s, y))
    {g g' : v.Domain → ℝ × M} {q q' : ℤ} (hg : IsPushed v (fun x => φ (0, x)) g)
    (hg' : IsPushed v (fun x => φ (1, x)) g') (hq : IsCount α u.map g q)
    (hq' : IsCount α u.map g' q') : q = q' := by
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := id hu
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := id hv
  have hp := Parametrisation.isProperMap_restrict hu4.continuousOn hu.exists_isEnd
  have := Manifold.locallyCompact_of_finiteDimensional (M := v.surface) 𝓘(ℝ, ℂ)
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ v.Domain
  have : SigmaCompactSpace v.surface := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨K, hK, hKm⟩ := Parametrisation.exists_isCompact_meeting hu4.continuousOn hv4.continuousOn
    hu.exists_isEnd hv.exists_isEnd continuous_snd hφ.continuous hne
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : u.surface) (b : v.surface),
      u.map a = v.moved (fun x => φ (s, x)) b → (a, b) ∈ K := fun s hs a b h =>
    hKm a b ⟨s, hs, (congrArg Prod.fst h :), (congrArg Prod.snd h :)⟩
  have hφs : ∀ s : ℝ, ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => φ (s, x) := fun s =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have h01 := areJoined_moved (f := fun z : u.surface => u.map z) hφ hv4 hK hm
  have h0 := hg.areJoined hp hv4 (hφs 0) ⟨K, hK, hm 0 ⟨le_rfl, zero_le_one⟩⟩
  have h1 := hg'.areJoined hp hv4 (hφs 1) ⟨K, hK, hm 1 ⟨zero_le_one, le_rfl⟩⟩
  rw [hq.eq_intersectionNumber hα hu4 hg.1, hq'.eq_intersectionNumber hα hu4 hg'.1]
  exact ((h0.symm.trans h01).trans h1).intersectionNumber_eq (contMDiff_restrict hu4) hp
    (contMDiff_restrict hg.1) (contMDiff_restrict hg'.1) (hq.transverse hα hu4 hg.1)
    (hq'.transverse hα hu4 hg'.1)

/-- **Invariance of the count of intersections**: two copies of `v`, pushed a small way by motions
which are joined through motions with velocities that trivialise the contact planes over the orbits
at the ends, have the same number of intersections with `u`. -/
theorem eventually_count_eq [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} (hu : IsFramedSurface α ψ u)
    (hv : IsFramedSurface α ψ' v) (hf : IsMotion f X)
    (hX : ∀ p ∈ v.punctures, ∀ σ C m, v.IsEnd α p σ C m → ∀ s ∈ Icc (0 : ℝ) 1,
      IsFrameOn α (X s) C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (g g' : v.Domain → ℝ × M) (q q' : ℤ),
      IsPushed v (fun x => f (ε, 0, x)) g → IsPushed v (fun x => f (ε, 1, x)) g' →
      IsCount α u.map g q → IsCount α u.map g' q' → q = q' := by
  have := hu.2.2.1
  have := hv.2.2.1
  filter_upwards [eventually_forall_isEnd_ne hα hu.exists_isEnd hv.exists_isEnd hf isMotion_id
    fun p hp σ C m h s hs x hx => by
      have h1 := hX p hp σ C m h s hs x hx
      simpa only [sub_zero] using h1] with ε hε g g' q q' hg hg' hq hq'
  exact hq.eq_of_isPushed hα hu hv (φ := fun p => f (ε, p.1, p.2))
    (hf.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) hε hg hg' hq'

omit [IsManifold (𝓡 3) ∞ M] in
/-- A push as a motion. -/
theorem isMotion_push {P : ℝ → M → M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × M => P r.1 r.2)
    (h₀ : ∀ x, P 0 x = x) (h₁ : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x))) :
    IsMotion (fun p => P p.1 p.2.2) fun _ => ψ where
  contMDiff := h.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  map_zero _ := h₀
  velocity _ := h₁

/-- Whatever the motion along the frame, all copies of `v` that are pushed a small way have the
relative intersection number as number of intersections with `u`. -/
theorem HasRelativeIntersection.eventually_eq [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {ψ : (x : M) → TangentSpace (𝓡 3) x} {q : ℤ}
    (h : HasRelativeIntersection α ψ u v q) {P : ℝ → M → M}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × M => P r.1 r.2)
    (hP0 : ∀ x, P 0 x = x) (hP1 : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (g : v.Domain → ℝ × M) (q' : ℤ), IsPushed v (P ε) g →
      IsCount α u.map g q' → q' = q := by
  obtain ⟨hu, hv, P', hP', hP0', hP1', hPq'⟩ := h
  have hf := ((isMotion_push hP hP0 hP1).scale (c := fun s => 1 - s)
    (contDiff_const.sub contDiff_id)).comp ((isMotion_push hP' hP0' hP1').scale (c := fun s => s)
      contDiff_id)
  have hX : ∀ (s : ℝ) (x : M), (1 - s) • ψ x + s • ψ x = ψ x := fun s x => by
    have := add_smul (1 - s) s (show EuclideanSpace ℝ (Fin 3) from ψ x)
    rw [sub_add_cancel, one_smul] at this
    exact this.symm
  filter_upwards [hPq', eventually_count_eq hα hu hv hf fun p hp σ C m h s hs x hx => by
    simpa only [hX] using hv.isFrameOn p hp σ C m h x hx] with ε hε hc g q' hg hq'
  obtain ⟨g', S, hg', hS⟩ := hε
  refine hc g g' q' q ?_ ?_ hq' ⟨S, hS⟩
  · simpa only [zero_mul, hP0', sub_zero, one_mul] using hg
  · simpa only [zero_mul, hP0, sub_self, one_mul] using hg'

/-- **The relative intersection number is well defined**: on a closed contact manifold it depends
neither on the motion along the frame nor on the pushed copy. -/
theorem HasRelativeIntersection.unique [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {ψ : (x : M) → TangentSpace (𝓡 3) x} {q q' : ℤ}
    (h : HasRelativeIntersection α ψ u v q) (h' : HasRelativeIntersection α ψ u v q') :
    q = q' := by
  obtain ⟨-, -, P, hP, hP0, hP1, hPq⟩ := h
  obtain ⟨ε, hε, g, S, hg, hS⟩ := ((h'.eventually_eq hα hP hP0 hP1).and hPq).exists
  exact hε g q hg ⟨S, hS⟩

end EmbeddedContact

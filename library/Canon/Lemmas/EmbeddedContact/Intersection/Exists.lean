/-
Existence of the relative intersection number.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Unique
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Published5.Coincidence.Generic

/-!
# Existence of the relative intersection number

On a closed contact manifold a copy of a curve that is pushed a small way along a frame can be
brought into general position with a second curve, and the number of intersections does not depend
on the length of the push.

## Main results

* `EmbeddedContact.exists_isotopy_isCount`: pushed copies in general position.
* `EmbeddedContact.existsUnique_hasRelativeIntersection`: two curves framed by a smooth vector field
  have exactly one relative intersection number.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- The moved surface is mapped properly to the symplectisation. -/
theorem isProperMap_moved [T2Space M] [CompactSpace M] [CompactSpace v.Domain] [T2Space v.Domain]
    (hv : ContinuousOn v.map v.interior) (hve : ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m)
    {φ : M → M} (hφ : Continuous φ) : IsProperMap (v.moved φ) :=
  (isProperMap_id.prodMap hφ.isProperMap).comp (Parametrisation.isProperMap_restrict hv hve)

omit [IsManifold (𝓡 3) ∞ M] in
/-- An isotopy of the symplectisation takes the moved surface to a pushed copy. -/
theorem isPushed_of_isotopy [T2Space v.Domain] {φ : M → M} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hp : IsProperMap (v.moved φ))
    {Ψ : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × M)}
    (hΨ : Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ) :
    IsPushed v φ fun z => Ψ 1 ((v.map z).1, φ (v.map z).2) := by
  obtain ⟨hs, h0, S, hS, hfix⟩ := hΨ
  have hm : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun z => ((v.map z).1, φ (v.map z).2))
      v.interior :=
    (contMDiff_fst.comp_contMDiffOn hv).prodMk
      (hφ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hv))
  refine ⟨(Ψ 1).contMDiff.comp_contMDiffOn hm, Subtype.val '' (v.moved φ ⁻¹' S),
    fun t z => Ψ t ((v.map z).1, φ (v.map z).2), (hp.isCompact_preimage hS).image
      continuous_subtype_val, ?_, ?_, fun z _ => ⟨DFunLike.congr_fun h0 _, rfl⟩, fun t _ z hz => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · exact hs.continuous.comp_continuousOn (continuousOn_fst.prodMk
      (hm.continuousOn.comp continuousOn_snd fun q hq => hq.2))
  · exact hfix t _ fun h => hz.2 ⟨⟨z, hz.1⟩, h, rfl⟩

/-- Surfaces in general position have a count of intersections. -/
theorem exists_isCount [T2Space u.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω u.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] {f : u.Domain → ℝ × M} {g : v.Domain → ℝ × M}
    (hα : Manifold3.IsContactForm o α)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior)
    (ht : Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w : v.surface => g w)
      fun z : u.surface => f z)
    (hfin : {p : v.surface × u.surface | g p.1 = f p.2}.Finite) : ∃ q, IsCount α f g q := by
  have hS : ∀ r : u.Domain × v.Domain,
      r ∈ (hfin.image fun p => ((p.2 : u.Domain), (p.1 : v.Domain))).toFinset ↔
        r ∈ u.interior ×ˢ v.interior ∧ f r.1 = g r.2 := by
    rintro ⟨a, b⟩
    rw [Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨w, z⟩, he, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨z.2, w.2⟩, he.symm⟩
    · rintro ⟨⟨ha, hb⟩, he⟩
      exact ⟨(⟨b, hb⟩, ⟨a, ha⟩), he.symm, rfl⟩
  refine ⟨_, _, Set.ext hS, fun r hr => ?_, rfl⟩
  obtain ⟨⟨ha, hb⟩, he⟩ := (hS r).1 hr
  have h := (Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero
    (complexOrientation v.surface) (complexOrientation u.surface) (productOrientation o)
    (by simp) he.symm).1 (ht ⟨r.2, hb⟩ ⟨r.1, ha⟩ he.symm)
  rw [Manifold.intersectionSign_swap] at h
  rw [intersectionSign_restrict hα hf hg (z := ⟨r.1, ha⟩) (w := ⟨r.2, hb⟩) he]
  exact right_ne_zero_of_mul h

/-- **Pushed copies in general position**: if a moved surface meets a second one in a compact set,
an isotopy takes it to a pushed copy which has a number of intersections with the second one. -/
theorem exists_isotopy_isCount [T2Space M] [CompactSpace M] [T2Space u.Domain] [T2Space v.Domain]
    (hα : Manifold3.IsContactForm o α) (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v)
    {φ : M → M} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) {K : Set (u.surface × v.surface)}
    (hK : IsCompact K) (hKm : ∀ (a : u.surface) b, u.map a = v.moved φ b → (a, b) ∈ K) :
    ∃ Ψ : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × M),
      Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ ∧
      IsPushed v φ (fun z => Ψ 1 ((v.map z).1, φ (v.map z).2)) ∧
      ∃ q, IsCount α u.map (fun z => Ψ 1 ((v.map z).1, φ (v.map z).2)) q := by
  obtain ⟨hu1, hu2, -, hu4, -⟩ := id hu
  obtain ⟨hv1, hv2, -, hv4, -⟩ := id hv
  have hup := Parametrisation.isProperMap_restrict hu4.continuousOn hu.exists_isEnd
  have hvp := isProperMap_moved hv4.continuousOn hv.exists_isEnd hφ.continuous
  have hum := contMDiff_restrict hu4
  have hvm := contMDiff_moved hv4 hφ
  obtain ⟨Ψ, hΨ, ht, hfin⟩ := Published5.exists_isotopy_transverse (complexOrientation v.surface)
    (complexOrientation u.surface) (productOrientation o) (by simp) hvm hum hvp hup
    ((hK.image continuous_swap).of_isClosed_subset
      (isClosed_eq (hvm.continuous.comp continuous_fst) (hum.continuous.comp continuous_snd))
      fun p hp => ⟨p.swap, hKm _ _ hp.symm, rfl⟩)
  have hP := isPushed_of_isotopy hφ hv4 hvp hΨ
  exact ⟨Ψ, hΨ, hP, exists_isCount hα hu4 hP.1 ht hfin⟩

/-- Copies that are pushed a small way along the frame can be brought into general position. -/
theorem eventually_exists_isotopy_isCount [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v)
    {P : ℝ → M → M} (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × M => P r.1 r.2)
    (hP0 : ∀ x, P 0 x = x) (hP1 : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ p ∈ u.punctures, ∀ r ∈ v.punctures, ∀ σ C m σ' C' m', u.IsEnd α p σ C m →
        v.IsEnd α r σ' C' m' → ∀ x ∈ C, ∀ y ∈ C', x ≠ P ε y) ∧
      ∃ Ψ : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × M),
        Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ ∧
        IsPushed v (P ε) (fun z => Ψ 1 ((v.map z).1, P ε (v.map z).2)) ∧
        ∃ q, IsCount α u.map (fun z => Ψ 1 ((v.map z).1, P ε (v.map z).2)) q := by
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := id hu
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := id hv
  filter_upwards [eventually_forall_isEnd_ne hα hu.exists_isEnd hv.exists_isEnd
    (isMotion_push hP hP0 hP1) isMotion_id fun p hp σ C m h s _ x hx => by
      have h1 := hv.isFrameOn p hp σ C m h x hx
      simpa only [sub_zero] using h1] with ε hε
  refine ⟨fun p hp r hr σ C m σ' C' m' h h' => hε p hp r hr σ C m σ' C' m' h h' 0
    ⟨le_rfl, zero_le_one⟩, ?_⟩
  obtain ⟨K, hK, hKm⟩ := Parametrisation.exists_isCompact_meeting hu4.continuousOn
    hv4.continuousOn hu.exists_isEnd hv.exists_isEnd continuous_snd
    (hP.continuous.comp (continuous_const.prodMk continuous_snd)) hε
  exact exists_isotopy_isCount hα hu hv (hP.comp (contMDiff_const.prodMk contMDiff_id)) hK
    fun a b h => hKm a b ⟨0, ⟨le_rfl, zero_le_one⟩, (congrArg Prod.fst h :),
      (congrArg Prod.snd h :)⟩

/-- Two curves have a relative intersection number as soon as a motion along the frame exists. -/
theorem exists_hasRelativeIntersection_of_motion [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v)
    {P : ℝ → M → M} (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × M => P r.1 r.2)
    (hP0 : ∀ x, P 0 x = x) (hP1 : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x))) :
    ∃ q, HasRelativeIntersection α ψ u v q := by
  obtain ⟨δ, hδ, hP'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_exists_isotopy_isCount hα hu hv hP hP0 hP1)
  replace hδ : 0 < δ := hδ
  obtain ⟨-, Ψ₀, -, hg₀, q, hq₀⟩ := hP' ⟨half_pos hδ, half_lt_self hδ⟩
  refine ⟨q, hu, hv, P, hP, hP0, hP1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  obtain ⟨-, Ψ, -, hg, q', hq⟩ := hP' hε
  have hc : ContDiff ℝ ∞ fun s : ℝ => (1 - s) * (δ / 2) + s * ε := by fun_prop
  obtain rfl : q = q' := by
    refine hq₀.eq_of_isPushed hα hu hv (φ := fun p => P ((1 - p.1) * (δ / 2) + p.1 * ε) p.2)
      (hP.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      (fun p hp r hr σ C m σ' C' m' h h' s hs => ?_) ?_ ?_ hq
    · exact (hP' ((convex_Ioo 0 δ) ⟨half_pos hδ, half_lt_self hδ⟩ hε (sub_nonneg.2 hs.2) hs.1
        (sub_add_cancel 1 s))).1 p hp r hr σ C m σ' C' m' h h'
    · simpa using hg₀
    · simpa using hg
  obtain ⟨S, hS⟩ := hq
  exact ⟨_, S, hg, hS⟩

/-- A smooth vector field on a closed manifold is the initial velocity of its flow. -/
theorem exists_flow [T2Space M] [CompactSpace M]
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) :
    ∃ P : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × M => P r.1 r.2) ∧
      (∀ x, P 0 x = x) ∧ (∀ s t x, P (s + t) x = P s (P t x)) ∧
      ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x)) := by
  obtain ⟨P, hP, hP0, hPv, hPg, -⟩ := Manifold.exists_contMDiff_flow hψ isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨P, hP, hP0, hPg, fun x => (hPv x 0).congr_mfderiv ?_⟩
  exact congrArg (fun y => (1 : ℝ →L[ℝ] ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ y))
    (hP0 x)

/-- **The relative intersection number exists and is unique**: two curves in the symplectisation of
a closed contact manifold that are framed by a smooth vector field have exactly one relative
intersection number. -/
theorem existsUnique_hasRelativeIntersection [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    ∃! q, HasRelativeIntersection α ψ u v q := by
  obtain ⟨P, hP, hP0, -, hP1⟩ := exists_flow hψ
  obtain ⟨q, hq⟩ := exists_hasRelativeIntersection_of_motion hα hu hv hP hP0 hP1
  exact ⟨q, hq, fun q' hq' => hq'.unique hα hq⟩

end EmbeddedContact

/-
Classes of framed links restricted to a clopen piece of a manifold.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Restriction of link classes to a clopen piece

Let `f : N → M` be an injective local diffeomorphism with closed image, for instance the inclusion
of a component.  A band or a closed curve lies in the image or misses it, so isotopies of framed
links restrict to `N`, and the class of the part in `N` of a link is the restricted class.

## Main results

* `Skein.OtherBridge.exists_framedLink_preimage`: the part in `N` of a framed link.
* `Skein.OtherBridge.isotopicB_preimage`: restriction respects isotopy.
* `Skein.OtherBridge.linkClass_preimage`: the class of the part in `N` of a link of curves.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M}

/-- A smooth map into a manifold lifts smoothly through an injective local diffeomorphism over
whose image it lies. -/
theorem contMDiff_of_comp_localDiffeomorph (hf : IsLocalDiffeomorph J I ∞ f) (hinj : Injective f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → N}
    (hfg : ContMDiff 𝓘(ℝ, F) I ∞ (f ∘ g)) : ContMDiff 𝓘(ℝ, F) J ∞ g := by
  intro x
  have hemb := hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  have hg : Continuous g := hemb.isInducing.continuous_iff.2 hfg.continuous
  refine ((hf (g x)).contmdiffOn_localInverse.contMDiffAt
    ((hf (g x)).localInverse_open_source.mem_nhds (hf (g x)).localInverse_mem_source)
    |>.comp x (hfg x)).congr_of_eventuallyEq ?_
  filter_upwards [(hg.tendsto x).eventually (hf (g x)).localInverse_eventuallyEq_left] with y hy
  exact hy.symm

omit [TopologicalSpace N] in
/-- Among finitely many maps of connected spaces, those that meet a clopen image lift. -/
theorem exists_lift {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (hcl : IsClopen (range f)) {n : ℕ} {b : Fin n → X → M} (hb : ∀ i, Continuous (b i)) :
    ∃ (n' : ℕ) (e : Fin n' → Fin n) (b' : Fin n' → X → N), Injective e ∧
      (∀ k p, f (b' k p) = b (e k) p) ∧ ∀ i p, b i p ∈ range f → i ∈ range e := by
  classical
  set S := {i : Fin n | ∃ p, b i p ∈ range f} with hS
  have hall : ∀ i ∈ S, ∀ p, b i p ∈ range f := by
    rintro i ⟨p₀, hp₀⟩ p
    have := (hcl.preimage (hb i)).eq_univ ⟨p₀, hp₀⟩
    exact this.symm.subset (mem_univ p)
  let e : Fin (Fintype.card S) → Fin n := fun k => ((Fintype.equivFin S).symm k).1
  have he : ∀ i, i ∈ S → i ∈ range e := fun i hi => ⟨Fintype.equivFin S ⟨i, hi⟩, by simp [e]⟩
  have hlift : ∀ k p, ∃ y, f y = b (e k) p := fun k p =>
    hall _ ((Fintype.equivFin S).symm k).2 p
  choose b' hb' using hlift
  exact ⟨_, e, b', Subtype.val_injective.comp (Fintype.equivFin S).symm.injective, hb',
    fun i p hp => he i ⟨p, hp⟩⟩

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- The band set of a lift is the preimage of the band set. -/
theorem bandSet_lift (hinj : Injective f) {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {e : Fin n' → Fin n} {b' : Fin n' → ℝ × ℝ → N} (hb' : ∀ k p, f (b' k p) = b (e k) p)
    (he : ∀ i p, b i p ∈ range f → i ∈ range e) : bandSet b' = f ⁻¹' bandSet b := by
  ext y
  constructor
  · rintro ⟨k, s, t, ht, rfl⟩
    exact ⟨e k, s, t, ht, (hb' k (s, t)).symm⟩
  · rintro ⟨i, s, t, ht, h⟩
    obtain ⟨k, rfl⟩ := he i (s, t) ⟨y, h.symm⟩
    exact ⟨k, s, t, ht, hinj ((hb' k (s, t)).trans h)⟩

/-- The differential of a lift is injective where that of the map is. -/
theorem injective_mfderiv_lift (hf : IsLocalDiffeomorph J I ∞ f) {g : ℝ × ℝ → N}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ g) {p : ℝ × ℝ}
    (h : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (f ∘ g) p)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J g p) := by
  rw [mfderiv_comp p ((hf (g p)).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))] at h
  exact Injective.of_comp h

/-- A lift of a family of bands is a family of bands. -/
theorem isBandFamily_lift (hf : IsLocalDiffeomorph J I ∞ f) (hinj : Injective f) {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {e : Fin n' → Fin n} (hei : Injective e)
    {b' : Fin n' → ℝ × ℝ → N} (hb' : ∀ k p, f (b' k p) = b (e k) p) :
    IsBandFamily J b' := by
  have hfb : ∀ k, f ∘ b' k = b (e k) := fun k => funext (hb' k)
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (b' k) := fun k =>
    contMDiff_of_comp_localDiffeomorph hf hinj (by rw [hfb]; exact hb.1 _)
  refine ⟨hsm, fun k s t => hinj (by rw [hb', hb', hb.2.1]), fun k s t ht =>
    injective_mfderiv_lift hf (hsm k) (by rw [hfb]; exact hb.2.2.1 _ s t ht),
    fun k l s t s' t' ht ht' h => ?_, fun k s t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hb.2.2.2.1 (e k) (e l) s t s' t' ht ht' (by rw [← hb', ← hb', h])
    exact ⟨hei h1, h2⟩
  · rw [(hf (b' k (s, t))).isInteriorPoint_iff (by simp), hb']
    exact hb.2.2.2.2 _ s t ht

/-- A lift of a germ of bands is a germ of bands. -/
theorem isBandGerm_lift (hf : IsLocalDiffeomorph J I ∞ f) (hinj : Injective f) {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {e : Fin n' → Fin n} (hei : Injective e)
    {b' : Fin n' → ℝ × ℝ → N} (hb' : ∀ k p, f (b' k p) = b (e k) p) :
    IsBandGerm J b' := by
  have hfb : ∀ k, f ∘ b' k = b (e k) := fun k => funext (hb' k)
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (b' k) := fun k =>
    contMDiff_of_comp_localDiffeomorph hf hinj (by rw [hfb]; exact hb.1 _)
  refine ⟨hsm, fun k s t => hinj (by rw [hb', hb', hb.2.1]), fun k s =>
    injective_mfderiv_lift hf (hsm k) (by rw [hfb]; exact hb.2.2.1 _ s),
    fun k l s s' h => ?_, fun k s => ?_⟩
  · obtain ⟨h1, h2⟩ := hb.2.2.2.1 (e k) (e l) s s' (by rw [← hb', ← hb', h])
    exact ⟨hei h1, h2⟩
  · rw [(hf (b' k (s, 0))).isInteriorPoint_iff (by simp), hb']
    exact hb.2.2.2.2 _ s

variable (hf : IsLocalDiffeomorph J I ∞ f) (hinj : Injective f) (hcl : IsClosed (range f))
include hf hinj hcl

/-- The part in `N` of a framed link of `M`. -/
theorem exists_framedLink_preimage [IsManifold J ∞ N] [T2Space N] (K : FramedLink I M) :
    ∃ K' : FramedLink J N, (K' : Set N) = f ⁻¹' (K : Set M) := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  obtain ⟨n', e, b', hei, hb', he⟩ := exists_lift ⟨hcl, (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).isOpen_range⟩
    fun i => (hb.1 i).continuous
  exact ⟨⟨_, n', b', isBandFamily_lift hf hinj hb hei hb', rfl⟩,
    (bandSet_lift hinj hb' he).trans (congrArg (f ⁻¹' ·) hK.symm)⟩

/-- An isotopy of bands restricts to the piece. -/
theorem bandIsotopic_preimage {K K' : FramedLink I M} (h : K.BandIsotopic K')
    {L L' : FramedLink J N} (hL : (L : Set N) = f ⁻¹' (K : Set M))
    (hL' : (L' : Set N) = f ⁻¹' (K' : Set M)) : L.BandIsotopic L' := by
  obtain ⟨n, F, hF, hband, h0, h1⟩ := h
  obtain ⟨n', e, F', hei, hF', he⟩ := exists_lift (X := ℝ × ℝ × ℝ)
    ⟨hcl, (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).isOpen_range⟩ fun i => (hF i).continuous
  refine ⟨n', fun u k p => F' k (u, p), fun k => ?_, fun u hu => ?_, ?_, ?_⟩
  · refine contMDiff_of_comp_localDiffeomorph hf hinj ?_
    rw [show (f ∘ fun p : ℝ × ℝ × ℝ => F' k (p.1, p.2)) = fun p => F p.1 (e k) p.2 from
      funext fun p => hF' k p]
    exact hF (e k)
  · exact isBandFamily_lift hf hinj (hband u hu) hei fun k p => hF' k (u, p)
  · rw [hL, h0]
    exact (bandSet_lift hinj (b := F 0) (fun k p => hF' k (0, p))
      fun i p hp => he i (0, p) hp).symm
  · rw [hL', h1]
    exact (bandSet_lift hinj (b := F 1) (fun k p => hF' k (1, p))
      fun i p hp => he i (1, p) hp).symm

/-- Isotopic framed links have isotopic parts in `N`. -/
theorem isotopicB_preimage [IsManifold J ∞ N] [T2Space N] {K K' : FramedLink I M}
    (h : K.IsotopicB K') :
    ∀ {L L' : FramedLink J N}, (L : Set N) = f ⁻¹' (K : Set M) →
      (L' : Set N) = f ⁻¹' (K' : Set M) → L.IsotopicB L' := by
  induction h with
  | rel K K' h => exact fun hL hL' => (bandIsotopic_preimage hf hinj hcl h hL hL').isotopic
  | refl K =>
    intro L L' hL hL'
    rw [FramedLink.ext (hL.trans hL'.symm)]
    exact Relation.EqvGen.refl _
  | symm K K' _ ih => exact fun hL hL' => Relation.EqvGen.symm _ _ (ih hL' hL)
  | trans K K' K'' _ _ ih ih' =>
    intro L L' hL hL'
    obtain ⟨L'', hL''⟩ := exists_framedLink_preimage hf hinj hcl K'
    exact Relation.EqvGen.trans _ _ _ (ih hL hL'') (ih' hL'' hL')

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [T2Space M]
  [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N]

/-- **The class of a restricted link.**  If the framed points of `L'` are those of `L` over the
image of `f`, and `K` is in the class of `L`, then the part of `K` in `N` is in that of `L'`. -/
theorem linkClass_preimage {L : Canon.FramedLink I M} (hL : IsInterior L)
    {L' : Canon.FramedLink J N}
    (hsupp : tangentMap J I f '' L'.support =
      L.support ∩ Bundle.TotalSpace.proj ⁻¹' range f)
    {K : FramedLink I M} (hK : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K)
    {K' : FramedLink J N} (hK' : (K' : Set N) = f ⁻¹' (K : Set M)) :
    linkClass L' = Quotient.mk (FramedLink.isotopySetoid J N) K' := by
  obtain ⟨B, hB⟩ := exists_isGermOf hL
  obtain ⟨n', e, b', hei, hb', he⟩ := exists_lift ⟨hcl, (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).isOpen_range⟩
    fun i => (hB.1.1 i).continuous
  have hgerm : IsBandGerm J b' := isBandGerm_lift hf hinj hB.1 hei hb'
  obtain ⟨hband, hgermOf⟩ := exists_isGermOf_of_isBandGerm hgerm
  set L'' : Canon.FramedLink J N := ⟨n', _, hband⟩
  have hmap : ∀ k t, tangentMap J I f (L''.band k t) = L.band (e k) t := by
    intro k t
    show tangentMap J I f (tangentMap 𝓘(ℝ, ℝ × ℝ) J (b' k) _) = _
    rw [← comp_apply (f := tangentMap J I f), ← tangentMap_comp
      (fun y => (hf y).mdifferentiableAt (by simp))
      ((hgerm.1 k).mdifferentiable (by simp)),
      show f ∘ b' k = B (e k) from funext (hb' k)]
    exact hB.2 (e k) t
  have hTinj : Injective (tangentMap J I f) := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    have hxy : x = y := hinj (congrArg Bundle.TotalSpace.proj h)
    subst hxy
    simp only [tangentMap] at h
    rw [((hf x).mfderivToContinuousLinearEquiv (by simp)).injective
      (eq_of_heq (Bundle.TotalSpace.mk.inj h).2)]
  have hs : L''.support = L'.support := by
    refine hTinj.image_injective ?_
    rw [hsupp]
    ext z
    simp only [Canon.FramedLink.support, mem_image, mem_iUnion, mem_range, mem_inter_iff,
      mem_preimage]
    constructor
    · rintro ⟨_, ⟨k, t, rfl⟩, rfl⟩
      exact ⟨⟨e k, t, (hmap k t).symm⟩, ⟨_, rfl⟩⟩
    · rintro ⟨⟨i, t, rfl⟩, hz⟩
      obtain ⟨k, rfl⟩ := he i (t, 0) (by rw [hB.core]; exact hz)
      exact ⟨_, ⟨k, t, rfl⟩, hmap k t⟩
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hB.1
  have hfam : IsBandFamily I (thinBand ε B) := hthin ε hε le_rfl
  let K₀ : FramedLink I M := ⟨_, _, _, hfam, rfl⟩
  have hK₀ : K.IsotopicB K₀ := Quotient.exact
    (hK.symm.trans ((linkClass_eq_germClass hB).trans (germClass_eq hB.1 hε hfam K₀ rfl)))
  have hlift : ∀ k p, f (thinBand ε b' k p) = thinBand ε B (e k) p := fun k p => hb' k _
  have hfam' : IsBandFamily J (thinBand ε b') := isBandFamily_lift hf hinj hfam hei hlift
  let K₁ : FramedLink J N := ⟨_, _, _, hfam', rfl⟩
  have hK₁ : (K₁ : Set N) = f ⁻¹' (K₀ : Set M) :=
    bandSet_lift hinj hlift fun i p hp => he i _ hp
  rw [← linkClass_eq_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq hs),
    linkClass_eq_germClass hgermOf, germClass_eq hgerm hε hfam' K₁ rfl]
  exact (Quotient.sound (isotopicB_preimage hf hinj hcl hK₀ hK' hK₁)).symm

end Skein.OtherBridge

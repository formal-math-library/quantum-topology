/-
Smooth maps which embed a compact set, and the transition between two of them.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.WideStrip.Basic

/-!
# Transitions between embeddings of a compact set

A smooth map which embeds a compact set and keeps orientations there does so nearby, and two such
maps of one manifold differ by an embedding of a neighbourhood of the image.

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.exists_transition`
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect.FlatGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold J' ∞ R]

/-- A smooth map which embeds a compact set and preserves orientations there does so on a
neighbourhood. -/
theorem exists_open_embedding [BoundarylessManifold I P] [T2Space Q] {o : Manifold.Orientation I P}
    {o' : Manifold.Orientation J Q} {g : P → Q} (hg : ContMDiff I J ∞ g) {K : Set P}
    (hK : IsCompact K) (hi : InjOn g K) (ho : ∀ x ∈ K, o.PreservesAt o' g x) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn g U ∧
      ∀ x ∈ U, o.PreservesAt o' g x ∧ IsLocalDiffeomorphAt I J ∞ g x := by
  have hl : ∀ x, o.PreservesAt o' g x → IsLocalDiffeomorphAt I J ∞ g x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hg.contMDiffAt)
      hx.bijective_mfderiv
  have hop : IsOpen {x | o.PreservesAt o' g x} := isOpen_iff_mem_nhds.2 fun x hx =>
    Manifold.Orientation.eventually_carriesOrientation_mfderiv (hg.contMDiffAt.of_le (by simp)) hx
  obtain ⟨t, ht, hKt, hit⟩ := hi.exists_isOpen_superset hK (fun x _ => hg.continuous.continuousAt)
    fun x hx => by
      obtain ⟨Φ, hΦ, he⟩ := hl x (ho x hx)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb h =>
        Φ.injOn ha hb ((he ha).symm.trans (h.trans (he hb)))⟩
  exact ⟨t ∩ {x | o.PreservesAt o' g x}, ht.inter hop, fun x hx => ⟨hKt hx, ho x hx⟩,
    hit.mono inter_subset_left, fun x hx => ⟨hx.2, hl x hx.2⟩⟩

/-- **Transition maps.**  Two embeddings of a compact set in manifolds differ by an embedding of a
neighbourhood of its image. -/
theorem exists_transition [BoundarylessManifold I P] [T2Space Q] [T2Space R]
    {o : Manifold.Orientation I P} {o' : Manifold.Orientation J Q}
    {o'' : Manifold.Orientation J' R} {g : P → Q} {h : P → R} (hg : ContMDiff I J ∞ g)
    (hh : ContMDiff I J' ∞ h) {K : Set P} (hK : IsCompact K) (hgi : InjOn g K) (hhi : InjOn h K)
    (hgo : ∀ x ∈ K, o.PreservesAt o' g x) (hho : ∀ x ∈ K, o.PreservesAt o'' h x) :
    ∃ (N : Set Q) (j : N.Nonempty → Q → R), IsOpen N ∧ g '' K ⊆ N ∧
      ∀ hN, ContMDiffOn J J' ∞ (j hN) N ∧ InjOn (j hN) N ∧
        (∀ q ∈ N, o'.PreservesAt o'' (j hN) q) ∧ ∀ x ∈ K, j hN ∘ g =ᶠ[𝓝 x] h := by
  obtain ⟨U, hU, hKU, hgU, hgU'⟩ := exists_open_embedding hg hK hgi hgo
  obtain ⟨V, hV, hKV, hhV, hhV'⟩ := exists_open_embedding hh hK hhi hho
  have hUV : IsOpen (U ∩ V) := hU.inter hV
  have hinj : InjOn g (U ∩ V) := hgU.mono inter_subset_left
  refine ⟨g '' (U ∩ V), fun hN => h ∘ @invFunOn _ _ ⟨hN.choose_spec.choose⟩ g (U ∩ V),
    Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hUV fun x hx => (hgU' x hx.1).2,
    image_mono fun x hx => ⟨hKU hx, hKV hx⟩, fun hN => ?_⟩
  have : Nonempty P := ⟨hN.choose_spec.choose⟩
  have hinv : ∀ x ∈ U ∩ V, invFunOn g (U ∩ V) (g x) = x := fun x hx =>
    hinj.leftInvOn_invFunOn hx
  have hs : ∀ x ∈ U ∩ V, ContMDiffAt J J' ∞ (h ∘ invFunOn g (U ∩ V)) (g x) := fun x hx =>
    hh.contMDiffAt.comp _ (Skein.contMDiffAt_invFunOn hUV hinj hx (hgU' x hx.1).2)
  have he : ∀ x ∈ U ∩ V, (h ∘ invFunOn g (U ∩ V)) ∘ g =ᶠ[𝓝 x] h := fun x hx =>
    eventually_of_mem (hUV.mem_nhds hx) fun y hy => congrArg h (hinv y hy)
  refine ⟨?_, ?_, ?_, fun x hx => he x ⟨hKU hx, hKV hx⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hs x hx).contMDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    simp only [comp_apply, hinv x hx, hinv y hy] at e
    rw [hhV hx.2 hy.2 e]
  · rintro _ ⟨x, hx, rfl⟩
    exact (hgU' x hx.1).1.of_comp_right ((hhV' x hx.2).1.congr_of_eventuallyEq (he x hx).symm)
      ((hs x hx).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))

end FieldTheoryResults.RTDefect.FlatGraph

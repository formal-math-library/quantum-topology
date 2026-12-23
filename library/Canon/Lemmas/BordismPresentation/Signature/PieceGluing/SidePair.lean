/-
Maps into a glued space given on two sides, and tubes of local embeddings.
-/
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Topology.GluedSpace

/-!
# Local embeddings into a glued space

## Main results

* `BordismPresentation.Signature.exists_openPartialHomeomorph_of_sides`: a map into a glued space
  made of two embeddings of two closed halves which meet exactly over the seam is a local
  embedding.
* `BordismPresentation.Signature.exists_height_of_eventually`: a property which holds near the
  bottom of `[0, ∞) × P`, with `P` compact, holds below some height.
* `BordismPresentation.Signature.exists_height_isOpenEmbedding`: a map which near the bottom is a
  local embedding and is injective on the bottom is an open embedding below some height.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold

variable {M A B N : Type} [TopologicalSpace M] [TopologicalSpace A] [TopologicalSpace B]
  {a : N → A} {b : N → B}

/-- A map into a glued space which on the open set `U` is made of an open embedding `gA` of
`U ∩ L` into `A` and an open embedding `gB` of `U ∩ R` into `B`, where `gA` meets the seam
exactly on `R` and `gB` exactly on `L`, is an open embedding of `U`. -/
theorem exists_openPartialHomeomorph_of_sides (ha : Injective a) (hb : Injective b)
    {G : M → GluedSpace a b} {U L R : Set M} (hU : IsOpen U) (hL : IsClosed L) (hR : IsClosed R)
    (hLR : U ⊆ L ∪ R) {gA : M → A} {gB : M → B}
    (hGA : ∀ z ∈ U ∩ L, G z = GluedSpace.inl a b (gA z))
    (hGB : ∀ z ∈ U ∩ R, G z = GluedSpace.inr a b (gB z))
    (hcA : ContinuousOn gA (U ∩ L)) (hcB : ContinuousOn gB (U ∩ R))
    (hiA : InjOn gA (U ∩ L)) (hiB : InjOn gB (U ∩ R))
    (hoA : ∀ O ⊆ U, IsOpen O → IsOpen (gA '' (O ∩ L)))
    (hoB : ∀ O ⊆ U, IsOpen O → IsOpen (gB '' (O ∩ R)))
    (hsA : ∀ z ∈ U ∩ L, gA z ∈ range a ↔ z ∈ R) (hsB : ∀ z ∈ U ∩ R, gB z ∈ range b ↔ z ∈ L)
    {p : M} (hp : p ∈ U) :
    ∃ e : OpenPartialHomeomorph M (GluedSpace a b), p ∈ e.source ∧ ∀ z ∈ e.source, e z = G z := by
  have hseamL : ∀ z ∈ U ∩ R, ∀ x, GluedSpace.inl a b x = GluedSpace.inr a b (gB z) → z ∈ L :=
    fun z hz x hx => by
      obtain ⟨y, -, hy⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 hx
      exact (hsB z hz).1 ⟨y, hy.symm⟩
  have hseamR : ∀ z ∈ U ∩ L, ∀ x, GluedSpace.inl a b (gA z) = GluedSpace.inr a b x → z ∈ R :=
    fun z hz x hx => by
      obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 hx
      exact (hsA z hz).1 ⟨y, hy.symm⟩
  have hinj : InjOn G U := by
    intro z hz z' hz' he
    rcases hLR hz with h | h <;> rcases hLR hz' with h' | h'
    · rw [hGA z ⟨hz, h⟩, hGA z' ⟨hz', h'⟩] at he
      exact hiA ⟨hz, h⟩ ⟨hz', h'⟩ (GluedSpace.inl_injective ha hb he)
    · rw [hGA z ⟨hz, h⟩, hGB z' ⟨hz', h'⟩] at he
      have hR' := hseamR z ⟨hz, h⟩ _ he
      rw [← hGA z ⟨hz, h⟩, hGB z ⟨hz, hR'⟩] at he
      exact hiB ⟨hz, hR'⟩ ⟨hz', h'⟩ (GluedSpace.inr_injective ha hb he)
    · rw [hGB z ⟨hz, h⟩, hGA z' ⟨hz', h'⟩] at he
      have hR' := hseamR z' ⟨hz', h'⟩ _ he.symm
      rw [← hGA z' ⟨hz', h'⟩, hGB z' ⟨hz', hR'⟩] at he
      exact hiB ⟨hz, h⟩ ⟨hz', hR'⟩ (GluedSpace.inr_injective ha hb he)
    · rw [hGB z ⟨hz, h⟩, hGB z' ⟨hz', h'⟩] at he
      exact hiB ⟨hz, h⟩ ⟨hz', h'⟩ (GluedSpace.inr_injective ha hb he)
  have hcont : ContinuousOn G U := by
    intro z hz
    have h1 : ContinuousWithinAt G (U ∩ L) z := by
      by_cases h : z ∈ L
      · exact ((GluedSpace.continuous_inl.comp_continuousOn hcA).congr hGA) z ⟨hz, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hL.closure_subset (closure_mono inter_subset_right hc))
    have h2 : ContinuousWithinAt G (U ∩ R) z := by
      by_cases h : z ∈ R
      · exact ((GluedSpace.continuous_inr.comp_continuousOn hcB).congr hGB) z ⟨hz, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hR.closure_subset (closure_mono inter_subset_right hc))
    exact (h1.union h2).mono fun x hx => (hLR hx).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  have hopen : ∀ O ⊆ U, IsOpen O → IsOpen (G '' O) := by
    intro O hOU hO
    rw [GluedSpace.isOpen_iff]
    have hl : GluedSpace.inl a b ⁻¹' (G '' O) = gA '' (O ∩ L) := by
      ext x
      refine ⟨fun ⟨z, hz, he⟩ => ?_, fun ⟨z, hz, he⟩ => ⟨z, hz.1, by
        rw [hGA z ⟨hOU hz.1, hz.2⟩, he]⟩⟩
      have hzL : z ∈ L := (hLR (hOU hz)).elim id fun h =>
        hseamL z ⟨hOU hz, h⟩ x (he.symm.trans (hGB z ⟨hOU hz, h⟩))
      exact ⟨z, ⟨hz, hzL⟩, GluedSpace.inl_injective ha hb
        ((hGA z ⟨hOU hz, hzL⟩).symm.trans he)⟩
    have hr : GluedSpace.inr a b ⁻¹' (G '' O) = gB '' (O ∩ R) := by
      ext x
      refine ⟨fun ⟨z, hz, he⟩ => ?_, fun ⟨z, hz, he⟩ => ⟨z, hz.1, by
        rw [hGB z ⟨hOU hz.1, hz.2⟩, he]⟩⟩
      have hzR : z ∈ R := (hLR (hOU hz)).elim
        (fun h => hseamR z ⟨hOU hz, h⟩ x ((hGA z ⟨hOU hz, h⟩).symm.trans he)) id
      exact ⟨z, ⟨hz, hzR⟩, GluedSpace.inr_injective ha hb
        ((hGB z ⟨hOU hz, hzR⟩).symm.trans he)⟩
    rw [hl, hr]
    exact ⟨hoA O hOU hO, hoB O hOU hO⟩
  have : Nonempty M := ⟨p⟩
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv G U) hcont
    (fun O hO => by
      rw [domRestrict_eq, image_comp]
      exact hopen _ (fun _ ⟨w, _, hw⟩ => hw ▸ w.2) (hU.isOpenMap_subtype_val O hO))
    hU, hp, fun z _ => rfl⟩

variable {P X : Type} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace X]

/-- A property which holds near every point of the bottom of `[0, ∞) × P`, with `P` compact,
holds below some height. -/
theorem exists_height_of_eventually {Q : EuclideanHalfSpace 1 × P → Prop}
    (h : ∀ v, ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), v), Q z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : EuclideanHalfSpace 1 × P, halfLineCoord z.1 < δ → Q z := by
  have h1 : ∀ᶠ t in 𝓝 (halfLineMk 0 : EuclideanHalfSpace 1), ∀ v ∈ (univ : Set P), Q (t, v) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun v _ => h v
  obtain ⟨u, hu, huo, hu0⟩ := eventually_nhds_iff.1 h1
  obtain ⟨δ, hδ, hδu⟩ := exists_halfLineCoord_lt_subset huo hu0
  exact ⟨δ, hδ, fun z hz => hu z.1 (hδu z.1 hz) z.2 (mem_univ _)⟩

/-- A map of `[0, ∞) × P` which near every point of the bottom is a local embedding, and is
injective on the bottom, is injective and a local embedding below some height. -/
theorem exists_height_isOpenEmbedding [T2Space X] {G : EuclideanHalfSpace 1 × P → X}
    (hG : ∀ v, ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × P) X,
      (halfLineMk 0, v) ∈ e.source ∧ ∀ z ∈ e.source, e z = G z)
    (hinj : Injective fun v => G (halfLineMk 0, v)) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn G {z | halfLineCoord z.1 < δ} ∧
      ∀ z : EuclideanHalfSpace 1 × P, halfLineCoord z.1 < δ →
        ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × P) X,
          z ∈ e.source ∧ ∀ z' ∈ e.source, e z' = G z' := by
  set S : Set (EuclideanHalfSpace 1 × P) := {halfLineMk 0} ×ˢ univ
  have hS : IsCompact S := isCompact_singleton.prod isCompact_univ
  have hSv : ∀ z ∈ S, z = (halfLineMk 0, z.2) := fun z hz => Prod.ext hz.1 rfl
  have hiS : InjOn G S := fun z hz z' hz' he => by
    rw [hSv z hz, hSv z' hz'] at he ⊢
    rw [hinj he]
  obtain ⟨T, hT, hTS, hTi⟩ := hiS.exists_isOpen_superset hS
    (fun z hz => by
      obtain ⟨e, he, hee⟩ := hG z.2
      rw [← hSv z hz] at he
      exact (e.continuousAt he).congr (eventually_of_mem (e.open_source.mem_nhds he) hee))
    (fun z hz => by
      obtain ⟨e, he, hee⟩ := hG z.2
      rw [← hSv z hz] at he
      exact ⟨e.source, e.open_source.mem_nhds he, e.injOn.congr hee⟩)
  obtain ⟨δ, hδ, hQ⟩ := exists_height_of_eventually (P := P)
    (Q := fun z => z ∈ T ∧ ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × P) X,
      z ∈ e.source ∧ ∀ z' ∈ e.source, e z' = G z') fun v => by
    obtain ⟨e, he, hee⟩ := hG v
    exact ((hT.eventually_mem (hTS (show (halfLineMk 0, v) ∈ S from ⟨rfl, mem_univ _⟩))).and
      (e.open_source.eventually_mem he)).mono
      fun z hz => ⟨hz.1, e, hz.2, hee⟩
  exact ⟨δ, hδ, hTi.mono fun z hz => (hQ z hz).1, fun z hz => (hQ z hz).2⟩

omit [CompactSpace P] in
/-- Below the height where it is an injective local embedding, a map squashed to that height is
an open embedding. -/
theorem isOpenEmbedding_shrunkCollar {G : EuclideanHalfSpace 1 × P → X} {δ : ℝ} (hδ : 0 < δ)
    (hinj : InjOn G {z | halfLineCoord z.1 < δ})
    (hloc : ∀ z : EuclideanHalfSpace 1 × P, halfLineCoord z.1 < δ →
      ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × P) X,
        z ∈ e.source ∧ ∀ z' ∈ e.source, e z' = G z') :
    IsOpenEmbedding (shrunkCollar G δ) := by
  set σ : EuclideanHalfSpace 1 × P → EuclideanHalfSpace 1 × P :=
    fun z => (halfLineMap (SmoothReparam.shrink δ) z.1, z.2) with hσ
  have hlt : ∀ z, halfLineCoord (σ z).1 < δ := fun z =>
    halfLineCoord_halfLineMap_shrink_lt hδ z.1
  have hσl : IsLocalHomeomorph (halfLineMap (SmoothReparam.shrink δ)) :=
    (isLocalDiffeomorph_halfLineMap_of_deriv_pos (SmoothReparam.contDiff_shrink δ)
      (SmoothReparam.deriv_shrink_pos hδ) (SmoothReparam.shrink_zero hδ)).isLocalHomeomorph
  have hloc' : IsLocalHomeomorph (G ∘ σ) := IsLocalHomeomorph.mk _ fun z => by
    obtain ⟨e₁, he₁, hee⟩ := hloc (σ z) (hlt z)
    obtain ⟨e₀, he₀, he₀'⟩ := hσl z.1
    refine ⟨(e₀.prod (OpenPartialHomeomorph.refl P)).trans e₁, ⟨⟨he₀, mem_univ _⟩, ?_⟩,
      fun w hw => ?_⟩
    · show ((e₀ z.1, z.2) : EuclideanHalfSpace 1 × P) ∈ e₁.source
      rw [← congrFun he₀' z.1]
      exact he₁
    · have hw' : ((e₀ w.1, w.2) : EuclideanHalfSpace 1 × P) ∈ e₁.source := hw.2
      show G (σ w) = e₁ (e₀ w.1, w.2)
      rw [hee _ hw', hσ, ← congrFun he₀' w.1]
  exact hloc'.isOpenEmbedding_of_injective (fun z z' he =>
    injective_shrunkCollar (c := id) injective_id hδ (hinj (hlt z) (hlt z') he))

end BordismPresentation.Signature

end

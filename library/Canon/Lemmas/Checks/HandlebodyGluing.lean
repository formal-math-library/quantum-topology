/-
The manifold of a mapping class as a union of two copies of the standard handlebody.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Interior
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Surface.MappingClassRegluing

/-!
# The manifold of a mapping class as a union of two handlebodies

Let `V` be the standard handlebody of genus `g` and `h` a homeomorphism of its boundary surface.
An oriented 3-manifold is the union `V ∪_h -V` when two copies of `V` are embedded in it, the first
with its own orientation and the second with the opposite one, so that they cover it and a boundary
point `x` of the first is the point `h x` of the second.  If `V ∪_ι -V` is the oriented manifold
`M`, then the manifolds of a mapping class `φ` of the surface `∂V`, or of a compact piece of it, are
exactly the unions `V ∪_{ι φ} -V`.

## Main definitions

* `Surface.IsHandlebodyGluing g oV h oN l₁ l₂`: the oriented manifold is `V ∪_h -V`.

## Main results

* `Surface.isMappingClassRegluing_iff_isHandlebodyGluing`.
-/

open Set Filter Function Topology Manifold3 FiniteTypeFoundations FiniteTypeFoundations.Regluing
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- A map is a closed embedding of an embedded piece when it is one after the embedding. -/
theorem isClosedEmbedding_domRestrict_image_iff {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {V : Set (ℂ × ℝ)} {k : ℂ × ℝ → M} {j : M → N}
    (hk : IsClosedEmbedding (V.domRestrict k)) :
    IsClosedEmbedding ((k '' V).domRestrict j) ↔ IsClosedEmbedding (V.domRestrict (j ∘ k)) := by
  let e : V ≃ₜ ↥(k '' V) := hk.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict k V))
  have he : (k '' V).domRestrict j ∘ e = V.domRestrict (j ∘ k) := rfl
  refine ⟨fun h => he ▸ h.comp e.isClosedEmbedding, fun h => ?_⟩
  have h' := h.comp e.symm.isClosedEmbedding
  rwa [← he, Function.comp_assoc, e.self_comp_symm, Function.comp_id] at h'

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The oriented manifold `(N, oN)` is the **union `V ∪_h -V`** of two copies of the standard
handlebody `V` of genus `g`, embedded by `l₁` and `l₂`: the copies cover `N` and meet in their
boundary surfaces, where the point `x` of the first is the point `h x` of the second, and inside
`V` both maps are smooth, the first preserving and the second reversing the orientation `oV`. -/
structure IsHandlebodyGluing (g : ℕ) (oV : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ))
    (h : frontier (handlebody g) → frontier (handlebody g)) (oN : Manifold.Orientation (𝓡 3) N)
    (l₁ l₂ : ℂ × ℝ → N) : Prop where
  isClosedEmbedding_fst : IsClosedEmbedding ((handlebody g).domRestrict l₁)
  isClosedEmbedding_snd : IsClosedEmbedding ((handlebody g).domRestrict l₂)
  union_eq_univ : l₁ '' handlebody g ∪ l₂ '' handlebody g = univ
  inter_eq : l₁ '' handlebody g ∩ l₂ '' handlebody g = l₁ '' frontier (handlebody g)
  glue : ∀ x : frontier (handlebody g), l₁ x = l₂ (h x)
  preserves_fst : ∀ v ∈ interior (handlebody g),
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ l₁ v ∧ oV.PreservesAt oN l₁ v
  preserves_snd : ∀ v ∈ interior (handlebody g),
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ l₂ v ∧ (-oV).PreservesAt oN l₂ v

section Transfer

variable {M : Type} [TopologicalSpace M] {V : Set (ℂ × ℝ)} {k : ℂ × ℝ → M} {j : M → N}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oV : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N}

/-- A map is smooth and preserves orientation at a point inside an embedded piece when it does so
after the embedding. -/
theorem contMDiffAt_preservesAt_comp_iff (hk : ∀ v ∈ interior V,
      ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ k v ∧ oV.PreservesAt oM k v) {v : ℂ × ℝ}
    (hv : v ∈ interior V) :
    (ContMDiffAt (𝓡 3) (𝓡 3) ∞ j (k v) ∧ oM.PreservesAt oN j (k v)) ↔
      ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (j ∘ k) v ∧ oV.PreservesAt oN (j ∘ k) v := by
  obtain ⟨hs, ho⟩ := hk v hv
  have hs' := hs.mdifferentiableAt (by simp)
  refine ⟨fun h => ⟨h.1.comp v hs, h.2.comp ho (h.1.mdifferentiableAt (by simp)) hs'⟩, fun h => ?_⟩
  have hd := ho.isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' v)
    (eventually_of_mem (isOpen_interior.mem_nhds hv) fun w hw => (hk w hw).1)
  have hj := hd.contMDiffAt_of_comp h.1
  exact ⟨hj, ho.of_comp_right h.2 (hj.mdifferentiableAt (by simp)) hs'⟩

end Transfer

namespace IsHandlebodyGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {oV : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)}
  {h : frontier (handlebody g) ≃ₜ frontier (handlebody g)} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {k₁ k₂ : ℂ × ℝ → M}

/-- Only the values on the handlebody count. -/
theorem congr {l₁ l₂ l₁' l₂' : ℂ × ℝ → N} {h : frontier (handlebody g) → frontier (handlebody g)}
    (hl : IsHandlebodyGluing g oV h oN l₁ l₂)
    (h₁ : EqOn l₁' l₁ (handlebody g)) (h₂ : EqOn l₂' l₂ (handlebody g)) :
    IsHandlebodyGluing g oV h oN l₁' l₂' := by
  have hf : frontier (handlebody g) ⊆ handlebody g := (isClosed_handlebody g).frontier_subset
  have ev : ∀ {f f' : ℂ × ℝ → N}, EqOn f' f (handlebody g) → ∀ v ∈ interior (handlebody g),
      f' =ᶠ[𝓝 v] f := fun e v hv => eventually_of_mem (mem_interior_iff_mem_nhds.1 hv) e
  refine ⟨?_, ?_, ?_, ?_, fun x => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · exact domRestrict_eq_domRestrict_iff.2 h₁ ▸ hl.isClosedEmbedding_fst
  · exact domRestrict_eq_domRestrict_iff.2 h₂ ▸ hl.isClosedEmbedding_snd
  · rw [h₁.image_eq, h₂.image_eq, hl.union_eq_univ]
  · rw [h₁.image_eq, h₂.image_eq, (h₁.mono hf).image_eq, hl.inter_eq]
  · rw [h₁ (hf x.2), h₂ (hf (h x).2), hl.glue]
  · exact ⟨(hl.preserves_fst v hv).1.congr_of_eventuallyEq (ev h₁ v hv),
      (hl.preserves_fst v hv).2.congr_of_eventuallyEq (ev h₁ v hv).symm⟩
  · exact ⟨(hl.preserves_snd v hv).1.congr_of_eventuallyEq (ev h₂ v hv),
      (hl.preserves_snd v hv).2.congr_of_eventuallyEq (ev h₂ v hv).symm⟩

/-- A point of the first copy lies in the second exactly when it is a boundary point. -/
theorem mem_image_snd_iff (hk : IsHandlebodyGluing g oV h oM k₁ k₂) {v : ℂ × ℝ}
    (hv : v ∈ handlebody g) : k₁ v ∈ k₂ '' handlebody g ↔ v ∈ frontier (handlebody g) := by
  have hi := injOn_iff_injective.2 hk.isClosedEmbedding_fst.injective
  constructor
  · intro h'
    obtain ⟨w, hw, e⟩ := hk.inter_eq.subset ⟨mem_image_of_mem _ hv, h'⟩
    exact hi ((isClosed_handlebody g).frontier_subset hw) hv e ▸ hw
  · exact fun h' => (hk.inter_eq.superset (mem_image_of_mem _ h')).2

/-- A point of the second copy lies in the first exactly when it is a boundary point. -/
theorem mem_image_fst_iff (hk : IsHandlebodyGluing g oV h oM k₁ k₂) {v : ℂ × ℝ}
    (hv : v ∈ handlebody g) : k₂ v ∈ k₁ '' handlebody g ↔ v ∈ frontier (handlebody g) := by
  have hi := injOn_iff_injective.2 hk.isClosedEmbedding_snd.injective
  constructor
  · intro h'
    obtain ⟨w, hw, e⟩ := hk.inter_eq.subset ⟨h', mem_image_of_mem _ hv⟩
    have e' := (hk.glue ⟨w, hw⟩).symm.trans e
    exact hi ((isClosed_handlebody g).frontier_subset (h ⟨w, hw⟩).2) hv e' ▸ (h ⟨w, hw⟩).2
  · intro h'
    have e := hk.glue (h.symm ⟨v, h'⟩)
    rw [h.apply_symm_apply] at e
    exact e ▸ mem_image_of_mem _ ((isClosed_handlebody g).frontier_subset (h.symm ⟨v, h'⟩).2)

/-- Two copies of the handlebody glued along their boundary surfaces are a Heegaard splitting. -/
theorem isHeegaardSplitting [T2Space M] (hk : IsHandlebodyGluing g oV h oM k₁ k₂) :
    IsHeegaardSplitting g (k₁ '' handlebody g) (k₂ '' handlebody g) where
  union_eq_univ := hk.union_eq_univ
  exists_homeomorph_fst := by
    let e : handlebody g ≃ₜ ↥(k₁ '' handlebody g) :=
      hk.isClosedEmbedding_fst.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_domRestrict k₁ _))
    refine ⟨e.symm, fun x => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact hk.mem_image_snd_iff v.2
  exists_homeomorph_snd := by
    let e : handlebody g ≃ₜ ↥(k₂ '' handlebody g) :=
      hk.isClosedEmbedding_snd.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (range_domRestrict k₂ _))
    refine ⟨e.symm, fun x => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact hk.mem_image_fst_iff v.2

/-- The boundary surface of the handlebody as the common boundary of the two copies. -/
def seam (hk : IsHandlebodyGluing g oV h oM k₁ k₂) :
    frontier (handlebody g) ≃ₜ ↥(k₁ '' handlebody g ∩ k₂ '' handlebody g) :=
  (hk.isClosedEmbedding_fst.isEmbedding.comp
    (IsEmbedding.inclusion (isClosed_handlebody g).frontier_subset)).toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [hk.inter_eq]
        ext x
        constructor
        · rintro ⟨v, rfl⟩
          exact mem_image_of_mem k₁ v.2
        · rintro ⟨v, hv, rfl⟩
          exact ⟨⟨v, hv⟩, rfl⟩))

theorem coe_seam (hk : IsHandlebodyGluing g oV h oM k₁ k₂) (x : frontier (handlebody g)) :
    (hk.seam x : M) = k₁ x :=
  rfl

/-- Gluing the two pieces of `M` again is the same as gluing two copies of the handlebody. -/
theorem isRegluingData_iff [T2Space M] (hk : IsHandlebodyGluing g oV h oM k₁ k₂)
    (F : frontier (handlebody g) ≃ₜ frontier (handlebody g)) {j₁ j₂ : M → N} :
    IsRegluingData oM (k₁ '' handlebody g) (k₂ '' handlebody g)
        (hk.seam.symm.trans (F.trans hk.seam)) oN j₁ j₂ ↔
      IsHandlebodyGluing g oV (h ∘ F) oN (j₁ ∘ k₁) (j₂ ∘ k₂) := by
  have hc := isClosed_handlebody g
  have hi₁ : ∀ v ∈ handlebody g, k₁ v ∈ interior (k₁ '' handlebody g) ↔
      v ∈ interior (handlebody g) := fun v hv => by
    rw [interior_fst_eq (isTwoSidedSplitting hk.isHeegaardSplitting), Set.mem_sdiff,
      hk.mem_image_snd_iff hv, hc.frontier_eq, Set.mem_sdiff, not_and_not_right]
    exact ⟨fun h' => h'.2 hv, fun h' => ⟨mem_image_of_mem _ hv, fun _ => h'⟩⟩
  have hi₂ : ∀ v ∈ handlebody g, k₂ v ∈ interior (k₂ '' handlebody g) ↔
      v ∈ interior (handlebody g) := fun v hv => by
    rw [interior_fst_eq (isTwoSidedSplitting hk.isHeegaardSplitting.symm), Set.mem_sdiff,
      hk.mem_image_fst_iff hv, hc.frontier_eq, Set.mem_sdiff, not_and_not_right]
    exact ⟨fun h' => h'.2 hv, fun h' => ⟨mem_image_of_mem _ hv, fun _ => h'⟩⟩
  have hg₁ : ∀ v ∈ interior (handlebody g), k₁ v ∈ interior (k₁ '' handlebody g) := fun v hv =>
    (hi₁ v (interior_subset hv)).2 hv
  have hg₂ : ∀ v ∈ interior (handlebody g), k₂ v ∈ interior (k₂ '' handlebody g) := fun v hv =>
    (hi₂ v (interior_subset hv)).2 hv
  constructor
  · intro hj
    refine ⟨(isClosedEmbedding_domRestrict_image_iff hk.isClosedEmbedding_fst).1
      hj.isClosedEmbedding_fst, (isClosedEmbedding_domRestrict_image_iff
      hk.isClosedEmbedding_snd).1 hj.isClosedEmbedding_snd, ?_, ?_, fun x => ?_, fun v hv => ?_,
      fun v hv => ?_⟩
    · rw [image_comp, image_comp, hj.cover]
    · rw [image_comp, image_comp, hj.inter_eq, hk.inter_eq, image_comp]
    · have e := hj.glue (hk.seam x)
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, coe_seam] at e
      exact e.trans (congrArg j₂ (hk.glue (F x)))
    · exact (contMDiffAt_preservesAt_comp_iff hk.preserves_fst hv).1
        ⟨hj.smooth_fst _ (hg₁ v hv), hj.preservesAt _ (hg₁ v hv)⟩
    · exact (contMDiffAt_preservesAt_comp_iff hk.preserves_snd hv).1
        ⟨hj.smooth_snd _ (hg₂ v hv), hj.preservesAt_snd _ (hg₂ v hv)⟩
  · intro hl
    have hf : ∀ x ∈ interior (k₁ '' handlebody g),
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ j₁ x ∧ oM.PreservesAt oN j₁ x := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := interior_subset hx
      exact (contMDiffAt_preservesAt_comp_iff hk.preserves_fst ((hi₁ v hv).1 hx)).2
        (hl.preserves_fst v ((hi₁ v hv).1 hx))
    have hs : ∀ x ∈ interior (k₂ '' handlebody g),
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ j₂ x ∧ oM.PreservesAt oN j₂ x := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := interior_subset hx
      exact (contMDiffAt_preservesAt_comp_iff hk.preserves_snd ((hi₂ v hv).1 hx)).2
        (hl.preserves_snd v ((hi₂ v hv).1 hx))
    refine ⟨(isClosedEmbedding_domRestrict_image_iff hk.isClosedEmbedding_fst).2
      hl.isClosedEmbedding_fst, (isClosedEmbedding_domRestrict_image_iff
      hk.isClosedEmbedding_snd).2 hl.isClosedEmbedding_snd, ?_, ?_, fun x => ?_,
      fun x hx => (hs x hx).1, fun x hx => (hf x hx).1, fun x hx => (hf x hx).2,
      fun x hx => (hs x hx).2⟩
    · rw [← image_comp, ← image_comp, hl.union_eq_univ]
    · rw [← image_comp, ← image_comp, hl.inter_eq, hk.inter_eq, image_comp]
    · obtain ⟨v, rfl⟩ := hk.seam.surjective x
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, coe_seam]
      exact (hl.glue v).trans (congrArg j₂ (hk.glue (F v)).symm)

/-- Regluing `V ∪_h -V` by the homeomorphism `F` of the surface gives the unions `V ∪_(h F) -V`. -/
theorem isOrientedRegluing_iff [T2Space M] (hk : IsHandlebodyGluing g oV h oM k₁ k₂)
    (F : frontier (handlebody g) ≃ₜ frontier (handlebody g)) :
    IsOrientedRegluing oM (k₁ '' handlebody g) (k₂ '' handlebody g)
        (hk.seam.symm.trans (F.trans hk.seam)) oN ↔
      ∃ l₁ l₂, IsHandlebodyGluing g oV (h ∘ F) oN l₁ l₂ := by
  rw [Regluing.isOrientedRegluing_iff]
  refine ⟨fun ⟨_, _, j₁, j₂, hj⟩ => ⟨_, _, (hk.isRegluingData_iff F).1 hj⟩, fun ⟨l₁, l₂, hl⟩ => ?_⟩
  refine ⟨isTwoSidedSplitting hk.isHeegaardSplitting, Homeomorph.isHomeomorph _,
    l₁ ∘ invFunOn k₁ (handlebody g), l₂ ∘ invFunOn k₂ (handlebody g),
    (hk.isRegluingData_iff F).2 (hl.congr (fun v hv => ?_) fun v hv => ?_)⟩
  · exact congrArg l₁ ((injOn_iff_injective.2 hk.isClosedEmbedding_fst.injective)
      |>.leftInvOn_invFunOn hv)
  · exact congrArg l₂ ((injOn_iff_injective.2 hk.isClosedEmbedding_snd.injective)
      |>.leftInvOn_invFunOn hv)

end IsHandlebodyGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [CompactSpace S]
  {o : Manifold.Orientation I S}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ} {oV : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)}
  {ι : frontier (handlebody g) ≃ₜ frontier (handlebody g)} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {k₁ k₂ : ℂ × ℝ → M}

/-- **The manifold of a mapping class is `V ∪_(ι φ) -V`.**  Let the oriented manifold `M` be the
union `V ∪_ι -V` of two copies of the standard handlebody of genus `g`, and let `b` identify the
surface `S` with the boundary of `V`, or with a part of it.  The manifolds of the mapping class `φ`
of `S` are exactly the unions `V ∪_(ι F) -V`, where `F` is a diffeomorphism in the class `φ`,
carried over by `b` and extended by the identity. -/
theorem isMappingClassRegluing_iff_isHandlebodyGluing (hk : IsHandlebodyGluing g oV ι oM k₁ k₂)
    {b : S → frontier (handlebody g)} (hb : IsEmbedding b) (φ : Mod o (∅ : Set S)) :
    IsMappingClassRegluing o oM (k₁ '' handlebody g) (k₂ '' handlebody g) (fun x => k₁ (b x)) φ oN ↔
      ∃ (f : diffeoGroup o (∅ : Set S)) (F : frontier (handlebody g) ≃ₜ frontier (handlebody g)),
        QuotientGroup.mk f = φ ∧ (∀ x, F (b x) = b ((f : S ≃ₜ S) x)) ∧ (∀ v ∉ range b, F v = v) ∧
          ∃ l₁ l₂, IsHandlebodyGluing g oV (ι ∘ F) oN l₁ l₂ := by
  have hs (y : ↥(k₁ '' handlebody g ∩ k₂ '' handlebody g)) (v : frontier (handlebody g)) :
      (y : M) = k₁ v ↔ y = hk.seam v :=
    (Subtype.ext_iff (a1 := y) (a2 := hk.seam v)).symm
  have hr : ∀ v, (hk.seam v : M) ∈ range (fun x => k₁ (b x)) ↔ v ∈ range b := fun v =>
    exists_congr fun x => by rw [eq_comm, hs, hk.seam.injective.eq_iff, eq_comm]
  constructor
  · rintro ⟨-, -, -, -, f, ψ, hf, he, hi, hψ⟩
    refine ⟨f, hk.seam.trans (ψ.trans hk.seam.symm), hf, fun x => ?_, fun v hv => ?_,
      (hk.isOrientedRegluing_iff _).1 ?_⟩
    · exact hk.seam.symm_apply_eq.2 ((hs _ _).1 (he (hk.seam (b x)) x rfl))
    · exact hk.seam.symm_apply_eq.2 (hi _ fun h => hv ((hr v).1 h))
    · convert hψ
      ext y
      simp
  · rintro ⟨f, F, hf, he, hi, hl⟩
    refine ⟨inferInstance, ⟨g, hk.isHeegaardSplitting⟩,
      IsEmbedding.subtypeVal.comp (hk.seam.isEmbedding.comp hb), ?_, f,
      hk.seam.symm.trans (F.trans hk.seam), hf, fun y x hyx => ?_, fun y hy => ?_,
      (hk.isOrientedRegluing_iff F).2 hl⟩
    · rintro _ ⟨x, rfl⟩
      exact (hk.seam (b x)).2
    · rw [(hs y (b x)).1 hyx]
      simp [he, IsHandlebodyGluing.coe_seam]
    · obtain ⟨v, rfl⟩ := hk.seam.surjective y
      simp [hi v fun h => hy ((hr v).2 h)]

end Surface

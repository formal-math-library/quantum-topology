/-
The manifold of a mapping class as a union of two handlebodies.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Interior
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Surface.MappingClassRegluing

/-!
# The manifold of a mapping class as a union of two handlebodies

For a handlebody `H_g` with boundary `Σ_g` and a homeomorphism `ι_g` of `Σ_g` for which
`H_g ∪_{ι_g} -H_g` is the 3-sphere, Morita, Sakasai and Suzuki attach to a mapping class `φ` the
manifold `M_φ = H_g ∪_{ι_g φ} -H_g`.  The library's `Surface.IsMappingClassRegluing` cuts an
oriented manifold along a Heegaard surface and glues it again.  For a manifold given as
`H_g ∪_{ι} -H_g` the result is `H_g ∪_{ι φ} -H_g`.

## Main results

* `Checks.HandlebodyUnions.IsUnionAlong`: the oriented manifold `V ∪_h -V`.
* `Checks.HandlebodyUnions.isMappingClassRegluing_iff`: the form of the source.
-/

open Set Topology
open scoped Manifold ContDiff
open Surface

noncomputable section

namespace Checks.HandlebodyUnions

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 3) V]
  [IsManifold (𝓡∂ 3) ∞ V] {oV : Manifold.Orientation (𝓡∂ 3) V}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

/-- The oriented manifold `(N, oN)` is `V ∪_h -V`: it is covered by two copies `b₁`, `b₂` of `V`
which meet exactly in their boundaries, a boundary point `x` of the first copy being the point
`h x` of the second; away from the boundary both copies are smooth, the first one keeping the
orientation of `V` and the second one reversing it. -/
structure IsUnionAlong (oV : Manifold.Orientation (𝓡∂ 3) V)
    (h : ↥((𝓡∂ 3).boundary V) ≃ₜ ↥((𝓡∂ 3).boundary V)) (oN : Manifold.Orientation (𝓡 3) N)
    (b₁ b₂ : V → N) : Prop where
  isClosedEmbedding_fst : IsClosedEmbedding b₁
  isClosedEmbedding_snd : IsClosedEmbedding b₂
  union_eq : range b₁ ∪ range b₂ = univ
  inter_eq : range b₁ ∩ range b₂ = b₁ '' (𝓡∂ 3).boundary V
  glue : ∀ x : ↥((𝓡∂ 3).boundary V), b₁ x = b₂ (h x)
  fst : ∀ x ∈ (𝓡∂ 3).interior V,
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ b₁ x ∧ oV.PreservesAt oN b₁ x
  snd : ∀ x ∈ (𝓡∂ 3).interior V,
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ b₂ x ∧ (-oV).PreservesAt oN b₂ x

namespace IsUnionAlong

variable {h : ↥((𝓡∂ 3).boundary V) ≃ₜ ↥((𝓡∂ 3).boundary V)} {b₁ b₂ : V → N}

/-- The two copies of the boundary are one surface. -/
theorem image_boundary_eq (H : IsUnionAlong oV h oN b₁ b₂) :
    b₁ '' (𝓡∂ 3).boundary V = b₂ '' (𝓡∂ 3).boundary V := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h ⟨x, hx⟩, (h ⟨x, hx⟩).2, (H.glue ⟨x, hx⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨h.symm ⟨x, hx⟩, (h.symm ⟨x, hx⟩).2, ?_⟩
    rw [H.glue, Homeomorph.apply_symm_apply]

/-- A point of the first copy lies in the second exactly if it is a boundary point. -/
theorem fst_mem_iff (H : IsUnionAlong oV h oN b₁ b₂) (x : V) :
    b₁ x ∈ range b₂ ↔ x ∈ (𝓡∂ 3).boundary V := by
  constructor
  · intro hx
    obtain ⟨y, hy, e⟩ := H.inter_eq.subset ⟨mem_range_self x, hx⟩
    rwa [← H.isClosedEmbedding_fst.injective e]
  · intro hx
    exact (H.inter_eq.superset ⟨x, hx, rfl⟩).2

/-- A point of the second copy lies in the first exactly if it is a boundary point. -/
theorem snd_mem_iff (H : IsUnionAlong oV h oN b₁ b₂) (x : V) :
    b₂ x ∈ range b₁ ↔ x ∈ (𝓡∂ 3).boundary V := by
  constructor
  · intro hx
    obtain ⟨y, hy, e⟩ := (H.inter_eq.trans H.image_boundary_eq).subset ⟨hx, mem_range_self x⟩
    rwa [← H.isClosedEmbedding_snd.injective e]
  · intro hx
    exact ((H.inter_eq.trans H.image_boundary_eq).superset ⟨x, hx, rfl⟩).1

/-- The two copies of a handlebody form a Heegaard splitting. -/
theorem isHeegaardSplitting [T2Space N] {g : ℕ} (H : IsUnionAlong oV h oN b₁ b₂)
    (e : V ≃ₜ Manifold3.handlebody g)
    (he : ∀ x, x ∈ (𝓡∂ 3).boundary V ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) :
    Manifold3.IsHeegaardSplitting g (range b₁) (range b₂) where
  union_eq_univ := H.union_eq
  exists_homeomorph_fst := by
    let c := H.isClosedEmbedding_fst.isEmbedding.toHomeomorph
    refine ⟨c.symm.trans e, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := c.surjective y
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← he]
    exact H.fst_mem_iff x
  exists_homeomorph_snd := by
    let c := H.isClosedEmbedding_snd.isEmbedding.toHomeomorph
    refine ⟨c.symm.trans e, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := c.surjective y
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← he]
    exact H.snd_mem_iff x

end IsUnionAlong

/-- A map of a piece of `M` is smooth and keeps the orientation in the interior if it does so in
the parameters of a copy `a` of `V`. -/
theorem smooth_iff {a : V → M} {b : V → N} {j : M → N} (hj : ∀ x, j (a x) = b x)
    (ha : ∀ x ∈ (𝓡∂ 3).interior V,
      ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ a x ∧ oV.PreservesAt oM a x)
    (hi : ∀ x, a x ∈ interior (range a) ↔ x ∈ (𝓡∂ 3).interior V) :
    (∀ y ∈ interior (range a), ContMDiffAt (𝓡 3) (𝓡 3) ∞ j y ∧ oM.PreservesAt oN j y) ↔
      ∀ x ∈ (𝓡∂ 3).interior V,
        ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ b x ∧ oV.PreservesAt oN b x := by
  obtain rfl : b = j ∘ a := funext fun x => (hj x).symm
  constructor
  · intro h x hx
    obtain ⟨h1, h2⟩ := h (a x) ((hi x).2 hx)
    obtain ⟨g1, g2⟩ := ha x hx
    exact ⟨h1.comp x g1, h2.comp g2 (h1.mdifferentiableAt (by simp))
      (g1.mdifferentiableAt (by simp))⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := interior_subset hy
    have hx := (hi x).1 hy
    obtain ⟨h1, h2⟩ := h x hx
    obtain ⟨g1, g2⟩ := ha x hx
    have hl : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a x :=
      g2.isLocalDiffeomorphAt hx (Filter.mem_of_superset
        (((𝓡∂ 3).isOpen_interior (M := V) (n := ∞) (by simp)).mem_nhds hx) fun z hz => (ha z hz).1)
    have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ j (a x) := by
      have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((j ∘ a) ∘ hl.localInverse) (a x) := by
        refine ContMDiffAt.comp (a x) ?_ hl.localInverse_contMDiffAt
        rwa [hl.localInverse_left_inv hl.localInverse_mem_target]
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
      exact congrArg j hz.symm
    exact ⟨hs, g2.of_comp_right h2 (hs.mdifferentiableAt (by simp))
      (g1.mdifferentiableAt (by simp))⟩

/-- The interior points of the copies of `V` are their points in the interior of the images. -/
theorem IsUnionAlong.mem_interior_iff {h : ↥((𝓡∂ 3).boundary V) ≃ₜ ↥((𝓡∂ 3).boundary V)}
    {a₁ a₂ : V → M} (H : IsUnionAlong oV h oM a₁ a₂)
    (hs : Manifold3.IsTwoSidedSplitting (range a₁) (range a₂))
    (hs' : Manifold3.IsTwoSidedSplitting (range a₂) (range a₁)) (x : V) :
    (a₁ x ∈ interior (range a₁) ↔ x ∈ (𝓡∂ 3).interior V) ∧
      (a₂ x ∈ interior (range a₂) ↔ x ∈ (𝓡∂ 3).interior V) := by
  rw [FiniteTypeFoundations.Regluing.interior_fst_eq hs,
    FiniteTypeFoundations.Regluing.interior_fst_eq hs', mem_sdiff, mem_sdiff, H.fst_mem_iff,
    H.snd_mem_iff, ← (𝓡∂ 3).compl_boundary]
  exact ⟨and_iff_right (mem_range_self x), and_iff_right (mem_range_self x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- **The form of the source.**  Let the oriented manifold `M` be `H_g ∪_ι -H_g` for a handlebody
`H_g`, whose boundary is identified with the closed surface `S` by `s`.  The manifold of a mapping
class `φ` of `S` is then `H_g ∪_{ι φ} -H_g`. -/
theorem isMappingClassRegluing_iff [T2Space M] {g : ℕ} (e : V ≃ₜ Manifold3.handlebody g)
    (he : ∀ x, x ∈ (𝓡∂ 3).boundary V ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {ι : ↥((𝓡∂ 3).boundary V) ≃ₜ ↥((𝓡∂ 3).boundary V)} {a₁ a₂ : V → M}
    (hM : IsUnionAlong oV ι oM a₁ a₂) (s : S ≃ₜ ↥((𝓡∂ 3).boundary V)) (φ : Mod o (∅ : Set S)) :
    IsMappingClassRegluing o oM (range a₁) (range a₂) (fun x => a₁ (s x)) φ oN ↔
      ∃ f : diffeoGroup o (∅ : Set S), QuotientGroup.mk f = φ ∧ ∃ b₁ b₂ : V → N,
        IsUnionAlong oV (((s.symm.trans (f : S ≃ₜ S)).trans s).trans ι) oN b₁ b₂ := by
  have hH := hM.isHeegaardSplitting e he
  have hs := FiniteTypeFoundations.Regluing.isTwoSidedSplitting hH
  have hi := hM.mem_interior_iff hs (FiniteTypeFoundations.Regluing.isTwoSidedSplitting hH.symm)
  let c₁ : V ≃ₜ ↥(range a₁) := hM.isClosedEmbedding_fst.isEmbedding.toHomeomorph
  let c₂ : V ≃ₜ ↥(range a₂) := hM.isClosedEmbedding_snd.isEmbedding.toHomeomorph
  have hmem : ∀ x : ↥((𝓡∂ 3).boundary V), a₁ x ∈ range a₁ ∩ range a₂ :=
    fun x => ⟨mem_range_self _, (hM.fst_mem_iff x).2 x.2⟩
  constructor
  · rintro ⟨-, -, -, -, f, ψ, hf, hψ, -, -, -, j₁, j₂, hj₁, hj₂, hu, hn, hg, h₂, h₁⟩
    refine ⟨f, hf, fun x => j₁ (a₁ x), fun x => j₂ (a₂ x), hj₁.comp c₁.isClosedEmbedding,
      hj₂.comp c₂.isClosedEmbedding, ?_, ?_, fun x => ?_,
      (smooth_iff (fun _ => rfl) hM.fst fun x => (hi x).1).1 h₁,
      (smooth_iff (fun _ => rfl) hM.snd fun x => (hi x).2).1 h₂⟩
    · rw [← hu, ← range_comp, ← range_comp]
      rfl
    · rw [hM.inter_eq, image_image, ← range_comp, ← range_comp] at hn
      exact hn
    · refine (hg ⟨a₁ x, hmem x⟩).trans (congrArg j₂ ?_)
      exact (hψ ⟨a₁ x, hmem x⟩ (s.symm x) (congrArg (fun z : ↥((𝓡∂ 3).boundary V) => a₁ z)
        (s.apply_symm_apply x).symm)).trans (hM.glue _)
  · rintro ⟨f, hf, b₁, b₂, hN⟩
    let t : ↥((𝓡∂ 3).boundary V) ≃ₜ ↥(range a₁ ∩ range a₂) :=
      (hM.isClosedEmbedding_fst.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
        (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, hM.inter_eq]))
    have ht : ∀ x, (t x : M) = a₁ x := fun x => rfl
    let ψ := t.symm.trans (((s.symm.trans (f : S ≃ₜ S)).trans s).trans t)
    have hψ : ∀ x, (ψ (t x) : M) = a₁ (s ((f : S ≃ₜ S) (s.symm x))) := fun x => by
      simp only [ψ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ht]
    have hext : ∀ (a : V → M) (b : V → N), Function.Injective a →
        ∃ j : M → N, ∀ x, j (a x) = b x := fun a b ha => by
      rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
      · have : IsEmpty M := ⟨fun y => by
          rcases hM.union_eq.superset (mem_univ y) with ⟨v, -⟩ | ⟨v, -⟩ <;> exact hV.elim v⟩
        exact ⟨isEmptyElim, isEmptyElim⟩
      · exact ⟨Function.extend a b fun _ => b v, fun x => ha.extend_apply _ _ x⟩
    obtain ⟨j₁, hj₁⟩ := hext a₁ b₁ hM.isClosedEmbedding_fst.injective
    obtain ⟨j₂, hj₂⟩ := hext a₂ b₂ hM.isClosedEmbedding_snd.injective
    have r₁ : j₁ '' range a₁ = range b₁ := by
      rw [← range_comp]
      exact congrArg range (funext hj₁)
    have r₂ : j₂ '' range a₂ = range b₂ := by
      rw [← range_comp]
      exact congrArg range (funext hj₂)
    have := isCompact_iff_compactSpace.1 hs.2.2.2.1
    refine ⟨(s.trans t).symm.compactSpace, ⟨g, hH⟩,
      hM.isClosedEmbedding_fst.isEmbedding.comp (IsEmbedding.subtypeVal.comp s.isEmbedding),
      range_subset_iff.2 fun x => hmem (s x), f, ψ, hf, fun y x hy => ?_, fun y hy => ?_, hs,
      ψ.isHomeomorph, j₁, j₂, ?_, ?_, ?_, ?_, fun y => ?_,
      (smooth_iff hj₂ hM.snd fun x => (hi x).2).2 hN.snd,
      (smooth_iff hj₁ hM.fst fun x => (hi x).1).2 hN.fst⟩
    · obtain rfl : y = t (s x) := Subtype.ext hy
      rw [hψ, s.symm_apply_apply]
    · obtain ⟨x, rfl⟩ := (s.trans t).surjective y
      exact absurd ⟨x, rfl⟩ hy
    · convert hN.isClosedEmbedding_fst.comp c₁.symm.isClosedEmbedding using 1
      funext y
      obtain ⟨x, rfl⟩ := c₁.surjective y
      rw [Function.comp_apply, c₁.symm_apply_apply]
      exact hj₁ x
    · convert hN.isClosedEmbedding_snd.comp c₂.symm.isClosedEmbedding using 1
      funext y
      obtain ⟨x, rfl⟩ := c₂.surjective y
      rw [Function.comp_apply, c₂.symm_apply_apply]
      exact hj₂ x
    · rw [r₁, r₂, hN.union_eq]
    · rw [r₁, r₂, hN.inter_eq, hM.inter_eq, image_image]
      exact image_congr fun x _ => (hj₁ x).symm
    · obtain ⟨z, rfl⟩ := t.surjective y
      rw [hψ, ht, hj₁, hN.glue, hM.glue, hj₂]
      rfl

end Checks.HandlebodyUnions

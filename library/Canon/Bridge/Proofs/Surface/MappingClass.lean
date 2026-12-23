/-
Mapping class groups of manifolds without boundary in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Surface.DiffeoTransport
import Canon.Surface.MappingClassGroup
import Canon.Other.Proofs.Lemmas.Manifold.GroupIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MappingClassFamily
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup

/-!
# Mapping class groups in the two parts of the library

On a manifold without boundary the group `Surface.diffeoGroup o P` is the group of marked
diffeomorphisms of the other part of the library.  Without marked points, and on a compact manifold, the two
notions of an isotopy to the identity agree: the inverses of a smooth family of diffeomorphisms
form a smooth family, and the stages of such a family that starts at the identity preserve
orientation.  So the two mapping class groups are isomorphic.

## Main results

* `Surface.diffeoGroupEquivOther`: the two groups of diffeomorphisms.
* `Surface.mem_smoothIsotopicToOne_iff_other`: the two isotopies to the identity.
* `Surface.modEquivOther`: the two mapping class groups.
* `Surface.modCongr`: mapping class groups along an orientation preserving diffeomorphism, also
  between different models.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] (o : Manifold.Orientation I S) (P : Set S)

/-- Without boundary the two groups of marked diffeomorphisms have the same members. -/
theorem mem_diffeoGroup_iff_other {f : S ≃ₜ S} :
    f ∈ diffeoGroup o P ↔ f ∈ Canon.markedDiffeomorphismGroup o.toOther P := by
  constructor
  · exact fun h => ⟨⟨h.1.1.1, h.1.1.2.1⟩, (o.preserves_toOther_iff o f).2 h.1.1.2.2, h.2⟩
  · intro h
    refine ⟨⟨⟨h.1.1, h.1.2, (o.preserves_toOther_iff o f).1 h.2.1⟩, fun x hx => ?_⟩, h.2.2⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)

/-- The group of marked diffeomorphisms of a manifold without boundary is that of the other
part of the library. -/
def diffeoGroupEquivOther : diffeoGroup o P ≃* Canon.markedDiffeomorphismGroup o.toOther P :=
  MulEquiv.subgroupCongr (SetLike.ext fun _ => mem_diffeoGroup_iff_other o P)

/-- The identification keeps the underlying homeomorphism. -/
@[simp] theorem coe_diffeoGroupEquivOther (f : diffeoGroup o P) :
    ((diffeoGroupEquivOther o P f : Canon.markedDiffeomorphismGroup o.toOther P) : S ≃ₜ S) = f :=
  rfl

variable [CompactSpace S] [T2Space S]

/-- Without marked points the two notions of an isotopy to the identity agree. -/
theorem mem_smoothIsotopicToOne_iff_other (f : diffeoGroup o (∅ : Set S)) :
    f ∈ smoothIsotopicToOne o (∅ : Set S) ↔
      Canon.IsSmoothlyIsotopicToId I (∅ : Set S) (f : S ≃ₜ S) := by
  constructor
  · rintro ⟨F, hF, hs, h0, h1⟩
    let Φ : ℝ → (S ≃ₘ⟮I, I⟯ S) := fun t =>
      { toEquiv := (F (1 - t)).toEquiv
        contMDiff_toFun := contMDiff_of_mem_diffeoGroup (hF _)
        contMDiff_invFun := contMDiff_symm_of_mem_diffeoGroup (hF _) }
    have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × S => (1 - p.1, p.2)) :=
      (((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => Φ p.1 p.2 := hs.comp hτ
    refine ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hΦ,
      Canon.contMDiff_symm_family Φ hΦ, fun t x => (Φ t).symm_apply_apply x,
      fun t x => (Φ t).apply_symm_apply x, fun t p hp => absurd hp (Set.notMem_empty p),
      fun x => ?_, fun x => ?_⟩
    · change F (1 - 0) x = x
      rw [sub_zero, h1]
      rfl
    · change F (1 - 1) x = _
      rw [sub_self, h0]
  · rintro ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩
    have hFt : ∀ t, ContMDiff I I ∞ fun x => F (t, x) :=
      fun t => hF.comp (contMDiff_const.prodMk contMDiff_id)
    have hGt : ∀ t, ContMDiff I I ∞ fun x => G (t, x) :=
      fun t => hG.comp (contMDiff_const.prodMk contMDiff_id)
    let Φ : ℝ → S ≃ₜ S := fun t =>
      { toFun := fun x => F (1 - t, x)
        invFun := fun x => G (1 - t, x)
        left_inv := fun x => hGF _ x
        right_inv := fun x => hFG _ x
        continuous_toFun := (hFt _).continuous
        continuous_invFun := (hGt _).continuous }
    have hτ : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × S => (c * p.1, p.2)) := fun c =>
      (((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    refine ⟨Φ, fun t => (mem_diffeoGroup_iff_other o ∅).2 ⟨⟨hFt _, hGt _⟩, ?_,
      Set.image_empty _⟩, hF.comp ((((contDiff_const.sub contDiff_id).contMDiff).comp
        contMDiff_fst).prodMk contMDiff_snd), ?_, ?_⟩
    · refine Canon.IsSmoothlyIsotopicToId.isOrientationPreserving (P := (∅ : Set S)) o.toOther
        ⟨fun p => F ((1 - t) * p.1, p.2), fun p => G ((1 - t) * p.1, p.2), hF.comp (hτ _),
          hG.comp (hτ _), fun _ x => hGF _ x, fun _ x => hFG _ x,
          fun _ p hp => absurd hp (Set.notMem_empty p), fun x => ?_, fun x => ?_⟩
      · simp only [mul_zero, h0]
      · simp only [mul_one]
        rfl
    · ext x
      change F (1 - 0, x) = _
      rw [sub_zero, h1]
    · ext x
      change F (1 - 1, x) = _
      rw [sub_self, h0]
      rfl

/-- The mapping class group of a compact manifold without boundary and without marked points is
that of the other part of the library. -/
def modEquivOther :
    Mod o (∅ : Set S) ≃* Canon.MappingClassGroup o.toOther (∅ : Set S) :=
  QuotientGroup.congr (smoothIsotopicToOne o (∅ : Set S))
    (Canon.isotopicToIdSubgroup o.toOther (∅ : Set S)) (diffeoGroupEquivOther o ∅) (by
      ext g
      obtain ⟨f, rfl⟩ := (diffeoGroupEquivOther o (∅ : Set S)).surjective g
      refine ⟨fun ⟨f', hf', hff'⟩ => ?_, fun h => ⟨f, ?_, rfl⟩⟩
      · obtain rfl : f' = f := (diffeoGroupEquivOther o (∅ : Set S)).injective hff'
        exact (mem_smoothIsotopicToOne_iff_other o f').1 hf'
      · exact (mem_smoothIsotopicToOne_iff_other o f).2 h)

/-- On representatives the identification of mapping class groups is the identity. -/
@[simp] theorem modEquivOther_mk (f : diffeoGroup o (∅ : Set S)) :
    modEquivOther o (QuotientGroup.mk f) =
      Canon.MappingClassGroup.mk o.toOther ∅ (diffeoGroupEquivOther o ∅ f) :=
  rfl

end Surface

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N}

/-- Conjugation by an orientation preserving diffeomorphism `Φ`, as an isomorphism of groups of
diffeomorphisms: `f` goes to `Φ ∘ f ∘ Φ⁻¹`. -/
def diffeoGroupCongr (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ) :
    diffeoGroup o (∅ : Set M) ≃* diffeoGroup o' (∅ : Set N) where
  toFun f := ⟨conjHomeo Φ.symm.toHomeomorph f,
    conjHomeo_mem_diffeoGroup Φ.symm (preserves_diffeomorph_symm Φ hΦ) f.2⟩
  invFun g := ⟨conjHomeo Φ.toHomeomorph g, conjHomeo_mem_diffeoGroup Φ hΦ g.2⟩
  left_inv f := by
    ext x
    change Φ.symm (Φ ((f : M ≃ₜ M) (Φ.symm (Φ x)))) = _
    rw [Φ.symm_apply_apply, Φ.symm_apply_apply]
  right_inv g := by
    ext y
    change Φ (Φ.symm ((g : N ≃ₜ N) (Φ (Φ.symm y)))) = _
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
  map_mul' f g := Subtype.ext (map_mul (conjHomeo Φ.symm.toHomeomorph) (f : M ≃ₜ M) g)

/-- The conjugate of `f` at a point. -/
theorem diffeoGroupCongr_apply (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ)
    (f : diffeoGroup o (∅ : Set M)) (y : N) :
    (diffeoGroupCongr Φ hΦ f : N ≃ₜ N) y = Φ ((f : M ≃ₜ M) (Φ.symm y)) :=
  rfl

/-- Conjugation carries isotopies to the identity to isotopies to the identity. -/
theorem diffeoGroupCongr_mem_smoothIsotopicToOne (Φ : M ≃ₘ^∞⟮I, I'⟯ N)
    (hΦ : o.Preserves o' Φ) {f : diffeoGroup o (∅ : Set M)}
    (hf : f ∈ smoothIsotopicToOne o (∅ : Set M)) :
    diffeoGroupCongr Φ hΦ f ∈ smoothIsotopicToOne o' (∅ : Set N) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  refine ⟨fun t => conjHomeo Φ.symm.toHomeomorph (F t),
    fun t => conjHomeo_mem_diffeoGroup Φ.symm (preserves_diffeomorph_symm Φ hΦ) (hF t),
    Φ.contMDiff.comp (hs.comp (contMDiff_fst.prodMk (Φ.symm.contMDiff.comp contMDiff_snd))),
    ?_, ?_⟩
  · simp only [h0]
    rfl
  · simp only [h1, map_one]

/-- An orientation preserving diffeomorphism identifies mapping class groups. -/
def modCongr (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ) :
    Mod o (∅ : Set M) ≃* Mod o' (∅ : Set N) :=
  QuotientGroup.congr (smoothIsotopicToOne o (∅ : Set M)) (smoothIsotopicToOne o' (∅ : Set N))
    (diffeoGroupCongr Φ hΦ) (by
      ext g
      refine ⟨fun ⟨f, hf, hfg⟩ => hfg ▸ diffeoGroupCongr_mem_smoothIsotopicToOne Φ hΦ hf,
        fun hg => ⟨(diffeoGroupCongr Φ hΦ).symm g, ?_, (diffeoGroupCongr Φ hΦ).apply_symm_apply g⟩⟩
      exact diffeoGroupCongr_mem_smoothIsotopicToOne Φ.symm
        (preserves_diffeomorph_symm Φ hΦ) hg)

/-- The identification sends the class of `f` to the class of its conjugate. -/
@[simp] theorem modCongr_mk (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ)
    (f : diffeoGroup o (∅ : Set M)) :
    modCongr Φ hΦ (QuotientGroup.mk f) = QuotientGroup.mk (diffeoGroupCongr Φ hΦ f) :=
  rfl

end Surface

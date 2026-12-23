/-
Dotted surfaces in an open set of space modulo the sphere, dot and neck-cutting relations.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PlanarCut

/-!
# Local theories of dotted surfaces

Let `Ω` be an open subset of the space `ℂ × ℝ`, for instance the inside of a solid cylinder.  A
local theory consists of surfaces with dots, which may be changed at will inside compact parts of
`Ω`, and of a class for each surface, in an abelian group.  The class does not change under
isotopies with compact support in `Ω`, and it satisfies the sphere, the dot and the neck-cutting
relation.  The morphisms between two given curves in Wehrli's category are of this kind, and the
arguments that only change surfaces inside are made for local theories.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.LocalTheory Ω S V`: surfaces `S` with classes in `V`.
* `LocalTheory.LooksLike`, `LocalTheory.AgreeOff`: a surface in a window and outside it.
* `LocalTheory.move`: a surface moved by an isotopy.

## Main results

* `LocalTheory.exists_implant`: changing a surface in a window.
* `LocalTheory.exists_neckCut`: cutting a neck.
-/

open Set Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism

/-- Surfaces with dots which may be changed inside the open set `Ω` of space, with classes that
respect isotopies and the sphere, dot and neck-cutting relations inside `Ω`. -/
structure LocalTheory (Ω : Set (ℂ × ℝ)) (S V : Type*) [AddCommGroup V] where
  /-- The points of a surface. -/
  carrier : S → Set (ℂ × ℝ)
  /-- The dots of a surface. -/
  dots : S → Set (ℂ × ℝ)
  /-- The class of a surface. -/
  cls : S → V
  isOpen : IsOpen Ω
  ext : ∀ {W W' : S}, carrier W = carrier W' → dots W = dots W' → W = W'
  isClosed : ∀ W, IsClosed (carrier W)
  isSurfaceAt : ∀ W, ∀ p ∈ carrier W, p ∈ Ω → IsSurfaceAt (carrier W) p
  finite_dots : ∀ W, (dots W).Finite
  dots_subset : ∀ W, dots W ⊆ carrier W ∩ Ω
  exists_change : ∀ (W : S) {F P K : Set (ℂ × ℝ)}, IsClosed F →
    (∀ p ∈ F, p ∈ Ω → IsSurfaceAt F p) → IsCompact K → K ⊆ Ω → (∀ p ∉ K, p ∈ F ↔ p ∈ carrier W) →
    P.Finite → P ⊆ F ∩ Ω → ∃ W', carrier W' = F ∧ dots W' = P
  cls_eq_of_isotopy : ∀ {W W' : S} {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}, IsSupportedFamily Ω Θ →
    Θ 1 '' carrier W = carrier W' → Θ 1 '' dots W = dots W' → cls W = cls W'
  cls_eq_add_of_neck : ∀ {W W₁ W₂ : S} {e : ℂ × ℝ → ℂ × ℝ} {p q : ℂ × ℝ}, IsWindow Ω e →
    0 < p.2 → q.2 < 0 → e ⁻¹' carrier W = neck → e ⁻¹' dots W = ∅ →
    e ⁻¹' carrier W₁ = caps → e ⁻¹' dots W₁ = {p} → e ⁻¹' carrier W₂ = caps → e ⁻¹' dots W₂ = {q} →
    carrier W \ range e = carrier W₁ \ range e → dots W \ range e = dots W₁ \ range e →
    carrier W \ range e = carrier W₂ \ range e → dots W \ range e = dots W₂ \ range e →
    cls W = cls W₁ + cls W₂
  cls_eq_zero_of_sphere : ∀ {W : S} {e : ℂ × ℝ → ℂ × ℝ}, IsWindow Ω e →
    e ⁻¹' carrier W = sphere → e ⁻¹' dots W = ∅ → cls W = 0
  cls_eq_of_dottedSphere : ∀ {W W' : S} {e : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ}, IsWindow Ω e →
    e ⁻¹' carrier W = sphere → e ⁻¹' dots W = {p} → e ⁻¹' carrier W' = ∅ → e ⁻¹' dots W' = ∅ →
    carrier W \ range e = carrier W' \ range e → dots W \ range e = dots W' \ range e →
    cls W = cls W'

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)

/-- In the window `e` the surface `W` is the set `A` with the dots `P`. -/
def LooksLike (e : ℂ × ℝ → ℂ × ℝ) (A P : Set (ℂ × ℝ)) (W : S) : Prop :=
  e ⁻¹' L.carrier W = A ∧ e ⁻¹' L.dots W = P

/-- The surfaces `W` and `W'` agree outside the window `e`. -/
def AgreeOff (e : ℂ × ℝ → ℂ × ℝ) (W W' : S) : Prop :=
  L.carrier W \ range e = L.carrier W' \ range e ∧ L.dots W \ range e = L.dots W' \ range e

variable {L} {e : ℂ × ℝ → ℂ × ℝ} {W W' W'' : S}

/-- Agreement off a window is symmetric. -/
theorem AgreeOff.symm (h : L.AgreeOff e W W') : L.AgreeOff e W' W :=
  ⟨h.1.symm, h.2.symm⟩

/-- Agreement off a window is transitive. -/
theorem AgreeOff.trans (h : L.AgreeOff e W W') (h' : L.AgreeOff e W' W'') : L.AgreeOff e W W'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Surfaces that agree off a window have the same points and dots there. -/
theorem AgreeOff.mem_iff (h : L.AgreeOff e W W') {p : ℂ × ℝ} (hp : p ∉ range e) :
    (p ∈ L.carrier W ↔ p ∈ L.carrier W') ∧ (p ∈ L.dots W ↔ p ∈ L.dots W') := by
  have h1 := Set.ext_iff.1 h.1 p
  have h2 := Set.ext_iff.1 h.2 p
  simp only [mem_sdiff, hp, not_false_eq_true, and_true] at h1 h2
  exact ⟨h1, h2⟩

/-- Surfaces that agree off a window agree off every larger one. -/
theorem AgreeOff.mono {f : ℂ × ℝ → ℂ × ℝ} (h : L.AgreeOff e W W') (hef : range e ⊆ range f) :
    L.AgreeOff f W W' := by
  constructor <;> ext p <;> constructor <;> rintro ⟨hp, hpf⟩
  exacts [⟨(h.mem_iff fun h' => hpf (hef h')).1.1 hp, hpf⟩,
    ⟨(h.mem_iff fun h' => hpf (hef h')).1.2 hp, hpf⟩,
    ⟨(h.mem_iff fun h' => hpf (hef h')).2.1 hp, hpf⟩,
    ⟨(h.mem_iff fun h' => hpf (hef h')).2.2 hp, hpf⟩]

/-- Surfaces that look alike in a window and agree off it are equal. -/
theorem eq_of_looksLike {A P : Set (ℂ × ℝ)} (h : L.LooksLike e A P W) (h' : L.LooksLike e A P W')
    (ho : L.AgreeOff e W W') : W = W' := by
  refine L.ext (Set.ext fun p => ?_) (Set.ext fun p => ?_) <;> by_cases hp : p ∈ range e
  · obtain ⟨q, rfl⟩ := hp
    exact Set.ext_iff.1 (h.1.trans h'.1.symm) q
  · exact (ho.mem_iff hp).1
  · obtain ⟨q, rfl⟩ := hp
    exact Set.ext_iff.1 (h.2.trans h'.2.symm) q
  · exact (ho.mem_iff hp).2

variable (L)

/-- **Changing a surface in a window.**  If the surface looks in the window like `A`, then `A` may
be replaced by a surface `A'` that agrees with it outside a compact set, with any finite set of
dots. -/
theorem exists_implant (W : S) (he : IsWindow Ω e) {A A' K P : Set (ℂ × ℝ)}
    (hW : e ⁻¹' L.carrier W = A) (hA : IsClosed A') (hs : ∀ p ∈ A', IsSurfaceAt A' p)
    (hK : IsCompact K) (hAA : ∀ q ∉ K, q ∈ A' ↔ q ∈ A) (hP : P.Finite) (hPA : P ⊆ A') :
    ∃ W', L.LooksLike e A' P W' ∧ L.AgreeOff e W W' := by
  obtain ⟨hro, g, hg, hge, hgd⟩ := he.exists_inverse
  set F := L.carrier W \ range e ∪ e '' A'
  have hin : ∀ q, e q ∈ F ↔ q ∈ A' := fun q => by
    simp [F, he.injective.mem_set_image]
  have hout : ∀ p ∉ e '' K, p ∈ F ↔ p ∈ L.carrier W := fun p hp => by
    by_cases hpe : p ∈ range e
    · obtain ⟨q, rfl⟩ := hpe
      rw [hin, hAA q fun h => hp (mem_image_of_mem e h), ← hW, mem_preimage]
    · simp only [F, mem_union, mem_sdiff, hpe, not_false_eq_true, and_true, or_iff_left_iff_imp]
      exact fun h => absurd (image_subset_range _ _ h) hpe
  have hKc : IsCompact (e '' K) := hK.image he.contDiff.continuous
  have hKs : e '' K ⊆ Ω := (image_subset_range _ _).trans he.range_subset
  have hF : IsClosed F := by
    have h1 : Fᶜ = (range e ∩ g ⁻¹' A'ᶜ) ∪ (L.carrier W ∪ e '' K)ᶜ := by
      ext p
      by_cases hpe : p ∈ range e
      · obtain ⟨q, rfl⟩ := hpe
        simp only [mem_compl_iff, hin, mem_union, mem_inter_iff, mem_range_self, mem_preimage, hge,
          true_and, he.injective.mem_set_image]
        refine ⟨Or.inl, fun h => h.elim id fun h hq => h ?_⟩
        by_cases hqK : q ∈ K
        exacts [Or.inr hqK, Or.inl (hW.symm.subset ((hAA q hqK).1 hq))]
      · have hpK : p ∉ e '' K := fun h => hpe (image_subset_range _ _ h)
        simp [hout p hpK, hpe, hpK]
    rw [← isOpen_compl_iff, h1]
    exact (hg.continuousOn.isOpen_inter_preimage hro hA.isOpen_compl).union
      ((L.isClosed W).union hKc.isClosed).isOpen_compl
  have hFs : ∀ p ∈ F, p ∈ Ω → IsSurfaceAt F p := fun p hp hpΩ => by
    by_cases hpe : p ∈ range e
    · have h1 : ∀ x ∈ range e, x ∈ F ↔ x ∈ g ⁻¹' A' := by
        rintro _ ⟨q, rfl⟩
        rw [hin, mem_preimage, hge]
      exact ((hs _ ((h1 p hpe).1 hp)).preimage hro hpe hg (hgd p hpe)).congr hro hpe h1
    · have hpK : p ∉ e '' K := fun h => hpe (image_subset_range _ _ h)
      exact (L.isSurfaceAt W p ((hout p hpK).1 hp) hpΩ).congr hKc.isClosed.isOpen_compl hpK hout
  obtain ⟨W', hW', hP'⟩ := L.exists_change W (P := L.dots W \ range e ∪ e '' P) hF hFs hKc hKs hout
    ((L.finite_dots W).sdiff.union (hP.image e)) (by
      rintro p (⟨hp, hpe⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨Or.inl ⟨(L.dots_subset W hp).1, hpe⟩, (L.dots_subset W hp).2⟩
      · exact ⟨(hin q).2 (hPA hq), he.range_subset (mem_range_self q)⟩)
  refine ⟨W', ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hW']
    exact Set.ext hin
  · rw [hP']
    ext q
    simp [he.injective.mem_set_image]
  · rw [hW']
    ext p
    simp only [F, mem_sdiff, mem_union]
    exact ⟨fun h => ⟨Or.inl h, h.2⟩, fun h => h.1.elim id fun h' =>
      absurd (image_subset_range _ _ h') h.2⟩
  · rw [hP']
    ext p
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => ⟨Or.inl h, h.2⟩, fun h => h.1.elim id fun h' =>
      absurd (image_subset_range _ _ h') h.2⟩

/-- **Cutting a neck.**  The two surfaces exist into which a neck is cut, with the dots at any
points of the upper and the lower cap, and the class of the surface is the sum of theirs. -/
theorem exists_neckCut (W : S) (he : IsWindow Ω e) (hW : L.LooksLike e neck ∅ W) {p q : ℂ × ℝ}
    (hp : p ∈ caps) (hp0 : 0 < p.2) (hq : q ∈ caps) (hq0 : q.2 < 0) :
    ∃ W₁ W₂, L.LooksLike e caps {p} W₁ ∧ L.LooksLike e caps {q} W₂ ∧ L.AgreeOff e W W₁ ∧
      L.AgreeOff e W W₂ ∧ L.cls W = L.cls W₁ + L.cls W₂ := by
  have key : ∀ x ∈ caps, ∃ W', L.LooksLike e caps {x} W' ∧ L.AgreeOff e W W' :=
    fun x hx => L.exists_implant W he hW.1 isClosed_caps (fun _ => isSurfaceAt_caps)
      ((isCompact_closedBall _ _).prod isCompact_Icc) (fun _ => mem_caps_iff) (finite_singleton x)
      (singleton_subset_iff.2 hx)
  obtain ⟨W₁, h₁, a₁⟩ := key p hp
  obtain ⟨W₂, h₂, a₂⟩ := key q hq
  exact ⟨W₁, W₂, h₁, h₂, a₁, a₂,
    L.cls_eq_add_of_neck he hp0 hq0 hW.1 hW.2 h₁.1 h₁.2 h₂.1 h₂.2 a₁.1 a₁.2 a₂.1 a₂.2⟩

/-- **Moving a surface.**  An isotopy inside carries a surface, with its dots, to a surface of the
same class. -/
theorem exists_move (W : S) {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ : IsSupportedFamily Ω Θ) :
    ∃ W', L.carrier W' = Θ 1 '' L.carrier W ∧ L.dots W' = Θ 1 '' L.dots W ∧ L.cls W' = L.cls W := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, K, hK, hKΩ, hid⟩ := id hΘ
  obtain ⟨W', h, h'⟩ := L.exists_change W (F := Θ 1 '' L.carrier W) (P := Θ 1 '' L.dots W) (by
      rw [image_eq_preimage_of_inverse (fun q => (hinv 1 q).1) fun q => (hinv 1 q).2]
      exact (L.isClosed W).preimage (hΘ'.contDiff 1).continuous) (by
      rintro _ ⟨p, hp, rfl⟩ hpΩ
      exact (L.isSurfaceAt W p hp ((hΘ.mem_iff 1 p).1 hpΩ)).image_of_isSupportedFamily hΘ 1)
    hK hKΩ (fun p hp => by
      conv_lhs => rw [← hid 1 p hp]
      exact (hΘ.bijective 1).1.mem_set_image) ((L.finite_dots W).image _) (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ (L.dots_subset W hp).1, hΘ.mapsTo 1 (L.dots_subset W hp).2⟩)
  exact ⟨W', h, h', (L.cls_eq_of_isotopy hΘ h.symm h'.symm).symm⟩

end LocalTheory

end ComparisonTheorems.WehrliEmbedded

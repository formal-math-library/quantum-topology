/-
Open parts of subcomplexes and of isomorphic complexes.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart

/-!
# Open parts of subcomplexes

An open part of a complex is one of any isomorphic complex, and one of a larger complex if it does
not meet the rest of that complex.

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.comp_iso`
* `DefectTQFT.StratifiedComplex.IsOpenPart.comp_point`
* `DefectTQFT.StratifiedComplex.IsOpenPart.exists_map`
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

universe u v

namespace DefectTQFT.StratifiedComplex

variable {n c d k : ℕ} {L : Fin (n + 1) → Type u} {P P₁ P₂ Q : StratifiedComplex L c}
  {C : ∀ j, Set (Fin j → ℝ)} {X : Type v} [TopologicalSpace X] {S : Stratification C d X}
  {l : X → Σ i, L i}

/-- An isomorphism of complexes carries open parts along. -/
theorem IsOpenPart.comp_iso (hd : d + c = n) {f : X → P.Space} (h : P.IsOpenPart S l f)
    (E : Iso P Q) : Q.IsOpenPart S l (E.toHomeomorph ∘ f) where
  isOpenEmbedding := E.toHomeomorph.isOpenEmbedding.comp h.isOpenEmbedding
  labelAt_eq x := (E.labelAt_eq _).trans (h.labelAt_eq x)
  mem_stratum := h.mem_stratum
  isOriented he := by
    have h1 := ((isOriented_underlying_iff hd).2 (h.isOriented he)).comp_iso
      (hd ▸ isPart_underlying h.isOpenEmbedding) (FieldTheoryResults.RTDefect.isoUnderlying E)
    exact (isOriented_underlying_iff hd).1 h1
  isOriented_stratum {j _} he := (h.isOriented_stratum he).comp_iso (h.isPart j) E

/-- An open set of a subcomplex off the rest of the complex is open. -/
theorem Sub.isOpenEmbedding_point (s₁ : Sub P₁ P) (s₂ : Sub P₂ P)
    (cover : P.faces ⊆ P₁.faces ∪ P₂.faces) {f : X → P₁.Space} (hf : IsOpenEmbedding f)
    (h : ∀ x, P₁.support (f x).1 ∉ P₂.faces) : IsOpenEmbedding (s₁.point ∘ f) := by
  have h₁ := s₁.continuous_point.isClosedEmbedding s₁.injective_point
  have h₂ := s₂.continuous_point.isClosedEmbedding s₂.injective_point
  refine ⟨h₁.isEmbedding.comp hf.isEmbedding, ?_⟩
  have e : range (s₁.point ∘ f) = (s₁.point '' (range f)ᶜ ∪ range s₂.point)ᶜ := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩ (⟨y, hy, hyx⟩ | ⟨y, hy⟩)
      · exact hy (s₁.injective_point hyx ▸ mem_range_self x)
      · refine h x ?_
        rw [← s₁.support_point, ← show y.1 = (f x).1 from congrArg Subtype.val hy, s₂.support_point]
        exact y.2.2.2.1
    · intro hz
      obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := exists_point_of_cover s₁ s₂ cover z
      · obtain ⟨x, rfl⟩ : y ∈ range f := by_contra fun hy => hz (.inl ⟨y, hy, rfl⟩)
        exact ⟨x, rfl⟩
      · exact absurd (.inr ⟨y, rfl⟩) hz
  rw [e]
  exact ((h₁.isClosedMap _ hf.isOpen_range.isClosed_compl).union h₂.isClosed_range).isOpen_compl

/-- An open part of a subcomplex that is open in the complex is an open part of the complex. -/
theorem IsOpenPart.comp_point {f : X → P₁.Space} (h : P₁.IsOpenPart S l f) (s₁ : Sub P₁ P)
    (ho : IsOpenEmbedding (s₁.point ∘ f)) : P.IsOpenPart S l (s₁.point ∘ f) := by
  have key {k : ℕ} {C : Set (Fin k → ℝ)} {Z : Type v} [TopologicalSpace Z] {g : Z → P₁.Space}
      {e : OpenPartialHomeomorph Z (SignedModel C)} (he : P₁.IsOriented g e) :
      P.IsOriented (s₁.point ∘ g) e := by
    intro s hs hT z hz hzs hi
    have hz' : P₁.support (g z).1 = s := (s₁.support_point _).symm.trans hzs
    have hT' := (s₁.isTop_iff (hz' ▸ (g z).2.2.2.1)).1 hT
    rw [s₁.orient_eq s hT']
    exact he hs hT' z hz hz' hi
  exact ⟨ho, fun x => (s₁.labelAt_point _).trans (h.labelAt_eq x), h.mem_stratum,
    fun he => key (h.isOriented he), fun he => key (h.isOriented_stratum he)⟩

/-- An open part of a complex that is renamed and glued to others is an open part if it does not
meet them. -/
theorem IsOpenPart.exists_map (hd : d + c = n) {f : X → P₁.Space} (h : P₁.IsOpenPart S l f)
    {r : ℕ → ℕ} (hr : InjOn r P₁.vertices) (s₁ : Sub (P₁.map r) P) (s₂ : Sub P₂ P)
    (cover : P.faces ⊆ (P₁.map r).faces ∪ P₂.faces)
    (hf : ∀ x, (P₁.support (f x).1).image r ∉ P₂.faces) :
    ∃ g : X → P.Space, P.IsOpenPart S l g ∧
      ∀ x, (g x).1 = markPoint r P₁.vertexFinset (f x).1 := by
  obtain ⟨e, he⟩ := exists_iso_map P₁ hr
  have h₁ := h.comp_iso hd e
  refine ⟨_, h₁.comp_point s₁ (s₁.isOpenEmbedding_point s₂ cover h₁.isOpenEmbedding fun x => ?_),
    fun x => he _⟩
  rw [Function.comp_apply, he, support_markPoint hr]
  exact hf x

end DefectTQFT.StratifiedComplex

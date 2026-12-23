import Canon.Lemmas.ComplementaryLemmas.SkeinStated.BigonDiagrams
import Canon.Lemmas.ComplementaryLemmas.SkeinStated.Restack
import Canon.Skein.Stated.DiagramImage

/-!
# Images of stated diagrams

An embedding of marked surfaces carries the diagram of a stated tangle to a diagram, and leaves open
in which order the heights of the ends come. If this order is prescribed on every edge, the image is
unique up to isotopy.

## Main results

* `ComplementaryLemmas.StatedDiagram.isotopic_of_isImage`: the image with prescribed order is unique.
-/

noncomputable section

open Set Topology Function unitInterval ArcMarkedSurface
open scoped Manifold

namespace ComplementaryLemmas.StatedDiagram

open ArcMarkedSurface.TwoStrands (mid)

section Unique

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝₀ : ModelWithCorners ℝ E H} {F F' : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [TopologicalSpace F'] [ChartedSpace H F'] {S : ArcMarkedSurface 𝓝₀ F}
  {S' : ArcMarkedSurface 𝓝₀ F'}

/-- A point of the core of a tangle over an edge is an end. -/
theorem mem_ends_of_mem_core (L : S.Tangle) {x : F × Icc (-1 : ℝ) 1} (hx : x ∈ range L.core)
    {b : S.Edge}
    (hb : x.1 ∈ range (S.edge b)) : x ∈ L.ends := by
  have hF : x ∉ (𝓝₀.prod (𝓡∂ 1)).interior (F × Icc (-1 : ℝ) 1) := fun h => by
    obtain ⟨t, ht⟩ := hb
    have h1 := S.edge_mem b t
    rw [ht, ← ModelWithCorners.compl_interior] at h1
    rw [ModelWithCorners.interior_prod] at h
    exact h1 h.1
  obtain ⟨⟨a, t⟩ | ⟨k, θ⟩, rfl⟩ := hx
  · rcases t.2.1.eq_or_lt with h0 | h0
    · exact ⟨a, false, congrArg (fun t => L.arc a (mid, t, mid)) (Subtype.ext h0)⟩
    rcases t.2.2.eq_or_lt with h1 | h1
    · exact ⟨a, true, congrArg (fun t => L.arc a (mid, t, mid)) (Subtype.ext h1.symm)⟩
    exact absurd (L.arc_mem a _ h0 h1) hF
  · exact absurd (L.link_mem k _) hF

variable [FiniteDimensional ℝ E] [IsManifold 𝓝₀ ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)] [IsManifold 𝓝₀ ((⊤ : ℕ∞) : WithTop ℕ∞) F']
  [SecondCountableTopology F']
  {o : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
  {o' : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)}

/-- **The image of a diagram is unique up to isotopy** once it is prescribed on every edge in which
direction the heights of the ends go up. -/
theorem isotopic_of_isImage {f : S.Embedding S' o o'} {L : S.StatedTangle} {L₁ L₂ : S'.StatedTangle}
    (h₁ : IsImage f L L₁) (h₂ : IsImage f L L₂)
    (hd : ∀ b, ∃ d, IsOrderedOn o' b d L₁.toTangle ∧ IsOrderedOn o' b d L₂.toTangle) :
    L₁.Isotopic L₂ := by
  obtain ⟨φ₁, f₁, l₁, r₁, c₁, s₁⟩ := h₁
  obtain ⟨φ₂, f₂, l₂, r₂, c₂, s₂⟩ := h₂
  have k₁ : Restack.IsRestacking φ₁ := ⟨f₁, l₁⟩
  have k : Restack.IsRestacking (φ₁.symm.trans φ₂) :=
    ⟨fun x => (f₂ _).trans (k₁.symm.fst x), fun x y hxy h =>
      l₂ _ _ ((k₁.symm.fst x).trans (hxy.trans (k₁.symm.fst y).symm)) (k₁.symm.lt x y hxy h)⟩
  have himage : ∀ A : Set (F × Icc (-1 : ℝ) 1), (fun x => φ₂ (f.toFun x.1, x.2)) '' A =
      φ₁.symm.trans φ₂ '' ((fun x => φ₁ (f.toFun x.1, x.2)) '' A) := fun A => by
    rw [image_image]
    exact image_congr fun x _ => by simp
  refine Restack.isotopic_of_restacking k (r₂.trans ((himage _).trans (by rw [r₁])))
    (c₂.trans ((himage _).trans (by rw [c₁]))) (fun y v => ?_) fun b x hx y hy hxb hyb hxy => ?_
  · rw [s₂]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (s₁ _ _).2 ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hxw⟩ := (s₁ _ _).1 hw
      exact ⟨x, hx, by rw [← hxw]; simp⟩
  · have hcore : ∀ x ∈ L₁.ends, φ₁.symm.trans φ₂ x ∈ range L₂.core := by
      rintro _ ⟨a, e, rfl⟩
      rw [c₂, himage, ← c₁]
      exact mem_image_of_mem _ ⟨Sum.inl (a, cond e 1 0), rfl⟩
    have hfst : ∀ x, (φ₁.symm.trans φ₂ x).1 = x.1 := k.fst
    have hxe := mem_ends_of_mem_core L₂.toTangle (hcore x hx) ((hfst x).symm ▸ hxb)
    have hye := mem_ends_of_mem_core L₂.toTangle (hcore y hy) ((hfst y).symm ▸ hyb)
    obtain ⟨d, h₁, h₂⟩ := hd b
    rcases lt_trichotomy ((φ₁.symm.trans φ₂ x).2 : ℝ) (φ₁.symm.trans φ₂ y).2 with h | h | h
    · exact h
    · exfalso
      obtain ⟨a, e, ha⟩ := hxe
      obtain ⟨a', e', ha'⟩ := hye
      by_cases hne : (a, e) = (a', e')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
        rw [(φ₁.symm.trans φ₂).injective (ha.symm.trans ha')] at hxy
        exact lt_irrefl _ hxy
      · have := L₂.heights_ne a e a' e' b hne (by rw [ha, hfst]; exact hxb)
          (by rw [ha', hfst]; exact hyb)
          mid mid
        rw [show FramedLink.band mid = mid from Restack.band_half] at this
        exact this (by rw [← ha, ← ha'] at h; exact Subtype.ext h)
    · exfalso
      have e₁ := (exists_edgeChart_iff d).1 (h₁ x hx y hy hxb hyb hxy)
      have e₂ := (exists_edgeChart_iff d).1 (h₂ _ hye _ hxe ((hfst y).symm ▸ hyb)
        ((hfst x).symm ▸ hxb) h)
      rw [hfst, hfst] at e₂
      have h1 : (1 : ℤˣ) ≠ -1 := by decide
      rcases e₁ with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ <;> rcases e₂ with ⟨h, e₂⟩ | ⟨h, e₂⟩ <;>
        first
          | exact h1 h
          | exact h1 h.symm
          | exact SkeinFrame.not_edgeLT_and_edgeLT o' S' b _ _ ⟨e₁, e₂⟩

end Unique

end ComplementaryLemmas.StatedDiagram

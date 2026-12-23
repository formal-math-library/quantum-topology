/-
Filling the holes of framed normal forms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.BallNormal

/-!
# Filling the holes of framed normal forms

A normal form along a frame with two holes at triangular places in the core, composed with normal
forms along frames of their own, is a normal form along the outer frame: its picture shows the
outer picture outside the holes and in each hole the inner picture at the place of a point of the
cube.

## Main results

* `DefectTQFT.IsFrameNormal.fill`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {M M' N S S' : DefectObj D}

/-- A normal form keeps being one for a smaller margin. -/
theorem IsNormal.mono {f : M ⟶ N} {δ δ' : ℝ} {ψ : N.complex.Space → Fin 3 → ℝ}
    {X : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label} {ρ : M.complex.Space → Fin 3 → ℝ}
    (h : IsNormal f δ ψ X μ ρ) (h0 : 0 < δ') (hle : δ' ≤ δ) : IsNormal f δ' ψ X μ ρ :=
  ⟨h0, hle.trans h.margin_le, h.mem_cube,
    fun q hq hd => h.mem_of_depth q hq (hd.trans (by linarith)), h.isRegular,
    h.isDiagram.mono h0.le hle h.margin_le, h.mem_frontier,
    fun x => ⟨(h.depth_le x).1, (by linarith : 2 * δ' ≤ 2 * δ).trans (h.depth_le x).2⟩,
    h.pictured⟩

/-- Normal forms along frames put into the two holes of a normal form along a frame make a normal
form of the composite along the outer frame. -/
theorem IsFrameNormal.fill {f₁ : M ⟶ S} {f₂ : M' ⟶ S'} {g : S ⊗ S' ⟶ N}
    {ν ν₁ ν₂ : (Fin 3 → ℝ) → Mark D.Label}
    {ψ₁ : S.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : S'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂) {σ : N.complex.Space → Fin 3 → ℝ}
    {F F₁ F₂ ι₁ ι₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi lo₁ hi₁ lo₂ hi₂ : Fin 3 → ℝ}
    {G G₁ G₂ G' : (Fin 3 → ℝ) → Mark D.Label} {R R₁ R₂ : Set (Fin 3 → ℝ)}
    {π₁ : M.complex.Space → Fin 3 → ℝ} {π₂ : M'.complex.Space → Fin 3 → ℝ}
    (hg : IsFrameNormal g σ ν F lo hi G R (tensorPlace (fun x => ι₁ (ψ₁.toHomeomorph x).1)
      fun x => ι₂ (ψ₂.toHomeomorph x).1))
    (h₁ : IsFrameNormal f₁ (fun x => (ψ₁.toHomeomorph x).1) ν₁ F₁ lo₁ hi₁ G₁ R₁ π₁)
    (h₂ : IsFrameNormal f₂ (fun x => (ψ₂.toHomeomorph x).1) ν₂ F₂ lo₂ hi₂ G₂ R₂ π₂)
    (hι₁ : IsTriangular ι₁) (hι₂ : IsTriangular ι₂)
    (hole₁ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
      ι₁ p ∈ Icc lo hi ∧ (ι₁ p ∈ R → p ∈ cubeBoundary))
    (hole₂ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
      ι₂ p ∈ Icc lo hi ∧ (ι₂ p ∈ R → p ∈ cubeBoundary))
    (apart : ∀ p q : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      ι₁ p ≠ ι₂ q)
    (e : EqOn G' G R)
    (e₁ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → F₁ p ∈ R₁ → G' (ι₁ p) = G₁ (F₁ p))
    (e₂ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → F₂ p ∈ R₂ → G' (ι₂ p) = G₂ (F₂ p)) :
    IsFrameNormal ((f₁ ⊗ₘ f₂) ≫ g) σ ν F lo hi G'
      (R ∪ ι₁ '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₁ p ∈ R₁} ∪
        ι₂ '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₂ p ∈ R₂})
      (tensorPlace (fun x => ι₁ (F₁.symm (π₁ x))) fun x => ι₂ (F₂.symm (π₂ x))) := by
  obtain ⟨δ₀, hn₀⟩ := hg.normal
  obtain ⟨δ₁, hn₁⟩ := h₁.normal
  obtain ⟨δ₂, hn₂⟩ := h₂.normal
  obtain ⟨ε, hε, hεd⟩ := hg.frame.exists_depth
  have hF := hg.frame
  set δ := min δ₀ (ε / 3)
  have hδ : 0 < δ := lt_min hn₀.margin_pos (by linarith)
  have h2 : 2 * δ ≤ ε := by linarith [min_le_right δ₀ (ε / 3)]
  set H₁ := ι₁.trans F.symm
  set H₂ := ι₂.trans F.symm
  have hFH₁ : ∀ p, F (H₁ p) = ι₁ p := fun p => F.apply_symm_apply _
  have hFH₂ : ∀ p, F (H₂ p) = ι₂ p := fun p => F.apply_symm_apply _
  have hn := hn₀.mono hδ (min_le_left _ _)
  have eρ : (fun x => F.symm (tensorPlace (fun x => ι₁ (ψ₁.toHomeomorph x).1)
      (fun x => ι₂ (ψ₂.toHomeomorph x).1) x)) =
      tensorPlace (fun x => H₁ (ψ₁.toHomeomorph x).1) fun x => H₂ (ψ₂.toHomeomorph x).1 :=
    funext fun z => by
      rcases exists_tensor_point S S' z with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]; rfl
      · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]; rfl
  replace hn : IsNormal g δ σ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} (fun q => G (F q))
      (tensorPlace (fun x => H₁ (ψ₁.toHomeomorph x).1) fun x => H₂ (ψ₂.toHomeomorph x).1) :=
    (congrArg (IsNormal g δ σ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} fun q => G (F q)) eρ).mp hn
  have deep : ∀ q, F q ∈ Icc lo hi → (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ 2 * δ ≤ cubeDepth q :=
    fun q hq => ⟨fun i => ⟨(hF.mem_Ioo hq i).1.le, (hF.mem_Ioo hq i).2.le⟩, h2.trans (hεd q hq)⟩
  have deep₁ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
      (∀ i, H₁ p i ∈ Icc (0 : ℝ) 1) ∧ 2 * δ ≤ cubeDepth (H₁ p) := fun p hp =>
    deep _ (by rw [hFH₁]; exact (hole₁ p hp).1)
  have deep₂ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
      (∀ i, H₂ p i ∈ Icc (0 : ℝ) 1) ∧ 2 * δ ≤ cubeDepth (H₂ p) := fun p hp =>
    deep _ (by rw [hFH₂]; exact (hole₂ p hp).1)
  have hfill := hn.fill (μ' := fun q => G' (F q)) hν₁ hs₁ hν₂ hs₂ hn₁ h₁.boundary hn₂ h₂.boundary
    (hι₁.trans hF.toIsTriangular.symm) (hι₂.trans hF.toIsTriangular.symm)
    (fun p hp => ⟨(deep₁ p hp).1, (deep₁ p hp).2,
      fun h => (hole₁ p hp).2 (hFH₁ p ▸ h.2)⟩)
    (fun p hp => ⟨(deep₂ p hp).1, (deep₂ p hp).2,
      fun h => (hole₂ p hp).2 (hFH₂ p ▸ h.2)⟩)
    (fun p q hp hq h => apart p q hp hq (F.symm.injective h))
    (fun q hq => e hq.2)
    (fun p hp => (congrArg G' (hFH₁ p)).trans (e₁ p hp.1 hp.2))
    (fun p hp => (congrArg G' (hFH₂ p)).trans (e₂ p hp.1 hp.2))
  refine ⟨hF, ⟨δ, ?_⟩, fun q hq => ?_⟩
  · have hX : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
        F q ∈ R ∪ ι₁ '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₁ p ∈ R₁} ∪
          ι₂ '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₂ p ∈ R₂}} =
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} ∪
          H₁ '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₁ p ∈ R₁} ∪
          H₂ '' {p | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ F₂ p ∈ R₂} := by
      ext q
      constructor
      · rintro ⟨hq, (h | ⟨p, hp, e⟩) | ⟨p, hp, e⟩⟩
        · exact .inl (.inl ⟨hq, h⟩)
        · exact .inl (.inr ⟨p, hp, F.injective ((hFH₁ p).trans e)⟩)
        · exact .inr ⟨p, hp, F.injective ((hFH₂ p).trans e)⟩
      · rintro ((⟨hq, h⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
        · exact ⟨hq, .inl (.inl h)⟩
        · exact ⟨(deep₁ p hp.1).1, .inl (.inr ⟨p, hp, (hFH₁ p).symm⟩)⟩
        · exact ⟨(deep₂ p hp.1).1, .inr ⟨p, hp, (hFH₂ p).symm⟩⟩
    have eπ : (fun x => F.symm (tensorPlace (fun x => ι₁ (F₁.symm (π₁ x)))
        (fun x => ι₂ (F₂.symm (π₂ x))) x)) =
        tensorPlace (fun x => H₁ (F₁.symm (π₁ x))) fun x => H₂ (F₂.symm (π₂ x)) :=
      funext fun z => by
        rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
        · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]; rfl
        · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]; rfl
    rw [hX]
    exact (congrArg (IsNormal _ δ σ _ _) eπ).mpr hfill
  · obtain ⟨hq', hqd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1
      (mem_cubeBoundary_iff_mem_cubeFrontier.1 hq))
    exact (e (hn.mem_of_depth q hq' (hqd.trans_le (by linarith))).2).trans (hg.boundary hq)

end DefectTQFT

end

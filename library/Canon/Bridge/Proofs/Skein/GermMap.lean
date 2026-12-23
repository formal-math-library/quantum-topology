/-
Germs of bands along images and unions of framed links given by curves and vector fields.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Skein.StackIsotopy

/-!
# Germs along images and unions

A germ of bands along a framed link that is given by curves with vector fields is carried by an
immersion to a germ along the image link, and germs along two disjoint links together form a germ
along their union.

## Main results

* `Skein.OtherBridge.IsGermOf.map`: the image of a germ is a germ along the image.
* `Skein.OtherBridge.IsGermOf.union`: germs along disjoint links form a germ along the union.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A germ along a link, followed by an injective immersion into a manifold without boundary, is
a germ along the image link. -/
theorem IsGermOf.map [BoundarylessManifold J N] {L : Canon.FramedLink I M}
    {b : Fin L.numComponents → ℝ × ℝ → M} (hb : IsGermOf L b) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) :
    IsGermOf (L.map hf hinj himm) fun i => f ∘ b i := by
  obtain ⟨⟨hsm, hper, hd, hcore, -⟩, htan⟩ := hb
  refine ⟨⟨fun i => hf.comp (hsm i), fun i s t => congrArg f (hper i s t), fun i s => ?_,
    fun i j s s' h => hcore i j s s' (hinj h), fun i s => BoundarylessManifold.isInteriorPoint⟩,
    fun i t => ?_⟩
  · rw [mfderiv_comp (s, (0 : ℝ)) (hf.mdifferentiableAt (by simp))
      ((hsm i).mdifferentiableAt (by simp))]
    exact (himm _).comp (hd i s)
  · show tangentMap 𝓘(ℝ, ℝ × ℝ) J (f ∘ b i) _ = tangentMap I J f (L.band i t)
    rw [tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
      ((hsm i).mdifferentiableAt (by simp)), htan i t]

/-- Germs along two disjoint links form a germ along their union. -/
theorem IsGermOf.union {L₁ L₂ : Canon.FramedLink I M} {b₁ : Fin L₁.numComponents → ℝ × ℝ → M}
    {b₂ : Fin L₂.numComponents → ℝ × ℝ → M} (h₁ : IsGermOf L₁ b₁) (h₂ : IsGermOf L₂ b₂)
    (h : Disjoint L₁.image L₂.image) :
    IsGermOf (L₁.union L₂ h) (Fin.append b₁ b₂) := by
  have hne : ∀ i j s t, b₁ i (s, 0) ≠ b₂ j (t, 0) := by
    intro i j s t he
    rw [h₁.core, h₂.core] at he
    simp only [Canon.FramedLink.curve] at he
    exact h.notMem_of_mem_left (L₁.proj_band_mem_image i s) (he ▸ L₂.proj_band_mem_image j t)
  refine ⟨⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' he => ?_, fun i s => ?_⟩,
    fun i t => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h₁.1.1 i
    | right i => simpa using h₂.1.1 i
  · induction i using Fin.addCases with
    | left i => simpa using h₁.1.2.1 i s t
    | right i => simpa using h₂.1.2.1 i s t
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact h₁.1.2.2.1 i s
    | right i =>
      rw [Fin.append_right]
      exact h₂.1.2.2.1 i s
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at he
        exact ⟨congrArg _ (h₁.1.2.2.2.1 i j s s' he).1, (h₁.1.2.2.2.1 i j s s' he).2⟩
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at he
        exact absurd he (hne i j s s')
    | right i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at he
        exact absurd he.symm (hne j i s' s)
      | right j =>
        simp only [Fin.append_right] at he
        exact ⟨congrArg _ (h₂.1.2.2.2.1 i j s s' he).1, (h₂.1.2.2.2.1 i j s s' he).2⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact h₁.1.2.2.2.2 i s
    | right i =>
      rw [Fin.append_right]
      exact h₂.1.2.2.2.2 i s
  · show _ = Fin.append L₁.band L₂.band i t
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.append_left]
      exact h₁.2 i t
    | right i =>
      rw [Fin.append_right, Fin.append_right]
      exact h₂.2 i t

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- Thinning commutes with putting two families together. -/
theorem thinBand_append {n n' : ℕ} (w : ℝ) (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M) :
    thinBand w (Fin.append b b') = Fin.append (thinBand w b) (thinBand w b') := by
  funext i p
  induction i using Fin.addCases <;> simp [thinBand]

end Skein.OtherBridge

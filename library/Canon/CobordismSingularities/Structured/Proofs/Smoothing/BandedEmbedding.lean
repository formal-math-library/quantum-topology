import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedImage

/-!
# Embeddings of banded families

The members of a banded family of strata are moved into other coordinates of strata by maps smooth
along the fibres, injective and immersive on them, which respect supports, signs and reflections
and, within a width, commute with the moves of the radial coordinates and with the projections to
the deeper strata.

## Main definitions

* `CobordismSingularities.StrataSmoothing.StrataCoords.IsBandedEmbedding`: such maps.
* `CobordismSingularities.StrataSmoothing.embImage ι S`: the images.

## Main results

* `StrataCoords.IsBandedEmbedding.isBanded_embImage`: the images form a banded family.
-/

open Set Canon.Bordism
open scoped ContDiff

namespace CobordismSingularities.StrataSmoothing

variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace P] {k : ℕ}

/-- The images of a family under maps of its members. -/
def embImage (ι : Fin (k + 1) → E × P → F) (S : Fin (k + 1) → Set (E × P)) (j : Fin (k + 1)) :
    Set (F × P) :=
  (fun q ↦ (ι j q, q.2)) '' S j

namespace StrataCoords

variable [FiniteDimensional ℝ E]

/-- The maps `ι` embed the family `S` over `D` compatibly with the bands of width `w`. -/
structure IsBandedEmbedding (B : StrataCoords E k) (B' : StrataCoords F k)
    (S : Fin (k + 1) → Set (E × P)) (D : Set P) (w : P → ℝ) (ι : Fin (k + 1) → E × P → F) :
    Prop where
  continuous_width : ContinuousOn w D
  width_pos : ∀ s ∈ D, 0 < w s
  smooth : ∀ j, IsSmoothAlongFibres (ι j) (Prod.snd ⁻¹' D)
  injOn : ∀ j, ∀ s ∈ D, InjOn (fun e ↦ ι j (e, s)) {e | (e, s) ∈ S j}
  immersive : ∀ j, ∀ q ∈ S j, InjOn (fibreDeriv (ι j) q) (StrataCoords.tangent (S j) q)
  support : ∀ j, ∀ q ∈ S j, B'.proj j (ι j q) = ι j q
  flip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    ι j (B.flip i q.1, q.2) = B'.flip i (ι j q)
  sign : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    0 ≤ B.radial i q.1 → 0 ≤ B'.radial i (ι j q)
  outside : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    w q.2 ≤ |B.radial i q.1| → w q.2 ≤ |B'.radial i (ι j q)|
  slide : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q.2 → ∀ a : ℝ, |a| < w q.2 →
      ι j (B.slide i a q.1, q.2) = B'.slide i a (ι j q)
  proj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q.2 → ι i.succ (B.proj i.succ q.1, q.2) = B'.proj i.succ (ι j q)

/-- The images of a banded embedding, of width at most that of the family, are banded. -/
theorem IsBandedEmbedding.isBanded_embImage [FiniteDimensional ℝ F] [T2Space P]
    [LocallyCompactSpace P] {B : StrataCoords E k} {B' : StrataCoords F k}
    {S : Fin (k + 1) → Set (E × P)} {D : Set P} {ε w : P → ℝ} {d : Fin (k + 1) → ℕ}
    {ι : Fin (k + 1) → E × P → F} (h : B.IsBandedEmbedding B' S D w ι) (hS : B.IsBanded d S D ε)
    (hw : ∀ s ∈ D, w s ≤ ε s) : B'.IsBanded d (embImage ι S) D w := by
  have hb : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
      |B'.radial i (ι j q)| < w q.2 → |B.radial i q.1| < w q.2 := fun i j hij q hq hr ↦
    lt_of_not_ge fun hge ↦ hr.not_ge (h.outside i j hij q hq hge)
  -- the family seen with the width of the embedding
  have hS' : B.IsBanded d S D w :=
    { hS with
      continuous_width := h.continuous_width
      width_pos := h.width_pos
      proj_mem := fun i j hij q hq hr ↦ hS.proj_mem i j hij q hq
        (hr.trans_le (hw _ (hS.dom j q hq)))
      slide_mem := fun i j hij q hq hr a ha ↦ hS.slide_mem i j hij q hq
        (hr.trans_le (hw _ (hS.dom j q hq))) a (ha.trans_le (hw _ (hS.dom j q hq)))
      submersive := fun i j hij q hq hr ↦
        hS.submersive i j hij q hq (hr.trans_le (hw _ (hS.dom j q hq))) }
  exact hS'.image h.continuous_width h.width_pos h.smooth
    (fun j q hq q' hq' he ↦ by
      obtain ⟨e, s⟩ := q
      obtain ⟨e', s'⟩ := q'
      obtain ⟨he₁, rfl⟩ := Prod.mk.inj he
      exact Prod.ext (h.injOn j s (hS.dom j _ hq) hq hq' he₁) rfl)
    h.immersive h.support h.flip hb h.proj
    fun i j hij q hq hr a ha ↦ ⟨ha, h.slide i j hij q hq hr a ha⟩

end StrataCoords

end CobordismSingularities.StrataSmoothing

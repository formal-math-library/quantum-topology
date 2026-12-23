/-
Smoothed barycentric coordinates along smooth maps.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedBordism

/-!
# Smoothed coordinates along smooth maps

Let a smooth map carry the barycentric coordinates of one triangulation to those of another, up to a
renumbering of the vertices. Then it carries smoothed coordinates to smoothed coordinates, on closed
manifolds and on bordisms whose collars correspond near the ends.

## Main results

* `TriangulationB.IsSmoothed.comap`, `DefectTQFT.BordismTriangulation.IsSmoothed.comap`
-/

open Function
open DefectTQFT (coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {T : TriangulationB M} {T' : TriangulationB N} {ε : ℝ}
  {l : M → Fin T.numVertices → ℝ} {g : N → M} {σ : Fin T.numVertices ≃ Fin T'.numVertices}

/-- Smoothed coordinates at a point stay smoothed along a map under which the barycentric
coordinates correspond. -/
theorem IsSmoothedAt.comap {x : N} (h : T.IsSmoothedAt ε l (g x))
    (hσ : ∀ y v, coordinates T' y (σ v) = coordinates T (g y) v) :
    T'.IsSmoothedAt ε (fun y => l (g y) ∘ σ.symm) x where
  norm_sub_lt := by
    refine (pi_norm_lt_iff ((norm_nonneg _).trans_lt h.norm_sub_lt)).2 fun v => ?_
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [Pi.sub_apply, hσ, comp_apply, σ.symm_apply_apply]
    exact (norm_le_pi_norm (l (g x) - coordinates T (g x)) v).trans_lt h.norm_sub_lt
  deriv_pos c hc hc0 hcε γ hγ := by
    have h' := h.deriv_pos (c ∘ σ) (fun h0 => hc (σ.surjective.injective_comp_right h0))
      ((Equiv.sum_comp σ c).trans hc0) (fun v hv => (hcε (σ v) hv).trans_eq (hσ x v)) (g ∘ γ)
      (hγ.mono fun a ha => funext fun v => ?_)
    · refine h'.trans_eq (congrArg (deriv · 0) (funext fun a => ?_))
      rw [← Equiv.sum_comp σ]
      simp
    · rw [comp_apply, ← hσ, ha, Pi.add_apply, hσ]
      rfl

/-- Smoothed coordinates stay smoothed along a smooth map under which the barycentric coordinates
correspond. -/
theorem IsSmoothed.comap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' N]
    (h : T.IsSmoothed I ε l) (hg : ContMDiff I' I ∞ g)
    (hσ : ∀ y v, coordinates T' y (σ v) = coordinates T (g y) v) :
    T'.IsSmoothed I' ε fun y => l (g y) ∘ σ.symm where
  contMDiff := contMDiff_pi_space.2 fun v =>
    (contMDiff_pi_space.1 h.contMDiff (σ.symm v)).comp hg
  isSmoothedAt x := (h.isSmoothedAt (g x)).comap hσ

end TriangulationB

namespace DefectTQFT

/-- Extension by zero respects renumbering. -/
theorem extend_comp_symm {α α' β β' : Type*} {f : α → β} {f' : α' → β'} (hf : Injective f)
    (hf' : Injective f') {e : α' ≃ α} {σ : β ≃ β'} (h : ∀ v, f' v = σ (f (e v))) (l : α → ℝ) :
    extend f l 0 ∘ σ.symm = extend f' (l ∘ e) 0 := by
  funext w
  by_cases hw : ∃ v, f' v = w
  · obtain ⟨v, rfl⟩ := hw
    rw [hf'.extend_apply, h, comp_apply, σ.symm_apply_apply, hf.extend_apply]
    rfl
  · rw [extend_apply' _ _ _ hw]
    refine extend_apply' _ _ _ fun ⟨v, hv⟩ => hw ⟨e.symm v, ?_⟩
    rw [h, e.apply_symm_apply, hv, σ.apply_symm_apply]

variable {m : ℕ} {X Y X' Y' : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {W' : BordismB X' Y'} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₁' : OrderedTriangulation X'} {τ₂' : OrderedTriangulation Y'}
  {t : BordismTriangulation W τ₁ τ₂} {t' : BordismTriangulation W' τ₁' τ₂'} {ε : ℝ}
  {l₁ : X.carrier → Fin τ₁.toTriangulation.numVertices → ℝ}
  {l₂ : Y.carrier → Fin τ₂.toTriangulation.numVertices → ℝ}
  {l : W.carrier → Fin t.toTriangulation.numVertices → ℝ}

/-- Smoothed coordinates of a bordism stay smoothed along a smooth map under which the barycentric
coordinates, the vertices of the ends and, near the ends, the collars correspond. -/
theorem BordismTriangulation.IsSmoothed.comap (h : t.IsSmoothed ε l₁ l₂ l)
    {g : W'.carrier → W.carrier} (hg : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ g)
    {σ : Fin t.toTriangulation.numVertices ≃ Fin t'.toTriangulation.numVertices}
    (hσ : ∀ y v, coordinates t'.toTriangulation y (σ v) = coordinates t.toTriangulation (g y) v)
    {φ₁ : X'.carrier → X.carrier} {φ₂ : Y'.carrier → Y.carrier}
    {e₁ : Fin τ₁'.toTriangulation.numVertices ≃ Fin τ₁.toTriangulation.numVertices}
    {e₂ : Fin τ₂'.toTriangulation.numVertices ≃ Fin τ₂.toTriangulation.numVertices}
    (h₁ : ∀ v, t'.inVertex v = σ (t.inVertex (e₁ v)))
    (h₂ : ∀ v, t'.outVertex v = σ (t.outVertex (e₂ v)))
    (hin : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × X'.carrier, p.1.1 0 < δ →
      g (W'.inCollar p) = W.inCollar (p.1, φ₁ p.2))
    (hout : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × Y'.carrier, p.1.1 0 < δ →
      g (W'.outCollar p) = W.outCollar (p.1, φ₂ p.2)) :
    t'.IsSmoothed ε (fun x => l₁ (φ₁ x) ∘ e₁) (fun x => l₂ (φ₂ x) ∘ e₂)
      fun y => l (g y) ∘ σ.symm where
  toIsSmoothed := h.toIsSmoothed.comap hg hσ
  exists_inCollar := by
    obtain ⟨δ, hδ, hin⟩ := hin
    obtain ⟨δ', hδ', h'⟩ := h.exists_inCollar
    refine ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩
    rw [hin p (hp.trans_le (min_le_left _ _)), h' _ (hp.trans_le (min_le_right _ _))]
    exact extend_comp_symm t.strictMono_inVertex.injective t'.strictMono_inVertex.injective h₁ _
  exists_outCollar := by
    obtain ⟨δ, hδ, hout⟩ := hout
    obtain ⟨δ', hδ', h'⟩ := h.exists_outCollar
    refine ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩
    rw [hout p (hp.trans_le (min_le_left _ _)), h' _ (hp.trans_le (min_le_right _ _))]
    exact extend_comp_symm t.strictMono_outVertex.injective t'.strictMono_outVertex.injective h₂ _

end DefectTQFT

/-
Families of thickened discs and spheres crossing each other simply.
-/
import Canon.Manifold.ImmersedSurface
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Discs and spheres crossing simply

In the geometric Casson lemma a finite family of thickened immersed discs and a finite family of
immersed sphere tubes are changed until the crossings between the families are as few as their
intersection numbers allow.  All along, the crossings are transverse and simple: no third point
of either family lies over one of them.  The thickenings of the discs change near the rim only
along the rays of the fibres, so the framed boundaries stay.

## Main definitions

* `DiscEmbedding.IsSphereTube G`: `G` is an immersed sphere tube in the interior.
* `DiscEmbedding.IsRescaledNearRim F F'`: near the rim `F'` is `F` rescaled along rays.
* `DiscEmbedding.HasSimpleCrossings f g`: discs and spheres cross simply and transversely.
* `DiscEmbedding.IsGenericFamilyOn J f s`: a family has only transverse double points on `s`.
* `DiscEmbedding.crossings f g`: the crossings of two families.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- An immersion of the product of the sphere and the plane in the interior of `M`. -/
structure IsSphereTube
    (G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The tube is smooth. -/
  contMDiff : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G
  /-- Its differential is bijective. -/
  bijective_mfderiv : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) G p)
  /-- It lies in the interior. -/
  mem_interior : ∀ p, G p ∈ (𝓡∂ 4).interior M

/-- Near the rim of the disc the map `F'` is `F` precomposed in the fibres with a smooth immersion
of the plane which moves each vector along its ray. -/
def IsRescaledNearRim
    (F F' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M) : Prop :=
  ∃ (δ : ℝ) (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)), 0 < δ ∧ ContDiff ℝ ∞ σ ∧
    (∀ v, Injective (fderiv ℝ σ v)) ∧ (∀ v, ∃ a : ℝ, 0 < a ∧ σ v = a • v) ∧
    ∀ x, 1 - δ ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ v, F' (x, v) = F (x, σ v)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- A thickening is itself rescaled. -/
theorem IsRescaledNearRim.refl
    (F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M) : IsRescaledNearRim F F :=
  ⟨1, id, one_pos, contDiff_id, fun v => by rw [fderiv_id]; exact fun _ _ h => h,
    fun v => ⟨1, one_pos, (one_smul ℝ v).symm⟩, fun _ _ _ _ => rfl⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- Rescalings compose. -/
theorem IsRescaledNearRim.trans
    {F F' F'' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M}
    (h : IsRescaledNearRim F F') (h' : IsRescaledNearRim F' F'') : IsRescaledNearRim F F'' := by
  obtain ⟨δ, σ, hδ, hσ, hσi, hσr, he⟩ := h
  obtain ⟨δ', σ', hδ', hσ', hσi', hσr', he'⟩ := h'
  refine ⟨min δ δ', σ ∘ σ', lt_min hδ hδ', hσ.comp hσ', fun v => ?_, fun v => ?_,
    fun x hx hx1 v => ?_⟩
  · rw [fderiv_comp v (hσ.differentiable (by simp) _) (hσ'.differentiable (by simp) v)]
    exact (hσi _).comp (hσi' v)
  · obtain ⟨a, ha, hav⟩ := hσr' v
    obtain ⟨b, hb, hbv⟩ := hσr (σ' v)
    exact ⟨b * a, mul_pos hb ha, by rw [comp_apply, hbv, hav, smul_smul]⟩
  · rw [he' x (by linarith [min_le_right δ δ']) hx1 v,
      he x (by linarith [min_le_left δ δ']) hx1 (σ' v)]
    rfl

variable {α β : Type*}

/-- The crossings of a family of discs with a family of spheres. -/
def crossings (f : α → EuclideanSpace ℝ (Fin 2) → M)
    (g : β → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) :
    Set ((α × EuclideanSpace ℝ (Fin 2)) × (β × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  {c | c.1.2 ∈ closedBall 0 1 ∧ f c.1.1 c.1.2 = g c.2.1 c.2.2}

/-- The crossings of the two families are finitely many interior points of the discs, transverse,
and each is the image of one point of either family only. -/
structure HasSimpleCrossings (f : α → EuclideanSpace ℝ (Fin 2) → M)
    (g : β → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) : Prop where
  /-- There are finitely many crossings. -/
  finite : (crossings f g).Finite
  /-- They lie inside the discs. -/
  mem_ball : ∀ c ∈ crossings f g, c.1.2 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  /-- They are transverse. -/
  transverse : ∀ c ∈ crossings f g,
    Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (f c.1.1) (g c.2.1) c.1.2 c.2.2)
  /-- No other point of the discs lies over a crossing. -/
  disc_unique : ∀ c ∈ crossings f g, ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    f a x = f c.1.1 c.1.2 → (a, x) = c.1
  /-- No other point of the spheres lies over a crossing. -/
  sphere_unique : ∀ c ∈ crossings f g, ∀ b y, g b y = g c.2.1 c.2.2 → (b, y) = c.2

variable {A : Type*} [TopologicalSpace A] {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] [ChartedSpace HA A]

/-- On `s` the family has only transverse double points: no point of `M` has more than two
preimages, and at two preimages the differentials span. -/
structure IsGenericFamilyOn (J : ModelWithCorners ℝ EA HA) (f : α → A → M) (s : Set A) : Prop where
  /-- There are no triple points. -/
  encard_le : ∀ p, {z : α × A | z.2 ∈ s ∧ f z.1 z.2 = p}.encard ≤ 2
  /-- Double points are transverse. -/
  transverse : ∀ a, ∀ x ∈ s, ∀ a', ∀ x' ∈ s, (a, x) ≠ (a', x') → f a x = f a' x' →
    Surjective (Manifold.sumDeriv J J (𝓡∂ 4) (f a) (f a') x x')

omit [TopologicalSpace A] in
/-- Two preimages in a generic family leave no room for a third. -/
theorem eq_or_eq_of_encard_le {f : α → A → M} {s : Set A} {p : M}
    (h : {z : α × A | z.2 ∈ s ∧ f z.1 z.2 = p}.encard ≤ 2) {u v w : α × A}
    (hu : u.2 ∈ s ∧ f u.1 u.2 = p) (hv : v.2 ∈ s ∧ f v.1 v.2 = p)
    (hw : w.2 ∈ s ∧ f w.1 w.2 = p) (huv : u ≠ v) : w = u ∨ w = v := by
  by_contra hne
  push Not at hne
  have hsub : ({u, v, w} : Set (α × A)) ⊆ {z | z.2 ∈ s ∧ f z.1 z.2 = p} := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have h3 : ({u, v, w} : Set (α × A)).encard = 3 :=
    encard_eq_three.2 ⟨u, v, w, huv, hne.1.symm, hne.2.symm, rfl⟩
  have := (encard_le_encard hsub).trans h
  rw [h3] at this
  exact absurd this (by decide)

end DiscEmbedding

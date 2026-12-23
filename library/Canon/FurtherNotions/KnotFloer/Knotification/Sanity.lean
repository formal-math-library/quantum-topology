/-
Tests for the knot of a link.
-/
import Canon.Lemmas.Kirby.BandSumDirection
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.JoinExists
import Canon.Models.FurtherNotions.KnotFloer.UnlinkKnotification
import Canon.FurtherNotions.KnotFloer.Knotification

/-!
# Tests for the knot of a link

* Two components of a link in a closed manifold can be joined, and every link has a knot.
* The unlink with two components gives the unknot in `S² × S¹`.
* A step is a surgery along a framed zero-sphere, and its handle fits one orientation only.
* A knot is its own `κ`, and no step leads from it.
* The knot of a link with two components is reached in one step.
* A link without components has no knot.
-/

namespace FurtherNotions.KnotFloer

open scoped Manifold ContDiff Topology

universe u

section Laws

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Y' : Type u} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] {l : ℕ}
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **A step is a surgery** along a framed zero-sphere. -/
theorem JoinsComponents.exists_isSurgery {L : Knot.Link (𝓡 3) Y (l + 1)} {L' : Knot.Link (𝓡 3) Y' l}
    (h : JoinsComponents o L o' L') :
    ∃ S : Manifold.FramedSphere.Embedding o 0 3, S.IsSurgery o' :=
  let ⟨S, i, B, _, h₁, h₂, h₃, h₄, h₅, _⟩ := h
  ⟨S, i, B, h₁, h₂, h₃, h₄, h₅⟩

/-- **The joined link runs in the direction of the link**: off the belt sphere its velocity goes to
a positive multiple of the velocity of the link. -/
theorem JoinsComponents.Through.exists_mfderiv_eq {L : Knot.Link (𝓡 3) Y (l + 1)}
    {L' : Knot.Link (𝓡 3) Y' l} {S : Manifold.FramedSphere.Embedding o 0 3} {i : Y' → Y}
    {B : Set Y'} (h : JoinsComponents.Through S i B L o' L') {c : Fin l} {s : ℝ} (hs : L' c s ∉ B) :
    ∃ (a : Fin (l + 1)) (t r : ℝ), L a t = i (L' c s) ∧ 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => i (L' c x)) s (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L a) t (1 : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h
  obtain ⟨a, φ, hφ, h⟩ := h c s hs
  have e : (fun x => i (L' c x)) =ᶠ[𝓝 s] L a ∘ φ := h
  refine ⟨a, φ s, deriv φ s, h.self_of_nhds.symm, hφ, ?_⟩
  exact (congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f 1) e.mfderiv_eq).trans
    (Kirby.mfderiv_comp_reparam_apply ((L.contMDiff a).mdifferentiableAt (by simp))
      (differentiableAt_of_deriv_ne_zero hφ.ne').hasDerivAt)

/-- **The handle fits one orientation**: the joined link is not reached by the same handle in the
reversed manifold. -/
theorem JoinsComponents.Through.not_neg {L : Knot.Link (𝓡 3) Y (l + 1)} {L' : Knot.Link (𝓡 3) Y' l}
    {S : Manifold.FramedSphere.Embedding o 0 3} {i : Y' → Y} {B : Set Y'}
    (h : JoinsComponents.Through S i B L o' L') : ¬ JoinsComponents.Through S i B L (-o') L' := by
  rintro ⟨-, -, -, -, h', -⟩
  obtain ⟨-, ⟨g, hg, -, -, rfl, -⟩, -, -, h, -⟩ := h
  have hy : g (EuclideanSpace.single 0 1, ⟨EuclideanSpace.single 0 1, by simp⟩) ∈
      (g '' ({0} ×ˢ Set.univ))ᶜ := by
    rintro ⟨⟨x, v⟩, ⟨rfl, -⟩, hx⟩
    have := congrArg (fun q => q.1 0) (hg (by simp) (by simp) hx)
    simp at this
  obtain ⟨A, hA, hA'⟩ := h _ hy
  obtain ⟨C, hC, hC'⟩ := (h' _ hy).of_neg_left
  obtain rfl : A = C := LinearEquiv.ext fun v => (hA v).trans (hC v).symm
  exact Module.Ray.ne_neg_self _ (hA'.symm.trans hC')

/-- A knot has no two components to join. -/
theorem not_joinsComponents_of_knot (K : Knot.Link (𝓡 3) Y 1) (L' : Knot.Link (𝓡 3) Y' 0) :
    ¬ JoinsComponents o K o' L' := by
  rintro ⟨S, i, B, ⟨a, ha, -⟩, -⟩
  have h := ha (Subsingleton.elim (α := Fin 1) (a ⟨EuclideanSpace.single 0 1, by simp⟩)
    (a ⟨EuclideanSpace.single 0 (-1), by simp⟩))
  have := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
    (x : EuclideanSpace ℝ (Fin 1)) 0) h
  norm_num at this

/-- A link without components has no knot. -/
theorem not_isKnotification_zero (K' : Knot.Link (𝓡 3) Y' 1) (L : Knot.Link (𝓡 3) Y 0) :
    ¬ IsKnotification o' K' o L := fun h => by
  cases h

/-- **A knot is its own** `κ`. -/
theorem isKnotification_knot_iff {o₁ : Manifold.Orientation (𝓡 3) Y} {K K₁ : Knot.Link (𝓡 3) Y 1} :
    IsKnotification o₁ K₁ o K ↔ o₁ = o ∧ K₁ = K := by
  constructor
  · intro h
    cases h with
    | knot => exact ⟨rfl, rfl⟩
    | join h => exact absurd h (not_joinsComponents_of_knot _ _)
  · rintro ⟨rfl, rfl⟩
    exact .knot

/-- **Two components** are joined in one step. -/
theorem isKnotification_two_iff {L : Knot.Link (𝓡 3) Y 2} {K' : Knot.Link (𝓡 3) Y' 1} :
    IsKnotification o' K' o L ↔ JoinsComponents o L o' K' := by
  constructor
  · intro h
    cases h with
    | join h h₁ =>
      cases h₁ with
      | knot => exact h
      | join h => exact absurd h (not_joinsComponents_of_knot _ _)
  · exact fun h => .join h .knot

/-- **Two components can be joined**, for every link in a closed manifold. -/
theorem exists_link_joinsComponents {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {l : ℕ} (L : Knot.Link (𝓡 3) Y (l + 2)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y') (_ : IsManifold (𝓡 3) ∞ Y')
      (o' : Manifold.Orientation (𝓡 3) Y') (L' : Knot.Link (𝓡 3) Y' (l + 1)),
      JoinsComponents o L o' L' :=
  let ⟨Y', h₁, h₂, _, h₃, h₄, o', L', h⟩ := exists_joinsComponents o L
  ⟨Y', h₁, h₂, h₃, h₄, o', L', h⟩

/-- **Two components can be joined in their direction**, for every link in a closed manifold: the
map of the handle carries the velocity of the joined link to positive multiples of that of the
link. -/
theorem exists_link_through {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {l : ℕ} (L : Knot.Link (𝓡 3) Y (l + 2)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y') (_ : IsManifold (𝓡 3) ∞ Y')
      (o' : Manifold.Orientation (𝓡 3) Y') (L' : Knot.Link (𝓡 3) Y' (l + 1))
      (S : Manifold.FramedSphere.Embedding o 0 3) (i : Y' → Y) (B : Set Y'),
      JoinsComponents.Through S i B L o' L' ∧ ∀ c s, L' c s ∉ B →
        ∃ (a : Fin (l + 2)) (t r : ℝ), L a t = i (L' c s) ∧ 0 < r ∧
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => i (L' c x)) s (1 : ℝ) =
            r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L a) t (1 : ℝ) :=
  let ⟨Y', h₁, h₂, _, h₃, h₄, o', L', S, i, B, h⟩ := exists_joinsComponents o L
  ⟨Y', h₁, h₂, h₃, h₄, o', L', S, i, B, h, fun _ _ => h.exists_mfderiv_eq⟩

/-- **Every link has a knot**, in a closed manifold. -/
theorem exists_knot_isKnotification {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {l : ℕ} (L : Knot.Link (𝓡 3) Y (l + 1)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y') (_ : IsManifold (𝓡 3) ∞ Y')
      (o' : Manifold.Orientation (𝓡 3) Y') (K' : Knot.Link (𝓡 3) Y' 1),
      IsKnotification o' K' o L :=
  let ⟨Y', h₁, h₂, _, h₃, h₄, o', K', h⟩ := exists_isKnotification o L
  ⟨Y', h₁, h₂, h₃, h₄, o', K', h⟩

end Laws

section Examples

attribute [local instance] HeegaardFloer.SphereCircleModel.fact_finrank
  HeegaardFloer.SphereCircleModel.chartedSpace HeegaardFloer.SphereCircleModel.isManifold

/-- **The handle of the unlink**: its feet are balls about a point of either component of the unlink
in `S³`, and the unknot in `S² × S¹` is the unlink joined through it. -/
theorem through_unlink : JoinsComponents.Through HandleUnknot.feet HandleUnknot.unroll
    HandleUnknot.belt HandleUnknot.unlink HeegaardFloer.SphereCircleModel.orientation
    HandleUnknot.unknot :=
  HandleUnknot.through

/-- **A handle that fits one orientation** and not the reversed one: that of the unlink. -/
theorem exists_through_not_neg :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y')
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y') (_ : IsManifold (𝓡 3) ∞ Y')
    (o' : Manifold.Orientation (𝓡 3) Y') (L' : Knot.Link (𝓡 3) Y' 1)
    (S : Manifold.FramedSphere.Embedding (Manifold.sphereOrientation 3) 0 3)
    (i : Y' → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (B : Set Y'),
    JoinsComponents.Through S i B L o' L' ∧ ¬ JoinsComponents.Through S i B L (-o') L' :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, through_unlink, through_unlink.not_neg⟩

/-- **The unlink** with two components in `S³` gives the unknot in `S² × S¹`. -/
theorem joinsComponents_unlink : JoinsComponents (Manifold.sphereOrientation 3) HandleUnknot.unlink
    HeegaardFloer.SphereCircleModel.orientation HandleUnknot.unknot :=
  ⟨_, _, _, through_unlink⟩

/-- The unknot in `S² × S¹` is `κ` of the unlink with two components. -/
theorem isKnotification_unlink : IsKnotification HeegaardFloer.SphereCircleModel.orientation
    HandleUnknot.unknot (Manifold.sphereOrientation 3) HandleUnknot.unlink :=
  .join joinsComponents_unlink .knot

end Examples

end FurtherNotions.KnotFloer

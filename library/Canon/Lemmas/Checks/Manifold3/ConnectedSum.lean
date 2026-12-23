/-
A connected sum is two manifolds minus balls, glued along the boundary spheres.
-/
import Canon.Lemmas.Checks.TopManifold.BallGluing
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.Topology.GluedSpace

/-!
# Connected sums as glued spaces

The library covers a connected sum by two punctured manifolds, matched by an inversion.  Other
sources remove an open ball from each manifold and glue along the two boundary spheres.  Every
connected sum in the sense of the library is such a glued space.

## Main results

* `Checks.ConnectedSum.exists_homeomorph_gluedSpace`: a connected sum is the space glued from the
  two manifolds minus open balls.
-/

open EuclideanGeometry Manifold3 Metric Set Topology
open scoped Manifold ContDiff

namespace Checks.ConnectedSum

/-- A local homeomorphism on an open set, injective there, is an open embedding of it. -/
theorem isOpenEmbedding_domRestrict {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
    {f : M → P} {U : Set M} (hU : IsOpen U) (hf : IsLocalHomeomorphOn f U) (hi : InjOn f U) :
    IsOpenEmbedding (U.domRestrict f) := by
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ (injOn_iff_injective.1 hi)
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hf.comp
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn fun x _ => x.2)

/-- The image of a point of the unit sphere does not lie in the image of the open ball. -/
theorem notMem_image_ball {E X : Type*} [NormedAddCommGroup E] {i : E → X}
    (hi : Function.Injective i) (u : sphere (0 : E) 1) : i u ∉ i '' ball 0 1 :=
  fun ⟨_, hx, hxu⟩ => sphere_disjoint_ball.le_bot ⟨u.2, hi hxu ▸ hx⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- A connected sum of two Hausdorff manifolds of positive finite dimension is the space glued from the
first manifold minus an open ball and the second manifold minus an open ball, along the boundary
spheres.  The first ball preserves orientation, the second one reverses it, and both pieces keep
their orientations in the sum. -/
theorem exists_homeomorph_gluedSpace [Nontrivial E] [FiniteDimensional ℝ E] [T2Space M] [T2Space N]
    {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N} {oP : Manifold.Orientation I P}
    (h : IsConnectedSum oM oN oP) :
    ∃ (i₁ : E → M) (i₂ : E → N) (oE : Orientation ℝ E (Fin (Module.finrank ℝ E))),
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₁ ∧ Function.Injective i₁ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₂ ∧ Function.Injective i₂ ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁ ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂ ∧
      ∃ (a : sphere (0 : E) 1 → ↥(i₁ '' ball 0 1)ᶜ) (b : sphere (0 : E) 1 → ↥(i₂ '' ball 0 1)ᶜ)
        (j₁ : M → P) (j₂ : N → P) (e : GluedSpace a b ≃ₜ P),
        (∀ u, (a u : M) = i₁ u) ∧ (∀ u, (b u : N) = i₂ u) ∧
        (∀ m, e (GluedSpace.inl a b m) = j₁ m) ∧ (∀ n, e (GluedSpace.inr a b n) = j₂ n) ∧
        (∀ m ∉ i₁ '' ball 0 1, oM.PreservesAt oP j₁ m) ∧
        ∀ n ∉ i₂ '' ball 0 1, oN.PreservesAt oP j₂ n := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ⟨oE, h5, h5'⟩, h6, h7, h8, h9, h10, h11, h12, h13,
    h14⟩ := isConnectedSum_iff_mapsInto.1 h
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hM : BallGluing.IsMatched i₁ i₂ j₁ j₂ :=
    ⟨h1.isLocalHomeomorph.isOpenEmbedding_of_injective h2,
      h3.isLocalHomeomorph.isOpenEmbedding_of_injective h4,
      isOpenEmbedding_domRestrict isOpen_compl_singleton h6.isLocalHomeomorphOn h7,
      isOpenEmbedding_domRestrict isOpen_compl_singleton h8.isLocalHomeomorphOn h9, h12, h13, h14⟩
  let a (u : sphere (0 : E) 1) : ↥(i₁ '' ball 0 1)ᶜ := ⟨i₁ u, notMem_image_ball h2 u⟩
  let b (u : sphere (0 : E) 1) : ↥(i₂ '' ball 0 1)ᶜ := ⟨i₂ u, notMem_image_ball h4 u⟩
  have hr : BallGluing.Rel i₁ i₂ = GluedSpace.SeamRel a b := by
    ext x y
    constructor
    · rintro ⟨u, hu, _, _⟩
      exact ⟨⟨u, hu⟩, rfl, rfl⟩
    · rintro ⟨u, rfl, rfl⟩
      exact .sphere u.1 u.2 _ _
  have he : ∃ e : Quot (BallGluing.Rel i₁ i₂) ≃ₜ P, (∀ m, e (Quot.mk _ (.inl m)) = j₁ m) ∧
      ∀ n, e (Quot.mk _ (.inr n)) = j₂ n := hM.exists_homeomorph
  rw [hr] at he
  obtain ⟨e, he₁, he₂⟩ := he
  exact ⟨i₁, i₂, oE, h1, h2, h3, h4, h5, h5', a, b, j₁, j₂, e, fun _ => rfl, fun _ => rfl, he₁,
    he₂, fun m hm => h10 m (BallGluing.IsMatched.ne_centre hm),
    fun n hn => h11 n (BallGluing.IsMatched.ne_centre hn)⟩

end Checks.ConnectedSum

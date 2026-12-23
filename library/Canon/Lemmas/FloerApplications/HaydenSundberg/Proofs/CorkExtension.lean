/-
Homeomorphisms outside simply connected pieces without second homology extend across them.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Topology.BallGluing
import Canon.TopManifold.SimplyConnectedFour.Proofs

/-!
# Extension across a simply connected piece

Let two spaces each be the union of a closed set and of a compact simply connected smooth
four-manifold without second homology, bounded by a homology sphere, meeting the closed set in
the boundary alone.  By the theorem of Freedman and Boyer a homeomorphism of the closed sets that
carries boundary to boundary extends to the spaces.  So discs in the ball outside such pieces,
matched by a homeomorphism fixed on the sphere, are matched by a homeomorphism of the whole ball.

## Main results

* `FarFloer.HaydenSundberg.exists_homeomorph_extending`;
* `FarFloer.HaydenSundberg.exists_homeomorph_extending_of_diffeomorph`: no orientations given.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open SimplyConnectedFour.Forms (H₂)

variable {P Q : Type*} [TopologicalSpace P] [T2Space P] [TopologicalSpace Q] [T2Space Q]
  {X Y M N : Type}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [Subsingleton (H₂ X)]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y] [Subsingleton (H₂ Y)]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oY : Manifold.Orientation (𝓡∂ 4) Y}
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {i : M → X} {j : N → Y} {eX : X → P} {eY : Y → Q} {A : Set P} {B : Set Q}

/-- **A homeomorphism outside two simply connected pieces without second homology extends over
them.**  The pieces are bounded by homology spheres, the homeomorphism carries the one boundary
onto the other by an orientation preserving map, and the extension agrees with it. -/
theorem exists_homeomorph_extending {h : M ≃ₜ N}
    (hi : oM.IsBoundary i oX) (hj : oN.IsBoundary j oY)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
    (hh : oM.HomeomorphPreserves oN h)
    (heX : Continuous eX) (heX' : Function.Injective eX)
    (heY : Continuous eY) (heY' : Function.Injective eY)
    (hA : IsClosed A) (hB : IsClosed B)
    (hAX : range eX ∪ A = univ) (hBY : range eY ∪ B = univ)
    (hA' : ∀ x, eX x ∈ A ↔ x ∈ range i) (hB' : ∀ y, eY y ∈ B ↔ y ∈ range j)
    (φ : A ≃ₜ B) (hφ : ∀ m hm, (φ ⟨eX (i m), hm⟩ : Q) = eY (j (h m))) :
    ∃ F : P ≃ₜ Q, (∀ a : A, F a = φ a) ∧ F '' range eX = range eY := by
  obtain ⟨S, hS, -⟩ := SimplyConnectedFour.Forms.exists_unimodular_form_of_homologySphere hj hN
  obtain ⟨⟨R, hR⟩, hiso⟩ :=
    TopManifold.exists_homeomorph_of_simplyConnected_of_isometry_proved.2 X Y M N oX oY oM oN i j
      h hi hj hM hN hh
  obtain ⟨f, hf⟩ := hiso R S hR hS
    { toFun := fun _ => 0
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
    fun x y => by simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  let a := ((heX.isClosedEmbedding heX').isEmbedding).toHomeomorph
  let b := ((heY.isClosedEmbedding heY').isEmbedding).toHomeomorph
  let g : range eX ≃ₜ range eY := a.symm.trans (f.trans b)
  have hg : ∀ x hx, (g ⟨eX x, hx⟩ : Q) = eY (f x) := fun x hx => by
    have : a.symm ⟨eX x, hx⟩ = x := by
      rw [a.symm_apply_eq]
      exact Subtype.ext rfl
    show (b (f (a.symm ⟨eX x, hx⟩)) : Q) = _
    rw [this]
    rfl
  have h₁ : ∀ x : range eX, (x : P) ∈ A ↔ (g x : Q) ∈ B := by
    rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := id hp
    show eX x ∈ A ↔ (g ⟨eX x, hp⟩ : Q) ∈ B
    rw [hg x hp, hA', hB']
    refine ⟨?_, fun ⟨n, hn⟩ => ⟨h.symm n, f.injective ?_⟩⟩
    · rintro ⟨m, rfl⟩
      exact ⟨h m, (hf m).symm⟩
    · rw [hf, h.apply_symm_apply, hn]
  obtain ⟨F, hF₁, hF₂⟩ := exists_homeomorph_of_closedCover (isCompact_range heX).isClosed hA hAX
    (isCompact_range heY).isClosed hB hBY g φ h₁ fun p h1 h2 => by
      obtain ⟨x, rfl⟩ := h1
      obtain ⟨m, rfl⟩ := (hA' x).1 h2
      exact (hg (i m) _).trans ((congrArg eY (hf m)).trans (hφ m h2).symm)
  refine ⟨F, hF₂, Subset.antisymm ?_ fun q hq => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hF₁ ⟨p, hp⟩]
    exact (g _).2
  · exact ⟨g.symm ⟨q, hq⟩, (g.symm _).2, by rw [hF₁, g.apply_symm_apply]⟩

/-- **A homeomorphism outside two simply connected pieces without second homology extends over
them**, if it carries the one homology sphere onto the other by a diffeomorphism; the orientation
of the second piece is then free. -/
theorem exists_homeomorph_extending_of_diffeomorph {h : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N}
    (hi : oM.IsBoundary i oX) (hj : oN.IsBoundary j oY)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
    (heX : Continuous eX) (heX' : Function.Injective eX)
    (heY : Continuous eY) (heY' : Function.Injective eY)
    (hA : IsClosed A) (hB : IsClosed B)
    (hAX : range eX ∪ A = univ) (hBY : range eY ∪ B = univ)
    (hA' : ∀ x, eX x ∈ A ↔ x ∈ range i) (hB' : ∀ y, eY y ∈ B ↔ y ∈ range j)
    (φ : A ≃ₜ B) (hφ : ∀ m hm, (φ ⟨eX (i m), hm⟩ : Q) = eY (j (h m))) :
    ∃ F : P ≃ₜ Q, (∀ a : A, F a = φ a) ∧ F '' range eX = range eY := by
  have : PreconnectedSpace M := hM.2.2.2.2.1.toPreconnectedSpace
  rcases oM.preserves_or_neg_of_diffeomorph oN h with hp | hp
  · exact exists_homeomorph_extending (h := h.toHomeomorph) hi hj hM hN
      (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (h := h.toHomeomorph) (fun x _ => h.mdifferentiable (by simp) x) fun x _ => hp x) heX heX'
      heY heY' hA hB hAX hBY hA' hB' φ hφ
  · exact exists_homeomorph_extending (h := h.toHomeomorph) hi hj.neg hM hN
      (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (h := h.toHomeomorph) (fun x _ => h.mdifferentiable (by simp) x) fun x _ => hp x) heX heX'
      heY heY' hA hB hAX hBY hA' hB' φ hφ

end FarFloer.HaydenSundberg

end

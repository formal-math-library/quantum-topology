/-
Tests for gluing identifications of surgeries.
-/
import Canon.Export.TQFT.SurgeryIdentification
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.Trace
import Canon.Lemmas.Manifold.Orientation.Basic

/-!
# Tests for gluing identifications of surgeries

* A manifold is a result of surgery exactly when it has a gluing identification for a tube with
  the given framings.
* Along the tube of the empty link the identity of the sphere is a gluing identification; a
  constant map is none, and the identity is none for the reversed orientation.
* A gluing identification is injective outside the open tube, its values in the open tube play
  no role, and it makes the manifold compact and connected.
* Every framed link has one.  Along a tube of the great circle with framing `1` or `-1` some map
  identifies the surgered sphere with the sphere, and along a tube with framing `0` none does.
-/

noncomputable section

namespace Export

open scoped Manifold ContDiff
open Metric

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube K} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- A result of surgery is a manifold with a gluing identification for a tube with the framings
of the link, and conversely. -/
theorem isSurgery_iff_exists_isSurgeryIdentification
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Kirby.IsSurgery L M o ↔
      ∃ (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
          IsSurgeryIdentification T o g := by
  constructor
  · rintro ⟨-, T, hT, h, g, h₁, h₂, h₃⟩
    exact ⟨T, g, hT, h, h₁, h₂, h₃⟩
  · rintro ⟨T, g, hT, h, h₁, h₂, h₃⟩
    exact ⟨inferInstance, T, hT, h, g, h₁, h₂, h₃⟩

/-- A gluing identification is injective outside the open tube. -/
theorem injOn_of_isSurgeryIdentification (hg : IsSurgeryIdentification T o g) :
    Set.InjOn g T.openTubeᶜ := by
  obtain ⟨h, h₁, -, -⟩ := hg
  intro x hx y hy e
  have e₀ := h₁ x hx
  rw [e, h₁ y hy] at e₀
  have e' := e₀.symm
  have := Kirby.Trace.ball_injective (Kirby.attachingMap T) e'
  exact Subtype.ext (congrArg Subtype.val this :)

/-- Along the tube of the link without components the identity of the sphere is a gluing
identification. -/
theorem isSurgeryIdentification_id
    {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (T₀ : Knot.Tube K₀) :
    IsSurgeryIdentification T₀ (Manifold.sphereOrientation 3) id := by
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero (Kirby.attachingMap T₀)
  exact ⟨h, fun x _ => hh x, contMDiffOn_id,
    fun x _ => Manifold.Orientation.preservesAt_id _ x⟩

/-- Along the tube of the link without components a constant map is no gluing identification. -/
theorem not_isSurgeryIdentification_const
    {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (T₀ : Knot.Tube K₀)
    (o : Manifold.Orientation (𝓡 3) M) (c : M) :
    ¬ IsSurgeryIdentification T₀ o fun _ => c := fun hg => by
  have hmem : ∀ x, x ∈ T₀.openTubeᶜ := fun x hx => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))).2
    zero_le_one
  have hne : (⟨-x, by simpa using hx⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ ⟨x, hx⟩ := by
    intro e
    have e' : -x = x := congrArg Subtype.val e
    have h0 : x = 0 := by
      have : (2 : ℝ) • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← e']
        exact neg_add_cancel x
      simpa using this
    simp [h0] at hx
  exact hne (injOn_of_isSurgeryIdentification hg (hmem _) (hmem _) rfl)

/-- The identity of the sphere is no gluing identification for the reversed orientation. -/
theorem not_isSurgeryIdentification_id_neg
    {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (T₀ : Knot.Tube K₀) :
    ¬ IsSurgeryIdentification T₀ (-Manifold.sphereOrientation 3) id := fun hg => by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ T₀.closedTube := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))).2
      zero_le_one
    exact ⟨⟨x, hx⟩, fun h => by obtain ⟨i, -⟩ := Set.mem_iUnion.1 h; exact i.elim0⟩
  obtain ⟨h, -, -, hor⟩ := hg
  obtain ⟨A, hA, eA⟩ := hor x hx
  obtain ⟨B, hB, eB⟩ := Manifold.Orientation.preservesAt_id (Manifold.sphereOrientation 3) x
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (eB.symm.trans eA)

/-- The values in the open tube play no role. -/
theorem isSurgeryIdentification_congr (hg : IsSurgeryIdentification T o g)
    {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (he : ∀ x, x ∉ T.openTube → g' x = g x)
    (hcl : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g' T.closedTubeᶜ)
    (hor : ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g' x) :
    IsSurgeryIdentification T o g' := by
  obtain ⟨h, h₁, -, -⟩ := hg
  exact ⟨h, fun x hx => by rw [he x hx]; exact h₁ x hx, hcl, hor⟩

/-- Every framed link of the sphere has a gluing identification for a tube with its framings. -/
theorem exists_isSurgeryIdentification
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o' : Manifold.Orientation (𝓡 3) N) (T : Knot.Tube L.toLink)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        IsSurgeryIdentification T o' g := by
  obtain ⟨N, i₁, i₂, i₃, o', -, hN⟩ := Kirby.exists_isSurgery_of_intFramedLink L
  obtain ⟨T, g, hT, hg⟩ := (isSurgery_iff_exists_isSurgeryIdentification L).1 hN
  exact ⟨N, i₁, i₂, i₃, o', T, g, hT, hg⟩

/-- Along a tube of the great circle with framing `1` or `-1` the surgered sphere is identified
with the sphere. -/
theorem exists_isSurgeryIdentification_greatCircle {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (T : Knot.Tube Knot.SphereTube.greatCircle)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (T.corePair 0).sphereLinkingNumber 0 1 = ε ∧
        IsSurgeryIdentification T (Manifold.sphereOrientation 3) g := by
  obtain ⟨T, g, hT, hg⟩ := (isSurgery_iff_exists_isSurgeryIdentification _).1
    (Kirby.isSurgery_greatCircle hε)
  exact ⟨T, g, hT 0, hg⟩

/-- Along a tube of the great circle with framing `0` no map identifies the surgered sphere with
the sphere, whatever the orientation. -/
theorem not_isSurgeryIdentification_greatCircle_zero (T : Knot.Tube Knot.SphereTube.greatCircle)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = 0)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsSurgeryIdentification T o g := fun hg =>
  Kirby.not_isSurgery_greatCircle_zero_sphere o
    ((isSurgery_iff_exists_isSurgeryIdentification _).2
      ⟨T, g, fun i => by rw [Fin.fin_one_eq_zero i]; exact hT, hg⟩)

/-- A manifold with a gluing identification is compact and connected. -/
theorem compactSpace_of_isSurgeryIdentification (hg : IsSurgeryIdentification T o g) :
    CompactSpace M ∧ ConnectedSpace M :=
  have h : Kirby.IsSurgery ⟨K, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩ M o :=
    (isSurgery_iff_exists_isSurgeryIdentification _).2 ⟨T, g, fun _ => rfl, hg⟩
  ⟨h.compactSpace, h.connectedSpace⟩

end Export

end

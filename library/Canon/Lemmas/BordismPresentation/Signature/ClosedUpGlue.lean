/-
Bounding surfaces of 1-manifolds, and closed-up surfaces as glued surfaces.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.GluingCongr

/-!
# Bounding surfaces and closed-up surfaces

The bounding surface of a closed 1-manifold `Y` has one component for each component of `Y`, with
this component as its boundary.  A surface from `Y₀` to `Y₁` is glued along `Y₀` to the bounding
surface of `Y₀`, and along `Y₁` to that of `Y₁` with the opposite orientation.  Its closed-up
surfaces are the surfaces diffeomorphic to this one.

## Main results

* `BordismB.IsGluing.exists_diffeomorph_comparison`: two gluings of the same bordisms.
* `BordismB.CSig.exists_obj_iff_boundary`: the bounding surfaces.
* `BordismB.CSig.isClosedUpSurface_iff_exists_diffeomorph`: the closed-up surfaces.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- Two gluings of the same bordisms are related by a diffeomorphism that respects orientations, the
inclusions of the pieces and the collars. -/
theorem IsGluing.exists_diffeomorph_comparison {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X X' : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁ W₂ X' j₁' j₂') :
    ∃ φ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier,
      X.orientation.Preserves X'.orientation φ ∧ φ ∘ j₁ = j₁' ∧ φ ∘ j₂ = j₂' ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          φ (X.inCollar p) = X'.inCollar p) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
          φ (X.outCollar p) = X'.outCollar p := by
  obtain ⟨ψ, h₁, h₂⟩ := h.exists_comparison h'
  refine ⟨(h.isLocalDiffeomorph_comparison h' h₁ h₂).diffeomorphOfBijective
    (h.bijective_comparison h' h₁ h₂), h.preserves_comparison h' h₁ h₂, funext h₁, funext h₂, ?_,
      ?_⟩
  · obtain ⟨⟨ε, hε, hc⟩, ε', hε', hc'⟩ := And.intro h.exists_inCollar h'.exists_inCollar
    exact ⟨min ε ε', lt_min hε hε', fun p hp => by
      rw [← hc p (hp.trans_le (min_le_left _ _)), ← hc' p (hp.trans_le (min_le_right _ _))]
      exact h₁ _⟩
  · obtain ⟨⟨ε, hε, hc⟩, ε', hε', hc'⟩ := And.intro h.exists_outCollar h'.exists_outCollar
    exact ⟨min ε ε', lt_min hε hε', fun p hp => by
      rw [← hc p (hp.trans_le (min_le_left _ _)), ← hc' p (hp.trans_le (min_le_right _ _))]
      exact h₂ _⟩

namespace CSig

/-- **The bounding surfaces of the objects over `Y`** are the surfaces with the boundary `Y` each of
whose components has one component of `Y` as its boundary. -/
theorem exists_obj_iff_boundary {Y : ClosedOrientedManifold 1}
    (V : BordismB (ClosedOrientedManifold.empty 1) Y) :
    (∃ (A : Obj) (h : A.manifold = Y), h ▸ A.bounding = V) ↔ ∀ w : V.carrier, ∃ y : Y.carrier,
      connectedComponent w ∩ (𝓡∂ (1 + 1)).boundary V.carrier =
        V.outEnd '' connectedComponent y := by
  have hb : (𝓡∂ (1 + 1)).boundary V.carrier = range V.outEnd := by
    rw [V.boundary_eq]
    ext x
    constructor
    · rintro (⟨p, -, -⟩ | hx)
      · exact isEmptyElim p.2
      · obtain ⟨y, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff V.outCollar x).1 hx
        exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact .inr ((Manifold.mem_image_halfLine_zero_iff V.outCollar _).2 ⟨y, rfl⟩)
  have hi : Injective V.outEnd := fun x y h => congrArg Prod.snd (V.injective_outCollar h)
  constructor
  · rintro ⟨A, rfl, rfl⟩ w
    obtain ⟨y, hy⟩ := A.componentwise.1 w
    refine ⟨y, ?_⟩
    rw [hb, connectedComponent_eq hy]
    ext x
    constructor
    · rintro ⟨hx, z, rfl⟩
      exact ⟨z, A.componentwise.2 _ _ hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨A.bounding.outEnd.continuous.image_connectedComponent_subset y ⟨z, hz, rfl⟩, z, rfl⟩
  · intro h
    refine ⟨⟨Y, V, fun w => ?_, fun x y hxy => ?_⟩, rfl, rfl⟩
    · obtain ⟨y, hy⟩ := h w
      exact ⟨y, (hy.symm.subset ⟨y, mem_connectedComponent, rfl⟩).1⟩
    · obtain ⟨z, hz⟩ := h (V.outEnd x)
      rw [hb] at hz
      obtain ⟨x', hx', ex⟩ := hz.subset ⟨mem_connectedComponent, x, rfl⟩
      obtain ⟨y', hy', ey⟩ := hz.subset ⟨hxy, y, rfl⟩
      rw [← hi ex, ← hi ey, ← connectedComponent_eq hx']
      exact hy'

variable {Y₀ Y₁ : ClosedOrientedManifold 1} {F₀ : BordismB (ClosedOrientedManifold.empty 1) Y₀}
  {S : BordismB Y₀ Y₁} {F₁ : BordismB (ClosedOrientedManifold.empty 1) Y₁}
  {C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
  {iIn : F₀.carrier → C.carrier} {iS : S.carrier → C.carrier}
  {iOut : F₁.reverse.carrier → C.carrier}

/-- **The closed-up surfaces of `S` are the surfaces glued from `F₀`, `S` and `-F₁`**, up to an
orientation preserving diffeomorphism that respects the inclusions of the three pieces. -/
theorem isClosedUpSurface_iff_exists_diffeomorph : IsClosedUpSurface F₀ S F₁ C iIn iS iOut ↔
    ∃ φ : (glue (glue F₀ S) F₁.reverse).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ C.carrier,
      (glue (glue F₀ S) F₁.reverse).orientation.Preserves C.orientation φ ∧
        iIn = φ ∘ glueInl (glue F₀ S) F₁.reverse ∘ glueInl F₀ S ∧
        iS = φ ∘ glueInl (glue F₀ S) F₁.reverse ∘ glueInr F₀ S ∧
        iOut = φ ∘ glueInr (glue F₀ S) F₁.reverse := by
  constructor
  · rintro ⟨G, a₁, a₂, c, h₁, h₂, rfl, rfl⟩
    obtain ⟨ψ, hψ, e₁, e₂, hi, ho⟩ := h₁.exists_diffeomorph_comparison (isGluing_glue F₀ S)
    obtain ⟨φ, hφ, f₁, f₂, -, -⟩ := (isGluing_glue _ _).exists_diffeomorph_comparison
      (h₂.of_equiv_source ψ hψ hi ho (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
        ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩)
    have key : ∀ x, φ (glueInl (glue F₀ S) F₁.reverse (ψ x)) = c x := fun x =>
      (congrFun f₁ _).trans (congrArg c (ψ.symm_apply_apply x))
    exact ⟨φ, hφ, funext fun w => by rw [← e₁]; exact (key _).symm,
      funext fun w => by rw [← e₂]; exact (key _).symm, f₂.symm⟩
  · rintro ⟨φ, hφ, rfl, rfl, rfl⟩
    exact ⟨glue F₀ S, _, _, _, isGluing_glue F₀ S,
      (isGluing_glue (glue F₀ S) F₁.reverse).of_equiv_target φ hφ
        ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩, rfl, rfl⟩

end CSig

end BordismB

end

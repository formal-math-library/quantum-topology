import Canon.Bridge.Proofs.ClarkMorrisonWalker.SphereIsotopy
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Presented

/-!
# Maps of isotopies in the three-sphere from chosen diagrams

A choice, for every link of the three-sphere, of a drawn diagram and an isotopy to its link gives
the maps of Clark, Morrison and Walker's theorem for isotopies of oriented links of the sphere.

## Main results

* `Knot.Link.exists_sphereKh`.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory Metric

namespace Knot.Link

open Canon.ClarkMorrisonWalker Canon.LinkHomology

/-- A family of drawn diagrams with isotopies to their links comes from one over all links of
period one in the sphere. -/
theorem exists_sphereFamily
    (X : (Σ n, Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) → Canon.DrawnDiagram)
    (σ : ∀ Z, Canon.SphereIsotopy Z.2.toSphereLink (X Z).link.toSphereLink) :
    ∃ ρ : ∀ M : Canon.SphereLink,
        Σ D : Canon.DrawnDiagram, Canon.SphereIsotopy M D.link.toSphereLink,
      (fun Z : Σ n, Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n =>
        ρ Z.2.toSphereLink) = fun Z => ⟨X Z, σ Z⟩ :=
  (Equiv.piCongrLeft (fun M : Canon.SphereLink =>
      Σ D : Canon.DrawnDiagram, Canon.SphereIsotopy M D.link.toSphereLink)
    (Equiv.ofBijective _ bijective_toSphereLink)).symm.surjective fun Z => ⟨X Z, σ Z⟩

/-- The maps of isotopies of links of the sphere: they do not see isotopies of isotopies, respect
rests and composites, are isomorphisms of degree zero, and take the value of every track in space
that agrees with the isotopy; and every isotopy has a presentation. -/
theorem exists_sphereKh
    (X : (Σ n, Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) → Canon.DrawnDiagram)
    (σ : ∀ Z, Canon.SphereIsotopy Z.2.toSphereLink (X Z).link.toSphereLink) :
    ∃ Kh : ∀ (n : ℕ) (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        L.Isotopy L' → ((X ⟨n, L⟩).disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶
          (X ⟨n, L'⟩).disorientedKh),
      (∀ n L L' (f f' : L.Isotopy L'), f.IsIsotopic f' → Kh n L L' f = Kh n L L' f') ∧
      (∀ n L, Kh n L L (Isotopy.refl L) = 𝟙 _) ∧
      (∀ n L L' L'' (f : L.Isotopy L') (g : L'.Isotopy L''),
        Kh n L L'' (f.trans g) = Kh n L L' f ≫ Kh n L' L'' g) ∧
      (∀ n L L' (f : L.Isotopy L'), IsIso (Kh n L L' f) ∧ IsHomogeneousClass (Kh n L L' f) 0) ∧
      (∀ n L L' (f : L.Isotopy L') (T : Canon.LinkCobordism (X ⟨n, L⟩).link (X ⟨n, L'⟩).link)
          (g : Canon.SphereIsotopy _ _) Φ, T.IsTrackOf g →
        ((σ ⟨n, L⟩).trans g).IsIsotopic (f.toSphereIsotopy.trans (σ ⟨n, L'⟩)) →
          T.IsDisorientedValue (X ⟨n, L⟩).drawing (X ⟨n, L'⟩).drawing Φ → Kh n L L' f = Φ) ∧
      ∀ n L L' (f : L.Isotopy L'),
        ∃ T, IsSpherePresentation (σ ⟨n, L⟩) (σ ⟨n, L'⟩) f.toSphereIsotopy T := by
  suffices key : ∀ F : ∀ Z : Σ n, Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      Σ D : Canon.DrawnDiagram, Canon.SphereIsotopy Z.2.toSphereLink D.link.toSphereLink,
      (∃ ρ : ∀ M : Canon.SphereLink,
          Σ D : Canon.DrawnDiagram, Canon.SphereIsotopy M D.link.toSphereLink,
        (fun Z : Σ n, Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n =>
          ρ Z.2.toSphereLink) = F) →
      ∃ Kh : ∀ (n : ℕ) (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          L.Isotopy L' → ((F ⟨n, L⟩).1.disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶
            (F ⟨n, L'⟩).1.disorientedKh),
        (∀ n L L' (f f' : L.Isotopy L'), f.IsIsotopic f' → Kh n L L' f = Kh n L L' f') ∧
        (∀ n L, Kh n L L (Isotopy.refl L) = 𝟙 _) ∧
        (∀ n L L' L'' (f : L.Isotopy L') (g : L'.Isotopy L''),
          Kh n L L'' (f.trans g) = Kh n L L' f ≫ Kh n L' L'' g) ∧
        (∀ n L L' (f : L.Isotopy L'), IsIso (Kh n L L' f) ∧ IsHomogeneousClass (Kh n L L' f) 0) ∧
        (∀ n L L' (f : L.Isotopy L')
            (T : Canon.LinkCobordism (F ⟨n, L⟩).1.link (F ⟨n, L'⟩).1.link)
            (g : Canon.SphereIsotopy _ _) Φ, T.IsTrackOf g →
          ((F ⟨n, L⟩).2.trans g).IsIsotopic (f.toSphereIsotopy.trans (F ⟨n, L'⟩).2) →
            T.IsDisorientedValue (F ⟨n, L⟩).1.drawing (F ⟨n, L'⟩).1.drawing Φ →
              Kh n L L' f = Φ) ∧
        ∀ n L L' (f : L.Isotopy L'),
          ∃ T, IsSpherePresentation (F ⟨n, L⟩).2 (F ⟨n, L'⟩).2 f.toSphereIsotopy T from
    key (fun Z => ⟨X Z, σ Z⟩) (exists_sphereFamily X σ)
  rintro _ ⟨ρ, rfl⟩
  obtain ⟨hex, Kh, ⟨hiso, hid, hcomp, hdeg, hval⟩, -⟩ :=
    disorientedKhovanov_functorial_proved.2.2.2.1 (fun M => (ρ M).1) fun M => (ρ M).2
  exact ⟨fun n L L' f => Kh _ _ f.toSphereIsotopy,
    fun n L L' f f' h => hiso _ _ _ _ (Isotopy.isIsotopic_toSphereIsotopy h),
    fun n L => (hiso _ _ _ _ Isotopy.toSphereIsotopy_refl).trans (hid _),
    fun n L L' L'' f g => (hiso _ _ _ _ (f.toSphereIsotopy_trans g)).trans (hcomp _ _ _ _ _),
    fun n L L' f => hdeg _ _ _,
    fun n L L' f T g Φ hT h hΦ => (exists_isSpherePresentation_of_isDisorientedValue hT h hΦ).elim
      fun T' hT' => hval _ _ _ T' Φ hT'.1 hT'.2,
    fun n L L' f => hex _ _ _⟩

end Knot.Link

end

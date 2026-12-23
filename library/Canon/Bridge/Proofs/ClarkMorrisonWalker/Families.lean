import Canon.Bridge.Proofs.ClarkMorrisonWalker.LinkCategory
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Presented
import Canon.Bridge.Proofs.Knot.Unoriented

/-!
# Functors on link cobordisms from chosen diagrams

A choice, for every link of period `2π`, of a drawn diagram and a track to its link gives the maps
of Clark, Morrison and Walker's theorem on `Knot.LinkCob`, between complexes up to homotopy.

## Main results

* `Knot.LinkCob.bijective_obj_toPeriodOne`: the two kinds of links correspond.
* `Knot.LinkCob.exists_disorientedKh`: the maps of complexes up to homotopy.
-/

noncomputable section

open scoped Manifold
open CategoryTheory

namespace Knot

namespace LinkCob

open Canon.ClarkMorrisonWalker Canon.LinkHomology

/-- The links of the two periods correspond. -/
theorem bijective_obj_toPeriodOne : Function.Bijective LinkCob.toPeriodOne.obj := by
  refine ⟨Function.LeftInverse.injective (g := fun M => ⟨M.numComponents,
    Link.ofPeriodOne M (Equiv.refl _)⟩) fun Z => ?_,
    fun M => ⟨⟨_, Link.ofPeriodOne M (Equiv.refl _)⟩, Link.toPeriodOne_ofPeriodOne M⟩⟩
  obtain ⟨n, L⟩ := Z
  exact congrArg (Sigma.mk n) L.ofPeriodOne_toPeriodOne

/-- A family of drawn diagrams with tracks to their links comes from one over all links of period
one. -/
theorem exists_family (X : LinkCob → Canon.DrawnDiagram)
    (τ : ∀ Z, Canon.CollaredCobordism (LinkCob.toPeriodOne.obj Z) (X Z).link)
    (hτ : ∀ Z, (τ Z).toLinkCobordism.IsTrack) :
    ∃ σ : ∀ M : Canon.Link,
        {D : Σ D : Canon.DrawnDiagram, Canon.CollaredCobordism M D.link //
          D.2.toLinkCobordism.IsTrack},
      (fun Z => σ (LinkCob.toPeriodOne.obj Z)) = fun Z => ⟨⟨X Z, τ Z⟩, hτ Z⟩ :=
  (Equiv.piCongrLeft (fun M : Canon.Link =>
      {D : Σ D : Canon.DrawnDiagram, Canon.CollaredCobordism M D.link //
        D.2.toLinkCobordism.IsTrack})
    (Equiv.ofBijective _ bijective_obj_toPeriodOne)).symm.surjective
    fun Z => ⟨⟨X Z, τ Z⟩, hτ Z⟩

/-- The maps between the complexes of chosen diagrams: a functor that takes the value of every
cobordism presenting a morphism, of degree the Euler characteristic, and sends tracks to
isomorphisms. -/
theorem exists_disorientedKh (X : LinkCob → Canon.DrawnDiagram)
    (τ : ∀ Z, Canon.CollaredCobordism (LinkCob.toPeriodOne.obj Z) (X Z).link)
    (hτ : ∀ Z, (τ Z).toLinkCobordism.IsTrack) :
    ∃ Kh : ∀ Z W : LinkCob, (Z ⟶ W) →
        ((X Z).disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶ (X W).disorientedKh),
      (∀ Z, Kh Z Z (𝟙 Z) = 𝟙 _) ∧
      (∀ U V W (f : U ⟶ V) (g : V ⟶ W), Kh U W (f ≫ g) = Kh U V f ≫ Kh V W g) ∧
      (∀ Z W f (T : Canon.CollaredCobordism (X Z).link (X W).link) Φ,
        (τ Z).toHom ≫ T.toHom = LinkCob.toPeriodOne.map f ≫ (τ W).toHom →
          T.toLinkCobordism.IsDisorientedValue (X Z).drawing (X W).drawing Φ → Kh Z W f = Φ) ∧
      ∀ (Z W : LinkCob) (S : LinkCobordism Z.2 W.2),
        IsHomogeneousClass (Kh Z W (homMk S))
            (AlgebraicTopology.eulerCharacteristic S.surface) ∧
          (S.toSlab.IsTrack →
            IsIso (Kh Z W (homMk S)) ∧ IsHomogeneousClass (Kh Z W (homMk S)) 0) := by
  suffices key : ∀ F : ∀ Z : LinkCob,
      {D : Σ D : Canon.DrawnDiagram,
          Canon.CollaredCobordism (LinkCob.toPeriodOne.obj Z) D.link //
        D.2.toLinkCobordism.IsTrack},
      (∃ σ : ∀ M : Canon.Link,
        {D : Σ D : Canon.DrawnDiagram, Canon.CollaredCobordism M D.link //
          D.2.toLinkCobordism.IsTrack}, (fun Z => σ (LinkCob.toPeriodOne.obj Z)) = F) →
      ∃ Kh : ∀ Z W : LinkCob, (Z ⟶ W) →
          ((F Z).1.1.disorientedKh (isSquareZero GaussianInt gaussianUnitI _) ⟶
            (F W).1.1.disorientedKh),
        (∀ Z, Kh Z Z (𝟙 Z) = 𝟙 _) ∧
        (∀ U V W (f : U ⟶ V) (g : V ⟶ W), Kh U W (f ≫ g) = Kh U V f ≫ Kh V W g) ∧
        (∀ Z W f (T : Canon.CollaredCobordism (F Z).1.1.link (F W).1.1.link) Φ,
          (F Z).1.2.toHom ≫ T.toHom = LinkCob.toPeriodOne.map f ≫ (F W).1.2.toHom →
            T.toLinkCobordism.IsDisorientedValue (F Z).1.1.drawing (F W).1.1.drawing Φ →
              Kh Z W f = Φ) ∧
        ∀ (Z W : LinkCob) (S : LinkCobordism Z.2 W.2),
          IsHomogeneousClass (Kh Z W (homMk S))
              (AlgebraicTopology.eulerCharacteristic S.surface) ∧
            (S.toSlab.IsTrack →
              IsIso (Kh Z W (homMk S)) ∧ IsHomogeneousClass (Kh Z W (homMk S)) 0) from
    key (fun Z => ⟨⟨X Z, τ Z⟩, hτ Z⟩) (exists_family X τ hτ)
  rintro _ ⟨σ, rfl⟩
  obtain ⟨hex, ⟨Kh, ⟨hid, hcomp, hval, hdeg⟩, -⟩, -⟩ :=
    disorientedKhovanov_functorial_proved.2.2.1
      (fun M => (σ M).1.1) (fun M => (σ M).1.2) fun M => (σ M).2
  refine ⟨fun Z W f => Kh _ _ (LinkCob.toPeriodOne.map f), fun Z => ?_, fun U V W f g => ?_,
    fun Z W f T Φ he h => ?_, fun Z W S => ?_⟩
  · simp only [CategoryTheory.Functor.map_id]
    exact hid _
  · simp only [CategoryTheory.Functor.map_comp]
    exact hcomp _ _ _ _ _
  · obtain ⟨P⟩ := hex _ _ (LinkCob.toPeriodOne.map f)
    exact hval _ _ _ P Φ (P.exists_isMovieClass T he h)
  · rw [← LinkCobordism.eulerCharacteristic_toSlab]
    exact hdeg _ _ S.toCollared

end LinkCob

end Knot

end

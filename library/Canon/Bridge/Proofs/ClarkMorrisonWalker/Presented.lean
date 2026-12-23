import Canon.Bridge.Proofs.ClarkMorrisonWalker.DisorientedValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TrackInverse

/-!
# Presentations and values

A cobordism between chosen drawn links that is a morphism read between them has, as its value,
the class of the movie of every presentation of that morphism.

## Main results

* `Canon.ClarkMorrisonWalker.Presentation.isIsotopicRelBoundary`;
* `Canon.ClarkMorrisonWalker.Presentation.exists_isMovieClass`;
* `Canon.ClarkMorrisonWalker.exists_isSpherePresentation_of_isDisorientedValue`.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

open LinkHomology

variable {L L' : Link} {X Y : DrawnDiagram} {τ : CollaredCobordism L X.link}
  {τ' : CollaredCobordism L' Y.link} {f : L ⟶ L'}

namespace Presentation

/-- The cobordism of a presentation is isotopic to every one that is the morphism read between
the drawn links. -/
theorem isIsotopicRelBoundary (P : Presentation τ τ' f) (T : CollaredCobordism X.link Y.link)
    (h : τ.toHom ≫ T.toHom = f ≫ τ'.toHom) :
    T.toLinkCobordism.IsIsotopicRelBoundary P.cobordism.toLinkCobordism := by
  have := P.isTrack_source.isIso_toHom
  exact LinkCobordism.IsIsotopicRelCollars.isIsotopicRelBoundary
    (Quotient.exact ((cancel_epi τ.toHom).1 (h.trans P.comp_eq.symm)))

/-- The value of such a cobordism is the class of a movie of the presentation. -/
theorem exists_isMovieClass (P : Presentation τ τ' f) (T : CollaredCobordism X.link Y.link)
    (h : τ.toHom ≫ T.toHom = f ≫ τ'.toHom)
    {Φ : LinkCobordism.gaussianKh X.diagram ⟶ LinkCobordism.gaussianKh Y.diagram}
    (hΦ : T.toLinkCobordism.IsDisorientedValue X.drawing Y.drawing Φ) :
    IsMovieClass P.cobordism.toLinkCobordism Φ := by
  obtain ⟨φ, hφ⟩ := disorientedKhovanov_functorial_proved.1 X Y _ P.movie
  exact ⟨P.movie, φ, hφ, hΦ.eq ⟨_, P.movie, φ, P.isIsotopicRelBoundary T h, hφ, rfl⟩⟩

end Presentation

/-- The value of the track of an isotopy in space that agrees in the sphere with an isotopy read
between the drawn links is the class of a movie presenting the isotopy. -/
theorem exists_isSpherePresentation_of_isDisorientedValue {L L' : SphereLink}
    {X Y : DrawnDiagram} {σ : SphereIsotopy L X.link.toSphereLink}
    {σ' : SphereIsotopy L' Y.link.toSphereLink} {f : SphereIsotopy L L'}
    {T : LinkCobordism X.link Y.link}
    {g : SphereIsotopy X.link.toSphereLink Y.link.toSphereLink}
    (hT : T.IsTrackOf g) (h : (σ.trans g).IsIsotopic (f.trans σ'))
    {Φ : LinkCobordism.gaussianKh X.diagram ⟶ LinkCobordism.gaussianKh Y.diagram}
    (hΦ : T.IsDisorientedValue X.drawing Y.drawing Φ) :
    ∃ T', IsSpherePresentation σ σ' f T' ∧ IsMovieClass T' Φ := by
  obtain ⟨T', J, φ, hiso, hφ, rfl⟩ := hΦ
  exact ⟨T', ⟨T, g, hT, h, hiso, ⟨J⟩⟩, J, φ, hφ, rfl⟩

end Canon.ClarkMorrisonWalker

end

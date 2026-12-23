/-
Tracks in the category of links: their inverses, their Euler characteristic and their isotopies.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.IntegralValue
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Bridge.Proofs.LevineZemke.Concordance
import Canon.Lemmas.Knot.Reparametrization

/-!
# Integral values of cobordisms carried along tracks

A cobordism is carried to the links of frames by tracks to them.  Its integral value there depends
only on its class in the category of links, in which the reverse of a track is the inverse of the
track, and for tracks only on the isotopy class of the isotopy in the 3-sphere.

## Main results

* `Knot.LinkCobordism.IsTrack.toHom_reverse_comp`: the reverse of a track undoes it;
* `Knot.LinkCobordism.IsTrack.eulerCharacteristic_carried`: tracks do not change the Euler
  characteristic;
* `Knot.LinkCobordism.exists_isTrackOf_isIsotopic`: tracks of isotopies that are isotopic in the
  3-sphere are so in the slab;
* `ClarkMorrisonWalker.IsIntegralValue.of_isPlanarIsotopy`: a planar isotopy of a frame to
  itself has the identity as value;
* `ClarkMorrisonWalker.IsIntegralValue.eq_of_toHom`,
  `ClarkMorrisonWalker.IsIntegralValue.eq_of_carried`: the integral value of a carried cobordism.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff TensorProduct ContinuousMap

namespace Knot

namespace Link.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {L L' L'' : Link I M n}

/-- An isotopy to a link leads also to every link that is a parametrisation of it in the same
directions. -/
def retarget (f : Isotopy L L') (h : L''.IsReparametrization L') : Isotopy L L'' where
  toFun := f.toFun
  contMDiff' := f.contMDiff'
  start' := f.start'
  finish' := f.finish'
  isReparametrization' := h.trans f.isReparametrization'

/-- A change of the parametrisation of the end keeps isotopies of isotopies. -/
theorem IsIsotopic.retarget {f g : Isotopy L L'} (hfg : f.IsIsotopic g)
    (h : L''.IsReparametrization L') : (f.retarget h).IsIsotopic (g.retarget h) := by
  obtain ⟨F, h0, h1, hF⟩ := hfg
  exact ⟨fun u => (F u).retarget h, by rw [← h0], by rw [← h1], hF⟩

end Link.Isotopy

/-- The associated links of the sphere keep reparametrisations. -/
theorem Link.IsReparametrization.associatedSphereLink {n : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsReparametrization L') :
    L.associatedSphereLink.IsReparametrization L'.associatedSphereLink := by
  obtain ⟨σ, θ, h⟩ := h
  exact ⟨σ, θ, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1, fun t => by
    rw [Link.Isotopy.associatedSphereLink_coe, Link.Isotopy.associatedSphereLink_coe,
      (h i).2.2.2 t]⟩⟩

namespace LinkCobordism

variable {a b c d : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
  {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}
  {D : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) d}

/-- The product is the identity of the category of links. -/
theorem toHom_cylinder (A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a) :
    (cylinder A).toCollared.toHom = 𝟙 A.toPeriodOne :=
  LinkCob.toPeriodOne.map_id ⟨a, A⟩

/-- A track followed by its reverse is the identity of the category of links. -/
theorem IsTrack.toHom_comp_reverse {S : LinkCobordism A B} (h : S.IsTrack) :
    S.toCollared.toHom ≫ S.reverse.toCollared.toHom = 𝟙 _ :=
  (toHom_toCollared_stack S S.reverse).symm.trans
    ((toHom_toCollared_eq h.isotopicB_stack_reverse).symm.trans (toHom_cylinder A))

/-- The reverse of a track undoes it from the other side too. -/
theorem IsTrack.toHom_reverse_comp {S : LinkCobordism A B} (h : S.IsTrack) :
    S.reverse.toCollared.toHom ≫ S.toCollared.toHom = 𝟙 _ := by
  have : IsIso S.toCollared.toHom :=
    Canon.LinkCobordism.IsTrack.isIso_toHom (S := S.toCollared) h.isTrack_toSlab
  rw [← cancel_epi S.toCollared.toHom, ← Category.assoc, h.toHom_comp_reverse, Category.id_comp,
    Category.comp_id]

/-- Tracks before, seen backwards, and after do not change the Euler characteristic. -/
theorem IsTrack.eulerCharacteristic_carried {T₀ : LinkCobordism A C} {T₁ : LinkCobordism B D}
    (h₀ : T₀.IsTrack) (h₁ : T₁.IsTrack) (S : LinkCobordism A B) :
    AlgebraicTopology.eulerCharacteristic (T₀.reverse.stack (S.stack T₁)).surface =
      AlgebraicTopology.eulerCharacteristic S.surface := by
  obtain ⟨_, f₀, h₀⟩ := h₀
  obtain ⟨_, f₁, h₁⟩ := h₁
  obtain ⟨e₁⟩ := S.nonempty_homotopyEquiv_stack_levels f₁.toFun f₁.contDiff_apply
    (fun t _ x => h₁.2 t x)
  obtain ⟨e₂⟩ := (S.stack T₁).reverse.nonempty_homotopyEquiv_stack_levels (S' := T₀) f₀.toFun
    f₀.contDiff_apply (fun t _ x => h₀.2 t x)
  have hrev : (T₀.reverse.stack (S.stack T₁)).reverse.IsotopicB
      ((S.stack T₁).reverse.stack T₀) := by
    simpa only [reverse_reverse] using isotopic_reverse_stack T₀.reverse (S.stack T₁)
  obtain ⟨e₃⟩ := hrev.nonempty_homeomorph_surface
  obtain ⟨e₄⟩ := (S.stack T₁).nonempty_homeomorph_reverse_surface
  obtain ⟨e₅⟩ := (T₀.reverse.stack (S.stack T₁)).nonempty_homeomorph_reverse_surface
  rw [AlgebraicTopology.eulerCharacteristic_eq_other,
    AlgebraicTopology.eulerCharacteristic_eq_other]
  exact (Canon.eulerCharacteristic_eq_of_homotopyEquiv (((e₁.trans e₄.toHomotopyEquiv).trans
    e₂).trans (e₅.trans e₃).symm.toHomotopyEquiv).symm)

/-- Tracks of isotopies that are isotopic in the 3-sphere are, in the slab, tracks of isotopies
that are isotopic in the 3-sphere, between the links at their ends. -/
theorem exists_isTrackOf_isIsotopic {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S T : LinkCobordism A B} {f g : Link.Isotopy L L'} (hS : S.IsTrackOf f) (hT : T.IsTrackOf g)
    (hfg : f.toSphere.IsIsotopic g.toSphere) :
    ∃ s t : Canon.SphereIsotopy A.toPeriodOne.toSphereLink B.toPeriodOne.toSphereLink,
      S.toSlab.IsTrackOf s ∧ T.toSlab.IsTrackOf t ∧ s.IsIsotopic t := by
  obtain ⟨e, he⟩ := hS.1
  obtain ⟨hb, hB⟩ := hS.isReparametrization
  subst hb
  have hend : B.IsReparametrization L' := hB.trans f.isReparametrization'.symm
  have hiso : (f.retarget hend).toSphere.IsIsotopic (g.retarget hend).toSphere :=
    hfg.retarget hend.associatedSphereLink
  let r : ∀ u : Link.Isotopy L B,
      Canon.SphereIsotopy A.toPeriodOne.toSphereLink B.toPeriodOne.toSphereLink := fun u =>
    u.spaceTrackIsotopy.renumber e.symm
      (fun j => funext fun t => congrArg (fun q => (Canon.toSphereThree q).1)
        ((congrArg (fun j => A j (2 * Real.pi * t)) (e.apply_symm_apply j).symm).trans
          (he _ _).symm)) (Equiv.refl _) fun _ => rfl
  have hr : ∀ {U : LinkCobordism A B} {u : Link.Isotopy L B}, U.IsTrackOf u →
      U.toSlab.IsTrackOf (r u) := fun hU => hU.toSlab_of_curve _ e.symm fun _ => rfl
  exact ⟨r _, r _, hr (u := f.retarget hend) ⟨hS.1, hS.2⟩,
    hr (u := g.retarget hend) ⟨hT.1, hT.2⟩,
    ((Link.Isotopy.isIsotopic_toSphereIsotopy hiso).castEnds
      (Link.toSphereLink_associatedSphereLink L)
      (Link.toSphereLink_associatedSphereLink B)).renumber
        (A' := A.toPeriodOne.toSphereLink) e.symm _ (Equiv.refl _) _⟩

end LinkCobordism

end Knot

namespace ClarkMorrisonWalker.IsIntegralValue

open BarNatan (OrientedTangleDiagram)
open Knot (LinkCobordism)

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {S S' : LinkCobordism F.link G.link}
  {g g' : ∀ r, khovanovValue r (recordBracket X so) →ₗ[ℤ] khovanovValue r (recordBracket Y so)}

/-- A planar isotopy from a frame to itself has the identity as integral value. -/
theorem of_isPlanarIsotopy {I : LinkCobordism F.link F.link}
    (h : Knot.IsPlanarIsotopy F F I) : IsIntegralValue so F F I fun _ => LinearMap.id := by
  refine ⟨𝟙 _, h.isDisorientedValue, fun r x => ?_⟩
  refine Eq.trans ?_ (LinearMap.congr_fun LinearMap.baseChange_id _).symm
  exact congrArg _ (read_id_apply r x)

/-- The class of a cobordism in the category of links determines its integral value. -/
theorem eq_of_cls (h : IsIntegralValue so F G S g) (h' : IsIntegralValue so F G S' g')
    (hc : ∀ cls, Canon.ClarkMorrisonWalker.IsMovieFunctor
        (fun X => Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
          Canon.ClarkMorrisonWalker.gaussianUnitI X.diagram) cls →
      Canon.ClarkMorrisonWalker.ForgetsRotationLoops cls →
      cls F.drawnDiagram G.drawnDiagram S.toCollared.toHom =
        cls F.drawnDiagram G.drawnDiagram S'.toCollared.toHom) : g = g' := by
  obtain ⟨cls, hF, hloop⟩ := exists_isMovieFunctor_forgetsRotationLoops
  obtain ⟨Φ, ⟨T, J, φ, hiso, hφ, rfl⟩, hg⟩ := h
  obtain ⟨Φ', ⟨T', J', φ', hiso', hφ', rfl⟩, hg'⟩ := h'
  have e := hF.eq_of_isMovieClass F.drawnDiagram G.drawnDiagram S.toCollared T _ hiso
    ⟨J, φ, hφ, rfl⟩
  have e' := hF.eq_of_isMovieClass F.drawnDiagram G.drawnDiagram S'.toCollared T' _ hiso'
    ⟨J', φ', hφ', rfl⟩
  exact eq (S := S) ⟨_, ⟨T, J, φ, hiso, hφ, rfl⟩, hg⟩
    ⟨_, ⟨T, J, φ, hiso, hφ, rfl⟩, (e.symm.trans ((hc cls hF hloop).trans e')) ▸ hg'⟩

/-- Cobordisms with one class in the category of links have one value. -/
theorem eq_of_toHom (h : IsIntegralValue so F G S g) (h' : IsIntegralValue so F G S' g')
    (e : S.toCollared.toHom = S'.toCollared.toHom) : g = g' :=
  h.eq_of_cls h' fun cls _ _ => congrArg (cls _ _) e

/-- Tracks of isotopies that are isotopic in the 3-sphere, carried by tracks to the links of
frames, have one value. -/
theorem eq_of_carried {a b n : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {P : LinkCobordism A F.link} {Q : LinkCobordism B G.link} (hP : P.IsTrack) (hQ : Q.IsTrack)
    {U V : LinkCobordism A B} {u v : Knot.Link.Isotopy L L'}
    (h : IsIntegralValue so F G (P.reverse.stack (U.stack Q)) g)
    (h' : IsIntegralValue so F G (P.reverse.stack (V.stack Q)) g') (hU : U.IsTrackOf u)
    (hV : V.IsTrackOf v) (huv : u.toSphere.IsIsotopic v.toSphere) : g = g' := by
  obtain ⟨s, t, hs, ht, hst⟩ := Knot.LinkCobordism.exists_isTrackOf_isIsotopic hU hV huv
  obtain ⟨R, ⟨p, hp⟩, -, hR⟩ := Canon.LinkCobordism.IsTrack.exists_inverse
    (S := P.toCollared) hP.isTrack_toSlab
  obtain ⟨q, hq⟩ := hQ.isTrack_toSlab
  have hr : P.reverse.toCollared.toHom = R.toHom := by
    have : IsIso P.toCollared.toHom :=
      Canon.LinkCobordism.IsTrack.isIso_toHom (S := P.toCollared) hP.isTrack_toSlab
    rw [← cancel_mono P.toCollared.toHom, hP.toHom_reverse_comp, hR]
  open Canon.SphereIsotopy in
  have ha := avoidsPole_of_isTrackOf hs
  have hb := Canon.SphereIsotopy.avoidsPole_of_isTrackOf ht
  have hpa := Canon.SphereIsotopy.avoidsPole_of_isTrackOf hp
  have hqa := Canon.SphereIsotopy.avoidsPole_of_isTrackOf hq
  refine h.eq_of_cls h' fun cls hF hloop => ?_
  have key : ∀ {W : LinkCobordism A B} {w : _}, W.toSlab.IsTrackOf w → ∀ hw,
      (P.reverse.stack (W.stack Q)).toCollared.toHom =
        Canon.SphereIsotopy.trackHom (p.trans (w.trans q)) hw := fun {W w} hW hw => by
    rw [Knot.LinkCobordism.toHom_toCollared_stack, Knot.LinkCobordism.toHom_toCollared_stack, hr,
      Canon.SphereIsotopy.toHom_eq_trackHom_of_isTrackOf hp,
      Canon.SphereIsotopy.toHom_eq_trackHom_of_isTrackOf (S := W.toCollared) hW,
      Canon.SphereIsotopy.toHom_eq_trackHom_of_isTrackOf (S := Q.toCollared) hq,
      ← Canon.SphereIsotopy.trackHom_trans, ← Canon.SphereIsotopy.trackHom_trans]
  rw [key hs (hpa.trans (ha.trans hqa)), key ht (hpa.trans (hb.trans hqa))]
  have hu : ∀ {K K' : Canon.SphereLink} (f : Canon.SphereIsotopy K K'), f.StaysIn Set.univ :=
    fun _ _ _ _ => Set.mem_univ _
  exact hF.cls_eq_of_isIsotopic (X := F.drawnDiagram) (Y := G.drawnDiagram) hloop _ _
    (Canon.SphereIsotopy.isIsotopic_iff.2
      (((Canon.SphereIsotopy.isIsotopic_iff.1 hst).congr_right (hu q)).congr_left (hu p)))

end ClarkMorrisonWalker.IsIntegralValue

end

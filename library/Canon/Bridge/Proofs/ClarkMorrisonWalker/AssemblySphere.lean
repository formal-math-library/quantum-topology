/-
The functor on isotopies of links of the 3-sphere from the values of steps.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.AssemblyOne
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SphereFamilies
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SphereRenumber
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SphereStages
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackExists
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.Lemmas.BarNatan.PlaneRecord

/-!
# Functoriality on isotopies in the 3-sphere

The links of the chosen diagrams, read with period one, form a family of drawn diagrams with
isotopies of the sphere to them, and the maps of this family, read between records, are the maps of
isotopies of links of the sphere: they are the values of the movies that present the isotopies, and
every isotopy is presented by the track of an isotopy in space.

## Main results

* `ClarkMorrisonWalker.exists_isSpherePresentedBy`: every isotopy is presented.
* `ClarkMorrisonWalker.exists_sphereFunctor`: the maps of isotopies in the sphere.
-/

noncomputable section

open scoped Manifold
open Metric Set CategoryTheory
open BarNatan (OrientedTangleDiagram Movie MovieStep)

namespace Canon.SphereIsotopy

variable {A A' B B' : SphereLink}

/-- Isotopies that are isotopic between equal ends are isotopic. -/
theorem IsIsotopic.of_castEnds {f g : SphereIsotopy A B} {hA : A = A'} {hB : B = B'}
    (h : (f.castEnds hA hB).IsIsotopic (g.castEnds hA hB)) : f.IsIsotopic g := by
  subst hA hB
  exact h

end Canon.SphereIsotopy

namespace ClarkMorrisonWalker

open Canon (SphereIsotopy)
open Canon.SphereIsotopy (isIsotopic_iff)

variable {n : ℕ} {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The link of a chosen diagram with the code of the diagram drawn on it. -/
abbrev SphereDiagramChoice.drawn (D : SphereDiagramChoice L) : Canon.DrawnDiagram :=
  ⟨D.frame.link.toPeriodOne, D.diagram.toCode.1.toLinkDiagram D.diagram.toCode.2,
    D.frame.toDrawing⟩

/-- The isotopy of a chosen diagram with period one, with the numbering of the frame. -/
abbrev SphereDiagramChoice.spaceIsotopy (D : SphereDiagramChoice L) :
    SphereIsotopy L.toSphereLink D.drawn.link.toSphereLink :=
  D.isotopy.toSpaceIsotopy.renumber (Equiv.refl _) (fun _ => rfl) D.components fun _ => rfl

/-- An isotopy in space that agrees with one in the sphere, numbered as the frames are, does so
between the drawn links. -/
theorem isIsotopic_spaceIsotopy_trans (D : SphereDiagramChoice L) (D' : SphereDiagramChoice L')
    {f : Knot.Link.Isotopy L L'}
    {g : Knot.Link.Isotopy (D.frame.link.sublink D.components.toEmbedding)
      (D'.frame.link.sublink D'.components.toEmbedding)}
    (h : (D.isotopy.trans g.toSphere).IsIsotopic (f.trans D'.isotopy)) :
    (D.spaceIsotopy.trans (g.spaceTrackIsotopy.renumber (A' := D.drawn.link.toSphereLink)
        (B' := D'.drawn.link.toSphereLink) D.components.symm
        (fun j => congrArg D.drawn.link.toSphereLink.curve
          (D.components.apply_symm_apply j).symm) D'.components fun _ => rfl)).IsIsotopic
      (f.toSphereIsotopy.trans D'.spaceIsotopy) :=
  isIsotopic_iff.2 (((isIsotopic_iff.1 (Canon.SphereIsotopy.isIsotopic_renumber_trans
      (B' := D.drawn.link.toSphereLink) (C' := D'.drawn.link.toSphereLink)
      D.isotopy.toSpaceIsotopy g.spaceTrackIsotopy D.components (fun _ => rfl) D'.components
      fun _ => rfl)).trans (isIsotopic_iff.1
        ((Knot.Link.Isotopy.isIsotopic_toSpaceIsotopy h).renumber
          (B' := D'.drawn.link.toSphereLink) (Equiv.refl _) (fun _ => rfl)
          D'.components fun _ => rfl))).trans (isIsotopic_iff.1
      (Canon.SphereIsotopy.isIsotopic_trans_renumber (C' := D'.drawn.link.toSphereLink)
        f.toSphereIsotopy D'.isotopy.toSpaceIsotopy D'.components fun _ => rfl)))

/-- Every isotopy with a presentation between the drawn links of the chosen diagrams is
presented by a movie between the diagrams. -/
theorem exists_isSpherePresentedBy (D : SphereDiagramChoice L) (D' : SphereDiagramChoice L')
    {f : Knot.Link.Isotopy L L'}
    {g₀ : SphereIsotopy D.drawn.link.toSphereLink D'.drawn.link.toSphereLink}
    {T : Canon.LinkCobordism D.drawn.link D'.drawn.link} (hT : T.IsTrackOf g₀)
    (h : (D.spaceIsotopy.trans g₀).IsIsotopic (f.toSphereIsotopy.trans D'.spaceIsotopy)) :
    ∃ m, IsSpherePresentedBy D D' f m := by
  let g₁ : SphereIsotopy (D.frame.link.sublink D.components.toEmbedding).toPeriodOne.toSphereLink
      (D'.frame.link.sublink D'.components.toEmbedding).toPeriodOne.toSphereLink :=
    g₀.renumber D.components (fun _ => rfl) D'.components.symm fun j =>
      congrArg D'.drawn.link.toSphereLink.curve (D'.components.apply_symm_apply j).symm
  obtain ⟨G, hG⟩ := g₁.exists_spaceIsotopy fun i τ hτ t => by
    obtain ⟨M, e, -, hM⟩ := hT τ hτ
    exact ⟨_, hM (D.components i) t⟩
  obtain ⟨S₀, hS₀⟩ := G.exists_isTrackOf
  obtain ⟨S, hS⟩ := Knot.LinkCobordism.exists_carrier_eq_of_renumbered
    (K := D.frame.link) (K' := D'.frame.link) S₀
    D.components (fun _ _ => rfl) D'.components fun _ _ => rfl
  obtain ⟨m, J, hm, hp⟩ :=
    BarNatan.exists_movie_represents D.frame D'.frame
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 D.showsFrame)
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 D'.showsFrame) S
  refine ⟨m, J, S, G, hp, hm, ⟨⟨D.components, fun _ _ => rfl⟩, fun t x => hS ▸ hS₀.2 t x⟩, ?_⟩
  have hu : ∀ {A B : Canon.SphereLink} (k : SphereIsotopy A B), k.StaysIn univ :=
    fun _ _ _ _ => mem_univ _
  have h₁ : (D.isotopy.toSpaceIsotopy.trans G.spaceTrackIsotopy).IsIsotopicIn univ
      (D.isotopy.toSpaceIsotopy.trans g₁) :=
    ((Canon.SphereIsotopy.IsIsotopicIn.of_curve_eq hG (hu _)).trans
      (Canon.SphereIsotopy.isIsotopicIn_middle (hu g₁)).symm).congr_left (hu _)
  have h₂ := isIsotopic_iff.1 (h.renumber (Equiv.refl _) (fun _ => rfl) D'.components.symm
    (B' := (D'.frame.link.sublink D'.components.toEmbedding).toPeriodOne.toSphereLink) fun j =>
      congrArg D'.drawn.link.toSphereLink.curve (D'.components.apply_symm_apply j).symm)
  have h₃ : (D.isotopy.toSpaceIsotopy.trans g₁).IsIsotopicIn univ
      ((D.spaceIsotopy.trans g₀).renumber (Equiv.refl _) (fun _ => rfl) D'.components.symm
        fun j => congrArg D'.drawn.link.toSphereLink.curve
          (D'.components.apply_symm_apply j).symm) := by
    refine Canon.SphereIsotopy.IsIsotopicIn.of_curve_eq ?_ (hu _)
    funext i s t
    simp [g₁, SphereDiagramChoice.spaceIsotopy, Canon.SphereIsotopy.renumber,
      Canon.SphereIsotopy.trans]
    rfl
  have h₄ : ((f.toSphereIsotopy.trans D'.spaceIsotopy).renumber (Equiv.refl _) (fun _ => rfl)
      (B' := (D'.frame.link.sublink D'.components.toEmbedding).toPeriodOne.toSphereLink)
      D'.components.symm fun j => congrArg D'.drawn.link.toSphereLink.curve
        (D'.components.apply_symm_apply j).symm).IsIsotopicIn univ
      (f.toSphereIsotopy.trans D'.isotopy.toSpaceIsotopy) := by
    refine Canon.SphereIsotopy.IsIsotopicIn.of_curve_eq ?_ (hu _)
    funext i s t
    simp [SphereDiagramChoice.spaceIsotopy, Canon.SphereIsotopy.renumber,
      Canon.SphereIsotopy.trans]
  have h₅ := ((h₁.trans h₃).trans h₂).trans h₄
  refine Knot.Link.Isotopy.isIsotopic_of_toSphereIsotopy (isIsotopic_iff.2
    (((isIsotopic_iff.1 (Knot.Link.Isotopy.toSphereIsotopy_trans D.isotopy G.toSphere)).trans
      (isIsotopic_iff.1 (Canon.SphereIsotopy.IsIsotopic.of_castEnds (hA := rfl)
        (hB := Knot.Link.toSphereLink_associatedSphereLink _) ?_))).trans
      (isIsotopic_iff.1 (Knot.Link.Isotopy.toSphereIsotopy_trans f D'.isotopy)).symm))
  rw [Canon.SphereIsotopy.castEnds_trans rfl (Knot.Link.toSphereLink_associatedSphereLink _),
    Canon.SphereIsotopy.castEnds_trans rfl rfl]
  exact isIsotopic_iff.2 h₅


/-- **The maps of isotopies of links of the 3-sphere.**  For any choice of diagrams they do not
see isotopies of isotopies, respect rest and composition, are isomorphisms of degree zero and are
the values of the movies that present the isotopies; and every isotopy is presented. -/
theorem exists_sphereFunctor
    (hread : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y), HasStepReading σ)
    (n : ℕ) :
    let C := fun X => recordComplex GaussianInt gaussianI X
    let s := recordShifts GaussianInt gaussianI
    let K := fun X => (HomotopyCategory.quotient _ _).obj (C X)
    let Lk := Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n
    ∀ D : ∀ L : Lk, SphereDiagramChoice L,
      let X := fun L : Lk => (D L).diagram
      ∃ Kh : ∀ L M : Lk, Knot.Link.Isotopy L M → (K (X L) ⟶ K (X M)),
        (∀ (L M : Lk) f g, Knot.Link.Isotopy.IsIsotopic f g → Kh L M f = Kh L M g) ∧
        (∀ L : Lk, Kh L L (.refl L) = 𝟙 _) ∧
        (∀ (L M N : Lk) f g, Kh L N (f.trans g) = Kh L M f ≫ Kh M N g) ∧
        ∀ (L M : Lk) f,
          (∃ m, IsSpherePresentedBy (D L) (D M) f m) ∧
          (∀ m, IsSpherePresentedBy (D L) (D M) f m → IsMovieValue m (Kh L M f)) ∧
          IsIso (Kh L M f) ∧ IsHomogeneousClass (Kh L M f) (s (X L)) (s (X M)) 0 := by
  intro C s K Lk D X
  obtain ⟨D', rfl⟩ : ∃ D' : ∀ (m : ℕ) (L : Knot.Link (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m), SphereDiagramChoice L, D' n = D :=
    ⟨Function.update (fun m L => Classical.choice (nonempty_sphereDiagramChoice L)) n D,
      Function.update_self ..⟩
  obtain ⟨Kh₀, hiso, hid, hcomp, hdeg₀, hval, hex⟩ := Knot.Link.exists_sphereKh
    (fun Z => (D' Z.1 Z.2).drawn) fun Z => (D' Z.1 Z.2).spaceIsotopy
  let V := stepValues_of_hasStepReading hread
  refine ⟨fun L M f => V.read (Kh₀ n L M f), fun L M f g h => congrArg V.read (hiso n L M f g h),
    fun L => (congrArg V.read (hid n L)).trans (V.read_id _),
    fun L M N f g => (congrArg V.read (hcomp n L M N f g)).trans (V.read_comp _ _),
    fun L M f => ⟨?_, fun m hm => ?_, ?_, ?_⟩⟩
  · obtain ⟨-, T, g₀, hT, h, -, -⟩ := hex n L M f
    exact exists_isSpherePresentedBy (D' n L) (D' n M) hT h
  · obtain ⟨J, S, g, -, hJ, hS, h⟩ := hm
    obtain ⟨hφ, hv⟩ := V.movie m _ J _ S hJ
    refine ⟨hφ, fun φ hmap => ?_⟩
    obtain ⟨Φ, hΦ, e⟩ := hv φ hmap
    rw [e]
    refine congrArg V.read (hval n L M f S.toSlab _ Φ ?_
      (isIsotopic_spaceIsotopy_trans (D' n L) (D' n M) h) hΦ).symm
    exact hS.toSlab_of_curve _ (D' n L).components.symm fun _ => rfl
  · exact @isIso_readClass _ _ _ (hdeg₀ n L M f).1
  · obtain ⟨ψ, hψ, he⟩ := (hdeg₀ n L M f).2
    show IsHomogeneousClass (Diagram.PD.readClass (ω := gaussianI) (Kh₀ n L M f)) _ _ _
    rw [he]
    exact isHomogeneousClass_readClass hψ

end ClarkMorrisonWalker

end

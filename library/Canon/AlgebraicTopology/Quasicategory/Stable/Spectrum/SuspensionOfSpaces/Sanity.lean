import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.CoproductsOnly
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.EquivalenceInvariance
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.FiniteColimitsOnly
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.InitialOnly
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesPoints
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesUniqueness
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SphereUnique
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.TwoPoints
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.TwoSpheres
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Models.FinalPoint.Vertex

/-!
# Tests: the suspension spectrum functor of spaces

* The identity of spaces is the extension of the point along the point, and a constant functor at
  another value is none.
* A sphere spectrum is not initial, so no zero spectrum is one; sphere spectra are isomorphic; the
  homotopy classes of maps out of one are the homotopy classes of points of `Ω^∞`.
* The suspension spectrum functors are the colimit-preserving functors whose value at the point is
  a sphere spectrum; they include every left adjoint of `Ω^∞`, any two of which are naturally
  equivalent, and no constant functor at a zero spectrum or at a sphere spectrum.
* They are exactly the functors naturally equivalent to `Σ^∞`: they send initial spaces to initial
  spectra and agree at every space; preserving initial objects, or all small coproducts, in place
  of all small colimits is not enough, and a right exact functor need not extend its value at the
  point along the point.
* `Σ^∞` is one of them: it sends an empty space to an initial spectrum, the point to a spectrum
  that is not terminal, since the space is unpointed, and whose infinite loop space has two classes
  of points, and two points to the coproduct of two copies of that spectrum in the homotopy
  category, which is no sphere spectrum: the universal arrow of a sphere factors each point
  uniquely. Maps out of `Σ^∞ x` are, up to homotopy, the maps from `x` to `Ω^∞`.
-/

universe u

namespace SSet.SpaceSuspensionSanity

open CategoryTheory Simplicial Opposite

open InfinityFoundations (spectra omegaInfinity)

open FoundationalLemmas.SigmaInfinity

noncomputable section

/-- The vertex `i` of the nerve of `0 < 1`, in the universe of spaces. -/
abbrev finTwoVertex (i : Fin 2) : (nerve (ULift.{u + 1} (Fin 2))) _⦋0⦌ :=
  nerveEquiv.symm ⟨i⟩

/-- In the nerve of a partial order, isomorphic vertices are equal. -/
theorem vertexIso_eq_of_nerve {P : Type (u + 1)} [PartialOrder P] {a b : (nerve P) _⦋0⦌}
    (h : (nerve P).VertexIso a b) : a = b := by
  obtain ⟨e⟩ := h
  let i := nerveFunctorCompHoFunctorIso.{u + 1}.app (Cat.of P)
  have hP : i.hom.toFunctor.obj ((hoFunctor.obj.equiv _).symm a) =
      i.hom.toFunctor.obj ((hoFunctor.obj.equiv _).symm b) :=
    @le_antisymm P _ _ _ (leOfHom (i.hom.toFunctor.map e.hom))
      (leOfHom (i.hom.toFunctor.map e.inv))
  have hi (x) : i.inv.toFunctor.obj (i.hom.toFunctor.obj x) = x :=
    congrArg (fun G => Cat.Hom.toFunctor G |>.obj x) i.hom_inv_id
  exact (hoFunctor.obj.equiv _).symm.injective
    ((hi _).symm.trans ((congrArg _ hP).trans (hi _)))

/-- The identity of spaces preserves colimits and sends the point to the point. -/
theorem isColimitExtensionOfPoint_id :
    IsColimitExtensionOfPoint (𝟙 Spc.{u}) pt.{u} := by
  refine ⟨fun K _ p c hc => ?_, ⟨Iso.refl _⟩⟩
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

/-- The constant functor at `0` is not the extension of `1`: the value at the point counts. -/
theorem not_isColimitExtensionOfPoint_const :
    ¬ IsColimitExtensionOfPoint (const (finTwoVertex.{u} 0) : Spc.{u} ⟶ _)
      (finTwoVertex.{u} 1) := by
  rintro ⟨-, h⟩
  have h01 := vertexIso_eq_of_nerve h
  rw [const_app_vertex] at h01
  exact absurd (congrArg (fun x => (nerveEquiv x).down) h01) (by simp)

/-! ### Sphere spectra -/

/-- A sphere spectrum is not initial: not every spectrum with an arrow from the point is one. -/
theorem not_isSphereSpectrum_of_isHomInitial {S : spectra.{u} _⦋0⦌}
    (hS : IsHomInitial spectra.{u} S) : ¬ IsSphereSpectrum S := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  exact fun ⟨e, he⟩ =>
    not_isUniversalArrow_of_isStronglyInitial
        (InfinityCat.isStronglyInitial_of_isHomInitial hS) e he

/-- The zero spectrum, whose infinite loop space has a point, is no sphere spectrum. -/
theorem exists_point_not_isSphereSpectrum :
    ∃ Z : spectra.{u} _⦋0⦌,
      Nonempty (Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ Z)) ∧
        ¬ IsSphereSpectrum Z :=
  let ⟨Z, hZ, _⟩ := InfinityFoundations.exists_isZeroVertex_spectra.{u}
  ⟨Z, InfinityFoundations.nonempty_edge_point_omegaInfinity Z,
    not_isSphereSpectrum_of_isHomInitial hZ.1⟩

/-- A spectrum isomorphic to a sphere spectrum is one. -/
theorem isSphereSpectrum_of_vertexIso {S T : spectra.{u} _⦋0⦌} (hS : IsSphereSpectrum S)
    (h : VertexIso spectra.{u} T S) : IsSphereSpectrum T := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨e, he⟩ := hS
  obtain ⟨i⟩ := h
  obtain ⟨g, hg⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i.symm
  let u₁ := Truncated.HomotopyCategory.homMk e.toTruncated
  let u₂ := Truncated.HomotopyCategory.homMk (g.map omegaInfinity.{u}).toTruncated
  obtain ⟨e', he'⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := Spc.{u}) (u₁ ≫ u₂)
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2 he'.symm
  exact ⟨e', he.of_isInvertibleEdge g hg s⟩

/-- Any two sphere spectra are isomorphic. -/
theorem vertexIso_of_isSphereSpectrum {S T : spectra.{u} _⦋0⦌} (hS : IsSphereSpectrum S)
    (hT : IsSphereSpectrum T) : VertexIso spectra.{u} S T :=
  let ⟨_, he⟩ := hS
  let ⟨_, he'⟩ := hT
  vertexIso_spectra_of_isUniversalArrow he he'

/-- Homotopy classes of maps from a sphere spectrum to `E` are those of points of `Ω^∞ E`. -/
theorem exists_factorisation_unique_of_isSphereSpectrum {S : spectra.{u} _⦋0⦌}
    (hS : IsSphereSpectrum S) :
    ∃ e : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S),
      ∀ (E : spectra.{u} _⦋0⦌) (f : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ E)),
        ∃ g : Edge S E, Nonempty (Edge.CompStruct e (g.map omegaInfinity.{u}) f) ∧
          ∀ g' : Edge S E, Nonempty (Edge.CompStruct e (g'.map omegaInfinity.{u}) f) →
            Truncated.HomotopyCategory.homMk g'.toTruncated =
              Truncated.HomotopyCategory.homMk g.toTruncated := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨e, he⟩ := hS
  refine ⟨e, fun E f => ?_⟩
  obtain ⟨g, hg⟩ := he.exists_compStruct f
  exact ⟨g, hg, fun g' hg' => he.homotopic hg' hg⟩

/-! ### Suspension spectrum functors -/

/-- The suspension spectrum functors are the colimit-preserving functors whose value at the point
is a sphere spectrum. -/
theorem isSuspensionSpectrumFunctor_iff (F : Spc.{u} ⟶ spectra.{u}) :
    IsSuspensionSpectrumFunctor F ↔
      PreservesSmallColimits.{u} F ∧ IsSphereSpectrum (F.app _ pt.{u}) :=
  ⟨fun ⟨_, hS, hF, h⟩ => ⟨hF, isSphereSpectrum_of_vertexIso hS h⟩,
    fun ⟨hF, hS⟩ => ⟨_, hS, hF, ⟨Iso.refl _⟩⟩⟩

/-- Any two suspension spectrum functors take isomorphic values at the point, and none takes an
initial value there. -/
theorem vertexIso_app_point_of_isSuspensionSpectrumFunctor {F G : Spc.{u} ⟶ spectra.{u}}
    (hF : IsSuspensionSpectrumFunctor F) (hG : IsSuspensionSpectrumFunctor G) :
    VertexIso spectra.{u} (F.app _ pt.{u}) (G.app _ pt.{u}) ∧
      ¬ IsHomInitial spectra.{u} (F.app _ pt.{u}) :=
  have hF' := ((isSuspensionSpectrumFunctor_iff F).1 hF).2
  ⟨vertexIso_of_isSphereSpectrum hF' ((isSuspensionSpectrumFunctor_iff G).1 hG).2,
    fun hi => not_isSphereSpectrum_of_isHomInitial hi hF'⟩

/-- Suspension spectrum functors agree, up to isomorphism, at every space. -/
theorem vertexIso_app_of_isSuspensionSpectrumFunctor {F G : Spc.{u} ⟶ spectra.{u}}
    (hF : IsSuspensionSpectrumFunctor F) (hG : IsSuspensionSpectrumFunctor G)
    (x : Spc.{u} _⦋0⦌) : VertexIso spectra.{u} (F.app _ x) (G.app _ x) := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  exact vertexIso_app_of_vertexIso_point ((isSuspensionSpectrumFunctor_iff F).1 hF).1
    ((isSuspensionSpectrumFunctor_iff G).1 hG).1
    (vertexIso_app_point_of_isSuspensionSpectrumFunctor hF hG).1 x

/-- Every left adjoint of `Ω^∞` is a suspension spectrum functor. -/
theorem isSuspensionSpectrumFunctor_of_isLeftAdjoint {L : Spc.{u} ⟶ spectra.{u}}
    (hL : InfinityCat.IsLeftAdjoint L omegaInfinity.{u}) : IsSuspensionSpectrumFunctor L := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  exact (isSuspensionSpectrumFunctor_iff L).2
    ⟨preservesSmallColimits_of_isLeftAdjoint hL, isSphereSpectrum_app_point hL⟩

/-- Every left adjoint of `Ω^∞` is naturally equivalent to `Σ^∞`: the choice does not matter. -/
theorem areNaturallyEquivalent_suspensionSpectrumOfSpaces {L : Spc.{u} ⟶ spectra.{u}}
    (hL : InfinityCat.IsLeftAdjoint L omegaInfinity.{u}) :
    InfinityCat.AreNaturallyEquivalent L suspensionSpectrumOfSpaces.{u} := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  exact areNaturallyEquivalent_of_isLeftAdjoint hL isLeftAdjoint_suspensionSpectrumOfSpaces

/-- The constant functor at an initial spectrum preserves colimits, but is no suspension spectrum
functor. -/
theorem not_isSuspensionSpectrumFunctor_const_initial {Z : spectra.{u} _⦋0⦌}
    (hZ : IsHomInitial spectra.{u} Z) :
    PreservesSmallColimits.{u} (const Z : Spc.{u} ⟶ spectra.{u}) ∧
      ¬ IsSuspensionSpectrumFunctor (const Z : Spc.{u} ⟶ spectra.{u}) := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  refine ⟨InfinityCat.preservesSmallColimits_const_of_isHomInitial hZ, fun h => ?_⟩
  have h' := ((isSuspensionSpectrumFunctor_iff _).1 h).2
  rw [const_app_vertex] at h'
  exact not_isSphereSpectrum_of_isHomInitial hZ h'

/-- No functor constant at a sphere spectrum is a suspension spectrum functor, though its value at
the point is right. -/
theorem not_isSuspensionSpectrumFunctor_const_sphere {S : spectra.{u} _⦋0⦌}
    (hS : IsSphereSpectrum S) :
    ¬ IsSuspensionSpectrumFunctor (const S : Spc.{u} ⟶ spectra.{u}) := fun h =>
  let ⟨_, he⟩ := hS
  not_preservesSmallColimits_const he ((isSuspensionSpectrumFunctor_iff _).1 h).1

/-- Some functor out of spaces preserves initial objects and has a sphere spectrum as its value at
the point without being a suspension spectrum functor: other colimits count. -/
theorem exists_not_isSuspensionSpectrumFunctor_of_preservesInitial :
    ∃ F : Spc.{u} ⟶ spectra.{u},
      IsSphereSpectrum (F.app _ pt.{u}) ∧ ¬ IsSuspensionSpectrumFunctor F ∧
        ∀ x, IsHomInitial Spc.{u} x → IsHomInitial spectra.{u} (F.app _ x) := by
  obtain ⟨e, he⟩ := isSphereSpectrum_app_point isLeftAdjoint_suspensionSpectrumOfSpaces.{u}
  obtain ⟨F, hi, hp, hF⟩ := exists_preservesInitial_not_preservesSmallColimits he
  exact ⟨F, hp.symm ▸ ⟨e, he⟩, fun h => hF ((isSuspensionSpectrumFunctor_iff F).1 h).1, hi⟩

/-- Some functor out of spaces preserves all small coproducts and has a sphere spectrum as its
value at the point without being a suspension spectrum functor: pushouts count. -/
theorem exists_not_isSuspensionSpectrumFunctor_of_preservesCoproducts :
    ∃ F : Spc.{u} ⟶ spectra.{u},
      IsSphereSpectrum (F.app _ pt.{u}) ∧ ¬ IsSuspensionSpectrumFunctor F ∧
        ∀ S : Type (u + 1), Small.{u} S →
          InfinityCat.PreservesColimitsOfShape (InfinityCat.DiscreteDiagram.sset S) F :=
  let ⟨F, hp, hc, hF⟩ := exists_preservesCoproducts_not_preservesSmallColimits
    isLeftAdjoint_suspensionSpectrumOfSpaces.{u}
  ⟨F, isSphereSpectrum_of_vertexIso
      (isSphereSpectrum_app_point isLeftAdjoint_suspensionSpectrumOfSpaces) hp,
    fun h => hF ((isSuspensionSpectrumFunctor_iff F).1 h).1, hc⟩

/-- A suspension spectrum functor extends its value at the point along the point, and preserving
finite colimits only would not be enough for this. -/
theorem isColimitExtensionOfPoint_and_exists_isRightExact_not :
    (∀ F : Spc.{u} ⟶ spectra.{u}, IsSuspensionSpectrumFunctor F →
        IsColimitExtensionOfPoint F (F.app _ pt.{u})) ∧
      ∃ (C : SSet.{u + 1}) (_ : Quasicategory C) (_ : Quasicategory Spc.{u}) (F : Spc.{u} ⟶ C),
        InfinityCat.IsRightExact F ∧ ¬ IsColimitExtensionOfPoint F (F.app _ pt.{u}) :=
  ⟨fun F hF => ⟨((isSuspensionSpectrumFunctor_iff F).1 hF).1, ⟨Iso.refl _⟩⟩,
    let ⟨C, i, j, F, h, hF⟩ := exists_isRightExact_not_preservesSmallColimits.{u}
    ⟨C, i, j, F, h, fun hx => hF hx.1⟩⟩

/-- A functor naturally equivalent to a suspension spectrum functor is one. -/
theorem isSuspensionSpectrumFunctor_of_areNaturallyEquivalent {F G : Spc.{u} ⟶ spectra.{u}}
    (h : InfinityCat.AreNaturallyEquivalent F G) (hF : IsSuspensionSpectrumFunctor F) :
    IsSuspensionSpectrumFunctor G :=
  FoundationalLemmas.SigmaInfinity.isSuspensionSpectrumFunctor_of_areNaturallyEquivalent hF h

/-- Every suspension spectrum functor sends initial spaces to initial spectra. -/
theorem isHomInitial_app_of_isSuspensionSpectrumFunctor {F : Spc.{u} ⟶ spectra.{u}}
    (hF : IsSuspensionSpectrumFunctor F) {x : Spc.{u} _⦋0⦌} (hx : IsHomInitial Spc.{u} x) :
    IsHomInitial spectra.{u} (F.app _ x) :=
  InfinityCat.isHomInitial_app_of_preservesSmallColimits
    ((isSuspensionSpectrumFunctor_iff F).1 hF).1 hx

/-! ### The suspension spectrum functor -/

/-- `Σ^∞` is a suspension spectrum functor, left adjoint to `Ω^∞`. -/
theorem suspensionSpectrumOfSpaces_spec :
    IsSuspensionSpectrumFunctor suspensionSpectrumOfSpaces.{u} ∧
      InfinityCat.IsLeftAdjoint suspensionSpectrumOfSpaces.{u} omegaInfinity.{u} :=
  ⟨isSuspensionSpectrumFunctor_suspensionSpectrumOfSpaces,
    isLeftAdjoint_suspensionSpectrumOfSpaces⟩

/-- `Σ^∞` of the point is a sphere spectrum, and it is not initial. -/
theorem suspensionSpectrumOfSpaces_point :
    IsSphereSpectrum (suspensionSpectrumOfSpaces.{u}.app _ pt.{u}) ∧
      ¬ IsHomInitial spectra.{u} (suspensionSpectrumOfSpaces.{u}.app _ pt.{u}) :=
  have h := isSphereSpectrum_app_point isLeftAdjoint_suspensionSpectrumOfSpaces.{u}
  ⟨h, fun hi => not_isSphereSpectrum_of_isHomInitial hi h⟩

/-- `Σ^∞` of the point is not terminal: spaces are unpointed and a base point is added. -/
theorem not_isHomTerminal_suspensionSpectrumOfSpaces_point :
    ¬ IsHomTerminal spectra.{u} (suspensionSpectrumOfSpaces.{u}.app _ pt.{u}) := fun h => by
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨Z, hZ, -⟩ := InfinityFoundations.exists_isZeroVertex_spectra.{u}
  exact suspensionSpectrumOfSpaces_point.{u}.2
    (InfinityCat.isZeroVertex_of_isStronglyFinal ⟨Z, hZ⟩
      ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 h)).1

/-- Homotopy classes of maps from `Σ^∞ x` to `E` are those of maps from `x` to `Ω^∞ E`, for every
space `x`. -/
theorem exists_factorisation_unique_suspensionSpectrumOfSpaces (x : Spc.{u} _⦋0⦌) :
    ∃ e : Edge x (omegaInfinity.{u}.app _ (suspensionSpectrumOfSpaces.{u}.app _ x)),
      ∀ (E : spectra.{u} _⦋0⦌) (f : Edge x (omegaInfinity.{u}.app _ E)),
        ∃ g : Edge (suspensionSpectrumOfSpaces.{u}.app _ x) E,
          Nonempty (Edge.CompStruct e (g.map omegaInfinity.{u}) f) ∧
            ∀ g' : Edge (suspensionSpectrumOfSpaces.{u}.app _ x) E,
              Nonempty (Edge.CompStruct e (g'.map omegaInfinity.{u}) f) →
                Truncated.HomotopyCategory.homMk g'.toTruncated =
                  Truncated.HomotopyCategory.homMk g.toTruncated := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨_, _, _, h⟩ := isLeftAdjoint_suspensionSpectrumOfSpaces.{u}
  obtain ⟨e, -, he⟩ := h x
  exact ⟨e, fun E f => (he.exists_compStruct f).elim fun g hg =>
    ⟨g, hg, fun g' hg' => he.homotopic hg' hg⟩⟩

/-- The suspension spectrum functors are exactly the functors naturally equivalent to `Σ^∞`: the
colimit-preserving extension of the sphere spectrum is essentially unique. -/
theorem isSuspensionSpectrumFunctor_iff_areNaturallyEquivalent (F : Spc.{u} ⟶ spectra.{u}) :
    IsSuspensionSpectrumFunctor F ↔
      InfinityCat.AreNaturallyEquivalent suspensionSpectrumOfSpaces.{u} F := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have h := isSuspensionSpectrumFunctor_suspensionSpectrumOfSpaces.{u}
  exact ⟨fun hF => areNaturallyEquivalent_of_vertexIso_point
      isLeftAdjoint_suspensionSpectrumOfSpaces ((isSuspensionSpectrumFunctor_iff F).1 hF).1
      (vertexIso_app_point_of_isSuspensionSpectrumFunctor hF h).1,
    fun e => isSuspensionSpectrumFunctor_of_areNaturallyEquivalent e h⟩

/-- Some spectrum receives two different maps from `Σ^∞` of the point. -/
theorem exists_two_maps_from_suspensionSpectrum_point :
    ∃ (E : spectra.{u} _⦋0⦌) (g g' : Edge (suspensionSpectrumOfSpaces.{u}.app _ pt.{u}) E),
      Truncated.HomotopyCategory.homMk g.toTruncated ≠
        Truncated.HomotopyCategory.homMk g'.toTruncated := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨e, he⟩ := suspensionSpectrumOfSpaces_point.{u}.1
  obtain ⟨E, a, b, hab⟩ := exists_spectrum_two_classes.{u}
  obtain ⟨g, hg⟩ := he.exists_compStruct a
  obtain ⟨g', hg'⟩ := he.exists_compStruct b
  refine ⟨E, g, g', fun hgg => hab (((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1
    hg).symm.trans (Eq.trans ?_ ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 hg')))⟩
  exact congrArg (_ ≫ ·) (congrArg ((hoFunctor.map omegaInfinity.{u}).toFunctor.map) hgg)

/-- `Σ^∞` sends some space, the empty one, to an initial spectrum: it is not constant at the
sphere spectrum. -/
theorem exists_isHomInitial_app :
    ∃ x : Spc.{u} _⦋0⦌, IsHomInitial Spc.{u} x ∧
      IsHomInitial spectra.{u} (suspensionSpectrumOfSpaces.{u}.app _ x) :=
  let ⟨x, hx⟩ := exists_isHomInitial_spaces.{u}
  ⟨x, hx, isHomInitial_app_of_isSuspensionSpectrumFunctor
    isSuspensionSpectrumFunctor_suspensionSpectrumOfSpaces hx⟩

/-- `Ω^∞ Σ^∞` of the point is not connected: it has two different classes of points. -/
theorem exists_two_classes_omegaInfinity_suspensionSpectrum_point :
    ∃ a b : Edge pt.{u} (omegaInfinity.{u}.app _ (suspensionSpectrumOfSpaces.{u}.app _ pt.{u})),
      Truncated.HomotopyCategory.homMk a.toTruncated ≠
        Truncated.HomotopyCategory.homMk b.toTruncated :=
  let ⟨_, he⟩ := suspensionSpectrumOfSpaces_point.{u}.1
  exists_two_classes_of_isUniversalArrow he

/-- `Σ^∞` of two points is the coproduct of two copies of `Σ^∞` of the point in the homotopy
category, with two different inclusions. -/
theorem suspensionSpectrumOfSpaces_twoPoints :
    ∃ i : Fin 2 → Edge pt.{u} InfinityCat.SpacesPoint.twoPoints.{u},
      InfinityCat.homotopyHom ((i 0).map suspensionSpectrumOfSpaces.{u}) ≠
          InfinityCat.homotopyHom ((i 1).map suspensionSpectrumOfSpaces.{u}) ∧
        ∀ (E : spectra.{u} _⦋0⦌)
          (g : Fin 2 → (InfinityCat.homotopyObj (suspensionSpectrumOfSpaces.{u}.app _ pt.{u}) ⟶
            InfinityCat.homotopyObj E)),
          ∃! m : InfinityCat.homotopyObj
              (suspensionSpectrumOfSpaces.{u}.app _ InfinityCat.SpacesPoint.twoPoints.{u}) ⟶
              InfinityCat.homotopyObj E,
            ∀ b, InfinityCat.homotopyHom ((i b).map suspensionSpectrumOfSpaces.{u}) ≫ m = g b :=
  exists_twoPoints_pairs_of_isLeftAdjoint isLeftAdjoint_suspensionSpectrumOfSpaces

/-- `Σ^∞` of two points is no sphere spectrum, though every point of every `Ω^∞ E` factors through
an arrow to it: factorisations have to be unique. -/
theorem not_isSphereSpectrum_suspensionSpectrumOfSpaces_twoPoints :
    ¬ IsSphereSpectrum
      (suspensionSpectrumOfSpaces.{u}.app _ InfinityCat.SpacesPoint.twoPoints.{u}) := fun h =>
  not_vertexIso_app_twoPoints isLeftAdjoint_suspensionSpectrumOfSpaces
    (vertexIso_of_isSphereSpectrum h suspensionSpectrumOfSpaces_point.1)

end

end SSet.SpaceSuspensionSanity

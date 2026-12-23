/-
Tests for the maps of the Clark–Morrison–Walker functor.
-/
import Canon.ClarkMorrisonWalker.KhovanovFunctor
import Canon.ClarkMorrisonWalker.KhovanovHomology.Sanity
import Canon.ClarkMorrisonWalker.Presentation.Sanity

/-!
# Tests for the maps of the Clark–Morrison–Walker functor

The product cobordism goes to identities, which are not zero on the round circle, and the birth
of a circle to a map of degree one; values are
unique for a movie, agree on homology with the class up to homotopy, depend on the cobordism only
up to isotopy and compose; the exchange of two circles is not computed by the idle movie.
-/

namespace ClarkMorrisonWalker.KhovanovFunctorTest

open BarNatan CategoryTheory Knot KhovanovHomologyTest
open scoped Manifold

/-- The Gaussian integers act on the field with two elements. -/
local instance : Algebra GaussianInt (ZMod 2) := gaussianModTwo.toAlgebra

variable {n n' n'' : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
  {L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n''}
  {D : DiagramChoice L} {D' : DiagramChoice L'} {D'' : DiagramChoice L''}
  {S : LinkCobordism L L'} {m : Movie D.diagram D'.diagram}

/-- A movie computes at most one class and one family of maps. -/
theorem isComputedBy_unique {Φ Ψ f g} (h : IsKhovanovFunctor.IsComputedBy D D' S m Φ f)
    (h' : IsKhovanovFunctor.IsComputedBy D D' S m Ψ g) : Φ = Ψ ∧ f = g := by
  exact khovanovHomology_unique h.2 h'.2

/-- **The class is that of a composite**: where each step has one class of maps up to homotopy, as
renumberings, Morse moves and first and second moves have, being the value is being the class of
a composite of chain maps of the steps, whichever is taken. -/
theorem isComputedBy_iff_composite (hm : StepMapSanity.HasOneClassSteps GaussianInt gaussianI m)
    {Φ f} :
    IsKhovanovFunctor.IsComputedBy D D' S m Φ f ↔
      IsPresentedBy D D' S m ∧ (∃ φ, IsMovieMap m φ ∧ (HomotopyCategory.quotient _ _).map φ = Φ) ∧
        ∀ r j x, (f r j x).1 = ((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom x.1 := by
  constructor
  · rintro ⟨hp, -, -, ⟨⟨φ, hφ⟩, hall⟩, hf⟩
    exact ⟨hp, ⟨φ, hφ, hall φ hφ⟩, hf⟩
  · rintro ⟨hp, ⟨φ, hφ, rfl⟩, hf⟩
    refine ⟨hp, rfl, rfl, ⟨⟨φ, hφ⟩, fun ψ hψ => ?_⟩, hf⟩
    exact HomotopyCategory.eq_of_homotopy _ _
      (StepMapSanity.homotopic_of_isMovieMap m hm hψ hφ).some

/-- A movie of one step that is no third move has one class of maps, so the last statement applies
to it. -/
theorem hasOneClassSteps_single {X Y : OrientedTangleDiagram []} (σ : BarNatan.MovieStep X Y)
    (hσ : StepMapSanity.IsNotThird σ) :
    StepMapSanity.HasOneClassSteps GaussianInt gaussianI
      (BarNatan.Movie.snoc (BarNatan.Movie.nil X) σ) :=
  ⟨trivial, fun _ _ h h' => StepMapSanity.homotopic_of_isStepMap σ hσ h h'⟩

/-- The values depend on the cobordism only up to isotopy relative to its boundary. -/
theorem isComputedBy_of_isotopicB {S' : LinkCobordism L L'} {Φ f}
    (h : IsKhovanovFunctor.IsComputedBy D D' S m Φ f) (hS : S.IsotopicB S') :
    IsKhovanovFunctor.IsComputedBy D D' S' m Φ f :=
  ⟨PresentationTest.isPresentedBy_of_isotopicB h.1 hS, h.2⟩

/-- Stacked cobordisms go to composites, with no sign left over, along the joined movie. -/
theorem isComputedBy_stack {S' : LinkCobordism L' L''}
    {m' : Movie D'.diagram D''.diagram} {Φ Ψ f g} (h : IsKhovanovFunctor.IsComputedBy D D' S m Φ f)
    (h' : IsKhovanovFunctor.IsComputedBy D' D'' S' m' Ψ g) :
    ∃ k, IsKhovanovFunctor.IsComputedBy D D'' (S.stack S')
        (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m') (Φ ≫ Ψ) k ∧
      ∀ r j x, (k r j x).1 = (g r _ (f r j x)).1 := by
  obtain ⟨k, hk, e⟩ := khovanovHomology_comp h.2 h'.2
  exact ⟨k, ⟨PresentationTest.isPresentedBy_comp h.1 h'.1, hk⟩, e⟩

/-- Identities: for every chosen diagram the movie without steps presents the product cobordism
and computes the identities, of quantum degree zero. -/
theorem isComputedBy_cylinder (D : DiagramChoice L) {Φ f} :
    IsKhovanovFunctor.IsComputedBy D D (LinkCobordism.cylinder L)
        (BarNatan.Movie.nil D.diagram) Φ f ↔
      Φ = 𝟙 _ ∧ ∀ r j x, (f r j x).1 = x.1 := by
  have hp : IsPresentedBy D D (LinkCobordism.cylinder L) (BarNatan.Movie.nil D.diagram) :=
    ⟨[], LinkCobordism.cylinder D.frame.link, ⟨[], rfl, rfl, by simp⟩,
      (Knot.Movie.represents_nil _ _ _ _).2 ⟨rfl, rfl, LinkCobordism.IsotopicB.refl _⟩,
      (LinkCobordism.isotopic_stack_cylinder D.track).symm.trans
        (LinkCobordism.isotopic_cylinder_stack D.track)⟩
  rw [IsKhovanovFunctor.IsComputedBy, khovanovHomology_nil]
  exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- The left-handed trefoil, with a diagram of three crossings: its product cobordism goes to
the identities. -/
theorem exists_trefoil : ∃ D : DiagramChoice Knot.leftTrefoil, D.diagram.numCrossings = 3 ∧
    IsKhovanovFunctor.IsComputedBy D D (LinkCobordism.cylinder Knot.leftTrefoil)
      (BarNatan.Movie.nil D.diagram) (𝟙 _) (idMaps D.diagram) := by
  obtain ⟨D, -, hD, -⟩ := PresentationTest.exists_choice_trefoil
  refine ⟨D, hD, ?_⟩
  generalize Knot.leftTrefoil = L₀ at D ⊢
  exact (isComputedBy_cylinder D).2 ⟨rfl, idMaps_apply D.diagram⟩

/-- For a chosen diagram of the round circle zero is neither the class nor the map on homology
that the movie without steps computes. -/
theorem exists_not_zero : ∃ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (D : DiagramChoice L),
    ∀ Φ f, IsKhovanovFunctor.IsComputedBy D D (LinkCobordism.cylinder L)
      (BarNatan.Movie.nil D.diagram) Φ f →
      Φ ≠ 0 ∧ f 0 1 ≠ 0 := by
  obtain ⟨F, D, hD, -⟩ := PresentationTest.exists_choice_round
  refine ⟨_, _, D, fun Φ f h => ?_⟩
  obtain ⟨rfl, hf⟩ := (isComputedBy_cylinder D).1 h
  have hcode : D.diagram.toCode = Diagram.Example.unknotOriented false := by
    rw [hD]
    exact KhovanovHomologyTest.code_ext rfl rfl (fun d => d.1.elim0) (fun d => d.1.elim0)
      (fun d => d.1.elim0) (fun _ => rfl) fun _ => rfl
  have hne : disorientedKhovanovHomology D.diagram 0 1 ≠ ⊥ := by
    suffices h : ∀ Y : Σ Q : Diagram.PD, Q.Orientation,
        Y = Diagram.Example.unknotOriented false →
        let C := Y.1.disorientedComplex Y.2 GaussianInt gaussianI
        homologyPart C.1 C.2 0 1 ≠ ⊥ from h _ hcode
    rintro _ rfl
    exact (HomologyTest.homologyPart_unknot false).1
  obtain ⟨x, hx1, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨fun e => hx ?_, fun e => hx ?_⟩
  · have e' := congr(((khHomologyFunctor GaussianInt gaussianI 0).map $e).hom x)
    rw [CategoryTheory.Functor.map_id] at e'
    have : (khFunctor GaussianInt gaussianI 0).PreservesZeroMorphisms := by
      unfold khFunctor khChains
      infer_instance
    have h0 : (khHomologyFunctor GaussianInt gaussianI 0).map ((HomotopyCategory.quotient _ _).map
        (0 : recordComplex GaussianInt gaussianI D.diagram ⟶
          recordComplex GaussianInt gaussianI D.diagram)) = 0 :=
      (khFunctor GaussianInt gaussianI 0).map_zero _ _
    rw [Functor.map_zero] at h0
    exact e'.trans congr(($h0).hom x)
  · exact (hf 0 1 ⟨x, hx1⟩).symm.trans (by rw [e]; rfl)

/-- The birth of a circle has the Euler characteristic one of the disc; it goes to a homogeneous
class of that degree and on homology to maps that raise the quantum degree by one. -/
theorem exists_birth : ∃ (n n' : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n')
    (D : DiagramChoice L) (D' : DiagramChoice L') (S : LinkCobordism L L')
    (m : BarNatan.Movie D.diagram D'.diagram) (Φ : _) (f : _),
    n = 0 ∧ n' = 1 ∧ IsDisorientedKhovanovHomology.degree m.toKnot = 1 ∧ IsKhovanovFunctor.IsComputedBy D D' S m Φ f ∧
      IsHomogeneousClass Φ (recordShifts GaussianInt gaussianI D.diagram)
        (recordShifts GaussianInt gaussianI D'.diagram) 1 := by
  obtain ⟨n, n', L, L', D, D', S, m, hn, hn', -, hp, he⟩ := PresentationTest.isPresentedBy_birth
  rcases D with ⟨X, F, hX, c, i⟩
  rcases D' with ⟨Y, G, hY, c', i'⟩
  cases he
  obtain ⟨Φ, hΦ, hhom⟩ :=
    MovieClassTest.isMovieValue_birth (R := GaussianInt) (ω := gaussianI) true
  have hm : IsDisorientedKhovanovHomology.degree (BarNatan.Movie.snoc
      (BarNatan.Movie.nil MovieSanity.islandEmpty.frame)
      (MovieSanity.birthStep true)).toKnot = 1 := by
    rw [degree_toKnot, BarNatan.Movie.eulerDegree, BarNatan.Movie.eulerDegree]
    rfl
  obtain ⟨f, hf, -⟩ := existsUnique_induced (d := IsDisorientedKhovanovHomology.degree
    (BarNatan.Movie.snoc (BarNatan.Movie.nil MovieSanity.islandEmpty.frame)
      (MovieSanity.birthStep true)).toKnot) (Φ := Φ) (hm.symm ▸ hhom)
  exact ⟨n, n', L, L', ⟨_, F, hX, c, i⟩, ⟨_, G, hY, c', i'⟩, S,
    BarNatan.Movie.snoc (BarNatan.Movie.nil MovieSanity.islandEmpty.frame)
      (MovieSanity.birthStep true), Φ, f, hn, hn', hm, ⟨hp, rfl, rfl, hΦ, hf⟩, hhom⟩

/-- The movie without steps computes values only for the cobordisms that the chosen isotopy carries
to the product: a sphere, for instance, is not among them. -/
theorem isotopicB_of_nil (D : DiagramChoice L) (S : LinkCobordism L L) {Φ f}
    (h : IsKhovanovFunctor.IsComputedBy D D S (BarNatan.Movie.nil D.diagram) Φ f) :
    (S.stack D.track).IsotopicB D.track := by
  obtain ⟨J, T, -, hT, e⟩ := h.1
  obtain ⟨-, hF, hiso⟩ := (Knot.Movie.represents_nil _ _ _ _).1 hT
  exact (e.symm.trans (hiso.stack_right D.track)).trans
    (LinkCobordism.isotopic_stack_cylinder D.track).symm

/-- The functor takes a product cobordism with the movie without steps to identities. -/
theorem isKhovanovFunctor_cylinder {D₀ M Kh kh} (h : IsKhovanovFunctor D₀ M Kh kh) (L : LinkCob)
    (hM : M L L (LinkCobordism.cylinder L.2) = BarNatan.Movie.nil (D₀ L).diagram) :
    Kh L L (LinkCobordism.cylinder L.2) = 𝟙 _ ∧
      ∀ r j x, (kh L L (LinkCobordism.cylinder L.2) r j x).1 = x.1 := by
  have hk := h L L (LinkCobordism.cylinder L.2)
  generalize kh L L (LinkCobordism.cylinder L.2) = k at hk ⊢
  revert k
  rw [hM]
  exact fun k hk => (isComputedBy_cylinder (D₀ L)).1 hk

/-- The functor takes a stacked cobordism, with the joined movie, to the composites. -/
theorem isKhovanovFunctor_stack {D₀ M Kh kh} (h : IsKhovanovFunctor D₀ M Kh kh) {A B C : LinkCob}
    (S : LinkCobordism A.2 B.2) (T : LinkCobordism B.2 C.2)
    (hM : M A C (S.stack T) = @Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ (M A B S) (M B C T)) :
    Kh A C (S.stack T) = Kh A B S ≫ Kh B C T ∧
      ∀ r j x, (kh A C (S.stack T) r j x).1 = (kh B C T r _ (kh A B S r j x)).1 := by
  have hk := h A C (S.stack T)
  generalize kh A C (S.stack T) = k at hk ⊢
  revert k
  rw [hM]
  intro k hk
  obtain ⟨l, hl, he⟩ := isComputedBy_stack (h A B S) (h B C T)
  obtain ⟨hΦ, rfl⟩ := isComputedBy_unique hk hl
  exact ⟨hΦ, he⟩

open PresentationTest in
/-- The idle movie of two circles computes no values for their exchange, though it does present
the product cobordism. -/
theorem not_isComputedBy_exchange : ∃ (F : Frame pair.toCode)
    (S : LinkCobordism F.link F.link), S.IsTrack ∧
      IsPresentedBy (ofFrame F) (ofFrame F) (LinkCobordism.cylinder F.link)
          (idle (pair.ofFrame F)) ∧
      ∀ Φ f, ¬ IsKhovanovFunctor.IsComputedBy (ofFrame F) (ofFrame F) S
        (idle (pair.ofFrame F)) Φ f := by
  obtain ⟨F, S, hS, hc, h⟩ := exists_track_not_isPresentedBy
  exact ⟨F, S, hS, hc, fun _ _ hk => h hk.1⟩

end ClarkMorrisonWalker.KhovanovFunctorTest

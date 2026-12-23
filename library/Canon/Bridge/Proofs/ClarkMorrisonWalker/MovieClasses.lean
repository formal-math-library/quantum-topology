/-
The maps of movies from the values of their steps.
-/
import Canon.BarNatan.MovieCode
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MovieValue
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Presented
import Canon.Bridge.Proofs.Knot.Movie.Frame
import Canon.BarNatan.MovieMap.Proofs.Descent
import Canon.ClarkMorrisonWalker.StepMap

/-!
# The chain maps of movies from the values of their steps

Suppose that the maps up to homotopy between disoriented complexes in the other part of the library are read
between the complexes of records, compatibly with composition, and that every shown step has maps,
all of them with the class of the value of the cobordism that shows it.  Then every movie that
presents a cobordism has maps, and their class is the value of the cobordism.  So the class depends
only on the isotopy class, is the identity for products and composes along stacks.

## Main results

* `ClarkMorrisonWalker.StepValues`: the hypothesis on single steps.
* `ClarkMorrisonWalker.StepValues.movie`: its consequence for movies.
* `ClarkMorrisonWalker.StepValues.map_eq`, `.map_eq_id`, `.map_eq_comp`: functoriality.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Movie MovieStep)

namespace ClarkMorrisonWalker

/-- The complex of a record over the Gaussian integers, up to homotopy. -/
abbrev recordClass (X : OrientedTangleDiagram []) :
    HomotopyCategory (Mat_ (DisCob GaussianInt gaussianI)) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X)

/-- The complex up to homotopy of the translated code of a record. -/
abbrev codeClass (X : OrientedTangleDiagram []) :
    Canon.ClarkMorrisonWalker.DisorientedKom GaussianInt
      Canon.ClarkMorrisonWalker.gaussianUnitI :=
  Canon.LinkCobordism.gaussianKh (X.toCode.1.toLinkDiagram X.toCode.2)

/-- The maps up to homotopy read between records, under which every shown step has maps, all with
the value of the cobordism that shows it. -/
structure StepValues where
  /-- The reading of a map between the complexes of two codes. -/
  read : ∀ {X Y : OrientedTangleDiagram []},
    (codeClass X ⟶ codeClass Y) → (recordClass X ⟶ recordClass Y)
  /-- Identities are read as identities. -/
  read_id : ∀ X, read (𝟙 (codeClass X)) = 𝟙 _
  /-- Composites are read as composites. -/
  read_comp : ∀ {X Y Z} (Φ : codeClass X ⟶ codeClass Y) (Ψ : codeClass Y ⟶ codeClass Z),
    read (Φ ≫ Ψ) = read Φ ≫ read Ψ
  /-- A shown step has maps. -/
  exists_map : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (F : Knot.Frame X.toCode)
    (G : Knot.Frame Y.toCode) (E : Knot.LinkCobordism F.link G.link),
    σ.toKnot.IsShownBy F G E →
      ∃ φ : recordComplex GaussianInt gaussianI X ⟶
        recordComplex GaussianInt gaussianI Y, IsStepMap σ φ
  /-- Their class is the value of the cobordism that shows the step. -/
  step : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (F : Knot.Frame X.toCode)
    (G : Knot.Frame Y.toCode) (E : Knot.LinkCobordism F.link G.link),
    σ.toKnot.IsShownBy F G E →
      ∀ φ : recordComplex GaussianInt gaussianI X ⟶
        recordComplex GaussianInt gaussianI Y, IsStepMap σ φ →
        ∃ Φ : codeClass X ⟶ codeClass Y, E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ ∧
          (HomotopyCategory.quotient _ _).map φ = read Φ

namespace StepValues

variable (V : StepValues)

include V in
/-- A movie that presents a cobordism has maps, and their class is the value of the cobordism. -/
theorem movie : ∀ {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
    (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame Y.toCode)
    (S : Knot.LinkCobordism F.link G.link), m.toKnot.Represents F J G S →
      (∃ φ, IsMovieMap (R := GaussianInt) (ω := gaussianI) m φ) ∧
        ∀ φ, IsMovieMap (R := GaussianInt) (ω := gaussianI) m φ →
          ∃ Φ : codeClass X ⟶ codeClass Y,
            S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing Φ ∧
              (HomotopyCategory.quotient _ _).map φ = V.read Φ
  | _, _, @Quiver.Path.nil _ BarNatan.movieQuiver _, F, J, G, S, h => by
    obtain ⟨-, rfl, hS⟩ := (Knot.Movie.represents_nil F G J S).1 h
    refine ⟨⟨𝟙 _, rfl⟩, ?_⟩
    rintro φ rfl
    exact ⟨𝟙 _, (Canon.LinkCobordism.IsDisorientedValue.of_isCylinder
      (Knot.LinkCobordism.isCylinder_toSlab F.link) F.toDrawing).of_isotopic
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS),
      ((HomotopyCategory.quotient _ _).map_id _).trans (V.read_id _).symm⟩
  | _, _, @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _
      (@Quiver.Path.nil _ BarNatan.movieQuiver _) σ, F, J, G, S, h => by
    have hE := ((Knot.Movie.represents_single _ F J G S).1 h).2
    obtain ⟨χ, hχ⟩ := V.exists_map σ F G S hE
    refine ⟨⟨χ, 𝟙 _, χ, rfl, hχ, (Category.id_comp χ).symm⟩, ?_⟩
    rintro φ ⟨ψ, χ', rfl, hχ', rfl⟩
    rw [Category.id_comp]
    exact V.step σ F G S hE χ' hχ'
  | _, _, @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _
      (@Quiver.Path.cons _ BarNatan.movieQuiver _ _ _ m σ') σ, F, J, G, S, h => by
    obtain ⟨J', H, S₁, E, -, h₁, hE, hS⟩ :=
      (Knot.Movie.represents_snoc_snoc _ _ _ F J G S).1 h
    obtain ⟨⟨ψ₀, hψ₀⟩, hclass⟩ :=
      movie (@Quiver.Path.cons _ BarNatan.movieQuiver _ _ _ m σ') F J' H S₁ h₁
    obtain ⟨χ₀, hχ₀⟩ := V.exists_map σ H G E hE
    refine ⟨⟨ψ₀ ≫ χ₀, ψ₀, χ₀, hψ₀, hχ₀, rfl⟩, ?_⟩
    rintro φ ⟨ψ, χ, hψ, hχ, rfl⟩
    obtain ⟨Φ, hΦ, e⟩ := hclass ψ hψ
    obtain ⟨Ψ, hΨ, e'⟩ := V.step σ H G E hE χ hχ
    refine ⟨Φ ≫ Ψ, (Knot.LinkCobordism.isDisorientedValue_stack hΦ hΨ).of_isotopic
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS), ?_⟩
    rw [Functor.map_comp, e, e', V.read_comp]

include V in
/-- The maps of movies of isotopic cobordisms have one class. -/
theorem map_eq {X Y : OrientedTangleDiagram []} {m m' : Movie X Y} {F : Knot.Frame X.toCode}
    {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {G : Knot.Frame Y.toCode} {S S' : Knot.LinkCobordism F.link G.link} (hS : S.IsotopicB S')
    (hm : m.toKnot.Represents F J G S) (hm' : m'.toKnot.Represents F J' G S') {φ φ' : _}
    (hφ : IsMovieMap (R := GaussianInt) (ω := gaussianI) m φ)
    (hφ' : IsMovieMap (R := GaussianInt) (ω := gaussianI) m' φ') :
    (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map φ' := by
  obtain ⟨Φ, hΦ, e⟩ := (V.movie m F J G S hm).2 φ hφ
  obtain ⟨Φ', hΦ', e'⟩ := (V.movie m' F J' G S' hm').2 φ' hφ'
  rw [e, e', hΦ.eq (hΦ'.of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS))]

include V in
/-- The map of a movie of a cobordism in the class of the product is the identity. -/
theorem map_eq_id {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}
    {S : Knot.LinkCobordism F.link F.link} {m : Movie X X}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents F J F S)
    (hS : Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩) {φ : _}
    (hφ : IsMovieMap (R := GaussianInt) (ω := gaussianI) m φ) :
    (HomotopyCategory.quotient _ _).map φ = 𝟙 _ := by
  obtain ⟨Φ, hΦ, e⟩ := (V.movie m F J F S hm).2 φ hφ
  have hid := (Canon.LinkCobordism.IsDisorientedValue.of_isCylinder
    (Knot.LinkCobordism.isCylinder_toSlab F.link) F.toDrawing).of_isotopic
    (BarNatan.StepValues.isIsotopicRelBoundary_of_quot
      (S' := Knot.LinkCobordism.cylinder F.link) hS)
  rw [e, hΦ.eq hid]
  exact V.read_id X

include V in
/-- The map of a movie of a stack is the composite of those of its parts. -/
theorem map_eq_comp {X Y Z : OrientedTangleDiagram []} {F₀ : Knot.Frame X.toCode}
    {F₁ : Knot.Frame Y.toCode} {F₂ : Knot.Frame Z.toCode}
    {S : Knot.LinkCobordism F₀.link F₁.link} {S' : Knot.LinkCobordism F₁.link F₂.link}
    {S'' : Knot.LinkCobordism F₀.link F₂.link} {m : Movie X Y} {m' : Movie Y Z}
    {m'' : Movie X Z} {J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents F₀ J F₁ S) (hm' : m'.toKnot.Represents F₁ J' F₂ S')
    (hm'' : m''.toKnot.Represents F₀ J'' F₂ S'')
    (hS : Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
      ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S')) {φ φ' φ'' : _}
    (hφ : IsMovieMap (R := GaussianInt) (ω := gaussianI) m φ)
    (hφ' : IsMovieMap (R := GaussianInt) (ω := gaussianI) m' φ')
    (hφ'' : IsMovieMap (R := GaussianInt) (ω := gaussianI) m'' φ'') :
    (HomotopyCategory.quotient _ _).map φ'' =
      (HomotopyCategory.quotient _ _).map φ ≫ (HomotopyCategory.quotient _ _).map φ' := by
  obtain ⟨Φ, hΦ, e⟩ := (V.movie m F₀ J F₁ S hm).2 φ hφ
  obtain ⟨Φ', hΦ', e'⟩ := (V.movie m' F₁ J' F₂ S' hm').2 φ' hφ'
  obtain ⟨Φ'', hΦ'', e''⟩ := (V.movie m'' F₀ J'' F₂ S'' hm'').2 φ'' hφ''
  have hc := (Knot.LinkCobordism.isDisorientedValue_stack hΦ hΦ').of_isotopic
    (BarNatan.StepValues.isIsotopicRelBoundary_of_quot (S' := S.stack S') hS)
  rw [e, e', e'', hΦ''.eq hc, V.read_comp]

end StepValues

end ClarkMorrisonWalker

end

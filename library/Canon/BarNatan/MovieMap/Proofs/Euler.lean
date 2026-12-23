/-
The Euler characteristic of a presented cobordism.
-/
import Canon.BarNatan.MovieCode
import Canon.Bridge.Proofs.BarNatan.IsotopyValue
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Lemmas.BarNatan.MovieMapDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHalves

/-!
# The Euler characteristic of a presented cobordism

The Euler characteristics of stacked cobordisms add up, that of an isotopy of the plane is zero,
and so that of a cobordism which a movie presents is the Euler degree of the movie, as soon as
every elementary cobordism has the degree of its kind.

## Main results

* `Canon.LinkCobordism.IsComposite.eulerCharacteristic_eq`;
* `Knot.LinkCobordism.eulerCharacteristic_stack`;
* `Knot.MoveKind.degree`, `Knot.IsPlanarIsotopy.eulerCharacteristic_eq`;
* `Knot.MovieStep.eulerCharacteristic_eq_of_sweptOut`;
* `BarNatan.Movie.eulerDegree_eq_eulerCharacteristic`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.LinkCobordism

open LinkHomology

variable {L₀ L₁ L₂ : Link} {D₀ D₁ D₂ : LinkDiagram}

/-- A movie of an isotopic cobordism has the Euler characteristic as its degree. -/
theorem degree_eq_eulerCharacteristic {S T : LinkCobordism L₀ L₁}
    (hT : S.IsIsotopicRelBoundary T) {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}
    (J : Movie T 0 V₀ 1 V₁) : J.degree = eulerCharacteristic S.carrier :=
  (⟨T, hT, D₀, D₁, V₀, V₁, J⟩ : S.Representation).degree_eq_eulerCharacteristic

/-- Isotopic cobordisms between drawn links have one Euler characteristic. -/
theorem eulerCharacteristic_eq_of_isotopic {S S' : LinkCobordism L₀ L₁} (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) (h : S.IsIsotopicRelBoundary S') :
    eulerCharacteristic S.carrier = eulerCharacteristic S'.carrier := by
  obtain ⟨T, hT, ⟨J⟩⟩ := S'.exists_isotopic_movie V₀ V₁
  rw [← degree_eq_eulerCharacteristic (h.trans hT) J, degree_eq_eulerCharacteristic hT J]

/-- The Euler characteristic of a composite of cobordisms between drawn links is the sum. -/
theorem IsComposite.eulerCharacteristic_eq {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    {U : LinkCobordism L₀ L₂} (hU : S.IsComposite S' U) (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) (V₂ : D₂.Drawing L₂) :
    eulerCharacteristic U.carrier =
      eulerCharacteristic S.carrier + eulerCharacteristic S'.carrier := by
  obtain ⟨S₁, S₁', hS₁, hS₁', hhalves⟩ := hU
  obtain ⟨S₂, hS₂, hin⟩ := S₁.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S₁.slice_zero V₀)
    (IsSliceAt.isGenericOver_of_drawing S₁.slice_one V₁)
  obtain ⟨S₂', hS₂', hin'⟩ := S₁'.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S₁'.slice_zero V₁)
    (IsSliceAt.isGenericOver_of_drawing S₁'.slice_one V₂)
  obtain ⟨T, hT, hhalves'⟩ := HasHalves.exists_isotopic hhalves hS₂ hS₂'
  obtain ⟨K⟩ := hin.nonempty_movie V₀ V₁
  obtain ⟨K'⟩ := hin'.nonempty_movie V₁ V₂
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m →
      ∀ (A : Movie T a V₀ m V₁) (B : Movie T m' V₁ b V₂),
        ∃ M : Movie T 0 V₀ 1 V₂, M.degree = A.degree + B.degree := by
    rintro a m m' b rfl rfl rfl A B
    exact ⟨A.append B, Movie.degree_append A B⟩
  obtain ⟨M, hM⟩ := key _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (K.retime T _ _ hhalves'.agreesRetimed_lower) (K'.retime T _ _ hhalves'.agreesRetimed_upper)
  rw [Movie.degree_retime, Movie.degree_retime,
    degree_eq_eulerCharacteristic (hS₁.trans hS₂.isIsotopicRelBoundary) K,
    degree_eq_eulerCharacteristic (hS₁'.trans hS₂'.isIsotopicRelBoundary) K'] at hM
  rw [← hM, degree_eq_eulerCharacteristic hT M]

end Canon.LinkCobordism

namespace Knot

open Canon Canon.LinkHomology

/-- The Euler characteristic of an elementary cobordism of a kind: `1` for a birth and a death,
`-1` for a saddle, `0` for an isotopy of the plane and a Reidemeister move. -/
def MoveKind.degree : MoveKind → ℤ
  | .isotopy | .reidemeister => 0
  | .birth | .death => 1
  | .saddle => -1

/-- The degree of a step between drawn diagrams is that of its kind. -/
theorem degree_codeKind {D D' : Canon.LinkDiagram} (step : Canon.LinkHomology.MovieStep D D') :
    step.codeKind.degree = step.degree := by cases step <;> rfl

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}

/-- Isotopic cobordisms between frames have one Euler characteristic. -/
theorem LinkCobordism.eulerCharacteristic_eq_of_isotopicB {S S' : LinkCobordism F.link G.link}
    (h : S.IsotopicB S') : AlgebraicTopology.eulerCharacteristic S.surface =
      AlgebraicTopology.eulerCharacteristic S'.surface := by
  rw [← LinkCobordism.eulerCharacteristic_toSlab, ← LinkCobordism.eulerCharacteristic_toSlab]
  exact Canon.LinkCobordism.eulerCharacteristic_eq_of_isotopic F.toDrawing G.toDrawing
    (LinkCobordism.isIsotopicRelBoundary_toSlab h)

/-- The Euler characteristics of stacked cobordisms between frames add up. -/
theorem LinkCobordism.eulerCharacteristic_stack (S : LinkCobordism F.link G.link)
    (S' : LinkCobordism G.link H.link) :
    AlgebraicTopology.eulerCharacteristic (S.stack S').surface =
      AlgebraicTopology.eulerCharacteristic S.surface +
        AlgebraicTopology.eulerCharacteristic S'.surface := by
  rw [← LinkCobordism.eulerCharacteristic_toSlab, ← LinkCobordism.eulerCharacteristic_toSlab,
    ← LinkCobordism.eulerCharacteristic_toSlab]
  exact (LinkCobordism.isComposite_toSlab S S').eulerCharacteristic_eq
    F.toDrawing G.toDrawing H.toDrawing

/-- A cobordism swept out, up to isotopy, by one step has the degree of the kind of that step as
its Euler characteristic. -/
theorem MovieStep.eulerCharacteristic_eq_of_sweptOut {E : LinkCobordism F.link G.link}
    {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
    (hT : E.toSlab.IsIsotopicRelBoundary T) {D D' : Canon.LinkDiagram}
    {V : D.Drawing F.link.toPeriodOne} {V' : D'.Drawing G.link.toPeriodOne}
    (step : Canon.LinkHomology.MovieStep D D') (hw : step.IsSweptOut T 0 1 V V') :
    AlgebraicTopology.eulerCharacteristic E.surface = step.codeKind.degree := by
  have hs : T.IsSliceAt 1 G.link.toPeriodOne := T.slice_one
  rw [← LinkCobordism.eulerCharacteristic_toSlab, degree_codeKind,
    ← Canon.LinkCobordism.degree_eq_eulerCharacteristic hT
      ((Canon.LinkHomology.Movie.nil V).cons step zero_lt_one hs hw)]
  simp [Canon.LinkHomology.Movie.degree]

/-- An isotopy step has Euler characteristic zero. -/
theorem IsIsotopyStep.eulerCharacteristic_eq {E : LinkCobordism F.link G.link}
    {s : MovieStep X Y} (h : IsIsotopyStep F G E s) :
    AlgebraicTopology.eulerCharacteristic E.surface = 0 := by
  obtain ⟨M, hw, -, -, -, -⟩ := h.exists_relabelling
  exact MovieStep.eulerCharacteristic_eq_of_sweptOut (T := E.toSlab) (.refl _) (.relabel M) hw

/-- A planar isotopy has Euler characteristic zero. -/
theorem IsPlanarIsotopy.eulerCharacteristic_eq {F' : Frame X} {I : LinkCobordism F.link F'.link}
    (h : IsPlanarIsotopy F F' I) : AlgebraicTopology.eulerCharacteristic I.surface = 0 :=
  IsIsotopyStep.eulerCharacteristic_eq h

/-- A shown step has the Euler characteristic of its kind if its elementary cobordisms do. -/
theorem MovieStep.IsShownBy.eulerCharacteristic_eq {s : MovieStep X Y}
    {E : LinkCobordism F.link G.link}
    (hR : ∀ (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link),
      s.IsRealizedBy F G E → AlgebraicTopology.eulerCharacteristic E.surface = s.kind.degree)
    (h : s.IsShownBy F G E) :
    AlgebraicTopology.eulerCharacteristic E.surface = s.kind.degree := by
  obtain ⟨F', G', I, E', I', hi, hE, hi', hiso⟩ := h
  rw [LinkCobordism.eulerCharacteristic_eq_of_isotopicB hiso,
    LinkCobordism.eulerCharacteristic_stack, LinkCobordism.eulerCharacteristic_stack,
    hi.eulerCharacteristic_eq, hi'.eulerCharacteristic_eq, hR F' G' E' hE]
  simp

end Knot

namespace BarNatan

/-- The degree of a step is that of the kind of its step between codes. -/
theorem MovieStep.eulerDegree_eq {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) :
    σ.eulerDegree = σ.toKnot.kind.degree := by
  cases σ with
  | act D σ T J ν hJ J' ν' hJ' => cases σ <;> rfl
  | relabel e r π h => rfl

/-- If every elementary cobordism has the Euler characteristic of its kind, the Euler degree of
a movie is the Euler characteristic of the cobordism that it presents. -/
theorem Movie.eulerDegree_eq_eulerCharacteristic
    (hR : ∀ {P Q : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep P Q) (F : Knot.Frame P)
      (G : Knot.Frame Q) (E : Knot.LinkCobordism F.link G.link), s.IsRealizedBy F G E →
      AlgebraicTopology.eulerCharacteristic E.surface = s.kind.degree) :
    ∀ {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame Y.toCode)
      (S : Knot.LinkCobordism F.link G.link), m.toKnot.Represents F J G S →
        m.eulerDegree = AlgebraicTopology.eulerCharacteristic S.surface
  | _, _, @Quiver.Path.nil _ movieQuiver _, F, J, G, S, h => by
    obtain ⟨-, rfl, hS⟩ := (Knot.Movie.represents_nil F G J S).1 h
    rw [Knot.LinkCobordism.eulerCharacteristic_eq_of_isotopicB hS,
      F.isPlanarIsotopy_cylinder_self.eulerCharacteristic_eq]
    rfl
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) σ,
      F, J, G, S, h => by
    rw [((Knot.Movie.represents_single _ F J G S).1 h).2.eulerCharacteristic_eq (hR _),
      ← MovieStep.eulerDegree_eq]
    simp [Movie.eulerDegree]
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _ m σ') σ,
      F, J, G, S, h => by
    obtain ⟨J', H, S₁, E, -, h₁, hE, hS⟩ :=
      (Knot.Movie.represents_snoc_snoc _ _ _ F J G S).1 h
    rw [Knot.LinkCobordism.eulerCharacteristic_eq_of_isotopicB hS,
      Knot.LinkCobordism.eulerCharacteristic_stack,
      ← Movie.eulerDegree_eq_eulerCharacteristic hR (@Quiver.Path.cons _ movieQuiver _ _ _ m σ')
        F J' H S₁ h₁,
      hE.eulerCharacteristic_eq (hR _), ← MovieStep.eulerDegree_eq]
    rfl

end BarNatan

end

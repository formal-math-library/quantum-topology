import Canon.DerivedGeometry.AffineOpenCover
import Canon.DerivedGeometry.HomotopyAlgebra.Sanity
import Canon.DerivedGeometry.Prestack.Sanity
import Canon.InfinityCat.StronglyInitial.Sanity
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.DerivedGeometry.AffineOpenCopies
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests of covers by affine Zariski opens

An affine prestack is covered by itself: all its points form a Zariski open with the identity as
initial point, and the closed point of the dual numbers lies in it without being an affine open.
The constant prestack with value the classifying space of a group with two elements has none: its
points have loops, so none of them corepresents an open.  The constant prestack with two points
has no affine open either, and over the zero ring is covered, there being nothing to cover.
Countably many copies of a rational point, agreeing only over zero algebras, are covered by the
copies and by no finitely many affine opens, so quasi-compactness is no part of the notion.
-/

namespace DerivedGeometry.AffineOpenCoverSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

variable {k : Type u} [CommRing k]

/-- All the points form a Zariski open subprestack. -/
theorem isZariskiOpen_univ (Y : Prestack k) :
    IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Set.univ :=
  fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩

/-- A point initial among all points is an affine open. -/
theorem isAffineOpenPoint_of_isStronglyInitial {Y : Prestack k} {y : Y.points _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y) : Prestack.IsAffineOpenPoint Y y :=
  AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hy

/-- The identity point of an affine prestack is an affine open. -/
theorem isAffineOpenPoint_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsAffineOpenPoint (Prestack.Spec A) (Prestack.Spec.identityPoint A) :=
  isAffineOpenPoint_of_isStronglyInitial (PrestackSanity.isStronglyInitial_identityPoint A)

/-- An affine prestack has an affine open cover. -/
theorem hasAffineOpenCover_spec (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.HasAffineOpenCover (Prestack.Spec A) := fun x _ =>
  ⟨_, isAffineOpenPoint_identityPoint A,
    InfinityCat.StronglyInitialSanity.nonempty_edge_of_isStronglyInitial
      (PrestackSanity.isStronglyInitial_identityPoint A) x⟩

/-- A finite cover by affine Zariski opens gives a cover by affine opens: the open around a point is
corepresented by an affine open point with an edge to it. -/
theorem hasAffineOpenCover_of_finite {Y : Prestack k}
    (h : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Y.proj) :
    Prestack.HasAffineOpenCover Y := by
  obtain ⟨n, P, hP, hcov⟩ := h
  intro x hx
  obtain ⟨i, hi⟩ := hcov x hx
  obtain ⟨hopen, ⟨y, hy⟩, hinit⟩ := hP i
  obtain ⟨e⟩ := InfinityCat.StronglyInitialSanity.nonempty_edge_of_isStronglyInitial hinit
    ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hi⟩
  exact ⟨y, ⟨P i, hopen, hy, hinit⟩, ⟨e.map (InfinityCat.fullSubcomplex Y.points (P i)).ι⟩⟩

/-- The classifying space of the group with two elements. -/
noncomputable abbrev loopSpace : SSet.{1} :=
  nerve (SingleObj (ULift.{1} (Multiplicative (ZMod 2))))

/-- A product with a Kan complex projects to the other factor as a left fibration. -/
theorem leftFibrations_snd {S B : SSet.{1}} [SSet.KanComplex S] :
    SSet.leftFibrations (snd S B) := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨t, ht⟩ := SSet.KanComplex.hornFilling (f ≫ fst S B)
  exact ⟨⟨{ l := lift t g
            fac_left := CartesianMonoidalCategory.hom_ext _ _ (by simp [← ht]) (by simp [sq.w])
            fac_right := lift_snd _ _ }⟩⟩

/-- The constant prestack with value the classifying space of the group with two elements. -/
noncomputable def loopsPrestack : Prestack ℚ :=
  haveI : SSet.KanComplex loopSpace := HigherCat.kanComplex_nerve_of_groupoid _
  ⟨Over.mk (snd loopSpace (animatedAlgebras ℚ)), leftFibrations_snd⟩

/-- Its points have loops that are not homotopic to the identity, so none of them is an affine
open. -/
theorem not_isAffineOpenPoint (y : loopsPrestack.points _⦋0⦌) :
    ¬ Prestack.IsAffineOpenPoint loopsPrestack y := by
  rintro ⟨P, -, hy, hinit⟩
  obtain ⟨a, A⟩ := y
  obtain ⟨o, rfl⟩ := (nerveEquiv (C := SingleObj (ULift.{1} (Multiplicative (ZMod 2))))).symm.surjective a
  let g : o ⟶ o := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
  let e₀ := nerve.edgeMk g
  let e : SSet.Edge (X := loopsPrestack.points) (nerveEquiv.symm o, A) (nerveEquiv.symm o, A) :=
    SSet.Edge.mk (e₀.edge, (SSet.Edge.id A).edge)
      (Prod.ext e₀.src_eq (SSet.Edge.id A).src_eq) (Prod.ext e₀.tgt_eq (SSet.Edge.id A).tgt_eq)
  let y' : (InfinityCat.fullSubcomplex loopsPrestack.points P : SSet.{1}) _⦋0⦌ :=
    ⟨(nerveEquiv.symm o, A), hy⟩
  let e' : SSet.Edge y' y' := SSet.Edge.mk ⟨e.edge, fun v => by
      have hv : loopsPrestack.points.map v.op e.edge = (nerveEquiv.symm o, A) := by
        obtain ⟨i, rfl⟩ : ∃ i : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
          ⟨_, SimplexCategory.eq_const_of_zero v⟩
        fin_cases i
        · refine (congrArg (fun w : ⦋0⦌ ⟶ ⦋1⦌ => loopsPrestack.points.map w.op e.edge)
            (a₂ := SimplexCategory.δ 1) ?_).trans e.src_eq
          ext j; fin_cases j; rfl
        · refine (congrArg (fun w : ⦋0⦌ ⟶ ⦋1⦌ => loopsPrestack.points.map w.op e.edge)
            (a₂ := SimplexCategory.δ 0) ?_).trans e.tgt_eq
          ext j; fin_cases j; rfl
      exact (congrArg (fun z => z ∈ P) hv).mpr ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  obtain ⟨τ⟩ := InfinityCat.StronglyInitialSanity.nonempty_compStruct_of_isStronglyInitial hinit
    (SSet.Edge.id y') e'
  have h := nerve.homEquiv_comp
    (τ.map ((InfinityCat.fullSubcomplex loopsPrestack.points P).ι ≫
      fst loopSpace (animatedAlgebras ℚ)))
  let π := (InfinityCat.fullSubcomplex loopsPrestack.points P).ι ≫
    fst loopSpace (animatedAlgebras ℚ)
  have h' : nerve.homEquiv (e'.map π) = g :=
    (congrArg nerve.homEquiv (SSet.Edge.ext rfl : e'.map π = e₀)).trans (nerve.homEquiv_edgeMk g)
  have h₀ : nerve.homEquiv ((SSet.Edge.id y').map π) = 𝟙 o :=
    (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)
  have hg : g = 𝟙 o := h'.symm.trans (h.symm.trans
    ((congrArg₂ (fun a b : o ⟶ o => a ≫ b) h₀ (nerve.homEquiv_id _)).trans (Category.id_comp _)))
  exact absurd (congrArg (fun x : ULift.{1} (Multiplicative (ZMod 2)) => Multiplicative.toAdd x.down) hg) (show (1 : ZMod 2) ≠ 0 from by decide)

/-- A discrete algebra has itself as `π₀`. -/
noncomputable def pointRingDiscrete (A : CommAlgCat.{0} ℚ) :
    pointRing (animatedAlgebras.piZero ℚ) loopsPrestack.proj
      (nerveEquiv.symm (SingleObj.star _),
        (animatedAlgebras.ofAlgebraFunctor ℚ).app _ (nerveEquiv.symm A)) ≅ A :=
  (HomotopyAlgebraSanity.piZeroDiscreteIso (k := ℚ) (m := op ⦋0⦌) (nerveEquiv.symm A)).app
    (0 : Fin 1)

/-- The constant prestack with value a classifying space has a point with values in a field and no
affine open, so no affine open cover. -/
theorem exists_not_hasAffineOpenCover : ∃ Y : Prestack ℚ, ¬ Prestack.HasAffineOpenCover Y := by
  refine ⟨loopsPrestack, fun h => ?_⟩
  obtain ⟨y, hy, -⟩ := h _ ((CommAlgCat.algEquivOfIso (pointRingDiscrete (CommAlgCat.of ℚ ℚ))
    ).toMulEquiv.isField (Field.toIsField ℚ))
  exact not_isAffineOpenPoint y hy

/-- The closed point of the dual numbers lies in an affine open and is none itself. -/
theorem hasAffineOpenCover_dual :
    (Prestack.Spec (AffineOpenPoints.discrete AffineOpenPoints.dual)).HasAffineOpenCover ∧
      ∃ x, IsField (pointRing (animatedAlgebras.piZero ℚ)
          (Prestack.Spec (AffineOpenPoints.discrete AffineOpenPoints.dual)).proj x) ∧
        ¬ Prestack.IsAffineOpenPoint
          (Prestack.Spec (AffineOpenPoints.discrete AffineOpenPoints.dual)) x :=
  ⟨hasAffineOpenCover_spec _, AffineOpenPoints.exists_field_point_not_isAffineOpenPoint⟩

/-- Non-example: over a field the constant prestack with two points has no cover by affine
opens. -/
theorem not_hasAffineOpenCover_twoPoint (hk : IsField k) :
    ¬ (twoPointPrestack k).HasAffineOpenCover := by
  intro h
  obtain ⟨y, hy, -⟩ := h _ (AffineOpenPoints.isField_twoPoint hk false)
  exact AffineOpenPoints.not_isAffineOpenPoint_twoPoint y hy

/-- Over the zero ring there is nothing to cover, although there is no affine open. -/
theorem hasAffineOpenCover_twoPoint_of_subsingleton [Subsingleton k] :
    (twoPointPrestack k).HasAffineOpenCover := fun x hx => by
  have := hx.nontrivial
  have := Module.subsingleton k (pointRing (animatedAlgebras.piZero k) (twoPointPrestack k).proj x)
  exact (not_subsingleton _ this).elim

/-- Countably many copies of a rational point are covered, and not by finitely many affine
opens. -/
theorem exists_hasAffineOpenCover_not_finite : ∃ Y : Prestack ℚ, Y.HasAffineOpenCover ∧
    ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero ℚ) Y.proj := by
  let A := AffineOpenPoints.discrete (CommAlgCat.of ℚ ℚ)
  refine ⟨AffineOpenCopies.copiesPrestack A, AffineOpenCopies.exists_affineOpen_edge A,
    AffineOpenCopies.not_hasFiniteAffineOpenCover_copiesPrestack A ?_⟩
  obtain ⟨E⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq (Prestack.Spec A) _
    (CommAlgCat.of ℚ ℚ) (Prestack.Spec.proj_identityPoint A)
  exact E.toRingEquiv.toMulEquiv.isField (Field.toIsField ℚ)

end DerivedGeometry.AffineOpenCoverSanity

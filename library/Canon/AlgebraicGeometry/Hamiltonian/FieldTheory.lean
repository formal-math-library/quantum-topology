/-
Two-dimensional field theories with values in Hamiltonian algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Bordism.Circle
import Canon.Bordism.Monoidal
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Cospan
import Mathlib.Topology.Connected.Clopen

/-!
# Field theories with values in the Moore–Tachikawa category

A symmetric monoidal functor from the two-dimensional bordism category to the category of
complex groups and Hamiltonian schemes that sends the circle to `G` sends a closed one-manifold
`M` to the power of `G` indexed by the components of `M`.  It is thus an assignment of a
Hamiltonian algebra of these powers to every class of bordisms.

## Main definitions

* `HamiltonianAlgebra.IsFieldTheory Z`: composition through the scheme-theoretic zero fibre.
* `HamiltonianAlgebra.IsReducedFieldTheory Z`: composition through the reduced zero locus.
* `HamiltonianAlgebra.IsCapValue`, `HamiltonianAlgebra.IsPantsValue`: the values on the disc with
  incoming circle and on the three-holed sphere.

The theories of Moore and Tachikawa are those with values in `HamiltonianAlgebra _ True`, the
holomorphic symplectic varieties with a scaling action of `ℂ^×`; for these the two notions agree.
-/

noncomputable section

open scoped Manifold ContDiff

open CategoryTheory BordismB

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A diffeomorphism of closed manifolds carries components to components. -/
def componentsCongr (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    ConnectedComponents M.carrier ≃ ConnectedComponents N.carrier where
  toFun := f.continuous.connectedComponentsMap
  invFun := f.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg _ (f.symm_apply_apply x)
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg _ (f.apply_symm_apply x)

/-- The components of the first summand among those of a disjoint union. -/
def componentsInl (M N : ClosedOrientedManifold m) :
    ConnectedComponents M.carrier → ConnectedComponents (M.sum N).carrier :=
  (continuous_inl : Continuous (Sum.inl : M.carrier → M.carrier ⊕ N.carrier)).connectedComponentsMap

/-- The components of the second summand among those of a disjoint union. -/
def componentsInr (M N : ClosedOrientedManifold m) :
    ConnectedComponents N.carrier → ConnectedComponents (M.sum N).carrier :=
  (continuous_inr : Continuous (Sum.inr : N.carrier → M.carrier ⊕ N.carrier)).connectedComponentsMap

/-- The empty manifold has no component. -/
theorem isEmpty_components_empty (m : ℕ) :
    IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty m).carrier) :=
  ⟨fun c ↦
    haveI : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
    isEmptyElim (ConnectedComponents.surjective_coe c).choose⟩

/-- The circle has one component. -/
def circleComponent : Unit ≃ ConnectedComponents circle.carrier :=
  haveI : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  Equiv.ofBijective (fun _ ↦ ConnectedComponents.mk (1 : Circle))
    ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨(), Subsingleton.elim _ _⟩⟩

/-- The two ends of a cylinder over the circle. -/
def cylinderEnds :
    Unit ⊕ Unit ≃ ConnectedComponents circle.carrier ⊕ ConnectedComponents circle.carrier :=
  circleComponent.sumCongr circleComponent

/-- The only end of a bordism from the circle to the empty manifold. -/
def capEnd :
    Unit ≃ ConnectedComponents circle.carrier ⊕
      ConnectedComponents (ClosedOrientedManifold.empty 1).carrier :=
  haveI := isEmpty_components_empty 1
  circleComponent.trans (Equiv.sumEmpty _ _).symm

/-- The circles of a disjoint union of two, from left to right. -/
def twoCircles : Unit ⊕ Unit ≃ ConnectedComponents (circle.sum circle).carrier :=
  cylinderEnds.trans (ConnectedComponents.equivSum circle.carrier circle.carrier).symm

/-- The tube with two incoming circles and no outgoing one: the pair of pants, then the disc out of
the circle. -/
def twoIncoming : (circle.sum circle) ⟶ ClosedOrientedManifold.empty 1 :=
  Hom.mk pants ≫ Hom.mk cap

/-- The ends of `twoIncoming`, from left to right. -/
def tubeEnds :
    Unit ⊕ Unit ≃ ConnectedComponents (circle.sum circle).carrier ⊕
      ConnectedComponents (ClosedOrientedManifold.empty 1).carrier :=
  haveI := isEmpty_components_empty 1
  twoCircles.trans (Equiv.sumEmpty _ _).symm

/-- The sphere with three incoming circles and no outgoing one: the pair of pants beside a
cylinder, then the pair of pants again, then the disc out of the circle. -/
def threeIncoming :
    ((circle.sum circle).sum circle) ⟶ ClosedOrientedManifold.empty 1 :=
  (Hom.tensor (Hom.mk pants) (𝟙 circle) ≫ Hom.mk pants) ≫ Hom.mk cap

/-- The ends of `threeIncoming`: `0`, `1`, `2` are the three circles from left to right. -/
def threeCircles :
    Fin 3 ≃ ConnectedComponents ((circle.sum circle).sum circle).carrier ⊕
      ConnectedComponents (ClosedOrientedManifold.empty 1).carrier :=
  haveI := isEmpty_components_empty 1
  let three : (Unit ⊕ Unit) ⊕ Unit ≃ ConnectedComponents ((circle.sum circle).sum circle).carrier :=
    (twoCircles.sumCongr circleComponent).trans
      (ConnectedComponents.equivSum (circle.sum circle).carrier circle.carrier).symm
  (((finSumFinEquiv (m := 2) (n := 1)).symm.trans
    ((((finSumFinEquiv (m := 1) (n := 1)).symm.trans (finOneEquiv.sumCongr finOneEquiv)).sumCongr
      finOneEquiv))).trans three).trans (Equiv.sumEmpty _ _).symm

end BordismB

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}

/-- The Hamiltonian algebra `T` of `G × G` is the cotangent bundle `T*G`, as in
`HamiltonianAlgebra.IsCotangent`.  In the symplectic case `ℂ^×` fixes the functions on `G`: it
scales the fibres, whose coordinates are moment maps. -/
def IsCotangentValue {symplectic : Prop}
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)) symplectic) : Prop :=
  ∃ e, T.underlying.IsCotangentTrivialization e ∧ ∀ h t f, (T.scaling h).act t
    (e (ComplexAlgebraicGroup.baseFunction f)) = e (ComplexAlgebraicGroup.baseFunction f)

/-- The assignment `Z` respects the symmetries: relabelling the components of an incoming end, as
the exchange of the two summands of a disjoint union does, permutes the factors. -/
def RespectsSymmetry {symplectic : Prop}
    (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) symplectic) :
    Prop :=
  ∀ {M M' N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier)
    (hf : M.orientation.Preserves M'.orientation f) (g : M' ⟶ N),
    (Z (Hom.ofDiffeo f hf ≫ g)).Isomorphic
      ((Z g).reindex ((componentsCongr f).sumCongr (Equiv.refl _)))

/-- The axioms of a symmetric monoidal functor on an assignment, other than composition: the
cylinder over the circle gives `T*G`, the empty bordism the point, disjoint unions give products,
the symmetries permute the factors and duality is respected, `G` being its own dual: the tube with
both circles incoming gives `T*G` as well.  With `dual` false duality is left out. -/
def IsMonoidalAssignment {symplectic : Prop}
    (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) symplectic)
    (dual : Prop := True) : Prop :=
  ((Z (𝟙 circle)).reindex cylinderEnds).split.IsCotangentValue ∧
    Function.Bijective (algebraMap ℂ (Z (𝟙 (ClosedOrientedManifold.empty 1))).carrier) ∧
    (∀ {M N M' N' : ClosedOrientedManifold 1} (f : M ⟶ N) (g : M' ⟶ N'),
      HamiltonianAlgebra.IsProduct
        (p := Sum.map (componentsInl M M') (componentsInl N N'))
        (q := Sum.map (componentsInr M M') (componentsInr N N'))
        (Z f) (Z g) (Z (Hom.tensor f g))) ∧
    RespectsSymmetry Z ∧
    (dual → ((Z twoIncoming).reindex tubeEnds).split.IsCotangentValue)

/-- The assignment `Z` is a symmetric monoidal functor from the category of closed oriented
one-manifolds and classes of two-dimensional oriented bordisms that sends the circle to `G`.  This
is a theorem: for reductive `G` and Hamiltonian schemes of finite type the laws below, without
duality, hold exactly if `Z` is such a functor, to the symmetric monoidal category of reductive
groups and Hamiltonian schemes (`HamiltonianAlgebra.isFieldTheory_iff_isFunctorial`), and each such
functor is isomorphic to one given by some `Z` (`HamiltonianAlgebra.exists_isFieldTheory`).  A
closed one-manifold goes to the power of `G` indexed by its components and a class of bordisms from
`M` to `N` to a Hamiltonian algebra for the components of `M` and of `N`, up to isomorphism.

Convention: sources differ: `symplectic` true is the page's case; the default is the wider one of affine Hamiltonian Poisson schemes composed by scheme-theoretic zero fibre, without nondegeneracy or `ℂ^×` action. Any affine algebraic `G`; powers of `G` by components, isomorphisms of index sets; duality may be left out, `dual` false: for `SL₃` it clashes with the disc.

With `symplectic` true this is the page's functor: the values are holomorphic symplectic varieties
with a Hamiltonian action and a scaling action of `ℂ^×`, and gluing goes to the holomorphic
symplectic quotient. In the default, wider case the values are affine Hamiltonian Poisson schemes
and gluing goes to composition by reduction of the scheme-theoretic zero fibre. Where the zero
fibres are reduced, these are the reductions of the zero sets
(`HamiltonianAlgebra.isFieldTheory_iff_isReducedFieldTheory`).  For reductive `G` and values with
finitely many symplectic leaves, the laws, duality included, then hold exactly if `Z` is a symmetric
monoidal functor to the category `FurtherTheorems.MooreTachikawa.HS` that sends the tube `V` to the
evaluation `p_G` (`HamiltonianAlgebra.isFieldTheory_iff_exists_braided`), and each such functor is
given by some `Z` (`HamiltonianAlgebra.exists_isFieldTheory_of_braided`).

The cylinder over the circle goes to `T*G`, `ℂ^×` scaling the fibres, the empty bordism to a point
and disjoint union to the product; relabelling the components of an end, exchanging two circles for
example, permutes the factors.

`Z` is a functor between categories with duality, as on the page.  There `G` is its own dual and
`η(V) = T*G`: the tube `V` with both circles incoming goes to `T*G` as well.  With `dual` false this
law is left out and `Z` is a symmetric monoidal functor alone.

See more: moore-tachikawa-2d-tqfts-whose p.6
See more: Ginzburg–Kazhdan, construction of symplectic varieties arising in Sicilian theories (2018) -/
def IsFieldTheory {symplectic : Prop}
    (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) symplectic)
    (dual : Prop := True) : Prop :=
  IsMonoidalAssignment Z dual ∧ ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
    (symplectic → IsSymplecticComposite (Z f).split (Z g).split (Z (f ≫ g)).split) ∧
      (¬symplectic → IsComposite (Z f).split.underlying (Z g).split.underlying
        (Z (f ≫ g)).split.underlying)

/-- The assignment `Z` is a symmetric monoidal functor from the two-dimensional oriented bordism
category that sends the circle to `G`, gluing going to the composition of Hamiltonian varieties,
the reduction of the reduced zero locus of the moment map: as `HamiltonianAlgebra.IsFieldTheory`,
with this composition in every case.  This is a theorem: for reductive `G` and reduced values of
finite type the laws, without duality, hold exactly if `Z` is such a functor
(`HamiltonianAlgebra.isReducedFieldTheory_iff_isFunctorial`), and each such functor is isomorphic
to one given by some `Z` (`HamiltonianAlgebra.exists_isReducedFieldTheory`).  The cylinder, the
identity of the circle, goes to `T*G` with the action `(a, b) (g, ν) = (a g b⁻¹, Ad*_b ν)`, with
`dual` true or false (`HamiltonianAlgebra.IsReducedFieldTheory.isCotangentAlong_cylinder`).

Convention: `symplectic` true is the page's case; the default is the wider one of affine Hamiltonian Poisson schemes composed through the reduced zero locus, without nondegeneracy or `ℂ^×` action. Any affine algebraic `G`; duality may be left out, `dual` false: for `SL₃` it clashes with the disc. 

With `symplectic` true this is the page's functor: the values are holomorphic symplectic varieties
with a Hamiltonian action and a scaling action of `ℂ^×`, and gluing goes to the holomorphic
symplectic quotient.  The theories of `SL₂` and `SL₃` have values of this kind
(`Supplements.MooreTachikawa.exists_scaled_theory_specialLinear_two`,
`Supplements.MooreTachikawa.exists_scaled_theory_specialLinear_three`).

`Z` is a functor between categories with duality, as on the page.  There `G` is its own dual and
`η(V) = T*G`: the tube `V` with both circles incoming goes to `T*G` as well.  With `dual` false this
law is left out: no theory of `SL₃` with values of finite type and `G` times the Kostant slice on
the disc has it (`GarsideBaxter.MooreTachikawa.SlThree.exists_not_isCotangentAlong`).

See more: moore-tachikawa-2d-tqfts-whose p.6 -/
def IsReducedFieldTheory {symplectic : Prop}
    (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) symplectic)
    (dual : Prop := True) : Prop :=
  IsMonoidalAssignment Z dual ∧ ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
    IsSymplecticComposite (Z f).split (Z g).split (Z (f ≫ g)).split

/-- The assignment `Z` sends the disc, as a bordism from the circle to the empty manifold, to the
Hamiltonian algebra `U` of `G`: the value on the disc with its circle incoming. For reductive `G`
and a theory that respects duality it is the value on the disc with its circle outgoing as well
(`HamiltonianAlgebra.IsReducedFieldTheory.isIsomorphicAlong_disc_iff`).

See more: moore-tachikawa-2d-tqfts-whose p.6
Convention: for `symplectic` true the values are the page's, holomorphic symplectic varieties with `ℂ^×` action; elsewhere affine Hamiltonian Poisson schemes, as in `IsFieldTheory`: no nondegeneracy or `ℂ^×` action. -/
def IsCapValue {symplectic : Prop}
    (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) symplectic)
    (U : HamiltonianAlgebra (fun _ : Unit ↦ G) symplectic) : Prop :=
  U.IsIsomorphicAlong (Z (Hom.mk BordismB.cap)) capEnd

/-- The assignment `Z` sends the pair of pants with three incoming circles to the Hamiltonian
algebra `W` of `G³`, the `i`-th factor going with the `i`-th circle. It is the value of every
connected surface of genus zero with three incoming circles
(`HamiltonianAlgebra.isPantsValue_iff_of_genus`).

See more: moore-tachikawa-2d-tqfts-whose p.6
Convention: as a morphism `(S¹ ⊔ S¹) ⊔ S¹ → ∅` the three-holed sphere is two pairs of pants, then the disc; circles numbered from left to right; for `symplectic` true the values are the page's symplectic varieties, elsewhere affine Hamiltonian Poisson schemes, as in `IsFieldTheory`. -/
def IsPantsValue {symplectic : Prop}
    (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) symplectic)
    (W : HamiltonianAlgebra (fun _ : Fin 3 ↦ G) symplectic) : Prop :=
  W.IsIsomorphicAlong (Z threeIncoming) threeCircles

/-- The cotangent bundle as a Hamiltonian Poisson scheme. -/
theorem isCotangentValue_iff
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))} :
    T.IsCotangentValue ↔ T.IsCotangent := by
  refine Iff.trans (b := T.underlying.IsCotangent) ?_ (by rw [underlying_eq])
  exact exists_congr fun _ ↦ and_iff_left fun h ↦ h.elim

variable {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
  {dual : Prop}

/-- A field theory of Hamiltonian Poisson schemes: gluing is composition. -/
theorem isFieldTheory_iff : IsFieldTheory Z dual ↔ IsMonoidalAssignment Z dual ∧
    ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
      IsComposite (Z f).split (Z g).split (Z (f ≫ g)).split := by
  simp only [IsFieldTheory, underlying_eq, false_imp_iff, true_and, not_false_eq_true,
    forall_true_left]

/-- A field theory of Hamiltonian Poisson schemes: gluing is reduced composition. -/
theorem isReducedFieldTheory_iff : IsReducedFieldTheory Z dual ↔ IsMonoidalAssignment Z dual ∧
    ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
      IsReducedComposite (Z f).split (Z g).split (Z (f ≫ g)).split := by
  refine and_congr_right fun _ ↦ ⟨fun h M N P f g ↦ ?_, fun h M N P f g ↦ ?_⟩
  · obtain ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := h f g
    have h' : IsReducedComposite (Z f).split.underlying (Z g).split.underlying
      (Z (f ≫ g)).split.underlying := ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    rwa [underlying_eq, underlying_eq, underlying_eq] at h'
  · have h' := h f g
    rw [← underlying_eq (Z f).split, ← underlying_eq (Z g).split,
      ← underlying_eq (Z (f ≫ g)).split] at h'
    obtain ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h'
    exact ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun h ↦ h.elim⟩

end HamiltonianAlgebra

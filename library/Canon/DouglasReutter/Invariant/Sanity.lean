import Canon.Lemmas.DouglasReutter.TwoSpheres
import Canon.DouglasReutter.Invariant
import Canon.DouglasReutter.State.Sanity
import Canon.Lemmas.Bicategory.GradedWords.TwistedOne
import Canon.Lemmas.CraneYetter.NoTriangles
import Canon.Lemmas.CraneYetter.SphereCofaces
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.DouglasReutter.GraphStateSum
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Lemmas.DouglasReutter.PauliTriangles
import Canon.Lemmas.DouglasReutter.SimplexBoundary
import Canon.Lemmas.DouglasReutter.StateSumIndependence
import Canon.Lemmas.DouglasReutter.TwistedLineState
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.SimplexBoundaryTwo
import Canon.StateSum.ManifoldInvariant.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the state sum of Douglas and Reutter

The relation `DouglasReutter.IsStateSum` is tested as follows.

* For every prefusion 2-category: only spherical pivotal structures have state sums; with one,
  an oriented triangulation with at most two 4-simplices on every tetrahedron, in particular a
  triangulation of a closed oriented 4-manifold, has exactly one state sum, a finite sum whose
  value is the same for all bases and dual families; the pairings are perfect, their copairings
  satisfy the two zigzag identities, and the simple objects and the simple 1-morphisms have
  non-zero dimensions; a finite set of `v` points has the state sum `dim(C) ^ (-v)`, so the
  empty triangulation has the state sum `1`.
* The 2-category of words of finite sets graded by a finite abelian group `G`, with the
  interchangers of a bicharacter `c` (`GradedWords.semistrict c`), its pivotal structure
  (`GradedWords.pivotal c`) and the simplicial skeleton of the lines: the delooping of the
  braided category of `G`-graded vector spaces.  The states with values in the skeleton are
  the functions `g` on the triangles with values in `G`; the associator state spaces of `g`
  are lines when `g` is a 2-cocycle, and one of them is zero otherwise.  So the state sum of
  an oriented triangulation, whatever the bases and their dual families, is
  `|G| ^ v · |G| ^ (-e)` times the sum over the 2-cocycles `g` of the product over the
  4-simplices of the values `c (g(234)) (g(012))` of the bicharacter, inverted on the
  4-simplices of sign `-1`; here `v` and `e` count the vertices and the edges.  With the zero
  vectors in the place of the dual families the sum over the states would vanish.
* The boundary of the 5-simplex, a combinatorial 4-sphere with six vertices, fifteen edges and
  `|G| ^ 10` 2-cocycles, on which the six values of the bicharacter cancel: its state sum is
  `|G|` and nothing else, whatever the signs, the bases and the dual families; among the signs
  are those that induce the standard orientation of the 4-sphere.
* The weights of the triangles.  A triangulation without tetrahedra has the empty 10j action,
  so its state sum is the sum over the functions on the triangles of the weights of the
  vertices, the edges and the triangles.  In the pivotal structure `GradedWords.pivotal c`
  every line has dimension `1`.  A character `χ` of `G` whose fourth power is `1` twists the
  units and counits of the adjunctions of the words; the result is a second spherical pivotal
  structure, `GradedWords.pivotalT c χ hχ`, in which the line of `g` has the dimension
  `χ g ^ 2 = ±1`; for the trivial character it is the first structure.  On the boundary of the
  tetrahedron, a 2-sphere with four vertices, six edges and four triangles, the state sum is
  `|G| ^ 2` for the first structure and `0` for the second when the square of `χ` is not
  trivial, as for `ℤ/4` and `χ(j) = i ^ j`.
* The weights of the vertices and edges in a 2-category with several components and several
  simple objects in each: the words with two Pauli involutions have four classes of simple
  objects in two components, so that `n = 2`, and, for a suitable character, objects of dimension
  `-1`.  A graph with `v` vertices and `e` edges has the state sum `(2 |G|) ^ v · (2 |G|) ^ (-e)`
  for the trivial character and `0` for the other, as soon as it has an edge; the triangle of
  three edges has the state sums `1` and `0`.
* The weights of the triangles in the same 2-category, in which some simple 1-morphisms have
  dimension `2`: the boundary of the tetrahedron has the state sum `41 / 16 · |G| ^ 2`.
-/

namespace DouglasReutter.InvariantSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe w' w v u u₁

section Relation

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] [CharZero k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P} {ω : Skeleton M}
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X} {oT : T.Orientation 4} {z : k}

/-- Property. Only spherical pivotal structures have state sums. -/
theorem IsStateSum.isSpherical (hz : IsStateSum h S ω oT z) : S.IsSpherical :=
  hz.1

/-- Property (one value). An oriented triangulation has at most one state sum. -/
theorem IsStateSum.unique {z' : k} (hz : IsStateSum h S ω oT z) (hz' : IsStateSum h S ω oT z') :
    z = z' := by
  obtain ⟨_, _, rfl⟩ := hz
  obtain ⟨_, _, rfl⟩ := hz'
  rfl

/-- Property (the domain). A triangulation with a state sum has at most two 4-simplices on
every tetrahedron. -/
theorem IsStateSum.natCard_cofaces_le_two (hz : IsStateSum h S ω oT z) (t : T.Simplex 3) :
    Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2 :=
  hz.2.1 t

/-- Property (existence). For a spherical pivotal structure, an oriented triangulation with at
most two 4-simplices on every tetrahedron has exactly one state sum. -/
theorem existsUnique_isStateSum (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) :
    ∃! z : k, IsStateSum h S ω oT z :=
  ⟨stateSum h S hS hT ω oT, ⟨hS, hT, rfl⟩, fun _ ⟨_, _, hz⟩ => hz⟩

omit [CharZero k] in
/-- The pairing of the associator state spaces of every state is perfect, and with the dual
family of a basis it has the two zigzag identities: the canonical copairing is `∑ᵢ eᵢ ⊗ eⁱ`. -/
theorem sum_pairing_smul_eq_self
    (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι k (Γ.AssocSpace true κ))
    (v : Γ.AssocSpace true κ) (w : Γ.AssocSpace false κ) :
    ∑ i, Γ.pairing h S κ (Γ.dualFamily h S κ e i) v • e i = v ∧
      ∑ i, Γ.pairing h S κ w (e i) •
        (Γ.dualFamily h S κ e i : Γ.AssocSpace false κ) = w := by
  have key : ∀ i (v : Γ.AssocSpace true κ),
      Γ.pairing h S κ (Γ.dualFamily h S κ e i) v = e.coord i v := fun i v =>
    LinearMap.congr_fun (e.ext fun j => ((Γ.pairing_dualFamily h S κ e i j).trans (by
      rw [e.coord_apply, e.repr_self, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl)) :
      (Γ.pairing h S κ (Γ.dualFamily h S κ e i) : Γ.AssocSpace true κ →ₗ[k] k) = e.coord i) v
  refine ⟨(Finset.sum_congr rfl fun i _ => by rw [key]; rfl).trans (e.sum_repr v), ?_⟩
  have := Γ.isPerfPair_pairing h S κ
  refine (Γ.pairing h S κ).toPerfPair.injective (e.ext fun j => ?_)
  let p := Γ.pairing h S κ
  let d : ι → Γ.AssocSpace false κ := Γ.dualFamily h S κ e
  have hd : ∀ i, p (d i) (e j) = e.coord i (e j) := fun i => key i (e j)
  change p (∑ i, p w (e i) • d i) (e j) = p w (e j)
  simp [map_sum, map_smul, hd, Finsupp.single_apply]

/-- Property (the canonical associated state). The state sum is the sum formed with any bases
of the positive associator state spaces and their dual families under the pairing, of which
there are some. -/
theorem isStateSum_iff_forall_dual :
    IsStateSum h S ω oT z ↔
      S.IsSpherical ∧ (∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) ∧
      ∀ (e : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
          (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
          Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
        (e' : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
          (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
          Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ),
        (∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex) κ i j,
          Γ.pairing h S κ (e' Γ κ i) (e Γ κ j) = if i = j then 1 else 0) →
        z = stateSumWith h S ω oT e e' := by
  constructor
  · rintro ⟨hS, hT, rfl⟩
    exact ⟨hS, hT, fun e e' hd => (stateSumWith_eq_stateSum h S hS hT ω oT e e' hd).symm⟩
  · rintro ⟨hS, hT, hall⟩
    exact ⟨hS, hT, hall _ _ fun Γ κ => Γ.pairing_dualFamily h S κ (Γ.posBasis h κ)⟩

include h in
/-- Property (the number). The state sum is the sum formed with any bases of the positive
associator state spaces and their dual families under the pairing. -/
theorem stateSum_eq_stateSumWith (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (e : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (e' : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (hdual : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex) κ i j,
      Γ.pairing h S κ (e' Γ κ i) (e Γ κ j) = if i = j then 1 else 0) :
    stateSum h S hS hT ω oT = stateSumWith h S ω oT e e' :=
  (stateSumWith_eq_stateSum h S hS hT ω oT e e' hdual).symm

omit [IsAlgClosed k] [CharZero k] in
include h in
/-- Property. The states with values in a simplicial skeleton, over which the state sum runs,
are finite in number. -/
theorem finite_states :
    Finite {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn ω} :=
  finite_isIn h ω

omit [CharZero k] in
include h in
/-- Property (the weights). The object of an edge and the 1-morphism of a triangle of a state
have non-zero dimensions. -/
theorem objDim_ne_zero_and_dim_ne_zero (Γ : State M T.complex.toPreAbstractSimplicialComplex)
    (a : T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    h.objDim S (Γ.obj a) ≠ 0 ∧ h.dim S (Γ.hom t) ≠ 0 :=
  have := Γ.simple_hom t
  ⟨h.objDim_ne_zero S (Γ.isSimple_obj a), h.dim_ne_zero S _⟩

omit [CharZero k] in
/-- The sum over the states of a triangulation without edges, a finite set of `v` points, is
`dim(C) ^ (-v)`: there is one state, and only the vertices have a weight. -/
theorem stateSum_eq_pow_of_card_le_one (oT : T.Orientation 4)
    (e : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (e' : ∀ (Γ : State M T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (hT : ∀ s ∈ T.faces, s.card ≤ 1) :
    stateSumWith h S ω oT e e' = ((Bicategory.dim B k)⁻¹) ^ T.numVertices := by
  have hno : ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces, s.card ≤ 1 := hT
  have := StateSum.isEmpty_ordEdge_of_card_le_one hno
  have := CraneYetter.isEmpty_ordTriangle_of_card_le_two fun s hs => (hno s hs).trans one_le_two
  have := StateSum.isEmpty_ordTetrahedron_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  have := CraneYetter.isEmpty_ordFourSimplex_of_isEmpty_ordTriangle
    (K := T.complex.toPreAbstractSimplicialComplex)
  let Γ₀ : {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn ω} :=
    ⟨⟨fun a => isEmptyElim a, fun t => isEmptyElim t, fun a => isEmptyElim a,
      fun t => isEmptyElim t⟩, fun a => isEmptyElim a, fun t => isEmptyElim t⟩
  have hU : Unique {Γ : State M T.complex.toPreAbstractSimplicialComplex // Γ.IsIn ω} :=
    { default := Γ₀
      uniq := by
        rintro ⟨⟨obj, hom, h1, h2⟩, hΓ⟩
        obtain rfl : obj = fun a => isEmptyElim a := funext fun a => isEmptyElim a
        obtain rfl : hom = fun t => isEmptyElim t := funext fun t => isEmptyElim t
        rfl }
  rw [stateSumWith, finsum_unique, finprod_of_isEmpty, finprod_of_isEmpty,
    State.action, finsum_unique, finprod_of_isEmpty, mul_one, mul_one, mul_one]

/-- Value (points). For every spherical prefusion 2-category and every simplicial skeleton, a
triangulation without edges, of a finite set of `v` points, has the state sum `dim(C) ^ (-v)`,
the product of the weights of its vertices, and no other. -/
theorem isStateSum_iff_of_card_le_one (hT : ∀ s ∈ T.faces, s.card ≤ 1) (hS : S.IsSpherical) :
    IsStateSum h S ω oT z ↔ z = ((Bicategory.dim B k)⁻¹) ^ T.numVertices := by
  constructor
  · rintro ⟨_, _, rfl⟩
    exact stateSum_eq_pow_of_card_le_one oT _ _ hT
  · rintro rfl
    exact ⟨hS, fun t => absurd ((hT t.1 t.2.1).trans_lt (by norm_num)) t.2.2.not_lt,
      (stateSum_eq_pow_of_card_le_one oT _ _ hT).symm⟩

/-- Value. The triangulation of the empty space has the state sum `1`, the empty product, and
no other, for every spherical prefusion 2-category and every simplicial skeleton. -/
theorem isStateSum_iff_eq_one_of_isEmpty [IsEmpty X] (hS : S.IsSpherical) :
    IsStateSum h S ω oT z ↔ z = 1 := by
  have hfaces : T.faces = ∅ := StateSum.faces_eq_empty_of_isEmpty T
  have h0 : T.numVertices = 0 := by
    by_contra hne
    have hmem := T.singleton_mem ⟨0, Nat.pos_of_ne_zero hne⟩
    rw [hfaces] at hmem
    exact hmem
  have hle : ∀ s ∈ T.faces, s.card ≤ 1 := fun s hs => absurd hs (hfaces ▸ Set.notMem_empty s)
  rw [isStateSum_iff_of_card_le_one hle hS, h0, pow_zero]

end Relation

/-- Something that fails: two boundaries of 5-simplices glued along a tetrahedron, oriented so
that the signed 4-simplices form a cycle, have no state sum for any spherical prefusion
2-category and skeleton, as four 4-simplices lie on that tetrahedron. -/
theorem not_exists_isStateSum_twoSpheres {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
    [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] [CharZero k] (h : M.IsPrefusion k)
    {P : M.PlanarPivotal} (S : Pivotal P) (ω : Skeleton M) :
    ¬ ∃ z : k, IsStateSum h S ω TwoSpheres.orientation z :=
  fun ⟨_, hz⟩ => TwoSpheres.not_natCard_cofaces_le_two (IsStateSum.natCard_cofaces_le_two hz)

/-- Example (closed manifolds). A triangulation of a closed manifold, with signs whose signed
sum is a fundamental cycle, has a state sum for every spherical prefusion 2-category and every
simplicial skeleton. -/
theorem exists_isStateSum_of_isFundamentalCycle {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
    {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] [CharZero k]
    (h : M.IsPrefusion k) {P : M.PlanarPivotal} {S : Pivotal P} (hS : S.IsSpherical)
    (ω : Skeleton M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] [T2Space W] [BoundarylessManifold I W]
    {o : Manifold.Orientation I W} {T : TriangulationB W} (oT : T.Orientation 4)
    (ho : Manifold.IsFundamentalCycle o oT.singularChain) :
    ∃ z : k, IsStateSum h S ω oT z :=
  ⟨_, hS, fun t => oT.natCard_cofaces_le_two ho t, rfl⟩

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type} [DecidableEq G] [AddCommGroup G] [Fintype G] {k : Type} [Field k]
  [IsAlgClosed k] [CharZero k] (c : Bichar G k)

omit [Fintype G] [IsAlgClosed k] [CharZero k] in
/-- The simplicial skeleton of the lines used here is the one of the tests of the simplicial
skeletons. -/
theorem lineSkeleton_eq : lineSkeleton c = StateSanity.lineSkeleton c :=
  rfl

section Formula

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

open scoped Classical in
/-- The sum over the 2-cocycles of an oriented triangulation for a bicharacter `c` of a finite
abelian group `G`: the sum over the functions `g` on the triangles with
`g(012) + g(023) = g(123) + g(013)` on every tetrahedron of `|G| ^ v · |G| ^ (-e)`, for `v`
vertices and `e` edges, times the product over the 4-simplices of the values
`c (g(234)) (g(012))` of the bicharacter, inverted on the 4-simplices of sign `-1`. -/
noncomputable def cocycleSum (oT : T.Orientation 4) : k :=
  ∑ᶠ g : {g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G //
      ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2},
    (Fintype.card G : k) ^ T.numVertices *
        ((Fintype.card G : k)⁻¹) ^ Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge *
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3)
        else (c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3))⁻¹

omit [CharZero k] in
/-- Value (every oriented triangulation). In the 2-category of words of finite sets graded by
a finite abelian group `G`, with the simplicial skeleton of the lines, the state sum of an
oriented triangulation, formed with any bases of the positive associator state spaces and
their dual families, is the sum over the 2-cocycles: a state with values in the skeleton is a
function `g` on the triangles, the weights of the vertices, edges and triangles are `|G|`,
`|G|⁻¹` and `1`, and the 10j action is zero unless `g` is a 2-cocycle, when it is the product
of the values of the bicharacter. -/
theorem stateSum_lineSkeleton (oT : T.Orientation 4)
    (e : ∀ (Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (e' : ∀ (Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (hdual : ∀ (Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex) κ i j,
      Γ.pairing (isPrefusion c) (pivotal c) κ (e' Γ κ i) (e Γ κ j) = if i = j then 1 else 0) :
    stateSumWith (isPrefusion c) (pivotal c) (lineSkeleton c) oT e e' =
      cocycleSum c oT := by
  simp only [stateSumWith, State.action_eq_finsum_ite]
  refine (finsum_mul_finsum_finprod_tenJ c (isPrefusion c) oT (fun Γ =>
    ((Bicategory.dim (Deloop G k) k)⁻¹) ^ T.numVertices *
      (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
        ((isPrefusion c).simpleDim (pivotal c) ⟨Γ.obj a, Γ.isSimple_obj a⟩)⁻¹) *
      ∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        (isPrefusion c).dim (pivotal c) (Γ.hom t))
    (fun Γ κ i => e Γ κ i) e' hdual).trans (finsum_congr fun g => ?_)
  rw [dim_deloop, inv_inv, finprod_congr fun a => by rw [simpleDim_eq_card],
    finprod_congr fun t => dim_hom_lineState c (isPrefusion c) g.1 t, finprod_one, mul_one,
    CraneYetter.finprod_const_eq_pow_card]

omit [CharZero k] in
/-- Property (the dual families matter). In the 2-category of words, with the zero vectors of
the negative associator state spaces in the place of the dual families the sum over the
states of a triangulation with a 4-simplex vanishes: the sum depends on these vectors, and
the state sums are its values on the dual families. -/
theorem stateSum_lineSkeleton_zero
    [Nonempty T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex] (oT : T.Orientation 4)
    (e : ∀ (Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ)) :
    stateSumWith (isPrefusion c) (pivotal c) (lineSkeleton c) oT e (fun _ _ _ => 0) =
      0 := by
  refine (finsum_isIn_lineSkeleton c fun Γ =>
    ((Bicategory.dim (Deloop G k) k)⁻¹) ^ T.numVertices *
        (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          ((isPrefusion c).simpleDim (pivotal c) ⟨Γ.obj a, Γ.isSimple_obj a⟩)⁻¹) *
        (∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          (isPrefusion c).dim (pivotal c) (Γ.hom t)) *
      Γ.action (isPrefusion c) (pivotal c) oT (fun κ i => e Γ κ i) fun _ _ => 0).trans
    (finsum_eq_zero_of_forall_eq_zero fun g => mul_eq_zero_of_right _ ?_)
  rw [State.action_eq_finsum_ite]
  exact finsum_finprod_tenJ_lineState_zero c (isPrefusion c) oT g fun κ i =>
    e (lineState c _ g) κ i

end Formula

/-- Value (every oriented triangulation, for the 2-category of words). For the 2-category of
words with the simplicial skeleton of the lines, an oriented triangulation has the sum over
the 2-cocycles as its state sum: bases and dual families exist, and the sum over the states
does not depend on them. -/
theorem isStateSum_lineSkeleton_iff {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (oT : T.Orientation 4)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (z : k) :
    IsStateSum (isPrefusion c) (pivotal c) (lineSkeleton c) oT z ↔ z = cocycleSum c oT := by
  have key : ∀ hS, stateSum (isPrefusion c) (pivotal c) hS hT (lineSkeleton c) oT =
      cocycleSum c oT := fun _ =>
    stateSum_lineSkeleton c oT _ _ fun Γ κ =>
      Γ.pairing_dualFamily (isPrefusion c) (pivotal c) κ (Γ.posBasis (isPrefusion c) κ)
  constructor
  · rintro ⟨hS, _, rfl⟩
    exact key hS
  · rintro rfl
    exact ⟨isSpherical c, hT, (key _).symm⟩

section Sphere

omit [DecidableEq G] [IsAlgClosed k] [CharZero k] in
/-- The sum over the 2-cocycles of the triangulation of the 4-sphere by the boundary of the
5-simplex, with any signs, is `|G|`: six vertices, fifteen edges, `|G| ^ 10` 2-cocycles, and
the values of the bicharacter cancel. -/
theorem cocycleSum_sphereTriangulation (oT : (Manifold.sphereTriangulation 4).Orientation 4) :
    cocycleSum c oT = (Fintype.card G : k) := by
  have hE : Nat.card (TriangulationB.simplexBoundaryB 4).complex.OrdEdge = 15 :=
    CraneYetter.simplexBoundaryB.natCard_ordEdge
  refine (simplexBoundaryB.finsum_mul_finprod_crossing c ⟨oT.sign, oT.boundary_eq_zero⟩
    ((Fintype.card G : k) ^ (TriangulationB.simplexBoundaryB 4).numVertices *
      ((Fintype.card G : k)⁻¹) ^
        Nat.card (TriangulationB.simplexBoundaryB 4).complex.OrdEdge)).trans ?_
  rw [hE]
  change (Fintype.card G : k) ^ 6 * ((Fintype.card G : k)⁻¹) ^ 15 * (Fintype.card G : k) ^ 10 = _
  by_cases hn : (Fintype.card G : k) = 0
  · simp [hn]
  · field_simp

/-- Value (the 4-sphere). The boundary of a 5-simplex, which triangulates the unit sphere of
`ℝ⁵` by the radial projection, is a combinatorial 4-manifold.  For the 2-category of words of
finite sets graded by a finite abelian group `G`, with the interchangers of any bicharacter and
the simplicial skeleton of the lines, it has with any orientation the state sum `|G|` and no
other: the inverse of the dimension `1 / |G|` of the 2-category, and the value `|G|` of the
invariant of Crane, Yetter and Kauffman of the braided category of `G`-graded vector spaces on
the 4-sphere. -/
theorem isStateSum_sphere_iff (oT : (Manifold.sphereTriangulation 4).Orientation 4) (z : k) :
    IsStateSum (isPrefusion c) (pivotal c) (lineSkeleton c) oT z ↔ z = (Fintype.card G : k) := by
  rw [isStateSum_lineSkeleton_iff c oT
      fun t => (CraneYetter.natCard_cofaces_sphereTriangulation t).le,
    cocycleSum_sphereTriangulation]

/-- Example. The boundary of the 5-simplex with the signs that induce the standard orientation
of the 4-sphere, an oriented combinatorial 4-manifold with ordered vertices, has the state sum
`|G|` for the 2-category of words. -/
theorem isStateSum_sphereTriangulationOrientation :
    IsStateSum (isPrefusion c) (pivotal c) (lineSkeleton c)
      (Manifold.sphereTriangulationOrientation 4) (Fintype.card G : k) :=
  (isStateSum_sphere_iff c _ _).2 rfl

/-- Value (the 4-sphere, as a number). For the 2-category of words the state sum of the boundary
of the 5-simplex is `|G|`, with either orientation. -/
theorem stateSum_sphere (hS : (pivotal c).IsSpherical)
    (hT : ∀ t : (Manifold.sphereTriangulation 4).Simplex 3,
      Nat.card {s : (Manifold.sphereTriangulation 4).Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (oT : (Manifold.sphereTriangulation 4).Orientation 4) :
    stateSum (isPrefusion c) (pivotal c) hS hT (lineSkeleton c) oT = (Fintype.card G : k) :=
  (isStateSum_sphere_iff c oT _).1 ⟨hS, hT, rfl⟩

end Sphere

section Triangles

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Value (no tetrahedra). For the 2-category of words with the simplicial skeleton of the
lines and any spherical pivotal structure `S`, the state sum of a triangulation without
tetrahedra is the sum over the functions `g` on the triangles with values in `G` of the
weights of the vertices, of the edges and of the triangles, the dimensions for `S` of the lines
of the values of `g`: the 10j action is the empty product. -/
theorem isStateSum_lineSkeleton_iff_of_card_le_three {P : (semistrict c).PlanarPivotal}
    {S : Pivotal P} (hS : S.IsSpherical) (oT : T.Orientation 4)
    (hT : ∀ s ∈ T.faces, s.card ≤ 3) (z : k) :
    IsStateSum (isPrefusion c) S (lineSkeleton c) oT z ↔
      z = ∑ᶠ g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G,
        (Fintype.card G : k) ^ T.numVertices *
            (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
              ((isPrefusion c).simpleDim S ⟨(lineState c _ g).obj a,
                (lineState c _ g).isSimple_obj a⟩)⁻¹) *
          ∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
            (isPrefusion c).dim S ((lineState c _ g).hom t) := by
  have hno : ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces, s.card ≠ 4 :=
    fun s hs h4 => absurd (hT s hs) (by omega)
  have := isEmpty_ordTetrahedron (K := T.complex.toPreAbstractSimplicialComplex) hno
  have := CraneYetter.isEmpty_ordFourSimplex_of_isEmpty_ordTetrahedron
    (K := T.complex.toPreAbstractSimplicialComplex)
  have key : ∀ e e', stateSumWith (isPrefusion c) S (lineSkeleton c) oT e e' =
      ∑ᶠ g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G,
        (Fintype.card G : k) ^ T.numVertices *
            (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
              ((isPrefusion c).simpleDim S ⟨(lineState c _ g).obj a,
                (lineState c _ g).isSimple_obj a⟩)⁻¹) *
          ∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
            (isPrefusion c).dim S ((lineState c _ g).hom t) := by
    intro e e'
    refine (finsum_isIn_lineSkeleton c fun Γ =>
      ((Bicategory.dim (Deloop G k) k)⁻¹) ^ T.numVertices *
          (∏ᶠ a : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
            ((isPrefusion c).simpleDim S ⟨Γ.obj a, Γ.isSimple_obj a⟩)⁻¹) *
          (∏ᶠ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
            (isPrefusion c).dim S (Γ.hom t)) *
        Γ.action (isPrefusion c) S oT (fun κ i => e Γ κ i) (e' Γ)).trans
      (finsum_congr fun g => ?_)
    rw [State.action, finsum_unique,
      finprod_of_isEmpty (α := T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex), mul_one,
      dim_deloop, inv_inv]
  constructor
  · rintro ⟨_, _, rfl⟩
    exact key _ _
  · rintro rfl
    exact ⟨hS, fun t => absurd ((hT t.1 t.2.1).trans_lt (by norm_num)) t.2.2.not_lt,
      (key _ _).symm⟩

/-- Value (no tetrahedra, the pivotal structure of the 2-category of words). With the pivotal
structure `GradedWords.pivotal c` every line has dimension `1`, so a triangulation without
tetrahedra, with `v` vertices, `e` edges and `t` triangles, has the state sum
`|G| ^ v · |G| ^ (-e) · |G| ^ t`: the number of the functions on the triangles times the
weights of the vertices and of the edges. -/
theorem isStateSum_pivotal_iff_of_card_le_three (oT : T.Orientation 4)
    (hT : ∀ s ∈ T.faces, s.card ≤ 3) (z : k) :
    IsStateSum (isPrefusion c) (pivotal c) (lineSkeleton c) oT z ↔
      z = (Fintype.card G : k) ^ T.numVertices *
          ((Fintype.card G : k)⁻¹) ^
            Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge *
        (Fintype.card G : k) ^
          Nat.card T.complex.toPreAbstractSimplicialComplex.OrdTriangle := by
  have := CraneYetter.finite_ordTriangle_of_finite T.complex.toPreAbstractSimplicialComplex
  rw [isStateSum_lineSkeleton_iff_of_card_le_three c (isSpherical c) oT hT,
    finsum_congr fun g => by
      rw [finprod_congr fun a => by rw [simpleDim_eq_card],
        finprod_congr fun t => dim_hom_lineState c (isPrefusion c) g t,
        CraneYetter.finprod_const_eq_pow_card, ← finprod_congr fun t => one_pow 2],
    ← mul_finsum, finsum_finprod_comp_eq_pow fun _ : G => (1 : k) ^ 2, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_one]

/-- Property (the trivial character). The pivotal structure twisted by the trivial character
is the pivotal structure `GradedWords.pivotal c`, so the two have the same state sums on every
oriented triangulation. -/
theorem isStateSum_pivotalT_one_iff (oT : T.Orientation 4) (z : k) :
    IsStateSum (isPrefusion c) (pivotalT c (1 : AddChar G k) fun _ => one_pow 4)
        (lineSkeleton c) oT z ↔
      IsStateSum (isPrefusion c) (pivotal c) (lineSkeleton c) oT z := by
  have key : ∀ (P Q : (semistrict c).PlanarPivotal) (_ : P = Q) (S : Pivotal P)
      (S' : Pivotal Q), HEq S S' →
      (IsStateSum (isPrefusion c) S (lineSkeleton c) oT z ↔
        IsStateSum (isPrefusion c) S' (lineSkeleton c) oT z) := by
    rintro P _ rfl S S' h
    rw [eq_of_heq h]
  exact key _ _ (planarMonoidalT_one c) _ _ (pivotalT_one_heq c)

variable (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1)

/-- Value (the weights of the triangles). For a character `χ` of `G` whose fourth power is
`1`, the 2-category of words has the pivotal structure `GradedWords.pivotalT c χ hχ`, with the
units and counits of the adjunctions of the words twisted by `χ`; it is spherical, and the
line of `g` has the dimension `χ g ^ 2 = ±1`.  With it a triangulation without tetrahedra, with
`v` vertices, `e` edges and `t` triangles, has the state sum
`|G| ^ v · |G| ^ (-e) · (∑_g χ g ^ 2) ^ t`: every triangle contributes the dimension of its
1-morphism. -/
theorem isStateSum_pivotalT_iff_of_card_le_three (oT : T.Orientation 4)
    (hT : ∀ s ∈ T.faces, s.card ≤ 3) (z : k) :
    IsStateSum (isPrefusion c) (pivotalT c χ hχ) (lineSkeleton c) oT z ↔
      z = (Fintype.card G : k) ^ T.numVertices *
          ((Fintype.card G : k)⁻¹) ^
            Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge *
        (∑ g : G, χ g ^ 2) ^
          Nat.card T.complex.toPreAbstractSimplicialComplex.OrdTriangle := by
  have := CraneYetter.finite_ordTriangle_of_finite T.complex.toPreAbstractSimplicialComplex
  rw [isStateSum_lineSkeleton_iff_of_card_le_three c (isSpherical_pivotalT c χ hχ) oT hT,
    finsum_congr fun g => by
      rw [finprod_congr fun a => by rw [simpleDimT_eq_card],
        finprod_congr fun t => dimT_hom_lineState c χ hχ (isPrefusion c) g t,
        CraneYetter.finprod_const_eq_pow_card],
    ← mul_finsum, finsum_finprod_comp_eq_pow fun g : G => χ g ^ 2]

end Triangles

section TwoSphere

/-- The simplices of the triangulation of the 2-sphere by the boundary of the tetrahedron have
at most three vertices. -/
theorem card_le_three_sphereTriangulation :
    ∀ s ∈ (Manifold.sphereTriangulation 2).faces, s.card ≤ 3 :=
  fun _ hs => TriangulationB.simplexBoundaryB.card_le_three hs

/-- The triangulation of the 2-sphere by the boundary of the tetrahedron has no 4-simplex. -/
instance isEmpty_simplex_four_sphereTriangulation :
    IsEmpty ((Manifold.sphereTriangulation 2).Simplex 4) :=
  TriangulationB.isEmpty_simplex_of_card_le fun s hs =>
    (card_le_three_sphereTriangulation s hs).trans (by norm_num)

/-- Value (the 2-sphere). The boundary of the tetrahedron, which triangulates the unit sphere
of `ℝ³` with four vertices, six edges and four triangles, has with the pivotal structure of
the 2-category of words the state sum `|G| ^ 4 · |G| ^ (-6) · |G| ^ 4 = |G| ^ 2` and no
other. -/
theorem isStateSum_pivotal_sphere_two_iff (oT : (Manifold.sphereTriangulation 2).Orientation 4)
    (z : k) :
    IsStateSum (isPrefusion c) (pivotal c) (lineSkeleton c) oT z ↔
      z = (Fintype.card G : k) ^ 2 := by
  rw [isStateSum_pivotal_iff_of_card_le_three c oT card_le_three_sphereTriangulation]
  change z = (Fintype.card G : k) ^ 4 * ((Fintype.card G : k)⁻¹) ^
      Nat.card (TriangulationB.simplexBoundaryB 2).complex.OrdEdge *
    (Fintype.card G : k) ^ Nat.card (TriangulationB.simplexBoundaryB 2).complex.OrdTriangle ↔ _
  rw [TriangulationB.simplexBoundaryB.natCard_ordEdge_two,
    TriangulationB.simplexBoundaryB.natCard_ordTriangle_two]
  by_cases hn : (Fintype.card G : k) = 0
  · simp [hn]
  · rw [show (Fintype.card G : k) ^ 4 * ((Fintype.card G : k)⁻¹) ^ 6 * (Fintype.card G : k) ^ 4 =
      (Fintype.card G : k) ^ 2 from by field_simp]

/-- Value (the weights of the triangles, on the 2-sphere). Let `χ` be a character of `G`
whose fourth power is `1` and whose square is not: one of the lines has the dimension `-1`.
With the pivotal structure twisted by `χ` the boundary of the tetrahedron has the state sum
`0` and no other, because the weights `χ g ^ 2` of every triangle add up to zero; without the
weights of the triangles the sum would be `|G| ^ 2`, as for the pivotal structure
`GradedWords.pivotal c`. -/
theorem isStateSum_pivotalT_sphere_two_iff (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1) {g : G}
    (hg : χ g ^ 2 ≠ 1) (oT : (Manifold.sphereTriangulation 2).Orientation 4) (z : k) :
    IsStateSum (isPrefusion c) (pivotalT c χ hχ) (lineSkeleton c) oT z ↔ z = 0 := by
  rw [isStateSum_pivotalT_iff_of_card_le_three c χ hχ oT card_le_three_sphereTriangulation,
    sum_sq_addChar_eq_zero χ hg]
  change z = _ * 0 ^ Nat.card (TriangulationB.simplexBoundaryB 2).complex.OrdTriangle ↔ _
  rw [TriangulationB.simplexBoundaryB.natCard_ordTriangle_two, zero_pow (by norm_num), mul_zero]

/-- Example (a line of dimension `-1`). For the group `ℤ/4`, any bicharacter with values in
`ℂ` and the character `χ(j) = i ^ j`, the line of `1` has the dimension `χ(1) ^ 2 = -1`, and
the boundary of the tetrahedron with its only orientation of dimension four, the empty family
of signs, has the state sum `0` for the pivotal structure twisted by `χ`. -/
theorem isStateSum_pivotalT_stdAddChar (c : Bichar (ZMod 4) ℂ) :
    IsStateSum (isPrefusion c) (pivotalT c ZMod.stdAddChar stdAddChar_pow_four)
      (lineSkeleton c)
      (TriangulationB.Orientation.ofIsEmptySimplex (Manifold.sphereTriangulation 2) 4) 0 :=
  (isStateSum_pivotalT_sphere_two_iff c _ _ stdAddChar_one_sq_ne_one _ _).2 rfl

/-- Example. For the group `ℤ/4` and any bicharacter with values in `ℂ`, the boundary of the
tetrahedron has the state sum `16` for the pivotal structure of the 2-category of words. -/
theorem isStateSum_pivotal_sphere_two (c : Bichar (ZMod 4) ℂ) :
    IsStateSum (isPrefusion c) (pivotal c) (lineSkeleton c)
      (TriangulationB.Orientation.ofIsEmptySimplex (Manifold.sphereTriangulation 2) 4) 16 :=
  (isStateSum_pivotal_sphere_two_iff c _ _).2 (by rw [ZMod.card]; norm_num)

/-- Value (the 2-sphere, as a number). With a character `χ` whose square is not trivial the
weights of the triangles make the state sum of the boundary of the tetrahedron vanish. -/
theorem stateSum_pivotalT_sphere_two (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1) {g : G}
    (hg : χ g ^ 2 ≠ 1) (hS : (pivotalT c χ hχ).IsSpherical)
    (hT : ∀ t : (Manifold.sphereTriangulation 2).Simplex 3,
      Nat.card {s : (Manifold.sphereTriangulation 2).Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (oT : (Manifold.sphereTriangulation 2).Orientation 4) :
    stateSum (isPrefusion c) (pivotalT c χ hχ) hS hT (lineSkeleton c) oT = 0 :=
  (isStateSum_pivotalT_sphere_two_iff c χ hχ hg oT _).1 ⟨hS, hT, rfl⟩

end TwoSphere

end Words

section SeveralSimples

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P}
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}

/-- Value (graphs). For every spherical prefusion 2-category, a triangulation without triangles,
with `v` vertices and `e` edges, has as sum over the states `dim(C) ^ (-v) · (∑ 1 / d(A)) ^ e`,
the sum over all the objects `A` of the skeleton. -/
theorem stateSum_eq_of_card_le_two [CharZero k] (hS : S.IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) (ω : Skeleton M)
    [Fintype ω.obj] (oT : T.Orientation 4) (h2 : ∀ s ∈ T.faces, s.card ≤ 2) :
    stateSum h S hS hT ω oT = ((Bicategory.dim B k)⁻¹) ^ T.numVertices *
      (∑ A : ω.obj, (h.simpleDim S ⟨A.1, ω.isSimple_of_mem A.2⟩)⁻¹) ^
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge := by
  rw [(isStateSum_iff_of_card_le_two ω oT h2 hS _).1 ⟨hS, hT, rfl⟩, finsum_eq_sum_of_fintype]

end SeveralSimples

section Pauli

variable {G : Type} [DecidableEq G] [AddCommGroup G] [Fintype G] {k : Type} [Field k]
  [IsAlgClosed k] [CharZero k] (b : Bichar G k)

/-- Value (two components, two classes in each). In the 2-category of words with two Pauli
involutions, whose dimension is `1 / (2 |G|)` and whose four classes of simple objects have
`d = 8 |G|` for the trivial character, a graph with `v` vertices and `e` edges has the state sum
`(2 |G|) ^ v · (2 |G|) ^ (-e)`: every edge carries four labels of weight `1 / (8 |G|)`. -/
theorem stateSum_pauli_of_card_le_two {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (hS : (Pauli.pivotal b (1 : AddChar (ZMod 8 × ZMod 2) k)).IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (oT : T.Orientation 4) (h2 : ∀ s ∈ T.faces, s.card ≤ 2) :
    stateSum (Pauli.isPrefusion b) (Pauli.pivotal b 1) hS hT (Pauli.classSkeleton b) oT =
      (2 * (Fintype.card G : k)) ^ T.numVertices *
        ((2 * (Fintype.card G : k))⁻¹) ^
          Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge := by
  classical
  let e := Pauli.classSkeletonObjEquiv b
  let _ := Fintype.ofEquiv _ e
  rw [stateSum_eq_of_card_le_two hS hT _ oT h2, Pauli.dim_eq b, inv_inv, ← e.sum_comp]
  congr 2
  simp only [Pauli.simpleDim_eq, AddChar.one_apply, one_pow, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  field_simp
  norm_num

/-- Value (object dimension `-1`). With a character `χ` such that `χ (1, 0) ^ 4 = -1`, two of the
four objects of the skeleton have dimension `-1` and two have dimension `1`, so a graph with an
edge has the state sum `0`; without the dimensions of the objects it would be as for the trivial
character. -/
theorem stateSum_pauli_neg_of_card_le_two (χ : AddChar (ZMod 8 × ZMod 2) k)
    (hχ : χ (1, 0) ^ 4 = -1) {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (hS : (Pauli.pivotal b χ).IsSpherical)
    (hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (oT : T.Orientation 4) (h2 : ∀ s ∈ T.faces, s.card ≤ 2)
    (hE : Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge ≠ 0) :
    stateSum (Pauli.isPrefusion b) (Pauli.pivotal b χ) hS hT (Pauli.classSkeleton b) oT = 0 := by
  classical
  let e := Pauli.classSkeletonObjEquiv b
  let _ := Fintype.ofEquiv _ e
  rw [stateSum_eq_of_card_le_two hS hT _ oT h2, ← e.sum_comp]
  simp only [Pauli.simpleDim_eq, mul_inv, ← Finset.sum_mul]
  rw [show ∑ p, (χ ((e p).1.as + (e p).1.as) ^ 2)⁻¹ = 0 from Pauli.sum_inv_sq_char_rep χ hχ,
    zero_mul, zero_pow hE, mul_zero]

/-- Value (the circle). The boundary of the triangle, with three vertices and three edges, has
the state sum `1` for the trivial character and `0` for a character with objects of dimension
`-1`. -/
theorem stateSum_pauli_circle
    [IsEmpty ((TriangulationB.simplexBoundaryB 1).Simplex 4)]
    (χ : AddChar (ZMod 8 × ZMod 2) k) (hχ : χ (1, 0) ^ 4 = -1)
    (hT : ∀ t : (TriangulationB.simplexBoundaryB 1).Simplex 3,
      Nat.card {s : (TriangulationB.simplexBoundaryB 1).Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (oT : (TriangulationB.simplexBoundaryB 1).Orientation 4) :
    stateSum (Pauli.isPrefusion b) (Pauli.pivotal b 1) (Pauli.isSpherical b 1) hT
        (Pauli.classSkeleton b) oT = 1 ∧
      stateSum (Pauli.isPrefusion b) (Pauli.pivotal b χ) (Pauli.isSpherical b χ) hT
        (Pauli.classSkeleton b) oT = 0 := by
  have h2 : ∀ s ∈ (TriangulationB.simplexBoundaryB 1).faces, s.card ≤ 2 :=
    fun _ hs => TriangulationB.simplexBoundaryB.card_le_two hs
  rw [stateSum_pauli_of_card_le_two b _ hT oT h2,
    stateSum_pauli_neg_of_card_le_two b χ hχ _ hT oT h2
      (by rw [TriangulationB.simplexBoundaryB.natCard_ordEdge_one]; norm_num),
    TriangulationB.simplexBoundaryB.natCard_ordEdge_one]
  refine ⟨?_, rfl⟩
  change (2 * (Fintype.card G : k)) ^ 3 * _ = 1
  field_simp

/-- Example. Over the trivial group and the complex numbers the circle has the state sums `1` and
`0` for the two spherical structures, so the hypotheses above can be met. -/
theorem exists_stateSum_pauli_circle :
    ∃ (oT : (TriangulationB.simplexBoundaryB 1).Orientation 4)
      (χ : AddChar (ZMod 8 × ZMod 2) ℂ),
      IsStateSum (Pauli.isPrefusion (Bichar.trivial (ZMod 1) ℂ)) (Pauli.pivotal _ 1)
        (Pauli.classSkeleton (Bichar.trivial (ZMod 1) ℂ)) oT 1 ∧
      IsStateSum (Pauli.isPrefusion (Bichar.trivial (ZMod 1) ℂ)) (Pauli.pivotal _ χ)
        (Pauli.classSkeleton (Bichar.trivial (ZMod 1) ℂ)) oT 0 := by
  obtain ⟨χ, hχ⟩ := Pauli.exists_char (k := ℂ)
  have hemp : IsEmpty ((TriangulationB.simplexBoundaryB 1).Simplex 4) :=
    TriangulationB.isEmpty_simplex_of_card_le fun s hs =>
      (TriangulationB.simplexBoundaryB.card_le_two hs).trans (by norm_num)
  have hT : ∀ t : (TriangulationB.simplexBoundaryB 1).Simplex 3,
      Nat.card {s : (TriangulationB.simplexBoundaryB 1).Simplex 4 // t.1 ⊆ s.1} ≤ 2 :=
    fun t => absurd (t.2.2.symm.le.trans (TriangulationB.simplexBoundaryB.card_le_two t.2.1))
      (by norm_num)
  obtain ⟨h1, h0⟩ := stateSum_pauli_circle (Bichar.trivial (ZMod 1) ℂ) χ hχ hT
    (TriangulationB.Orientation.ofIsEmptySimplex _ 4)
  exact ⟨_, χ, ⟨Pauli.isSpherical _ 1, hT, h1.symm⟩, ⟨Pauli.isSpherical _ χ, hT, h0.symm⟩⟩

/-- Value (1-morphisms of dimension `2`). In the 2-category of words with two Pauli involutions
the simple 1-morphisms between objects of different classes in one component have dimension `2`.
For the trivial character the boundary of the tetrahedron, with four vertices of weight `2 |G|`,
six edges and four triangles, has the state sum `41 / 16 · |G| ^ 2` and no other. -/
theorem isStateSum_pauli_sphere_two_iff (oT : (Manifold.sphereTriangulation 2).Orientation 4)
    (z : k) :
    IsStateSum (Pauli.isPrefusion b) (Pauli.pivotal b 1) (Pauli.classSkeleton b) oT z ↔
      z = 41 / 16 * (Fintype.card G : k) ^ 2 := by
  let K := (Manifold.sphereTriangulation 2).complex.toPreAbstractSimplicialComplex
  have := isEmpty_ordTetrahedron (K := K)
    fun s hs h4 => absurd (card_le_three_sphereTriangulation s hs) (by omega)
  have := CraneYetter.isEmpty_ordFourSimplex_of_isEmpty_ordTetrahedron (K := K)
  have hT (t : (Manifold.sphereTriangulation 2).Simplex 3) :
      Nat.card {s : (Manifold.sphereTriangulation 2).Simplex 4 // t.1 ⊆ s.1} ≤ 2 := by simp
  have key : stateSum (Pauli.isPrefusion b) (Pauli.pivotal b 1) (Pauli.isSpherical b 1) hT
      (Pauli.classSkeleton b) oT = 41 / 16 * (Fintype.card G : k) ^ 2 := by
    have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [stateSum, stateSumWith, finsum_congr fun Γ => by
        rw [State.action, finsum_unique, finprod_of_isEmpty (α := K.OrdFourSimplex), mul_one,
          mul_assoc],
      ← mul_finsum]
    refine (congrArg _ (Pauli.finsum_isIn_classSkeleton_simplexBoundaryB b)).trans ?_
    change ((Bicategory.dim (Pauli G k) k)⁻¹) ^ 4 * _ = _
    rw [Pauli.dim_eq b, inv_inv]
    field_simp
    norm_num
  exact ⟨fun ⟨_, _, h⟩ => h.trans key, fun h => ⟨Pauli.isSpherical b 1, hT, h.trans key.symm⟩⟩

end Pauli

end DouglasReutter.InvariantSanity

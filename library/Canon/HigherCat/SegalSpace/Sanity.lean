import Canon.HigherCat.SegalSpace
import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.HigherCat.ArrowPoints
import Canon.Lemmas.HigherCat.BoundarySegal
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.PartitionSpace
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.IsoNerve
import Canon.Lemmas.HigherCat.IsoNerveSegal
import Canon.Lemmas.HigherCat.IsoNerveArrows
import Canon.Lemmas.HigherCat.IsoNerveComplete
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.PathArrow
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherCat.SegalPasting
import Canon.Lemmas.HigherCat.IdentityInvertible
import Canon.Lemmas.HigherCat.ToInvSpace

/-!
# Tests of Segal spaces

The notions of `Canon.HigherCat.SegalSpace` are tested on simplicial spaces with discrete levels:
a simplicial set `X` gives the simplicial space `X ⋙ SimplicialObject.const (Type u)`, whose
level `n` is the constant simplicial set on the set of `n`-simplices of `X`. For the nerve of a
category this is the basic example of a Segal space: its spaces of arrows are the sets of arrows
of the category, composition of homotopy classes is composition in the category, and the
invertible arrows are the isomorphisms.

A second family of examples, with levels that are not discrete, are the constant simplicial
spaces: the constant simplicial space on a simplicial set `K` is a Segal space exactly when `K`
is a Kan complex, and every arrow of it is invertible. For the nerve of a group `G`, whose only
vertex has the elements of `G` as loops, the classes of arrows from the vertex to itself
correspond to the elements of `G`: a point of a space of arrows is an arrow together with paths
of objects, and its class depends on these paths. More generally every simplicial space with
Kan levels whose structure maps are all weak homotopy equivalences is a Segal space, which
gives a Segal space whose Segal squares are not pullback squares: the Segal condition is a
condition on homotopy pullbacks.

A third example is the classification diagram `N(C, Iso C)` of a category `C`. Its level `n` is
the nerve of the groupoid of the chains of `n` arrows of `C` and their isomorphisms; chains glue
strictly, and the map sending a chain to its first vertex is a Kan fibration. The nerve of `C`
with discrete levels maps to it by weak homotopy equivalences on all spaces of arrows, and such
a map of Segal spaces preserves and reflects invertible arrows: the invertible arrows of the
classification diagram are the isomorphisms of `C`. When every arrow of `C` is an isomorphism
all the structure maps are weak homotopy equivalences, and every arrow is then invertible. The
path components of its spaces of arrows are the arrows of `C`; for a group, viewed as a
category with one object, the space of all arrows is connected, while the space of arrows from
the object to itself has one path component for each element of the group: a space of arrows
between two points records paths in level `0`.

For Kan levels the Segal condition is also given in the other forms of the literature: it is
enough to ask it for one arrow at a time; it says that the Segal maps from `X_m` to the spaces
of chains of `m` composable arrows are weak homotopy equivalences, so that a chain of arrows
has a contractible space of composites; and when the first vertex maps are Kan fibrations the
homotopy fibre products may be replaced by fibre products.

Some properties are proved for every simplicial space: a triangle is a composition witness for
its three edges, identity arrows are invertible, and so the degeneracy map `X_0 ⟶ X_1` factors
through the space of invertible arrows in exactly one way. Others are proved for all simplicial
spaces whose levels are Kan complexes: the sets of homotopy classes of arrows and their
composites depend on the objects only up to paths, invertibility of an arrow depends only on
its path component in `X_1`, and the space of invertible arrows is a union of path components.
Finally, in every Segal space the composition relation is an
operation: two composable homotopy classes of arrows have exactly one composite, and this
composition is associative; and as soon as level `0` is a Kan complex the classes of the
identity arrows are left and right units. There the invertible arrows are also described as in
the source's computation of the space of invertible arrows, through tetrahedra: an arrow of a
Segal space is invertible exactly when, up to a path in `X_1`, it is the edge `01` of a
tetrahedron whose edges `02` and `13` are joined by paths to identity arrows.

Three tests set these notions against completeness, which `Canon.HigherCat.CompleteSegalSpace`
defines through the map from level `0` to the space of invertible arrows. With discrete levels
a simplicial set is complete exactly when it is strict Segal and its invertible arrows are its
degenerate edges. The nerve of the category with two objects and exactly one arrow between any
two of them is a Segal space that is not complete. Its classification diagram, whose level `k`
is the nerve of the groupoid of functors from `[k]` to that category, is complete although its
invertible arrows are not only the identity arrows: there the map from level `0` to the space
of invertible arrows is a weak homotopy equivalence and no isomorphism. The further tests of
completeness are in `Canon.HigherCat.CompleteSegalSpace.Sanity`.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

/-! ### The Segal condition -/

/-- The nerve of a category, viewed as a simplicial space with discrete levels, is a Segal
space. -/
theorem isSegalSpace_nerve_comp_discrete (C : Type u) [Category.{v} C] :
    IsSegalSpace (nerve C ⋙ SimplicialObject.const (Type (max u v))) :=
  ⟨fun _ => discrete_kanComplex _,
    (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (nerve C)).2 inferInstance⟩

/-- A simplicial set, viewed as a simplicial space with discrete levels, is a Segal space
exactly when it is strict Segal: every simplex is determined by its spine, and every path of
edges is the spine of a simplex, as in the nerve of a category. -/
theorem isSegalSpace_comp_discrete_iff (X : SSet.{u}) :
    IsSegalSpace (X ⋙ SimplicialObject.const (Type u)) ↔ X.IsStrictSegal :=
  ⟨fun h => (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal X).1 h.2, fun h =>
    ⟨fun _ => discrete_kanComplex _,
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal X).2 h⟩⟩

/-- The inner horn `Λ[2, 1]`, two composable arrows without a composite, is not a Segal space
when viewed as a simplicial space with discrete levels. -/
theorem not_isSegalSpace_horn_comp_discrete :
    ¬ IsSegalSpace ((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u)) :=
  fun h => not_isStrictSegal_horn_two_one ((isSegalSpace_comp_discrete_iff _).1 h)

/-- The boundary `∂Δ[3]` of the tetrahedron, viewed as a simplicial space with discrete levels, is
not a Segal space, although two composable edges of it are two sides of exactly one triangle: the
Segal condition concerns the longer chains of arrows too. -/
theorem not_isSegalSpace_boundary_three_comp_discrete :
    ¬ IsSegalSpace ((∂Δ[3] : SSet.{u}) ⋙ SimplicialObject.const (Type u)) :=
  fun h => not_isStrictSegal_boundary_three ((isSegalSpace_comp_discrete_iff _).1 h)

/-- All levels of a Segal space are Kan complexes, not only level `0`. In the simplicial space of
partitions, whose level `n` is the nerve of the ordered set of the equivalence relations on
`{0, …, n}`, level `0` is a point and all Segal squares are homotopy pullback squares, but level
`1`, where the edge from the finer to the coarser partition of `{0, 1}` has no inverse, is not a
Kan complex. -/
theorem not_isSegalSpace_partitionSpace : ¬ IsSegalSpace partitionSpace :=
  fun h => not_kanComplex_partitionSpace_one (h.1 1)

/-- In a Segal space, the first instance of the Segal condition: the square formed by the faces
`d₂` and `d₀` from level `2` to level `1` and the faces `d₀` and `d₁` from level `1` to level
`0` is a homotopy pullback square. -/
theorem IsSegalSpace.isHomotopyPullback_δ {X : SimplicialObject SSet.{u}} (h : IsSegalSpace X) :
    IsHomotopyPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) := by
  have e₁ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  have e₃ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  have e₄ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  have h11 := h.2 1 1
  rw [e₁, e₂, e₃, e₄] at h11
  exact h11

/-- A simplicial space whose levels are Kan complexes and all of whose structure maps are weak
homotopy equivalences is a Segal space: each Segal square has two parallel sides that are weak
homotopy equivalences. -/
theorem isSegalSpace_of_isWeakEquivalence_map (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (h : ∀ {m n : SimplexCategory} (θ : m ⟶ n), IsWeakEquivalence (X.map θ.op)) :
    IsSegalSpace X := ⟨hX, fun m n => by
  have := hX m
  have := hX n
  have := hX 0
  exact .of_isWeakEquivalence_lift (map_subinterval_comp_map_const X m n)
    (isWeakEquivalence_hoPullback_lift_of_isWeakEquivalence _ (h _) (h _))⟩

/-- The Segal condition asks for homotopy pullback squares, not for pullback squares: there is
a Segal space whose Segal squares are not all pullback squares. The example replaces every set
of simplices of the horn `Λ[2, 1]` by the nerve of the codiscrete category on it, a contractible
Kan complex: all structure maps are then weak homotopy equivalences, while on vertices the
Segal squares are those of the horn, which is not strict Segal. -/
theorem exists_isSegalSpace_and_not_isPullback :
    ∃ X : SimplicialObject SSet.{u}, IsSegalSpace X ∧
      ¬ ∀ m n : ℕ, IsPullback
        (X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
        (X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  refine ⟨(Λ[2, 1] : SSet.{u}) ⋙ Codiscrete.functorToCat ⋙ nerveFunctor, ?_, fun H => ?_⟩
  · refine isSegalSpace_of_isWeakEquivalence_map _ (fun m => kanComplex_nerve_codiscrete _)
      fun {m n} θ => ?_
    have : Nonempty ((Λ[2, 1] : SSet.{u}).obj (op n)) := ⟨SSet.horn.const 0 1 0 (op n)⟩
    exact isWeakEquivalence_nerveMap_functorOfFun _
  · refine not_isSegalSpace_horn_comp_discrete.{u} ⟨fun _ => discrete_kanComplex _,
      fun m n => ?_⟩
    exact (isHomotopyPullback_comp_discrete_iff _ _ _ _ _).2
      (isPullback_of_isPullback_nerveMap_functorOfFun (H m n))

/-! ### The Segal condition through chains of arrows -/

/-- For a simplicial space whose levels are Kan complexes, the Segal condition can be checked
one arrow at a time: it holds as soon as, for every `m`, level `m + 1` is the homotopy fibre
product over level `0` of level `m` (the front face) and level `1` (the last edge). -/
theorem isSegalSpace_iff_forall_isHomotopyPullback_one (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    IsSegalSpace X ↔ ∀ m : ℕ, IsHomotopyPullback
      (X.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
      (X.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) :=
  ⟨fun h m => h.2 m 1, fun h =>
    ⟨hX, fun m n => isHomotopyPullback_subinterval_of_forall_one X hX h m n⟩⟩

/-- The space of chains of `m + 1` composable arrows of a simplicial space `X`: the iterated
homotopy fibre product `X_1 ×ʰ_{X_0} ⋯ ×ʰ_{X_0} X_1` with `m + 1` factors, bracketed to the
left, each arrow ending where the next one starts up to a path in `X_0`. It comes with its map
to `X_0` that takes the target of the last arrow. -/
noncomputable def chainSpace (X : SimplicialObject SSet.{u}) : ℕ → (P : SSet.{u}) × (P ⟶ X _⦋0⦌)
  | 0 => ⟨X _⦋1⦌, X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op⟩
  | m + 1 => ⟨hoPullback (chainSpace X m).2 (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op),
      hoPullback.snd _ _ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op⟩

/-- The Segal map of level `m + 1` of a simplicial space `X`, from `X_{m+1}` to the space of
chains of `m + 1` composable arrows: it sends a simplex to the chain of its edges `(0, 1)`,
…, `(m, m + 1)`, with constant paths. It is defined by recursion, the chain of a simplex
being the chain of its front face followed by its last edge, together with the fact that the
target of the last arrow of the chain is the last vertex of the simplex. -/
noncomputable def segalMap (X : SimplicialObject SSet.{u}) : (m : ℕ) →
    {φ : X _⦋m + 1⦌ ⟶ (chainSpace X m).1 //
      φ ≫ (chainSpace X m).2 = X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op}
  | 0 => ⟨𝟙 _, Category.id_comp _⟩
  | m + 1 => ⟨hoPullback.lift
      (a := X.map (SimplexCategory.subinterval (n := m + 1 + 1) 0 (m + 1) (by omega)).op ≫
        (segalMap X m).1)
      (b := X.map (SimplexCategory.subinterval (n := m + 1 + 1) (m + 1) 1 le_rfl).op)
      (by rw [Category.assoc, (segalMap X m).2]
          exact map_subinterval_comp_map_const X (m + 1) 1), by
    change hoPullback.lift _ ≫ hoPullback.snd _ _ ≫ _ = _
    rw [hoPullback.lift_snd_assoc, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i : 3
    apply Fin.ext
    change 1 + (m + 1) = m + 1 + 1
    omega⟩

/-- The spaces of chains of arrows of a simplicial space with Kan levels are Kan complexes. -/
theorem kanComplex_chainSpace (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (m : ℕ) : SSet.KanComplex (chainSpace X m).1 := by
  have := hX 0
  have := hX 1
  induction m with
  | zero => exact hX 1
  | succ m ih => exact kanComplex_hoPullback _ _

/-- The Segal map of level `m + 2` is the comparison map of the Segal square of the front
`(m + 1)`-face and the last edge, followed by the Segal map of level `m + 1` on the front
face. -/
theorem segalMap_succ (X : SimplicialObject SSet.{u}) (m : ℕ) :
    (segalMap X (m + 1)).1 = hoPullback.lift (map_subinterval_comp_map_const X (m + 1) 1) ≫
      hoPullback.map (segalMap X m).1 (𝟙 (X _⦋1⦌)) (𝟙 (X _⦋0⦌))
        (by rw [Category.comp_id]; exact (segalMap X m).2.symm) (by simp) :=
  hoPullback.hom_ext (by simp [segalMap]) (by simp [segalMap])
    (by simp [segalMap, reassoc_of% (segalMap X m).2])

/-- For a simplicial space `X` whose levels are Kan complexes, the Segal condition says that
every Segal map `X_{m+1} ⟶ X_1 ×ʰ_{X_0} ⋯ ×ʰ_{X_0} X_1`, sending a simplex to the chain of its
consecutive edges, is a weak homotopy equivalence. -/
theorem isSegalSpace_iff_forall_isWeakEquivalence_segalMap (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    IsSegalSpace X ↔ ∀ m : ℕ, IsWeakEquivalence (segalMap X m).1 := by
  have := hX 0
  have := hX 1
  have key : ∀ m : ℕ, IsWeakEquivalence (segalMap X m).1 →
      ∀ (hf : X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op ≫ 𝟙 (X _⦋0⦌) =
          (segalMap X m).1 ≫ (chainSpace X m).2)
        (hg : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ 𝟙 (X _⦋0⦌) =
          𝟙 (X _⦋1⦌) ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op),
        IsWeakEquivalence (hoPullback.map (segalMap X m).1 (𝟙 (X _⦋1⦌)) (𝟙 (X _⦋0⦌)) hf hg) := by
    intro m hm hf hg
    have := hX (m + 1)
    have := kanComplex_chainSpace X hX m
    exact isWeakEquivalence_hoPullback_map hm (isWeakEquivalence_id _) hf hg
  constructor
  · intro h m
    induction m with
    | zero => exact isWeakEquivalence_id _
    | succ m ih =>
      rw [segalMap_succ]
      have := hX (m + 1)
      exact (h.2 (m + 1) 1).isWeakEquivalence_lift.comp (key m ih _ _)
  · intro h
    rw [isSegalSpace_iff_forall_isHomotopyPullback_one X hX]
    intro m
    cases m with
    | zero =>
      have key₀ : ∀ (a : X _⦋0 + 1⦌ ⟶ X _⦋0⦌) (b : X _⦋0 + 1⦌ ⟶ X _⦋1⦌) (f : X _⦋0⦌ ⟶ X _⦋0⦌),
          a = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op → b = 𝟙 _ → f = 𝟙 _ →
          IsHomotopyPullback a b f (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
        rintro a b f rfl rfl rfl
        exact .of_isWeakEquivalence_lift (by simp) (isWeakEquivalence_hoPullback_lift_id_left _)
      refine key₀ _ _ _ ?_ ?_ ?_
      · congr 2
        ext i : 3
        apply Fin.ext
        simp [SimplexCategory.subinterval, SimplexCategory.mkHom]
      · have e : SimplexCategory.subinterval (n := 0 + 1) 0 1 le_rfl = 𝟙 ⦋1⦌ := by
          ext i : 3
          rfl
        rw [e]
        exact X.map_id _
      · rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0))]
        exact X.map_id _
    | succ m =>
      have := hX (m + 1)
      refine .of_isWeakEquivalence_lift (map_subinterval_comp_map_const X (m + 1) 1) ?_
      have h' := h (m + 1)
      rw [segalMap_succ] at h'
      exact IsWeakEquivalence.of_comp_right (key m (h m) _ _) h'

/-- In a Segal space a chain of composable arrows has a contractible space of composites: the
homotopy fibre of the Segal map over every chain is weakly contractible, its map to the point
being a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_snd_segalMap_of_isSegalSpace (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (m : ℕ) (c : ((chainSpace X m).1) _⦋0⦌) :
    IsWeakEquivalence (hoPullback.snd (segalMap X m).1
      (SSet.const c : Δ[0] ⟶ (chainSpace X m).1)) := by
  have := h.1 (m + 1)
  have := kanComplex_chainSpace X h.1 m
  have := kanComplex_stdSimplex_zero.{u}
  exact isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
    ((isSegalSpace_iff_forall_isWeakEquivalence_segalMap X h.1).1 h m) _

open HomotopicalAlgebra SSet.modelCategoryQuillen Limits in
/-- When level `0` of a simplicial space is a Kan complex and the first vertex maps
`X_n ⟶ X_0` are Kan fibrations, as for a Reedy fibrant simplicial space, homotopy fibre products
over `X_0` can be replaced by fibre products: the Segal condition then says that the maps from
`X_{m+n}` to the fibre product of `X_m` and `X_n` over `X_0` are weak homotopy equivalences. -/
theorem isSegalSpace_iff_isWeakEquivalence_pullback_lift (X : SimplicialObject SSet.{u})
    (h₀ : SSet.KanComplex (X _⦋0⦌))
    (hX : ∀ n : ℕ, Fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) :
    IsSegalSpace X ↔ ∀ m n : ℕ, IsWeakEquivalence (pullback.lift
      (X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      (X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      (map_subinterval_comp_map_const X m n)) := by
  have hK : ∀ n : ℕ, SSet.KanComplex (X _⦋n⦌) := fun n => by
    have := hX n
    exact isFibrant_of_fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
  have key : ∀ m n : ℕ, IsWeakEquivalence (hoPullback.lift
      (pullback.condition (f := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
        (g := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op))) := fun m n => by
    have := hX n
    exact isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback _ _).flip
  have e : ∀ m n : ℕ, hoPullback.lift (map_subinterval_comp_map_const X m n) =
      pullback.lift _ _ (map_subinterval_comp_map_const X m n) ≫ hoPullback.lift
        (pullback.condition (f := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
          (g := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) := fun m n => by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _).symm (pullback.lift_snd _ _ _).symm
  constructor
  · intro h m n
    have := hK m
    have := hK n
    have hw := (h.2 m n).isWeakEquivalence_lift
    rw [e] at hw
    exact IsWeakEquivalence.of_comp_right (key m n) hw
  · intro h
    refine ⟨hK, fun m n => ?_⟩
    have := hK m
    have := hK n
    refine .of_isWeakEquivalence_lift (map_subinterval_comp_map_const X m n) ?_
    rw [e]
    exact (h m n).comp (key m n)

/-! ### Spaces of arrows -/

/-- In the nerve of a category `C`, viewed as a simplicial space with discrete levels, the path
components of the space of arrows from `a` to `b` are the arrows of `C` from `a` to `b`: every
arrow `f` gives the point `mapSpace.ofEdge` of its `1`-simplex, different arrows give different
components, and every component arises in this way. -/
theorem bijective_π₀_mk_ofEdge_nerve (C : Type u) [Category.{v} C] (a b : C) :
    Function.Bijective (fun f : a ⟶ b =>
      (SSet.π₀.mk (mapSpace.ofEdge (nerve C ⋙ SimplicialObject.const (Type (max u v)))
          (ComposableArrows.mk₁ f)) :
        SSet.π₀ (mapSpace (nerve C ⋙ SimplicialObject.const (Type (max u v)))
          (nerveEquiv.symm a) (nerveEquiv.symm b)))) := by
  have h := (bijective_π₀_mk_edgePoint (Y := nerve C) (nerveEquiv.symm a)
    (nerveEquiv.symm b)).comp (bijective_nerve_edgeMk a b)
  exact h

/-- In the nerve of a category, the identity arrow of an object `a` is the point given by the
`1`-simplex of the identity morphism of `a`. -/
theorem mapSpace_idPoint_nerve (C : Type u) [Category.{v} C] (a : C) :
    mapSpace.idPoint (nerve C ⋙ SimplicialObject.const (Type (max u v))) (nerveEquiv.symm a) =
      mapSpace.ofEdge (nerve C ⋙ SimplicialObject.const (Type (max u v)))
        (ComposableArrows.mk₁ (𝟙 a)) := by
  show edgePoint (SSet.Edge.id _) = edgePoint (nerve.edgeMk (𝟙 a))
  rw [nerve.edgeMk_id]

/-- In the nerve of the ordered set `0 < 1` the space of arrows from `0` to `1` has exactly one
path component. -/
theorem nonempty_unique_π₀_mapSpace_nerve_fin_two :
    Nonempty (Unique (SSet.π₀ (mapSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)
      (nerveEquiv.symm 0) (nerveEquiv.symm 1)))) :=
  have : Unique ((0 : Fin 2) ⟶ 1) :=
    ⟨⟨homOfLE (Fin.zero_le 1)⟩, fun _ => Subsingleton.elim _ _⟩
  ⟨(Equiv.ofBijective _ (bijective_π₀_mk_ofEdge_nerve (Fin 2) 0 1)).symm.unique⟩

/-- In the nerve of the ordered set `0 < 1` the space of arrows from `1` to `0` is empty: the
space of arrows depends on the order of its two end points. -/
theorem isEmpty_π₀_mapSpace_nerve_fin_two :
    IsEmpty (SSet.π₀ (mapSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)
      (nerveEquiv.symm 1) (nerveEquiv.symm 0))) :=
  have : IsEmpty ((1 : Fin 2) ⟶ 0) := ⟨fun f => absurd (leOfHom f) (by decide)⟩
  (Equiv.ofBijective _ (bijective_π₀_mk_ofEdge_nerve (Fin 2) 1 0)).symm.isEmpty

/-! ### Composition -/

/-- In the nerve of a category, the class of an arrow `h` is a composite of the classes of `f`
and `g` exactly when `h` is the composite of `f` and `g` in the category. -/
theorem isComposite_nerve_iff (C : Type u) [Category.{v} C] {a b c : C} (f : a ⟶ b)
    (g : b ⟶ c) (h : a ⟶ c) :
    IsComposite (nerve C ⋙ SimplicialObject.const (Type (max u v)))
        (x := nerveEquiv.symm a) (y := nerveEquiv.symm b) (z := nerveEquiv.symm c)
        (SSet.π₀.mk (mapSpace.ofEdge (nerve C ⋙ SimplicialObject.const (Type (max u v)))
          (ComposableArrows.mk₁ f)))
        (SSet.π₀.mk (mapSpace.ofEdge (nerve C ⋙ SimplicialObject.const (Type (max u v)))
          (ComposableArrows.mk₁ g)))
        (SSet.π₀.mk (mapSpace.ofEdge (nerve C ⋙ SimplicialObject.const (Type (max u v)))
          (ComposableArrows.mk₁ h))) ↔
      f ≫ g = h := by
  have key : IsComposite (nerve C ⋙ SimplicialObject.const (Type (max u v)))
      (x := nerveEquiv.symm a) (y := nerveEquiv.symm b) (z := nerveEquiv.symm c)
      (SSet.π₀.mk (edgePoint (nerve.edgeMk f))) (SSet.π₀.mk (edgePoint (nerve.edgeMk g)))
      (SSet.π₀.mk (edgePoint (nerve.edgeMk h))) ↔
      Nonempty (SSet.Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk h)) :=
    exists_π₀_mk_app_hoPullback_map_eq_iff _ _ _ _ _ _ _ _ _ _ _ _
  exact key.trans (nerve.nonempty_compStruct_iff f g h)

/-- In the nerve of a category, two composable classes of arrows have exactly one composite. -/
theorem existsUnique_isComposite_nerve (C : Type u) [Category.{v} C] (a b c : C)
    (p : SSet.π₀ (mapSpace (nerve C ⋙ SimplicialObject.const (Type (max u v)))
      (nerveEquiv.symm a) (nerveEquiv.symm b)))
    (q : SSet.π₀ (mapSpace (nerve C ⋙ SimplicialObject.const (Type (max u v)))
      (nerveEquiv.symm b) (nerveEquiv.symm c))) :
    ∃! r, IsComposite (nerve C ⋙ SimplicialObject.const (Type (max u v))) p q r := by
  obtain ⟨f, rfl⟩ := (bijective_π₀_mk_ofEdge_nerve C a b).surjective p
  obtain ⟨g, rfl⟩ := (bijective_π₀_mk_ofEdge_nerve C b c).surjective q
  refine ⟨_, (isComposite_nerve_iff C f g (f ≫ g)).2 rfl, fun r hr => ?_⟩
  obtain ⟨h, rfl⟩ := (bijective_π₀_mk_ofEdge_nerve C a c).surjective r
  rw [(isComposite_nerve_iff C f g h).1 hr]

/-- In the nerve of a category, the class of an identity arrow is a unit for composition on
both sides. -/
theorem isComposite_idPoint_nerve (C : Type u) [Category.{v} C] (a b : C)
    (p : SSet.π₀ (mapSpace (nerve C ⋙ SimplicialObject.const (Type (max u v)))
      (nerveEquiv.symm a) (nerveEquiv.symm b))) :
    IsComposite (nerve C ⋙ SimplicialObject.const (Type (max u v)))
        (SSet.π₀.mk (mapSpace.idPoint (nerve C ⋙ SimplicialObject.const (Type (max u v)))
          (nerveEquiv.symm a))) p p ∧
      IsComposite (nerve C ⋙ SimplicialObject.const (Type (max u v))) p
        (SSet.π₀.mk (mapSpace.idPoint (nerve C ⋙ SimplicialObject.const (Type (max u v)))
          (nerveEquiv.symm b))) p := by
  obtain ⟨f, rfl⟩ := (bijective_π₀_mk_ofEdge_nerve C a b).surjective p
  rw [mapSpace_idPoint_nerve, mapSpace_idPoint_nerve]
  exact ⟨(isComposite_nerve_iff C (𝟙 a) f f).2 (Category.id_comp f),
    (isComposite_nerve_iff C f (𝟙 b) f).2 (Category.comp_id f)⟩

/-- In every simplicial space the identity arrow of a point is a composite of itself with
itself: the doubly degenerate triangle on the point is a composition witness. -/
theorem isComposite_idPoint_idPoint (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌) :
    IsComposite X (SSet.π₀.mk (mapSpace.idPoint X x)) (SSet.π₀.mk (mapSpace.idPoint X x))
      (SSet.π₀.mk (mapSpace.idPoint X x)) :=
  ⟨SSet.yonedaEquiv (hoPullback.lift (const_comp_lift_vertices_eq X _
      (δ_app_map_const_two_zero X x 2) (δ_app_map_const_two_zero X x 0)
      (mapSpace.idPoint_comm X x) (mapSpace.idPoint_comm X x))),
    congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _
      (δ_app_map_const_two_zero X x 2) (mapSpace.idPoint_comm X x)),
    congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _
      (δ_app_map_const_two_zero X x 0) (mapSpace.idPoint_comm X x)),
    congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _
      (δ_app_map_const_two_zero X x 1) (mapSpace.idPoint_comm X x))⟩

/-- In a simplicial space whose levels are Kan complexes, the spaces of arrows and composition
depend on the objects only up to paths: edges of the space `X_0` from `x` to `x'`, from `y` to
`y'` and from `z` to `z'` give bijections between the sets of homotopy classes of arrows from
`x` to `y` and from `x'` to `y'`, and likewise for the other two pairs, under which composites
correspond to composites. -/
theorem exists_equiv_isComposite_iff_of_edge (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) {x y z x' y' z' : (X _⦋0⦌) _⦋0⦌}
    (ex : SSet.Edge x x') (ey : SSet.Edge y y') (ez : SSet.Edge z z') :
    ∃ (φ₁ : SSet.π₀ (mapSpace X x y) ≃ SSet.π₀ (mapSpace X x' y'))
      (φ₂ : SSet.π₀ (mapSpace X y z) ≃ SSet.π₀ (mapSpace X y' z'))
      (φ₃ : SSet.π₀ (mapSpace X x z) ≃ SSet.π₀ (mapSpace X x' z')),
      ∀ (u : SSet.π₀ (mapSpace X x y)) (v : SSet.π₀ (mapSpace X y z))
        (w : SSet.π₀ (mapSpace X x z)),
        IsComposite X u v w ↔ IsComposite X (φ₁ u) (φ₂ v) (φ₃ w) := by
  have := hX 0
  have := hX 1
  have := hX 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  have hx := intervalVertex_zero_comp_edge ex
  have hx' := intervalVertex_one_comp_edge ex
  have hy := intervalVertex_zero_comp_edge ey
  have hy' := intervalVertex_one_comp_edge ey
  have hz := intervalVertex_zero_comp_edge ez
  have hz' := intervalVertex_one_comp_edge ez
  generalize SSet.yonedaEquiv.symm ex.edge = px at hx hx'
  generalize SSet.yonedaEquiv.symm ey.edge = py at hy hy'
  generalize SSet.yonedaEquiv.symm ez.edge = pz at hz hz'
  have hl : ∀ (p q : Δ[1] ⟶ X _⦋0⦌) {c d : (X _⦋0⦌) _⦋0⦌} (i : Fin 2),
      intervalVertex i ≫ p = SSet.const c → intervalVertex i ≫ q = SSet.const d →
      lift (SSet.const c) (SSet.const d) ≫ 𝟙 _ = intervalVertex i ≫ lift p q := by
    intro p q c d i hp hq
    rw [Category.comp_id, comp_lift, hp, hq]
  refine ⟨hoPullback.pathEquiv _ (lift px py) (hl _ _ 0 hx hy) (hl _ _ 1 hx' hy'),
    hoPullback.pathEquiv _ (lift py pz) (hl _ _ 0 hy hz) (hl _ _ 1 hy' hz'),
    hoPullback.pathEquiv _ (lift px pz) (hl _ _ 0 hx hz) (hl _ _ 1 hx' hz'), fun u v w => ?_⟩
  exact hoPullback.exists_mk_app_map_eq_iff_pathEquiv _ (lift px (lift py pz))
    (g₀ := lift (SSet.const x) (lift (SSet.const y) (SSet.const z)))
    (g₁ := lift (SSet.const x') (lift (SSet.const y') (SSet.const z')))
    (by simp [hx, hy, hz]) (by simp [hx', hy', hz'])
    _ _ (hl _ _ 0 hx hy) (hl _ _ 1 hx' hy') (X.δ 2) (lift (fst _ _) (snd _ _ ≫ fst _ _)) _
    (by simp) (compSpace.first_comm X x y z) (compSpace.first_comm X x' y' z')
    _ _ (hl _ _ 0 hy hz) (hl _ _ 1 hy' hz') (X.δ 0) (snd _ _) _ (by simp)
    (compSpace.second_comm X x y z) (compSpace.second_comm X x' y' z')
    _ _ (hl _ _ 0 hx hz) (hl _ _ 1 hx' hz') (X.δ 1) (lift (fst _ _) (snd _ _ ≫ snd _ _)) _
    (by simp) (compSpace.composite_comm X x y z) (compSpace.composite_comm X x' y' z') u v w

/-- In a simplicial space whose levels are Kan complexes, the sets of homotopy classes of arrows
and their composition depend only on the path components of the objects: if `x` and `x'`, `y`
and `y'`, `z` and `z'` lie in the same path components of the space `X_0`, there are bijections
between the sets of homotopy classes of arrows from `x` to `y` and from `x'` to `y'`, and
likewise for the other two pairs, under which composites correspond to composites. -/
theorem exists_equiv_isComposite_iff_of_π₀_mk_eq (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) {x y z x' y' z' : (X _⦋0⦌) _⦋0⦌}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y')
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') :
    ∃ (φ₁ : SSet.π₀ (mapSpace X x y) ≃ SSet.π₀ (mapSpace X x' y'))
      (φ₂ : SSet.π₀ (mapSpace X y z) ≃ SSet.π₀ (mapSpace X y' z'))
      (φ₃ : SSet.π₀ (mapSpace X x z) ≃ SSet.π₀ (mapSpace X x' z')),
      ∀ (u : SSet.π₀ (mapSpace X x y)) (v : SSet.π₀ (mapSpace X y z))
        (w : SSet.π₀ (mapSpace X x z)),
        IsComposite X u v w ↔ IsComposite X (φ₁ u) (φ₂ v) (φ₃ w) := by
  let P : (a b c a' b' c' : (X _⦋0⦌) _⦋0⦌) → Prop := fun a b c a' b' c' =>
    ∃ (φ₁ : SSet.π₀ (mapSpace X a b) ≃ SSet.π₀ (mapSpace X a' b'))
      (φ₂ : SSet.π₀ (mapSpace X b c) ≃ SSet.π₀ (mapSpace X b' c'))
      (φ₃ : SSet.π₀ (mapSpace X a c) ≃ SSet.π₀ (mapSpace X a' c')),
      ∀ (u : SSet.π₀ (mapSpace X a b)) (v : SSet.π₀ (mapSpace X b c))
        (w : SSet.π₀ (mapSpace X a c)),
        IsComposite X u v w ↔ IsComposite X (φ₁ u) (φ₂ v) (φ₃ w)
  have hrefl : ∀ a b c, P a b c a b c := fun a b c =>
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ => Iff.rfl⟩
  have hsymm : ∀ {a b c a' b' c'}, P a b c a' b' c' → P a' b' c' a b c := by
    rintro a b c a' b' c' ⟨φ₁, φ₂, φ₃, h⟩
    refine ⟨φ₁.symm, φ₂.symm, φ₃.symm, fun u v w => ?_⟩
    rw [h (φ₁.symm u) (φ₂.symm v) (φ₃.symm w), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  have htrans : ∀ {a b c a' b' c' a'' b'' c''}, P a b c a' b' c' → P a' b' c' a'' b'' c'' →
      P a b c a'' b'' c'' := by
    rintro a b c a' b' c' a'' b'' c'' ⟨φ₁, φ₂, φ₃, h⟩ ⟨ψ₁, ψ₂, ψ₃, k⟩
    exact ⟨φ₁.trans ψ₁, φ₂.trans ψ₂, φ₃.trans ψ₃, fun u v w => (h u v w).trans (k _ _ _)⟩
  have h₁ : ∀ b c, P x b c x' b c := by
    intro b c
    rw [SSet.π₀.mk_eq_mk_iff] at hx
    induction hx with
    | rel a a' e =>
      exact exists_equiv_isComposite_iff_of_edge X hX e.some (SSet.Edge.id b) (SSet.Edge.id c)
    | refl a => exact hrefl _ _ _
    | symm a a' _ ih => exact hsymm ih
    | trans a a' a'' _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
  have h₂ : ∀ a c, P a y c a y' c := by
    intro a c
    rw [SSet.π₀.mk_eq_mk_iff] at hy
    induction hy with
    | rel b b' e =>
      exact exists_equiv_isComposite_iff_of_edge X hX (SSet.Edge.id a) e.some (SSet.Edge.id c)
    | refl b => exact hrefl _ _ _
    | symm b b' _ ih => exact hsymm ih
    | trans b b' b'' _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
  have h₃ : ∀ a b, P a b z a b z' := by
    intro a b
    rw [SSet.π₀.mk_eq_mk_iff] at hz
    induction hz with
    | rel c c' e =>
      exact exists_equiv_isComposite_iff_of_edge X hX (SSet.Edge.id a) (SSet.Edge.id b) e.some
    | refl c => exact hrefl _ _ _
    | symm c c' _ ih => exact hsymm ih
    | trans c c' c'' _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
  exact htrans (htrans (h₁ y z) (h₂ x' z)) (h₃ x' y')

/-- In a Segal space composition of homotopy classes of arrows is an operation: two composable
classes `u` and `v` have exactly one composite. The space of
composition witnesses over three objects is weakly equivalent, through the two short edges, to
the product of the two spaces of arrows, so that the relation `IsComposite` is the graph of the
composition map of the source. -/
theorem existsUnique_isComposite_of_isSegalSpace (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) {x y z : (X _⦋0⦌) _⦋0⦌}
    (u : SSet.π₀ (mapSpace X x y)) (v : SSet.π₀ (mapSpace X y z)) :
    ∃! w : SSet.π₀ (mapSpace X x z), IsComposite X u v w := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have hw := h.isHomotopyPullback_δ.isWeakEquivalence_lift
  exact existsUnique_exists_π₀_mk_app_eq (compSpace.first X x y z) (compSpace.second X x y z)
    (compSpace.composite X x y z)
    (isWeakEquivalence_lift_hoPullback_map_δ X hw _ _ _ _).bijective_mapπ₀ u v

/-- In a Segal space composition of homotopy classes of arrows is associative: if `p` is the
composite of `u` and `v`, `q` the composite of `p` and `w`, and
`r` the composite of `v` and `w`, then `q` is the composite of `u` and `r`. The three classes
are the spine of a tetrahedron, whose four faces are the four composition witnesses. -/
theorem isComposite_assoc_of_isSegalSpace (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) {x y z t : (X _⦋0⦌) _⦋0⦌}
    {u : SSet.π₀ (mapSpace X x y)} {v : SSet.π₀ (mapSpace X y z)}
    {w : SSet.π₀ (mapSpace X z t)} {p : SSet.π₀ (mapSpace X x z)}
    {q : SSet.π₀ (mapSpace X x t)} {r : SSet.π₀ (mapSpace X y t)}
    (hp : IsComposite X u v p) (hq : IsComposite X p w q) (hr : IsComposite X v w r) :
    IsComposite X u r q := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have := h.1 3
  obtain ⟨s, rfl, rfl, rfl⟩ := hr
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨c₃, c₁, c₂, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ :=
    exists_faces_of_edge_of_triangle X x y z t (h.2 1 2) a s
  have h₃ := (existsUnique_isComposite_of_isSegalSpace X h _ _).unique
    (⟨c₃, e₁, e₂, rfl⟩ : IsComposite X _ _ _) hp
  have h₁ := (existsUnique_isComposite_of_isSegalSpace X h _ _).unique
    (⟨c₁, e₃.trans h₃, e₄, rfl⟩ : IsComposite X _ _ _) hq
  exact ⟨c₂, e₅, e₆, e₇.trans h₁⟩

/-- In a simplicial space whose level `0` is a Kan complex, identity arrows are left units for
composition of homotopy classes of arrows: every class `u` from `x` to `y` is a composite of
the class of the identity arrow of `x` and `u`. The witness is the degenerate triangle `s₀` on
an arrow in `u`. -/
theorem isComposite_idPoint_left (X : SimplicialObject SSet.{u}) (hX : SSet.KanComplex (X _⦋0⦌))
    {x y : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y)) :
    IsComposite X (SSet.π₀.mk (mapSpace.idPoint X x)) u u := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  have key : ∃ t : (compSpace X x x y) _⦋0⦌,
      SSet.π₀.mk ((compSpace.first X x x y).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint X x) ∧
        (compSpace.second X x x y).app (op ⦋0⦌) t = p ∧
        (compSpace.composite X x x y).app (op ⦋0⦌) t = p :=
    exists_app_hoPullback_map_eq_of_σ_zero X _ _ _ _ _ _ (mapSpace.idPoint_comm X x) p
  obtain ⟨t, h₁, h₂, h₃⟩ := key
  exact ⟨t, h₁, congrArg SSet.π₀.mk h₂, congrArg SSet.π₀.mk h₃⟩

/-- In a simplicial space whose level `0` is a Kan complex, identity arrows are right units for
composition of homotopy classes of arrows: every class `u` from `x` to `y` is a composite of
`u` and the class of the identity arrow of `y`. The witness is the degenerate triangle `s₁` on
an arrow in `u`. -/
theorem isComposite_idPoint_right (X : SimplicialObject SSet.{u})
    (hX : SSet.KanComplex (X _⦋0⦌)) {x y : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X x y)) :
    IsComposite X u (SSet.π₀.mk (mapSpace.idPoint X y)) u := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  have key : ∃ t : (compSpace X x y y) _⦋0⦌,
      (compSpace.first X x y y).app (op ⦋0⦌) t = p ∧
        SSet.π₀.mk ((compSpace.second X x y y).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint X y) ∧
        (compSpace.composite X x y y).app (op ⦋0⦌) t = p :=
    exists_app_hoPullback_map_eq_of_σ_one X _ _ _ _ _ _ (mapSpace.idPoint_comm X y) p
  obtain ⟨t, h₁, h₂, h₃⟩ := key
  exact ⟨t, congrArg SSet.π₀.mk h₁, h₂, congrArg SSet.π₀.mk h₃⟩

/-! ### Invertible arrows -/

/-- In the simplicial space with discrete levels of a simplicial set `Y`, an arrow `e` is
invertible exactly when some `2`-simplex of `Y` has `e` as its face `d₂` and the degenerate edge
on the source of `e` as its face `d₁`, and some `2`-simplex has `e` as its face `d₀` and the
degenerate edge on the target of `e` as its face `d₁`: the remaining faces are a right and a
left inverse of `e`. -/
theorem isInvertible_comp_discrete_iff (Y : SSet.{u}) (e : Y _⦋1⦌) :
    IsInvertible (Y ⋙ SimplicialObject.const (Type u)) e ↔
      (∃ τ : Y _⦋2⦌, Y.δ (2 : Fin 3) τ = e ∧
        Y.δ (1 : Fin 3) τ = Y.σ (0 : Fin 1) (Y.δ (1 : Fin 2) e)) ∧
      ∃ τ : Y _⦋2⦌, Y.δ (0 : Fin 3) τ = e ∧
        Y.δ (1 : Fin 3) τ = Y.σ (0 : Fin 1) (Y.δ (0 : Fin 2) e) := by
  refine and_congr ?_ ?_
  · refine ((bijective_π₀_mk_edgePoint (Y := Y) _ _).surjective.exists.trans ?_).trans
      (exists_compStruct_edgeOfSimplex_id_iff Y e)
    exact exists_congr fun g => exists_π₀_mk_app_hoPullback_map_eq_iff (edgeOfSimplex Y e) g
      (SSet.Edge.id _) _ _ _ _ _ _ _ _ _
  · refine ((bijective_π₀_mk_edgePoint (Y := Y) _ _).surjective.exists.trans ?_).trans
      (exists_compStruct_id_edgeOfSimplex_iff Y e)
    exact exists_congr fun h => exists_π₀_mk_app_hoPullback_map_eq_iff h (edgeOfSimplex Y e)
      (SSet.Edge.id _) _ _ _ _ _ _ _ _ _

/-- In the nerve of a category, an arrow is invertible exactly when it is an isomorphism of the
category. -/
theorem isInvertible_nerve_iff (C : Type u) [Category.{v} C] {a b : C} (f : a ⟶ b) :
    IsInvertible (nerve C ⋙ SimplicialObject.const (Type (max u v)))
      (ComposableArrows.mk₁ f) ↔ IsIso f := by
  refine Iff.trans (and_congr ?_ ?_) (exists_compStruct_edgeOfSimplex_mk₁_iff_isIso f)
  · refine (bijective_π₀_mk_edgePoint (Y := nerve C) _ _).surjective.exists.trans ?_
    exact exists_congr fun g => exists_π₀_mk_app_hoPullback_map_eq_iff
      (edgeOfSimplex (nerve C) (ComposableArrows.mk₁ f)) g (SSet.Edge.id _) _ _ _ _ _ _ _ _ _
  · refine (bijective_π₀_mk_edgePoint (Y := nerve C) _ _).surjective.exists.trans ?_
    exact exists_congr fun h => exists_π₀_mk_app_hoPullback_map_eq_iff h
      (edgeOfSimplex (nerve C) (ComposableArrows.mk₁ f)) (SSet.Edge.id _) _ _ _ _ _ _ _ _ _

/-- The identity arrows of the nerve of a category are invertible. -/
theorem isInvertible_nerve_id (C : Type u) [Category.{v} C] (a : C) :
    IsInvertible (nerve C ⋙ SimplicialObject.const (Type (max u v)))
      (ComposableArrows.mk₁ (𝟙 a)) :=
  (isInvertible_nerve_iff C (𝟙 a)).2 inferInstance

/-- In the nerve of the ordered set `0 < 1`, the arrow from `0` to `1` is not invertible. -/
theorem not_isInvertible_nerve_fin_two :
    ¬ IsInvertible (nerve (Fin 2) ⋙ SimplicialObject.const Type)
      (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
  fun h => absurd (leOfHom (inv (homOfLE (Fin.zero_le (1 : Fin 2)))
    (I := (isInvertible_nerve_iff (Fin 2) _).1 h))) (by decide)

/-- In the nerve of a category, a `1`-simplex is invertible exactly when its arrow is an
isomorphism of the category. -/
theorem isInvertible_nerve_iff_isIso_hom (C : Type u) [Category.{v} C]
    (e : ComposableArrows C 1) :
    IsInvertible (nerve C ⋙ SimplicialObject.const (Type (max u v))) e ↔ IsIso e.hom := by
  have h := isInvertible_nerve_iff C e.hom
  rwa [ComposableArrows.mk₁_hom] at h

/-- In every simplicial space the identity arrows, the degenerate points of level `1`, are
invertible. -/
theorem isInvertible_identity (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌) :
    IsInvertible X ((X.σ 0).app (op ⦋0⦌) x) :=
  isInvertible_σ_zero X x

/-- In a simplicial space whose levels are Kan complexes, two arrows joined by an edge of the
space `X_1` are invertible together. -/
theorem isInvertible_iff_of_edge (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) {a b : (X _⦋1⦌) _⦋0⦌} (ed : SSet.Edge a b) :
    IsInvertible X a ↔ IsInvertible X b := by
  have := hX 0
  have := hX 1
  have := hX 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  -- composition is compatible with the change of end points along three paths of objects
  have key : ∀ (px py pz : Δ[1] ⟶ X _⦋0⦌) {x y z x' y' z' : (X _⦋0⦌) _⦋0⦌}
      (_ : intervalVertex 0 ≫ px = SSet.const x) (_ : intervalVertex 1 ≫ px = SSet.const x')
      (_ : intervalVertex 0 ≫ py = SSet.const y) (_ : intervalVertex 1 ≫ py = SSet.const y')
      (_ : intervalVertex 0 ≫ pz = SSet.const z) (_ : intervalVertex 1 ≫ pz = SSet.const z')
      (γ₁ γ₂ γ₃ : Δ[1] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌) (_ : lift px py = γ₁) (_ : lift py pz = γ₂)
      (_ : lift px pz = γ₃)
      (h₁₀ : lift (SSet.const x) (SSet.const y) ≫ 𝟙 _ = intervalVertex 0 ≫ γ₁)
      (h₁₁ : lift (SSet.const x') (SSet.const y') ≫ 𝟙 _ = intervalVertex 1 ≫ γ₁)
      (h₂₀ : lift (SSet.const y) (SSet.const z) ≫ 𝟙 _ = intervalVertex 0 ≫ γ₂)
      (h₂₁ : lift (SSet.const y') (SSet.const z') ≫ 𝟙 _ = intervalVertex 1 ≫ γ₂)
      (h₃₀ : lift (SSet.const x) (SSet.const z) ≫ 𝟙 _ = intervalVertex 0 ≫ γ₃)
      (h₃₁ : lift (SSet.const x') (SSet.const z') ≫ 𝟙 _ = intervalVertex 1 ≫ γ₃)
      (u₁ : SSet.π₀ (mapSpace X x y)) (u₂ : SSet.π₀ (mapSpace X y z))
      (u₃ : SSet.π₀ (mapSpace X x z)),
      IsComposite X u₁ u₂ u₃ ↔ IsComposite X (hoPullback.pathEquiv _ γ₁ h₁₀ h₁₁ u₁)
        (hoPullback.pathEquiv _ γ₂ h₂₀ h₂₁ u₂) (hoPullback.pathEquiv _ γ₃ h₃₀ h₃₁ u₃) := by
    intro px py pz x y z x' y' z' hx hx' hy hy' hz hz' γ₁ γ₂ γ₃ e₁ e₂ e₃ h₁₀ h₁₁ h₂₀ h₂₁ h₃₀ h₃₁
      u₁ u₂ u₃
    subst e₁ e₂ e₃
    exact hoPullback.exists_mk_app_map_eq_iff_pathEquiv _ (lift px (lift py pz))
      (g₀ := lift (SSet.const x) (lift (SSet.const y) (SSet.const z)))
      (g₁ := lift (SSet.const x') (lift (SSet.const y') (SSet.const z')))
      (by simp [hx, hy, hz]) (by simp [hx', hy', hz'])
      _ _ h₁₀ h₁₁ (X.δ 2) (lift (fst _ _) (snd _ _ ≫ fst _ _)) _ (by simp)
      (compSpace.first_comm X x y z) (compSpace.first_comm X x' y' z')
      _ _ h₂₀ h₂₁ (X.δ 0) (snd _ _) _ (by simp)
      (compSpace.second_comm X x y z) (compSpace.second_comm X x' y' z')
      _ _ h₃₀ h₃₁ (X.δ 1) (lift (fst _ _) (snd _ _ ≫ snd _ _)) _ (by simp)
      (compSpace.composite_comm X x y z) (compSpace.composite_comm X x' y' z') u₁ u₂ u₃
  -- the edge as a path of arrows, and the paths of its sources and targets
  have hσ₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm ed.edge = SSet.const a :=
    intervalVertex_zero_comp_edge ed
  have hσ₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm ed.edge = SSet.const b :=
    intervalVertex_one_comp_edge ed
  generalize SSet.yonedaEquiv.symm ed.edge = σ at hσ₀ hσ₁
  have hv : ∀ (j : Fin 2) (c : (X _⦋1⦌) _⦋0⦌) (i : Fin 2), intervalVertex i ≫ σ = SSet.const c →
      intervalVertex i ≫ σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        SSet.const ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c) := by
    intro j c i h
    rw [reassoc_of% h, SSet.const_comp]
  have hd : ∀ j : Fin 2, X.σ 0 ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = 𝟙 _ := by
    intro j
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
      Subsingleton.elim _ _
    simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]
  have hl : ∀ (p q : Δ[1] ⟶ X _⦋0⦌) {c d : (X _⦋0⦌) _⦋0⦌} (i : Fin 2),
      intervalVertex i ≫ p = SSet.const c → intervalVertex i ≫ q = SSet.const d →
      lift (SSet.const c) (SSet.const d) ≫ 𝟙 _ = intervalVertex i ≫ lift p q := by
    intro p q c d i hp hq
    rw [Category.comp_id, comp_lift, hp, hq]
  have eE : lift (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      σ ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := (comp_lift _ _ _).symm
  have eD : ∀ j : Fin 2, lift (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)
        (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) =
      (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫ X.σ 0) ≫
        lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    intro j
    rw [comp_lift]
    simp only [Category.assoc, hd, Category.comp_id]
  -- the classes of `a` and `b` correspond, and so do the classes of the identity arrows
  have ea := hoPullback.pathEquiv_mk_lift
    (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    σ hσ₀ hσ₁ (eE ▸ hl _ _ 0 (hv 0 a 0 hσ₀) (hv 1 a 0 hσ₀))
    (eE ▸ hl _ _ 1 (hv 0 b 1 hσ₁) (hv 1 b 1 hσ₁))
    (mapSpace.ofEdge_comm X a) (mapSpace.ofEdge_comm X b)
  have ei := fun j : Fin 2 => hoPullback.pathEquiv_mk_lift
    (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫ X.σ 0)
    (a₀ := (X.σ 0).app (op ⦋0⦌) ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a))
    (a₁ := (X.σ 0).app (op ⦋0⦌) ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) b))
    (by rw [reassoc_of% hσ₀, SSet.const_comp]; rfl) (by rw [reassoc_of% hσ₁, SSet.const_comp]; rfl)
    (eD j ▸ hl _ _ 0 (hv j a 0 hσ₀) (hv j a 0 hσ₀)) (eD j ▸ hl _ _ 1 (hv j b 1 hσ₁) (hv j b 1 hσ₁))
    (mapSpace.idPoint_comm X _) (mapSpace.idPoint_comm X _)
  unfold IsInvertible
  refine and_congr ?_ ?_
  · refine Equiv.exists_congr (hoPullback.pathEquiv _
      (lift (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))
      (hl _ _ 0 (hv 1 a 0 hσ₀) (hv 0 a 0 hσ₀)) (hl _ _ 1 (hv 1 b 1 hσ₁) (hv 0 b 1 hσ₁)))
      (fun g => ?_)
    have h := key _ _ _ (hv 0 a 0 hσ₀) (hv 0 b 1 hσ₁) (hv 1 a 0 hσ₀) (hv 1 b 1 hσ₁)
      (hv 0 a 0 hσ₀) (hv 0 b 1 hσ₁) _ _ _ eE rfl (eD 0)
      (eE ▸ hl _ _ 0 (hv 0 a 0 hσ₀) (hv 1 a 0 hσ₀)) (eE ▸ hl _ _ 1 (hv 0 b 1 hσ₁) (hv 1 b 1 hσ₁))
      (hl _ _ 0 (hv 1 a 0 hσ₀) (hv 0 a 0 hσ₀)) (hl _ _ 1 (hv 1 b 1 hσ₁) (hv 0 b 1 hσ₁))
      (eD 0 ▸ hl _ _ 0 (hv 0 a 0 hσ₀) (hv 0 a 0 hσ₀))
      (eD 0 ▸ hl _ _ 1 (hv 0 b 1 hσ₁) (hv 0 b 1 hσ₁))
      (SSet.π₀.mk (mapSpace.ofEdge X a)) g (SSet.π₀.mk (mapSpace.idPoint X (edgeSource X a)))
    exact h.trans (Iff.of_eq (congrArg₂ (fun p q => IsComposite X p _ q) ea (ei 0)))
  · refine Equiv.exists_congr (hoPullback.pathEquiv _
      (lift (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))
      (hl _ _ 0 (hv 1 a 0 hσ₀) (hv 0 a 0 hσ₀)) (hl _ _ 1 (hv 1 b 1 hσ₁) (hv 0 b 1 hσ₁)))
      (fun g => ?_)
    have h := key _ _ _ (hv 1 a 0 hσ₀) (hv 1 b 1 hσ₁) (hv 0 a 0 hσ₀) (hv 0 b 1 hσ₁)
      (hv 1 a 0 hσ₀) (hv 1 b 1 hσ₁) _ _ _ rfl eE (eD 1)
      (hl _ _ 0 (hv 1 a 0 hσ₀) (hv 0 a 0 hσ₀)) (hl _ _ 1 (hv 1 b 1 hσ₁) (hv 0 b 1 hσ₁))
      (eE ▸ hl _ _ 0 (hv 0 a 0 hσ₀) (hv 1 a 0 hσ₀)) (eE ▸ hl _ _ 1 (hv 0 b 1 hσ₁) (hv 1 b 1 hσ₁))
      (eD 1 ▸ hl _ _ 0 (hv 1 a 0 hσ₀) (hv 1 a 0 hσ₀))
      (eD 1 ▸ hl _ _ 1 (hv 1 b 1 hσ₁) (hv 1 b 1 hσ₁))
      g (SSet.π₀.mk (mapSpace.ofEdge X a)) (SSet.π₀.mk (mapSpace.idPoint X (edgeTarget X a)))
    exact h.trans (Iff.of_eq (congrArg₂ (fun p q => IsComposite X _ p q) ea (ei 1)))

/-- In a simplicial space whose levels are Kan complexes, invertibility of an arrow depends only
on its path component in the space `X_1`. -/
theorem isInvertible_iff_of_π₀_mk_eq (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) {a b : (X _⦋1⦌) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : IsInvertible X a ↔ IsInvertible X b := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab => exact isInvertible_iff_of_edge X hX hab.some
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Invertible arrows through tetrahedra -/

/-- Two-out-of-six for the invertible arrows of a Segal space: if the edges `02` and `13` of a
tetrahedron are invertible, so is its edge `01`. -/
theorem isInvertible_edge_zero_one (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (σ : (X _⦋3⦌) _⦋0⦌)
    (h₀₂ : IsInvertible X
      ((X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op).app (op ⦋0⦌) σ))
    (h₁₃ : IsInvertible X
      ((X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op).app (op ⦋0⦌) σ)) :
    IsInvertible X
      ((X.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op).app (op ⦋0⦌) σ) := by
  have hX := h.1
  have hδ : ∀ (i : Fin 4) (j : Fin 3) (f : ⦋1⦌ ⟶ ⦋3⦌),
      SimplexCategory.δ j ≫ SimplexCategory.δ i = f →
      (X.map f.op).app (op ⦋0⦌) σ = (X.δ j).app (op ⦋0⦌) ((X.δ i).app (op ⦋0⦌) σ) := by
    rintro i j f rfl
    simp only [SimplicialObject.δ, op_comp, Functor.map_comp]
    rfl
  rw [hδ 3 2 _ (by ext a; fin_cases a <;> rfl)]
  rw [hδ 3 1 _ (by ext a; fin_cases a <;> rfl)] at h₀₂
  rw [hδ 0 1 _ (by ext a; fin_cases a <;> rfl)] at h₁₃
  -- the tetrahedron, over its four vertices
  obtain ⟨x₀, x₁, x₂, x₃, wT⟩ : ∃ x₀ x₁ x₂ x₃ : (X _⦋0⦌) _⦋0⦌,
      (SSet.const σ : Δ[0] ⟶ X _⦋3⦌) ≫ vertexQuadruple X =
        𝟙 Δ[0] ≫ lift (SSet.const x₀) (lift (SSet.const x₁)
          (lift (SSet.const x₂) (SSet.const x₃))) := by
    refine ⟨(X.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0).op).app (op ⦋0⦌) σ,
      (X.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1).op).app (op ⦋0⦌) σ,
      (X.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2).op).app (op ⦋0⦌) σ,
      (X.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3).op).app (op ⦋0⦌) σ, ?_⟩
    rw [Category.id_comp]
    ext : 1
    · simp only [lift_fst, SSet.const_comp]
      rfl
    · ext : 1
      · simp only [lift_fst, lift_snd, SSet.const_comp]
        rfl
      · ext : 1 <;> simp only [lift_fst, lift_snd, SSet.const_comp] <;> rfl
  -- its faces `012` and `123`, and their edges, over the same vertices
  have w₃ := const_app_comp_eq wT (X.δ 3) _ (vertexQuadruple_comp_face₃ X)
    (q' := lift (SSet.const x₀) (lift (SSet.const x₁) (SSet.const x₂))) (by simp)
  have w₀ := const_app_comp_eq wT (X.δ 0) _ (vertexQuadruple_comp_face₀ X)
    (q' := lift (SSet.const x₁) (lift (SSet.const x₂) (SSet.const x₃))) (by simp)
  have wf := const_app_comp_eq w₃ (X.δ 2) _ (vertexTriple_comp_first X)
    (q' := lift (SSet.const x₀) (SSet.const x₁)) (by simp)
  have wg := const_app_comp_eq w₃ (X.δ 0) _ (vertexTriple_comp_second X)
    (q' := lift (SSet.const x₁) (SSet.const x₂)) (by simp)
  have wa := const_app_comp_eq w₃ (X.δ 1) _ (vertexTriple_comp_composite X)
    (q' := lift (SSet.const x₀) (SSet.const x₂)) (by simp)
  have wg' := const_app_comp_eq w₀ (X.δ 2) _ (vertexTriple_comp_first X)
    (q' := lift (SSet.const x₁) (SSet.const x₂)) (by simp)
  have wh := const_app_comp_eq w₀ (X.δ 0) _ (vertexTriple_comp_second X)
    (q' := lift (SSet.const x₂) (SSet.const x₃)) (by simp)
  have wb := const_app_comp_eq w₀ (X.δ 1) _ (vertexTriple_comp_composite X)
    (q' := lift (SSet.const x₁) (SSet.const x₃)) (by simp)
  have hfg : IsComposite X
      (SSet.π₀.mk (X := mapSpace X x₀ x₁) (SSet.yonedaEquiv (hoPullback.lift wf)))
      (SSet.π₀.mk (X := mapSpace X x₁ x₂) (SSet.yonedaEquiv (hoPullback.lift wg)))
      (SSet.π₀.mk (X := mapSpace X x₀ x₂) (SSet.yonedaEquiv (hoPullback.lift wa))) :=
    ⟨SSet.yonedaEquiv (hoPullback.lift w₃),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const_app w₃ (X.δ 2) _ _ _),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const_app w₃ (X.δ 0) _ _ _),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const_app w₃ (X.δ 1) _ _ _)⟩
  -- the edge `12` is the same in both faces
  have hgg : (SSet.yonedaEquiv (hoPullback.lift wg') : (mapSpace X x₁ x₂) _⦋0⦌) =
      SSet.yonedaEquiv (hoPullback.lift wg) := by
    have e : (X.δ 2).app (op ⦋0⦌) ((X.δ 0).app (op ⦋0⦌) σ) =
        (X.δ 0).app (op ⦋0⦌) ((X.δ 3).app (op ⦋0⦌) σ) :=
      congrArg (fun φ : X _⦋3⦌ ⟶ X _⦋1⦌ => φ.app (op ⦋0⦌) σ)
        (δ_comp_δ_of_eq X (i := 0) (k := 2) (j := 3) (l := 0) (by ext a; fin_cases a <;> rfl))
    exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (by rw [e]) rfl)
  have hgh : IsComposite X
      (SSet.π₀.mk (X := mapSpace X x₁ x₂) (SSet.yonedaEquiv (hoPullback.lift wg)))
      (SSet.π₀.mk (X := mapSpace X x₂ x₃) (SSet.yonedaEquiv (hoPullback.lift wh)))
      (SSet.π₀.mk (X := mapSpace X x₁ x₃) (SSet.yonedaEquiv (hoPullback.lift wb))) :=
    ⟨SSet.yonedaEquiv (hoPullback.lift w₀),
      (congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const_app w₀ (X.δ 2) _ _ _)).trans
        (congrArg SSet.π₀.mk hgg),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const_app w₀ (X.δ 0) _ _ _),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const_app w₀ (X.δ 1) _ _ _)⟩
  -- invertibility of an arrow, read over any presentation of its source and target
  have hiff : ∀ (e : (X _⦋1⦌) _⦋0⦌) (x y : (X _⦋0⦌) _⦋0⦌)
      (w : (SSet.const e : Δ[0] ⟶ X _⦋1⦌) ≫ vertexPair X =
        𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const y)),
      IsInvertible X e ↔
        (∃ g : SSet.π₀ (mapSpace X y x), IsComposite X
            (SSet.π₀.mk (X := mapSpace X x y) (SSet.yonedaEquiv (hoPullback.lift w))) g
            (SSet.π₀.mk (mapSpace.idPoint X x))) ∧
          ∃ g : SSet.π₀ (mapSpace X y x), IsComposite X g
            (SSet.π₀.mk (X := mapSpace X x y) (SSet.yonedaEquiv (hoPullback.lift w)))
            (SSet.π₀.mk (mapSpace.idPoint X y)) := by
    intro e x y w
    have hx : edgeSource X e = x := by
      have := congrArg SSet.yonedaEquiv (congrArg (· ≫ fst _ _) w)
      simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
    have hy : edgeTarget X e = y := by
      have := congrArg SSet.yonedaEquiv (congrArg (· ≫ snd _ _) w)
      simpa [SSet.const_comp, SSet.yonedaEquiv_const] using this
    subst hx hy
    exact Iff.rfl
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := (hiff _ x₀ x₂ wa).1 h₀₂
  obtain ⟨⟨j, hj⟩, -⟩ := (hiff _ x₁ x₃ wb).1 h₁₃
  exact (hiff _ x₀ x₁ wf).2
    (exists_isComposite_one_of_isComposite (C := @IsComposite X)
      (one := fun x => SSet.π₀.mk (mapSpace.idPoint X x))
      (fun u v => (existsUnique_isComposite_of_isSegalSpace X h u v).exists)
      (fun h₁ h₂ => (existsUnique_isComposite_of_isSegalSpace X h _ _).unique h₁ h₂)
      (fun hp hq hr => isComposite_assoc_of_isSegalSpace X h hp hq hr)
      (fun u => isComposite_idPoint_left X (hX 0) u)
      (fun u => isComposite_idPoint_right X (hX 0) u) hfg hgh hk hk' hj)

/-- In a Segal space every invertible arrow `e` lies in the path component in `X_1` of the edge
`01` of a tetrahedron whose edges `02` and `13` lie in the path components of the identity
arrows of the source and of the target of `e`. -/
theorem exists_tetrahedron_of_isInvertible (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (e : (X _⦋1⦌) _⦋0⦌) (he : IsInvertible X e) :
    ∃ σ : (X _⦋3⦌) _⦋0⦌,
      SSet.π₀.mk ((X.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op).app (op ⦋0⦌) σ) =
          SSet.π₀.mk e ∧
        SSet.π₀.mk ((X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op).app (op ⦋0⦌) σ) =
          SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) (edgeSource X e)) ∧
        SSet.π₀.mk ((X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op).app (op ⦋0⦌) σ) =
          SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) (edgeTarget X e)) := by
  have hX := h.1
  have := hX 0
  have := hX 1
  have := hX 2
  have := hX 3
  have hU : ∀ {x y z : (X _⦋0⦌) _⦋0⦌} {u : SSet.π₀ (mapSpace X x y)}
      {v : SSet.π₀ (mapSpace X y z)} {p p' : SSet.π₀ (mapSpace X x z)},
      IsComposite X u v p → IsComposite X u v p' → p = p' :=
    fun h₁ h₂ => (existsUnique_isComposite_of_isSegalSpace X h _ _).unique h₁ h₂
  obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := he
  obtain rfl : g = g' := eq_of_isComposite_one_of_isComposite_one (C := @IsComposite X)
    (one := fun x => SSet.π₀.mk (mapSpace.idPoint X x)) hU
    (fun hp hq hr => isComposite_assoc_of_isSegalSpace X h hp hq hr)
    (fun u => isComposite_idPoint_left X (hX 0) u)
    (fun u => isComposite_idPoint_right X (hX 0) u) hg hg'
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := hg'
  -- a tetrahedron with edge `01` homotopic to `e` and face `123` homotopic to `s`
  obtain ⟨τ, hτ⟩ := (tetraSpace.isWeakEquivalence_lift_edge_face₀ X (edgeSource X e)
    (edgeTarget X e) (edgeSource X e) (edgeTarget X e) (h.2 1 2)).bijective_mapπ₀.2
    (SSet.π₀.mk (X := (hoPullback (vertexPair X)
        (lift (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e)) : Δ[0] ⟶ _)) ⊗
      (hoPullback (vertexTriple X) (lift (SSet.const (edgeTarget X e))
        (lift (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e))) : Δ[0] ⟶ _)))
      (mapSpace.ofEdge X e, s))
  obtain ⟨T, rfl⟩ := SSet.π₀.mk_surjective τ
  have e₁ := congrArg (SSet.mapπ₀ (fst
    (hoPullback (vertexPair X)
      (lift (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e)) : Δ[0] ⟶ _))
    (hoPullback (vertexTriple X) (lift (SSet.const (edgeTarget X e))
      (lift (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e))) : Δ[0] ⟶ _)))) hτ
  rw [← SSet.mapπ₀_comp_apply, lift_fst, SSet.mapπ₀_mk] at e₁
  have e₂ := congrArg (SSet.mapπ₀ (snd
    (hoPullback (vertexPair X)
      (lift (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e)) : Δ[0] ⟶ _))
    (hoPullback (vertexTriple X) (lift (SSet.const (edgeTarget X e))
      (lift (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e))) : Δ[0] ⟶ _)))) hτ
  rw [← SSet.mapπ₀_comp_apply, lift_snd, SSet.mapπ₀_mk] at e₂
  have app : ∀ {K L M M' : SSet.{u}} {F : K ⟶ L} {G : L ⟶ M} {F' : K ⟶ M'}
      {G' : M' ⟶ M} (_ : F ≫ G = F' ≫ G') (k : K _⦋0⦌),
      G.app (op ⦋0⦌) (F.app (op ⦋0⦌) k) = G'.app (op ⦋0⦌) (F'.app (op ⦋0⦌) k) :=
    fun e k => congrArg (fun φ => φ.app (op ⦋0⦌) k) e
  have mk : ∀ {K L : SSet.{u}} (F : K ⟶ L) {k k' : K _⦋0⦌}
      (_ : SSet.π₀.mk k = SSet.π₀.mk k'),
      SSet.π₀.mk (F.app (op ⦋0⦌) k) = SSet.π₀.mk (F.app (op ⦋0⦌) k') := by
    intro K L F k k' e
    have := congrArg (SSet.mapπ₀ F) e
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  -- the face `012` composes `e` with its inverse, so its long edge is an identity arrow
  have h₃ : IsComposite X (SSet.π₀.mk (mapSpace.ofEdge X e)) g
      (SSet.π₀.mk ((compSpace.composite X _ _ _).app (op ⦋0⦌)
        ((tetraSpace.face₃ X _ _ _ _).app (op ⦋0⦌) T))) :=
    ⟨(tetraSpace.face₃ X _ _ _ _).app (op ⦋0⦌) T, e₁,
      ((congrArg SSet.π₀.mk (app (tetraSpace.face₃_second X _ _ _ _) T)).trans (mk _ e₂)).trans
        hs₁, rfl⟩
  have h₀₂ := mk (hoPullback.fst _ _) (hU h₃ hg)
  have h₀₁ := mk (hoPullback.fst _ _) e₁
  have h₁₃ := mk (hoPullback.fst _ _) ((mk (compSpace.composite X _ _ _) e₂).trans hs₃)
  have hδ : ∀ (σ : (X _⦋3⦌) _⦋0⦌) (i : Fin 4) (j : Fin 3) (f : ⦋1⦌ ⟶ ⦋3⦌),
      SimplexCategory.δ j ≫ SimplexCategory.δ i = f →
      (X.map f.op).app (op ⦋0⦌) σ = (X.δ j).app (op ⦋0⦌) ((X.δ i).app (op ⦋0⦌) σ) := by
    rintro σ i j f rfl
    simp only [SimplicialObject.δ, op_comp, Functor.map_comp]
    rfl
  have kc : ∀ (x y z : (X _⦋0⦌) _⦋0⦌) (c : (compSpace X x y z) _⦋0⦌),
      (hoPullback.fst _ _).app (op ⦋0⦌) ((compSpace.composite X x y z).app (op ⦋0⦌) c) =
        (X.δ 1).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) c) :=
    fun x y z c => hoPullback.map_fst_app _ _ _ _ _ _ c
  have kf : ∀ (x y z : (X _⦋0⦌) _⦋0⦌) (c : (compSpace X x y z) _⦋0⦌),
      (hoPullback.fst _ _).app (op ⦋0⦌) ((compSpace.first X x y z).app (op ⦋0⦌) c) =
        (X.δ 2).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) c) :=
    fun x y z c => hoPullback.map_fst_app _ _ _ _ _ _ c
  refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) T, ?_, ?_, ?_⟩
  · rw [hδ _ 3 2 _ (by ext a; fin_cases a <;> rfl), ← tetraSpace.fst_app_face₃_app]
    exact (congrArg SSet.π₀.mk (kf _ _ _ _).symm).trans (h₀₁.trans (congrArg SSet.π₀.mk
      (hoPullback.fst_app_yonedaEquiv_lift_const e (mapSpace.ofEdge_comm X e))))
  · rw [hδ _ 3 1 _ (by ext a; fin_cases a <;> rfl), ← tetraSpace.fst_app_face₃_app]
    exact (congrArg SSet.π₀.mk (kc _ _ _ _).symm).trans (h₀₂.trans (congrArg SSet.π₀.mk
      (hoPullback.fst_app_yonedaEquiv_lift_const _ (mapSpace.idPoint_comm X _))))
  · rw [hδ _ 0 1 _ (by ext a; fin_cases a <;> rfl), ← tetraSpace.fst_app_face₀_app]
    exact (congrArg SSet.π₀.mk (kc _ _ _ _).symm).trans (h₁₃.trans (congrArg SSet.π₀.mk
      (hoPullback.fst_app_yonedaEquiv_lift_const _ (mapSpace.idPoint_comm X _))))

/-- The space of tetrahedra of a simplicial space with the edges `02` and `13` contracted to
points: the homotopy fibre product of `X_3` and `X_0 × X_0` over `X_1 × X_1`, along the edges
`02` and `13` of a tetrahedron and the identity arrows of a pair of points. In the source this
homotopy fibre product computes the space of maps from the nerve of the walking isomorphism
to a Segal space. -/
noncomputable def contractedTetraSpace (X : SimplicialObject SSet.{u}) : SSet.{u} :=
  hoPullback
    (lift (X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
      (X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op))
    (X.σ 0 ⊗ₘ X.σ 0)

/-- The edge `01` of a tetrahedron with contracted edges `02` and `13`, as a map to the space
`X_1` of arrows. -/
noncomputable def contractedTetraSpace.edge (X : SimplicialObject SSet.{u}) :
    contractedTetraSpace X ⟶ X _⦋1⦌ :=
  hoPullback.fst _ _ ≫ X.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op

/-- The invertible arrows of a Segal space are the arrows that, up to a path in `X_1`, are the
edge `01` of a tetrahedron with contracted edges `02` and `13`: an arrow is invertible exactly
when its path component in `X_1` is the image of a path component of the space of such
tetrahedra. -/
theorem isInvertible_iff_π₀_mk_mem_range_mapπ₀_edge (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (e : (X _⦋1⦌) _⦋0⦌) :
    IsInvertible X e ↔
      SSet.π₀.mk e ∈ Set.range (SSet.mapπ₀ (contractedTetraSpace.edge X)) := by
  have hX := h.1
  have := hX 0
  have := hX 1
  have := kanComplex_tensor (X _⦋1⦌) (X _⦋1⦌)
  have mk : ∀ {K L : SSet.{u}} (F : K ⟶ L) {k k' : K _⦋0⦌}
      (_ : SSet.π₀.mk k = SSet.π₀.mk k'),
      SSet.π₀.mk (F.app (op ⦋0⦌) k) = SSet.π₀.mk (F.app (op ⦋0⦌) k') := by
    intro K L F k k' e
    have := congrArg (SSet.mapπ₀ F) e
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  constructor
  · intro he
    obtain ⟨σ, h₀₁, h₀₂, h₁₃⟩ := exists_tetrahedron_of_isInvertible X h e he
    obtain ⟨t, ht, -⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq
      (lift (X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
        (X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op))
      (X.σ 0 ⊗ₘ X.σ 0) σ (edgeSource X e, edgeTarget X e) (π₀_mk_prod_eq h₀₂ h₁₃)
    have e₁ : (contractedTetraSpace.edge X).app (op ⦋0⦌) t =
        (X.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op).app (op ⦋0⦌) σ :=
      congrArg ((X.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op).app (op ⦋0⦌)) ht
    exact ⟨SSet.π₀.mk (X := contractedTetraSpace X) t,
      (SSet.mapπ₀_mk (contractedTetraSpace.edge X) t).trans
        ((congrArg SSet.π₀.mk e₁).trans h₀₁)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have key := hoPullback.π₀_mk_app_fst_eq _ _ t
    have k₁ := mk (fst _ _) key
    have k₂ := mk (snd _ _) key
    exact (isInvertible_iff_of_π₀_mk_eq X hX hc).1 (isInvertible_edge_zero_one X h _
      ((isInvertible_iff_of_π₀_mk_eq X hX k₁).2 (isInvertible_σ_zero X _))
      ((isInvertible_iff_of_π₀_mk_eq X hX k₂).2 (isInvertible_σ_zero X _)))

/-! ### The space of invertible arrows -/

/-- The vertices of the space of invertible arrows of a simplicial space are its invertible
arrows. -/
theorem mem_invSpace_obj_zero_iff (X : SimplicialObject SSet.{u}) (e : (X _⦋1⦌) _⦋0⦌) :
    e ∈ (invSpace X).obj (op ⦋0⦌) ↔ IsInvertible X e := by
  have h : ∀ i : Fin 1, (X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op e = e := fun i => by
    rw [Subsingleton.elim i 0, SimplexCategory.const_eq_id]
    simp
  constructor
  · intro he
    have h₀ := he 0
    rwa [h] at h₀
  · intro he i
    rw [h]
    exact he

/-- In a simplicial space with discrete levels, a simplex of level `1`, of any degree, lies in
the space of invertible arrows exactly when it is an invertible arrow. -/
theorem mem_invSpace_comp_discrete_iff (Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) (e : Y _⦋1⦌) :
    e ∈ (invSpace (Y ⋙ SimplicialObject.const (Type u))).obj n ↔
      IsInvertible (Y ⋙ SimplicialObject.const (Type u)) e :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- In the nerve of a category, the `1`-simplex of an arrow lies in the space of invertible
arrows exactly when the arrow is an isomorphism. -/
theorem mk₁_mem_invSpace_nerve_iff (C : Type u) [Category.{v} C] {a b : C} (f : a ⟶ b) :
    ComposableArrows.mk₁ f ∈
        (invSpace (nerve C ⋙ SimplicialObject.const (Type (max u v)))).obj (op ⦋0⦌) ↔
      IsIso f :=
  (mem_invSpace_comp_discrete_iff (nerve C) _ _).trans (isInvertible_nerve_iff C f)

/-- In the nerve of the ordered set `0 < 1`, the arrow from `0` to `1` does not lie in the space
of invertible arrows, while the identity arrow of `0` does. -/
theorem mk₁_mem_invSpace_nerve_fin_two :
    ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2))) ∉
        (invSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)).obj (op ⦋0⦌) ∧
      ComposableArrows.mk₁ (𝟙 (0 : Fin 2)) ∈
        (invSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)).obj (op ⦋0⦌) :=
  ⟨fun h => not_isInvertible_nerve_fin_two ((mem_invSpace_comp_discrete_iff _ _ _).1 h),
    (mk₁_mem_invSpace_nerve_iff (Fin 2) (𝟙 0)).2 inferInstance⟩

/-- In a simplicial space whose levels are Kan complexes, the space of invertible arrows is a
union of path components of `X_1`: a simplex of `X_1` lies in it as soon as one of its vertices
is an invertible arrow. -/
theorem mem_invSpace_obj_iff_of_kanComplex (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (n : SimplexCategoryᵒᵖ) (s : (X _⦋1⦌).obj n)
    (i : Fin (n.unop.len + 1)) :
    s ∈ (invSpace X).obj n ↔
      IsInvertible X ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ n.unop i).op s) :=
  ⟨fun h => h i, fun h j =>
    (isInvertible_iff_of_π₀_mk_eq X hX (π₀_mk_vertex_eq (K := X _⦋1⦌) s i j)).1 h⟩

/-- In every simplicial space the degeneracy map `X_0 ⟶ X_1` takes its values in the space of
invertible arrows. -/
theorem range_identity_le_invSpace (X : SimplicialObject SSet.{u}) :
    SSet.Subcomplex.range (X.σ 0) ≤ invSpace X :=
  range_σ_zero_le_invSpace X

/-- The vertices of the space of invertible arrows of a Segal space are the arrows whose path
component in `X_1` is the image of a path component of the space of tetrahedra with contracted
edges `02` and `13`, under the edge `01`. -/
theorem mem_invSpace_obj_zero_iff_π₀_mk_mem_range (X : SimplicialObject SSet.{u})
    (h : IsSegalSpace X) (e : (X _⦋1⦌) _⦋0⦌) :
    e ∈ (invSpace X).obj (op ⦋0⦌) ↔
      SSet.π₀.mk e ∈ Set.range (SSet.mapπ₀ (contractedTetraSpace.edge X)) :=
  (mem_invSpace_obj_zero_iff X e).trans (isInvertible_iff_π₀_mk_mem_range_mapπ₀_edge X h e)

/-! ### Completeness -/

/-- In every simplicial space the degeneracy map `X_0 ⟶ X_1` factors through the space of
invertible arrows, in exactly one way: completeness asks that this one map be a weak homotopy
equivalence. -/
theorem existsUnique_comp_invSpace_ι_eq_σ_zero (X : SimplicialObject SSet.{u}) :
    ∃! φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u}), φ ≫ (invSpace X).ι = X.σ 0 :=
  ⟨SSet.Subcomplex.lift (X.σ 0) (range_σ_zero_le_invSpace X), rfl, fun _ h =>
    (cancel_mono (invSpace X).ι).1 (h.trans (SSet.Subcomplex.lift_ι _ _).symm)⟩

/-- The simplicial space with discrete levels of a simplicial set `Y` is a complete Segal space
exactly when `Y` is strict Segal and its invertible arrows are exactly its degenerate edges. -/
theorem isCompleteSegalSpace_comp_discrete_iff (Y : SSet.{u}) :
    IsCompleteSegalSpace (Y ⋙ SimplicialObject.const (Type u)) ↔
      Y.IsStrictSegal ∧ ∀ e : Y _⦋1⦌,
        IsInvertible (Y ⋙ SimplicialObject.const (Type u)) e ↔ ∃ v, Y.σ (0 : Fin 1) v = e :=
  (isCompleteSegalSpace_iff_exists _).trans
    ⟨fun h => ⟨(isSegalSpace_comp_discrete_iff Y).1 h.1, fun e =>
        (mem_invSpace_comp_discrete_iff Y _ e).symm.trans
          ((exists_isWeakEquivalence_σ_comp_discrete_iff Y _).1 h.2 e)⟩,
      fun h => ⟨(isSegalSpace_comp_discrete_iff Y).2 h.1,
        (exists_isWeakEquivalence_σ_comp_discrete_iff Y _).2 fun e =>
          (mem_invSpace_comp_discrete_iff Y _ e).trans (h.2 e)⟩⟩

/-- The nerve of the category with two objects and exactly one arrow between any two of them,
in which the two objects are isomorphic but different, is a Segal space that is not complete. -/
theorem not_isCompleteSegalSpace_nerve_codiscrete_bool :
    IsSegalSpace (nerve (Codiscrete Bool) ⋙ SimplicialObject.const Type) ∧
      ¬ IsCompleteSegalSpace (nerve (Codiscrete Bool) ⋙ SimplicialObject.const Type) :=
  ⟨isSegalSpace_nerve_comp_discrete _,
    not_isCompleteSegalSpace_nerve_comp_discrete_codiscrete_bool⟩

/-! ### Constant simplicial spaces -/

/-- The constant simplicial space on a simplicial set `K` is a Segal space exactly when `K` is
a Kan complex: the Segal squares of a constant simplicial space have identities as sides. -/
theorem isSegalSpace_const_obj_iff (K : SSet.{u}) :
    IsSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) ↔ SSet.KanComplex K :=
  ⟨fun h => h.1 0, fun h =>
    ⟨fun _ => h, fun _ _ =>
      IsHomotopyPullback.of_isWeakEquivalence_lift (X := K) (Y := K) (Z := K) (by simp)
        (isWeakEquivalence_hoPullback_lift_id (𝟙 K))⟩⟩

/-- The levels of a Segal space are Kan complexes: the constant simplicial space on the
simplicial interval `Δ[1]`, which is not a Kan complex, is not a Segal space, although all its
Segal squares have identities as sides. -/
theorem not_isSegalSpace_const_obj_stdSimplex_one :
    ¬ IsSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u})) :=
  fun h => not_kanComplex_stdSimplex_one ((isSegalSpace_const_obj_iff _).1 h)

/-- In the constant simplicial space on a simplicial set `K`, a path in `K` gives an arrow from
its start to its end: the space of arrows between the two end points of a path is not empty. -/
theorem nonempty_mapSpace_const_obj_of_path (K : SSet.{u}) (γ : Δ[1] ⟶ K) :
    Nonempty ((mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj K)
      (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
      (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) _⦋0⦌) := by
  have h₀ : (SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ K) ≫
        CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K) =
      MonoidalClosed.curry (CartesianMonoidalCategory.lift
          (SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
          (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ γ)) ≫ pathSpace.ev _ 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    ext : 1 <;> simp [pathSpace.incl, SSet.const_comp]
  have h₁ : 𝟙 Δ[0] ≫ CartesianMonoidalCategory.lift
        (SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
        (SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) =
      MonoidalClosed.curry (CartesianMonoidalCategory.lift
          (SSet.const (γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
          (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ γ)) ≫ pathSpace.ev _ 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    ext : 1 <;> simp [pathSpace.incl, SSet.const_comp]
  exact ⟨SSet.yonedaEquiv (hoPullback.mk _ _ _ h₀ h₁)⟩

/-- In the constant simplicial space on the simplicial interval `Δ[1]`, the space of arrows from
the vertex `0` to the vertex `1` is not empty, although the two vertices are different points
of level `0`: the end points of an arrow are prescribed only up to paths. -/
theorem nonempty_mapSpace_const_obj_stdSimplex_one :
    Nonempty ((mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))
        (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) ∧
      (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) ≠
        SSet.stdSimplex.obj₀Equiv.symm 1 :=
  ⟨nonempty_mapSpace_const_obj_of_path Δ[1] (𝟙 _), fun h =>
    absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h) (by decide)⟩

/-- In the constant simplicial space on the nerve of a preordered set there is an arrow from `a`
to `b` exactly when `a` and `b` have a common lower bound: the paths of a point of a space of
arrows run from the end points of the arrow to the prescribed points, which matters when level `0`
is not a Kan complex. -/
theorem nonempty_mapSpace_const_nerve_iff (P : Type u) [Preorder P] (a b : P) :
    Nonempty ((mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj (nerve P))
      (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b)) _⦋0⦌) ↔ ∃ c : P, c ≤ a ∧ c ≤ b :=
  Supplements.nonempty_mapSpace_const_nerve_iff P a b

/-- In the constant simplicial space on the nerve of a group `G`, whose only object has the
elements of `G` as loops, the classes of arrows from the object to itself correspond to the
elements of `G`, although level `1` has only one path component: a point of a space of arrows
is an arrow together with paths of objects from its two end points, and its class depends on
these paths. -/
theorem nonempty_equiv_π₀_mapSpace_const_obj_nerve_singleObj (G : Type u) [Group G] :
    Nonempty (SSet.π₀ (mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj (nerve (SingleObj G)))
        (ComposableArrows.mk₀ (SingleObj.star G)) (ComposableArrows.mk₀ (SingleObj.star G))) ≃
          G) ∧
      Subsingleton (SSet.π₀ (nerve (SingleObj G))) :=
  ⟨GroupNerve.nonempty_equiv_π₀_mapSpace G, GroupNerve.subsingleton_π₀ G⟩

/-- In the constant simplicial space on a simplicial set `K`, the identity arrow of a point is
a composite of itself with itself: the point, regarded as a triangle, is a composition
witness. -/
theorem isComposite_idPoint_const_obj (K : SSet.{u}) (e : K _⦋0⦌) :
    IsComposite ((Functor.const SimplexCategoryᵒᵖ).obj K)
      (SSet.π₀.mk (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e))
      (SSet.π₀.mk (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e))
      (SSet.π₀.mk (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e)) :=
  isComposite_idPoint_idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e

/-- In a constant simplicial space every arrow is an identity arrow, hence invertible. -/
theorem isInvertible_const_obj (K : SSet.{u}) (e : K _⦋0⦌) :
    IsInvertible ((Functor.const SimplexCategoryᵒᵖ).obj K) e :=
  ⟨⟨_, isComposite_idPoint_const_obj K e⟩, ⟨_, isComposite_idPoint_const_obj K e⟩⟩

/-- In a constant simplicial space the space of invertible arrows is all of level `1`. -/
theorem invSpace_const_obj (K : SSet.{u}) :
    invSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) = ⊤ :=
  top_unique fun _ _ _ _ => isInvertible_const_obj K _

/-- In the constant simplicial space on the interval `Δ[1]` the edge of the interval is a
`1`-simplex of the space of invertible arrows: the space holds the paths between invertible
arrows, not only the arrows. -/
theorem objEquiv_symm_id_mem_invSpace_const_obj :
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌) ∈
      (invSpace ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))).obj (op ⦋1⦌) := by
  rw [invSpace_const_obj]
  trivial

/-! ### A complete Segal space whose invertible arrows are not only the identities -/

/-- The simplicial space whose level `k` is the nerve of the codiscrete category on the set of
`k`-simplices of a simplicial set `S`, with the structure maps induced by those of `S`. When `S`
is the nerve of a category `E` with exactly one arrow between any two objects, a `k`-simplex of
`S` is a functor from `[k]` to `E`, and between two such functors there is exactly one natural
transformation, an isomorphism: the level `k` is then the nerve of the groupoid of the functors
from `[k]` to `E` and their natural isomorphisms, and the simplicial space is the
classification diagram `N(E, Iso E)` of `E`. -/
abbrev codiscreteSpace (S : SSet.{u}) : SimplicialObject SSet.{u} :=
  S ⋙ Codiscrete.functorToCat ⋙ nerveFunctor

/-- Between two functors to a codiscrete category there is exactly one natural transformation:
the functors from `[k]` to a codiscrete category, with their natural transformations, form the
codiscrete category on the set of these functors, the set of `k`-simplices of the nerve. -/
theorem nonempty_unique_hom_composableArrows_codiscrete (T : Type u) (k : ℕ)
    (F G : ComposableArrows (Codiscrete T) k) : Nonempty (Unique (F ⟶ G)) :=
  ⟨{ default := { app := fun _ => ⟨⟩, naturality := fun _ _ _ => rfl }
     uniq := fun _ => NatTrans.ext (funext fun _ => rfl) }⟩

/-- In the simplicial space `codiscreteSpace S` of a simplicial set `S` with a vertex every
arrow is invertible: level `1` is connected, and the identity arrows are invertible. -/
theorem invSpace_codiscreteSpace (S : SSet.{u}) [Nonempty (S _⦋0⦌)] :
    invSpace (codiscreteSpace S) = ⊤ := by
  have hK : ∀ m : ℕ, SSet.KanComplex ((codiscreteSpace S) _⦋m⦌) :=
    fun m => kanComplex_nerve_codiscrete _
  refine top_unique fun n s _ => ?_
  refine (mem_invSpace_obj_iff_of_kanComplex _ hK n s 0).2 ?_
  have x₀ : ((codiscreteSpace S) _⦋0⦌) _⦋0⦌ :=
    nerveEquiv.symm (Codiscrete.mk (Classical.arbitrary (S _⦋0⦌)))
  exact (isInvertible_iff_of_π₀_mk_eq _ hK (π₀_mk_eq_nerve_codiscrete _ _ _)).1
    (isInvertible_σ_zero _ x₀)

/-- The simplicial space `codiscreteSpace S` of a simplicial set `S` with a vertex is a complete
Segal space: its levels are contractible Kan complexes, so that all its structure maps are
weak homotopy equivalences, and among them the map from level `0` to the space of invertible
arrows, which is all of level `1`. -/
theorem isCompleteSegalSpace_codiscreteSpace (S : SSet.{u}) [Nonempty (S _⦋0⦌)] :
    IsCompleteSegalSpace (codiscreteSpace S) := by
  have hK : ∀ m : ℕ, SSet.KanComplex ((codiscreteSpace S) _⦋m⦌) :=
    fun m => kanComplex_nerve_codiscrete _
  have hw : ∀ {m n : SimplexCategory} (θ : m ⟶ n),
      IsWeakEquivalence ((codiscreteSpace S).map θ.op) := fun {m n} θ => by
    have : Nonempty (S.obj (op n)) :=
      (inferInstance : Nonempty (S _⦋0⦌)).map (S.map (n.const ⦋0⦌ 0).op)
    exact isWeakEquivalence_nerveMap_functorOfFun _
  refine (isCompleteSegalSpace_iff_exists _).2 ⟨isSegalSpace_of_isWeakEquivalence_map _ hK hw,
    SSet.Subcomplex.lift _ (range_σ_zero_le_invSpace _), rfl, ?_⟩
  have hι : IsIso (invSpace (codiscreteSpace S)).ι := by
    rw [invSpace_codiscreteSpace]
    exact (SSet.Subcomplex.topIso _).isIso_hom
  exact IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso (invSpace (codiscreteSpace S)).ι) (hw (SimplexCategory.σ 0))

/-- The edge of the nerve of the category with the two objects `false` and `true` and exactly
one arrow between any two of them that goes from `false` to `true`. -/
def codiscreteBoolEdge : (nerve (Codiscrete Bool)) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := Codiscrete.mk false) (X₁ := Codiscrete.mk true) ⟨⟩

/-- In the classification diagram of the category with two objects and exactly one arrow
between any two of them, the arrow between the two different objects is not an identity arrow:
the degeneracy map from level `0` to level `1` is not onto on vertices. -/
theorem not_surjective_σ_zero_app_codiscreteSpace_bool :
    ¬ Function.Surjective
      (((codiscreteSpace (nerve (Codiscrete Bool))).σ (0 : Fin 1)).app (op ⦋0⦌)) := by
  intro hs
  obtain ⟨x, hx⟩ := hs (nerveEquiv.symm (Codiscrete.mk codiscreteBoolEdge))
  have h₁ := congrArg (nerveCodiscreteVertexIso ((nerve (Codiscrete Bool)) _⦋1⦌)).hom hx
  have h₂ := congrArg (fun φ : (nerve (Codiscrete ((nerve (Codiscrete Bool)) _⦋0⦌))) _⦋0⦌ ⟶
      (nerve (Codiscrete Bool)) _⦋1⦌ => φ x)
    (nerveMap_functorOfFun_app_comp_nerveCodiscreteVertexIso_hom
      ((nerve (Codiscrete Bool)).σ (0 : Fin 1)))
  have h₃ : (nerve (Codiscrete Bool)).σ (0 : Fin 1)
      ((nerveCodiscreteVertexIso ((nerve (Codiscrete Bool)) _⦋0⦌)).hom x) =
      codiscreteBoolEdge :=
    h₂.symm.trans h₁
  have h₄ := δ_σ_zero (nerve (Codiscrete Bool))
    ((nerveCodiscreteVertexIso ((nerve (Codiscrete Bool)) _⦋0⦌)).hom x)
  rw [h₃] at h₄
  have f : (Codiscrete.mk false : Codiscrete Bool) ⟶ Codiscrete.mk true := ⟨⟩
  have h₅ : nerveEquiv.symm (Codiscrete.mk false) = nerveEquiv.symm (Codiscrete.mk true) :=
    (nerve.edgeMk f).src_eq.symm.trans (h₄.2.trans (h₄.1.symm.trans (nerve.edgeMk f).tgt_eq))
  exact Bool.noConfusion (congrArg Codiscrete.as (nerveEquiv.symm.injective h₅))

/-- Completeness asks for a weak homotopy equivalence and not for an isomorphism. The
classification diagram of the category with two objects and exactly one arrow between any two
of them is a complete Segal space, although the map from level `0` to its space of invertible
arrows is not an isomorphism: every arrow is invertible, and the arrow between the two different
objects is no identity arrow. -/
theorem isCompleteSegalSpace_codiscreteSpace_bool_and_not_isIso :
    IsCompleteSegalSpace (codiscreteSpace (nerve (Codiscrete Bool))) ∧
      ∀ φ : (codiscreteSpace (nerve (Codiscrete Bool))) _⦋0⦌ ⟶
          (invSpace (codiscreteSpace (nerve (Codiscrete Bool))) : SSet.{0}),
        φ ≫ (invSpace (codiscreteSpace (nerve (Codiscrete Bool)))).ι =
            (codiscreteSpace (nerve (Codiscrete Bool))).σ 0 →
          ¬ IsIso φ := by
  have : Nonempty ((nerve (Codiscrete Bool)) _⦋0⦌) := ⟨nerveEquiv.symm (Codiscrete.mk true)⟩
  refine ⟨isCompleteSegalSpace_codiscreteSpace _, fun φ hφ hiso => ?_⟩
  have hι : IsIso (invSpace (codiscreteSpace (nerve (Codiscrete Bool)))).ι := by
    rw [invSpace_codiscreteSpace]
    exact (SSet.Subcomplex.topIso _).isIso_hom
  have hσ : IsIso ((codiscreteSpace (nerve (Codiscrete Bool))).σ (0 : Fin 1)) := by
    rw [← hφ]
    infer_instance
  exact not_surjective_σ_zero_app_codiscreteSpace_bool
    ((isIso_iff_bijective _).1 (NatIso.isIso_app_of_isIso _ (op ⦋0⦌))).2

/-! ### The classification diagram of a category -/

/-- In a simplicial space whose levels are Kan complexes and whose degeneracy map `X_0 ⟶ X_1`
is a weak homotopy equivalence, every arrow lies in the path component of an identity arrow, so
that the space of invertible arrows is all of level `1`. -/
theorem invSpace_eq_top_of_isWeakEquivalence_σ (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (h : IsWeakEquivalence (X.σ (0 : Fin 1))) :
    invSpace X = ⊤ :=
  top_unique fun n s _ i => by
    obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2
      (SSet.π₀.mk ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ n.unop i).op s))
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact (isInvertible_iff_of_π₀_mk_eq X hX hc).1 (isInvertible_σ_zero X x)

/-- The classification diagram `N(C, Iso C)` of a category `C` is a Segal space: its levels are
nerves of groupoids, the level `m + n` is the fibre product of the levels `m` and `n` over the
level `0`, and the map from the level `n` to the level `0` sending a chain to its first vertex
is a Kan fibration, so that this fibre product is a homotopy fibre product. -/
theorem isSegalSpace_isoNerve (C : Type u) [Category.{v} C] : IsSegalSpace (isoNerve C) := by
  have hK : ∀ k : ℕ, SSet.KanComplex ((isoNerve C) _⦋k⦌) := fun k => kanComplex_isoNerve_obj C _
  refine ⟨hK, fun m n => ?_⟩
  have := fibration_isoNerve_map_const C n 0
  have sq := (isPullback_isoNerve_map_subinterval C m n).flip
  have := hK m
  have := hK n
  have := hK 0
  exact .of_isWeakEquivalence_lift sq.w.symm (isWeakEquivalence_hoPullback_lift_of_isPullback sq)

/-- When every arrow of a category `C` is an isomorphism, every arrow of its classification
diagram is invertible: the space of invertible arrows is all of level `1`. -/
theorem invSpace_isoNerve_eq_top (C : Type u) [Category.{v} C] [IsGroupoid C] :
    invSpace (isoNerve C) = ⊤ :=
  invSpace_eq_top_of_isWeakEquivalence_σ _ (fun _ => kanComplex_isoNerve_obj C _)
    (isWeakEquivalence_isoNerve_map C _)

/-- A map of Segal spaces that induces weak homotopy equivalences on all spaces of arrows
reflects invertible arrows of the homotopy categories: the inverses of the image of an arrow
come from classes of arrows of the source, whose composites with the arrow are identity classes
because their images are. -/
theorem HoArrow.IsIso.of_map_of_isSegalSpace {Z Z' : SimplicialObject SSet.{u}}
    (h : IsSegalSpace Z) (h' : IsSegalSpace Z') (φ : Z ⟶ Z')
    (hφ : ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y)) {u : HoArrow Z}
    (hu : (u.map φ).IsIso) : u.IsIso := by
  have key : ∀ {a b : (Z _⦋0⦌) _⦋0⦌} (p : SSet.π₀ (mapSpace Z a b))
      (q : SSet.π₀ (mapSpace Z b a)),
      HigherCat.IsComposite Z' (SSet.mapπ₀ (mapSpace.map φ a b) p)
        (SSet.mapπ₀ (mapSpace.map φ b a) q)
        (SSet.π₀.mk (mapSpace.idPoint Z' ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) a))) →
      HigherCat.IsComposite Z p q (SSet.π₀.mk (mapSpace.idPoint Z a)) := by
    intro a b p q hpq
    obtain ⟨w, hw, -⟩ := existsUnique_isComposite_of_isSegalSpace Z h p q
    have h₁ := (existsUnique_isComposite_of_isSegalSpace Z' h' _ _).unique (hw.map φ) hpq
    rwa [← (hφ a a).bijective_mapπ₀.1 (h₁.trans (mapSpace.mapπ₀_map_idPoint φ a).symm)]
  obtain ⟨x, y, p⟩ := u
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hu
  constructor
  · obtain ⟨x₁, y₁, z₁, u₁, v₁, w₁, h1, e1, e2, e3⟩ := hv
    cases e1
    cases e3
    cases e2
    obtain ⟨q, rfl⟩ := (hφ y x).bijective_mapπ₀.2 v₁
    exact ⟨⟨y, x, q⟩, _, _, _, _, _, _, key p q h1, rfl, rfl, rfl⟩
  · obtain ⟨x₁, y₁, z₁, u₁, v₁, w₁, h1, e1, e2, e3⟩ := hv'
    cases e2
    cases e3
    cases e1
    obtain ⟨q, rfl⟩ := (hφ y x).bijective_mapπ₀.2 u₁
    exact ⟨⟨y, x, q⟩, _, _, _, _, _, _, key q p h1, rfl, rfl, rfl⟩

/-- A map of Segal spaces that induces weak homotopy equivalences on all spaces of arrows
preserves and reflects invertible arrows: an arrow is invertible exactly when its image is. -/
theorem isInvertible_map_iff_of_isSegalSpace {Z Z' : SimplicialObject SSet.{u}}
    (h : IsSegalSpace Z) (h' : IsSegalSpace Z') (φ : Z ⟶ Z')
    (hφ : ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y))
    (e : (Z _⦋1⦌) _⦋0⦌) :
    IsInvertible Z' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) ↔ IsInvertible Z e := by
  rw [← HoArrow.isIso_ofEdge_iff, ← HoArrow.isIso_ofEdge_iff, ← HoArrow.map_ofEdge]
  exact ⟨HoArrow.IsIso.of_map_of_isSegalSpace h h' φ hφ, HoArrow.IsIso.map φ⟩

/-- The natural map from the nerve of a category `C`, with discrete levels, to the
classification diagram `N(C, Iso C)` induces weak homotopy equivalences on all spaces of
arrows: the space of arrows of the classification diagram between two objects of `C` is
weakly equivalent to the discrete set of the arrows of `C` between them. The map sending an
arrow of the classification diagram to its source and target is a Kan fibration, whose fibre
over two objects of `C` is that discrete set. -/
theorem isWeakEquivalence_mapSpace_map_isoNerveIncl (C : Type u) [Category.{v} C]
    (x y : (nerve C) _⦋0⦌) : IsWeakEquivalence (mapSpace.map (isoNerveIncl C) x y) := by
  let X : SimplicialObject SSet.{max u v} := nerve C ⋙ discrete
  let F : X _⦋1⦌ ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ := lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let g : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ := lift (SSet.const x) (SSet.const y)
  have hZ : HasConstantPaths (X _⦋0⦌ ⊗ X _⦋0⦌) := discreteSpace.hasConstantPaths₂ _ _
  have := fibration_lift_isoNerve_map_const C
  have sq := isPullback_isoNerveIncl_app_one C x y (S := discreteFibre F g) Subtype.val
    Subtype.val_injective
    (fun e => ⟨fun ⟨s, hs⟩ => hs ▸ ⟨congrArg Prod.fst s.2, congrArg Prod.snd s.2⟩,
      fun h => ⟨⟨e, Prod.ext h.1 h.2⟩, rfl⟩⟩) (SSet.const pointVertex ≫ 𝟙 _)
  have h := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left sq
  have e : (discreteFibreIso hZ F g).inv ≫ mapSpace.map (isoNerveIncl C) x y =
      hoPullback.lift sq.w := by
    change discreteFibre.incl F g ≫ hoPullback.map _ _ _ _ _ = _
    unfold discreteFibre.incl
    rw [hoPullback.lift_map]
  exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (discreteFibreIso hZ F g).inv)
    (e ▸ h)

/-- In the classification diagram `N(C, Iso C)` of a category `C` the path components of the
space of arrows from `a` to `b` are the arrows of `C` from `a` to `b`, as in the nerve of `C`,
although the level `0`, the nerve of the groupoid of the isomorphisms of `C`, is not
discrete. -/
theorem nonempty_π₀_mapSpace_isoNerve_equiv (C : Type u) [Category.{v} C] (a b : C) :
    Nonempty (SSet.π₀ (mapSpace (isoNerve C)
        (((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) (nerveEquiv.symm a))
        (((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) (nerveEquiv.symm b))) ≃ (a ⟶ b)) := by
  have h := (isWeakEquivalence_mapSpace_map_isoNerveIncl C (nerveEquiv.symm a)
    (nerveEquiv.symm b)).bijective_mapπ₀
  exact ⟨((Equiv.ofBijective _ (bijective_π₀_mk_ofEdge_nerve C a b)).trans
    (Equiv.ofBijective _ h)).symm⟩

/-- The classification diagram of a group `G`, viewed as a category with one object. The space
of all its arrows has a single path component, since any two elements of `G` are isomorphic as
arrows; but the space of arrows from the object to itself has one path component for each
element of `G`. So the space of arrows between two points is a homotopy fibre, which records
the paths in level `0` from the two ends of an arrow to the two points: it is not the part of
the space of all arrows whose ends lie in the path components of the two points. -/
theorem π₀_mapSpace_isoNerve_singleObj (G : Type u) [Group G] :
    Subsingleton (SSet.π₀ ((isoNerve (SingleObj G)) _⦋1⦌)) ∧
      Nonempty (SSet.π₀ (mapSpace (isoNerve (SingleObj G))
        (((isoNerveIncl (SingleObj G)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (nerveEquiv.symm (SingleObj.star G)))
        (((isoNerveIncl (SingleObj G)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (nerveEquiv.symm (SingleObj.star G)))) ≃ G) := by
  refine ⟨?_, ?_⟩
  · have hsub : Subsingleton (SSet.π₀ (nerve (SingleObj G))) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      exact congrArg SSet.π₀.mk (nerveEquiv.injective (Subsingleton.elim _ _))
    exact @Function.Surjective.subsingleton _ _ _ hsub (isWeakEquivalence_isoNerveConst_app
      (SingleObj G) (op ⦋1⦌)).bijective_mapπ₀.surjective
  · obtain ⟨e⟩ := nonempty_π₀_mapSpace_isoNerve_equiv (SingleObj G) (SingleObj.star G)
      (SingleObj.star G)
    exact ⟨e.trans (SingleObj.toEnd G).toEquiv.symm⟩

/-- In the classification diagram of a category `C` an arrow, which is a chain of one arrow of
`C`, is invertible exactly when that arrow of `C` is an isomorphism. -/
theorem isInvertible_isoNerve_iff (C : Type u) [Category.{v} C]
    (s : ((isoNerve C) _⦋1⦌) _⦋0⦌) :
    IsInvertible (isoNerve C) s ↔ IsIso (ComposableArrows.hom (s.obj 0).of) := by
  have hs : ((isoNerveIncl C).app (op ⦋1⦌)).app (op ⦋0⦌) (s.obj 0).of = s :=
    ComposableArrows.ext₀ rfl
  have h1 := isInvertible_map_iff_of_isSegalSpace (isSegalSpace_nerve_comp_discrete C)
    (isSegalSpace_isoNerve C) (isoNerveIncl C) (isWeakEquivalence_mapSpace_map_isoNerveIncl C)
    (s.obj 0).of
  rw [hs] at h1
  refine h1.trans ?_
  have h2 := isInvertible_nerve_comp_discrete_iff C (ComposableArrows.hom (s.obj 0).of)
  rwa [ComposableArrows.mk₁_hom] at h2

/-- The space of invertible arrows of the classification diagram of a category `C`: a chain of
isomorphisms between arrows of `C` lies in it exactly when all these arrows of `C` are
isomorphisms. -/
theorem mem_invSpace_isoNerve_iff (C : Type u) [Category.{v} C] (n : SimplexCategoryᵒᵖ)
    (t : ((isoNerve C) _⦋1⦌).obj n) :
    t ∈ (invSpace (isoNerve C)).obj n ↔ ∀ i, IsIso (ComposableArrows.hom (t.obj i).of) :=
  forall_congr' fun _ => isInvertible_isoNerve_iff C _

/-- The simplicial space `codiscreteSpace` of the nerve of a codiscrete category is its
classification diagram. -/
theorem nonempty_isoNerve_codiscrete_iso (T : Type u) :
    Nonempty (isoNerve (Codiscrete T) ≅ codiscreteSpace (nerve (Codiscrete T))) :=
  ⟨isoNerveCodiscreteIso T⟩

end HigherCat

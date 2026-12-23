import Canon.HigherCat.StrictSegalCondition
import Canon.HigherCat.SegalSpace
import Canon.HigherCat.StrictSegalCondition.Witnesses.DiscreteSpaces
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.PrismBoundary
import Canon.Lemmas.HigherCat.SpineSpace
import Canon.Lemmas.HigherCat.TwoCochains

/-!
# Tests of the strict Segal condition

The target of the `k`-th Segal map is shown to be the ordinary fibre product of `k` copies of
`Z_1` over `Z_0`, by its universal property and, for `k = 2`, as a pullback square of Mathlib;
over a discrete space of objects this fibre product is a homotopy fibre product, and the second
Segal map is compared with the square of the Segal condition.

The strict Segal condition is then computed on simplicial spaces with discrete levels, where it
is Mathlib's strict Segal condition on a simplicial set and agrees with the Segal condition; on
a diagram of contractible spaces whose Segal maps are weak homotopy equivalences without being
isomorphisms; on constant diagrams; on the two ways of regarding a simplicial space as a
diagram with two directions, which show that the condition is imposed in the first direction;
and on the boundary of a prism, whose Segal maps are weak homotopy equivalences at the second
index `0` and not at the second index `1`, which shows that it is imposed for all values of the
other index.

A simplicial space is regarded as a diagram with one direction by `ofSimplicial`, extended by a
constant second direction by `NUpleSimplicialSpace.extension`, and placed in the second
direction, constant in the first, by `NUpleSimplicialSpace.vertical`.

Finally the condition is compared with the Segal maps
`CategoryTheory.SimplicialObject.segalMap` of simplicial objects of Delta-generated topological
spaces: on a simplicial set, whose sets of simplices are discrete spaces of either kind, they are
weak homotopy equivalences exactly when the condition holds.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The fibre product and the Segal map -/

section FibreProduct

variable (Z : SimplicialObject SSet.{u})

/-- The universal property of the ordinary fibre product `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1`: a family
of `k` maps into `Z_1`, the target of each being the source of the next one, is the family of
components of exactly one map into `spineSpace Z k`. -/
theorem existsUnique_comp_arrow_eq (k : ℕ) {T : SSet.{u}} (g : Fin k → (T ⟶ Z _⦋1⦌))
    (hg : ∀ i j : Fin k, i.val + 1 = j.val → g i ≫ Z.δ 0 = g j ≫ Z.δ 1) :
    ∃! f : T ⟶ spineSpace Z k, ∀ i, f ≫ spineSpace.arrow Z k i = g i :=
  ⟨spineSpace.lift g hg, spineSpace.lift_comp_arrow g hg,
    fun _ hf => spineSpace.hom_ext fun i => (hf i).trans (spineSpace.lift_comp_arrow g hg i).symm⟩

/-- Consecutive components of a map into `spineSpace Z k` are composable: the target of one is
the source of the next. -/
theorem comp_arrow_comp_δ (k : ℕ) {T : SSet.{u}} (f : T ⟶ spineSpace Z k) (i j : Fin k)
    (h : i.val + 1 = j.val) :
    (f ≫ spineSpace.arrow Z k i) ≫ Z.δ 0 = (f ≫ spineSpace.arrow Z k j) ≫ Z.δ 1 := by
  rw [Category.assoc, Category.assoc, spineSpace.arrow_comp_δ Z k i j h]

/-- For `k = 2` the target of the Segal map is the pullback `Z_1 ×_{Z_0} Z_1` of Mathlib, formed
with the target map `d_0` on the first factor and the source map `d_1` on the second. -/
theorem spineSpace_two_isPullback :
    IsPullback (spineSpace.arrow Z 2 0) (spineSpace.arrow Z 2 1) (Z.δ 0) (Z.δ 1) :=
  isPullback_spineSpace_two Z

/-- The components of the `k`-th Segal map are the restrictions to the successive edges
`{i, i + 1}` of the `k`-simplex. -/
theorem strictSegalMap_comp_arrow_eq (k : ℕ) (i : Fin k) :
    strictSegalMap Z k ≫ spineSpace.arrow Z k i = Z.map (SimplexCategory.mkOfSucc i).op :=
  strictSegalMap_comp_arrow Z k i

/-- The components of the second Segal map are the face maps `d_2` and `d_0`, which restrict a
triangle to its first and to its last edge. -/
theorem strictSegalMap_two_comp_arrow :
    strictSegalMap Z 2 ≫ spineSpace.arrow Z 2 0 = Z.δ 2 ∧
      strictSegalMap Z 2 ≫ spineSpace.arrow Z 2 1 = Z.δ 0 := by
  have h₀ : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 := by decide
  have h₁ : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by decide
  exact ⟨(strictSegalMap_comp_arrow Z 2 0).trans (by rw [h₀]; rfl),
    (strictSegalMap_comp_arrow Z 2 1).trans (by rw [h₁]; rfl)⟩

/-- The first Segal map is an isomorphism: the fibre product with one factor is `Z_1`. -/
theorem strictSegalMap_one_isIso : IsIso (strictSegalMap Z 1) :=
  isIso_strictSegalMap_one Z

/-- Over a discrete space of objects the ordinary fibre product is a homotopy fibre product:
if `Z_0` is discrete and `Z_1` is a Kan complex, the second Segal map is a weak homotopy
equivalence exactly when the square with corner `Z_2`, sides the restrictions `d_2` and `d_0` to
the first and the last edge, and base `Z_0` is a homotopy pullback square, as the Segal
condition asks. -/
theorem isWeakEquivalence_strictSegalMap_two_iff_isHomotopyPullback {S : Type u}
    (e : Z _⦋0⦌ ≅ discrete.obj S) [SSet.KanComplex (Z _⦋1⦌)] :
    IsWeakEquivalence (strictSegalMap Z 2) ↔
      IsHomotopyPullback (Z.δ 2 : Z _⦋2⦌ ⟶ Z _⦋1⦌) (Z.δ 0 : Z _⦋2⦌ ⟶ Z _⦋1⦌)
        (Z.δ 0 : Z _⦋1⦌ ⟶ Z _⦋0⦌) (Z.δ 1 : Z _⦋1⦌ ⟶ Z _⦋0⦌) := by
  have hK : SSet.KanComplex (Z _⦋0⦌) := kanComplex_of_isIso e.hom
  have w : (Z.δ 2 : Z _⦋2⦌ ⟶ Z _⦋1⦌) ≫ (Z.δ 0 : Z _⦋1⦌ ⟶ Z _⦋0⦌) = Z.δ 0 ≫ Z.δ 1 :=
    SimplicialObject.δ_comp_δ Z (i := (0 : Fin 2)) (j := 1) (by decide)
  have hl : Limits.pullback.lift (Z.δ 2) (Z.δ 0) w =
      strictSegalMap Z 2 ≫ (isPullback_spineSpace_two Z).isoPullback.hom := by
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      exact (strictSegalMap_two_comp_arrow Z).1.symm
    · rw [Limits.pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
      exact (strictSegalMap_two_comp_arrow Z).2.symm
  rw [isHomotopyPullback_iff w,
    (hasConstantPaths_of_iso e).isWeakEquivalence_hoPullback_lift_iff _ _ w, hl]
  exact ⟨fun h => h.comp (isWeakEquivalence_of_isIso _),
    fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h⟩

end FibreProduct

/-! ### One direction -/

section OneDirection

/-- A simplicial space, regarded as a diagram with one direction, satisfies the strict Segal
condition exactly when its Segal maps `Z_k ⟶ Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` with `k > 0` are weak
homotopy equivalences. -/
theorem satisfiesStrictSegalCondition_ofSimplicial_iff (Z : SimplicialObject SSet.{u}) :
    SatisfiesStrictSegalCondition (ofSimplicial.obj Z) ↔
      ∀ k : ℕ, 0 < k → IsWeakEquivalence (strictSegalMap Z k) :=
  ⟨fun h k hk => h k hk (zeroIndex 1), fun h k hk _ => h k hk⟩

/-- A simplicial set, regarded as a simplicial space with discrete levels, satisfies the strict
Segal condition exactly when it is strict Segal in the sense of Mathlib: every simplex is
determined by its spine and every path of edges is a spine. -/
theorem satisfiesStrictSegalCondition_discrete_iff (Y : SSet.{u}) :
    SatisfiesStrictSegalCondition (ofSimplicial.obj (Y ⋙ discrete)) ↔ Y.IsStrictSegal := by
  rw [satisfiesStrictSegalCondition_ofSimplicial_iff]
  constructor
  · intro h
    refine ⟨fun k => ?_⟩
    obtain _ | k := k
    · exact spine_zero_bijective Y
    · exact (isWeakEquivalence_strictSegalMap_comp_discrete_iff _ Y k.succ_pos).1 (h _ k.succ_pos)
  · intro h k hk
    exact (isWeakEquivalence_strictSegalMap_comp_discrete_iff k Y hk).2 (SSet.IsStrictSegal.segal k)

/-- The nerve of a category, with discrete levels, satisfies the strict Segal condition: a
chain of `k` composable morphisms is a `k`-simplex. -/
theorem satisfiesStrictSegalCondition_nerve (C : Type u) [Category.{u} C] :
    SatisfiesStrictSegalCondition (ofSimplicial.obj (nerve C ⋙ discrete)) :=
  (satisfiesStrictSegalCondition_discrete_iff _).2 inferInstance

/-- The inner horn `Λ[2, 1]`, two composable arrows without a composite, with discrete levels,
does not satisfy the strict Segal condition. -/
theorem not_satisfiesStrictSegalCondition_horn :
    ¬ SatisfiesStrictSegalCondition (ofSimplicial.obj ((Λ[2, 1] : SSet.{u}) ⋙ discrete)) :=
  fun h => not_isStrictSegal_horn_two_one ((satisfiesStrictSegalCondition_discrete_iff _).1 h)

/-- With discrete levels the strict Segal condition is the Segal condition: over a discrete
space of objects the homotopy fibre products are the ordinary ones. -/
theorem isSegalSpace_comp_discrete_iff_satisfiesStrictSegalCondition (Y : SSet.{u}) :
    IsSegalSpace (Y ⋙ discrete) ↔
      SatisfiesStrictSegalCondition (ofSimplicial.obj (Y ⋙ discrete)) :=
  (isSegalSpace_comp_discrete_iff_isStrictSegal Y).trans
    (satisfiesStrictSegalCondition_discrete_iff Y).symm

end OneDirection

/-! ### Weak homotopy equivalences that are not isomorphisms -/

/-- The Segal maps of a diagram that satisfies the strict Segal condition need not be
isomorphisms. Take the simplicial space whose level `k` is the nerve of the codiscrete category
on the set of `k`-simplices of `twoCochains`, a simplicial set with one vertex, one edge and two
triangles. Its levels are contractible, and its levels `0` and `1` are points, so that the
fibre products are points and the Segal maps are weak homotopy equivalences; but its level `2`
has two vertices, so that the second Segal map is not an isomorphism. -/
theorem satisfiesStrictSegalCondition_codiscrete :
    SatisfiesStrictSegalCondition
        (ofSimplicial.obj (twoCochains ⋙ Codiscrete.functorToCat ⋙ nerveFunctor)) ∧
      ¬ IsIso (strictSegalMap (twoCochains ⋙ Codiscrete.functorToCat ⋙ nerveFunctor) 2) := by
  have h1 : ∀ m : SimplexCategoryᵒᵖ, Subsingleton
      (((twoCochains ⋙ Codiscrete.functorToCat ⋙ nerveFunctor) _⦋1⦌).obj m) := fun m =>
    have := subsingleton_twoCochains 1 (by decide)
    subsingleton_nerve_codiscrete_obj (twoCochains _⦋1⦌) m
  have hT : ∀ (k : ℕ) (m : SimplexCategoryᵒᵖ) (a b : (spineSpace
      (twoCochains ⋙ Codiscrete.functorToCat ⋙ nerveFunctor) k).obj m), a = b := fun k m a b =>
    Subtype.ext (funext fun i => (h1 m).elim _ _)
  constructor
  · rw [satisfiesStrictSegalCondition_ofSimplicial_iff]
    intro k hk
    have hne : Nonempty (twoCochains _⦋k⦌) := ⟨twoCochains.zero _⟩
    have hP : ∀ m : SimplexCategoryᵒᵖ, Subsingleton ((nerve (Codiscrete PUnit.{1})).obj m) :=
      subsingleton_nerve_codiscrete_obj PUnit.{1}
    let q : spineSpace (twoCochains ⋙ Codiscrete.functorToCat ⋙ nerveFunctor) k ⟶
        nerve (Codiscrete PUnit.{1}) :=
      spineSpace.arrow _ k ⟨0, hk⟩ ≫
        nerveMap (Codiscrete.functorOfFun fun _ : twoCochains _⦋1⦌ => PUnit.unit)
    have hq : IsIso q := by
      have : ∀ m, IsIso (q.app m) := fun m => (isIso_iff_bijective _).2
        ⟨fun a b _ => hT k m a b, fun y => by
          obtain ⟨z⟩ := nonempty_nerve_codiscrete_obj (twoCochains _⦋k⦌) m
          exact ⟨(strictSegalMap _ k).app m z, (hP m).elim _ _⟩⟩
      exact NatIso.isIso_of_isIso_app q
    have hcomp : strictSegalMap (twoCochains ⋙ Codiscrete.functorToCat ⋙ nerveFunctor) k ≫ q =
        nerveMap (Codiscrete.functorOfFun fun _ : twoCochains _⦋k⦌ => PUnit.unit) := by
      ext m x
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso q)
      (hcomp ▸ isWeakEquivalence_nerveMap_functorOfFun _)
  · intro h
    have happ := NatIso.isIso_app_of_isIso
      (strictSegalMap (twoCochains ⋙ Codiscrete.functorToCat ⋙ nerveFunctor) 2) (op ⦋0⦌)
    have hinj := ((isIso_iff_bijective _).1 happ).1
    have he : (Codiscrete.equivFun (X := twoCochains _⦋2⦌) (n := 0)).symm
          (fun _ => twoCochains.zero (op ⦋2⦌)) =
        (Codiscrete.equivFun (X := twoCochains _⦋2⦌) (n := 0)).symm
          (fun _ => twoCochains.top) := hinj (hT 2 _ _ _)
    exact twoCochains.zero_ne_top (congrFun (Codiscrete.equivFun.symm.injective he) 0)

/-! ### Constant diagrams -/

/-- A constant diagram on any simplicial set satisfies the strict Segal condition: the fibre
products of `k > 0` copies of `K` over `K` are `K`, and the Segal maps are isomorphisms. -/
theorem satisfiesStrictSegalCondition_const (n : ℕ) (K : SSet.{u}) :
    SatisfiesStrictSegalCondition
      ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj K) := by
  intro k hk j
  have := isIso_strictSegalMap_const k K hk
  exact isWeakEquivalence_of_isIso (strictSegalMap ((Functor.const SimplexCategoryᵒᵖ).obj K) k)

/-! ### Two directions -/

section TwoDirections

variable (Z : SimplicialObject SSet.{u})

/-- The diagram `(k, l) ↦ Z_k`, which is `Z` in the first direction and constant in the second,
satisfies the strict Segal condition exactly when `Z` does. -/
theorem satisfiesStrictSegalCondition_extension_iff :
    SatisfiesStrictSegalCondition (ofSimplicial.obj Z).extension ↔
      SatisfiesStrictSegalCondition (ofSimplicial.obj Z) :=
  ⟨fun h k hk _ => h k hk (zeroIndex 2), fun h k hk _ => h k hk (zeroIndex 1)⟩

/-- The diagram `(k, l) ↦ Z_l`, which is constant in the first direction and `Z` in the second,
satisfies the strict Segal condition whatever `Z` is: the condition concerns the first
direction only. -/
theorem satisfiesStrictSegalCondition_vertical :
    SatisfiesStrictSegalCondition (vertical Z) := by
  intro k hk j
  rw [vertical_slice_zero]
  have := isIso_strictSegalMap_const k (Z.obj (op (j 1))) hk
  exact isWeakEquivalence_of_isIso _

/-- The diagram `(k, l) ↦ Λ[2, 1]_k`, the inner horn in the first direction, does not satisfy
the strict Segal condition, while the diagram `(k, l) ↦ Λ[2, 1]_l` does. -/
theorem not_satisfiesStrictSegalCondition_extension_horn :
    ¬ SatisfiesStrictSegalCondition
      (ofSimplicial.obj ((Λ[2, 1] : SSet.{u}) ⋙ discrete)).extension :=
  fun h => not_satisfiesStrictSegalCondition_horn
    ((satisfiesStrictSegalCondition_extension_iff _).1 h)

/-- The condition is imposed at every value of the second index, not only at the value `0`:
there is a diagram with two directions whose Segal maps at the second index `0` are all weak
homotopy equivalences and which does not satisfy the strict Segal condition. The diagram is the
boundary of the prism `Δ[2] × Δ[1]` with discrete levels, the pairs of a simplex of `Δ[2]` and
a simplex of `Δ[1]` of which the first lies in the boundary of `Δ[2]` or the second is
constant. Its row at the second index `0` is two copies of `Δ[2]`; its row at the second index
`1` contains a copy of the boundary of `Δ[2]`, in which the two edges `0 → 1 → 2` are the
spine of no triangle. -/
theorem exists_isWeakEquivalence_slice_zeroIndex_not_satisfiesStrictSegalCondition :
    ∃ X : NUpleSimplicialSpace.{0} 2,
      (∀ k : ℕ, 0 < k → IsWeakEquivalence (strictSegalMap (X.slice 0 (zeroIndex 2)) k)) ∧
        ¬ SatisfiesStrictSegalCondition X :=
  ⟨prismBoundary ⋙ discrete, isWeakEquivalence_strictSegalMap_prismBoundary_zero, fun h =>
    not_isWeakEquivalence_strictSegalMap_prismBoundary_one (h 2 (by decide) _)⟩

end TwoDirections

/-! ### Diagrams of topological spaces -/

section TopologicalSpaces

variable (Y : SSet.{0})

/-- On the sets of simplices of a simplicial set `Y`, regarded as discrete spaces of either kind,
the strict Segal condition on diagrams of simplicial sets holds exactly when every Segal map
`CategoryTheory.SimplicialObject.segalMap` of the diagram of Delta-generated topological spaces
is a weak homotopy equivalence. -/
theorem satisfiesStrictSegalCondition_discrete_iff_segalMap :
    SatisfiesStrictSegalCondition (ofSimplicial.obj (Y ⋙ discrete)) ↔
      ∀ n, DeltaGenerated.weakHomotopyEquivalences (SimplicialObject.segalMap
        (Y ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated) n) :=
  (satisfiesStrictSegalCondition_discrete_iff Y).trans
    (weakHomotopyEquivalences_segalMap_discreteSpace_iff Y).symm

end TopologicalSpaces

end HigherCat

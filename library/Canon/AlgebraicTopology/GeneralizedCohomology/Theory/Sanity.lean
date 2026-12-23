/-
Tests for generalized cohomology theories.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Canon.Lemmas.AlgebraicTopology.TripleSequence
import Canon.Lemmas.AlgebraicTopology.VanishingFunctions
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible
import Canon.Models.WeakEquivalence.Main
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for `TopPair.GeneralizedCohomologyTheory`

* The maps of pairs: `tripleIncl₁_fst`, `tripleIncl₁_snd`, `tripleIncl₂_fst`, `tripleIncl₂_snd`
  and `excisionMap_fst_apply`, `excisionMap_snd_apply` say what the inclusions of the pairs of a
  triple and the inclusion of excision are on the spaces and on the subspaces.
* Consequences of the axioms, for every theory: the connecting homomorphism of a triple is the
  restriction followed by that of a pair, `pairδ`, so that it is no further datum
  (`δ_eq_map_comp_pairδ`); the sequence of a pair is exact (`exact_pair₁`, `exact_pair₂`,
  `exact_pair₃`); the groups of a pair `(Y, Y)` and of the empty space are trivial
  (`subsingleton_obj_diag`, `subsingleton_obj_empty`); a map between contractible spaces
  induces isomorphisms (`isIso_map_of_contractibleSpace`), for instance the projection of the
  real line to a point (`isIso_map_const_real`).
* Triples of subspaces: for subsets `Z ⊆ Y` of a space `X` the theory gives the connecting
  homomorphism `subsetδ` from `Aⁿ(Y, Z)` to `Aⁿ⁺¹(X, Y)` and the exact sequence of the pairs of
  subspaces `(X, Y)`, `(X, Z)` and `(Y, Z)` (`exact_subset₁`, `exact_subset₂`, `exact_subset₃`),
  with the inclusions `subsetIncl₁` and `subsetIncl₂`: the triples of the source.
* Theories from their restriction to pairs: `ofPairs` builds a theory from functors, connecting
  homomorphisms of pairs and the exact sequences of pairs, by the theorem of Eilenberg and
  Steenrod on the sequence of a triple; `ofCohomologyTheory` applies it to the older
  `CohomologyTheory`, which has connecting homomorphisms of pairs only.
* Singular cohomology `singular R M` with coefficients in a module `M` is a generalized
  cohomology theory, with `H⁰(pt) ≅ M` (`singularPointEquiv`) and `Hⁿ(pt) = 0` for `n ≠ 0`
  (`subsingleton_singular_point`).  Hence some theory has a non-trivial group of a point
  (`exists_nontrivial_point`), and every abelian group is the group `A⁰(pt)` of some theory
  (`exists_point_addEquiv`): the dimension axiom is not imposed.
* A non-example: the functions that vanish on the subspace, with zero connecting homomorphisms,
  satisfy exactness, excision and additivity, but are not the groups of a theory
  (`not_exists_A_eq_vanishingFunctions`).
* Invariance is asked under weak homotopy equivalences, not only homotopy equivalences: the
  bijection from the discrete space `ℕ` onto the convergent sequence `ℕ ∪ {∞}` is a weak
  homotopy equivalence (`isWeakHomotopyEquiv_natToOnePoint`), the two spaces are not homotopy
  equivalent (`not_nonempty_homotopyEquiv_nat_onePoint`), and every theory takes the map to
  isomorphisms (`isIso_map_natToOnePoint`).
-/

namespace TopPair.GeneralizedCohomologyTheory

open CategoryTheory Opposite Topology

universe u

/-! ### The maps of pairs -/

section Maps

variable {Z Y X : TopCat.{u}} (i : Z ⟶ Y) (k : Y ⟶ X) (hi : IsEmbedding i) (hk : IsEmbedding k)

/-- The inclusion of `(Y, Z)` in `(X, Z)` is `k` on the spaces. -/
theorem tripleIncl₁_fst : Hom.fst (tripleIncl₁ i k hi hk) = k :=
  rfl

/-- The inclusion of `(Y, Z)` in `(X, Z)` is the identity on the subspaces. -/
theorem tripleIncl₁_snd : Hom.snd (tripleIncl₁ i k hi hk) = 𝟙 Z :=
  rfl

/-- The inclusion of `(X, Z)` in `(X, Y)` is the identity on the spaces. -/
theorem tripleIncl₂_fst : Hom.fst (tripleIncl₂ i k hi hk) = 𝟙 X :=
  rfl

/-- The inclusion of `(X, Z)` in `(X, Y)` is `i` on the subspaces. -/
theorem tripleIncl₂_snd : Hom.snd (tripleIncl₂ i k hi hk) = i :=
  rfl

/-- The inclusion of `(X − U, Y − U)` in `(X, Y)` sends a point of `X − U` to itself. -/
theorem excisionMap_fst_apply (X : TopCat.{u}) (Y U : Set X) (x : ↥Uᶜ) :
    Hom.fst (excisionMap X Y U) x = x.1 :=
  rfl

/-- The inclusion of `(X − U, Y − U)` in `(X, Y)` sends a point of `Y − U` to itself. -/
theorem excisionMap_snd_apply (X : TopCat.{u}) (Y U : Set X)
    (y : ↥(Subtype.val ⁻¹' Y : Set ↥Uᶜ)) :
    Subtype.val (p := (· ∈ Y)) (Hom.snd (excisionMap X Y U) y) = y.1.1 :=
  rfl

end Maps

/-! ### Consequences of the axioms -/

section Consequences

variable (T : GeneralizedCohomologyTheory.{u})

/-- The connecting homomorphism `Aⁿ(Y) ⟶ Aⁿ⁺¹(X, Y)` of a pair `(X, Y)`, given by an embedding
`k : Y ⟶ X`: the connecting homomorphism of the triple `∅ ⊆ Y ⊆ X`. -/
def pairδ (n : ℤ) {Y X : TopCat.{u}} (k : Y ⟶ X) (hk : IsEmbedding k) :
    (T.A n).obj (op (incl.obj Y)) ⟶ (T.A (n + 1)).obj (op (TopPair.of k hk)) :=
  T.δ n (TopCat.isInitialPEmpty.to Y) k (Topology.IsOpenEmbedding.of_isEmpty _).1 hk

/-- The connecting homomorphism of a triple `Z ⊆ Y ⊆ X` is the restriction
`Aⁿ(Y, Z) ⟶ Aⁿ(Y)` followed by the connecting homomorphism of the pair `(X, Y)`.  So the
connecting homomorphisms of the triples are determined by those of the pairs. -/
theorem δ_eq_map_comp_pairδ (n : ℤ) {Z Y X : TopCat.{u}} (i : Z ⟶ Y) (k : Y ⟶ X)
    (hi : IsEmbedding i) (hk : IsEmbedding k) :
    T.δ n i k hi hk = (T.A n).map (j (TopPair.of i hi)).op ≫ T.pairδ n k hk := by
  have h := T.δ_naturality n (i := TopCat.isInitialPEmpty.to Y) (k := k) (i' := i) (k' := k)
    (Topology.IsOpenEmbedding.of_isEmpty _).1 hk hi hk
    (TopCat.isInitialPEmpty.to Z) (𝟙 Y) (𝟙 X) (by ext x; cases x) rfl
  have e : (T.A (n + 1)).map (TopPair.ofHom (X := TopPair.of k hk) (Y := TopPair.of k hk)
      (𝟙 X) (𝟙 Y) rfl).op = 𝟙 _ := (T.A (n + 1)).map_id _
  exact ((Category.comp_id _).symm.trans (congrArg (T.δ n i k hi hk ≫ ·) e.symm)).trans h.symm

/-- The groups `Aⁿ(Y, Y)` are trivial. -/
theorem subsingleton_obj_diag (n : ℤ) (Y : TopCat.{u}) :
    Subsingleton ((T.A n).obj (op (diag.obj Y))) := by
  have h := T.exact₁ n (𝟙 Y) (𝟙 Y) IsEmbedding.id IsEmbedding.id
  have e₁ : (T.A n).map (tripleIncl₁ (𝟙 Y) (𝟙 Y) IsEmbedding.id IsEmbedding.id).op =
      𝟙 ((T.A n).obj (op (diag.obj Y))) := (T.A n).map_id _
  have e₂ : (T.A n).map (tripleIncl₂ (𝟙 Y) (𝟙 Y) IsEmbedding.id IsEmbedding.id).op =
      𝟙 ((T.A n).obj (op (diag.obj Y))) := (T.A n).map_id _
  have hz : ∀ w : (T.A n).obj (op (diag.obj Y)), w = 0 := fun w =>
    (congrArg (fun g => g.hom w) e₁).symm.trans
      ((h w).2 ⟨w, congrArg (fun g => g.hom w) e₂⟩)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The groups `Aⁿ(∅)` of the empty space are trivial: the empty space is the disjoint union of
the empty family. -/
theorem subsingleton_obj_empty (n : ℤ) :
    Subsingleton ((T.A n).obj (op (incl.obj (TopCat.of PEmpty.{u + 1})))) := by
  have h := T.additive n PEmpty.{u + 1} (fun a => a.elim)
  have hS : Subsingleton ((T.A n).obj (op (incl.obj
      (TopCat.of (Σ α : PEmpty.{u + 1}, (α.elim : TopCat.{u})))))) := h.injective.subsingleton
  let f : TopCat.of PEmpty.{u + 1} ⟶ TopCat.of (Σ α : PEmpty.{u + 1}, (α.elim : TopCat.{u})) :=
    TopCat.ofHom ⟨fun a => a.elim, continuous_of_discreteTopology⟩
  let g : TopCat.of (Σ α : PEmpty.{u + 1}, (α.elim : TopCat.{u})) ⟶ TopCat.of PEmpty.{u + 1} :=
    TopCat.ofHom ⟨fun p => p.1, continuous_sigma fun a => a.elim⟩
  have hfg : f ≫ g = 𝟙 _ := by ext a; cases a
  have e : (T.A n).map (incl.map g).op ≫ (T.A n).map (incl.map f).op = 𝟙 _ :=
    ((T.A n).map_comp _ _).symm.trans
      ((congrArg (fun q => (T.A n).map (incl.map q).op) hfg).trans
        ((congrArg (fun q : incl.obj (TopCat.of PEmpty.{u + 1}) ⟶ incl.obj (TopCat.of PEmpty) =>
          (T.A n).map q.op) (incl.map_id _)).trans ((T.A n).map_id _)))
  refine ⟨fun x y => ?_⟩
  have hx := congrArg (fun q => q.hom x) e
  have hy := congrArg (fun q => q.hom y) e
  have hxy : ((T.A n).map (incl.map g).op).hom x = ((T.A n).map (incl.map g).op).hom y :=
    Subsingleton.elim _ _
  exact hx.symm.trans ((congrArg ((T.A n).map (incl.map f).op).hom hxy).trans hy)

private theorem exact_pair_aux₁ (n : ℤ) {Y X : TopCat.{u}} (k : Y ⟶ X) (hk : IsEmbedding k)
    (g : TopCat.of PEmpty.{u + 1} ⟶ X) (hg : IsEmbedding g)
    (e : TopCat.isInitialPEmpty.to Y ≫ k = g) :
    Function.Exact
      ((T.A n).map (TopPair.ofHom (X := TopPair.of g hg) (Y := TopPair.of k hk) (𝟙 X)
        (TopCat.isInitialPEmpty.to Y) (e.trans (Category.comp_id g).symm)).op).hom
      ((T.A n).map (TopPair.ofHom (X := incl.obj Y) (Y := TopPair.of g hg) k (𝟙 _)
        ((Category.id_comp g).trans e.symm)).op).hom := by
  subst e
  exact T.exact₁ n _ k _ hk

private theorem exact_pair_aux₂ (n : ℤ) {Y X : TopCat.{u}} (k : Y ⟶ X) (hk : IsEmbedding k)
    (g : TopCat.of PEmpty.{u + 1} ⟶ X) (hg : IsEmbedding g)
    (e : TopCat.isInitialPEmpty.to Y ≫ k = g) :
    Function.Exact
      ((T.A n).map (TopPair.ofHom (X := incl.obj Y) (Y := TopPair.of g hg) k (𝟙 _)
        ((Category.id_comp g).trans e.symm)).op).hom
      (T.pairδ n k hk).hom := by
  subst e
  exact T.exact₂ n _ k _ hk

private theorem exact_pair_aux₃ (n : ℤ) {Y X : TopCat.{u}} (k : Y ⟶ X) (hk : IsEmbedding k)
    (g : TopCat.of PEmpty.{u + 1} ⟶ X) (hg : IsEmbedding g)
    (e : TopCat.isInitialPEmpty.to Y ≫ k = g) :
    Function.Exact (T.pairδ n k hk).hom
      ((T.A (n + 1)).map (TopPair.ofHom (X := TopPair.of g hg) (Y := TopPair.of k hk) (𝟙 X)
        (TopCat.isInitialPEmpty.to Y) (e.trans (Category.comp_id g).symm)).op).hom := by
  subst e
  exact T.exact₃ n _ k _ hk

/-- The sequence of a pair `(X, Y)` is exact at `Aⁿ(X)`: the case `Z = ∅` of the sequence of a
triple. -/
theorem exact_pair₁ (n : ℤ) {Y X : TopCat.{u}} (k : Y ⟶ X) (hk : IsEmbedding k) :
    Function.Exact ((T.A n).map (j (TopPair.of k hk)).op).hom
      ((T.A n).map (incl.map k).op).hom :=
  exact_pair_aux₁ T n k hk (TopCat.isInitialPEmpty.to X) _ (TopCat.isInitialPEmpty.hom_ext _ _)

/-- The sequence of a pair `(X, Y)` is exact at `Aⁿ(Y)`. -/
theorem exact_pair₂ (n : ℤ) {Y X : TopCat.{u}} (k : Y ⟶ X) (hk : IsEmbedding k) :
    Function.Exact ((T.A n).map (incl.map k).op).hom (T.pairδ n k hk).hom :=
  exact_pair_aux₂ T n k hk (TopCat.isInitialPEmpty.to X) _ (TopCat.isInitialPEmpty.hom_ext _ _)

/-- The sequence of a pair `(X, Y)` is exact at `Aⁿ⁺¹(X, Y)`. -/
theorem exact_pair₃ (n : ℤ) {Y X : TopCat.{u}} (k : Y ⟶ X) (hk : IsEmbedding k) :
    Function.Exact (T.pairδ n k hk).hom ((T.A (n + 1)).map (j (TopPair.of k hk)).op).hom :=
  exact_pair_aux₃ T n k hk (TopCat.isInitialPEmpty.to X) _ (TopCat.isInitialPEmpty.hom_ext _ _)

/-- A map between contractible spaces induces isomorphisms: it is a weak homotopy
equivalence. -/
theorem isIso_map_of_contractibleSpace (n : ℤ) {X' X : TopCat.{u}} [ContractibleSpace X']
    [ContractibleSpace X] (f : X' ⟶ X) : IsIso ((T.A n).map (incl.map f).op) :=
  T.weakEquiv n f (ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace f.hom)

/-- The projection of the real line to a point induces an isomorphism `Aⁿ(pt) ⟶ Aⁿ(ℝ)`. -/
theorem isIso_map_const_real (T : GeneralizedCohomologyTheory.{0}) (n : ℤ) :
    IsIso ((T.A n).map (incl.map (TopCat.ofHom (ContinuousMap.const ℝ PUnit.unit) :
      TopCat.of ℝ ⟶ TopCat.of PUnit)).op) :=
  isIso_map_of_contractibleSpace T n _

end Consequences

/-! ### Triples of subspaces -/

section Subsets

variable (T : GeneralizedCohomologyTheory.{u}) {X : TopCat.{u}}

/-- For subsets `Y` and `Z` of a space `X`, the inclusion of the pair `(Y, Y ∩ Z)` of subspaces
of `Y` in the pair `(X, Z)`. -/
def subsetIncl₁ (Y Z : Set X) :
    ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z) ⟶ ofSubset Z :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun z => ⟨z.1.1, z.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩)

/-- For subsets `Z ⊆ Y` of a space `X`, the inclusion of the pair `(X, Z)` in the pair
`(X, Y)`. -/
def subsetIncl₂ {Y Z : Set X} (h : Z ⊆ Y) : ofSubset Z ⟶ ofSubset Y :=
  TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩)

/-- For subsets `Y` and `Z` of a space `X`, the connecting homomorphism
`Aⁿ(Y, Y ∩ Z) ⟶ Aⁿ⁺¹(X, Y)` of the triple `Y ∩ Z ⊆ Y ⊆ X` of subspaces with their
inclusions. -/
def subsetδ (n : ℤ) (Y Z : Set X) :
    (T.A n).obj (op (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z))) ⟶
      (T.A (n + 1)).obj (op (ofSubset Y)) :=
  T.δ n (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map (ofSubset Y).map
    (isEmbedding_map _) (isEmbedding_map _)

variable {Y Z : Set X} (h : Z ⊆ Y)

/-- The pair `(X, Z)` of a triple of subspaces `Z ⊆ Y ⊆ X`, as the pair of the composite of
the inclusions, is isomorphic to the pair `(X, Z)` of the subset `Z`. -/
private def subsetIso :
    TopPair.of ((ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map ≫ (ofSubset Y).map)
      ((isEmbedding_map (ofSubset Y)).comp (isEmbedding_map _)) ≅ ofSubset Z where
  hom := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨fun z => ⟨z.1.1, z.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩)
  inv := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨fun z => ⟨⟨z.1, h z.2⟩, z.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩)
  hom_inv_id := by ext x <;> rfl
  inv_hom_id := by ext x <;> rfl

private theorem bijective_map_subsetIso_hom (n : ℤ) :
    Function.Bijective ((T.A n).map (subsetIso h).hom.op).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

private theorem map_tripleIncl₂_subset (n : ℤ) :
    (T.A n).map (tripleIncl₂ (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map
        (ofSubset Y).map (isEmbedding_map _) (isEmbedding_map _)).op =
      (T.A n).map (subsetIncl₂ h).op ≫ (T.A n).map (subsetIso h).hom.op := by
  have e : tripleIncl₂ (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map
      (ofSubset Y).map (isEmbedding_map _) (isEmbedding_map _) =
        (subsetIso h).hom ≫ subsetIncl₂ h := by
    ext x <;> rfl
  exact (congrArg (fun q => (T.A n).map q.op) e).trans ((T.A n).map_comp _ _)

private theorem map_subsetIncl₁ (n : ℤ) :
    (T.A n).map (subsetIncl₁ Y Z).op =
      (T.A n).map (subsetIso h).hom.op ≫
        (T.A n).map (tripleIncl₁ (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map
          (ofSubset Y).map (isEmbedding_map _) (isEmbedding_map _)).op := by
  have e : subsetIncl₁ Y Z =
      tripleIncl₁ (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map
        (ofSubset Y).map (isEmbedding_map _) (isEmbedding_map _) ≫ (subsetIso h).hom := by
    ext x <;> rfl
  exact (congrArg (fun q => (T.A n).map q.op) e).trans ((T.A n).map_comp _ _)

/-- For subsets `Z ⊆ Y ⊆ X` the sequence of the pairs of subspaces is exact at `Aⁿ(X, Z)`. -/
theorem exact_subset₁ (n : ℤ) :
    Function.Exact ((T.A n).map (subsetIncl₂ h).op).hom
      ((T.A n).map (subsetIncl₁ Y Z).op).hom := by
  have hU := bijective_map_subsetIso_hom T h n
  have ha := map_tripleIncl₂_subset T h n
  have hb := map_subsetIncl₁ T h n
  have hex := T.exact₁ n (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map
    (ofSubset Y).map (isEmbedding_map _) (isEmbedding_map _)
  intro x
  refine (((congrArg (fun q => q.hom x = 0) hb).to_iff).trans
    (hex (((T.A n).map (subsetIso h).hom.op).hom x))).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hU.1 ((congrArg (fun q => q.hom w) ha).symm.trans hw)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, congrArg (fun q => q.hom w) ha⟩

include h in
/-- For subsets `Z ⊆ Y ⊆ X` the sequence of the pairs of subspaces is exact at `Aⁿ(Y, Z)`. -/
theorem exact_subset₂ (n : ℤ) :
    Function.Exact ((T.A n).map (subsetIncl₁ Y Z).op).hom (T.subsetδ n Y Z).hom := by
  have hU := bijective_map_subsetIso_hom T h n
  have hb := map_subsetIncl₁ T h n
  have hex := T.exact₂ n (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map
    (ofSubset Y).map (isEmbedding_map _) (isEmbedding_map _)
  intro y
  refine (hex y).trans ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := hU.2 w
    exact ⟨x, congrArg (fun q => q.hom x) hb⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (congrArg (fun q => q.hom x) hb).symm⟩

/-- For subsets `Z ⊆ Y ⊆ X` the sequence of the pairs of subspaces is exact at
`Aⁿ⁺¹(X, Y)`. -/
theorem exact_subset₃ (n : ℤ) :
    Function.Exact (T.subsetδ n Y Z).hom ((T.A (n + 1)).map (subsetIncl₂ h).op).hom := by
  have hU := bijective_map_subsetIso_hom T h (n + 1)
  have ha := map_tripleIncl₂_subset T h (n + 1)
  have hex := T.exact₃ n (ofSubset (X := TopCat.of ↥Y) (Subtype.val ⁻¹' Z)).map
    (ofSubset Y).map (isEmbedding_map _) (isEmbedding_map _)
  intro w
  refine Iff.trans ⟨fun hw => ?_, fun hw => ?_⟩ (hex w)
  · exact (congrArg (fun q => q.hom w) ha).trans
      ((congrArg ((T.A (n + 1)).map (subsetIso h).hom.op).hom hw).trans (map_zero _))
  · exact hU.1 (((congrArg (fun q => q.hom w) ha).symm.trans hw).trans (map_zero _).symm)

end Subsets

/-! ### Theories from their restriction to pairs -/

/-- A generalized cohomology theory from its restriction to pairs: functors `Aⁿ` with natural
connecting homomorphisms `dⁿ : Aⁿ(Y) ⟶ Aⁿ⁺¹(X, Y)` of pairs, for which the sequence of every
pair is exact and which satisfy the three other axioms.  The connecting homomorphism of a triple
is the restriction `Aⁿ(Y, Z) ⟶ Aⁿ(Y)` followed by `dⁿ`, and the sequence of a triple is exact
by the theorem of Eilenberg and Steenrod. -/
noncomputable def ofPairs (A : ℤ → TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})
    (d : ∀ n : ℤ, proj₂.op ⋙ incl.op ⋙ A n ⟶ A (n + 1))
    (h₁ : ∀ (n : ℤ) (P : TopPair.{u}),
      Function.Exact ((A n).map (j P).op).hom ((A n).map (incl.map P.map).op).hom)
    (h₂ : ∀ (n : ℤ) (P : TopPair.{u}),
      Function.Exact ((A n).map (incl.map P.map).op).hom ((d n).app (op P)).hom)
    (h₃ : ∀ (n : ℤ) (P : TopPair.{u}),
      Function.Exact ((d n).app (op P)).hom ((A (n + 1)).map (j P).op).hom)
    (hw : ∀ (n : ℤ) {X' X : TopCat.{u}} (f : X' ⟶ X),
      f.hom.IsWeakHomotopyEquiv → IsIso ((A n).map (incl.map f).op))
    (he : ∀ (n : ℤ) (X : TopCat.{u}) (Y U : Set X),
      U ⊆ Y → closure U ⊆ interior Y → IsIso ((A n).map (excisionMap X Y U).op))
    (ha : ∀ (n : ℤ) (ι : Type u) (X : ι → TopCat.{u}),
      Function.Bijective fun a : (A n).obj (op (incl.obj (TopCat.of (Σ α, X α)))) =>
        fun α => ((A n).map (incl.map (TopCat.sigmaι.{u, u} X α)).op).hom a) :
    GeneralizedCohomologyTheory.{u} where
  A := A
  δ n _ _ _ i k hi hk := TripleSequence.δ A d i k hi hk n
  δ_naturality n _ _ _ _ _ _ _ _ _ _ hi hk hi' hk' fZ fY fX wi wk :=
    TripleSequence.δ_naturality A d _ _ hi hk n hi' hk' fZ fY fX wi wk
  weakEquiv := hw
  exact₁ n _ _ _ i k hi hk := TripleSequence.exact₁ A d i k hi hk h₁ h₂ h₃ n
  exact₂ n _ _ _ i k hi hk := TripleSequence.exact₂ A d i k hi hk h₁ h₂ h₃ n
  exact₃ n _ _ _ i k hi hk := TripleSequence.exact₃ A d i k hi hk h₁ h₂ h₃ n
  excision := he
  additive := ha

/-- A cohomology theory of the older kind `CohomologyTheory`, with connecting homomorphisms of
pairs, the exact sequences of pairs and homotopy invariance besides the three other axioms, is
a generalized cohomology theory with the same groups. -/
noncomputable def ofCohomologyTheory (E : CohomologyTheory.{u}) :
    GeneralizedCohomologyTheory.{u} :=
  ofPairs E.A E.δ E.exact_left E.exact_mid E.exact_right (fun n _ _ f hf => E.weakEquiv n f hf)
    (fun n X Y U _ h => E.excision n X Y U h) E.additive

/-- The groups of the theory of a `CohomologyTheory` are its groups. -/
theorem ofCohomologyTheory_A (E : CohomologyTheory.{u}) : (ofCohomologyTheory E).A = E.A :=
  rfl

/-! ### Singular cohomology -/

/-- Singular cohomology `Hⁿ(X, Y; M)` with coefficients in a module `M` over a commutative ring
`R`, as a generalized cohomology theory. -/
noncomputable def singular (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    GeneralizedCohomologyTheory.{u} :=
  ofPairs (SingularCohomology.cohomology R M) (SingularCohomology.δ R M)
    (SingularCohomology.exact_left R M) (SingularCohomology.exact_mid R M)
    (SingularCohomology.exact_right R M)
    (fun n _ _ f hf => SingularCohomology.weakEquiv R M n f hf)
    (fun n X Y U _ h => SingularCohomology.excision R M n X Y U h)
    (fun n _ X => SingularCohomology.additive X R M n)

/-- The singular cohomology group `H⁰(pt; M)` of a point is `M`. -/
noncomputable def singularPointEquiv (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    ((singular R M).A 0).obj (op (incl.obj (TopCat.of PUnit.{u + 1}))) ≃+ M :=
  SingularCohomology.coeffEquiv R M

/-- The singular cohomology groups `Hⁿ(pt; M)` of a point are trivial for `n ≠ 0`. -/
theorem subsingleton_singular_point (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (n : ℤ)
    (hn : n ≠ 0) :
    Subsingleton (((singular R M).A n).obj (op (incl.obj (TopCat.of PUnit.{u + 1})))) :=
  SingularCohomology.subsingleton_coeff R M n hn

/-- There is a generalized cohomology theory whose group `A⁰(pt)` of a point is not trivial. -/
theorem exists_nontrivial_point : ∃ T : GeneralizedCohomologyTheory.{0},
    Nontrivial ((T.A 0).obj (op (incl.obj (TopCat.of PUnit)))) :=
  ⟨singular ℤ (ModuleCat.of ℤ ℤ),
    (singularPointEquiv ℤ (ModuleCat.of ℤ ℤ)).toEquiv.nontrivial⟩

/-- Every abelian group is the group `A⁰(pt)` of a point in some generalized cohomology theory:
no dimension axiom is imposed. -/
theorem exists_point_addEquiv (M : Type) [AddCommGroup M] :
    ∃ T : GeneralizedCohomologyTheory.{0},
      Nonempty ((T.A 0).obj (op (incl.obj (TopCat.of PUnit))) ≃+ M) :=
  ⟨singular ℤ (ModuleCat.of ℤ M), ⟨singularPointEquiv ℤ (ModuleCat.of ℤ M)⟩⟩

/-! ### No dimension axiom: the shifted theory -/

/-- The shift of a generalized cohomology theory: the theory with the groups `Aⁿ⁺¹` in degree `n`
and the connecting homomorphisms `δⁿ⁺¹`.  Every axiom holds for it, degree by degree. -/
def shift (T : GeneralizedCohomologyTheory.{u}) : GeneralizedCohomologyTheory.{u} where
  A n := T.A (n + 1)
  δ n _ _ _ i k hi hk := T.δ (n + 1) i k hi hk
  δ_naturality n _ _ _ _ _ _ _ _ _ _ hi hk hi' hk' fZ fY fX wi wk :=
    T.δ_naturality (n + 1) hi hk hi' hk' fZ fY fX wi wk
  weakEquiv n _ _ f hf := T.weakEquiv (n + 1) f hf
  exact₁ n _ _ _ i k hi hk := T.exact₁ (n + 1) i k hi hk
  exact₂ n _ _ _ i k hi hk := T.exact₂ (n + 1) i k hi hk
  exact₃ n _ _ _ i k hi hk := T.exact₃ (n + 1) i k hi hk
  excision n X Y U h h' := T.excision (n + 1) X Y U h h'
  additive n ι X := T.additive (n + 1) ι X

/-- The groups of the shifted theory. -/
theorem shift_A (T : GeneralizedCohomologyTheory.{u}) (n : ℤ) : (shift T).A n = T.A (n + 1) :=
  rfl

/-- The shift of singular cohomology with integer coefficients is a generalized cohomology
theory whose group of a point is not trivial in degree `-1`: it is `H⁰(pt; ℤ) = ℤ`.  So the
groups of a point need not be concentrated in degree `0`. -/
theorem exists_nontrivial_point_neg_one : ∃ T : GeneralizedCohomologyTheory.{0},
    Nontrivial ((T.A (-1)).obj (op (incl.obj (TopCat.of PUnit)))) :=
  ⟨shift (singular ℤ (ModuleCat.of ℤ ℤ)),
    (singularPointEquiv ℤ (ModuleCat.of ℤ ℤ)).toEquiv.nontrivial⟩

/-- Every abelian group is the group of a point, in any degree `-k ≤ 0`, of some generalized
cohomology theory: a `k`-fold shift of singular cohomology. -/
theorem exists_point_addEquiv_neg (M : Type) [AddCommGroup M] (k : ℕ) :
    ∃ T : GeneralizedCohomologyTheory.{0},
      Nonempty ((T.A (-(k : ℤ))).obj (op (incl.obj (TopCat.of PUnit))) ≃+ M) := by
  induction k with
  | zero => simpa using exists_point_addEquiv M
  | succ k ih =>
    obtain ⟨T, ⟨e⟩⟩ := ih
    refine ⟨shift T, ?_⟩
    have h : (-((k + 1 : ℕ) : ℤ)) + 1 = -(k : ℤ) := by push_cast; ring
    rw [shift_A, h]
    exact ⟨e⟩

/-! ### A non-example -/

/-- The groups of the functions `X → ℤ` that vanish on `Y`, the same in every degree, are not
the groups of a generalized cohomology theory, whatever the connecting homomorphisms: the
projection of the real line to a point does not induce a bijection between them.  With zero
connecting homomorphisms they satisfy exactness, excision and additivity
(`TopPair.vanishingFunctions.exact₁`, `exact₂`, `exact₃`, `bijective_map_excision`,
`bijective_sigma`). -/
theorem not_exists_A_eq_vanishingFunctions :
    ¬∃ T : GeneralizedCohomologyTheory.{0}, T.A = fun _ => vanishingFunctions := by
  rintro ⟨T, hT⟩
  have h := isIso_map_const_real T 0
  have h' : IsIso (vanishingFunctions.map (incl.map (TopCat.ofHom
      (ContinuousMap.const ℝ PUnit.unit) : TopCat.of ℝ ⟶ TopCat.of PUnit)).op) := by
    rw [hT] at h
    exact h
  exact vanishingFunctions.not_bijective_map_const_real
    ((ConcreteCategory.isIso_iff_bijective _).1 h')

/-! ### Weak homotopy equivalences that are no homotopy equivalences -/

section Discrete

open unitInterval Topology.Homotopy

/-- In a totally disconnected space every path is constant. -/
theorem eq_of_path_of_totallyDisconnectedSpace {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] {x y : X} (p : Path x y) : x = y := by
  have h := (isPreconnected_range p.continuous).subsingleton
  have h1 := h ⟨0, rfl⟩ ⟨1, rfl⟩
  rwa [p.source, p.target] at h1

/-- A continuous bijection between totally disconnected spaces is a weak homotopy equivalence:
the path components are the points and every map of a cube is constant. -/
theorem isWeakHomotopyEquiv_of_bijective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y] (f : C(X, Y))
    (hf : Function.Bijective f) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b
    induction a with | mk a => ?_
    induction b with | mk b => ?_
    intro h
    obtain ⟨p⟩ := Quotient.exact h
    rw [hf.1 (eq_of_path_of_totallyDisconnectedSpace p)]
  · intro c
    induction c with | mk c => ?_
    obtain ⟨x, rfl⟩ := hf.2 c
    exact ⟨ZerothHomotopy.mk x, rfl⟩
  · intro a b
    induction a using Quotient.inductionOn with | _ p => ?_
    induction b using Quotient.inductionOn with | _ q => ?_
    intro h
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := by
      refine Subtype.ext (ContinuousMap.ext fun t => hf.1 ?_)
      have P : Path (f (p t)) (f (q t)) :=
        { toFun := fun s => H (s, t)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      exact eq_of_path_of_totallyDisconnectedSpace P
    rw [hpq]
  · intro c
    induction c using Quotient.inductionOn with | _ r => ?_
    obtain ⟨x₀, hx₀⟩ := hf.2 (r fun _ => 0)
    have hconst : ∀ t, r t = r fun _ => 0 := fun t => by
      have h := (isPreconnected_range r.1.continuous).subsingleton
      exact h ⟨t, rfl⟩ ⟨fun _ => 0, rfl⟩
    refine ⟨Quotient.mk _ ⟨ContinuousMap.const _ x₀, fun t ht => hf.1 ?_⟩, ?_⟩
    · rw [ContinuousMap.const_apply, hx₀, ← hconst t]
      exact r.2 t ht
    · refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))
      change f x₀ = r t
      rw [hx₀, hconst t]

/-- The bijection from the discrete space `ℕ` onto the one-point compactification `ℕ ∪ {∞}`, a
convergent sequence with its limit: `0 ↦ ∞` and `n + 1 ↦ n`. -/
def natToOnePoint : C(ℕ, OnePoint ℕ) :=
  ⟨fun n => Nat.casesOn n OnePoint.infty fun m => (m : OnePoint ℕ), continuous_of_discreteTopology⟩

theorem natToOnePoint_bijective : Function.Bijective natToOnePoint := by
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · cases a <;> cases b <;> simp_all [natToOnePoint]
  · induction y using OnePoint.rec with
    | infty => exact ⟨0, rfl⟩
    | coe m => exact ⟨m + 1, rfl⟩

/-- The map `ℕ → ℕ ∪ {∞}` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_natToOnePoint : natToOnePoint.IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_bijective _ natToOnePoint_bijective

/-- The discrete space `ℕ` and the convergent sequence `ℕ ∪ {∞}` are not homotopy equivalent:
a homotopy equivalence between totally disconnected spaces is a homeomorphism, and only the
second space is compact. -/
theorem not_nonempty_homotopyEquiv_nat_onePoint :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv ℕ (OnePoint ℕ)) := by
  rintro ⟨e⟩
  obtain ⟨H⟩ := e.left_inv
  have h1 : ∀ n : ℕ, e.invFun (e.toFun n) = n := fun n =>
    eq_of_path_of_totallyDisconnectedSpace
      { toFun := fun s => H (s, n)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
  have hs : Function.Surjective e.invFun := fun n => ⟨e.toFun n, h1 n⟩
  have : CompactSpace ℕ := hs.compactSpace e.invFun.continuous
  exact not_compactSpace_iff.mpr inferInstance this

/-- Every generalized cohomology theory takes the map `ℕ → ℕ ∪ {∞}` to isomorphisms, although
it is no homotopy equivalence: the invariance asked is under weak homotopy equivalences. -/
theorem isIso_map_natToOnePoint (T : GeneralizedCohomologyTheory.{0}) (n : ℤ) :
    IsIso ((T.A n).map (incl.map (TopCat.ofHom natToOnePoint)).op) :=
  T.weakEquiv n _ isWeakHomotopyEquiv_natToOnePoint

end Discrete

end TopPair.GeneralizedCohomologyTheory
